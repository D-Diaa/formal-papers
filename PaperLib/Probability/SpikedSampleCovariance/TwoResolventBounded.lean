/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
public import PaperLib.Probability.SpikedSampleCovariance.ResolventTraceLimits

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinLaw
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.TwoResolventTrace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Complex Two-Resolvent Limit and Bounded-Array Concentration on `ℂ⁺`

This module establishes the complex two-resolvent deterministic limit and bounded-array
almost-sure convergence on the open upper half-plane for anisotropic sample covariance matrices:

1. **Silverstein contraction bound and holomorphic two-resolvent limit**:
   `ProbabilityTheory.norm_silversteinJ_lt_one` (`‖silversteinJ c H (v(z))‖ < 1` on `ℂ⁺`),
   `ProbabilityTheory.twoResolventLimit`, holomorphicity on `ℂ⁺`
   (`ProbabilityTheory.differentiableOn_twoResolventLimit`), and boundary convergence
   `ProbabilityTheory.tendsto_twoResolventLimit_neg_add_I_nhdsGT_zero` to
   `(v'(λ) - v(λ)²) / (c λ² v(λ)⁴)` as `z = -λ + i η → -λ` (`η ↓ 0`).
2. **Bounded-array expectation limit and McDiarmid concentration on `ℂ⁺`**:
   `ProbabilityTheory.tendsto_integral_twoResolventTrace_of_bounded` (via
   `norm_integral_twoResolventTrace_sub_le` and
   `tendsto_detBeta_and_companionStieltjes_of_bounded`) and
   `ProbabilityTheory.ae_tendsto_twoResOfCols_sub_mean` (via bounded differences from
   `norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le`).

## Main declarations

- `ProbabilityTheory.norm_silversteinJ_lt_one`,
  `ProbabilityTheory.twoResolventLimit`,
  `ProbabilityTheory.differentiableOn_twoResolventLimit`,
  `ProbabilityTheory.tendsto_twoResolventLimit_neg_add_I_nhdsGT_zero`.
- `ProbabilityTheory.tendsto_integral_twoResolventTrace_of_bounded`,
  `ProbabilityTheory.ae_tendsto_twoResOfCols_sub_mean`.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal Real Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Silverstein contraction bound and complex two-resolvent limit -/

section TwoResolventLimitDef

private lemma im_neg_inv_pos' {w : ℂ} (hw : 0 < w.im) : 0 < (-w⁻¹).im := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hw (Complex.normSq_pos.mpr hw0)

private lemma norm_one_add_ofReal_mul_ge {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    w.im / ‖w‖ ≤ ‖1 + (t : ℂ) * w‖ := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hfac : 1 + (t : ℂ) * w = w * (w⁻¹ + (t : ℂ)) := by field_simp [hw0]
  rw [hfac, norm_mul]
  have him : w.im / ‖w‖ ^ 2 ≤ ‖w⁻¹ + (t : ℂ)‖ := by
    have h1 : (w⁻¹ + (t : ℂ)).im = -(w.im / ‖w‖ ^ 2) := by
      rw [Complex.add_im, Complex.inv_im, Complex.ofReal_im, add_zero, Complex.normSq_eq_norm_sq,
        neg_div]
    have h2 : |-(w.im / ‖w‖ ^ 2)| ≤ ‖w⁻¹ + (t : ℂ)‖ := h1 ▸ Complex.abs_im_le_norm _
    rwa [abs_neg, abs_of_pos (div_pos hw (sq_pos_of_pos hwn_pos))] at h2
  calc w.im / ‖w‖ = ‖w‖ * (w.im / ‖w‖ ^ 2) := by field_simp [hwn_pos.ne']
    _ ≤ ‖w‖ * ‖w⁻¹ + (t : ℂ)‖ := mul_le_mul_of_nonneg_left him hwn_pos.le

/-- **Strict Silverstein contraction on `ℂ⁺`**: for `0 ≤ c`, compactly supported nonnegative
probability measure `H`, and `0 < z.im`,
`‖silversteinJ c H (generalizedCompanionMPStieltjes c H z)‖ < 1`. -/
theorem norm_silversteinJ_lt_one {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    ‖silversteinJ c H (generalizedCompanionMPStieltjes c H z)‖ < 1 := by
  have := hH.isProbabilityMeasure
  set m := generalizedCompanionMPStieltjes c H z
  have hm : 0 < m.im := im_generalizedCompanionMPStieltjes_pos hc hH hz
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  set s := -m⁻¹
  have hs : 0 < s.im := im_neg_inv_pos' hm
  have hst_ne (t : ℝ) : s - (t : ℂ) ≠ 0 := fun h ↦ by
    have h1 := congrArg Complex.im h
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at h1
    linarith
  have h1tm_ne (t : ℝ) : 1 + (t : ℂ) * m ≠ 0 := fun h ↦ by
    have h1 := norm_one_add_ofReal_mul_ge hm t
    rw [h, norm_zero] at h1
    exact absurd h1 (not_le_of_gt (div_pos hm (norm_pos_iff.mpr hm0)))
  have hker1 (t : ℝ) : (t : ℂ) / (1 + (t : ℂ) * m) = (t : ℂ) * s / (s - (t : ℂ)) := by
    rw [div_eq_div_iff (h1tm_ne t) (hst_ne t)]
    dsimp only [s]; field_simp [hm0]; ring
  have hker2 (t : ℝ) : (t : ℂ) * m / (1 + (t : ℂ) * m) = -(t : ℂ) / (s - (t : ℂ)) := by
    rw [div_eq_div_iff (h1tm_ne t) (hst_ne t)]
    dsimp only [s]; field_simp [hm0]; ring
  have hfix : s = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H := by
    have h : s = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H :=
      neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz
    rw [show (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * m)) =
      fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ)) from funext hker1] at h
    exact h
  have hint_ker : Integrable (fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ))) H :=
    hH.integrable_of_continuousOn <|
      ((Complex.continuous_ofReal.mul continuous_const).div
        (continuous_const.sub Complex.continuous_ofReal) hst_ne).continuousOn
  have him_ker (t : ℝ) :
      ((t : ℂ) * s / (s - (t : ℂ))).im = -(t ^ 2 * s.im / ‖s - (t : ℂ)‖ ^ 2) := by
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, sub_zero, add_zero]
    ring
  have him_eq : s.im * (1 - c * ∫ t : ℝ, t ^ 2 / ‖s - (t : ℂ)‖ ^ 2 ∂H) = z.im := by
    have h := congrArg Complex.im hfix
    have hswap : (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
        ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).im ∂H :=
      (Complex.imCLM.integral_comp_comm hint_ker).symm
    rw [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hswap] at h
    simp_rw [him_ker] at h
    rw [integral_neg,
      show (fun t : ℝ ↦ t ^ 2 * s.im / ‖s - (t : ℂ)‖ ^ 2) =
        fun t : ℝ ↦ s.im * (t ^ 2 / ‖s - (t : ℂ)‖ ^ 2) from funext fun t ↦ by ring,
      integral_const_mul] at h
    linarith
  have hA_lt : c * ∫ t : ℝ, t ^ 2 / ‖s - (t : ℂ)‖ ^ 2 ∂H < 1 := by nlinarith
  rw [silversteinJ_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have hle : ‖∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2 ∂H‖ ≤
      ∫ t : ℝ, t ^ 2 / ‖s - (t : ℂ)‖ ^ 2 ∂H := by
    refine (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <| .of_forall fun t ↦ ?_
    dsimp only
    rw [hker2, norm_pow, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_left hle hc).trans_lt hA_lt

/-- Complex two-resolvent deterministic limit on `ℂ⁺`:
`twoResolventLimit c H z = z⁻² (∫ (t / (1 + t v(z)))² dH(t)) / (1 - J(c, H, v(z)))`. -/
def twoResolventLimit (c : ℝ) (H : Measure ℝ) (z : ℂ) : ℂ :=
  let v := generalizedCompanionMPStieltjes c H z
  (z ^ 2)⁻¹ * (∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H) / (1 - silversteinJ c H v)

/-- Definitional formula for `twoResolventLimit`. -/
theorem twoResolventLimit_def (c : ℝ) (H : Measure ℝ) (z : ℂ) :
    twoResolventLimit c H z =
      (z ^ 2)⁻¹ * (∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z)) ^ 2
          ∂H) /
        (1 - silversteinJ c H (generalizedCompanionMPStieltjes c H z)) := by rfl

private lemma silversteinJ_eq_mul_integral_sq (c : ℝ) (H : Measure ℝ) (w : ℂ) :
    silversteinJ c H w = (c : ℂ) * w ^ 2 * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * w)) ^ 2 ∂H := by
  rw [silversteinJ_def, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t ↦ by ring)

private lemma differentiableOn_integral_sq_div_one_add {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * w)) ^ 2 ∂H)
      UpperHalfPlane.upperHalfPlaneSet := by
  have := hH.isProbabilityMeasure
  intro w₀ hw₀
  have hw₀_im : 0 < w₀.im := hw₀
  let δ := w₀.im / 2
  have hδ : 0 < δ := half_pos hw₀_im
  let c₀ := δ / (‖w₀‖ + δ)
  have hc₀ : 0 < c₀ := div_pos hδ (by positivity)
  have hball_im : ∀ w ∈ Metric.ball w₀ δ, δ < w.im ∧ ‖w‖ ≤ ‖w₀‖ + δ := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him : |w.im - w₀.im| < δ :=
      ((by simp : |w.im - w₀.im| = |(w - w₀).im|).trans_le (Complex.abs_im_le_norm _)).trans_lt hw
    have hnorm : ‖w‖ ≤ ‖w₀‖ + δ := by
      have := norm_sub_norm_le w w₀; linarith
    exact ⟨by dsimp only [δ] at him ⊢; linarith [(abs_lt.mp him).1], hnorm⟩
  have hden_ge : ∀ w ∈ Metric.ball w₀ δ, ∀ t : ℝ, c₀ ≤ ‖1 + (t : ℂ) * w‖ := fun w hw t ↦ by
    obtain ⟨hwim, hwn⟩ := hball_im w hw
    have hw_pos : 0 < w.im := hδ.trans hwim
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hw_pos
    exact (div_le_div₀ hw_pos.le hwim.le hw_norm_pos hwn).trans
      (norm_one_add_ofReal_mul_ge hw_pos t)
  have hF_meas : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) * w)) ^ 2) H := by
    filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
    have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) * w)) ^ 2) :=
      (Complex.continuous_ofReal.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
          change 1 + (t : ℂ) * w = 0 at ht
          have := hden_ge w hw t; rw [ht, norm_zero] at this; linarith).pow 2
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) * w₀)) ^ 2) H :=
    hH.integrable_of_continuousOn <| Continuous.continuousOn <|
      (Complex.continuous_ofReal.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
          change 1 + (t : ℂ) * w₀ = 0 at ht
          have := hden_ge w₀ (Metric.mem_ball_self hδ) t
          rw [ht, norm_zero] at this; linarith).pow 2
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ -2 * (t : ℂ) ^ 3 / (1 + (t : ℂ) * w₀) ^ 3) H :=
    (((continuous_const.mul (Complex.continuous_ofReal.pow 3)).div
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 3)
      fun t ht ↦ pow_ne_zero 3 (fun h0 ↦ by
        change 1 + (t : ℂ) * w₀ = 0 at h0
        have := hden_ge w₀ (Metric.mem_ball_self hδ) t
        rw [h0, norm_zero] at this; linarith) ht)).aestronglyMeasurable
  have h_bound : ∀ᵐ (t : ℝ) ∂H, ∀ w ∈ Metric.ball w₀ δ,
      ‖-2 * (t : ℂ) ^ 3 / (1 + (t : ℂ) * w) ^ 3‖ ≤ 2 * upperSupportEdge H ^ 3 / c₀ ^ 3 :=
    hH.ae_mem_Icc_upperSupportEdge.mono fun t ht w hw ↦ by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact div_le_div₀ (mul_nonneg zero_le_two (pow_nonneg hH.upperSupportEdge_nonneg 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 3) zero_le_two)
        (pow_pos hc₀ 3) (pow_le_pow_left₀ hc₀.le (hden_ge w hw t) 3)
  have h_diff : ∀ᵐ (t : ℝ) ∂H, ∀ w ∈ Metric.ball w₀ δ,
      HasDerivAt (fun u : ℂ ↦ ((t : ℂ) / (1 + (t : ℂ) * u)) ^ 2)
        (-2 * (t : ℂ) ^ 3 / (1 + (t : ℂ) * w) ^ 3) w :=
    hH.ae_mem_Icc_upperSupportEdge.mono fun t _ w hw ↦ by
      have hne : 1 + (t : ℂ) * w ≠ 0 := fun h0 ↦ by
        have := hden_ge w hw t; rw [h0, norm_zero] at this; linarith
      have h1 : HasDerivAt (fun u : ℂ ↦ 1 + (t : ℂ) * u) (t : ℂ) w := by
        simpa using ((hasDerivAt_id w).const_mul (t : ℂ)).const_add (1 : ℂ)
      have h2 := ((h1.fun_inv hne).const_mul (t : ℂ)).fun_pow 2
      convert h2 using 1
      · ext u; rw [div_eq_mul_inv]
      · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hne]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

/-- Holomorphicity of `twoResolventLimit c H` on the open upper half-plane. -/
theorem differentiableOn_twoResolventLimit {c : ℝ} (hc : 0 < c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) :
    DifferentiableOn ℂ (twoResolventLimit c H) UpperHalfPlane.upperHalfPlaneSet := by
  have hI₂ := differentiableOn_integral_sq_div_one_add hH
  have hv := differentiableOn_generalizedCompanionMPStieltjes hc.le hH
  have hv_maps : MapsTo (generalizedCompanionMPStieltjes c H)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet :=
    fun _ hz ↦ im_generalizedCompanionMPStieltjes_pos hc.le hH hz
  have hcomp : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z)) ^ 2
        ∂H) UpperHalfPlane.upperHalfPlaneSet :=
    hI₂.comp hv hv_maps
  have hJ : DifferentiableOn ℂ
      (fun z : ℂ ↦ silversteinJ c H (generalizedCompanionMPStieltjes c H z))
      UpperHalfPlane.upperHalfPlaneSet := by
    have hrew : (fun z : ℂ ↦ silversteinJ c H (generalizedCompanionMPStieltjes c H z)) =
        fun z : ℂ ↦ (c : ℂ) * (generalizedCompanionMPStieltjes c H z) ^ 2 *
          ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z)) ^ 2 ∂H :=
      funext fun z ↦ silversteinJ_eq_mul_integral_sq c H _
    rw [hrew]
    exact ((differentiableOn_const _).mul (hv.pow 2)).mul hcomp
  have hnum : DifferentiableOn ℂ
      (fun z : ℂ ↦ (z ^ 2)⁻¹ *
        ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z)) ^ 2 ∂H)
      UpperHalfPlane.upperHalfPlaneSet := by
    refine (DifferentiableOn.inv (differentiableOn_id.pow 2) fun z hz ↦ ?_).mul hcomp
    have hz0 : z ≠ 0 := fun h ↦ by simp [UpperHalfPlane.upperHalfPlaneSet, h] at hz
    exact pow_ne_zero 2 hz0
  have hden_ne : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      1 - silversteinJ c H (generalizedCompanionMPStieltjes c H z) ≠ 0 := fun z hz h0 ↦ by
    have hlt := norm_silversteinJ_lt_one hc.le hH hz
    have h1 : silversteinJ c H (generalizedCompanionMPStieltjes c H z) = 1 := by
      linear_combination -h0
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hrew : twoResolventLimit c H = fun z ↦
      ((z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z)) ^ 2
        ∂H) / (1 - silversteinJ c H (generalizedCompanionMPStieltjes c H z)) :=
    funext fun z ↦ twoResolventLimit_def c H z
  rw [hrew]
  exact hnum.div ((differentiableOn_const _).sub hJ) hden_ne

/-- Boundary limit of `twoResolventLimit c H` at `-(lam : ℂ)` along `η ↓ 0`:
`twoResolventLimit c H (-λ + i η) → (v'(λ) - v(λ)²) / (c λ² v(λ)⁴)`. -/
theorem tendsto_twoResolventLimit_neg_add_I_nhdsGT_zero {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    Tendsto (fun η : ℝ ↦ twoResolventLimit c H (-(lam : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (((realCompanionMPStieltjesDeriv c H lam - realCompanionMPStieltjes c H lam ^ 2) /
        (c * lam ^ 2 * realCompanionMPStieltjes c H lam ^ 4) : ℝ) : ℂ)) := by
  have := hH.isProbabilityMeasure
  set v₀ := realCompanionMPStieltjes c H lam
  set v'₀ := realCompanionMPStieltjesDeriv c H lam
  set I₂₀ := ∫ t : ℝ, t ^ 2 / (1 + t * v₀) ^ 2 ∂H
  have hv₀_pos : 0 < v₀ := realCompanionMPStieltjes_pos hc hH hlam
  have hv'₀_pos : 0 < v'₀ := realCompanionMPStieltjesDeriv_pos hc hH hlam
  have hderiv_eq : v'₀ = ((v₀ ^ 2)⁻¹ - c * I₂₀)⁻¹ := realCompanionMPStieltjesDeriv_eq hc hH hlam
  have hden_ne_real : (v₀ ^ 2)⁻¹ - c * I₂₀ ≠ 0 := fun h0 ↦ by
    rw [h0, inv_zero] at hderiv_eq; linarith
  have h1mJ_pos : 1 - c * v₀ ^ 2 * I₂₀ = v₀ ^ 2 / v'₀ := by
    have hmul : v'₀ * ((v₀ ^ 2)⁻¹ - c * I₂₀) = 1 := by
      rw [hderiv_eq, inv_mul_cancel₀ hden_ne_real]
    field_simp [hv'₀_pos.ne', hv₀_pos.ne'] at hmul ⊢
    linarith
  have h1mJ_ne : 1 - c * v₀ ^ 2 * I₂₀ ≠ 0 := by rw [h1mJ_pos]; positivity
  have halg : (lam ^ 2)⁻¹ * I₂₀ / (1 - c * v₀ ^ 2 * I₂₀) =
      (v'₀ - v₀ ^ 2) / (c * lam ^ 2 * v₀ ^ 4) := by
    have hcI₂ : c * v₀ ^ 2 * I₂₀ = 1 - v₀ ^ 2 / v'₀ := by linarith
    have hI₂ : I₂₀ = (v'₀ - v₀ ^ 2) / (c * v₀ ^ 2 * v'₀) := by
      field_simp [hc.ne', hv₀_pos.ne', hv'₀_pos.ne'] at hcI₂ ⊢
      linarith
    rw [h1mJ_pos, hI₂]
    field_simp [hc.ne', hlam.ne', hv₀_pos.ne', hv'₀_pos.ne']
  let v : ℝ → ℂ := fun η ↦ generalizedCompanionMPStieltjes c H (-(lam : ℂ) + (η : ℂ) * I)
  have hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (v₀ : ℂ)) :=
    tendsto_generalizedCompanionMPStieltjes_neg_add_I_nhdsGT_zero hc hH hlam
  have hre_pos : ∀ᶠ η in 𝓝[>] 0, v₀ / 2 < (v η).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hv_tend).eventually
      (lt_mem_nhds (by simpa using half_lt_self hv₀_pos))
  have hI₂_tend : Tendsto
      (fun η : ℝ ↦ ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v η)) ^ 2 ∂H) (𝓝[>] 0)
      (𝓝 (I₂₀ : ℂ)) := by
    rw [← integral_complex_ofReal]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ upperSupportEdge H ^ 2)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hz : 0 < (-(lam : ℂ) + (η : ℂ) * I).im := by simpa using (hη : 0 < η)
      have hvim : 0 < (v η).im := im_generalizedCompanionMPStieltjes_pos hc.le hH hz
      have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) * v η)) ^ 2) :=
        (Complex.continuous_ofReal.div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
            change 1 + (t : ℂ) * v η = 0 at ht
            have := norm_one_add_ofReal_mul_ge hvim t
            rw [ht, norm_zero] at this
            have hvn : 0 < ‖v η‖ := norm_pos_iff.mpr fun h ↦ by
              rw [h, zero_im] at hvim; exact lt_irrefl 0 hvim
            linarith [div_pos hvim hvn]).pow 2
      exact hcont.aestronglyMeasurable
    · filter_upwards [hre_pos] with η hη
      filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
      have hre1 : (1 : ℝ) ≤ (1 + (t : ℂ) * v η).re := by
        simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [ht.1, half_pos hv₀_pos]
      have hnorm1 : (1 : ℝ) ≤ ‖1 + (t : ℂ) * v η‖ :=
        hre1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact pow_le_pow_left₀ (div_nonneg ht.1 (by linarith))
        ((div_le_self ht.1 hnorm1).trans ht.2) 2
    · filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
      have hden_pos : 0 < 1 + t * v₀ := by nlinarith [ht.1]
      have hden_ne : (1 : ℂ) + (t : ℂ) * (v₀ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hlim : Tendsto (fun η : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) * v η)) ^ 2) (𝓝[>] 0)
          (𝓝 (((t : ℂ) / (1 + (t : ℂ) * (v₀ : ℂ))) ^ 2)) :=
        ((tendsto_const_nhds (x := (t : ℂ))).div
          (tendsto_const_nhds.add (hv_tend.const_mul (t : ℂ))) hden_ne).pow 2
      simpa [div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
        Complex.ofReal_mul] using hlim
  have hz_tend : Tendsto (fun η : ℝ ↦ -(lam : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (-(lam : ℂ))) := by
    have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := -(lam : ℂ))).add (h0.mul tendsto_const_nhds)
  have hz2_inv : Tendsto (fun η : ℝ ↦ ((-(lam : ℂ) + (η : ℂ) * I) ^ 2)⁻¹) (𝓝[>] 0)
      (𝓝 (((lam ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have hne : (-(lam : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne'))
    have h1 := (hz_tend.pow 2).inv₀ hne
    simpa [neg_sq] using h1
  have hJ_tend : Tendsto (fun η : ℝ ↦ silversteinJ c H (v η)) (𝓝[>] 0)
      (𝓝 ((c * v₀ ^ 2 * I₂₀ : ℝ) : ℂ)) := by
    have hrew : (fun η : ℝ ↦ silversteinJ c H (v η)) =
        fun η : ℝ ↦ (c : ℂ) * (v η) ^ 2 * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v η)) ^ 2 ∂H :=
      funext fun η ↦ silversteinJ_eq_mul_integral_sq c H (v η)
    rw [hrew]
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using
      (((hv_tend.pow 2).const_mul (c : ℂ)).mul hI₂_tend)
  have hden_tend : Tendsto (fun η : ℝ ↦ 1 - silversteinJ c H (v η)) (𝓝[>] 0)
      (𝓝 ((1 - c * v₀ ^ 2 * I₂₀ : ℝ) : ℂ)) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using tendsto_const_nhds.sub hJ_tend
  have hquot := (hz2_inv.mul hI₂_tend).div hden_tend (Complex.ofReal_ne_zero.mpr h1mJ_ne)
  have hlim_eq : (((lam ^ 2)⁻¹ : ℝ) : ℂ) * (I₂₀ : ℂ) / ((1 - c * v₀ ^ 2 * I₂₀ : ℝ) : ℂ) =
      (((v'₀ - v₀ ^ 2) / (c * lam ^ 2 * v₀ ^ 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, halg]
  rw [hlim_eq] at hquot
  exact hquot.congr fun η ↦ (twoResolventLimit_def c H _).symm

end TwoResolventLimitDef

/-! ### Bounded-array two-resolvent expectation and concentration on `ℂ⁺` -/

section BoundedTwoResolvent

private lemma trace_mul_inv_smul_ofRealMat_sub_smul_one_sq {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {z b : ℂ} (hz : 0 < z.im)
    (hb : b.im ≤ 0) :
    let D := (b • ofRealMat A - z • 1)⁻¹
    (ofRealMat A * D * ofRealMat A * D).trace =
      ∑ i : Fin p, ((hA.isHermitian.eigenvalues i : ℂ) /
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)) ^ 2 := by
  intro D
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin p) (Fin p) ℂ := ofRealMat Uℝ
  have hU_mul_star : U * Uᴴ = 1 := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul]
    have h := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg ofRealMat h
  have hU_star_mul : Uᴴ * U = 1 := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul]
    have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg ofRealMat h
  have hA_diag : ofRealMat A =
      U * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have hspec := hA.isHermitian.spectral_theorem
    have hreal : A = Uℝ * Matrix.diagonal hA.isHermitian.eigenvalues * Uℝᵀ := by
      have h1 : A = Uℝ * (Matrix.diagonal hA.isHermitian.eigenvalues * star Uℝ) := by
        simpa [Uℝ, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec
      exact h1.trans (by
        rw [← Matrix.mul_assoc, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial])
    simpa only [ofRealMat_mul, ofRealMat_diagonal, ofRealMat_conjTranspose] using
      congrArg ofRealMat hreal
  set d : Fin p → ℂ := fun i ↦ b * (hA.isHermitian.eigenvalues i : ℂ) - z
  have hd_ne : ∀ i : Fin p, d i ≠ 0 := fun i h ↦ by
    have him := congrArg Complex.im h
    simp only [d, sub_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, zero_im] at him
    nlinarith [hA.eigenvalues_nonneg i]
  have hM_diag : b • ofRealMat A - z • 1 = U * Matrix.diagonal d * Uᴴ := by
    calc b • ofRealMat A - z • 1
        = b • (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) -
            z • (U * 1 * Uᴴ) := by rw [hA_diag, mul_one, hU_mul_star]
      _ = U * (b • Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) - z • 1) * Uᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * Matrix.diagonal d * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [d, h]
  have hD_diag : D = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ := by
    dsimp only [D]
    rw [hM_diag]
    refine Matrix.inv_eq_right_inv ?_
    calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU_star_mul, Matrix.one_mul]
      _ = U * 1 * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hd_ne]
      _ = 1 := by rw [mul_one, hU_mul_star]
  have hAD : ofRealMat A * D =
      U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) * Uᴴ := by
    rw [hA_diag, hD_diag]
    calc (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU_star_mul, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; rfl
  have hAD2 : ofRealMat A * D * ofRealMat A * D =
      U * Matrix.diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℂ) / d i) ^ 2) * Uᴴ := by
    rw [Matrix.mul_assoc (ofRealMat A * D), ← Matrix.mul_assoc (ofRealMat A * D),
      show ofRealMat A * D * ofRealMat A * D = (ofRealMat A * D) * (ofRealMat A * D) by
        simp only [Matrix.mul_assoc], hAD]
    calc (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) *
            Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i)) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU_star_mul, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℂ) / d i) ^ 2) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; rw [sq]
  rw [hAD2, Matrix.trace_mul_cycle, hU_star_mul, one_mul, Matrix.trace_diagonal]

private lemma tendsto_betaErrSq_zero' {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ betaErrSq (p k) (n k) M₄ ‖A k‖ z) atTop (𝓝 0) := by
  have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn := hS.tendsto_aspectRatio
  let U (k : ℕ) : ℝ :=
    3 * (‖z‖ / z.im) ^ 4 * (
      (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) * (n k : ℝ)⁻¹ +
      (C_A ^ 2 / z.im ^ 2 +
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4) * ((n k : ℝ)⁻¹) ^ 2)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) *
        (n k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (((hpn.const_mul (2 * M₄)).mul_const (C_A ^ 2)).div_const (z.im ^ 2)).mul hinv_n
    have hinner : Tendsto (fun k ↦ 1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 *
        (‖z‖ / z.im) ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
      ((((hpn.pow 2).mul_const (C_A ^ 2)).mul_const ((‖z‖ / z.im) ^ 2)).div_const
        (z.im ^ 2)).const_add 1
    have h2 : Tendsto (fun k ↦ (C_A ^ 2 / z.im ^ 2 +
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4) * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (((((((hpn.const_mul (4 * M₄)).mul_const (C_A ^ 4)).mul_const
        ((‖z‖ / z.im) ^ 2)).mul hinner).div_const (z.im ^ 4)).const_add
        (C_A ^ 2 / z.im ^ 2)).mul (hinv_n.pow 2))
    simpa [U] using (h1.add h2).const_mul (3 * (‖z‖ / z.im) ^ 4)
  refine squeeze_zero (fun k ↦ betaErrSq_nonneg hM4 hz) (fun k ↦ ?_) hU
  rw [betaErrSq_def]
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  have hAn := hA_norm k
  have hrew : ∀ x : ℝ,
      2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 2 / ((n k : ℝ) * z.im ^ 2) +
        x ^ 2 / ((n k : ℝ) ^ 2 * z.im ^ 2) +
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * x ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n k : ℝ) ^ 2 * z.im ^ 4) =
      (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 2 / z.im ^ 2) * (n k : ℝ)⁻¹ +
        (x ^ 2 / z.im ^ 2 +
          4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 4 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * x ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            z.im ^ 4) * ((n k : ℝ)⁻¹) ^ 2 := fun x ↦ by
    field_simp [hn_pos.ne', hz.ne']; ring
  rw [hrew ‖A k‖]; dsimp only [U]; gcongr

private lemma tendsto_quadTraceErrSq_zero' {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ quadTraceErrSq (p k) (n k) M₄ ‖A k‖ (‖A k‖ / z.im) z) atTop (𝓝 0) := by
  have hβ := tendsto_betaErrSq_zero' hS hM4 hA_norm hz
  have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn := hS.tendsto_aspectRatio
  set cN := C_A / z.im
  let U (k : ℕ) : ℝ :=
    4 * (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * (C_A * (cN / z.im)) ^ 2 * (n k : ℝ)⁻¹ +
      (cN * C_A / z.im) ^ 2 * ((n k : ℝ)⁻¹) ^ 2 +
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (cN * C_A) ^ 2 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2 +
      ((‖z‖ / z.im) * C_A * (cN * C_A) / z.im ^ 2 * (n k : ℝ)⁻¹ +
        √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
          √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (cN * C_A) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
            2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (cN * C_A) / z.im ^ 2) ^ 2)) ^ 2)
  have hU : Tendsto U atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ 2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * (C_A * (cN / z.im)) ^ 2 *
        (n k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using ((hpn.const_mul (2 * M₄)).mul_const _).mul hinv_n
    have ht2 : Tendsto (fun k ↦ (cN * C_A / z.im) ^ 2 * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (hinv_n.pow 2).const_mul _
    have hinner : Tendsto (fun k ↦ 1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 *
        (‖z‖ / z.im) ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
      ((((hpn.pow 2).mul_const _).mul_const _).div_const _).const_add 1
    have ht3 : Tendsto (fun k ↦ 4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (cN * C_A) ^ 2 *
        (‖z‖ / z.im) ^ 2 *
        (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (((((((hpn.const_mul _).mul_const _).mul_const _).mul_const _).mul
        hinner).div_const _).mul (hinv_n.pow 2))
    have ht4a : Tendsto (fun k ↦ (‖z‖ / z.im) * C_A * (cN * C_A) / z.im ^ 2 * (n k : ℝ)⁻¹)
        atTop (𝓝 0) := by simpa using hinv_n.const_mul _
    have ht4b : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (cN * C_A) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (cN * C_A) / z.im ^ 2) ^ 2)) atTop (𝓝 0) := by
      have hsqβ : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hβ
      have hfac : Tendsto (fun k ↦
          √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (cN * C_A) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
            2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (cN * C_A) / z.im ^ 2) ^ 2)) atTop (𝓝 _) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp <|
          ((((((hpn.const_mul _).mul_const _).mul_const _).div_const _).mul hinv_n).add
            (((((hpn.mul_const _).mul_const _).div_const _).pow 2).const_mul 2))
      simpa using hsqβ.mul hfac
    have ht4 : Tendsto (fun k ↦ ((‖z‖ / z.im) * C_A * (cN * C_A) / z.im ^ 2 * (n k : ℝ)⁻¹ +
        √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
          √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (cN * C_A) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
            2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (cN * C_A) / z.im ^ 2) ^ 2)) ^ 2)
        atTop (𝓝 0) := by simpa using (ht4a.add ht4b).pow 2
    simpa [U] using (((ht1.add ht2).add ht3).add ht4).const_mul 4
  refine squeeze_zero (fun k ↦ quadTraceErrSq_nonneg hM4 hz) (fun k ↦ ?_) hU
  rw [quadTraceErrSq_def]
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  have hAn := hA_norm k
  have hcN_le : ‖A k‖ / z.im ≤ cN := div_le_div_of_nonneg_right hAn hz.le
  have h1 : 2 * M₄ * (p k : ℝ) * (‖A k‖ * (‖A k‖ / z.im / z.im)) ^ 2 / (n k : ℝ) ^ 2 =
      2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * (‖A k‖ * (‖A k‖ / z.im / z.im)) ^ 2 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne']
  have h2 : (‖A k‖ / z.im * ‖A k‖ / ((n k : ℝ) * z.im)) ^ 2 =
      (‖A k‖ / z.im * ‖A k‖ / z.im) ^ 2 * ((n k : ℝ)⁻¹) ^ 2 := by
    field_simp [hn_pos.ne', hz.ne']
  have h3 : 4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * (‖A k‖ / z.im * ‖A k‖) ^ 2 *
        (‖z‖ / z.im) ^ 2 *
        (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n k : ℝ) ^ 2 * z.im ^ 4) =
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * (‖A k‖ / z.im * ‖A k‖) ^ 2 *
        (‖z‖ / z.im) ^ 2 *
        (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2 := by field_simp [hn_pos.ne', hz.ne']
  have h4a : (‖z‖ / z.im) * ‖A k‖ * (‖A k‖ / z.im * ‖A k‖) / ((n k : ℝ) * z.im ^ 2) =
      (‖z‖ / z.im) * ‖A k‖ * (‖A k‖ / z.im * ‖A k‖) / z.im ^ 2 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have h4b : 4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * (‖A k‖ / z.im * ‖A k‖) ^ 2 /
        ((n k : ℝ) * z.im ^ 4) =
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * (‖A k‖ / z.im * ‖A k‖) ^ 2 /
        z.im ^ 4 * (n k : ℝ)⁻¹ := by field_simp [hn_pos.ne', hz.ne']
  rw [h1, h2, h3, h4a, h4b]
  dsimp only [U]
  gcongr

private lemma tendsto_twoResErr_zero' {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ twoResErr (p k) (n k) M₄ ‖A k‖ ‖ofRealMat (A k)‖ z) atTop (𝓝 0) := by
  have hβ := tendsto_betaErrSq_zero' hS hM4 hA_norm hz
  have hQ := tendsto_quadTraceErrSq_zero' hS hM4 hCA hA_norm hz
  have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn := hS.tendsto_aspectRatio
  have hsqβ : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hβ
  have hsqQ : Tendsto (fun k ↦ √(quadTraceErrSq (p k) (n k) M₄ ‖A k‖ (‖A k‖ / z.im) z))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hQ
  let P (k : ℕ) : ℝ := √(2 * (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * (n k : ℝ)⁻¹ +
    ((p k : ℝ) / (n k : ℝ)) ^ 2))
  have hP : Tendsto P atTop (𝓝 (√(2 * (2 * M₄ * c * 0 + c ^ 2)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp <|
      (((hpn.const_mul (2 * M₄)).mul hinv_n).add (hpn.pow 2)).const_mul 2
  let U (k : ℕ) : ℝ :=
    ((‖z‖ / z.im) * C_A * (C_A * C_A / z.im) / z.im ^ 2 * (n k : ℝ)⁻¹ +
      √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (C_A * C_A / z.im) ^ 2 / z.im ^ 4 *
            (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (C_A * C_A / z.im) / z.im ^ 2) ^ 2)) +
    2 * (‖z‖ / z.im) * C_A ^ 2 * C_A / z.im ^ 3 * (n k : ℝ)⁻¹ +
    √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * P k * (C_A * (C_A * C_A / z.im ^ 3)) +
    (C_A / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq (p k) (n k) M₄ ‖A k‖ (‖A k‖ / z.im) z) +
    (C_A / z.im) * (((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) *
      √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) +
    (‖z‖ / z.im) * (((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) *
      √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * P k * (C_A * (C_A / z.im ^ 2)) +
    2 * (‖z‖ / z.im) ^ 2 * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 3 * C_A / z.im ^ 4 * (n k : ℝ)⁻¹
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1a : Tendsto (fun k ↦ (‖z‖ / z.im) * C_A * (C_A * C_A / z.im) / z.im ^ 2 * (n k : ℝ)⁻¹)
        atTop (𝓝 0) := by simpa using hinv_n.const_mul _
    have h1b : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (C_A * C_A / z.im) ^ 2 / z.im ^ 4 *
            (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (C_A * C_A / z.im) / z.im ^ 2) ^ 2))
        atTop (𝓝 0) := by
      have hfac : Tendsto (fun k ↦
          √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (C_A * C_A / z.im) ^ 2 / z.im ^ 4 *
              (n k : ℝ)⁻¹ +
            2 * (((p k : ℝ) / (n k : ℝ)) * C_A * (C_A * C_A / z.im) / z.im ^ 2) ^ 2))
          atTop (𝓝 _) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp <|
          ((((((hpn.const_mul _).mul_const _).mul_const _).div_const _).mul hinv_n).add
            (((((hpn.mul_const _).mul_const _).div_const _).pow 2).const_mul 2))
      simpa using hsqβ.mul hfac
    have h2 : Tendsto (fun k ↦ 2 * (‖z‖ / z.im) * C_A ^ 2 * C_A / z.im ^ 3 * (n k : ℝ)⁻¹)
        atTop (𝓝 0) := by simpa using hinv_n.const_mul _
    have h3 : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * P k *
        (C_A * (C_A * C_A / z.im ^ 3))) atTop (𝓝 0) := by
      simpa using (hsqβ.mul hP).mul_const _
    have h4 : Tendsto (fun k ↦ (C_A / z.im) * (‖z‖ / z.im) *
        √(quadTraceErrSq (p k) (n k) M₄ ‖A k‖ (‖A k‖ / z.im) z)) atTop (𝓝 0) := by
      simpa using hsqQ.const_mul _
    have h5 : Tendsto (fun k ↦ (C_A / z.im) * (((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) *
        √(betaErrSq (p k) (n k) M₄ ‖A k‖ z)) atTop (𝓝 0) := by
      simpa using (((hpn.mul_const _).div_const _).const_mul _).mul hsqβ
    have h6 : Tendsto (fun k ↦ (‖z‖ / z.im) * (((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) *
        √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * P k * (C_A * (C_A / z.im ^ 2))) atTop (𝓝 0) := by
      simpa using (((((hpn.mul_const _).div_const _).const_mul _).mul hsqβ).mul hP).mul_const _
    have h7 : Tendsto (fun k ↦ 2 * (‖z‖ / z.im) ^ 2 * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 3 * C_A /
        z.im ^ 4 * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using ((((hpn.const_mul _).mul_const _).mul_const _).div_const _).mul hinv_n
    simpa [U] using ((((((h1a.add h1b).add h2).add h3).add h4).add h5).add h6).add h7
  refine squeeze_zero (fun k ↦ by rw [twoResErr_def]; positivity) (fun k ↦ ?_) hU
  rw [twoResErr_def]
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  have hAn := hA_norm k
  have hM2 : ‖ofRealMat (A k)‖ ≤ C_A := (l2_opNorm_ofRealMat_le (A k)).trans hAn
  have hP_rew (X : ℝ) (hX : 0 ≤ X) :
      √(2 * (2 * M₄ * (p k : ℝ) + (p k : ℝ) ^ 2) * X ^ 2) / (n k : ℝ) = P k * X := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hX, mul_div_right_comm]
    congr 1
    rw [← Real.sqrt_sq hn_pos.le, ← Real.sqrt_div (by positivity)]
    congr 1; field_simp [hn_pos.ne']
  have hE1a : (‖z‖ / z.im) * ‖A k‖ * (‖A k‖ * ‖ofRealMat (A k)‖ / z.im) /
        ((n k : ℝ) * z.im ^ 2) =
      (‖z‖ / z.im) * ‖A k‖ * (‖A k‖ * ‖ofRealMat (A k)‖ / z.im) / z.im ^ 2 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have hE1b : 4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 *
        (‖A k‖ * ‖ofRealMat (A k)‖ / z.im) ^ 2 / ((n k : ℝ) * z.im ^ 4) =
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 *
        (‖A k‖ * ‖ofRealMat (A k)‖ / z.im) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have hE2 : 2 * (‖z‖ / z.im) * ‖A k‖ ^ 2 * ‖ofRealMat (A k)‖ / ((n k : ℝ) * z.im ^ 3) =
      2 * (‖z‖ / z.im) * ‖A k‖ ^ 2 * ‖ofRealMat (A k)‖ / z.im ^ 3 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have hE3 : √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
        √(2 * (2 * M₄ * (p k : ℝ) + (p k : ℝ) ^ 2) *
          (‖A k‖ * (‖ofRealMat (A k)‖ * ‖A k‖ / z.im ^ 3)) ^ 2) / (n k : ℝ) =
      √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * P k *
        (‖A k‖ * (‖ofRealMat (A k)‖ * ‖A k‖ / z.im ^ 3)) := by
    rw [mul_div_assoc, hP_rew _ (by positivity)]; ring
  have hE6 : (‖z‖ / z.im) * (((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 / z.im ^ 2) *
        √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
        √(2 * (2 * M₄ * (p k : ℝ) + (p k : ℝ) ^ 2) *
          (‖A k‖ * (‖ofRealMat (A k)‖ / z.im ^ 2)) ^ 2) / (n k : ℝ) =
      (‖z‖ / z.im) * (((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 / z.im ^ 2) *
        √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * P k *
        (‖A k‖ * (‖ofRealMat (A k)‖ / z.im ^ 2)) := by
    rw [mul_div_assoc, hP_rew _ (by positivity)]; ring
  have hE7 : 2 * (‖z‖ / z.im) ^ 2 * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 3 *
        ‖ofRealMat (A k)‖ / ((n k : ℝ) * z.im ^ 4) =
      2 * (‖z‖ / z.im) ^ 2 * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 3 *
        ‖ofRealMat (A k)‖ / z.im ^ 4 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  rw [hE1a, hE1b, hE2, hE3, hE6, hE7]
  dsimp only [U]
  gcongr

private lemma upperSupportEdge_le_of_tendsto_spectralMeasure {p : ℕ → ℕ}
    [∀ k, Nonempty (Fin (p k))] {C_A : ℝ}
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ))) :
    upperSupportEdge H ≤ C_A := by
  have h1 : ∀ t ∈ H.support, t ≤ C_A := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ max 0 (min (x - C_A) (t - C_A)), by fun_prop⟩ (t - C_A) fun x y ↦ by
        have hbd (u : ℝ) : 0 ≤ max 0 (min (u - C_A) (t - C_A)) ∧
            max 0 (min (u - C_A) (t - C_A)) ≤ t - C_A :=
          ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hbd x).1, (hbd x).2, (hbd y).1, (hbd y).2]
    have hg_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hA_lim) g
    have hg_zero : ∀ k, ∫ x : ℝ, g x ∂((A k).spectralMeasure (hA_psd k).isHermitian :
        Measure ℝ) = 0 := fun k ↦ by
      rw [Matrix.integral_spectralMeasure]
      have hsum0 : ∑ i : Fin (p k), g ((hA_psd k).isHermitian.eigenvalues i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hle := (eigenvalues_le_l2_opNorm_of_posSemidef (hA_psd k) i).trans (hA_norm k)
          change max 0 (min ((hA_psd k).isHermitian.eigenvalues i - C_A) (t - C_A)) = 0
          exact max_eq_left ((min_le_left _ _).trans (by linarith))
      rw [hsum0, smul_zero]
    simp_rw [hg_zero] at hg_lim
    rw [ProbabilityMeasure.coe_mk] at hg_lim
    have hint0 : ∫ x : ℝ, g x ∂H = 0 := tendsto_nhds_unique hg_lim tendsto_const_nhds
    have hg_pos : 0 < g t := by
      change 0 < max 0 (min (t - C_A) (t - C_A))
      rw [min_self, max_eq_right (by linarith)]; linarith
    have hpos : 0 < ∫ x : ℝ, g x ∂H := by
      have := hH.isProbabilityMeasure
      let S := {x : ℝ | g t / 2 < g x}
      have hS_open : IsOpen S := isOpen_lt continuous_const g.continuous
      have hS_pos : 0 < H.real S := ENNReal.toReal_pos
        ((Measure.mem_support_iff_forall t).mp ht S
          (hS_open.mem_nhds (by change g t / 2 < g t; linarith))).ne' (measure_ne_top H S)
      have hle : H.real S * (g t / 2) ≤ ∫ x : ℝ, g x ∂H := by
        rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hS_open.measurableSet]
        refine integral_mono ((integrable_const _).indicator hS_open.measurableSet)
          (g.integrable H) fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]; exact le_of_lt hx
        · rw [indicator_of_notMem hx]; exact le_max_left _ _
      linarith [mul_pos hS_pos (half_pos hg_pos)]
    linarith
  rw [upperSupportEdge_def]
  exact csSup_le hH.support_nonempty h1

private lemma tendsto_detTwoResTrace_of_tendsto_beta {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {c C_A : ℝ} (hS : IsMarchenkoPasturSchedule p n c) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {b : ℕ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (hb_im : ∀ᶠ k in atTop, (b k).im ≤ 0)
    (hb_lim : Tendsto b atTop (𝓝 (-z * generalizedCompanionMPStieltjes c H z))) :
    Tendsto
      (fun k ↦ ((n k : ℂ)⁻¹) *
        (ofRealMat (A k) * (b k • ofRealMat (A k) - z • 1)⁻¹ *
          ofRealMat (A k) * (b k • ofRealMat (A k) - z • 1)⁻¹).trace)
      atTop
      (𝓝 ((c : ℂ) * (z ^ 2)⁻¹ *
        ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * generalizedCompanionMPStieltjes c H z)) ^ 2 ∂H)) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  set v := generalizedCompanionMPStieltjes c H z
  set b₀ := -z * v
  have hb₀_im : b₀.im ≤ 0 :=
    le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hb_lim) hb_im
  let clamp (t : ℝ) : ℝ := min (max t 0) C_A
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) C_A :=
    ⟨le_min (le_max_right t 0) hCA, min_le_right _ _⟩
  have hden_ge (w : ℂ) (hw : w.im ≤ 0) (t : ℝ) (ht : 0 ≤ t) : z.im ≤ ‖w * (t : ℂ) - z‖ := by
    have him : z.im ≤ -(w * (t : ℂ) - z).im := by
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, mul_zero]
      nlinarith
    exact him.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
  let f₀ : ℝ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ ↦ ((clamp t : ℂ) / (b₀ * (clamp t : ℂ) - z)) ^ 2,
      ((Complex.continuous_ofReal.comp hclamp_cont).div
        ((continuous_const.mul (Complex.continuous_ofReal.comp hclamp_cont)).sub continuous_const)
        fun t h0 ↦ by
          change b₀ * (clamp t : ℂ) - z = 0 at h0
          have := hden_ge b₀ hb₀_im (clamp t) (hclamp_mem t).1
          rw [h0, norm_zero] at this; linarith).pow 2⟩
    (2 * (C_A / z.im) ^ 2) fun t₁ t₂ ↦ by
      have hbd (t : ℝ) : ‖((clamp t : ℂ) / (b₀ * (clamp t : ℂ) - z)) ^ 2‖ ≤ (C_A / z.im) ^ 2 := by
        rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hclamp_mem t).1]
        exact pow_le_pow_left₀ (div_nonneg (hclamp_mem t).1 (norm_nonneg _))
          (div_le_div₀ hCA (hclamp_mem t).2 hz (hden_ge b₀ hb₀_im _ (hclamp_mem t).1)) 2
      dsimp only [ContinuousMap.coe_mk]
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbd t₁, hbd t₂])
  have hf₀_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hA_lim f₀
  have hH_ub : upperSupportEdge H ≤ C_A :=
    upperSupportEdge_le_of_tendsto_spectralMeasure hA_psd hA_norm hH hA_lim
  have hf₀_H : ∫ t : ℝ, f₀ t ∂H =
      (z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H := by
    rw [← integral_const_mul]
    refine integral_congr_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_
    have hct : clamp t = t := by
      dsimp only [clamp]; rw [max_eq_left ht.1, min_eq_left (ht.2.trans hH_ub)]
    change ((clamp t : ℂ) / (b₀ * (clamp t : ℂ) - z)) ^ 2 = _
    rw [hct]
    have hfac : b₀ * (t : ℂ) - z = -z * (1 + (t : ℂ) * v) := by dsimp only [b₀]; ring
    rw [hfac]
    have h1tv : 1 + (t : ℂ) * v ≠ 0 := fun h0 ↦ by
      have h1 := hden_ge b₀ hb₀_im t ht.1
      rw [hfac, h0, mul_zero, norm_zero] at h1; linarith
    field_simp [hz0, h1tv]
  rw [ProbabilityMeasure.coe_mk, hf₀_H] at hf₀_lim
  let I_k (k : ℕ) : ℂ := ∫ t : ℝ, ((t : ℂ) / (b k * (t : ℂ) - z)) ^ 2
    ∂((A k).spectralMeasure (hA_psd k).isHermitian : Measure ℝ)
  have hI_diff : Tendsto (fun k ↦ I_k k - ∫ t : ℝ, f₀ t
      ∂((A k).spectralMeasure (hA_psd k).isHermitian : Measure ℝ)) atTop (𝓝 0) := by
    have hdom_b : Tendsto (fun k ↦ 2 * C_A ^ 3 / z.im ^ 3 * ‖b k - b₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hb_lim).const_mul (2 * C_A ^ 3 / z.im ^ 3)
    refine squeeze_zero_norm' ?_ hdom_b
    filter_upwards [hb_im] with k hbk_im
    dsimp only [I_k]
    rw [Matrix.integral_spectralMeasure, Matrix.integral_spectralMeasure, ← smul_sub,
      ← Finset.sum_sub_distrib, Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hterm : ∀ i : Fin (p k),
        ‖(((hA_psd k).isHermitian.eigenvalues i : ℂ) /
            (b k * ((hA_psd k).isHermitian.eigenvalues i : ℂ) - z)) ^ 2 -
          f₀ ((hA_psd k).isHermitian.eigenvalues i)‖ ≤
        2 * C_A ^ 3 / z.im ^ 3 * ‖b k - b₀‖ := fun i ↦ by
      set t := (hA_psd k).isHermitian.eigenvalues i
      have ht0 : 0 ≤ t := (hA_psd k).eigenvalues_nonneg i
      have htC : t ≤ C_A := (eigenvalues_le_l2_opNorm_of_posSemidef (hA_psd k) i).trans (hA_norm k)
      have hct : clamp t = t := by dsimp only [clamp]; rw [max_eq_left ht0, min_eq_left htC]
      change ‖((t : ℂ) / (b k * (t : ℂ) - z)) ^ 2 -
          ((clamp t : ℂ) / (b₀ * (clamp t : ℂ) - z)) ^ 2‖ ≤ _
      rw [hct]
      set u₁ : ℂ := (t : ℂ) / (b k * (t : ℂ) - z)
      set u₂ : ℂ := (t : ℂ) / (b₀ * (t : ℂ) - z)
      have hd1 : z.im ≤ ‖b k * (t : ℂ) - z‖ := hden_ge (b k) hbk_im t ht0
      have hd2 : z.im ≤ ‖b₀ * (t : ℂ) - z‖ := hden_ge b₀ hb₀_im t ht0
      have hd1_ne : b k * (t : ℂ) - z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd1; linarith
      have hd2_ne : b₀ * (t : ℂ) - z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd2; linarith
      have hu1 : ‖u₁‖ ≤ C_A / z.im := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact div_le_div₀ hCA htC hz hd1
      have hu2 : ‖u₂‖ ≤ C_A / z.im := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact div_le_div₀ hCA htC hz hd2
      have hsub : u₁ - u₂ =
          -(t : ℂ) ^ 2 * (b k - b₀) / ((b k * (t : ℂ) - z) * (b₀ * (t : ℂ) - z)) := by
        dsimp only [u₁, u₂]; rw [div_sub_div _ _ hd1_ne hd2_ne]; congr 1; ring
      have hsub_bd : ‖u₁ - u₂‖ ≤ C_A ^ 2 * ‖b k - b₀‖ / z.im ^ 2 := by
        rw [hsub, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht0, norm_mul]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 htC 2) (norm_nonneg _))
          (sq_pos_of_pos hz) (by rw [sq]; exact mul_le_mul hd1 hd2 hz.le (norm_nonneg _))
      calc ‖u₁ ^ 2 - u₂ ^ 2‖ = ‖(u₁ - u₂) * (u₁ + u₂)‖ := by ring_nf
        _ = ‖u₁ - u₂‖ * ‖u₁ + u₂‖ := norm_mul _ _
        _ ≤ (C_A ^ 2 * ‖b k - b₀‖ / z.im ^ 2) * (2 * (C_A / z.im)) :=
            mul_le_mul hsub_bd ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
              (by positivity)
        _ = 2 * C_A ^ 3 / z.im ^ 3 * ‖b k - b₀‖ := by ring
    have hsum_le : ‖∑ i : Fin (p k), ((((hA_psd k).isHermitian.eigenvalues i : ℂ) /
          (b k * ((hA_psd k).isHermitian.eigenvalues i : ℂ) - z)) ^ 2 -
          f₀ ((hA_psd k).isHermitian.eigenvalues i))‖ ≤
        (p k : ℝ) * (2 * C_A ^ 3 / z.im ^ 3 * ‖b k - b₀‖) := by
      refine (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp_pos : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
    calc (p k : ℝ)⁻¹ * ‖_‖
        ≤ (p k : ℝ)⁻¹ * ((p k : ℝ) * (2 * C_A ^ 3 / z.im ^ 3 * ‖b k - b₀‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * C_A ^ 3 / z.im ^ 3 * ‖b k - b₀‖ := by field_simp [hp_pos.ne']
  have hI_lim : Tendsto I_k atTop
      (𝓝 ((z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H)) := by
    simpa only [sub_add_cancel, zero_add] using hI_diff.add hf₀_lim
  have hrat_C : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ))) atTop (𝓝 (c : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hS.tendsto_aspectRatio
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using h1
  have hprod := hrat_C.mul hI_lim
  rw [← mul_assoc] at hprod
  refine hprod.congr' ?_
  filter_upwards [hb_im] with k hbk_im
  have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
  have hn0 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
  dsimp only [I_k]
  rw [trace_mul_inv_smul_ofRealMat_sub_smul_one_sq (hA_psd k) hz hbk_im,
    Matrix.integral_spectralMeasure, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, ← mul_assoc]
  congr 1; field_simp [hp0, hn0]

/-- **Expected two-resolvent trace limit on `ℂ⁺`** for bounded standardized arrays `W k`:
`p_k⁻¹ 𝔼[tr((A_k R(W_k, z))²)] → twoResolventLimit c H z`. -/
theorem tendsto_integral_twoResolventTrace_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {c M₄ C_A : ℝ} (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ (p k : ℂ)⁻¹ *
        ∫ ω, ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z) ^ 2).trace ∂P)
      atTop (𝓝 (twoResolventLimit c H z)) := by
  have hc := hS.aspectRatio_pos
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  set v := generalizedCompanionMPStieltjes c H z
  set b₀ := -z * v
  have hb_lim : Tendsto (fun k ↦ detBeta P (A k) (W k) z) atTop (𝓝 b₀) :=
    (tendsto_detBeta_and_companionStieltjes_of_bounded hS hM4 hA_psd hA_norm hH hA_lim hW hz).1
  have hb_im : ∀ᶠ k in atTop, (detBeta P (A k) (W k) z).im ≤ 0 :=
    hW.mono fun k hWk ↦ (detBeta_spec (hA_psd k) hWk.1.aemeasurable hz).2.2.1
  let b (k : ℕ) : ℂ := detBeta P (A k) (W k) z
  let D (k : ℕ) : Matrix (Fin (p k)) (Fin (p k)) ℂ := detResolvent P (A k) (W k) z
  let y_det (k : ℕ) : ℂ := ((n k : ℂ)⁻¹) *
    (ofRealMat (A k) * D k * ofRealMat (A k) * D k).trace
  let J_b (k : ℕ) : ℂ := (b k) ^ 2 * y_det k
  let T (k : ℕ) : ℂ := ((n k : ℂ)⁻¹) *
    ∫ ω, (ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z *
      ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z).trace ∂P
  have hres_zero : Tendsto (fun k ↦ (1 - J_b k) * T k - y_det k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_twoResErr_zero' hS hM4 hCA hA_norm hz)
    filter_upwards [hW] with k hWk
    exact norm_integral_twoResolventTrace_sub_le (hS.sampleSize_pos k) (hA_psd k) hWk
      (ofRealMat (A k)) hz
  have hy_lim : Tendsto y_det atTop
      (𝓝 ((c : ℂ) * (z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H)) :=
    (tendsto_detTwoResTrace_of_tendsto_beta hS hCA hA_psd hA_norm hH hA_lim hz hb_im hb_lim).congr
      fun k ↦ by simp only [y_det, D, detResolvent_def]
  have hJ_lim : Tendsto J_b atTop (𝓝 (silversteinJ c H v)) := by
    have h1 : Tendsto (fun k ↦ b k ^ 2 * y_det k) atTop
        (𝓝 (b₀ ^ 2 * ((c : ℂ) * (z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H))) :=
      (hb_lim.pow 2).mul hy_lim
    have heq : b₀ ^ 2 * ((c : ℂ) * (z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H) =
        silversteinJ c H v := by
      rw [silversteinJ_eq_mul_integral_sq]
      dsimp only [b₀]
      field_simp [hz0]
    rwa [heq] at h1
  have h1mJ_ne : 1 - silversteinJ c H v ≠ 0 := fun h0 ↦ by
    have hlt := norm_silversteinJ_lt_one hc.le hH hz
    have h1 : silversteinJ c H v = 1 := by linear_combination -h0
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1mJ_lim : Tendsto (fun k ↦ 1 - J_b k) atTop (𝓝 (1 - silversteinJ c H v)) :=
    tendsto_const_nhds.sub hJ_lim
  have hT_lim : Tendsto T atTop (𝓝 ((c : ℂ) * twoResolventLimit c H z)) := by
    have hnum_lim : Tendsto (fun k ↦ (1 - J_b k) * T k) atTop
        (𝓝 ((c : ℂ) * (z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H)) := by
      have hadd := hres_zero.add hy_lim
      rw [zero_add] at hadd
      exact hadd.congr fun k ↦ sub_add_cancel _ _
    have hdiv := hnum_lim.div h1mJ_lim h1mJ_ne
    have hlim_eq : ((c : ℂ) * (z ^ 2)⁻¹ * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * v)) ^ 2 ∂H) /
        (1 - silversteinJ c H v) = (c : ℂ) * twoResolventLimit c H z := by
      rw [twoResolventLimit_def]; ring
    rw [hlim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [h1mJ_lim.eventually_ne h1mJ_ne] with k hk
    exact mul_div_cancel_left₀ (T k) hk
  have hrat_C : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ))) atTop (𝓝 (c : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hS.tendsto_aspectRatio
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using h1
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hfinal := (hrat_C.inv₀ hc0).mul hT_lim
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at hfinal
  refine hfinal.congr fun k ↦ ?_
  have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
  have hn0 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
  have hcoef : ((p k : ℂ) / (n k : ℂ))⁻¹ * (n k : ℂ)⁻¹ = (p k : ℂ)⁻¹ := by field_simp [hp0, hn0]
  have hint_eq : ∫ ω, (ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z *
        ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z).trace ∂P =
      ∫ ω, ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z) ^ 2).trace ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [sq, Matrix.mul_assoc])
  dsimp only [T]
  rw [← mul_assoc, hcoef, hint_eq]

private def twoResOfCols {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (z : ℂ)
    (cols : Fin n → Fin p → ℝ) : ℂ :=
  ((n : ℂ)⁻¹) * ((ofRealMat A * anisotropicResolvent A (ofCols cols) z) ^ 2).trace

private lemma measurable_twoResOfCols {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (z : ℂ) :
    Measurable (twoResOfCols (n := n) A z) := by
  unfold twoResOfCols
  have hR : Measurable (fun cols : Fin n → Fin p → ℝ ↦
      anisotropicResolvent A (ofCols cols) z) :=
    (measurable_anisotropicResolvent A z).comp measurable_ofCols
  have hAR : Measurable (fun cols : Fin n → Fin p → ℝ ↦
      ofRealMat A * anisotropicResolvent A (ofCols cols) z) :=
    measurable_matMul.comp (measurable_const.prodMk hR)
  have hsq : Measurable (fun cols : Fin n → Fin p → ℝ ↦
      (ofRealMat A * anisotropicResolvent A (ofCols cols) z) ^ 2) := by
    simp_rw [sq]
    exact measurable_matMul.comp (hAR.prodMk hAR)
  have htr : Measurable (fun cols : Fin n → Fin p → ℝ ↦
      ((ofRealMat A * anisotropicResolvent A (ofCols cols) z) ^ 2).trace) :=
    Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply.comp hsq
  exact measurable_const.mul htr

private lemma norm_twoResOfCols_le {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (cols : Fin n → Fin p → ℝ) :
    ‖twoResOfCols A z cols‖ ≤ ((p : ℝ) / (n : ℝ)) * (C / z.im) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [twoResOfCols]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold twoResOfCols
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hAR : ‖ofRealMat A * anisotropicResolvent A (ofCols cols) z‖ ≤ C / z.im := by
    rw [div_eq_mul_inv]
    exact (Matrix.l2_opNorm_mul _ _).trans <|
      mul_le_mul ((l2_opNorm_ofRealMat_le A).trans hA)
        (l2_opNorm_anisotropicResolvent_le A _ hz) (norm_nonneg _) hC
  have hsq : ‖(ofRealMat A * anisotropicResolvent A (ofCols cols) z) ^ 2‖ ≤ (C / z.im) ^ 2 := by
    rw [sq, sq]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hAR hAR (norm_nonneg _) (by positivity))
  have htr := (Matrix.norm_trace_le_card_mul_l2_opNorm
    ((ofRealMat A * anisotropicResolvent A (ofCols cols) z) ^ 2)).trans
    (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  rw [Fintype.card_fin] at htr
  calc (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (C / z.im) ^ 2) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = ((p : ℝ) / (n : ℝ)) * (C / z.im) ^ 2 := by ring

private lemma norm_twoResOfCols_sub_le {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C)
    {cols cols' : Fin n → Fin p → ℝ} {j : Fin n} (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    ‖twoResOfCols A z cols - twoResOfCols A z cols'‖ ≤ 4 * C ^ 2 / ((n : ℝ) * z.im ^ 2) := by
  by_cases hn : n = 0
  · subst hn; simp [twoResOfCols]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hzero : zeroColP (ofCols cols) j = zeroColP (ofCols cols') j := by
    ext i k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hagree k hk]
  set R₁ := anisotropicResolvent A (ofCols cols) z
  set R₂ := anisotropicResolvent A (ofCols cols') z
  set Rj := anisotropicLeaveOneOutResolvent A (ofCols cols) j z
  have hRj_eq : anisotropicLeaveOneOutResolvent A (ofCols cols') j z = Rj := by
    simp [anisotropicLeaveOneOutResolvent_def, Rj, hzero]
  have h1 := norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le A (ofCols cols)
    (ofRealMat A) (ofRealMat A) j hz
  have h2 := norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le A (ofCols cols')
    (ofRealMat A) (ofRealMat A) j hz
  rw [hRj_eq] at h2
  have hAℂ : ‖ofRealMat A‖ ≤ C := (l2_opNorm_ofRealMat_le A).trans hA
  have h1' : ‖(ofRealMat A * (R₁ * ofRealMat A * R₁ - Rj * ofRealMat A * Rj)).trace‖ ≤
      2 * C ^ 2 / z.im ^ 2 :=
    h1.trans (by rw [show 2 * C ^ 2 = 2 * C * C by ring]; gcongr)
  have h2' : ‖(ofRealMat A * (R₂ * ofRealMat A * R₂ - Rj * ofRealMat A * Rj)).trace‖ ≤
      2 * C ^ 2 / z.im ^ 2 :=
    h2.trans (by rw [show 2 * C ^ 2 = 2 * C * C by ring]; gcongr)
  have hdiff : ((ofRealMat A * R₁) ^ 2).trace - ((ofRealMat A * R₂) ^ 2).trace =
      (ofRealMat A * (R₁ * ofRealMat A * R₁ - Rj * ofRealMat A * Rj)).trace -
        (ofRealMat A * (R₂ * ofRealMat A * R₂ - Rj * ofRealMat A * Rj)).trace := by
    simp only [sq, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]; ring
  unfold twoResOfCols
  rw [← mul_sub, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖_‖
      ≤ (n : ℝ)⁻¹ * (2 * C ^ 2 / z.im ^ 2 + 2 * C ^ 2 / z.im ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1' h2')) (by positivity)
    _ = 4 * C ^ 2 / ((n : ℝ) * z.im ^ 2) := by field_simp [hn_pos.ne', hz.ne']; ring

private lemma exp_neg_le_two_div_sq'' {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hsq : x ^ 2 / 2 ≤ Real.exp x := by linarith
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = 2 / x ^ 2 := by field_simp

private lemma measureReal_norm_twoResOfCols_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin p) (Fin p) ℝ) {W : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ C : ℝ}
    (hW : IsStandardizedFourthMomentMatrix W P M₄) {z : ℂ} (hz : 0 < z.im) (hC : 0 < C)
    (hA : ‖A‖ ≤ C) {ε : ℝ} (hε : 0 ≤ ε) :
    let g : Ω → ℂ := fun ω ↦ twoResOfCols A z (fun j i ↦ W ω i j)
    P.real {ω | ε ≤ ‖g ω - ∫ ω', g ω' ∂P‖} ≤
      4 * Real.exp (-(n : ℝ) * z.im ^ 4 * ε ^ 2 / (16 * C ^ 4)) := by
  intro g
  have hcol := iIndepFun_columns hW
  have hcol_meas : ∀ j : Fin n, AEMeasurable (fun ω (i : Fin p) ↦ W ω i j) P :=
    fun j ↦ aemeasurable_pi_iff.2 fun i ↦ hW.aemeasurable_entry i j
  have hg_meas : AEStronglyMeasurable g P :=
    ((measurable_twoResOfCols A z).comp_aemeasurable (aemeasurable_cols hW)).aestronglyMeasurable
  have hg_int : Integrable g P :=
    (integrable_const (((p : ℝ) / (n : ℝ)) * (C / z.im) ^ 2)).mono' hg_meas
      (.of_forall fun ω ↦ norm_twoResOfCols_le A hz hC.le hA _)
  have hre_int : (∫ ω', g ω' ∂P).re = ∫ ω', (g ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm hg_int).symm
  have him_int : (∫ ω', g ω' ∂P).im = ∫ ω', (g ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm hg_int).symm
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hincl : {ω | ε ≤ ‖g ω - ∫ ω', g ω' ∂P‖} ⊆
      {ω | δ ≤ |(g ω).re - ∫ ω', (g ω').re ∂P|} ∪
        {ω | δ ≤ |(g ω).im - ∫ ω', (g ω').im ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    have hnorm_sq : ‖g ω - ∫ ω', g ω' ∂P‖ ^ 2 =
        ((g ω).re - ∫ ω', (g ω').re ∂P) ^ 2 + ((g ω).im - ∫ ω', (g ω').im ∂P) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hre_int, him_int, sq, sq]
    linarith [hsq _ hlt.1, hsq _ hlt.2, sq_le_sq' (by linarith) hω]
  let c : Fin n → ℝ := fun _ ↦ 4 * C ^ 2 / ((n : ℝ) * z.im ^ 2)
  have hre_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(twoResOfCols A z x).re - (twoResOfCols A z x').re| ≤ c j := fun j x x' h ↦ by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (norm_twoResOfCols_sub_le A hz hC.le hA h)
  have him_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(twoResOfCols A z x).im - (twoResOfCols A z x').im| ≤ c j := fun j x x' h ↦ by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (norm_twoResOfCols_sub_le A hz hC.le hA h)
  have hre := hcol.measureReal_abs_sub_integral_ge_le_of_bounded_differences hcol_meas
    (Complex.continuous_re.measurable.comp (measurable_twoResOfCols A z)) c hre_bd hδ
  have him := hcol.measureReal_abs_sub_integral_ge_le_of_bounded_differences hcol_meas
    (Complex.continuous_im.measurable.comp (measurable_twoResOfCols A z)) c him_bd hδ
  have hexp : -δ ^ 2 / (2 * ∑ j : Fin n, (c j / 2) ^ 2) =
      -(n : ℝ) * z.im ^ 4 * ε ^ 2 / (16 * C ^ 4) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [δ, c]
    rw [div_pow, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn0, hz.ne', hC.ne']
    ring
  rw [hexp] at hre him
  change P.real {ω | δ ≤ |(g ω).re - ∫ ω', (g ω').re ∂P|} ≤ _ at hre
  change P.real {ω | δ ≤ |(g ω).im - ∫ ω', (g ω').im ∂P|} ≤ _ at him
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Almost-sure McDiarmid fluctuation vanishing** for the normalized two-resolvent trace
`n_k⁻¹ tr((A_k R(W_k, z))²)` on `ℂ⁺` under `∑_k (n k)⁻² < ∞`. -/
theorem ae_tendsto_twoResOfCols_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (hCA : 0 ≤ C_A) (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hW : ∀ᶠ k in atTop, IsStandardizedFourthMomentMatrix (W k) P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦
        ((n k : ℂ)⁻¹) * ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z) ^ 2).trace -
        ∫ ω', ((n k : ℂ)⁻¹) *
          ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω') z) ^ 2).trace ∂P)
      atTop (𝓝 0) := by
  let C₁ : ℝ := C_A + 1
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; linarith
  let g (k : ℕ) (ω : Ω) : ℂ := twoResOfCols (A k) z (fun j i ↦ W k ω i j)
  let Δ (k : ℕ) (ω : Ω) : ℝ := ‖g k ω - ∫ ω', g k ω' ∂P‖
  have hbc (r : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Δ k ω < (r + 1 : ℝ)⁻¹ := by
    let ε : ℝ := (r + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let α : ℝ := z.im ^ 4 * ε ^ 2 / (16 * C₁ ^ 4)
    have hα : 0 < α := by positivity
    have hsum_real : Summable (fun k ↦ P.real {ω | ε ≤ Δ k ω}) := by
      refine Summable.of_norm_bounded_eventually (g := fun k ↦ (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹)
        (hsum.mul_left _) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hW] with k hWk
      rw [Real.norm_of_nonneg measureReal_nonneg]
      have htail := measureReal_norm_twoResOfCols_sub_mean_ge_le (hS.sampleSize_pos k) (A k) hWk hz
        hC₁ ((hA_norm k).trans (by dsimp only [C₁]; linarith)) hε.le
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      have hexp_eq : -(n k : ℝ) * z.im ^ 4 * ε ^ 2 / (16 * C₁ ^ 4) = -(α * (n k : ℝ)) := by
        dsimp only [α]; ring
      calc P.real {ω | ε ≤ Δ k ω}
          ≤ 4 * Real.exp (-(n k : ℝ) * z.im ^ 4 * ε ^ 2 / (16 * C₁ ^ 4)) := htail
        _ = 4 * Real.exp (-(α * (n k : ℝ))) := by rw [hexp_eq]
        _ ≤ 4 * (2 / (α * (n k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_neg_le_two_div_sq'' (mul_pos hα hn_pos)) (by norm_num)
        _ = (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹ := by field_simp [hα.ne', hn_pos.ne']; ring
    have htsum : (∑' k, P {ω | ε ≤ Δ k ω}) ≠ ∞ := by
      have heq : (fun k ↦ P {ω | ε ≤ Δ k ω}) = fun k ↦ ENNReal.ofReal (P.real {ω | ε ≤ Δ k ω}) :=
        funext fun k ↦ (ofReal_measureReal (s := {ω | ε ≤ Δ k ω})).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with _ hω using
      hω.mono fun _ hk ↦ lt_of_not_ge hk
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨r, hr⟩ := exists_nat_gt δ⁻¹
  have hr_lt : (r + 1 : ℝ)⁻¹ < δ := (inv_lt_comm₀ hδ (by positivity)).1 (hr.trans (by linarith))
  filter_upwards [hω r] with k hk
  have hofCols (ω' : Ω) : ofCols (fun j i ↦ W k ω' i j) = W k ω' := rfl
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), Δ, g, twoResOfCols, hofCols] using
    hk.trans hr_lt

end BoundedTwoResolvent

end ProbabilityTheory
