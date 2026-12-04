/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinStability

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Edge Analyticity, Real-Axis Inversion, and Uniform Edge Regularity

This file extends the generalized companion Marchenko–Pastur Stieltjes transform across the real
axis strictly past the bulk edge `generalizedMPBulkEdge c H`, establishes exact real-axis inversion
against `silversteinPsi`, and proves uniform edge regularity and non-vanishing of `1 + t m_k^0(z)`
and `1 - J_k^0(z)` along weakly convergent population spectral measures bounded by
`upperSupportEdge H`.

## Main definitions

* `ProbabilityTheory.companionStieltjesExt`: analytic extension `∫ s, (s - z)⁻¹ ∂μ_comp` of
  `generalizedCompanionMPStieltjes`.
* `ProbabilityTheory.silversteinJ`: Silverstein contraction factor
  `c * ∫ t, (t m / (1 + t m)) ^ 2 ∂H`.

## Main results

* `ProbabilityTheory.companionStieltjesExt_silversteinPsi_eq`: exact real-axis identity
  `companionStieltjesExt c H (silversteinPsi c H x) = -x⁻¹` for `x > silversteinSpikeThreshold c H`.
* `ProbabilityTheory.exists_silversteinPsi_eq_of_gt_bulkEdge`: surjectivity of `silversteinPsi c H`
  onto `(generalizedMPBulkEdge c H, ∞)`.
* `ProbabilityTheory.exists_edge_window_uniform_bounds`: uniform holomorphicity, realness, norm
  bounds, and non-vanishing of `1 + t m_k^0(z)` and `1 - J_k^0(z)` on a neighborhood of
  `[a₀, b₀] × [0, η₀]`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix ComplexConjugate BigOperators BoundedContinuousFunction
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Analytic extension of compactly supported resolvent transforms -/

section CompanionExtension

/-- Analytic extension of the companion Marchenko–Pastur Stieltjes transform
`∫ s, (s - z)⁻¹ ∂(generalizedCompanionMPMeasure c H)`. -/
def companionStieltjesExt (c : ℝ) (H : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂generalizedCompanionMPMeasure c H

/-- Definitional formula for `companionStieltjesExt`. -/
theorem companionStieltjesExt_def (c : ℝ) (H : Measure ℝ) (z : ℂ) :
    companionStieltjesExt c H z =
      ∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂generalizedCompanionMPMeasure c H := rfl

/-- On `ℂ⁺`, `companionStieltjesExt` coincides with `generalizedCompanionMPStieltjes`. -/
theorem companionStieltjesExt_eq_of_im_pos {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    companionStieltjesExt c H z = generalizedCompanionMPStieltjes c H z := by
  simpa [companionStieltjesExt_def, resolventTransform_apply, resolvent] using
    resolventTransform_generalizedCompanionMPMeasure hc hH hz

/-- The upper support edge of `generalizedCompanionMPMeasure c H` is at most
`generalizedMPBulkEdge c H`. -/
theorem upperSupportEdge_generalizedCompanionMPMeasure_le_generalizedMPBulkEdge
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) :
    upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ generalizedMPBulkEdge c H := by
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  rw [generalizedMPBulkEdge_def]
  refine le_csInf ⟨silversteinPsi c H (silversteinSpikeThreshold c H + 1),
      ⟨silversteinSpikeThreshold c H + 1, by simp, rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  have hx_gt : upperSupportEdge H < x :=
    (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx
  have hJ : c * ∫ t : ℝ, (t / (x - t)) ^ 2 ∂H < 1 := by
    have hsq : ∀ t : ℝ, (t / (t - x)) ^ 2 = (t / (x - t)) ^ 2 := fun t ↦ by
      rw [← neg_sub x t, div_neg, neg_sq]
    have h1 := silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH hc hx
    rw [silversteinThresholdIntegral_def] at h1
    simpa [hsq] using h1
  have hsub := support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one hc hH hx_gt hJ
  rw [upperSupportEdge_def]
  refine csSup_le hμb.support_nonempty fun s hs ↦ ?_
  simpa [silversteinPsi_def] using (hsub hs).2

/-- For any compactly supported nonnegative probability measure `μ`, the resolvent transform
`z ↦ ∫ s, (s - z)⁻¹ ∂μ` is holomorphic on the right half-plane `{z | upperSupportEdge μ < z.re}`. -/
theorem differentiableOn_resolventTransform_rightHalf {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂μ)
      {z : ℂ | upperSupportEdge μ < z.re} := by
  have := hμ.isProbabilityMeasure
  intro z₀ hz₀
  set δ : ℝ := (z₀.re - upperSupportEdge μ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz₀)
  have hball_re : ∀ z ∈ Metric.ball z₀ δ, upperSupportEdge μ + δ ≤ z.re := fun z hz ↦ by
    have hre : |z.re - z₀.re| < δ := by
      have h1 := Complex.abs_re_le_norm (z - z₀)
      have hz' : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      simpa [Complex.sub_re] using h1.trans_lt hz'
    have h1 := (abs_lt.mp hre).1
    dsimp only [δ] at h1 ⊢; linarith
  have hnorm_ge : ∀ s ∈ Icc (0 : ℝ) (upperSupportEdge μ), ∀ z ∈ Metric.ball z₀ δ,
      δ ≤ ‖(s : ℂ) - z‖ := fun s hs z hz ↦ by
    have hre : δ ≤ z.re - s := by linarith [hball_re z hz, hs.2]
    have h1 : |((s : ℂ) - z).re| ≤ ‖(s : ℂ) - z‖ := Complex.abs_re_le_norm _
    have h2 : ((s : ℂ) - z).re = s - z.re := by simp
    rw [h2, ← neg_sub, abs_neg, abs_of_pos (lt_of_lt_of_le hδ hre)] at h1
    exact hre.trans h1
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) μ := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hδ) fun z _ ↦ ?_
    exact ((Complex.continuous_ofReal.measurable.sub measurable_const).inv).aestronglyMeasurable
  have hF_int : Integrable (fun s : ℝ ↦ ((s : ℂ) - z₀)⁻¹) μ :=
    hμ.integrable_of_continuousOn <| ContinuousOn.inv₀
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const) fun s hs h ↦ by
        have h1 := hnorm_ge s hs z₀ (Metric.mem_ball_self hδ)
        rw [h, norm_zero] at h1; linarith
  have hF'_meas : AEStronglyMeasurable (fun s : ℝ ↦ ((s : ℂ) - z₀)⁻¹ ^ 2) μ :=
    (((Complex.continuous_ofReal.measurable.sub measurable_const).inv).pow_const
      2).aestronglyMeasurable
  have h_bound : ∀ᵐ s : ℝ ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖((s : ℂ) - z)⁻¹ ^ 2‖ ≤ δ⁻¹ ^ 2 :=
    hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs z hz ↦ by
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hδ (hnorm_ge s hs z hz)) 2
  have h_diff : ∀ᵐ s : ℝ ∂μ, ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w : ℂ ↦ ((s : ℂ) - w)⁻¹) (((s : ℂ) - z)⁻¹ ^ 2) z :=
    hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs z hz ↦ by
      have hne : (s : ℂ) - z ≠ 0 := fun h ↦ by
        have h1 := hnorm_ge s hs z hz; rw [h, norm_zero] at h1; linarith
      have h1 : HasDerivAt (fun w : ℂ ↦ (s : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (s : ℂ)
      have h2 := h1.fun_inv hne
      have hderiv : -(-1 : ℂ) / ((s : ℂ) - z) ^ 2 = ((s : ℂ) - z)⁻¹ ^ 2 := by
        rw [neg_neg, one_div, inv_pow]
      exact hderiv ▸ h2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

/-- Real-axis value of the resolvent transform. -/
theorem resolventTransform_ofReal_eq (μ : Measure ℝ) (x : ℝ) :
    ∫ s : ℝ, ((s : ℂ) - (x : ℂ))⁻¹ ∂μ = ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ) := by
  have hrew : (fun s : ℝ ↦ ((s : ℂ) - (x : ℂ))⁻¹) = fun s : ℝ ↦ (((s - x)⁻¹ : ℝ) : ℂ) :=
    funext fun s ↦ by push_cast; rfl
  rw [hrew, integral_complex_ofReal]

/-- Norm bound `‖∫ s, (s - z)⁻¹ ∂μ‖ ≤ δ⁻¹` for `upperSupportEdge μ + δ ≤ z.re`. -/
theorem norm_resolventTransform_le_of_re_ge {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : upperSupportEdge μ + δ ≤ z.re) :
    ‖∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂μ‖ ≤ δ⁻¹ := by
  have := hμ.isProbabilityMeasure
  have hbd : ∀ᵐ s : ℝ ∂μ, ‖((s : ℂ) - z)⁻¹‖ ≤ δ⁻¹ :=
    hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦ by
      have hre : δ ≤ z.re - s := by linarith [hs.2]
      have hnorm : δ ≤ ‖(s : ℂ) - z‖ := by
        have h1 := Complex.abs_re_le_norm ((s : ℂ) - z)
        have h2 : ((s : ℂ) - z).re = s - z.re := by simp
        rw [h2, ← neg_sub, abs_neg, abs_of_pos (lt_of_lt_of_le hδ hre)] at h1
        exact hre.trans h1
      rw [norm_inv]; exact inv_anti₀ hδ hnorm
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbd

/-- Lipschitz bound `‖m(z₁) - m(z₂)‖ ≤ δ⁻² * ‖z₁ - z₂‖` on `{z | upperSupportEdge μ + δ ≤ z.re}`. -/
theorem norm_resolventTransform_sub_le_of_re_ge {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) {z₁ z₂ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz₁ : upperSupportEdge μ + δ ≤ z₁.re) (hz₂ : upperSupportEdge μ + δ ≤ z₂.re) :
    ‖(∫ s : ℝ, ((s : ℂ) - z₁)⁻¹ ∂μ) - ∫ s : ℝ, ((s : ℂ) - z₂)⁻¹ ∂μ‖ ≤
      δ⁻¹ ^ 2 * ‖z₁ - z₂‖ := by
  have := hμ.isProbabilityMeasure
  have hge : ∀ (z : ℂ), upperSupportEdge μ + δ ≤ z.re → ∀ s ∈ Icc (0 : ℝ) (upperSupportEdge μ),
      δ ≤ ‖(s : ℂ) - z‖ := fun z hz s hs ↦ by
    have hre : δ ≤ z.re - s := by linarith [hs.2]
    have h1 := Complex.abs_re_le_norm ((s : ℂ) - z)
    have h2 : ((s : ℂ) - z).re = s - z.re := by simp
    rw [h2, ← neg_sub, abs_neg, abs_of_pos (lt_of_lt_of_le hδ hre)] at h1
    exact hre.trans h1
  have hint : ∀ (z : ℂ), upperSupportEdge μ + δ ≤ z.re →
      Integrable (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) μ := fun z hz ↦
    hμ.integrable_of_continuousOn <| ContinuousOn.inv₀
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const) fun s hs h ↦ by
        have h1 := hge z hz s hs; rw [h, norm_zero] at h1; linarith
  rw [← integral_sub (hint z₁ hz₁) (hint z₂ hz₂)]
  have hbd : ∀ᵐ s : ℝ ∂μ, ‖((s : ℂ) - z₁)⁻¹ - ((s : ℂ) - z₂)⁻¹‖ ≤ δ⁻¹ ^ 2 * ‖z₁ - z₂‖ :=
    hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦ by
      have h1 := hge z₁ hz₁ s hs
      have h2 := hge z₂ hz₂ s hs
      have hne1 : (s : ℂ) - z₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
      have hne2 : (s : ℂ) - z₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at h2; linarith
      have hid : ((s : ℂ) - z₁)⁻¹ - ((s : ℂ) - z₂)⁻¹ =
          (z₁ - z₂) * ((s : ℂ) - z₁)⁻¹ * ((s : ℂ) - z₂)⁻¹ := by
        field_simp [hne1, hne2]; ring
      rw [hid, norm_mul, norm_mul, norm_inv, norm_inv]
      have hi1 : ‖(s : ℂ) - z₁‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ h1
      have hi2 : ‖(s : ℂ) - z₂‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ h2
      calc ‖z₁ - z₂‖ * ‖(s : ℂ) - z₁‖⁻¹ * ‖(s : ℂ) - z₂‖⁻¹
          ≤ ‖z₁ - z₂‖ * δ⁻¹ * δ⁻¹ := by gcongr
        _ = δ⁻¹ ^ 2 * ‖z₁ - z₂‖ := by ring
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbd

/-- `companionStieltjesExt c H` is holomorphic on `{z | generalizedMPBulkEdge c H < z.re}`. -/
theorem differentiableOn_companionStieltjesExt {c : ℝ} {H : Measure ℝ} (hc : 0 ≤ c)
    (hH : IsCompactNonnegProbMeasure H) :
    DifferentiableOn ℂ (companionStieltjesExt c H) {z : ℂ | generalizedMPBulkEdge c H < z.re} := by
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  have hub := upperSupportEdge_generalizedCompanionMPMeasure_le_generalizedMPBulkEdge hH hc
  exact (differentiableOn_resolventTransform_rightHalf hμb).mono fun z hz ↦ hub.trans_lt hz

/-- `companionStieltjesExt c H` is real on `ℝ`. -/
theorem im_companionStieltjesExt_ofReal_eq_zero (c : ℝ) (H : Measure ℝ) (x : ℝ) :
    (companionStieltjesExt c H (x : ℂ)).im = 0 := by
  rw [companionStieltjesExt_def, resolventTransform_ofReal_eq, Complex.ofReal_im]

end CompanionExtension

/-! ### Exact real-axis inversion of `companionStieltjesExt` past the bulk edge -/

section RealAxisInversion

/-- **Exact real-axis inversion identity**: for `0 < c`, `IsCompactNonnegProbMeasure H`, and
`silversteinSpikeThreshold c H < x`,
`companionStieltjesExt c H (silversteinPsi c H x) = -x⁻¹`. -/
theorem companionStieltjesExt_silversteinPsi_eq {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : silversteinSpikeThreshold c H < x) :
    companionStieltjesExt c H (silversteinPsi c H x : ℂ) = ((-x⁻¹ : ℝ) : ℂ) := by
  set μ := generalizedMarchenkoPasturMeasure c H
  set μb := generalizedCompanionMPMeasure c H
  set y : ℝ := silversteinPsi c H x
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have := hμ.isProbabilityMeasure
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have hux : upperSupportEdge H < x :=
    (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx
  have hx_pos : 0 < x := hH.upperSupportEdge_nonneg.trans_lt hux
  have huμ_y : upperSupportEdge μ < y :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi hH hc hx
  have hy_pos : 0 < y := hμ.upperSupportEdge_nonneg.trans_lt huμ_y
  have hub_y : upperSupportEdge μb < y := by
    have h1 := upperSupportEdge_generalizedCompanionMPMeasure_le_generalizedMPBulkEdge hH hc.le
    have h2 := upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge hH hc
    linarith
  have hself := silversteinPsi_generalizedMarchenkoPasturMeasure_self hH hc hx
  have hint_sub : Integrable (fun s : ℝ ↦ (s - y)⁻¹) μ :=
    hμ.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by linarith [hs.2])
  have hint_rel : ∫ s : ℝ, s / (y - s) ∂μ = -y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1 := by
    have hcongr : ∫ s : ℝ, s / (y - s) ∂μ = ∫ s : ℝ, (-y * (s - y)⁻¹ - 1) ∂μ :=
      integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
        field_simp [sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne',
          sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne]; ring
    rw [hcongr, integral_sub (hint_sub.const_mul (-y)) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hre : c * (∫ s : ℝ, (s - y)⁻¹ ∂μ) + (c - 1) / y = -x⁻¹ := by
    rw [silversteinPsi_def, hint_rel] at hself
    have hmul : y * (1 + c * (-y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1)) = y ^ 2 / x := hself
    have h1 : 1 + c * (-y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1) = y / x := by
      have hy0 : y ≠ 0 := hy_pos.ne'
      field_simp [hy0] at hmul ⊢
      linarith
    have hy0 : y ≠ 0 := hy_pos.ne'
    have hx0 : x ≠ 0 := hx_pos.ne'
    field_simp [hy0, hx0] at h1 ⊢
    linarith
  let zseq : ℕ → ℂ := fun k ↦ (y : ℂ) + ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * I
  have hz_im : ∀ k : ℕ, 0 < (zseq k).im := fun k ↦ by
    simp only [zseq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    exact inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos k))
  have hz_tend : Tendsto zseq atTop (𝓝 (y : ℂ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by
        rw [one_div, Nat.cast_add, Nat.cast_one]
    have h1 : Tendsto (fun k : ℕ ↦ (y : ℂ) + ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * I) atTop
        (𝓝 ((y : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul
        (tendsto_const_nhds (x := I)))
    simpa [zseq] using h1
  have hopen_b : IsOpen {z : ℂ | upperSupportEdge μb < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hopen_m : IsOpen {z : ℂ | upperSupportEdge μ < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hcont_b : ContinuousAt (companionStieltjesExt c H) (y : ℂ) :=
    (differentiableOn_resolventTransform_rightHalf hμb).continuousOn.continuousAt
      (hopen_b.mem_nhds (by simpa using hub_y))
  have hcont_m : ContinuousAt (fun z : ℂ ↦ ∫ s : ℝ, ((s : ℂ) - z)⁻¹ ∂μ) (y : ℂ) :=
    (differentiableOn_resolventTransform_rightHalf hμ).continuousOn.continuousAt
      (hopen_m.mem_nhds (by simpa using huμ_y))
  have hlhs : Tendsto (fun k ↦ companionStieltjesExt c H (zseq k)) atTop
      (𝓝 (companionStieltjesExt c H (y : ℂ))) := hcont_b.tendsto.comp hz_tend
  have hrhs : Tendsto (fun k ↦ (c : ℂ) * (∫ s : ℝ, ((s : ℂ) - zseq k)⁻¹ ∂μ) +
        ((c : ℂ) - 1) / zseq k) atTop
      (𝓝 ((c : ℂ) * (∫ s : ℝ, ((s : ℂ) - (y : ℂ))⁻¹ ∂μ) + ((c : ℂ) - 1) / (y : ℂ))) :=
    ((hcont_m.tendsto.comp hz_tend).const_mul (c : ℂ)).add
      (tendsto_const_nhds.div hz_tend (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
  have heq_seq : ∀ k, companionStieltjesExt c H (zseq k) =
      (c : ℂ) * (∫ s : ℝ, ((s : ℂ) - zseq k)⁻¹ ∂μ) + ((c : ℂ) - 1) / zseq k := fun k ↦ by
    simpa [companionStieltjesExt_def, resolventTransform_apply, resolvent] using
      resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH (hz_im k)
  have hlim := tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (heq_seq k).symm)
  rw [hlim, resolventTransform_ofReal_eq]
  have hcast : ((c : ℂ) * ((∫ s : ℝ, (s - y)⁻¹ ∂μ : ℝ) : ℂ) + ((c : ℂ) - 1) / (y : ℂ)) =
      (((c * (∫ s : ℝ, (s - y)⁻¹ ∂μ) + (c - 1) / y : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, hre]

/-- **Surjectivity of `silversteinPsi c H`** from `Ioi (silversteinSpikeThreshold c H)` onto
`Ioi (generalizedMPBulkEdge c H)`. -/
theorem exists_silversteinPsi_eq_of_gt_bulkEdge {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {w : ℝ}
    (hw : generalizedMPBulkEdge c H < w) :
    ∃ x : ℝ, silversteinSpikeThreshold c H < x ∧ silversteinPsi c H x = w := by
  have := hH.isProbabilityMeasure
  rw [generalizedMPBulkEdge_def] at hw
  have hne : (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)).Nonempty :=
    ⟨silversteinPsi c H (silversteinSpikeThreshold c H + 1),
      ⟨silversteinSpikeThreshold c H + 1, by simp, rfl⟩⟩
  obtain ⟨y₁, ⟨x₁, hx₁, rfl⟩, hy₁⟩ := exists_lt_of_csInf_lt hne hw
  set x₂ : ℝ := max (x₁ + 1) (w + 1)
  have hx₁₂ : x₁ ≤ x₂ := by dsimp only [x₂]; linarith [le_max_left (x₁ + 1) (w + 1)]
  have hx₂_gt : upperSupportEdge H < x₂ :=
    ((upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx₁).trans_le hx₁₂
  have hx₂_nn : 0 ≤ x₂ := hH.upperSupportEdge_nonneg.trans hx₂_gt.le
  have hpsi₂ : w ≤ silversteinPsi c H x₂ := by
    rw [silversteinPsi_def]
    have hint_nn : 0 ≤ ∫ t : ℝ, t / (x₂ - t) ∂H :=
      integral_nonneg_of_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        div_nonneg ht.1 (sub_pos.mpr (ht.2.trans_lt hx₂_gt)).le
    have hw_le : w ≤ x₂ := by dsimp only [x₂]; linarith [le_max_right (x₁ + 1) (w + 1)]
    have hmul : 1 ≤ 1 + c * ∫ t : ℝ, t / (x₂ - t) ∂H := by nlinarith [hc.le, hint_nn]
    nlinarith
  have hsub : Icc x₁ x₂ ⊆ Ioi (upperSupportEdge H) := fun x hx ↦
    ((upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx₁).trans_le hx.1
  have hcont : ContinuousOn (silversteinPsi c H) (Icc x₁ x₂) :=
    (continuousOn_silversteinPsi hH c).mono hsub
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hx₁₂ hcont ⟨hy₁.le, hpsi₂⟩
  exact ⟨x, hx₁.trans_le hx_mem.1, hx_eq⟩

end RealAxisInversion

/-! ### Uniform edge regularity along a sequence of population spectral measures -/

section UniformEdgeRegularity

/-- Silverstein contraction factor `J(c, H, m) = c * ∫ t, (t m / (1 + t m)) ^ 2 ∂H`. -/
def silversteinJ (c : ℝ) (H : Measure ℝ) (m : ℂ) : ℂ :=
  (c : ℂ) * ∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2 ∂H

/-- Definitional formula for `silversteinJ`. -/
theorem silversteinJ_def (c : ℝ) (H : Measure ℝ) (m : ℂ) :
    silversteinJ c H m = (c : ℂ) * ∫ t : ℝ, ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2 ∂H := rfl

private lemma integral_clamped_eq {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {u : ℝ} (hu : upperSupportEdge H ≤ u) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ t : ℝ, g t ∂H = ∫ t : ℝ, g (min (max t 0) u) ∂H := by
  refine integral_congr_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_
  dsimp only
  rw [max_eq_left ht.1, min_eq_left (ht.2.trans hu)]

/-- If `c k → c₀ > 0`, `H k → H₀` weakly with `upperSupportEdge (H k) ≤ upperSupportEdge H₀`, and
`generalizedMPBulkEdge c₀ H₀ < a₀`, then eventually
`upperSupportEdge (generalizedCompanionMPMeasure (c k) (H k))` is at most
`a₀ - (a₀ - generalizedMPBulkEdge c₀ H₀) / 3`. -/
theorem eventually_upperSupportEdge_generalizedCompanionMPMeasure_lt
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_pos : 0 < c₀)
    (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℕ → Measure ℝ} {H₀ : Measure ℝ}
    (hH : ∀ k, IsCompactNonnegProbMeasure (H k)) (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hH_ub : ∀ k, upperSupportEdge (H k) ≤ upperSupportEdge H₀)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H k, (hH k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H₀, hH₀.isProbabilityMeasure⟩))
    {a₀ : ℝ} (ha₀ : generalizedMPBulkEdge c₀ H₀ < a₀) :
    ∀ᶠ k in atTop,
      upperSupportEdge (generalizedCompanionMPMeasure (c k) (H k)) ≤
        a₀ - (a₀ - generalizedMPBulkEdge c₀ H₀) / 3 := by
  set u : ℝ := upperSupportEdge H₀
  set ε : ℝ := (a₀ - generalizedMPBulkEdge c₀ H₀) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hne : (silversteinPsi c₀ H₀ '' Ioi (silversteinSpikeThreshold c₀ H₀)).Nonempty :=
    ⟨silversteinPsi c₀ H₀ (silversteinSpikeThreshold c₀ H₀ + 1),
      ⟨silversteinSpikeThreshold c₀ H₀ + 1, by simp, rfl⟩⟩
  have hlt : generalizedMPBulkEdge c₀ H₀ < generalizedMPBulkEdge c₀ H₀ + ε := by linarith
  rw [generalizedMPBulkEdge_def] at hlt
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hpsi₁⟩ := exists_lt_of_csInf_lt hne hlt
  rw [← generalizedMPBulkEdge_def] at hpsi₁
  have hx₁_gt : u < x₁ := (upperSupportEdge_le_silversteinSpikeThreshold hH₀ c₀).trans_lt hx₁
  have hJ₁ : silversteinThresholdIntegral c₀ H₀ x₁ < 1 :=
    silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH₀ hc_pos.le hx₁
  let clamp : ℝ → ℝ := fun t ↦ min (max t 0) u
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) u := fun t ↦
    ⟨le_min (le_max_right t 0) hH₀.upperSupportEdge_nonneg, min_le_right _ _⟩
  have hdenom_pos : ∀ t : ℝ, x₁ - u ≤ x₁ - clamp t := fun t ↦ by
    linarith [(hclamp_mem t).2]
  have hgap : 0 < x₁ - u := sub_pos.mpr hx₁_gt
  let f₁ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t ↦ (clamp t / (x₁ - clamp t)) ^ 2,
      (hclamp_cont.div (continuous_const.sub hclamp_cont) fun t ↦
        (lt_of_lt_of_le hgap (hdenom_pos t)).ne').pow 2⟩
    ((u / (x₁ - u)) ^ 2) fun t₁ t₂ ↦ by
      have hbd : ∀ t, 0 ≤ (clamp t / (x₁ - clamp t)) ^ 2 ∧
          (clamp t / (x₁ - clamp t)) ^ 2 ≤ (u / (x₁ - u)) ^ 2 := fun t ↦
        ⟨sq_nonneg _, pow_le_pow_left₀ (div_nonneg (hclamp_mem t).1
            (lt_of_lt_of_le hgap (hdenom_pos t)).le)
          (div_le_div₀ hH₀.upperSupportEdge_nonneg (hclamp_mem t).2 hgap (hdenom_pos t)) 2⟩
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hbd t₁).1, (hbd t₁).2, (hbd t₂).1, (hbd t₂).2]
  let f₂ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t ↦ clamp t / (x₁ - clamp t),
      hclamp_cont.div (continuous_const.sub hclamp_cont) fun t ↦
        (lt_of_lt_of_le hgap (hdenom_pos t)).ne'⟩
    (u / (x₁ - u)) fun t₁ t₂ ↦ by
      have hbd : ∀ t, 0 ≤ clamp t / (x₁ - clamp t) ∧
          clamp t / (x₁ - clamp t) ≤ u / (x₁ - u) := fun t ↦
        ⟨div_nonneg (hclamp_mem t).1 (lt_of_lt_of_le hgap (hdenom_pos t)).le,
          div_le_div₀ hH₀.upperSupportEdge_nonneg (hclamp_mem t).2 hgap (hdenom_pos t)⟩
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hbd t₁).1, (hbd t₁).2, (hbd t₂).1, (hbd t₂).2]
  have hsq_swap : ∀ t : ℝ, (t / (t - x₁)) ^ 2 = (t / (x₁ - t)) ^ 2 := fun t ↦ by
    rw [← neg_sub x₁ t, div_neg, neg_sq]
  have hlim1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hH_lim) f₁
  have hlim2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hH_lim) f₂
  have hJ_lim : Tendsto (fun k ↦ silversteinThresholdIntegral (c k) (H k) x₁) atTop
      (𝓝 (silversteinThresholdIntegral c₀ H₀ x₁)) := by
    have h1 := hc_lim.mul hlim1
    refine h1.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans ?_
    · rw [silversteinThresholdIntegral_def]
      congr 1
      calc ∫ t : ℝ, (clamp t / (x₁ - clamp t)) ^ 2 ∂(H k)
          = ∫ t : ℝ, (t / (x₁ - t)) ^ 2 ∂(H k) :=
            (integral_clamped_eq (hH k) (hH_ub k) fun t ↦ (t / (x₁ - t)) ^ 2).symm
        _ = ∫ t : ℝ, (t / (t - x₁)) ^ 2 ∂(H k) := by
            simp_rw [hsq_swap]
    · rw [silversteinThresholdIntegral_def,
        show (fun t : ℝ ↦ (t / (t - x₁)) ^ 2) = (fun t : ℝ ↦ (t / (x₁ - t)) ^ 2) from
          funext hsq_swap,
        integral_clamped_eq hH₀ le_rfl fun t ↦ (t / (x₁ - t)) ^ 2]
      exact tendsto_id
  have hpsi_lim : Tendsto (fun k ↦ silversteinPsi (c k) (H k) x₁) atTop
      (𝓝 (silversteinPsi c₀ H₀ x₁)) := by
    have h1 := (tendsto_const_nhds (x := x₁)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hc_lim.mul hlim2))
    refine (h1.congr fun k ↦ ?_).trans ?_
    · rw [silversteinPsi_def]
      congr 3
      exact (integral_clamped_eq (hH k) (hH_ub k) fun t ↦ t / (x₁ - t)).symm
    · rw [silversteinPsi_def, integral_clamped_eq hH₀ le_rfl fun t ↦ t / (x₁ - t)]
      exact tendsto_id
  have hev_J : ∀ᶠ k in atTop, silversteinThresholdIntegral (c k) (H k) x₁ < 1 :=
    hJ_lim.eventually (gt_mem_nhds hJ₁)
  have hev_psi : ∀ᶠ k in atTop, silversteinPsi (c k) (H k) x₁ < a₀ - ε := by
    have hlt2 : silversteinPsi c₀ H₀ x₁ < a₀ - ε := by
      have : generalizedMPBulkEdge c₀ H₀ + ε < a₀ - ε := by dsimp only [ε]; linarith
      linarith
    exact hpsi_lim.eventually (gt_mem_nhds hlt2)
  refine (hev_J.and hev_psi).mono fun k ⟨hJk, hpsik⟩ ↦ ?_
  have hμbk := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure (hc_nn k) (hH k)
  have hx₁_k : upperSupportEdge (H k) < x₁ := (hH_ub k).trans_lt hx₁_gt
  have hJk' : c k * ∫ t : ℝ, (t / (x₁ - t)) ^ 2 ∂(H k) < 1 := by
    rw [silversteinThresholdIntegral_def] at hJk
    simpa [hsq_swap] using hJk
  have hsub := support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one
    (hc_nn k) (hH k) hx₁_k hJk'
  rw [upperSupportEdge_def]
  refine (csSup_le hμbk.support_nonempty fun s hs ↦ ?_).trans hpsik.le
  simpa [silversteinPsi_def] using (hsub hs).2

/-- Uniform convergence of `companionStieltjesExt (c k) (H k)` to `companionStieltjesExt c₀ H₀`
on any compact rectangle `Icc a₀ b₀ ×ˢ Icc 0 η₁` strictly past `generalizedMPBulkEdge c₀ H₀`. -/
theorem eventually_uniform_companionStieltjesExt_sub_lt
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_pos : 0 < c₀)
    (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℕ → Measure ℝ} {H₀ : Measure ℝ}
    (hH : ∀ k, IsCompactNonnegProbMeasure (H k)) (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hH_ub : ∀ k, upperSupportEdge (H k) ≤ upperSupportEdge H₀)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H k, (hH k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H₀, hH₀.isProbabilityMeasure⟩))
    {a₀ b₀ η₁ ε : ℝ} (ha₀ : generalizedMPBulkEdge c₀ H₀ < a₀) (hab : a₀ ≤ b₀)
    (hη₁ : 0 < η₁) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (0 : ℝ) η₁,
      ‖companionStieltjesExt (c k) (H k) ((x : ℂ) + (y : ℂ) * I) -
        companionStieltjesExt c₀ H₀ ((x : ℂ) + (y : ℂ) * I)‖ < ε := by
  have _ := hab
  set δ : ℝ := (a₀ - generalizedMPBulkEdge c₀ H₀) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set L : ℝ := δ⁻¹ ^ 2
  have hL : 0 < L := sq_pos_of_pos (inv_pos.mpr hδ)
  set r : ℝ := min (ε / (12 * L)) (η₁ / 2)
  have hr : 0 < r := lt_min (by positivity) (half_pos hη₁)
  have hcomp : IsCompact (Icc a₀ b₀ ×ˢ Icc (0 : ℝ) η₁) := isCompact_Icc.prod isCompact_Icc
  let S_type := Icc a₀ b₀ ×ˢ Icc (0 : ℝ) η₁
  have hcov : Icc a₀ b₀ ×ˢ Icc (0 : ℝ) η₁ ⊆ ⋃ p : S_type, Metric.ball p.1 r := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self hr⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun p : S_type ↦ Metric.ball p.1 r)
    (fun _ ↦ Metric.isOpen_ball) hcov
  let zpt : S_type → ℂ := fun q ↦ (q.1.1 : ℂ) + ((max q.1.2 r : ℝ) : ℂ) * I
  have hzpt_im : ∀ q : S_type, 0 < (zpt q).im := fun q ↦ by
    simp only [zpt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    exact hr.trans_le (le_max_right _ _)
  have hev_pts : ∀ᶠ k in atTop, ∀ q ∈ F,
      ‖companionStieltjesExt (c k) (H k) (zpt q) - companionStieltjesExt c₀ H₀ (zpt q)‖ <
        ε / 2 := by
    rw [eventually_all_finset]
    intro q _
    have hlim := tendsto_genCompanionMPStieltjes_of_tendsto hc_nn hc_lim hH hH₀ hH_lim
      (hzpt_im q)
    have hlim' : Tendsto (fun k ↦ companionStieltjesExt (c k) (H k) (zpt q)) atTop
        (𝓝 (companionStieltjesExt c₀ H₀ (zpt q))) := by
      rw [companionStieltjesExt_eq_of_im_pos hc_pos.le hH₀ (hzpt_im q)]
      exact hlim.congr fun k ↦
        (companionStieltjesExt_eq_of_im_pos (hc_nn k) (hH k) (hzpt_im q)).symm
    have hmem : Metric.ball (companionStieltjesExt c₀ H₀ (zpt q)) (ε / 2) ∈
        𝓝 (companionStieltjesExt c₀ H₀ (zpt q)) := Metric.ball_mem_nhds _ (half_pos hε)
    exact (hlim'.eventually hmem).mono fun k hk ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hk
  have hev_ub := eventually_upperSupportEdge_generalizedCompanionMPMeasure_lt
    hc_nn hc_pos hc_lim hH hH₀ hH_ub hH_lim ha₀
  have hμb₀ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc_pos.le hH₀
  have hub₀ : upperSupportEdge (generalizedCompanionMPMeasure c₀ H₀) ≤ a₀ - δ := by
    have h1 := upperSupportEdge_generalizedCompanionMPMeasure_le_generalizedMPBulkEdge hH₀ hc_pos.le
    dsimp only [δ]; linarith
  refine (hev_ub.and hev_pts).mono fun k ⟨hubk, hpts⟩ x hx y hy ↦ ?_
  have hμbk := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure (hc_nn k) (hH k)
  obtain ⟨q, hqF, hdist⟩ := Set.mem_iUnion₂.mp (hF (Set.mk_mem_prod hx hy))
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hdx : |x - q.1.1| < r := by
    have h1 : dist x q.1.1 ≤ dist (x, y) q.1 := le_max_left _ _
    simpa [Real.dist_eq] using h1.trans_lt (Metric.mem_ball.mp hdist)
  have hdy : |y - q.1.2| < r := by
    have h1 : dist y q.1.2 ≤ dist (x, y) q.1 := le_max_right _ _
    simpa [Real.dist_eq] using h1.trans_lt (Metric.mem_ball.mp hdist)
  have hdy_max : |y - max q.1.2 r| ≤ 2 * r := by
    by_cases hq2 : r ≤ q.1.2
    · rw [max_eq_left hq2]; linarith
    · push Not at hq2
      rw [max_eq_right hq2.le]
      have h1 : |q.1.2 - r| ≤ r := by
        rw [abs_le]; constructor <;> linarith [q.2.2.1, hq2]
      calc |y - r| = |(y - q.1.2) + (q.1.2 - r)| := by ring_nf
        _ ≤ |y - q.1.2| + |q.1.2 - r| := abs_add_le _ _
        _ ≤ r + r := by linarith
        _ = 2 * r := by ring
  have hdz : ‖z - zpt q‖ ≤ 3 * r := by
    have hsub : z - zpt q = ((x - q.1.1 : ℝ) : ℂ) + ((y - max q.1.2 r : ℝ) : ℂ) * I := by
      simp only [z, zpt]; push_cast; ring
    rw [hsub]
    calc ‖((x - q.1.1 : ℝ) : ℂ) + ((y - max q.1.2 r : ℝ) : ℂ) * I‖
        ≤ ‖((x - q.1.1 : ℝ) : ℂ)‖ + ‖((y - max q.1.2 r : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x - q.1.1| + |y - max q.1.2 r| := by
          simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 * r := by linarith
  have hz_re : a₀ ≤ z.re := by simp [z, hx.1]
  have hzq_re : a₀ ≤ (zpt q).re := by simp [zpt, q.2.1.1]
  have hlip_k : ‖companionStieltjesExt (c k) (H k) z -
      companionStieltjesExt (c k) (H k) (zpt q)‖ ≤ L * ‖z - zpt q‖ :=
    norm_resolventTransform_sub_le_of_re_ge hμbk hδ (by dsimp only [δ] at hubk ⊢; linarith)
      (by dsimp only [δ] at hubk ⊢; linarith)
  have hlip_0 : ‖companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z‖ ≤
      L * ‖zpt q - z‖ :=
    norm_resolventTransform_sub_le_of_re_ge hμb₀ hδ (by linarith) (by linarith)
  have hLr : L * (3 * r) ≤ ε / 4 := by
    have hr1 : r ≤ ε / (12 * L) := min_le_left _ _
    have h1 : L * (3 * r) ≤ L * (3 * (ε / (12 * L))) := by gcongr
    have h2 : L * (3 * (ε / (12 * L))) = ε / 4 := by field_simp [hL.ne']; ring
    linarith
  have htri : companionStieltjesExt (c k) (H k) z - companionStieltjesExt c₀ H₀ z =
      (companionStieltjesExt (c k) (H k) z - companionStieltjesExt (c k) (H k) (zpt q)) +
      (companionStieltjesExt (c k) (H k) (zpt q) - companionStieltjesExt c₀ H₀ (zpt q)) +
      (companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z) := by ring
  rw [htri]
  have hpt_lt := hpts q hqF
  have hnorm_sym : ‖zpt q - z‖ = ‖z - zpt q‖ := norm_sub_rev _ _
  calc ‖(companionStieltjesExt (c k) (H k) z - companionStieltjesExt (c k) (H k) (zpt q)) +
          (companionStieltjesExt (c k) (H k) (zpt q) - companionStieltjesExt c₀ H₀ (zpt q)) +
          (companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z)‖
      ≤ ‖companionStieltjesExt (c k) (H k) z - companionStieltjesExt (c k) (H k) (zpt q)‖ +
          ‖companionStieltjesExt (c k) (H k) (zpt q) - companionStieltjesExt c₀ H₀ (zpt q)‖ +
          ‖companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < L * ‖z - zpt q‖ + ε / 2 + L * ‖zpt q - z‖ := by linarith
    _ ≤ L * (3 * r) + ε / 2 + L * (3 * r) := by
        rw [hnorm_sym]; nlinarith [hL, hdz]
    _ ≤ ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

private lemma norm_silversteinJ_kernel_sub_le {u M₀ δ₀ : ℝ} (hu : 0 ≤ u) (hM₀ : 0 ≤ M₀)
    (hδ₀ : 0 < δ₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) u) {m₁ m₂ : ℂ}
    (hm₁ : ‖m₁‖ ≤ M₀) (hm₂ : ‖m₂‖ ≤ M₀)
    (hd₁ : δ₀ ≤ ‖1 + (t : ℂ) * m₁‖) (hd₂ : δ₀ ≤ ‖1 + (t : ℂ) * m₂‖) :
    ‖((t : ℂ) * m₁ / (1 + (t : ℂ) * m₁)) ^ 2 - ((t : ℂ) * m₂ / (1 + (t : ℂ) * m₂)) ^ 2‖ ≤
      (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ‖m₁ - m₂‖ := by
  have hne1 : 1 + (t : ℂ) * m₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd₁; linarith
  have hne2 : 1 + (t : ℂ) * m₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd₂; linarith
  set a₁ : ℂ := (t : ℂ) * m₁ / (1 + (t : ℂ) * m₁)
  set a₂ : ℂ := (t : ℂ) * m₂ / (1 + (t : ℂ) * m₂)
  have hdiff : a₁ - a₂ = (t : ℂ) * (m₁ - m₂) / ((1 + (t : ℂ) * m₁) * (1 + (t : ℂ) * m₂)) := by
    dsimp only [a₁, a₂]; field_simp [hne1, hne2]; ring
  have ha1 : ‖a₁‖ ≤ u * M₀ / δ₀ := by
    dsimp only [a₁]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact div_le_div₀ (by positivity) (mul_le_mul ht.2 hm₁ (norm_nonneg _) hu) hδ₀ hd₁
  have ha2 : ‖a₂‖ ≤ u * M₀ / δ₀ := by
    dsimp only [a₂]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact div_le_div₀ (by positivity) (mul_le_mul ht.2 hm₂ (norm_nonneg _) hu) hδ₀ hd₂
  have hda : ‖a₁ - a₂‖ ≤ u * ‖m₁ - m₂‖ / δ₀ ^ 2 := by
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hden : δ₀ ^ 2 ≤ ‖1 + (t : ℂ) * m₁‖ * ‖1 + (t : ℂ) * m₂‖ := by
      rw [sq]; exact mul_le_mul hd₁ hd₂ hδ₀.le (norm_nonneg _)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      (sq_pos_of_pos hδ₀) hden
  have hsq : a₁ ^ 2 - a₂ ^ 2 = (a₁ + a₂) * (a₁ - a₂) := by ring
  rw [hsq, norm_mul]
  calc ‖a₁ + a₂‖ * ‖a₁ - a₂‖
      ≤ (‖a₁‖ + ‖a₂‖) * (u * ‖m₁ - m₂‖ / δ₀ ^ 2) :=
        mul_le_mul (norm_add_le _ _) hda (norm_nonneg _) (by positivity)
    _ ≤ (u * M₀ / δ₀ + u * M₀ / δ₀) * (u * ‖m₁ - m₂‖ / δ₀ ^ 2) := by gcongr
    _ = (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ‖m₁ - m₂‖ := by ring

/-- **Master uniform edge regularity theorem**: for `generalizedMPBulkEdge c₀ H₀ < a₀ ≤ b₀`,
there exist `η₀ > 0`, an open neighborhood `U` of `[a₀, b₀] × [0, η₀]`, and uniform positive
constants `δ₀, c₁, M₀` such that eventually for all `k`, `companionStieltjesExt (c k) (H k)` is
holomorphic on `U`, real on `[a₀, b₀]`, bounded by `M₀`, and satisfies `‖1 + t m_k^0(z)‖ ≥ δ₀`
for `t ∈ [0, upperSupportEdge H₀]` and `‖1 - silversteinJ (c k) (H k) (m_k^0(z))‖ ≥ c₁` on `U`. -/
theorem exists_edge_window_uniform_bounds
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_pos : 0 < c₀)
    (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℕ → Measure ℝ} {H₀ : Measure ℝ}
    (hH : ∀ k, IsCompactNonnegProbMeasure (H k)) (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hH_ub : ∀ k, upperSupportEdge (H k) ≤ upperSupportEdge H₀)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H k, (hH k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H₀, hH₀.isProbabilityMeasure⟩))
    {a₀ b₀ : ℝ} (ha₀ : generalizedMPBulkEdge c₀ H₀ < a₀) (hab : a₀ ≤ b₀) :
    ∃ (η₀ δ₀ c₁ M₀ : ℝ) (U : Set ℂ),
      0 < η₀ ∧ 0 < δ₀ ∧ 0 < c₁ ∧ 0 < M₀ ∧ IsOpen U ∧
      (∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (0 : ℝ) η₀, (x : ℂ) + (y : ℂ) * I ∈ U) ∧
      (∀ z ∈ U, a₀ / 2 ≤ z.re ∧ ‖z‖ ≤ b₀ + η₀ + 1) ∧
      (∀ᶠ k in atTop,
        DifferentiableOn ℂ (companionStieltjesExt (c k) (H k)) U ∧
        (∀ x ∈ Icc a₀ b₀, (companionStieltjesExt (c k) (H k) (x : ℂ)).im = 0) ∧
        (∀ z ∈ U, ‖companionStieltjesExt (c k) (H k) z‖ ≤ M₀) ∧
        (∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) (upperSupportEdge H₀),
          δ₀ ≤ ‖1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z‖) ∧
        (∀ z ∈ U, c₁ ≤ ‖1 - silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z)‖)) := by
  have := hH₀.isProbabilityMeasure
  set u : ℝ := upperSupportEdge H₀
  have hu_nn : 0 ≤ u := hH₀.upperSupportEdge_nonneg
  have ha₀_pos : 0 < a₀ := (generalizedMPBulkEdge_nonneg hH₀ hc_pos.le).trans_lt ha₀
  obtain ⟨x_a, hx_a_gt, hpsi_a⟩ := exists_silversteinPsi_eq_of_gt_bulkEdge hH₀ hc_pos ha₀
  have hx_a_u : u < x_a := (upperSupportEdge_le_silversteinSpikeThreshold hH₀ c₀).trans_lt hx_a_gt
  have hx_a_pos : 0 < x_a := hu_nn.trans_lt hx_a_u
  have hJa : silversteinThresholdIntegral c₀ H₀ x_a < 1 :=
    silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH₀ hc_pos.le hx_a_gt
  set δ₀ : ℝ := (1 - u / x_a) / 2
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]; have : u / x_a < 1 := (div_lt_one hx_a_pos).mpr hx_a_u; linarith
  set c₁ : ℝ := (1 - silversteinThresholdIntegral c₀ H₀ x_a) / 3
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; linarith
  set δ : ℝ := (a₀ - generalizedMPBulkEdge c₀ H₀) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set M₀ : ℝ := (δ / 2)⁻¹
  have hM₀ : 0 < M₀ := inv_pos.mpr (half_pos hδ)
  set L : ℝ := (δ / 2)⁻¹ ^ 2
  have hL : 0 < L := sq_pos_of_pos (inv_pos.mpr (half_pos hδ))
  set L_J : ℝ := (c₀ + 1) * (2 * u ^ 2 * M₀ / δ₀ ^ 3) + 1
  have hLJ : 0 < L_J := by positivity
  set ε_m : ℝ := min (δ₀ / (u + 1)) (c₁ / L_J)
  have hε_m : 0 < ε_m := lt_min (by positivity) (by positivity)
  set r₀ : ℝ := min (min (δ / 4) (a₀ / 4)) (min (1 / 4) (ε_m / (12 * L)))
  have hr₀ : 0 < r₀ := by positivity
  set η₀ : ℝ := r₀
  have hη₀ : 0 < η₀ := hr₀
  let U : Set ℂ := {z : ℂ | a₀ - r₀ < z.re ∧ z.re < b₀ + r₀ ∧ -r₀ < z.im ∧ z.im < η₀ + r₀}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter <|
      (isOpen_lt Complex.continuous_re continuous_const).inter <|
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
  have hrect : ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (0 : ℝ) η₀, (x : ℂ) + (y : ℂ) * I ∈ U :=
    fun x hx y hy ↦ by
      simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      refine ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2]⟩
  have hU_re_norm : ∀ z ∈ U, a₀ / 2 ≤ z.re ∧ ‖z‖ ≤ b₀ + η₀ + 1 := fun z hz ↦ by
    have hr_a : r₀ ≤ a₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_1 : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨by linarith [hz.1], ?_⟩
    have hre_le : |z.re| ≤ b₀ + r₀ := by
      rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1, ha₀_pos, hab]
    have him_le : |z.im| ≤ η₀ + r₀ := by
      rw [abs_le]; constructor <;> linarith [hz.2.2.1, hz.2.2.2, hη₀]
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp
      _ ≤ (b₀ + r₀) + (η₀ + r₀) := by linarith
      _ ≤ b₀ + η₀ + 1 := by linarith
  have hreal0 : ∀ x ∈ Icc a₀ b₀,
      (∀ t ∈ Icc (0 : ℝ) u, 2 * δ₀ ≤ ‖1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ)‖) ∧
      3 * c₁ ≤ ‖1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))‖ := fun x hx ↦ by
    obtain ⟨ξ, hξ_gt, hpsi_ξ⟩ := exists_silversteinPsi_eq_of_gt_bulkEdge hH₀ hc_pos
      (ha₀.trans_le hx.1)
    have hx_le_ξ : x_a ≤ ξ := by
      by_contra! hlt
      have h1 := strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₀ hc_pos.le hξ_gt hx_a_gt hlt
      linarith [hx.1]
    have hξ_pos : 0 < ξ := hx_a_pos.trans_le hx_le_ξ
    have hm_eq : companionStieltjesExt c₀ H₀ (x : ℂ) = ((-ξ⁻¹ : ℝ) : ℂ) := by
      rw [← hpsi_ξ]; exact companionStieltjesExt_silversteinPsi_eq hH₀ hc_pos hξ_gt
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [hm_eq]
      have hcast : (1 : ℂ) + (t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ) = ((1 - t / ξ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hge : 1 - u / x_a ≤ 1 - t / ξ := by
        have hdiv : t / ξ ≤ u / x_a :=
          div_le_div₀ hu_nn ht.2 hx_a_pos hx_le_ξ
        linarith
      have hpos : 0 ≤ 1 - t / ξ := by dsimp only [δ₀] at hδ₀; linarith
      rw [abs_of_nonneg hpos]; dsimp only [δ₀]; linarith
    · rw [hm_eq, silversteinJ_def]
      have hker : ∀ t ∈ Icc (0 : ℝ) u,
          ((t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ) / (1 + (t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ))) ^ 2 =
            (((t / (t - ξ)) ^ 2 : ℝ) : ℂ) := fun t ht ↦ by
        have hne : ξ - t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt (hx_a_u.trans_le hx_le_ξ))).ne'
        have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_pos.ne'
        have hsub' : (ξ : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast hne
        have hsub2' : (t : ℂ) - (ξ : ℂ) ≠ 0 := by
          intro h; apply hsub'; linear_combination -h
        push_cast
        have h1 : 1 + (t : ℂ) * -((ξ : ℂ)⁻¹) = ((ξ : ℂ) - (t : ℂ)) / (ξ : ℂ) := by
          field_simp [hξ']; ring
        rw [h1]
        have h2 : (t : ℂ) * -((ξ : ℂ)⁻¹) / (((ξ : ℂ) - (t : ℂ)) / (ξ : ℂ)) =
            (t : ℂ) / ((t : ℂ) - (ξ : ℂ)) := by
          field_simp [hξ', hsub', hsub2']; ring
        rw [h2]
      have hint_eq : ∫ t : ℝ, ((t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ) /
          (1 + (t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ))) ^ 2 ∂H₀ =
          ((∫ t : ℝ, (t / (t - ξ)) ^ 2 ∂H₀ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae <| hH₀.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ hker t ht
      rw [hint_eq]
      have hcast : (1 : ℂ) - (c₀ : ℂ) * ((∫ t : ℝ, (t / (t - ξ)) ^ 2 ∂H₀ : ℝ) : ℂ) =
          ((1 - silversteinThresholdIntegral c₀ H₀ ξ : ℝ) : ℂ) := by
        rw [silversteinThresholdIntegral_def]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hJ_le : silversteinThresholdIntegral c₀ H₀ ξ ≤ silversteinThresholdIntegral c₀ H₀ x_a :=
        antitoneOn_silversteinThresholdIntegral hH₀ hc_pos.le hx_a_u
          (hx_a_u.trans_le hx_le_ξ) hx_le_ξ
      have hge : 3 * c₁ ≤ 1 - silversteinThresholdIntegral c₀ H₀ ξ := by
        dsimp only [c₁]; linarith
      rw [abs_of_nonneg (by linarith)]; exact hge
  -- Uniform convergence of `silversteinJ (c k) (H k) (m^0(x))` to `silversteinJ c₀ H₀ (m^0(x))`
  -- on `Icc a₀ b₀` via compactness
  have hμb₀ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc_pos.le hH₀
  have hub₀ : upperSupportEdge (generalizedCompanionMPMeasure c₀ H₀) ≤ a₀ - δ := by
    have h1 := upperSupportEdge_generalizedCompanionMPMeasure_le_generalizedMPBulkEdge hH₀ hc_pos.le
    dsimp only [δ]; linarith
  have hm0_bd : ∀ x ∈ Icc a₀ b₀, ‖companionStieltjesExt c₀ H₀ (x : ℂ)‖ ≤ M₀ := fun x hx ↦
    norm_resolventTransform_le_of_re_ge hμb₀ (half_pos hδ) (by simp; linarith [hx.1])
  have hev_J_unif : ∀ᶠ k in atTop, ∀ x ∈ Icc a₀ b₀,
      ‖silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ)) -
        silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))‖ < c₁ := by
    set r_x : ℝ := c₁ / (4 * L_J * L)
    have hr_x : 0 < r_x := by positivity
    have hcov_x : Icc a₀ b₀ ⊆ ⋃ x : Icc a₀ b₀, Metric.ball x.1 r_x := fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr_x⟩
    obtain ⟨Fx, hFx⟩ := isCompact_Icc.elim_finite_subcover
      (fun x : Icc a₀ b₀ ↦ Metric.ball x.1 r_x) (fun _ ↦ Metric.isOpen_ball) hcov_x
    have hev_c : ∀ᶠ k in atTop, c k ≤ c₀ + 1 :=
      (hc_lim.eventually (gt_mem_nhds (by linarith : c₀ < c₀ + 1))).mono fun _ hk ↦ hk.le
    have hev_Fx : ∀ᶠ k in atTop, ∀ x ∈ Fx,
        ‖silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x.1 : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x.1 : ℂ))‖ < c₁ / 2 := by
      rw [eventually_all_finset]
      intro x _
      set m : ℂ := companionStieltjesExt c₀ H₀ (x.1 : ℂ)
      let clamp : ℝ → ℝ := fun t ↦ min (max t 0) u
      have hclamp_cont : Continuous clamp :=
        (continuous_id.max continuous_const).min continuous_const
      have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) u := fun t ↦
        ⟨le_min (le_max_right t 0) hu_nn, min_le_right _ _⟩
      have hden_ge : ∀ t : ℝ, 2 * δ₀ ≤ ‖1 + (clamp t : ℂ) * m‖ := fun t ↦
        (hreal0 x.1 x.2).1 (clamp t) (hclamp_mem t)
      have hker_bd : ∀ t : ℝ, ‖((clamp t : ℂ) * m / (1 + (clamp t : ℂ) * m)) ^ 2‖ ≤
          (u * M₀ / (2 * δ₀)) ^ 2 := fun t ↦ by
        rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hclamp_mem t).1]
        have h1 : clamp t * ‖m‖ / ‖1 + (clamp t : ℂ) * m‖ ≤ u * M₀ / (2 * δ₀) :=
          div_le_div₀ (by positivity) (mul_le_mul (hclamp_mem t).2 (hm0_bd x.1 x.2)
            (norm_nonneg _) hu_nn) (by positivity) (hden_ge t)
        exact pow_le_pow_left₀ (by positivity) h1 2
      let f_x : ℝ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
        ⟨fun t ↦ ((clamp t : ℂ) * m / (1 + (clamp t : ℂ) * m)) ^ 2,
          (((Complex.continuous_ofReal.comp hclamp_cont).mul continuous_const).div
            (continuous_const.add ((Complex.continuous_ofReal.comp hclamp_cont).mul
              continuous_const))
            fun t h ↦ by
              simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at h
              have := hden_ge t; rw [h, norm_zero] at this; linarith).pow 2⟩
        (2 * (u * M₀ / (2 * δ₀)) ^ 2) fun t₁ t₂ ↦ by
          dsimp only [ContinuousMap.coe_mk]
          rw [dist_eq_norm]
          exact (norm_sub_le _ _).trans (by linarith [hker_bd t₁, hker_bd t₂])
      have hlim_int := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hH_lim
        f_x
      have hlim_J : Tendsto (fun k ↦ silversteinJ (c k) (H k) m) atTop
          (𝓝 (silversteinJ c₀ H₀ m)) := by
        have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc_lim).mul hlim_int
        refine (h1.congr fun k ↦ ?_).trans ?_
        · rw [silversteinJ_def]; congr 1
          exact (integral_clamped_eq (hH k) (hH_ub k) fun t ↦
            ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2).symm
        · rw [silversteinJ_def, integral_clamped_eq hH₀ le_rfl fun t ↦
            ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2]
          exact tendsto_id
      exact (hlim_J.eventually (Metric.ball_mem_nhds _ (half_pos hc₁))).mono fun k hk ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hk
    refine (hev_c.and hev_Fx).mono fun k ⟨hck, hFx_k⟩ x hx ↦ ?_
    obtain ⟨q, hqF, hdist⟩ := Set.mem_iUnion₂.mp (hFx hx)
    have hxq : |x - q.1| < r_x := by simpa [Real.dist_eq, Metric.mem_ball] using hdist
    have hdm : ‖companionStieltjesExt c₀ H₀ (x : ℂ) - companionStieltjesExt c₀ H₀ (q.1 : ℂ)‖ ≤
        L * r_x := by
      have h1 := norm_resolventTransform_sub_le_of_re_ge hμb₀ (half_pos hδ)
        (z₁ := (x : ℂ)) (z₂ := (q.1 : ℂ)) (by simp; linarith [hx.1]) (by simp; linarith [q.2.1])
      have hnorm : ‖(x : ℂ) - (q.1 : ℂ)‖ = |x - q.1| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hxq.le hL.le)
    have hJ_lip : ∀ (c' : ℝ) (H' : Measure ℝ) (hH' : IsCompactNonnegProbMeasure H'),
        0 ≤ c' → c' ≤ c₀ + 1 → upperSupportEdge H' ≤ u →
        ‖silversteinJ c' H' (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c' H' (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ ≤
          L_J * (L * r_x) := fun c' H' hH' hc'0 hc'1 hH'u ↦ by
      have := hH'.isProbabilityMeasure
      rw [silversteinJ_def, silversteinJ_def, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc'0]
      have hint_m : ∀ (y' : ℝ) (hy' : y' ∈ Icc a₀ b₀),
          Integrable (fun t : ℝ ↦ ((t : ℂ) * companionStieltjesExt c₀ H₀ (y' : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (y' : ℂ))) ^ 2) H' := fun y' hy' ↦
        hH'.integrable_of_continuousOn <| (ContinuousOn.div
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          fun t ht h ↦ by
            simp only [Pi.add_apply, Pi.mul_apply] at h
            have h1 := (hreal0 y' hy').1 t ⟨ht.1, ht.2.trans hH'u⟩
            rw [h, norm_zero] at h1; linarith).pow 2
      rw [← integral_sub (hint_m x hx) (hint_m q.1 q.2)]
      have hbd_ae : ∀ᵐ t : ℝ ∂H',
          ‖((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
              (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2 -
            ((t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ) /
              (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ))) ^ 2‖ ≤
            (2 * u ^ 2 * M₀ / δ₀ ^ 3) * (L * r_x) :=
        hH'.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
          have htu : t ∈ Icc (0 : ℝ) u := ⟨ht.1, ht.2.trans hH'u⟩
          have h1 := norm_silversteinJ_kernel_sub_le hu_nn hM₀.le hδ₀ htu
            (hm0_bd x hx) (hm0_bd q.1 q.2)
            (by linarith [(hreal0 x hx).1 t htu]) (by linarith [(hreal0 q.1 q.2).1 t htu])
          exact h1.trans (mul_le_mul_of_nonneg_left hdm (by positivity))
      have hint_le : ‖∫ t : ℝ, (((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2 -
          ((t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ))) ^ 2) ∂H'‖ ≤
          (2 * u ^ 2 * M₀ / δ₀ ^ 3) * (L * r_x) := by
        simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbd_ae
      calc c' * ‖∫ t : ℝ, _ ∂H'‖
          ≤ (c₀ + 1) * ((2 * u ^ 2 * M₀ / δ₀ ^ 3) * (L * r_x)) :=
            mul_le_mul hc'1 hint_le (norm_nonneg _) (by positivity)
        _ ≤ L_J * (L * r_x) := by
            dsimp only [L_J]; nlinarith [mul_nonneg hL.le hr_x.le]
    have h1 := hJ_lip (c k) (H k) (hH k) (hc_nn k) hck (hH_ub k)
    have h2 := hJ_lip c₀ H₀ hH₀ hc_pos.le (by linarith) le_rfl
    have h3 := hFx_k q hqF
    have hLrx : L_J * (L * r_x) = c₁ / 4 := by
      dsimp only [r_x]; field_simp [hLJ.ne', hL.ne']
    have htri : silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)) =
        (silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (q.1 : ℂ))) +
        (silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (q.1 : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))) -
        (silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))) := by ring
    rw [htri]
    calc ‖_‖ ≤ ‖silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ)) -
            silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ +
          ‖silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (q.1 : ℂ)) -
            silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ +
          ‖silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)) -
            silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < c₁ / 4 + c₁ / 2 + c₁ / 4 := by linarith
      _ = c₁ := by ring
  -- Combine all eventual bounds on `U`
  have hev_ub := eventually_upperSupportEdge_generalizedCompanionMPMeasure_lt
    hc_nn hc_pos hc_lim hH hH₀ hH_ub hH_lim ha₀
  have hev_m := eventually_uniform_companionStieltjesExt_sub_lt
    hc_nn hc_pos hc_lim hH hH₀ hH_ub hH_lim ha₀ hab hη₀ (half_pos hε_m)
  have hev_c : ∀ᶠ k in atTop, c k ≤ c₀ + 1 :=
    (hc_lim.eventually (gt_mem_nhds (by linarith : c₀ < c₀ + 1))).mono fun _ hk ↦ hk.le
  refine ⟨η₀, δ₀, c₁, M₀, U, hη₀, hδ₀, hc₁, hM₀, hU_open, hrect, hU_re_norm, ?_⟩
  refine ((hev_ub.and hev_m).and (hev_J_unif.and hev_c)).mono fun k ⟨⟨hubk, hmk⟩, ⟨hJk, hck⟩⟩ ↦ ?_
  have hμbk := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure (hc_nn k) (hH k)
  have hU_re_gt : ∀ z ∈ U, upperSupportEdge (generalizedCompanionMPMeasure (c k) (H k)) + δ / 2 ≤
      z.re := fun z hz ↦ by
    have hr_d : r₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hubk' : upperSupportEdge (generalizedCompanionMPMeasure (c k) (H k)) ≤ a₀ - δ := hubk
    linarith [hubk', hz.1, hr_d, hδ]
  have hhol : DifferentiableOn ℂ (companionStieltjesExt (c k) (H k)) U :=
    (differentiableOn_resolventTransform_rightHalf hμbk).mono fun z hz ↦ by
      change upperSupportEdge (generalizedCompanionMPMeasure (c k) (H k)) < z.re
      have h1 := hU_re_gt z hz; linarith [h1, hδ]
  have hreal_k : ∀ x ∈ Icc a₀ b₀, (companionStieltjesExt (c k) (H k) (x : ℂ)).im = 0 :=
    fun x _ ↦ im_companionStieltjesExt_ofReal_eq_zero (c k) (H k) x
  have hnorm_k : ∀ z ∈ U, ‖companionStieltjesExt (c k) (H k) z‖ ≤ M₀ := fun z hz ↦
    norm_resolventTransform_le_of_re_ge hμbk (half_pos hδ) (hU_re_gt z hz)
  have hproj : ∀ z ∈ U, ∃ x ∈ Icc a₀ b₀,
      ‖companionStieltjesExt (c k) (H k) z - companionStieltjesExt c₀ H₀ (x : ℂ)‖ ≤ ε_m :=
    fun z hz ↦ by
      set x : ℝ := min (max z.re a₀) b₀
      have hx : x ∈ Icc a₀ b₀ := ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
      refine ⟨x, hx, ?_⟩
      have hre_dist : |z.re - x| ≤ r₀ := by
        dsimp only [x]
        by_cases h1 : z.re < a₀
        · rw [max_eq_right h1.le, min_eq_left hab, abs_le]
          constructor <;> linarith [hz.1, h1]
        · push Not at h1
          rw [max_eq_left h1]
          by_cases h2 : z.re ≤ b₀
          · rw [min_eq_left h2, sub_self, abs_zero]; exact hr₀.le
          · push Not at h2
            rw [min_eq_right h2.le, abs_le]; constructor <;> linarith [hz.2.1, h2]
      have him_dist : |z.im| ≤ 2 * r₀ := by
        rw [abs_le]; constructor <;> linarith [hz.2.2.1, hz.2.2.2, hη₀]
      have hdz : ‖z - (x : ℂ)‖ ≤ 3 * r₀ := by
        have hsub : z - (x : ℂ) = ((z.re - x : ℝ) : ℂ) + (z.im : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsub]
        calc ‖((z.re - x : ℝ) : ℂ) + (z.im : ℂ) * I‖
            ≤ ‖((z.re - x : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
          _ = |z.re - x| + |z.im| := by
              simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 3 * r₀ := by linarith
      have hlip := norm_resolventTransform_sub_le_of_re_ge hμbk (half_pos hδ)
        (hU_re_gt z hz) (hU_re_gt (x : ℂ) (by simpa using hrect x hx 0 ⟨le_rfl, hη₀.le⟩))
      rw [← companionStieltjesExt_def, ← companionStieltjesExt_def] at hlip
      have hpt := hmk x hx 0 ⟨le_rfl, hη₀.le⟩
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpt
      have hLr : L * (3 * r₀) ≤ ε_m / 2 := by
        have hr_e : r₀ ≤ ε_m / (12 * L) := (min_le_right _ _).trans (min_le_right _ _)
        have h1 : L * (3 * r₀) ≤ L * (3 * (ε_m / (12 * L))) := by gcongr
        have h2 : L * (3 * (ε_m / (12 * L))) = ε_m / 4 := by field_simp [hL.ne']; ring
        linarith
      have hLdz : L * ‖z - (x : ℂ)‖ ≤ L * (3 * r₀) := mul_le_mul_of_nonneg_left hdz hL.le
      dsimp only [L] at hLdz
      calc ‖companionStieltjesExt (c k) (H k) z - companionStieltjesExt c₀ H₀ (x : ℂ)‖
          ≤ ‖companionStieltjesExt (c k) (H k) z - companionStieltjesExt (c k) (H k) (x : ℂ)‖ +
              ‖companionStieltjesExt (c k) (H k) (x : ℂ) - companionStieltjesExt c₀ H₀ (x : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * (3 * r₀) + ε_m / 2 := by dsimp only [L]; linarith
        _ ≤ ε_m := by linarith
  have hden_k : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) u,
      δ₀ ≤ ‖1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z‖ := fun z hz t ht ↦ by
    obtain ⟨x, hx, hdiff⟩ := hproj z hz
    have h0 := (hreal0 x hx).1 t ht
    have hpert : ‖(1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ)) -
        (1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z)‖ ≤ δ₀ := by
      have hrew : (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ)) -
          (1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z) =
          -((t : ℂ) * (companionStieltjesExt (c k) (H k) z -
            companionStieltjesExt c₀ H₀ (x : ℂ))) := by ring
      rw [hrew, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hε1 : ε_m ≤ δ₀ / (u + 1) := min_le_left _ _
      calc t * ‖companionStieltjesExt (c k) (H k) z - companionStieltjesExt c₀ H₀ (x : ℂ)‖
          ≤ u * ε_m := mul_le_mul ht.2 hdiff (norm_nonneg _) hu_nn
        _ ≤ u * (δ₀ / (u + 1)) := by gcongr
        _ ≤ (u + 1) * (δ₀ / (u + 1)) := by gcongr; linarith
        _ = δ₀ := mul_div_cancel₀ δ₀ (by positivity)
    have hrev := norm_sub_norm_le (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))
      (1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z)
    linarith
  have hJ_k : ∀ z ∈ U, c₁ ≤ ‖1 - silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z)‖ :=
    fun z hz ↦ by
      obtain ⟨x, hx, hdiff⟩ := hproj z hz
      have h0 := (hreal0 x hx).2
      have hJ_x := hJk x hx
      have hJ_lip : ‖silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z) -
          silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ))‖ ≤ c₁ := by
        have := (hH k).isProbabilityMeasure
        rw [silversteinJ_def, silversteinJ_def, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hc_nn k)]
        have hint1 : Integrable (fun t : ℝ ↦ ((t : ℂ) * companionStieltjesExt (c k) (H k) z /
            (1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z)) ^ 2) (H k) :=
          (hH k).integrable_of_continuousOn <| (ContinuousOn.div
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
            (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul
              continuousOn_const))
            fun t ht h ↦ by
              simp only [Pi.add_apply, Pi.mul_apply] at h
              have h1 := hden_k z hz t ⟨ht.1, ht.2.trans (hH_ub k)⟩
              rw [h, norm_zero] at h1; linarith).pow 2
        have hint2 : Integrable (fun t : ℝ ↦ ((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2) (H k) :=
          (hH k).integrable_of_continuousOn <| (ContinuousOn.div
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
            (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul
              continuousOn_const))
            fun t ht h ↦ by
              simp only [Pi.add_apply, Pi.mul_apply] at h
              have h1 := (hreal0 x hx).1 t ⟨ht.1, ht.2.trans (hH_ub k)⟩
              rw [h, norm_zero] at h1; linarith).pow 2
        rw [← integral_sub hint1 hint2]
        have hbd_ae : ∀ᵐ t : ℝ ∂(H k),
            ‖((t : ℂ) * companionStieltjesExt (c k) (H k) z /
                (1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z)) ^ 2 -
              ((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
                (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2‖ ≤
              (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ε_m :=
          (hH k).ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
            have htu : t ∈ Icc (0 : ℝ) u := ⟨ht.1, ht.2.trans (hH_ub k)⟩
            have h1 := norm_silversteinJ_kernel_sub_le hu_nn hM₀.le hδ₀ htu
              (hnorm_k z hz) (hm0_bd x hx)
              (hden_k z hz t htu) (by linarith [(hreal0 x hx).1 t htu])
            exact h1.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
        have hint_le : ‖∫ t : ℝ, (((t : ℂ) * companionStieltjesExt (c k) (H k) z /
              (1 + (t : ℂ) * companionStieltjesExt (c k) (H k) z)) ^ 2 -
            ((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
              (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2) ∂(H k)‖ ≤
            (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ε_m := by
          simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbd_ae
        have hε2 : ε_m ≤ c₁ / L_J := min_le_right _ _
        calc c k * ‖∫ t : ℝ, _ ∂(H k)‖
            ≤ (c₀ + 1) * ((2 * u ^ 2 * M₀ / δ₀ ^ 3) * ε_m) :=
              mul_le_mul hck hint_le (norm_nonneg _) (by positivity)
          _ ≤ L_J * ε_m := by dsimp only [L_J]; nlinarith [hε_m]
          _ ≤ L_J * (c₁ / L_J) := by gcongr
          _ = c₁ := mul_div_cancel₀ c₁ hLJ.ne'
      have htot : ‖(1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))) -
          (1 - silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z))‖ ≤ 2 * c₁ := by
        have hrew : (1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))) -
            (1 - silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z)) =
            (silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z) -
              silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ))) +
            (silversteinJ (c k) (H k) (companionStieltjesExt c₀ H₀ (x : ℂ)) -
              silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))) := by ring
        rw [hrew]
        exact (norm_add_le _ _).trans (by linarith)
      have hrev := norm_sub_norm_le
        (1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)))
        (1 - silversteinJ (c k) (H k) (companionStieltjesExt (c k) (H k) z))
      linarith
  exact ⟨hhol, hreal_k, hnorm_k, hden_k, hJ_k⟩

end UniformEdgeRegularity

end ProbabilityTheory
