module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEnsemble

import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceEdgeBound
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceIsotropicLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceNormBound
import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeGreenComparison
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedAlignment
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSecular
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSecularCore
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedStickingProof
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Johnstone--BBP Spiked Edge Universality and Almost-Sure BBP Phase Transition

This module proves Clauses 2 and 3 (almost-sure BBP outlier and bulk-sticking eigenvalue limits
and eigenvector alignment/delocalization limits) and combines them with Clause 1 from
`SpikedStickingProof` to prove `ProbabilityTheory.johnstone_bbp_spiked_edge_universality_proof`
under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open scoped Topology

namespace ProbabilityTheory

/-! ### Section 1: Deterministic Marchenko--Pastur Stieltjes convergence -/

section StieltjesConvergence

private lemma tendsto_natCast_rpow_neg_local {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
    rw [Function.comp_apply, neg_neg]

private lemma continuous_marchenkoPasturUpperEdge_local : Continuous marchenkoPasturUpperEdge := by
  have heq : marchenkoPasturUpperEdge = fun x : ℝ ↦ (1 + Real.sqrt x) ^ 2 :=
    funext marchenkoPasturUpperEdge_def
  rw [heq]; fun_prop

private lemma mpStieltjes_eq_resolventTransform {γ : ℝ} (hγ : 0 ≤ γ) (w : ℂ) :
    mpStieltjes γ w = resolventTransform (marchenkoPasturMeasure γ) w := by
  rw [mpStieltjes_def, marchenkoPasturMeasure_eq_marchenkoPastur hγ]
  have hnn : γ.toNNReal = ⟨γ, hγ⟩ := by ext; exact Real.coe_toNNReal γ hγ
  rw [hnn]

private lemma mpStieltjes_diff_mul_eq {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    {w : ℂ} (hw : 0 < w.im) :
    (mpStieltjes γ₁ w - mpStieltjes γ₂ w) *
      ((γ₂ : ℂ) * (1 + w * mpStieltjes γ₂ w) + (γ₂ : ℂ) * (1 + w * mpStieltjes γ₁ w) +
        (w - ((1 + γ₂ : ℝ) : ℂ))) =
      ((γ₂ - γ₁ : ℝ) : ℂ) * mpStieltjes γ₁ w * (1 + w * mpStieltjes γ₁ w) := by
  have hq1 := mpStieltjesScaled_quad_eq zero_lt_one hγ₁ hw
  have hq2 := mpStieltjesScaled_quad_eq zero_lt_one hγ₂ hw
  simp only [mpStieltjesScaled_one, one_pow, one_mul] at hq1 hq2
  push_cast at hq1 hq2 ⊢
  linear_combination hq1 - hq2

private lemma norm_mpStieltjes_diff_mul_denom_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {w : ℂ} (hw : 0 < w.im) :
    ‖mpStieltjes γ₁ w - mpStieltjes γ₂ w‖ *
      ‖(γ₂ : ℂ) * (1 + w * mpStieltjes γ₂ w) + (γ₂ : ℂ) * (1 + w * mpStieltjes γ₁ w) +
        (w - ((1 + γ₂ : ℝ) : ℂ))‖ ≤
      |γ₁ - γ₂| * ((1 + (Real.sqrt γ₁)⁻¹) / ‖w‖) * (Real.sqrt γ₁)⁻¹ := by
  rw [← norm_mul, mpStieltjes_diff_mul_eq hγ₁.le hγ₂.le hw, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hm1 : ‖mpStieltjes γ₁ w‖ ≤ (1 + (Real.sqrt γ₁)⁻¹) / ‖w‖ := by
    simpa [mpStieltjesScaled_one] using norm_mpStieltjesScaled_le zero_lt_one hγ₁ hw
  have hs1 : ‖1 + w * mpStieltjes γ₁ w‖ ≤ (Real.sqrt γ₁)⁻¹ := by
    simpa [mpStieltjesScaled_one] using norm_one_add_mul_mpStieltjesScaled_le zero_lt_one hγ₁ hw
  calc |γ₁ - γ₂| * ‖mpStieltjes γ₁ w‖ * ‖1 + w * mpStieltjes γ₁ w‖
      ≤ |γ₁ - γ₂| * ((1 + (Real.sqrt γ₁)⁻¹) / ‖w‖) * ‖1 + w * mpStieltjes γ₁ w‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)) (norm_nonneg _)
    _ ≤ |γ₁ - γ₂| * ((1 + (Real.sqrt γ₁)⁻¹) / ‖w‖) * (Real.sqrt γ₁)⁻¹ :=
        mul_le_mul_of_nonneg_left hs1 (by positivity)

private lemma tendsto_mpStieltjes_fixed_im {γSeq : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hγSeq : Tendsto γSeq atTop (nhds γ)) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n ↦ mpStieltjes (γSeq n) z) atTop
      (nhds (resolventTransform (marchenkoPasturMeasure γ) z)) := by
  rw [← mpStieltjes_eq_resolventTransform hγ.le z, tendsto_iff_norm_sub_tendsto_zero]
  have hz_norm : z.im ≤ ‖z‖ := Complex.im_le_norm z
  have hz_pos : 0 < ‖z‖ := hz.trans_le hz_norm
  set C : ℝ := ((1 + (Real.sqrt (γ / 2))⁻¹) / ‖z‖) * (Real.sqrt (γ / 2))⁻¹ / z.im
  have hlim : Tendsto (fun n ↦ |γSeq n - γ| * C) atTop (nhds 0) := by
    have h0 : Tendsto (fun n ↦ |γSeq n - γ|) atTop (nhds 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hγSeq
    simpa using h0.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hγSeq.eventually (Ioi_mem_nhds (show γ / 2 < γ by linarith))] with n hn
  have hγn_pos : 0 < γSeq n := (by linarith : (0 : ℝ) < γ / 2).trans hn
  set D : ℂ := (γ : ℂ) * (1 + z * mpStieltjes γ z) + (γ : ℂ) * (1 + z * mpStieltjes (γSeq n) z) +
    (z - ((1 + γ : ℝ) : ℂ))
  have hD_im : z.im ≤ D.im := by
    have h1 : 0 < (1 + z * mpStieltjes γ z).im := by
      simpa [mpStieltjesScaled_one] using im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγ.le hz
    have h2 : 0 < (1 + z * mpStieltjes (γSeq n) z).im := by
      simpa [mpStieltjesScaled_one] using
        im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγn_pos.le hz
    have hDeq : D.im = γ * (1 + z * mpStieltjes γ z).im +
        γ * (1 + z * mpStieltjes (γSeq n) z).im + z.im := by
      dsimp only [D]
      simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero]
    nlinarith
  have hD_norm : z.im ≤ ‖D‖ := hD_im.trans (Complex.im_le_norm D)
  have hsq_le : (Real.sqrt (γSeq n))⁻¹ ≤ (Real.sqrt (γ / 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hn.le)
  have hmul := norm_mpStieltjes_diff_mul_denom_le hγn_pos hγ hz
  have hprod : ‖mpStieltjes (γSeq n) z - mpStieltjes γ z‖ * z.im ≤
      |γSeq n - γ| * ((1 + (Real.sqrt (γ / 2))⁻¹) / ‖z‖) * (Real.sqrt (γ / 2))⁻¹ := by
    calc ‖mpStieltjes (γSeq n) z - mpStieltjes γ z‖ * z.im
        ≤ ‖mpStieltjes (γSeq n) z - mpStieltjes γ z‖ * ‖D‖ :=
          mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _)
      _ ≤ |γSeq n - γ| * ((1 + (Real.sqrt (γSeq n))⁻¹) / ‖z‖) * (Real.sqrt (γSeq n))⁻¹ := hmul
      _ ≤ |γSeq n - γ| * ((1 + (Real.sqrt (γ / 2))⁻¹) / ‖z‖) * (Real.sqrt (γ / 2))⁻¹ := by
          gcongr
  have hdiv := (le_div_iff₀ hz).mpr hprod
  refine hdiv.trans_eq ?_
  dsimp only [C]; ring

private lemma norm_mpStieltjes_im_sub_real_le {γ q η : ℝ} (hγ : 0 < γ)
    (hq : marchenkoPasturUpperEdge γ < q) (hη : 0 < η) :
    ‖mpStieltjes γ ((q : ℂ) + (η : ℂ) * I) - (marchenkoPasturStieltjes γ q : ℂ)‖ ≤
      η / (q - marchenkoPasturUpperEdge γ) ^ 2 := by
  set y : ℝ≥0 := ⟨γ, hγ.le⟩
  set μ : Measure ℝ := TauCeti.Probability.marchenkoPastur y
  set w : ℂ := (q : ℂ) + (η : ℂ) * I
  set δ : ℝ := q - marchenkoPasturUpperEdge γ
  have hδ : 0 < δ := sub_pos.mpr hq
  have hμ_eq : marchenkoPasturMeasure γ = μ := marchenkoPasturMeasure_eq_marchenkoPastur hγ.le
  have h1 : mpStieltjes γ w = ∫ x : ℝ, ((x : ℂ) - w)⁻¹ ∂μ := by
    rw [mpStieltjes_eq_resolventTransform hγ.le w, hμ_eq, resolventTransform_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv']
  have hint2 : Integrable (fun x : ℝ ↦ (((x - q)⁻¹ : ℝ) : ℂ)) μ := by
    have hr : Integrable (fun x : ℝ ↦ (x - q)⁻¹) μ :=
      hμ_eq ▸ integrable_sub_inv_marchenkoPasturMeasure hq
    exact Complex.ofRealCLM.integrable_comp hr
  have h2 : (marchenkoPasturStieltjes γ q : ℂ) = ∫ x : ℝ, (((x - q)⁻¹ : ℝ) : ℂ) ∂μ := by
    have hr : Integrable (fun x : ℝ ↦ (x - q)⁻¹) μ :=
      hμ_eq ▸ integrable_sub_inv_marchenkoPasturMeasure hq
    rw [← integral_sub_inv_marchenkoPasturMeasure hγ.le hq, hμ_eq]
    exact (Complex.ofRealCLM.integral_comp_comm hr).symm
  have hint1 : Integrable (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹) μ := by
    have hne (x : ℝ) : (x : ℂ) - w ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [w, Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, zero_sub,
        Complex.ofReal_re, Complex.zero_im, neg_eq_zero] at him
      exact hη.ne' him
    have hcont : Continuous (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
    refine (integrable_const (η⁻¹)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_inv]
    have him : η ≤ ‖(x : ℂ) - w‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) - w)
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, w, Complex.add_im,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
        zero_sub, abs_neg, abs_of_pos hη] at h
      exact h
    exact inv_anti₀ hη him
  have hae : ∀ᵐ (x : ℝ) ∂μ, ‖((x : ℂ) - w)⁻¹ - (((x - q)⁻¹ : ℝ) : ℂ)‖ ≤ η / δ ^ 2 := by
    have hsupp := ae_mem_Icc_marchenkoPasturMeasure γ
    rw [hμ_eq] at hsupp
    filter_upwards [hsupp] with x hx
    have hxq : δ ≤ q - x := by linarith [hx.2]
    have ha : (x : ℂ) - w ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [w, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
        zero_sub, Complex.zero_im, neg_eq_zero] at him
      exact hη.ne' him
    have hb : (x : ℂ) - (q : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : x - q ≠ 0)
    have hsub : ((x : ℂ) - w)⁻¹ - (((x - q)⁻¹ : ℝ) : ℂ) =
        ((η : ℂ) * I) / (((x : ℂ) - w) * ((x : ℂ) - (q : ℂ))) := by
      push_cast
      have hne_w : (x : ℂ) - w ≠ 0 := ha
      field_simp [hne_w, hb]
      dsimp only [w]; ring
    rw [hsub, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le,
      Complex.norm_I, mul_one]
    have hnw : δ ≤ ‖(x : ℂ) - w‖ := by
      have hre := Complex.abs_re_le_norm ((x : ℂ) - w)
      have hreq : ((x : ℂ) - w).re = x - q := by simp [w]
      rw [hreq, abs_sub_comm, abs_of_pos (hδ.trans_le hxq)] at hre
      exact hxq.trans hre
    have hnq : δ ≤ ‖(x : ℂ) - (q : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (hδ.trans_le hxq)]
      exact hxq
    exact div_le_div_of_nonneg_left hη.le (sq_pos_of_pos hδ) (by nlinarith)
  rw [h1, h2, ← integral_sub hint1 hint2]
  calc ‖∫ x : ℝ, (((x : ℂ) - w)⁻¹ - (((x - q)⁻¹ : ℝ) : ℂ)) ∂μ‖
      ≤ ∫ x : ℝ, ‖((x : ℂ) - w)⁻¹ - (((x - q)⁻¹ : ℝ) : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x : ℝ, (η / δ ^ 2) ∂μ :=
        integral_mono_ae (hint1.sub hint2).norm (integrable_const _) hae
    _ = η / δ ^ 2 := by simp [integral_const]

private lemma tendsto_mpStieltjes_above_edge {γSeq ηSeq : ℕ → ℝ} {γ q : ℝ} (hγ : 0 < γ)
    (hq : marchenkoPasturUpperEdge γ < q)
    (hγSeq : Tendsto γSeq atTop (nhds γ))
    (hη_pos : ∀ᶠ n in atTop, 0 < ηSeq n) (hη_lim : Tendsto ηSeq atTop (nhds 0)) :
    Tendsto (fun n ↦ mpStieltjes (γSeq n) ((q : ℂ) + (ηSeq n : ℂ) * I)) atTop
      (nhds (marchenkoPasturStieltjes γ q : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set δ : ℝ := q - marchenkoPasturUpperEdge γ
  have hδ : 0 < δ := sub_pos.mpr hq
  have hq1 : 1 ≤ q := (one_le_marchenkoPasturUpperEdge γ).trans hq.le
  set C : ℝ := (1 + (Real.sqrt (γ / 2))⁻¹) * (Real.sqrt (γ / 2))⁻¹ / (δ / 2)
  have hlim : Tendsto (fun n ↦ |γSeq n - γ| * C + ηSeq n / δ ^ 2) atTop (nhds 0) := by
    have h0 : Tendsto (fun n ↦ |γSeq n - γ|) atTop (nhds 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hγSeq
    simpa using (h0.mul_const C).add (hη_lim.div_const (δ ^ 2))
  have hsqrt_lim : Tendsto (fun n ↦ γ * (Real.sqrt (γSeq n))⁻¹) atTop (nhds (Real.sqrt γ)) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (γSeq n)) atTop (nhds (Real.sqrt γ)) :=
      (Real.continuous_sqrt.tendsto γ).comp hγSeq
    have h2 := h1.inv₀ (Real.sqrt_pos.mpr hγ).ne'
    have h3 : γ * (Real.sqrt γ)⁻¹ = Real.sqrt γ := by
      rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hγ).ne', Real.mul_self_sqrt hγ.le]
    simpa [h3] using h2.const_mul γ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hη_pos,
    hγSeq.eventually (Ioi_mem_nhds (show γ / 2 < γ by linarith)),
    hsqrt_lim.eventually (Iio_mem_nhds (show Real.sqrt γ < Real.sqrt γ + δ / 2 by linarith))] with
    n hηn hγn hsqn
  have hγn_pos : 0 < γSeq n := (by linarith : (0 : ℝ) < γ / 2).trans hγn
  set w : ℂ := (q : ℂ) + (ηSeq n : ℂ) * I
  have hw_im : 0 < w.im := by simp [w, hηn]
  have hw_norm : 1 ≤ ‖w‖ := by
    have hre : w.re = q := by simp [w]
    exact hq1.trans (hre ▸ Complex.re_le_norm w)
  have hpiece1 := norm_mpStieltjes_im_sub_real_le hγ hq hηn
  set D : ℂ := (γ : ℂ) * (1 + w * mpStieltjes γ w) + (γ : ℂ) * (1 + w * mpStieltjes (γSeq n) w) +
    (w - ((1 + γ : ℝ) : ℂ))
  have hD_norm : δ / 2 ≤ ‖D‖ := by
    have hw_sub : 2 * Real.sqrt γ + δ ≤ ‖w - ((1 + γ : ℝ) : ℂ)‖ := by
      have hre : (w - ((1 + γ : ℝ) : ℂ)).re = 2 * Real.sqrt γ + δ := by
        simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        linarith [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le]
      exact hre ▸ Complex.re_le_norm _
    have ht1 : ‖(γ : ℂ) * (1 + w * mpStieltjes γ w)‖ ≤ Real.sqrt γ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
      have hs : ‖1 + w * mpStieltjes γ w‖ ≤ (Real.sqrt γ)⁻¹ := by
        simpa [mpStieltjesScaled_one] using
          norm_one_add_mul_mpStieltjesScaled_le zero_lt_one hγ hw_im
      calc γ * ‖1 + w * mpStieltjes γ w‖ ≤ γ * (Real.sqrt γ)⁻¹ :=
            mul_le_mul_of_nonneg_left hs hγ.le
        _ = Real.sqrt γ := by
            rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hγ).ne', Real.mul_self_sqrt hγ.le]
    have ht2 : ‖(γ : ℂ) * (1 + w * mpStieltjes (γSeq n) w)‖ ≤ γ * (Real.sqrt (γSeq n))⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
      have hs : ‖1 + w * mpStieltjes (γSeq n) w‖ ≤ (Real.sqrt (γSeq n))⁻¹ := by
        simpa [mpStieltjesScaled_one] using
          norm_one_add_mul_mpStieltjesScaled_le zero_lt_one hγn_pos hw_im
      exact mul_le_mul_of_nonneg_left hs hγ.le
    have hsplit : w - ((1 + γ : ℝ) : ℂ) = D - (γ : ℂ) * (1 + w * mpStieltjes γ w) -
        (γ : ℂ) * (1 + w * mpStieltjes (γSeq n) w) := by dsimp only [D]; ring
    have htri : ‖w - ((1 + γ : ℝ) : ℂ)‖ ≤ ‖D‖ +
        ‖(γ : ℂ) * (1 + w * mpStieltjes γ w)‖ +
        ‖(γ : ℂ) * (1 + w * mpStieltjes (γSeq n) w)‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hpiece2 : ‖mpStieltjes (γSeq n) w - mpStieltjes γ w‖ ≤ |γSeq n - γ| * C := by
    have hsq_le : (Real.sqrt (γSeq n))⁻¹ ≤ (Real.sqrt (γ / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hγn.le)
    have hmul := norm_mpStieltjes_diff_mul_denom_le hγn_pos hγ hw_im
    have hprod : ‖mpStieltjes (γSeq n) w - mpStieltjes γ w‖ * (δ / 2) ≤
        |γSeq n - γ| * ((1 + (Real.sqrt (γ / 2))⁻¹) * (Real.sqrt (γ / 2))⁻¹) := by
      calc ‖mpStieltjes (γSeq n) w - mpStieltjes γ w‖ * (δ / 2)
          ≤ ‖mpStieltjes (γSeq n) w - mpStieltjes γ w‖ * ‖D‖ :=
            mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _)
        _ ≤ |γSeq n - γ| * ((1 + (Real.sqrt (γSeq n))⁻¹) / ‖w‖) * (Real.sqrt (γSeq n))⁻¹ := hmul
        _ ≤ |γSeq n - γ| * (1 + (Real.sqrt (γSeq n))⁻¹) * (Real.sqrt (γSeq n))⁻¹ := by
            gcongr; exact div_le_self (by positivity) hw_norm
        _ ≤ |γSeq n - γ| * (1 + (Real.sqrt (γ / 2))⁻¹) * (Real.sqrt (γ / 2))⁻¹ := by gcongr
        _ = |γSeq n - γ| * ((1 + (Real.sqrt (γ / 2))⁻¹) * (Real.sqrt (γ / 2))⁻¹) := by ring
    have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mpr hprod
    refine hdiv.trans_eq ?_
    dsimp only [C]; ring
  calc ‖mpStieltjes (γSeq n) w - (marchenkoPasturStieltjes γ q : ℂ)‖
      ≤ ‖mpStieltjes (γSeq n) w - mpStieltjes γ w‖ +
          ‖mpStieltjes γ w - (marchenkoPasturStieltjes γ q : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |γSeq n - γ| * C + ηSeq n / δ ^ 2 := add_le_add hpiece2 hpiece1

end StieltjesConvergence

/-! ### Section 2: Borel--Cantelli and almost-sure bulk spectral convergence -/

section AlmostSureEnsemble

private lemma ae_eventually_notMem_of_le_rpow_neg_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → Set Ω} (hbd : ∀ᶠ n : ℕ in atTop, P.real (s n) ≤ (n : ℝ) ^ (-(2 : ℝ))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ s n := by
  refine MeasureTheory.ae_eventually_notMem ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbd
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hfin : Summable (fun n : ℕ ↦ if n < N then 1 - (n : ℝ) ^ (-(2 : ℝ)) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
      split_ifs with h
      · exact absurd (Finset.mem_range.mpr h) hn
      · rfl
  have hdom : Summable (fun n : ℕ ↦ if n < N then (1 : ℝ) else (n : ℝ) ^ (-(2 : ℝ))) := by
    refine (h2.add hfin).congr fun n ↦ ?_
    split_ifs <;> ring
  have hle1 (n : ℕ) : P.real (s n) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hs_sum : Summable (fun n : ℕ ↦ P.real (s n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ by
        split_ifs with h
        · exact hle1 n
        · exact hN n (not_lt.mp h)) hdom
  have hP_eq (n : ℕ) : P (s n) = ENNReal.ofReal (P.real (s n)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  simp_rw [hP_eq]
  exact hs_sum.tsum_ofReal_ne_top

private lemma col_unit_sum_sq_local {p r : ℕ} {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1)
    {W : Matrix (Fin p) (Fin p) ℂ} (hW : W.IsHermitian) (k : Fin r) :
    ∑ i : Fin p, ‖(hW.eigenvectorUnitary.valᴴ *ᵥ (fun j ↦ V j k)) i‖ ^ 2 = 1 := by
  set U : Matrix (Fin p) (Fin p) ℂ := hW.eigenvectorUnitary.val
  set vk : Fin p → ℂ := fun j ↦ V j k
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hsw : star (Uᴴ *ᵥ vk) = star vk ᵥ* U := by
    ext i; simp [U, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have h1 : star (Uᴴ *ᵥ vk) ⬝ᵥ (Uᴴ *ᵥ vk) = star vk ⬝ᵥ vk := by
    rw [hsw, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have h2 : star vk ⬝ᵥ vk = 1 := by
    have h := congrFun (congrFun hV k) k
    simpa [vk, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.one_apply_eq] using h
  have hterm (i : Fin p) : (star ((Uᴴ *ᵥ vk) i) * (Uᴴ *ᵥ vk) i).re = ‖(Uᴴ *ᵥ vk) i‖ ^ 2 := by
    rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [dotProduct, Pi.star_apply, Complex.re_sum, hterm, Complex.one_re] using
    congrArg Complex.re (h1.trans h2)

private lemma norm_entry_resolvent_sub_im_le {p r : ℕ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hV : Vᴴ * V = 1) (hW : W.IsHermitian)
    {q δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hE : ∀ i, hW.eigenvalues i ≤ q - δ) (k l : Fin r) :
    ‖(Vᴴ * (W - (q : ℂ) • 1)⁻¹ * V -
        Vᴴ * (W - ((q : ℂ) + (η : ℂ) * I) • 1)⁻¹ * V) k l‖ ≤ η / δ ^ 2 := by
  set w : ℂ := (q : ℂ) + (η : ℂ) * I
  have hq_not : (q : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW (E := q) fun i ↦ by linarith [hE i]
  have hw_not : w ∉ spectrum ℂ W := by
    rw [hW.spectrum_eq_image_range]; rintro ⟨_, ⟨i, rfl⟩, hi⟩
    have him := congrArg Complex.im hi
    simp only [w, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.ofReal_re, add_zero, zero_add] at him
    exact hη.ne' him.symm
  set U : Matrix (Fin p) (Fin p) ℂ := hW.eigenvectorUnitary.val
  set vk : Fin p → ℂ := fun i ↦ V i k
  set vl : Fin p → ℂ := fun i ↦ V i l
  have hentry (z : ℂ) : (Vᴴ * (W - z • 1)⁻¹ * V) k l =
      star vk ⬝ᵥ ((W - z • 1)⁻¹ *ᵥ vl) := by
    simp only [vk, vl, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.sub_apply, hentry (q : ℂ), hentry w,
    quadratic_form_inv_sub_eq_sum hW hq_not vk vl,
    quadratic_form_inv_sub_eq_sum hW hw_not vk vl, ← Finset.sum_sub_distrib]
  have hterm (i : Fin p) :
      ‖star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ * (Uᴴ *ᵥ vl) i) -
        star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - w)⁻¹ * (Uᴴ *ᵥ vl) i)‖ ≤
      (η / δ ^ 2) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) := by
    have hfac :
        star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ * (Uᴴ *ᵥ vl) i) -
          star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - w)⁻¹ * (Uᴴ *ᵥ vl) i) =
        star ((Uᴴ *ᵥ vk) i) * ((((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ -
          ((hW.eigenvalues i : ℂ) - w)⁻¹) * (Uᴴ *ᵥ vl) i) := by ring
    rw [hfac, norm_mul, norm_star, norm_mul]
    have hd : δ ≤ q - hW.eigenvalues i := by linarith [hE i]
    have hdiff : ‖((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ - ((hW.eigenvalues i : ℂ) - w)⁻¹‖ ≤
        η / δ ^ 2 := by
      have ha : (hW.eigenvalues i : ℂ) - (q : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith : hW.eigenvalues i - q ≠ 0)
      have hb : (hW.eigenvalues i : ℂ) - w ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [w, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im,
          Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
          zero_sub, Complex.zero_im, neg_eq_zero] at him
        exact hη.ne' him
      have heq : ((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ - ((hW.eigenvalues i : ℂ) - w)⁻¹ =
          (-((η : ℂ) * I)) /
            (((hW.eigenvalues i : ℂ) - (q : ℂ)) * ((hW.eigenvalues i : ℂ) - w)) := by
        field_simp [ha, hb]; dsimp only [w]; ring
      rw [heq, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le,
        Complex.norm_I, mul_one, norm_mul]
      have hna : δ ≤ ‖(hW.eigenvalues i : ℂ) - (q : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_pos (hδ.trans_le hd)]
        exact hd
      have hnb : δ ≤ ‖(hW.eigenvalues i : ℂ) - w‖ := by
        have hre := Complex.abs_re_le_norm ((hW.eigenvalues i : ℂ) - w)
        have hreq : ((hW.eigenvalues i : ℂ) - w).re = hW.eigenvalues i - q := by simp [w]
        rw [hreq, abs_sub_comm, abs_of_pos (hδ.trans_le hd)] at hre
        exact hd.trans hre
      exact div_le_div_of_nonneg_left hη.le (sq_pos_of_pos hδ) (by nlinarith)
    calc ‖(Uᴴ *ᵥ vk) i‖ *
          (‖((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ - ((hW.eigenvalues i : ℂ) - w)⁻¹‖ *
            ‖(Uᴴ *ᵥ vl) i‖)
        ≤ ‖(Uᴴ *ᵥ vk) i‖ * ((η / δ ^ 2) * ‖(Uᴴ *ᵥ vl) i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
            (norm_nonneg _)
      _ = (η / δ ^ 2) * (‖(Uᴴ *ᵥ vk) i‖ * ‖(Uᴴ *ᵥ vl) i‖) := by ring
      _ ≤ (η / δ ^ 2) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖(Uᴴ *ᵥ vk) i‖ - ‖(Uᴴ *ᵥ vl) i‖)])
            (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin p,
        ‖star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - (q : ℂ))⁻¹ * (Uᴴ *ᵥ vl) i) -
          star ((Uᴴ *ᵥ vk) i) * (((hW.eigenvalues i : ℂ) - w)⁻¹ * (Uᴴ *ᵥ vl) i)‖
      ≤ ∑ i : Fin p, (η / δ ^ 2) * ((‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (η / δ ^ 2) *
          ((∑ i : Fin p, ‖(Uᴴ *ᵥ vk) i‖ ^ 2 + ∑ i : Fin p, ‖(Uᴴ *ᵥ vl) i‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = η / δ ^ 2 := by
        rw [col_unit_sum_sq_local hV hW k, col_unit_sum_sq_local hV hW l]; ring

private lemma inner_resolvent_sub_eq_entry {p n r : ℕ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (X : Matrix (Fin p) (Fin n) ℂ) (w m : ℂ) (k l : Fin r) :
    ⟪WithLp.toLp 2 (fun i ↦ V i k),
      Matrix.toEuclideanLin (Matrix.sampleCovResolvent X w - m • 1)
        (WithLp.toLp 2 (fun i ↦ V i l))⟫_ℂ =
      (Vᴴ * Matrix.sampleCovResolvent X w * V) k l -
        (m • (1 : Matrix (Fin r) (Fin r) ℂ)) k l := by
  set vk : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (fun i ↦ V i k)
  set vl : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (fun i ↦ V i l)
  have hone : Matrix.toEuclideanLin (1 : Matrix (Fin p) (Fin p) ℂ) vl = vl := by
    apply WithLp.ofLp_injective 2; simp
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone, inner_sub_right,
    inner_smul_right]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, vk, vl]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · have hkl : ⟪vk, vl⟫_ℂ = (1 : Matrix (Fin r) (Fin r) ℂ) k l := by
      have h := congrFun (congrFun hV k) l
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa [vk, vl, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
        using h
    rw [hkl, Matrix.smul_apply, smul_eq_mul]

private lemma norm_col_le_one_of_unit {p r : ℕ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (k : Fin r) : ‖WithLp.toLp 2 (fun i ↦ V i k)‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 (fun i ↦ V i k)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := congrArg Complex.re (congrFun (congrFun hV k) k)
    have hterm (i : Fin p) : (star (V i k) * V i k).re = ‖V i k‖ ^ 2 := by
      rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, hterm, Complex.one_re] at h
    exact h
  have h1 : ‖WithLp.toLp 2 (fun i ↦ V i k)‖ = 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ V i k))]
  exact h1.le

private lemma ae_sampleCov_upperEdge_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γMin γMax : ℝ} (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ hp : 0 < pDim n,
      (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀ ⟨0, by simpa using hp⟩ ≤
        marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 6) := by
  obtain ⟨N₀, _, hbd⟩ := sampleCovariance_upperEdge_eigenvalue_bound hγMin hγ_le hX hγ_bounds
    (show (0 : ℝ) < 1 / 6 by norm_num) (show (0 : ℝ) < 2 by norm_num)
  have hae := ae_eventually_notMem_of_le_rpow_neg_two
    (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ hbd n hn⟩)
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with n hn hp
  by_contra hlt
  exact hn ⟨hp, not_le.mp hlt⟩

private lemma bulk_probe_bounds {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    let δm : ℝ := Real.sqrt γ / ((m : ℝ) + 1)
    let Em : ℝ := marchenkoPasturUpperEdge γ - δm
    let Sm : ℝ := Real.sqrt ((Em - marchenkoPasturLowerEdge γ) *
      (marchenkoPasturUpperEdge γ - Em))
    let cm : ℝ := Sm / (4 * (Em + 1 + (1 + Real.sqrt γ)) ^ 2)
    let ηm : ℝ := min 1 (min (Sm / 2) (cm * δm ^ 2 / 4))
    0 < δm ∧ marchenkoPasturLowerEdge γ < Em ∧ Em < marchenkoPasturUpperEdge γ ∧
      1 ≤ Em ∧ 0 < Sm ∧ 0 < cm ∧ 0 < ηm ∧ ηm ≤ 1 ∧ ηm ≤ Sm / 2 ∧ ηm / δm ^ 2 ≤ cm / 4 := by
  intro δm Em Sm cm ηm
  have hδ_pos : 0 < δm := div_pos (Real.sqrt_pos.mpr hγ) (by positivity)
  have hδ_le : δm ≤ Real.sqrt γ :=
    div_le_self (Real.sqrt_nonneg γ) (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
  have hEm_lt : Em < marchenkoPasturUpperEdge γ := by dsimp only [Em]; linarith
  have hEm_gt : marchenkoPasturLowerEdge γ < Em := by
    dsimp only [Em]; rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    nlinarith
  have hEm_ge1 : 1 ≤ Em := by
    dsimp only [Em]; linarith [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le]
  have hSm_pos : 0 < Sm := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hEm_gt) (sub_pos.mpr hEm_lt))
  have hcm_pos : 0 < cm := by dsimp only [cm]; positivity
  have hη_pos : 0 < ηm := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hη_le1 : ηm ≤ 1 := min_le_left _ _
  have hη_leS : ηm ≤ Sm / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_c : ηm / δm ^ 2 ≤ cm / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
    have h1 : ηm ≤ cm * δm ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  exact ⟨hδ_pos, hEm_gt, hEm_lt, hEm_ge1, hSm_pos, hcm_pos, hη_pos, hη_le1, hη_leS, hη_le_c⟩

private lemma ae_sampleCov_edge_eigenvalues
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ γMin γMax : ℝ} (hγ : 0 < γ) (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun n ↦
      if hk : k < pDim n then
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀ ⟨k, by simpa using hk⟩
      else 0) atTop (nhds (marchenkoPasturUpperEdge γ)) := by
  have hp_top : Tendsto pDim atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ (eventually_lt_pDim_of_tendsto_ratio hγ hratio M).mono
      fun _ h ↦ h.le
  have hup_ae := ae_sampleCov_upperEdge_bound hX hγMin hγ_le hγ_bounds
  have hup_lim : Tendsto (fun n : ℕ ↦
      marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 6))
      atTop (nhds (marchenkoPasturUpperEdge γ)) := by
    have h1 := (continuous_marchenkoPasturUpperEdge_local.tendsto γ).comp hratio
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 6)) atTop (nhds 0) :=
      tendsto_natCast_rpow_neg_local (by norm_num)
    simpa using h1.add h2
  have hlo_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      let δm : ℝ := Real.sqrt γ / ((m : ℝ) + 1)
      let Em : ℝ := marchenkoPasturUpperEdge γ - δm
      let Sm : ℝ := Real.sqrt ((Em - marchenkoPasturLowerEdge γ) *
        (marchenkoPasturUpperEdge γ - Em))
      let cm : ℝ := Sm / (4 * (Em + 1 + (1 + Real.sqrt γ)) ^ 2)
      let ηm : ℝ := min 1 (min (Sm / 2) (cm * δm ^ 2 / 4))
      let wm : ℂ := (Em : ℂ) + (ηm : ℂ) * I
      (3 / 4) * cm ≤ (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) wm).trace).im := by
    rw [ae_all_iff]
    intro m
    set δm : ℝ := Real.sqrt γ / ((m : ℝ) + 1)
    set Em : ℝ := marchenkoPasturUpperEdge γ - δm
    set Sm : ℝ := Real.sqrt ((Em - marchenkoPasturLowerEdge γ) *
      (marchenkoPasturUpperEdge γ - Em))
    set cm : ℝ := Sm / (4 * (Em + 1 + (1 + Real.sqrt γ)) ^ 2)
    set ηm : ℝ := min 1 (min (Sm / 2) (cm * δm ^ 2 / 4))
    obtain ⟨_, hEm_gt, hEm_lt, hEm_ge1, hSm_pos, hcm_pos, hη_pos, hη_le1, hη_leS, _⟩ :=
      bulk_probe_bounds hγ m
    set wm : ℂ := (Em : ℂ) + (ηm : ℂ) * I
    have hwm_re : wm.re = Em := by simp [wm]
    have hwm_im : wm.im = ηm := by simp [wm]
    have hwm_ge1 : 1 ≤ ‖wm‖ := by
      have hre : Em ≤ ‖wm‖ := by rw [← hwm_re]; exact Complex.re_le_norm wm
      exact le_trans hEm_ge1 hre
    have hwm_le : ‖wm‖ ≤ Em + 1 := by
      calc ‖wm‖ ≤ ‖(Em : ℂ)‖ + ‖(ηm : ℂ) * I‖ := norm_add_le _ _
        _ = Em + ηm := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη_pos.le]
        _ ≤ Em + 1 := by linarith
    have him_ge : cm ≤ (mpStieltjes γ wm).im := by
      have hbulk := im_mpStieltjes_ge_bulk hγ (by rw [hwm_im]; exact hη_pos)
        (by rw [hwm_re]; exact hEm_gt) (by rw [hwm_re]; exact hEm_lt)
        (by rw [hwm_re, hwm_im]; exact hη_leS)
      rw [hwm_re] at hbulk
      refine le_trans ?_ hbulk
      dsimp only [cm]
      exact div_le_div_of_nonneg_left hSm_pos.le (by positivity)
        (by nlinarith [norm_nonneg wm, Real.sqrt_nonneg γ])
    set τ : ℝ := min (1 / 4) ((Em + 2)⁻¹)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
    have hτ_lt1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hτ_inv : Em + 2 ≤ τ⁻¹ := by
      rw [← inv_inv (Em + 2)]; exact inv_anti₀ hτ_pos (min_le_right _ _)
    obtain ⟨N₀, _, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law hγMin hγ_le hX hγ_bounds
      ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 6 by norm_num) (show (0 : ℝ) < 2 by norm_num)
    have hdom_ev : ∀ᶠ n : ℕ in atTop, wm ∈ mpSpectralDomain n τ := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) + τ)) atTop (nhds 0) :=
        tendsto_natCast_rpow_neg_local (by linarith)
      filter_upwards [hpow.eventually (Iic_mem_nhds hη_pos)] with n hn
      rw [mpSpectralDomain_def, hwm_im]
      exact ⟨hη_pos, (min_le_left _ _).trans (by linarith),
        (by linarith : ‖wm‖ ≤ Em + 2).trans hτ_inv, hn,
        (by linarith : ηm ≤ Em + 2).trans hτ_inv⟩
    have hbad : ∀ᶠ n : ℕ in atTop,
        P.real {ω : Ω | (n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) * ηm) <
          ‖((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) wm).trace -
            mpStieltjes ((pDim n : ℝ) / n) wm‖} ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop N₀, hdom_ev] with n hn hw_dom
      refine (measureReal_mono ?_).trans (hlaw n hn hw_dom)
      intro ω hω hgood
      have h2 := hgood.2.1
      rw [mpStieltjesScaled_one, hwm_im] at h2
      exact not_lt_of_ge h2 hω
    have hgood_ae := ae_eventually_notMem_of_le_rpow_neg_two hbad
    have hm_lim : Tendsto (fun n ↦ (mpStieltjes ((pDim n : ℝ) / n) wm).im) atTop
        (nhds (mpStieltjes γ wm).im) := by
      have h1 := tendsto_mpStieltjes_fixed_im hγ hratio (by rw [hwm_im]; exact hη_pos)
      rw [← mpStieltjes_eq_resolventTransform hγ.le wm] at h1
      exact (Complex.continuous_im.tendsto _).comp h1
    have herr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) * ηm))
        atTop (nhds 0) := by
      have h56 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 : ℝ) / 6) / ηm) atTop (nhds 0) := by
        simpa only [zero_div] using (tendsto_natCast_rpow_neg_local
          (show -(5 : ℝ) / 6 < 0 by norm_num)).div_const ηm
      refine h56.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_mul_eq_div_div, div_eq_mul_inv (a := (n : ℝ) ^ ((1 : ℝ) / 6))]
      congr 1
      calc (n : ℝ) ^ (-(5 : ℝ) / 6) = (n : ℝ) ^ ((1 : ℝ) / 6 + (-(1 : ℝ))) := by
            congr 1; norm_num
        _ = (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ)) := Real.rpow_add hn0 _ _
        _ = (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
    filter_upwards [hgood_ae] with ω hω
    filter_upwards [hω,
      hm_lim.eventually (Ioi_mem_nhds (show (mpStieltjes γ wm).im - cm / 8 <
        (mpStieltjes γ wm).im by linarith)),
      herr_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < cm / 8 by linarith))] with
      n hnot hmn herr
    have hle : ‖((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) wm).trace -
        mpStieltjes ((pDim n : ℝ) / n) wm‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) * ηm) :=
      not_lt.mp hnot
    have him_diff : |(((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) wm).trace).im -
        (mpStieltjes ((pDim n : ℝ) / n) wm).im| ≤ (n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) * ηm) := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hle
    have htr_im : (((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) wm).trace).im =
        (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) wm).trace).im := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    rw [htr_im] at him_diff
    linarith [(abs_le.mp him_diff).1]
  filter_upwards [hup_ae, hlo_all] with ω hup hlo k
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.sqrt γ / (marchenkoPasturUpperEdge γ - a))
    set δm : ℝ := Real.sqrt γ / ((m : ℝ) + 1)
    set Em : ℝ := marchenkoPasturUpperEdge γ - δm
    set Sm : ℝ := Real.sqrt ((Em - marchenkoPasturLowerEdge γ) *
      (marchenkoPasturUpperEdge γ - Em))
    set cm : ℝ := Sm / (4 * (Em + 1 + (1 + Real.sqrt γ)) ^ 2)
    set ηm : ℝ := min 1 (min (Sm / 2) (cm * δm ^ 2 / 4))
    set wm : ℂ := (Em : ℂ) + (ηm : ℂ) * I
    obtain ⟨hδ_pos, _, _, _, _, hcm_pos, hη_pos, _, _, hη_le_c⟩ := bulk_probe_bounds hγ m
    have ha_lt : a < Em - δm := by
      have h1 : 2 * Real.sqrt γ / (marchenkoPasturUpperEdge γ - a) < (m : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (sub_pos.mpr ha)] at h1
      have h2 : 2 * δm < marchenkoPasturUpperEdge γ - a := by
        dsimp only [δm]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        linarith
      dsimp only [Em]; linarith
    have hp_big : ∀ᶠ n : ℕ in atTop, (k : ℝ) / ((pDim n : ℝ) * ηm) < cm / 4 := by
      obtain ⟨M, hM⟩ := exists_nat_gt ((4 * (k : ℝ)) / (cm * ηm))
      filter_upwards [hp_top.eventually (Filter.eventually_gt_atTop M)] with n hn
      have hp_pos : (0 : ℝ) < pDim n := Nat.cast_pos.mpr (Nat.zero_le M |>.trans_lt hn)
      have hM_lt : (4 * (k : ℝ)) / (cm * ηm) < pDim n :=
        hM.trans (Nat.cast_lt.mpr hn)
      rw [div_lt_iff₀ (mul_pos hcm_pos hη_pos)] at hM_lt
      rw [div_lt_iff₀ (mul_pos hp_pos hη_pos)]; linarith
    filter_upwards [eventually_lt_pDim_of_tendsto_ratio hγ hratio k, hlo m, hp_big] with
      n hk htr hkb
    simp only [hk, dite_true]
    by_contra hle
    push Not at hle
    have hle' : (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
        ⟨k, by simpa using hk⟩ ≤ Em - δm := hle.trans ha_lt.le
    set hH := Matrix.isHermitian_mul_conjTranspose_self (X n ω)
    have hwm_ne : wm.im ≠ 0 := by rw [show wm.im = ηm by simp [wm]]; exact hη_pos.ne'
    have hsum_eq : ((Matrix.sampleCovResolvent (X n ω) wm).trace).im =
        ∑ i : Fin (Fintype.card (Fin (pDim n))),
          ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2) := by
      rw [PaperLib.Matrix.im_trace_sampleCovResolvent_eq (X n ω) hwm_ne]
      have hre : wm.re = Em := by simp [wm]
      have him : wm.im = ηm := by simp [wm]
      simp only [hre, him]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      have hi : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := by
        rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
      rw [hi]
    set S_top := Finset.univ.filter fun i : Fin (Fintype.card (Fin (pDim n))) ↦ i.val < k
    set S_bot := Finset.univ.filter fun i : Fin (Fintype.card (Fin (pDim n))) ↦ ¬ i.val < k
    have hcard_top : S_top.card ≤ k := by
      calc S_top.card = (S_top.image Fin.val).card :=
            (Finset.card_image_of_injective S_top Fin.val_injective).symm
        _ ≤ (Finset.range k).card :=
            Finset.card_le_card fun x hx ↦ by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = k := Finset.card_range k
    have hcard_bot : S_bot.card ≤ pDim n := by
      simpa using Finset.card_le_univ S_bot
    have htop_sum : ∑ i ∈ S_top, ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2) ≤
        (k : ℝ) * ηm⁻¹ := by
      calc ∑ i ∈ S_top, ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2)
          ≤ ∑ _i ∈ S_top, ηm⁻¹ := Finset.sum_le_sum fun i _ ↦ by
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hη_pos]
            nlinarith [sq_nonneg (hH.eigenvalues₀ i - Em)]
        _ = (S_top.card : ℝ) * ηm⁻¹ := by simp
        _ ≤ (k : ℝ) * ηm⁻¹ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_top) (by positivity)
    have hbot_sum : ∑ i ∈ S_bot, ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2) ≤
        (pDim n : ℝ) * (cm / 4) := by
      calc ∑ i ∈ S_bot, ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2)
          ≤ ∑ _i ∈ S_bot, (cm / 4) := Finset.sum_le_sum fun i hi ↦ by
            have hk_le : k ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
            have heig_le : hH.eigenvalues₀ i ≤ Em - δm :=
              (hH.eigenvalues₀_antitone hk_le).trans hle'
            have hsq : δm ^ 2 ≤ (hH.eigenvalues₀ i - Em) ^ 2 := by nlinarith
            calc ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2)
                ≤ ηm / δm ^ 2 := div_le_div_of_nonneg_left hη_pos.le (sq_pos_of_pos hδ_pos)
                  (by linarith [sq_nonneg ηm])
              _ ≤ cm / 4 := hη_le_c
        _ = (S_bot.card : ℝ) * (cm / 4) := by simp
        _ ≤ (pDim n : ℝ) * (cm / 4) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_bot) (by positivity)
    have hp_pos : (0 : ℝ) < pDim n := Nat.cast_pos.mpr (Nat.zero_le k |>.trans_lt hk)
    have htr_le : (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) wm).trace).im ≤
        (k : ℝ) / ((pDim n : ℝ) * ηm) + cm / 4 := by
      rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i.val < k)]
      calc (pDim n : ℝ)⁻¹ * (∑ i ∈ S_top, ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2) +
            ∑ i ∈ S_bot, ηm / ((hH.eigenvalues₀ i - Em) ^ 2 + ηm ^ 2))
          ≤ (pDim n : ℝ)⁻¹ * ((k : ℝ) * ηm⁻¹ + (pDim n : ℝ) * (cm / 4)) :=
            mul_le_mul_of_nonneg_left (add_le_add htop_sum hbot_sum) (by positivity)
        _ = (k : ℝ) / ((pDim n : ℝ) * ηm) + cm / 4 := by field_simp [hp_pos.ne', hη_pos.ne']
    linarith
  · intro b hb
    filter_upwards [eventually_lt_pDim_of_tendsto_ratio hγ hratio k, hup,
      hup_lim.eventually (Iio_mem_nhds hb)] with n hk hupn hlt
    simp only [hk, dite_true]
    have hp0 : 0 < pDim n := Nat.zero_le k |>.trans_lt hk
    have hmono : (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
        ⟨k, by simpa using hk⟩ ≤
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
        ⟨0, by simpa using hp0⟩ :=
      (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀_antitone (Nat.zero_le k)
    exact (hmono.trans (hupn hp0)).trans_lt hlt

private lemma ae_sampleCov_resolvent_rat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ γMin γMax : ℝ} (hγ : 0 < γ) (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1) :
    ∀ᵐ ω ∂P, ∀ q : ℚ, marchenkoPasturUpperEdge γ < (q : ℝ) →
      Tendsto (fun n ↦ (V n)ᴴ * (X n ω * (X n ω)ᴴ - ((q : ℝ) : ℂ) • 1)⁻¹ * V n) atTop
        (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))) := by
  have hup_ae := ae_sampleCov_upperEdge_bound hX hγMin hγ_le hγ_bounds
  have hup_lim : Tendsto (fun n : ℕ ↦
      marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 6))
      atTop (nhds (marchenkoPasturUpperEdge γ)) := by
    have h1 := (continuous_marchenkoPasturUpperEdge_local.tendsto γ).comp hratio
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 6)) atTop (nhds 0) :=
      tendsto_natCast_rpow_neg_local (by norm_num)
    simpa using h1.add h2
  rw [ae_all_iff]
  intro q
  by_cases hq : marchenkoPasturUpperEdge γ < (q : ℝ)
  · suffices h : ∀ k l : Fin r, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦
          ((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) ((q : ℝ) : ℂ) * V n) k l) atTop
          (nhds (((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
            (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) by
      have hall : ∀ᵐ ω ∂P, ∀ k l : Fin r,
          Tendsto (fun n ↦
            ((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) ((q : ℝ) : ℂ) * V n) k l) atTop
            (nhds (((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
              (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) := by
        rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact h k
      filter_upwards [hall] with ω hω _
      have ht : Tendsto (fun n ↦ (V n)ᴴ * Matrix.sampleCovResolvent (X n ω) ((q : ℝ) : ℂ) * V n)
          atTop (nhds ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
            (1 : Matrix (Fin r) (Fin r) ℂ))) :=
        tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ hω k l
      simpa only [Matrix.sampleCovResolvent_def] using ht
    intro k l
    set δ : ℝ := ((q : ℝ) - marchenkoPasturUpperEdge γ) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hq1 : 1 ≤ (q : ℝ) := (one_le_marchenkoPasturUpperEdge γ).trans hq.le
    set τ : ℝ := min (1 / 4) (((q : ℝ) + 2)⁻¹)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
    have hτ_lt1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hτ_inv : (q : ℝ) + 2 ≤ τ⁻¹ := by
      rw [← inv_inv ((q : ℝ) + 2)]; exact inv_anti₀ hτ_pos (min_le_right _ _)
    obtain ⟨N₀, hN₀, hiso⟩ := sampleCovariance_isotropic_local_law hγMin hγ_le hX hγ_bounds
      ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 12 by norm_num) (show (0 : ℝ) < 2 by norm_num)
    set η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / 2)
    set w : ℕ → ℂ := fun n ↦ ((q : ℝ) : ℂ) + (η n : ℂ) * I
    have hη_lim : Tendsto η atTop (nhds 0) := tendsto_natCast_rpow_neg_local (by norm_num)
    have hbad : ∀ᶠ n : ℕ in atTop,
        P.real {ω : Ω | (n : ℝ) ^ ((1 : ℝ) / 12) * mpControl 1 ((pDim n : ℝ) / n) n (w n) <
          ‖⟪WithLp.toLp 2 (fun i ↦ V n i k), Matrix.toEuclideanLin
            (Matrix.sampleCovResolvent (X n ω) (w n) -
              mpStieltjesScaled 1 ((pDim n : ℝ) / n) (w n) • 1)
            (WithLp.toLp 2 (fun i ↦ V n i l))⟫_ℂ‖} ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop N₀, hV] with n hn hVn
      have hn1 : 1 ≤ n := hN₀.trans hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hη_pos : 0 < η n := Real.rpow_pos_of_pos hn0 _
      have hη_le1 : η n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
        (by norm_num)
      have hw_im : (w n).im = η n := by simp [w]
      have hw_ge1 : 1 ≤ ‖w n‖ := by
        have hre : (w n).re = (q : ℝ) := by simp [w]
        exact hq1.trans (hre ▸ Complex.re_le_norm (w n))
      have hw_le : ‖w n‖ ≤ (q : ℝ) + 1 := by
        calc ‖w n‖ ≤ ‖((q : ℝ) : ℂ)‖ + ‖(η n : ℂ) * I‖ := norm_add_le _ _
          _ = (q : ℝ) + η n := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη_pos.le]
          _ ≤ (q : ℝ) + 1 := by linarith
      have hw_dom : w n ∈ mpSpectralDomain n τ := by
        rw [mpSpectralDomain_def, hw_im]
        have hτ4 : τ ≤ 1 / 4 := min_le_left _ _
        exact ⟨hη_pos, hτ4.trans (by linarith), (by linarith : ‖w n‖ ≤ (q : ℝ) + 2).trans hτ_inv,
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith),
          (by linarith : η n ≤ (q : ℝ) + 2).trans hτ_inv⟩
      exact hiso n hn hw_dom _ _ (norm_col_le_one_of_unit hVn k) (norm_col_le_one_of_unit hVn l)
    have hiso_ae := ae_eventually_notMem_of_le_rpow_neg_two hbad
    have hm_lim : Tendsto (fun n ↦ (mpStieltjes ((pDim n : ℝ) / n) (w n) •
        (1 : Matrix (Fin r) (Fin r) ℂ)) k l) atTop
        (nhds (((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) := by
      have hm := tendsto_mpStieltjes_above_edge hγ hq hratio
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
        hη_lim
      by_cases hkl : k = l
      · subst hkl; dsimp only [w]; simpa [Matrix.one_apply_eq] using hm
      · simp [hkl]
    set C0 : ℝ := 1 + (Real.sqrt γMin)⁻¹
    have hctrl_lim : Tendsto (fun n : ℕ ↦
        Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 6) + (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 6)) atTop (nhds 0) :=
        tendsto_natCast_rpow_neg_local (by norm_num)
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (nhds 0) :=
        tendsto_natCast_rpow_neg_local (by norm_num)
      simpa using (h1.const_mul (Real.sqrt C0)).add h2
    filter_upwards [hup_ae, hiso_ae] with ω hup hiso_ω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hm_norm : Tendsto (fun n ↦ ‖(mpStieltjes ((pDim n : ℝ) / n) (w n) •
        (1 : Matrix (Fin r) (Fin r) ℂ)) k l -
        ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hm_lim
    have hsum_lim : Tendsto (fun n : ℕ ↦ η n / δ ^ 2 +
        (Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 6) + (n : ℝ) ^ (-(5 : ℝ) / 12)) +
        ‖(mpStieltjes ((pDim n : ℝ) / n) (w n) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l -
          ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) •
            (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖) atTop (nhds 0) := by
      simpa using ((hη_lim.div_const (δ ^ 2)).add hctrl_lim).add hm_norm
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
    filter_upwards [eventually_ge_atTop 1, hV, hup, hiso_ω,
      hup_lim.eventually (Iic_mem_nhds (show marchenkoPasturUpperEdge γ < (q : ℝ) - δ by
        dsimp only [δ]; linarith))] with n hn1 hVn hupn hison hq_sep
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hη_pos : 0 < η n := Real.rpow_pos_of_pos hn0 _
    have hH := Matrix.isHermitian_mul_conjTranspose_self (X n ω)
    have heig_le : ∀ i : Fin (pDim n), hH.eigenvalues i ≤ (q : ℝ) - δ := fun i ↦ by
      have hp0 : 0 < pDim n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
      have hi : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := by
        rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
      rw [hi]
      exact ((hH.eigenvalues₀_antitone (Nat.zero_le _)).trans (hupn hp0)).trans hq_sep
    have h1 : ‖((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) ((q : ℝ) : ℂ) * V n) k l -
        ((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) (w n) * V n) k l‖ ≤ η n / δ ^ 2 := by
      have hsub := norm_entry_resolvent_sub_im_le hVn hH hδ hη_pos heig_le k l
      rw [Matrix.sub_apply] at hsub
      simpa only [Matrix.sampleCovResolvent_def, w] using hsub
    have h2 : ‖((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) (w n) * V n) k l -
        (mpStieltjes ((pDim n : ℝ) / n) (w n) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ ≤
        Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 6) + (n : ℝ) ^ (-(5 : ℝ) / 12) := by
      have hnot := not_lt.mp hison
      rw [mpStieltjesScaled_one, inner_resolvent_sub_eq_entry hVn] at hnot
      refine hnot.trans ?_
      rw [mpControl_def]
      have hw_im : (w n).im = η n := by simp [w]
      rw [hw_im, mpStieltjesScaled_one]
      have hnη : (n : ℝ) * η n = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        dsimp only [η]
        calc (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
      have hγ_lo : γMin ≤ (pDim n : ℝ) / n := (hγ_bounds n hn1).1
      have hw_ge1 : 1 ≤ ‖w n‖ := by
        have hre : (w n).re = (q : ℝ) := by simp [w]
        exact hq1.trans (hre ▸ Complex.re_le_norm (w n))
      have him_le : (mpStieltjes ((pDim n : ℝ) / n) (w n)).im ≤ C0 := by
        have hnorm := norm_mpStieltjesScaled_le zero_lt_one (hγMin.trans_le hγ_lo)
          (hw_im.symm ▸ hη_pos)
        rw [mpStieltjesScaled_one] at hnorm
        have hsq : (Real.sqrt ((pDim n : ℝ) / n))⁻¹ ≤ (Real.sqrt γMin)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hγMin) (Real.sqrt_le_sqrt hγ_lo)
        exact (Complex.im_le_norm _).trans (hnorm.trans
          ((div_le_self (by positivity) hw_ge1).trans (by dsimp only [C0]; linarith)))
      have hsq_bd : Real.sqrt ((mpStieltjes ((pDim n : ℝ) / n) (w n)).im / ((n : ℝ) * η n)) ≤
          Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [hnη, div_eq_mul_inv, ← Real.rpow_neg hn0.le]
        calc Real.sqrt ((mpStieltjes ((pDim n : ℝ) / n) (w n)).im * (n : ℝ) ^ (-((1 : ℝ) / 2)))
            ≤ Real.sqrt (C0 * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right him_le (by positivity))
          _ = Real.sqrt C0 * Real.sqrt ((n : ℝ) ^ (-((1 : ℝ) / 2))) :=
              Real.sqrt_mul (by dsimp only [C0]; positivity) _
          _ = Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [Real.sqrt_eq_rpow ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]; congr 2; norm_num
      have hinv : ((n : ℝ) * η n)⁻¹ = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [hnη, ← Real.rpow_neg hn0.le]; congr 1; norm_num
      have hp1 : (n : ℝ) ^ ((1 : ℝ) / 12) * (Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 4)) =
          Real.sqrt C0 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
        have hpow : (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-(1 : ℝ) / 4) =
            (n : ℝ) ^ (-(1 : ℝ) / 6) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
        linear_combination Real.sqrt C0 * hpow
      have hp2 : (n : ℝ) ^ ((1 : ℝ) / 12) * ((n : ℝ) * η n)⁻¹ = (n : ℝ) ^ (-(5 : ℝ) / 12) := by
        rw [hinv, ← Real.rpow_add hn0]; congr 1; norm_num
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add hsq_bd (le_refl (((n : ℝ) * η n)⁻¹)))
        (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 12))
      linarith
    calc ‖((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) ((q : ℝ) : ℂ) * V n) k l -
          ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖
        ≤ ‖((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) ((q : ℝ) : ℂ) * V n) k l -
            ((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) (w n) * V n) k l‖ +
          ‖((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) (w n) * V n) k l -
            (mpStieltjes ((pDim n : ℝ) / n) (w n) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ +
          ‖(mpStieltjes ((pDim n : ℝ) / n) (w n) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l -
            ((marchenkoPasturStieltjes γ (q : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
      _ ≤ _ := add_le_add (add_le_add h1 h2) le_rfl
  · exact ae_of_all _ fun _ hq' ↦ absurd hq' hq

private lemma ae_sampleCov_resolvent_edge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ γMin γMax : ℝ} (hγ : 0 < γ) (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      let z : ℂ := (marchenkoPasturUpperEdge γ : ℂ) + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
      Tendsto (fun n ↦ (V n)ᴴ * (X n ω * (X n ω)ᴴ - z • 1)⁻¹ * V n) atTop
        (nhds ((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ))) := by
  rw [ae_all_iff]
  intro m
  set η : ℝ := ((m : ℝ) + 1)⁻¹
  set z : ℂ := (marchenkoPasturUpperEdge γ : ℂ) + (η : ℂ) * I
  have hη_pos : 0 < η := inv_pos.mpr (by positivity)
  have hη_le1 : η ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hz_im : z.im = η := by simp [z]
  have hz_ge1 : 1 ≤ ‖z‖ := by
    have hre : z.re = marchenkoPasturUpperEdge γ := by simp [z]
    exact (one_le_marchenkoPasturUpperEdge γ).trans (hre ▸ Complex.re_le_norm z)
  have hz_le : ‖z‖ ≤ marchenkoPasturUpperEdge γ + 1 := by
    calc ‖z‖ ≤ ‖(marchenkoPasturUpperEdge γ : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_add_le _ _
      _ = marchenkoPasturUpperEdge γ + η := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (marchenkoPasturUpperEdge_pos γ).le,
            Real.norm_of_nonneg hη_pos.le]
      _ ≤ marchenkoPasturUpperEdge γ + 1 := by linarith
  suffices h : ∀ k l : Fin r, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) z * V n) k l) atTop
        (nhds (((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) by
    have hall : ∀ᵐ ω ∂P, ∀ k l : Fin r,
        Tendsto (fun n ↦ ((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) z * V n) k l) atTop
          (nhds (((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
            (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact h k
    filter_upwards [hall] with ω hω
    have ht : Tendsto (fun n ↦ (V n)ᴴ * Matrix.sampleCovResolvent (X n ω) z * V n) atTop
        (nhds ((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ))) :=
      tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ hω k l
    simpa only [Matrix.sampleCovResolvent_def] using ht
  intro k l
  set τ : ℝ := min (1 / 4) ((marchenkoPasturUpperEdge γ + 2)⁻¹)
  have hτ_pos : 0 < τ :=
    lt_min (by norm_num) (inv_pos.mpr (by linarith [marchenkoPasturUpperEdge_pos γ]))
  have hτ_lt1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hτ_inv : marchenkoPasturUpperEdge γ + 2 ≤ τ⁻¹ := by
    rw [← inv_inv (marchenkoPasturUpperEdge γ + 2)]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  obtain ⟨N₀, _, hiso⟩ := sampleCovariance_isotropic_local_law hγMin hγ_le hX hγ_bounds
    ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 6 by norm_num) (show (0 : ℝ) < 2 by norm_num)
  have hdom_ev : ∀ᶠ n : ℕ in atTop, z ∈ mpSpectralDomain n τ := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) + τ)) atTop (nhds 0) :=
      tendsto_natCast_rpow_neg_local (by linarith)
    filter_upwards [hpow.eventually (Iic_mem_nhds hη_pos)] with n hn
    rw [mpSpectralDomain_def, hz_im]
    exact ⟨hη_pos, (min_le_left _ _).trans (by linarith),
      (by linarith : ‖z‖ ≤ marchenkoPasturUpperEdge γ + 2).trans hτ_inv, hn,
      (by linarith : η ≤ marchenkoPasturUpperEdge γ + 2).trans hτ_inv⟩
  have hbad : ∀ᶠ n : ℕ in atTop,
      P.real {ω : Ω | (n : ℝ) ^ ((1 : ℝ) / 6) * mpControl 1 ((pDim n : ℝ) / n) n z <
        ‖⟪WithLp.toLp 2 (fun i ↦ V n i k), Matrix.toEuclideanLin
          (Matrix.sampleCovResolvent (X n ω) z -
            mpStieltjesScaled 1 ((pDim n : ℝ) / n) z • 1)
          (WithLp.toLp 2 (fun i ↦ V n i l))⟫_ℂ‖} ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₀, hV, hdom_ev] with n hn hVn hz_dom
    exact hiso n hn hz_dom _ _ (norm_col_le_one_of_unit hVn k) (norm_col_le_one_of_unit hVn l)
  have hiso_ae := ae_eventually_notMem_of_le_rpow_neg_two hbad
  have hm_lim : Tendsto (fun n ↦ (mpStieltjes ((pDim n : ℝ) / n) z •
      (1 : Matrix (Fin r) (Fin r) ℂ)) k l) atTop
      (nhds (((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
        (1 : Matrix (Fin r) (Fin r) ℂ)) k l)) := by
    have hm := tendsto_mpStieltjes_fixed_im hγ hratio (hz_im.symm ▸ hη_pos)
    by_cases hkl : k = l
    · subst hkl; simpa [Matrix.one_apply_eq] using hm
    · simp [hkl]
  set C0 : ℝ := 1 + (Real.sqrt γMin)⁻¹
  have hctrl_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 3) + η⁻¹ * (n : ℝ) ^ (-(5 : ℝ) / 6))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (nhds 0) :=
      tendsto_natCast_rpow_neg_local (by norm_num)
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 : ℝ) / 6)) atTop (nhds 0) :=
      tendsto_natCast_rpow_neg_local (by norm_num)
    simpa using (h1.const_mul (Real.sqrt (C0 / η))).add (h2.const_mul η⁻¹)
  filter_upwards [hiso_ae] with ω hiso_ω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm_norm := tendsto_iff_norm_sub_tendsto_zero.mp hm_lim
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 3) + η⁻¹ * (n : ℝ) ^ (-(5 : ℝ) / 6)) +
      ‖(mpStieltjes ((pDim n : ℝ) / n) z • (1 : Matrix (Fin r) (Fin r) ℂ)) k l -
        ((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖) atTop (nhds 0) := by
    simpa using hctrl_lim.add hm_norm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 1, hV, hiso_ω] with n hn1 hVn hison
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h2 : ‖((V n)ᴴ * Matrix.sampleCovResolvent (X n ω) z * V n) k l -
      (mpStieltjes ((pDim n : ℝ) / n) z • (1 : Matrix (Fin r) (Fin r) ℂ)) k l‖ ≤
      Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 3) + η⁻¹ * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
    have hnot := not_lt.mp hison
    rw [mpStieltjesScaled_one, inner_resolvent_sub_eq_entry hVn] at hnot
    refine hnot.trans ?_
    rw [mpControl_def, hz_im, mpStieltjesScaled_one]
    have hγ_lo : γMin ≤ (pDim n : ℝ) / n := (hγ_bounds n hn1).1
    have him_le : (mpStieltjes ((pDim n : ℝ) / n) z).im ≤ C0 := by
      have hnorm := norm_mpStieltjesScaled_le zero_lt_one (hγMin.trans_le hγ_lo)
        (hz_im.symm ▸ hη_pos)
      rw [mpStieltjesScaled_one] at hnorm
      have hsq : (Real.sqrt ((pDim n : ℝ) / n))⁻¹ ≤ (Real.sqrt γMin)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hγMin) (Real.sqrt_le_sqrt hγ_lo)
      exact (Complex.im_le_norm _).trans (hnorm.trans
        ((div_le_self (by positivity) hz_ge1).trans (by dsimp only [C0]; linarith)))
    have hsq_bd : Real.sqrt ((mpStieltjes ((pDim n : ℝ) / n) z).im / ((n : ℝ) * η)) ≤
        Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      have heq : C0 / ((n : ℝ) * η) = (C0 / η) * (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]; field_simp [hn0.ne', hη_pos.ne']
      calc Real.sqrt ((mpStieltjes ((pDim n : ℝ) / n) z).im / ((n : ℝ) * η))
          ≤ Real.sqrt (C0 / ((n : ℝ) * η)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right him_le (by positivity))
        _ = Real.sqrt ((C0 / η) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [heq]
        _ = Real.sqrt (C0 / η) * Real.sqrt ((n : ℝ) ^ (-(1 : ℝ))) :=
            Real.sqrt_mul (by dsimp only [C0]; positivity) _
        _ = Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]; congr 2; norm_num
    have hp1 : (n : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
        Real.sqrt (C0 / η) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ) / 2) =
          (n : ℝ) ^ (-(1 : ℝ) / 3) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
      linear_combination Real.sqrt (C0 / η) * hpow
    have hp2 : (n : ℝ) ^ ((1 : ℝ) / 6) * ((n : ℝ) * η)⁻¹ =
        η⁻¹ * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
      rw [mul_inv, ← Real.rpow_neg_one (n : ℝ)]
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ (-(1 : ℝ)) =
          (n : ℝ) ^ (-(5 : ℝ) / 6) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
      linear_combination η⁻¹ * hpow
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add hsq_bd (le_refl (((n : ℝ) * η)⁻¹)))
      (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 6))
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 le_rfl)

end AlmostSureEnsemble

/-! ### Section 3: Master proof of `johnstone_bbp_spiked_edge_universality` -/

/-- Complete proof under standard Lean axioms of
`ProbabilityTheory.johnstone_bbp_spiked_edge_universality`
combining Clause 1 (`SpikedStickingProof.tendsto_spiked_bbpRescaled_tracyWidom_clause1`) with
Clauses 2 and 3 (almost-sure BBP phase transition, bulk sticking, outlier convergence, and
eigenvector alignment/delocalization). -/
theorem johnstone_bbp_spiked_edge_universality_proof
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    (θ : Fin r → ℝ) (hanti : StrictAnti θ)
    (hθ_gt : ∀ j : Fin r, -1 < θ j) (hθ_ne : ∀ j : Fin r, θ j ≠ 0) :
    ((r = 0 ∨ ∃ hr : 0 < r, θ ⟨0, hr⟩ < bbpThreshold γ) → ∀ s : ℝ,
      (IsRealDataEnsemble pDim X →
        Tendsto (fun n : ℕ ↦ P.real {ω |
          bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
          atTop (nhds (tracyWidomGOECdf s))) ∧
      (IsComplexDataEnsemble (fun _ ↦ P) pDim X →
        Tendsto (fun n : ℕ ↦ P.real {ω |
          bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
          atTop (nhds (tracyWidomGUECdf s)))) ∧
    ((IsRealDataEnsemble pDim X ∨ IsComplexDataEnsemble (fun _ ↦ P) pDim X) →
      (∀ j : Fin r, θ j ≤ bbpThreshold γ →
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          spikedTopEigenvalue (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val)
          atTop (nhds (marchenkoPasturUpperEdge γ))) ∧
        (∀ uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n)),
          IsAsymptoticUnitEigenvectorSeq P (fun n ω ↦ spikedSampleCov θ (V n) (X n ω))
            (fun n ω ↦ isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val uHat →
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2) atTop (nhds 0))) ∧
      (∀ j : Fin r, bbpThreshold γ < θ j →
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          spikedTopEigenvalue (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val)
          atTop (nhds (bbpOutlier γ (θ j)))) ∧
        (∀ uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n)),
          IsAsymptoticUnitEigenvectorSeq P (fun n ω ↦ spikedSampleCov θ (V n) (X n ω))
            (fun n ω ↦ isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val uHat →
          (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2)
            atTop (nhds (bbpAlignmentSq γ (θ j)))) ∧
          ∀ k : Fin r, k ≠ j →
            ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
              ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i k)⟫_ℂ‖ ^ 2) atTop (nhds 0)))) := by
  refine ⟨fun hsub s ↦
    tendsto_spiked_bbpRescaled_tracyWidom_clause1 hX hγ hratio V hV θ hanti hθ_gt hsub s, ?_⟩
  intro _hsym
  have hp1 : ∀ n ≥ 1, 1 ≤ pDim n := fun n hn ↦
    ((isSampleCovarianceDataEnsemble_def (fun _ ↦ P) pDim X μ).mp hX n hn).1
  obtain ⟨γMin, γMax, hγMin, hγ_lo, hγ_hi, hγ_bounds⟩ :=
    exists_aspectRatio_bounds_of_tendsto hγ hratio hp1
  have hγ_le : γMin ≤ γMax := hγ_lo.trans hγ_hi
  have hp_top : Tendsto pDim atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ (eventually_lt_pDim_of_tendsto_ratio hγ hratio M).mono
      fun _ h ↦ h.le
  have hW_edge_ae := ae_sampleCov_edge_eigenvalues hX hγ hγMin hγ_le hratio hγ_bounds
  have hR_rat_ae := ae_sampleCov_resolvent_rat hX hγ hγMin hγ_le hratio hγ_bounds V hV
  have hR_edge_ae := ae_sampleCov_resolvent_edge hX hγ hγMin hγ_le hratio hγ_bounds V hV
  have hQ_eig_eq (n : ℕ) (ω : Ω) :
      (isHermitian_spikedSampleCov θ (V n) (X n ω)).eigenvalues₀ =
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n))
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω))).eigenvalues₀ :=
    Matrix.IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _
      (congrArg Matrix.charpoly
        ((spikedSampleCov_def θ (V n) (X n ω)).trans
          (Matrix.anisotropicSampleCov_eq_sqrt_mul_mul_sqrt _ _)))
  have hW_psd (n : ℕ) (ω : Ω) : (X n ω * (X n ω)ᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose (X n ω)
  have heig_all (j : Fin r) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      spikedTopEigenvalue (spikedSampleCov θ (V n) (X n ω))
        (isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val)
      atTop (nhds (bbpTopEigenvalue γ (θ j))) := by
    filter_upwards [hW_edge_ae, hR_rat_ae] with ω hWe hRr
    have hbbp := tendsto_spiked_eigenvalues₀_bbp hγ hanti hθ_gt pDim hp_top V
      (fun n ↦ X n ω * (X n ω)ᴴ) (fun n ↦ hW_psd n ω) hV hWe hRr j
    refine hbbp.congr fun n ↦ ?_
    simp only [spikedTopEigenvalue_def, hQ_eig_eq n ω]
  constructor
  · intro j hj_le
    have hj_le' : θ j ≤ Real.sqrt γ := by simpa [bbpThreshold_def] using hj_le
    refine ⟨?_, ?_⟩
    · simpa only [bbpTopEigenvalue_of_le hj_le'] using heig_all j
    · intro uHat hu
      have hu' := (isAsymptoticUnitEigenvectorSeq_iff _ _ _ _ _).mp hu
      filter_upwards [hW_edge_ae, hR_rat_ae, hR_edge_ae, hu'] with ω hWe hRr hRe huω
      have hu_norm : ∀ᶠ n in atTop, ‖uHat n ω‖ = 1 := huω.mono fun _ ⟨_, h, _⟩ ↦ h
      have hu_eig : ∀ᶠ n in atTop,
          ((Matrix.multiSpikedCovariance 1 θ (V n)).anisotropicSampleCov (X n ω)) *ᵥ
            (uHat n ω).ofLp =
          ((if hj : (j : ℕ) < pDim n then
            (Matrix.isHermitian_anisotropicSampleCov
              (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
                ⟨j, by simpa using hj⟩
            else 0 : ℝ) : ℂ) • (uHat n ω).ofLp := by
        filter_upwards [huω] with n ⟨hj, _, heig⟩
        simp only [hj, dite_true]
        simpa [spikedSampleCov_def, isHermitian_spikedSampleCov, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp heig
      have hres := (tendsto_anisotropicSampleCov_bbp_phase_transition hγ hanti hθ_gt hθ_ne
        pDim id hp_top V (fun n ↦ X n ω) hV hWe hRr hRe j (fun n ↦ uHat n ω) hu_norm hu_eig).2
      simpa only [bbpAlignmentSq_of_le hj_le'] using hres
  · intro j hj_gt
    have hj_gt' : Real.sqrt γ < θ j := by simpa [bbpThreshold_def] using hj_gt
    refine ⟨?_, ?_⟩
    · simpa only [bbpTopEigenvalue_of_gt hj_gt'] using heig_all j
    · intro uHat hu
      have hu' := (isAsymptoticUnitEigenvectorSeq_iff _ _ _ _ _).mp hu
      have hsup_all : ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ ↦ ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2)
            atTop (nhds (bbpAlignmentSq γ (θ j))) ∧
          ∀ k : Fin r, k ≠ j →
            Tendsto (fun n : ℕ ↦ ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i k)⟫_ℂ‖ ^ 2)
              atTop (nhds 0) := by
        filter_upwards [hW_edge_ae, hR_rat_ae, hu'] with ω hWe hRr huω
        set W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ := fun n ↦ X n ω * (X n ω)ᴴ
        set lam : ℕ → ℝ := fun n ↦ spikedTopEigenvalue (spikedSampleCov θ (V n) (X n ω))
          (isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val
        have hlam : Tendsto lam atTop (nhds (bbpOutlier γ (θ j))) := by
          have hbbp := tendsto_spiked_eigenvalues₀_bbp hγ hanti hθ_gt pDim hp_top V W
            (fun n ↦ hW_psd n ω) hV hWe hRr j
          rw [bbpTopEigenvalue_of_gt hj_gt'] at hbbp
          exact hbbp.congr fun n ↦ by simp only [lam, spikedTopEigenvalue_def, hQ_eig_eq n ω]
        have hE₀ : marchenkoPasturUpperEdge γ < bbpOutlier γ (θ j) :=
          marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hj_gt'
        have hW_below : ∃ M < bbpOutlier γ (θ j),
            ∀ᶠ n in atTop, ∀ i, (hW_psd n ω).isHermitian.eigenvalues i ≤ M := by
          refine ⟨(marchenkoPasturUpperEdge γ + bbpOutlier γ (θ j)) / 2, by linarith, ?_⟩
          filter_upwards [hp_top.eventually (Filter.eventually_gt_atTop 0),
            (hWe 0).eventually (ge_mem_nhds (show marchenkoPasturUpperEdge γ <
              (marchenkoPasturUpperEdge γ + bbpOutlier γ (θ j)) / 2 by linarith))] with
            n hp0 htop i
          have h0 : 0 < pDim n := hp0
          simp only [h0, dite_true] at htop
          let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
          have hi : (hW_psd n ω).isHermitian.eigenvalues i =
              (hW_psd n ω).isHermitian.eigenvalues₀ (e.symm i) := by
            rw [← (hW_psd n ω).isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i),
              e.apply_symm_apply]
          rw [hi]
          exact ((hW_psd n ω).isHermitian.eigenvalues₀_antitone (Nat.zero_le _)).trans htop
        obtain ⟨M, hME, hWM⟩ := hW_below
        have hlam_gt : ∀ᶠ n in atTop, ∀ i, (hW_psd n ω).isHermitian.eigenvalues i < lam n := by
          filter_upwards [hWM, hlam.eventually (Ioi_mem_nhds hME)] with n hWn hln i
          exact (hWn i).trans_lt hln
        have hu_norm : ∀ᶠ n in atTop, ‖uHat n ω‖ = 1 := huω.mono fun _ ⟨_, h, _⟩ ↦ h
        have hu_eig : ∀ᶠ n in atTop,
            (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
              CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n))) *ᵥ (uHat n ω).ofLp =
            (lam n : ℂ) • (uHat n ω).ofLp := by
          filter_upwards [huω] with n ⟨hj, _, heig⟩
          have hmat : CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
              CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) =
              spikedSampleCov θ (V n) (X n ω) :=
            ((spikedSampleCov_def θ (V n) (X n ω)).trans
              (Matrix.anisotropicSampleCov_eq_sqrt_mul_mul_sqrt _ _)).symm
          rw [hmat]
          simpa [lam, spikedTopEigenvalue_def, hj, Matrix.toLpLin_apply] using
            congrArg WithLp.ofLp heig
        exact tendsto_norm_inner_sq_supercritical hγ hanti hθ_gt hθ_ne pDim V W
          (fun n ↦ (hW_psd n ω).isHermitian) hV hj_gt' lam hlam hlam_gt
          (tendsto_resolvent_along_seq_of_rat hγ pDim V W (fun n ↦ (hW_psd n ω).isHermitian)
            hV hE₀ ⟨M, hME, hWM⟩ hRr lam hlam)
          (tendsto_resolvent_sq_along_seq_of_rat hγ pDim V W (fun n ↦ (hW_psd n ω).isHermitian)
            hV hE₀ ⟨M, hME, hWM⟩ hRr lam hlam)
          (fun n ↦ uHat n ω) hu_norm hu_eig
      exact ⟨hsup_all.mono fun _ h ↦ h.1, fun k hkj ↦ hsup_all.mono fun _ h ↦ h.2 k hkj⟩

end ProbabilityTheory
