/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinApprox
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Silverstein Equation Stability and Finite-Sample Companion Identity

This file establishes constant-free stability and weak-convergence continuity of the Silverstein
companion Stieltjes transform on `ℂ⁺`, together with the exact finite-sample companion Stieltjes
algebraic identity for anisotropic sample covariance matrices.

## Main results

* `ProbabilityTheory.norm_sub_genCompanionMPStieltjes_le`: constant-free `(4 / z.im ^ 2)`
  stability estimate for approximate solutions of the Silverstein equation on `ℂ⁺`.
* `ProbabilityTheory.tendsto_genCompanionMPStieltjes_of_tendsto`: weak-convergence
  continuity of `generalizedCompanionMPStieltjes c H z` in `(c, H)`.
* `ProbabilityTheory.companionStieltjes`: companion Stieltjes transform of
  `A^{1/2} (n⁻¹ W Wᵀ) A^{1/2}`.
* `ProbabilityTheory.detBeta_and_companionStieltjes_exact`: exact finite-sample Silverstein and
  companion Stieltjes expectation identities.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder ComplexConjugate BigOperators
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ProbabilityTheory

/-! ### Constant-free Silverstein stability and weak-convergence continuity -/

section SilversteinStability

private lemma im_neg_inv_pos_of_im_pos {m : ℂ} (hm : 0 < m.im) : 0 < (-m⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  exact div_pos hm (Complex.normSq_pos.mpr hm0)

private lemma sub_ofReal_ne_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) (t : ℝ) :
    s - (t : ℂ) ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
  linarith

private lemma one_add_ofReal_mul_ne_zero {m : ℂ} (hm : 0 < m.im) (t : ℝ) :
    1 + (t : ℂ) * m ≠ 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at this
    exact mul_ne_zero ht hm.ne' this

private lemma im_ofReal_mul_div_sub (s : ℂ) (t : ℝ) :
    ((t : ℂ) * s / (s - (t : ℂ))).im = -(t ^ 2 * s.im / ‖s - (t : ℂ)‖ ^ 2) := by
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
  ring

/-- **Constant-free Silverstein stability bound**: if `m ∈ ℂ⁺` solves the Silverstein equation
up to additive residual `δ` with `‖δ‖ ≤ z.im / 2`, then
`‖m - generalizedCompanionMPStieltjes c H z‖ ≤ (4 / z.im ^ 2) * ‖δ‖`. -/
theorem norm_sub_genCompanionMPStieltjes_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z m δ : ℂ} (hz : 0 < z.im) (hm : 0 < m.im)
    (hδ : ‖δ‖ ≤ z.im / 2)
    (hfix : -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + δ) :
    ‖m - generalizedCompanionMPStieltjes c H z‖ ≤ (4 / z.im ^ 2) * ‖δ‖ := by
  have := hH.isProbabilityMeasure
  set m₂ := generalizedCompanionMPStieltjes c H z
  have hm₂ : 0 < m₂.im := im_generalizedCompanionMPStieltjes_pos hc hH hz
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hm₂0 : m₂ ≠ 0 := fun h ↦ by simp [h] at hm₂
  set s₁ := -m⁻¹
  set s₂ := -m₂⁻¹
  have hs₁ : 0 < s₁.im := im_neg_inv_pos_of_im_pos hm
  have hs₂ : 0 < s₂.im := im_neg_inv_pos_of_im_pos hm₂
  have hs₁0 : s₁ ≠ 0 := fun h ↦ by simp [h] at hs₁
  have hs₂0 : s₂ ≠ 0 := fun h ↦ by simp [h] at hs₂
  have hker : ∀ w : ℂ, 0 < w.im → ∀ t : ℝ,
      (t : ℂ) / (1 + (t : ℂ) * w) = (t : ℂ) * (-w⁻¹) / ((-w⁻¹) - (t : ℂ)) := fun w hw t ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have h1 := one_add_ofReal_mul_ne_zero hw t
    have h2 := sub_ofReal_ne_zero_of_im_pos (im_neg_inv_pos_of_im_pos hw) t
    rw [div_eq_div_iff h1 h2]
    field_simp [hw0]
    ring
  have hfix₁ : s₁ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s₁ / (s₁ - (t : ℂ)) ∂H + δ := by
    have h1 := hfix
    simp_rw [hker m hm] at h1
    exact h1
  have hfix₂ : s₂ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s₂ / (s₂ - (t : ℂ)) ∂H := by
    have h2 : -m₂⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₂) ∂H :=
      neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz
    simp_rw [hker m₂ hm₂] at h2
    exact h2
  have hint_ker : ∀ s : ℂ, 0 < s.im →
      Integrable (fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ))) H := fun s hs ↦
    hH.integrable_of_continuousOn <|
      ((Complex.continuous_ofReal.mul continuous_const).div
        (continuous_const.sub Complex.continuous_ofReal)
        (sub_ofReal_ne_zero_of_im_pos hs)).continuousOn
  have hint_A : ∀ s : ℂ, 0 < s.im →
      Integrable (fun t : ℝ ↦ t ^ 2 / ‖s - (t : ℂ)‖ ^ 2) H := fun s hs ↦
    hH.integrable_of_continuousOn <|
      ((continuous_pow 2).div
        ((continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal)).pow 2)
        fun t ↦ pow_ne_zero 2
          (norm_ne_zero_iff.mpr (sub_ofReal_ne_zero_of_im_pos hs t))).continuousOn
  let A : ℂ → ℝ := fun s ↦ c * ∫ t : ℝ, t ^ 2 / ‖s - (t : ℂ)‖ ^ 2 ∂H
  have hA_nn : ∀ s, 0 ≤ A s := fun s ↦
    mul_nonneg hc (integral_nonneg fun _ ↦ by positivity)
  have him_ker : ∀ s : ℂ, 0 < s.im →
      ((c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im = -(s.im * A s) := fun s hs ↦ by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [show (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
        ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).im ∂H from
      (Complex.imCLM.integral_comp_comm (hint_ker s hs)).symm]
    simp_rw [im_ofReal_mul_div_sub s]
    rw [integral_neg, show (fun t : ℝ ↦ t ^ 2 * s.im / ‖s - (t : ℂ)‖ ^ 2) =
        fun t : ℝ ↦ s.im * (t ^ 2 / ‖s - (t : ℂ)‖ ^ 2) from funext fun t ↦ by ring,
      integral_const_mul]
    dsimp only [A]; ring
  have him₁ : s₁.im * (1 - A s₁) = z.im + δ.im := by
    have h := congrArg Complex.im hfix₁
    simp only [Complex.add_im, Complex.sub_im, him_ker s₁ hs₁] at h
    linarith
  have him₂ : s₂.im * (1 - A s₂) = z.im := by
    have h := congrArg Complex.im hfix₂
    simp only [Complex.sub_im, him_ker s₂ hs₂] at h
    linarith
  have hzδ : z.im / 2 ≤ z.im + δ.im := by
    have h1 : -‖δ‖ ≤ δ.im := neg_le_of_abs_le (Complex.abs_im_le_norm δ)
    linarith
  have h1mA₁ : 0 < 1 - A s₁ := by nlinarith
  have h1mA₂ : 0 < 1 - A s₂ := by nlinarith
  have hA₁_le : A s₁ ≤ 1 := by linarith
  have hA₂_le : A s₂ ≤ 1 := by linarith
  have hdiff : s₁ - s₂ =
      δ + (c : ℂ) * (s₁ - s₂) *
        ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
    have hsub_int :
        (∫ t : ℝ, (t : ℂ) * s₁ / (s₁ - (t : ℂ)) ∂H) -
          (∫ t : ℝ, (t : ℂ) * s₂ / (s₂ - (t : ℂ)) ∂H) =
        -(s₁ - s₂) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
      rw [← integral_sub (hint_ker s₁ hs₁) (hint_ker s₂ hs₂), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      field_simp [sub_ofReal_ne_zero_of_im_pos hs₁ t, sub_ofReal_ne_zero_of_im_pos hs₂ t]
      ring
    calc s₁ - s₂
        = δ - (c : ℂ) * ((∫ t : ℝ, (t : ℂ) * s₁ / (s₁ - (t : ℂ)) ∂H) -
            (∫ t : ℝ, (t : ℂ) * s₂ / (s₂ - (t : ℂ)) ∂H)) := by
            linear_combination hfix₁ - hfix₂
      _ = δ + (c : ℂ) * (s₁ - s₂) *
            ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
            rw [hsub_int]; ring
  have hα_le : ‖(c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖ ≤
      √(A s₁ * A s₂) := by
    let f : ℝ → ℝ := fun t ↦ |t| / ‖s₁ - (t : ℂ)‖
    let g : ℝ → ℝ := fun t ↦ |t| / ‖s₂ - (t : ℂ)‖
    have hf_cont : Continuous f := continuous_abs.div
      (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))
      fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero_of_im_pos hs₁ t)
    have hg_cont : Continuous g := continuous_abs.div
      (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))
      fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero_of_im_pos hs₂ t)
    have hf_L2 : MemLp f 2 H :=
      (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).2 <| by
        simpa only [f, div_pow, sq_abs] using hint_A s₁ hs₁
    have hg_L2 : MemLp g 2 H :=
      (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).2 <| by
        simpa only [g, div_pow, sq_abs] using hint_A s₂ hs₂
    have hint_le : ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖ ≤
        ∫ t : ℝ, f t * g t ∂H :=
      (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <| .of_forall fun t ↦ by
        simp only [f, g, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have hcs := integral_mul_le_sqrt_mul_sqrt hf_L2 hg_L2
      (fun t ↦ by dsimp only [f]; positivity) (fun t ↦ by dsimp only [g]; positivity)
    have hfsq : (fun t : ℝ ↦ f t ^ 2) = fun t : ℝ ↦ t ^ 2 / ‖s₁ - (t : ℂ)‖ ^ 2 :=
      funext fun t ↦ by simp only [f, div_pow, sq_abs]
    have hgsq : (fun t : ℝ ↦ g t ^ 2) = fun t : ℝ ↦ t ^ 2 / ‖s₂ - (t : ℂ)‖ ^ 2 :=
      funext fun t ↦ by simp only [g, div_pow, sq_abs]
    rw [hfsq, hgsq] at hcs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    calc c * ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖
        ≤ c * ∫ t : ℝ, f t * g t ∂H := mul_le_mul_of_nonneg_left hint_le hc
      _ ≤ c * (√(∫ t : ℝ, t ^ 2 / ‖s₁ - (t : ℂ)‖ ^ 2 ∂H) *
            √(∫ t : ℝ, t ^ 2 / ‖s₂ - (t : ℂ)‖ ^ 2 ∂H)) := mul_le_mul_of_nonneg_left hcs hc
      _ = √(A s₁ * A s₂) := by
            have hI₁ : 0 ≤ ∫ t : ℝ, t ^ 2 / ‖s₁ - (t : ℂ)‖ ^ 2 ∂H :=
              integral_nonneg fun _ ↦ by positivity
            have hI₂ : 0 ≤ ∫ t : ℝ, t ^ 2 / ‖s₂ - (t : ℂ)‖ ^ 2 ∂H :=
              integral_nonneg fun _ ↦ by positivity
            dsimp only [A]
            conv_lhs =>
              rw [← Real.sqrt_mul hI₁, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
            congr 1; ring
  have hs_diff_le : (1 - √(A s₁ * A s₂)) * ‖s₁ - s₂‖ ≤ ‖δ‖ := by
    have htri : ‖s₁ - s₂‖ ≤ ‖δ‖ + √(A s₁ * A s₂) * ‖s₁ - s₂‖ := by
      have hre : s₁ - s₂ =
          δ + ((c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H) *
            (s₁ - s₂) := by linear_combination hdiff
      calc ‖s₁ - s₂‖
          = ‖δ + ((c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H) *
              (s₁ - s₂)‖ := congrArg norm hre
        _ ≤ ‖δ‖ + ‖((c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H) *
              (s₁ - s₂)‖ := norm_add_le _ _
        _ = ‖δ‖ + ‖(c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖ *
              ‖s₁ - s₂‖ := by rw [norm_mul]
        _ ≤ ‖δ‖ + √(A s₁ * A s₂) * ‖s₁ - s₂‖ := by gcongr
    linarith
  have h1m_ge : (1 - A s₁) * (1 - A s₂) / 2 ≤ 1 - √(A s₁ * A s₂) := by
    have hprod_le : A s₁ * A s₂ ≤ 1 := by nlinarith [hA_nn s₁, hA_nn s₂]
    have hsqrt_le : √(A s₁ * A s₂) ≤ 1 := Real.sqrt_le_one.mpr hprod_le
    have hprod_nn : 0 ≤ A s₁ * A s₂ := mul_nonneg (hA_nn s₁) (hA_nn s₂)
    have h1 : (1 - √(A s₁ * A s₂)) * (1 + √(A s₁ * A s₂)) = 1 - A s₁ * A s₂ := by
      nlinarith [Real.sq_sqrt hprod_nn]
    have h2 : (1 - A s₁) * (1 - A s₂) ≤ 1 - A s₁ * A s₂ := by
      nlinarith [hA_nn s₁, hA_nn s₂]
    nlinarith [Real.sqrt_nonneg (A s₁ * A s₂)]
  have hsnorm : s₁.im * s₂.im ≤ ‖s₁‖ * ‖s₂‖ :=
    mul_le_mul ((le_abs_self _).trans (Complex.abs_im_le_norm s₁))
      ((le_abs_self _).trans (Complex.abs_im_le_norm s₂)) hs₂.le (norm_nonneg s₁)
  have hdenom_ge : z.im ^ 2 / 4 ≤ ‖s₁‖ * ‖s₂‖ * (1 - √(A s₁ * A s₂)) := by
    calc z.im ^ 2 / 4
        = (z.im / 2) * z.im / 2 := by ring
      _ ≤ (z.im + δ.im) * z.im / 2 := by gcongr
      _ = (s₁.im * (1 - A s₁)) * (s₂.im * (1 - A s₂)) / 2 := by rw [him₁, him₂]
      _ = (s₁.im * s₂.im) * ((1 - A s₁) * (1 - A s₂) / 2) := by ring
      _ ≤ (‖s₁‖ * ‖s₂‖) * (1 - √(A s₁ * A s₂)) :=
            mul_le_mul hsnorm h1m_ge (by positivity) (by positivity)
  have hm_eq : ‖m - m₂‖ * (‖s₁‖ * ‖s₂‖) = ‖s₁ - s₂‖ := by
    have hrel : (m - m₂) * (s₁ * s₂) = s₁ - s₂ := by
      dsimp only [s₁, s₂]; field_simp [hm0, hm₂0]; ring
    rw [← norm_mul, ← norm_mul, hrel]
  have hfinal : (z.im ^ 2 / 4) * ‖m - m₂‖ ≤ ‖δ‖ := by
    calc (z.im ^ 2 / 4) * ‖m - m₂‖
        ≤ (‖s₁‖ * ‖s₂‖ * (1 - √(A s₁ * A s₂))) * ‖m - m₂‖ :=
          mul_le_mul_of_nonneg_right hdenom_ge (norm_nonneg _)
      _ = (1 - √(A s₁ * A s₂)) * (‖m - m₂‖ * (‖s₁‖ * ‖s₂‖)) := by ring
      _ = (1 - √(A s₁ * A s₂)) * ‖s₁ - s₂‖ := by rw [hm_eq]
      _ ≤ ‖δ‖ := hs_diff_le
  have hz4 : (0 : ℝ) < z.im ^ 2 / 4 := by positivity
  calc ‖m - m₂‖ = (4 / z.im ^ 2) * ((z.im ^ 2 / 4) * ‖m - m₂‖) := by
        field_simp [hz.ne']
    _ ≤ (4 / z.im ^ 2) * ‖δ‖ := mul_le_mul_of_nonneg_left hfinal (by positivity)

/-- **Weak-convergence continuity of the Silverstein solution**: if `c_k → c₀` and `H_k → H₀`
weakly among compactly supported nonnegative probability measures, then
`generalizedCompanionMPStieltjes (c k) (H k) z → generalizedCompanionMPStieltjes c₀ H₀ z`
for every `z ∈ ℂ⁺`. -/
theorem tendsto_genCompanionMPStieltjes_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ}
    (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℕ → Measure ℝ} {H₀ : Measure ℝ}
    (hH : ∀ k, IsCompactNonnegProbMeasure (H k)) (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H k, (hH k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H₀, hH₀.isProbabilityMeasure⟩))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ generalizedCompanionMPStieltjes (c k) (H k) z)
      atTop (𝓝 (generalizedCompanionMPStieltjes c₀ H₀ z)) := by
  have hc₀ : 0 ≤ c₀ := ge_of_tendsto' hc_lim hc_nn
  set m₀ := generalizedCompanionMPStieltjes c₀ H₀ z
  have hm₀ : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc₀ hH₀ hz
  have hf_cont : Continuous (fun t : ℝ ↦
      ((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * m₀)) :=
    (Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).div
      (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul
          continuous_const))
      fun t ↦ one_add_ofReal_mul_ne_zero hm₀ (max t 0)
  have hf_bdd : ∀ t : ℝ, ‖((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * m₀)‖ ≤ m₀.im⁻¹ := by
    intro t
    set u : ℝ := max t 0
    have hu : 0 ≤ u := le_max_right t 0
    rcases hu.eq_or_lt with hu0 | hu_pos
    · rw [← hu0]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, div_one, norm_zero, inv_nonneg]
      exact hm₀.le
    · have him : u * m₀.im ≤ ‖1 + (u : ℂ) * m₀‖ := by
        have h1 : (1 + (u : ℂ) * m₀).im = u * m₀.im := by simp
        rw [← h1]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc u / ‖1 + (u : ℂ) * m₀‖
          ≤ u / (u * m₀.im) :=
            div_le_div_of_nonneg_left hu_pos.le (mul_pos hu_pos hm₀) him
        _ = m₀.im⁻¹ := by field_simp [hu_pos.ne', hm₀.ne']
  let f : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hf_cont m₀.im⁻¹ hf_bdd
  have hf_eq : ∀ {μ : Measure ℝ}, IsCompactNonnegProbMeasure μ →
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂μ = ∫ t : ℝ, f t ∂μ := fun hμ ↦
    integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
      simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, max_eq_left ht.1]
  have hint_lim : Tendsto (fun k ↦ ∫ t : ℝ, f t ∂(H k)) atTop (𝓝 (∫ t : ℝ, f t ∂H₀)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hH_lim f
  let δ : ℕ → ℂ := fun k ↦
    (c k : ℂ) * (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂(H k)) -
      (c₀ : ℂ) * (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H₀)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (c k : ℂ) * ∫ t : ℝ, f t ∂(H k)) atTop
        (𝓝 ((c₀ : ℂ) * ∫ t : ℝ, f t ∂H₀)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hc_lim).mul hint_lim
    have h2 : δ = fun k ↦ (c k : ℂ) * ∫ t : ℝ, f t ∂(H k) -
        (c₀ : ℂ) * ∫ t : ℝ, f t ∂H₀ := funext fun k ↦ by
      simp only [δ, hf_eq (hH k), hf_eq hH₀]
    rw [h2, ← sub_self ((c₀ : ℂ) * ∫ t : ℝ, f t ∂H₀)]
    exact h1.sub tendsto_const_nhds
  have hδ_small : ∀ᶠ k in atTop, ‖δ k‖ ≤ z.im / 2 := by
    have hnorm : Tendsto (fun k ↦ ‖δ k‖) atTop (𝓝 0) := by simpa using hδ_lim.norm
    filter_upwards [hnorm.eventually (gt_mem_nhds (half_pos hz))] with k hk
    exact hk.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (hδ_lim.norm).const_mul (4 / z.im ^ 2))
  filter_upwards [hδ_small] with k hk
  rw [norm_sub_rev]
  have hfix_k : -m₀⁻¹ =
      z - (c k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂(H k) + δ k := by
    have h0 := neg_inv_generalizedCompanionMPStieltjes_eq hc₀ hH₀ hz
    dsimp only [δ, m₀]
    linear_combination h0
  exact norm_sub_genCompanionMPStieltjes_le (hc_nn k) (hH k) hz hm₀ hk hfix_k

/-- For `0 ≤ c`, `IsCompactNonnegProbMeasure H`, and `0 < z.im`,
`(-z * generalizedCompanionMPStieltjes c H z).im ≤ 0`. -/
theorem im_neg_mul_generalizedCompanionMPStieltjes_nonpos {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    (-(z * generalizedCompanionMPStieltjes c H z)).im ≤ 0 := by
  set μ := generalizedCompanionMPMeasure c H
  have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  have := hμ.isProbabilityMeasure
  rw [← resolventTransform_generalizedCompanionMPMeasure hc hH hz, resolventTransform_apply]
  have hint : Integrable (resolvent (R := ℝ) z) μ := integrable_resolvent_of_im_ne_zero hz.ne'
  rw [Complex.neg_im, neg_nonpos, ← integral_const_mul]
  rw [show (∫ t : ℝ, z * resolvent (R := ℝ) z t ∂μ).im =
      ∫ t : ℝ, (z * resolvent (R := ℝ) z t).im ∂μ from
    (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm]
  refine integral_nonneg_of_ae (hμ.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hres : resolvent (R := ℝ) z t = ((t : ℂ) - z)⁻¹ := by
    simp [resolvent, Ring.inverse_eq_inv']
  rw [hres, show z * ((t : ℂ) - z)⁻¹ = z / ((t : ℂ) - z) from by rw [div_eq_mul_inv],
    Complex.div_im]
  have hnum : z.im * ((t : ℂ) - z).re - z.re * ((t : ℂ) - z).im = t * z.im := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [← sub_div, hnum]
  exact div_nonneg (mul_nonneg ht.1 hz.le) (Complex.normSq_nonneg _)

end SilversteinStability

/-! ### Finite-sample spectral measures and exact Silverstein identities -/

section FiniteSampleSilverstein

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The empirical spectral measure of a PSD real matrix on `Fin p` (`p > 0`) is a compactly
supported nonnegative probability measure. -/
theorem isCompactNonnegProbMeasure_spectralMeasure {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    IsCompactNonnegProbMeasure (A.spectralMeasure hA.isHermitian : Measure ℝ) := by
  let S : Set ℝ := (Finset.univ.image hA.isHermitian.eigenvalues : Set ℝ)
  have hS_fin : S.Finite := Finset.finite_toSet _
  have hsub : (A.spectralMeasure hA.isHermitian : Measure ℝ).support ⊆ S := by
    intro x hx
    by_contra hxS
    have hopen : IsOpen Sᶜ := hS_fin.isClosed.isOpen_compl
    have h0 : (A.spectralMeasure hA.isHermitian : Measure ℝ) Sᶜ = 0 := by
      rw [Matrix.spectralMeasure_apply A hA.isHermitian hopen.measurableSet]
      have hsum : ∑ i : Fin p, Sᶜ.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem : hA.isHermitian.eigenvalues i ∈ S :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      rw [hsum, mul_zero]
    exact ((Measure.mem_support_iff_forall x).mp hx Sᶜ (hopen.mem_nhds hxS)).ne' h0
  rw [isCompactNonnegProbMeasure_iff]
  refine ⟨inferInstance, hS_fin.isCompact.of_isClosed_subset Measure.isClosed_support hsub, ?_⟩
  intro x hx
  rcases Finset.mem_image.mp (Finset.mem_coe.mp (hsub hx)) with ⟨i, _, rfl⟩
  exact hA.eigenvalues_nonneg i

/-- For a real symmetric matrix `M` and non-real `z`, the resolvent transform of `M.spectralMeasure`
equals `p⁻¹ * tr((ofRealMat M - z • 1)⁻¹)`. -/
theorem resolventTransform_spectralMeasure_real {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (M.spectralMeasure hM : Measure ℝ) z =
      ((p : ℂ)⁻¹) * (ofRealMat M - z • 1)⁻¹.trace := by
  let U : Matrix (Fin p) (Fin p) ℂ := ofRealMat (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul]
    have h : (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
        (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hM.eigenvectorUnitary
    rw [h, ofRealMat_one]
  have hU_star : Uᴴ * U = 1 := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul]
    have h : (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ *
        (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hM.eigenvectorUnitary
    rw [h, ofRealMat_one]
  let d : Fin p → ℂ := fun i ↦ (hM.eigenvalues i : ℂ) - z
  have hd_ne : ∀ i : Fin p, d i ≠ 0 := fun i h ↦ by
    have := congrArg Complex.im h
    simp only [d, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hz this
  have hspec : ofRealMat M = U * Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ := by
    have h1 := hM.spectral_theorem
    have h2 : ofRealMat M =
        ofRealMat ((hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
          star (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)) := congrArg ofRealMat h1
    rw [h2, ofRealMat_mul, ofRealMat_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, ofRealMat_conjTranspose]
    congr 2; ext i j; by_cases hij : i = j <;> simp [ofRealMat_apply, hij]
  have hfact : ofRealMat M - z • 1 = U * Matrix.diagonal d * Uᴴ := by
    rw [hspec]
    have hone : (z • (1 : Matrix (Fin p) (Fin p) ℂ)) =
        U * Matrix.diagonal (fun _ : Fin p ↦ z) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [d, hij]
  let invM : Matrix (Fin p) (Fin p) ℂ := U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ
  have hinv_left : invM * (ofRealMat M - z • 1) = 1 := by
    rw [hfact]
    calc U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ * (U * Matrix.diagonal d * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * Uᴴ := by
          rw [hU_star, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j <;> simp [hij, hd_ne, Matrix.one_apply]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hinv : (ofRealMat M - z • 1)⁻¹ = invM :=
    Matrix.inv_eq_left_inv hinv_left
  have htr : (ofRealMat M - z • 1)⁻¹.trace = ∑ i : Fin p, ((hM.eigenvalues i : ℂ) - z)⁻¹ := by
    rw [hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_star, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [resolventTransform_apply, Matrix.integral_spectralMeasure, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, htr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [resolvent, Ring.inverse_eq_inv']

/-- Quantitative stability of `resolventTransform` for real Hermitian matrices. -/
theorem norm_resolventTransform_spectralMeasure_real_sub_le {p : ℕ} [Nonempty (Fin p)]
    {M₁ M₂ : Matrix (Fin p) (Fin p) ℝ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (M₁.spectralMeasure hM₁ : Measure ℝ) z -
        resolventTransform (M₂.spectralMeasure hM₂ : Measure ℝ) z‖ ≤
      z.im⁻¹ * ‖M₁ - M₂‖ * z.im⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  rw [resolventTransform_spectralMeasure_real hM₁ hz.ne',
    resolventTransform_spectralMeasure_real hM₂ hz.ne', ← mul_sub, ← Matrix.trace_sub]
  set R₁ := (ofRealMat M₁ - z • 1)⁻¹
  set R₂ := (ofRealMat M₂ - z • 1)⁻¹
  have hH₁ : (ofRealMat M₁).IsHermitian := isHermitian_ofRealMat hM₁
  have hH₂ : (ofRealMat M₂).IsHermitian := isHermitian_ofRealMat hM₂
  have hR₁_mul : R₁ * (ofRealMat M₁ - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1
      (hH₁.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne')))
  have hR₂_mul : (ofRealMat M₂ - z • 1) * R₂ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.1
      (hH₂.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne')))
  have hdiff : R₁ - R₂ = -(R₁ * ofRealMat (M₁ - M₂) * R₂) := by
    calc R₁ - R₂
        = R₁ * 1 - 1 * R₂ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = R₁ * ((ofRealMat M₂ - z • 1) * R₂) - (R₁ * (ofRealMat M₁ - z • 1)) * R₂ := by
          rw [hR₂_mul, hR₁_mul]
      _ = R₁ * ((ofRealMat M₂ - z • 1) - (ofRealMat M₁ - z • 1)) * R₂ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
      _ = -(R₁ * (ofRealMat M₁ - ofRealMat M₂) * R₂) := by
          rw [sub_sub_sub_cancel_right, ← neg_sub (ofRealMat M₁), Matrix.mul_neg, Matrix.neg_mul]
      _ = -(R₁ * ofRealMat (M₁ - M₂) * R₂) := by rw [ofRealMat_sub]
  have hR₁_op : ‖R₁‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz] using hH₁.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
  have hR₂_op : ‖R₂‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz] using hH₂.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
  have htr : ‖(R₁ - R₂).trace‖ ≤ (p : ℝ) * ‖R₁ - R₂‖ := by
    simpa [Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm (R₁ - R₂)
  have hop : ‖R₁ - R₂‖ ≤ z.im⁻¹ * ‖M₁ - M₂‖ * z.im⁻¹ := by
    rw [hdiff, norm_neg]
    calc ‖R₁ * ofRealMat (M₁ - M₂) * R₂‖
        ≤ ‖R₁‖ * ‖ofRealMat (M₁ - M₂)‖ * ‖R₂‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ z.im⁻¹ * ‖M₁ - M₂‖ * z.im⁻¹ := by
          gcongr
          exact l2_opNorm_ofRealMat_le (M₁ - M₂)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * ‖(R₁ - R₂).trace‖
      ≤ (p : ℝ)⁻¹ * ((p : ℝ) * ‖R₁ - R₂‖) := by gcongr
    _ = ‖R₁ - R₂‖ := by rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    _ ≤ z.im⁻¹ * ‖M₁ - M₂‖ * z.im⁻¹ := hop

/-- Exact relation between `companionStieltjes` and the empirical spectral measure's resolvent
transform. -/
theorem companionStieltjes_eq_resolventTransform {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    (A : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    companionStieltjes A W z =
      (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) *
        resolventTransform ((Matrix.anisotropicSampleCovariance A W).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance A W) : Measure ℝ) z +
      ((((p : ℝ) / (n : ℝ) : ℝ) : ℂ) - 1) / z := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz_ne : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [companionStieltjes_def,
    resolventTransform_spectralMeasure_real (Matrix.isHermitian_anisotropicSampleCovariance A W) hz,
    anisotropicResolvent_def]
  push_cast
  field_simp [hp_ne, hn_ne, hz_ne]

/-- **Exact finite-sample Silverstein fixed-point identity** for `m = -detBeta / z` and
**exact expectation identity** for `companionStieltjes`. -/
theorem detBeta_and_companionStieltjes_exact {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW_meas : AEMeasurable W P)
    {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let D := detResolvent P A W z
    let m := -b / z
    let H_A : Measure ℝ := (A.spectralMeasure hA.isHermitian : Measure ℝ)
    let Δ₁ := ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * (anisotropicResolvent A (W ω) z - D)).trace ∂P
    let Δ₀ := ((n : ℂ)⁻¹) * ∫ ω, (anisotropicResolvent A (W ω) z - D).trace ∂P
    0 < m.im ∧ ‖m‖ ≤ z.im⁻¹ ∧
      -m⁻¹ = z - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H_A + z * Δ₁ ∧
      ∫ ω, companionStieltjes A (W ω) z ∂P = m + m * Δ₁ + Δ₀ := by
  intro b D m H_A Δ₁ Δ₀
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hb_spec := detBeta_spec hA hW_meas hz
  have hb_den :
      1 + ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P ≠ 0 :=
    hb_spec.1
  have hb_ne : b ≠ 0 := inv_ne_zero hb_den
  have hb_im : b.im ≤ 0 := hb_spec.2.2.1
  have hm_im : 0 < m.im := hb_spec.2.2.2
  have hm_norm : ‖m‖ ≤ z.im⁻¹ := by
    dsimp only [m]
    rw [norm_div, norm_neg]
    calc ‖b‖ / ‖z‖ ≤ (‖z‖ / z.im) / ‖z‖ := div_le_div_of_nonneg_right hb_spec.2.1 (norm_nonneg z)
      _ = z.im⁻¹ := by field_simp [norm_ne_zero_iff.mpr hz_ne, hz.ne']
  have hD_spec := inv_smul_ofRealMat_sub_smul_one_spec hA hz hb_im
  have htr_D : D.trace = ∑ i : Fin p, (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ :=
    hD_spec.2.2.1
  have htr_AD : (ofRealMat A * D).trace =
      ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) /
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z) := hD_spec.2.2.2
  have hint_AR : Integrable (fun ω ↦ (ofRealMat A * anisotropicResolvent A (W ω) z).trace) P :=
    integrable_trace_mul_anisotropicResolvent A hW_meas (ofRealMat A) hz
  have hint_R : Integrable (fun ω ↦ (anisotropicResolvent A (W ω) z).trace) P := by
    simpa using integrable_trace_mul_anisotropicResolvent A hW_meas 1 hz
  have hΔ₁_eq : ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P =
      ((n : ℂ)⁻¹) * (ofRealMat A * D).trace + Δ₁ := by
    have hsub : ∫ ω, (ofRealMat A * (anisotropicResolvent A (W ω) z - D)).trace ∂P =
        (∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P) -
          (ofRealMat A * D).trace := by
      have hrew : (fun ω ↦ (ofRealMat A * (anisotropicResolvent A (W ω) z - D)).trace) =
          fun ω ↦ (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
            (ofRealMat A * D).trace := funext fun ω ↦ by rw [Matrix.mul_sub, Matrix.trace_sub]
      rw [hrew, integral_sub hint_AR (integrable_const _), integral_const, probReal_univ, one_smul]
    dsimp only [Δ₁]; rw [hsub]; ring
  have hΔ₀_eq : ((n : ℂ)⁻¹) * ∫ ω, (anisotropicResolvent A (W ω) z).trace ∂P =
      ((n : ℂ)⁻¹) * D.trace + Δ₀ := by
    have hsub : ∫ ω, (anisotropicResolvent A (W ω) z - D).trace ∂P =
        (∫ ω, (anisotropicResolvent A (W ω) z).trace ∂P) - D.trace := by
      have hrew : (fun ω ↦ (anisotropicResolvent A (W ω) z - D).trace) =
          fun ω ↦ (anisotropicResolvent A (W ω) z).trace - D.trace :=
        funext fun ω ↦ Matrix.trace_sub _ _
      rw [hrew, integral_sub hint_R (integrable_const _), integral_const, probReal_univ, one_smul]
    dsimp only [Δ₀]; rw [hsub]; ring
  have hb_inv : b⁻¹ = 1 + ((n : ℂ)⁻¹) * (ofRealMat A * D).trace + Δ₁ := by
    dsimp only [b]; rw [detBeta_def, inv_inv, hΔ₁_eq]; ring
  have hAD_int : z * ((n : ℂ)⁻¹) * (ofRealMat A * D).trace =
      -((((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H_A) := by
    rw [Matrix.integral_spectralMeasure, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, htr_AD, Finset.mul_sum]
    have hcoef : -((((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * ((p : ℂ)⁻¹) *
        ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) /
          (1 + (hA.isHermitian.eigenvalues i : ℂ) * m)) =
        ∑ i : Fin p, -((n : ℂ)⁻¹) *
          ((hA.isHermitian.eigenvalues i : ℂ) / (1 + (hA.isHermitian.eigenvalues i : ℂ) * m)) := by
      rw [← Finset.mul_sum, ← neg_mul]
      congr 1; push_cast; field_simp [hp_ne, hn_ne]
    rw [← mul_assoc, hcoef]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
    have h1tm : 1 + t * m ≠ 0 := one_add_ofReal_mul_ne_zero hm_im (hA.isHermitian.eigenvalues i)
    have hbtz : b * t - z = -z * (1 + t * m) := by dsimp only [m]; field_simp [hz_ne]; ring
    have hbtz_ne : b * t - z ≠ 0 := by rw [hbtz]; exact mul_ne_zero (neg_ne_zero.mpr hz_ne) h1tm
    rw [hbtz]; field_simp [hz_ne, hn_ne, h1tm]
  have hsilverstein : -m⁻¹ = z - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H_A + z * Δ₁ := by
    have h1 : -m⁻¹ = z * b⁻¹ := by dsimp only [m]; field_simp [hb_ne, hz_ne]
    rw [h1, hb_inv]
    linear_combination hAD_int
  have hD_rel : z * D.trace = b * (ofRealMat A * D).trace - (p : ℂ) := by
    rw [htr_D, htr_AD, Finset.mul_sum, Finset.mul_sum]
    have hp_sum : (p : ℂ) = ∑ _i : Fin p, (1 : ℂ) := by simp
    rw [hp_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
    have h1tm : 1 + t * m ≠ 0 := one_add_ofReal_mul_ne_zero hm_im (hA.isHermitian.eigenvalues i)
    have hbtz : b * t - z = -z * (1 + t * m) := by dsimp only [m]; field_simp [hz_ne]; ring
    have hbtz_ne : b * t - z ≠ 0 := by rw [hbtz]; exact mul_ne_zero (neg_ne_zero.mpr hz_ne) h1tm
    field_simp [hbtz_ne]; ring
  have hcomp_D : ((n : ℂ)⁻¹) * D.trace + (((n : ℂ) - (p : ℂ)) / (n : ℂ)) * (-z⁻¹) =
      m + m * Δ₁ := by
    have h1 : ((n : ℂ)⁻¹) * (ofRealMat A * D).trace = b⁻¹ - 1 - Δ₁ := by
      linear_combination -hb_inv
    have h2 : z * (((n : ℂ)⁻¹) * D.trace) = b * (b⁻¹ - 1 - Δ₁) - ((p : ℂ) / (n : ℂ)) := by
      calc z * (((n : ℂ)⁻¹) * D.trace)
          = ((n : ℂ)⁻¹) * (z * D.trace) := by ring
        _ = ((n : ℂ)⁻¹) * (b * (ofRealMat A * D).trace - (p : ℂ)) := by rw [hD_rel]
        _ = b * (((n : ℂ)⁻¹) * (ofRealMat A * D).trace) - (p : ℂ) / (n : ℂ) := by
            rw [div_eq_mul_inv]; ring
        _ = b * (b⁻¹ - 1 - Δ₁) - (p : ℂ) / (n : ℂ) := by rw [h1]
    have h3 : z * (((n : ℂ)⁻¹) * D.trace + (((n : ℂ) - (p : ℂ)) / (n : ℂ)) * (-z⁻¹)) =
        z * (m + m * Δ₁) := by
      have hb_cancel : b * b⁻¹ = 1 := mul_inv_cancel₀ hb_ne
      calc z * (((n : ℂ)⁻¹) * D.trace + (((n : ℂ) - (p : ℂ)) / (n : ℂ)) * (-z⁻¹))
          = z * (((n : ℂ)⁻¹) * D.trace) - (((n : ℂ) - (p : ℂ)) / (n : ℂ)) := by
            field_simp [hz_ne, hn_ne]; ring
        _ = b * (b⁻¹ - 1 - Δ₁) - (p : ℂ) / (n : ℂ) - (((n : ℂ) - (p : ℂ)) / (n : ℂ)) := by
            rw [h2]
        _ = (b * b⁻¹ - b - b * Δ₁) - 1 := by field_simp [hn_ne]; ring
        _ = -b - b * Δ₁ := by rw [hb_cancel]; ring
        _ = z * (m + m * Δ₁) := by dsimp only [m]; field_simp [hz_ne]; ring
    exact mul_left_cancel₀ hz_ne h3
  have hcomp_int : ∫ ω, companionStieltjes A (W ω) z ∂P = m + m * Δ₁ + Δ₀ := by
    have hrew : (fun ω ↦ companionStieltjes A (W ω) z) =
        fun ω ↦ ((n : ℂ)⁻¹) * (anisotropicResolvent A (W ω) z).trace +
          (((n : ℂ) - (p : ℂ)) / (n : ℂ)) * (-z⁻¹) := funext fun ω ↦ by
      rw [companionStieltjes_def]
      congr 1; field_simp [hn_ne, hz_ne]; ring
    rw [hrew, integral_add (hint_R.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hΔ₀_eq]
    linear_combination hcomp_D
  exact ⟨hm_im, hm_norm, hsilverstein, hcomp_int⟩

end FiniteSampleSilverstein

end ProbabilityTheory
