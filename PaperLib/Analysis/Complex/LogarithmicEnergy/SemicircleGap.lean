/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicEnergy.SemicirclePotential
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact Frullani–Potential Semicircle Logarithmic Energy Gap

The Frullani cosine-integral relative logarithmic energy representation on $(0, \infty)$ using
Mathlib's characteristic function `MeasureTheory.charFun`, the exact cosine-potential semicircle
energy-gap identity at $\mathfrak{F}_{\mathbb{R}}(\sigma) = 3/4$, the lower bound
$\mathfrak{F}_{\mathbb{R}}(\mu) \ge 3/4$, and strict excess energy for measures assigning positive
mass to $[-2, 2]^c$.

## Main declarations

* `PaperLib.MeasureTheory.logEnergyReal_sub_two_mul_add_eq_integral_charFun`,
  `PaperLib.MeasureTheory.integrableOn_norm_charFun_sub_semicircle_sq_div`,
  `PaperLib.MeasureTheory.penalizedLogEnergyRReal_sub_three_quarters_eq`,
  `PaperLib.MeasureTheory.three_quarters_le_penalizedLogEnergyRReal`,
  `PaperLib.MeasureTheory.three_quarters_lt_penalizedLogEnergyRReal_of_pos_measure_compl`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.MeasureTheory

/-! ### Characteristic function and exact Frullani–potential semicircle energy gap -/

private lemma ae_mem_Icc_of_compl_eq_zero {μ : Measure ℝ} {R : ℝ} (hsupp : μ (Icc (-R) R)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ Icc (-R) R :=
  mem_ae_iff.mpr hsupp

private lemma integrable_sq_of_compl_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Icc (-R) R)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  refine (integrable_const (max R 0 ^ 2)).mono'
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have habs : |x| ≤ max R 0 :=
    abs_le.mpr ⟨by linarith [hx.1, le_max_left R 0, le_max_right R 0],
      by linarith [hx.2, le_max_left R 0, le_max_right R 0]⟩
  calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ max R 0 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) habs 2

private lemma integrable_neg_log_abs_sub_prod_of_le_smul_volume {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {M₁ M₂ R : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hμ₁ : μ₁ ≤ ENNReal.ofReal M₁ • volume) (hμ₂ : μ₂ ≤ ENNReal.ofReal M₂ • volume)
    (hsupp₁ : μ₁ (Icc (-R) R)ᶜ = 0) (hsupp₂ : μ₂ (Icc (-R) R)ᶜ = 0) :
    Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ₁.prod μ₂) := by
  let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hν_le : ν ≤ ENNReal.ofReal ((M₁ + M₂) / 2) • volume := by
    intro s
    calc ν s = (1 / 2 : ℝ≥0∞) * μ₁ s + (1 / 2 : ℝ≥0∞) * μ₂ s := by simp [ν]
      _ ≤ (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal M₁ * volume s) +
            (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal M₂ * volume s) := by
          gcongr <;> [exact hμ₁ s; exact hμ₂ s]
      _ = ENNReal.ofReal ((M₁ + M₂) / 2) * volume s := by
          have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          rw [h12, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hν_supp : ν (Icc (-R) R)ᶜ = 0 := by simp [ν, hsupp₁, hsupp₂]
  have hint_ν := integrable_neg_log_abs_sub_of_le_smul_volume_real (by positivity) hν_le
    (integrable_sq_of_compl_Icc_eq_zero hν_supp)
  have hprod_le : (1 / 4 : ℝ≥0∞) • (μ₁.prod μ₂) ≤ ν.prod ν := by
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
      Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.prod_smul_left, Measure.prod_smul_right]
    have hq : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
      rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [hq, mul_smul]
    exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  have hsmul := (hint_ν.mono_measure hprod_le).smul_measure (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
  rwa [smul_smul, show (4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 1 by
    rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul] at hsmul

private lemma norm_exp_I_mul_ofReal_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (u / 2)| ≤ 2 * |u / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |u| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma norm_charFun_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Icc (-R) R)ᶜ = 0) (t : ℝ) :
    ‖charFun μ t - 1‖ ≤ R * |t| := by
  have hone : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by simp [integral_const]
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) μ := by
    refine Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [show charFun μ t - 1 = (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂μ) -
      ∫ _ : ℝ, (1 : ℂ) ∂μ by
    rw [charFun_apply_real]; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; ring_nf,
    ← integral_sub hint_exp (integrable_const (1 : ℂ))]
  calc ‖∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) ∂μ‖
      ≤ ∫ x : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (R * |t|) ∂μ := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · refine Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
              ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖).aestronglyMeasurable 2
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_norm]
          refine (norm_sub_le _ _).trans ?_
          have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero, norm_one]; norm_num
        · filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
          have habs_x : |x| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hbound := norm_exp_I_mul_ofReal_sub_one_le (t * x)
          have harg : Complex.I * ((t * x : ℝ) : ℂ) = Complex.I * (t : ℂ) * (x : ℂ) := by
            push_cast; ring
          rw [harg, abs_mul] at hbound
          calc ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖ ≤ |t| * |x| := hbound
            _ ≤ |t| * R := mul_le_mul_of_nonneg_left habs_x (abs_nonneg t)
            _ = R * |t| := mul_comm _ _
    _ = R * |t| := by simp

private lemma modifiedCosineIntegral_le_half_sq (x : ℝ) :
    Real.modifiedCosineIntegral x ≤ x ^ 2 / 2 := by
  rw [Real.modifiedCosineIntegral_eq_integral_unit, intervalIntegral.integral_of_le zero_le_one]
  calc ∫ t in Ioc (0 : ℝ) 1, (1 - Real.cos (x * t)) / t
      ≤ ∫ _ in Ioc (0 : ℝ) 1, (x ^ 2 / 2 : ℝ) := by
        refine setIntegral_mono_on
          ((Real.intervalIntegrable_cos_mul_sub_cos_mul_div 0 x 0 1).1.congr_fun
            (fun t _ ↦ by simp [zero_mul, Real.cos_zero]) measurableSet_Ioc)
          (integrable_const _) measurableSet_Ioc fun t ht ↦ ?_
        have h1 : 1 - Real.cos (x * t) ≤ (x * t) ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := x * t)]
        have h2 : (1 - Real.cos (x * t)) / t ≤ x ^ 2 * t / 2 := by
          rw [div_le_div_iff₀ ht.1 zero_lt_two]
          nlinarith [sq_nonneg x, ht.1, ht.2]
        nlinarith [sq_nonneg x, ht.2]
    _ = x ^ 2 / 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_smul]

private lemma cosine_frullani_uniform_bound (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ r : ℝ, 0 < r → r ≤ 2 * R →
      |∫ t in (0 : ℝ)..T, (Real.cos (r * t) - Real.cos t) / t| ≤ C + |Real.log r| := by
  have htend := Real.tendsto_modifiedCosineIntegral_sub_log_atTop
  rw [Metric.tendsto_atTop] at htend
  rcases htend 1 zero_lt_one with ⟨B, hB⟩
  let M : ℝ := max (max B 1) (2 * R)
  have hM1 : 1 ≤ M := (le_max_right B 1).trans (le_max_left _ _)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  let K : ℝ := (|Real.eulerMascheroniConstant| + 1) + M ^ 2 / 2 + Real.log M
  let C : ℝ := 2 * K + 1
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ |Real.eulerMascheroniConstant| := abs_nonneg _
    dsimp only [C, K]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro T hT r hr0 hrR
  have hcos1 : (fun t : ℝ ↦ (Real.cos (r * t) - Real.cos t) / t) =
      fun t : ℝ ↦ (Real.cos (r * t) - Real.cos (1 * t)) / t := by ext t; rw [one_mul]
  rw [hcos1, Real.integral_cos_mul_sub_cos_mul_div, one_mul, abs_sub_comm]
  have hcin_nn : ∀ x : ℝ, 0 ≤ Real.modifiedCosineIntegral x := Real.modifiedCosineIntegral_nonneg
  have hlarge : ∀ x : ℝ, M ≤ x →
      |Real.modifiedCosineIntegral x - Real.log x| ≤ |Real.eulerMascheroniConstant| + 1 := by
    intro x hx
    have hdist := hB x ((le_max_left B 1).trans ((le_max_left _ _).trans hx))
    rw [Real.dist_eq] at hdist
    have := abs_sub_abs_le_abs_sub (Real.modifiedCosineIntegral x - Real.log x)
      Real.eulerMascheroniConstant
    linarith
  have hT_bound : |Real.modifiedCosineIntegral T - Real.log T| ≤ K := by
    rcases le_or_gt M T with hbig | hsm
    · have := hlarge T hbig
      dsimp only [K]; linarith [show (0 : ℝ) ≤ M ^ 2 / 2 by positivity]
    · have hcinT := modifiedCosineIntegral_le_half_sq T
      have hTsq : T ^ 2 / 2 ≤ M ^ 2 / 2 := by nlinarith
      have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT
      have hlogT1 : Real.log T ≤ Real.log M := Real.log_le_log (by linarith) hsm.le
      rw [abs_le]; dsimp only [K]
      constructor <;> linarith [hcin_nn T, abs_nonneg Real.eulerMascheroniConstant]
  rcases le_or_gt M (r * T) with hrbig | hrsm
  · have hrT_bound := hlarge (r * T) hrbig
    have hlog_eq : Real.log T - Real.log (r * T) = -Real.log r := by
      rw [Real.log_mul hr0.ne' (by linarith)]; ring
    have htri : |Real.modifiedCosineIntegral T - Real.modifiedCosineIntegral (r * T)| ≤
        |Real.modifiedCosineIntegral T - Real.log T| + |Real.log r| +
          |Real.modifiedCosineIntegral (r * T) - Real.log (r * T)| := by
      have heq : Real.modifiedCosineIntegral T - Real.modifiedCosineIntegral (r * T) =
          (Real.modifiedCosineIntegral T - Real.log T) + (-Real.log r) -
            (Real.modifiedCosineIntegral (r * T) - Real.log (r * T)) := by
        rw [← hlog_eq]; ring
      rw [heq]
      have h1 := abs_sub ((Real.modifiedCosineIntegral T - Real.log T) + (-Real.log r))
        (Real.modifiedCosineIntegral (r * T) - Real.log (r * T))
      have h2 := abs_add_le (Real.modifiedCosineIntegral T - Real.log T) (-Real.log r)
      rw [abs_neg] at h2
      linarith
    rw [abs_sub_comm] at htri
    dsimp only [C, K] at hT_bound ⊢
    linarith [show (0 : ℝ) ≤ M ^ 2 / 2 by positivity]
  · have hcin_rT : Real.modifiedCosineIntegral (r * T) ≤ M ^ 2 / 2 := by
      have h1 := modifiedCosineIntegral_le_half_sq (r * T)
      have h2 : (r * T) ^ 2 ≤ M ^ 2 := by nlinarith [hrsm, mul_pos hr0 (by linarith : 0 < T)]
      linarith
    rcases le_or_gt 1 r with hr1 | hr1
    · have hT_le : T ≤ M := by nlinarith [hrsm]
      have hlogT_le : Real.log T ≤ Real.log M := Real.log_le_log (by linarith) hT_le
      have hT_le2 : Real.modifiedCosineIntegral T ≤ K + Real.log M := by
        have := (abs_le.mp hT_bound).2; linarith
      rw [abs_le]; dsimp only [C, K] at hT_le2 ⊢
      constructor <;> linarith [hcin_nn T, hcin_nn (r * T),
        abs_nonneg Real.eulerMascheroniConstant, abs_nonneg (Real.log r)]
    · have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
      have hlogT_le : Real.log T ≤ Real.log M - Real.log r := by
        have h1 : Real.log (r * T) ≤ Real.log M := Real.log_le_log (by positivity) hrsm.le
        rw [Real.log_mul hr0.ne' (by linarith)] at h1; linarith
      have htri : |Real.modifiedCosineIntegral T - Real.modifiedCosineIntegral (r * T)| ≤
          |Real.modifiedCosineIntegral T - Real.log T| + |Real.log T| +
            |Real.modifiedCosineIntegral (r * T)| := by
        have heq : Real.modifiedCosineIntegral T - Real.modifiedCosineIntegral (r * T) =
            (Real.modifiedCosineIntegral T - Real.log T) + Real.log T -
              Real.modifiedCosineIntegral (r * T) := by ring
        rw [heq]
        have h1 := abs_sub ((Real.modifiedCosineIntegral T - Real.log T) + Real.log T)
          (Real.modifiedCosineIntegral (r * T))
        have h2 := abs_add_le (Real.modifiedCosineIntegral T - Real.log T) (Real.log T)
        linarith
      rw [abs_of_nonneg (Real.log_nonneg hT), abs_of_nonneg (hcin_nn (r * T))] at htri
      rw [abs_sub_comm] at htri
      rw [abs_of_neg hlog_neg]
      dsimp only [C, K] at hT_bound ⊢
      linarith [abs_nonneg Real.eulerMascheroniConstant]

private lemma integral_cos_sub_eq_norm_charFun_sq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (t : ℝ) :
    (∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₁.prod μ₁)) -
      2 * (∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₁.prod μ₂)) +
      (∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₂.prod μ₂)) =
      ‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 := by
  have hint_exp : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) ν := by
    intro ν _
    refine Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint_conj : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))) ν := by
    intro ν _
    refine Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
      starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_conj]
    have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hchar : ∀ (ν : Measure ℝ),
      (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν) = charFun ν t := by
    intro ν
    rw [charFun_apply_real]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; ring_nf
  have hcross : ∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(ν₁.prod ν₂) =
        (charFun ν₁ t * starRingEnd ℂ (charFun ν₂ t)).re := by
    intro ν₁ ν₂ _ _
    have hre : ∀ x y : ℝ, Real.cos ((x - y) * t) =
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))).re := by
      intro x y
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.exp_add]
      have harg : Complex.I * (t : ℂ) * (x : ℂ) + -Complex.I * (t : ℂ) * (y : ℂ) =
          (((x - y) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (p.2 : ℂ)))) (ν₁.prod ν₂) :=
      (hint_exp ν₁).mul_prod (hint_conj ν₂)
    have hre_int :
        (∫ p : ℝ × ℝ, (Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (p.2 : ℂ)))).re ∂(ν₁.prod ν₂)) =
        (∫ p : ℝ × ℝ, Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (p.2 : ℂ))) ∂(ν₁.prod ν₂)).re := by
      simpa using Complex.reCLM.integral_comp_comm hprod_int
    rw [hre_int]
    congr 1
    rw [integral_prod _ hprod_int]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, hchar ν₁, integral_conj, hchar ν₂]
  rw [hcross μ₁ μ₁, hcross μ₁ μ₂, hcross μ₂ μ₂, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub]
  have h1 : (charFun μ₁ t * starRingEnd ℂ (charFun μ₁ t)).re =
      Complex.normSq (charFun μ₁ t) := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  have h2 : (charFun μ₂ t * starRingEnd ℂ (charFun μ₂ t)).re =
      Complex.normSq (charFun μ₂ t) := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  have hconj_re : (charFun μ₂ t * starRingEnd ℂ (charFun μ₁ t)).re =
      (charFun μ₁ t * starRingEnd ℂ (charFun μ₂ t)).re := by
    rw [← Complex.conj_re (charFun μ₁ t * starRingEnd ℂ (charFun μ₂ t)), map_mul,
      starRingEnd_self_apply, mul_comm]
  rw [h1, h2]
  linarith

private lemma abs_cos_mul_sub_cos_div_le {a t : ℝ} (ht : 0 < t) :
    |(Real.cos (a * t) - Real.cos t) / t| ≤ |a| + 1 := by
  have hone_sub : ∀ u : ℝ, |1 - Real.cos u| ≤ |u| := by
    intro u
    have hre : 1 - Real.cos u = ((1 : ℂ) - Complex.exp (Complex.I * (u : ℂ))).re := by
      rw [Complex.sub_re, Complex.one_re, show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I_re]
    rw [hre]
    calc |((1 : ℂ) - Complex.exp (Complex.I * (u : ℂ))).re|
        ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (u : ℂ))‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ := norm_sub_rev _ _
      _ ≤ |u| := norm_exp_I_mul_ofReal_sub_one_le u
  have hnum : |Real.cos (a * t) - Real.cos t| ≤ (|a| + 1) * t := by
    have heq : Real.cos (a * t) - Real.cos t = (1 - Real.cos t) - (1 - Real.cos (a * t)) := by
      ring
    rw [heq]
    calc |(1 - Real.cos t) - (1 - Real.cos (a * t))|
        ≤ |1 - Real.cos t| + |1 - Real.cos (a * t)| := abs_sub _ _
      _ ≤ |t| + |a * t| := add_le_add (hone_sub t) (hone_sub (a * t))
      _ = (|a| + 1) * t := by rw [abs_mul, abs_of_pos ht]; ring
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact hnum

private lemma ae_ne_prod_of_le_smul_volume {ν₁ ν₂ : Measure ℝ} [SFinite ν₂]
    {M₂ : ℝ} (hν₂ : ν₂ ≤ ENNReal.ofReal M₂ • volume) :
    ∀ᵐ p ∂(ν₁.prod ν₂), p.1 ≠ p.2 := by
  have hdiag : (ν₁.prod ν₂) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left
        (isClosed_eq continuous_fst continuous_snd).measurableSet)]
    refine Eventually.of_forall fun x ↦ ?_
    change ν₂ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from by ext y; simp [eq_comm]]
    exact le_antisymm ((hν₂ {x}).trans_eq (by simp)) bot_le
  exact mem_ae_iff.mpr (by simpa [Set.compl_def])

private lemma ae_prod_mem_Icc_of_compl {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₂] {R : ℝ} (hsupp₁ : ν₁ (Icc (-R) R)ᶜ = 0)
    (hsupp₂ : ν₂ (Icc (-R) R)ᶜ = 0) :
    ∀ᵐ p ∂(ν₁.prod ν₂), p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R := by
  have hae₁ : ∀ᵐ x ∂ν₁, x ∈ Icc (-R) R := ae_mem_Icc_of_compl_eq_zero hsupp₁
  have hae₂ : ∀ᵐ y ∂ν₂, y ∈ Icc (-R) R := ae_mem_Icc_of_compl_eq_zero hsupp₂
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R} :=
    measurableSet_Icc.preimage measurable_fst |>.inter (measurableSet_Icc.preimage measurable_snd)
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact hae₁.mono fun x hx ↦ hae₂.mono fun y hy ↦ ⟨hx, hy⟩

private lemma integral_cos_div_fubini {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {R T : ℝ}
    (hT : 0 ≤ T) (hsupp₁ : ν₁ (Icc (-R) R)ᶜ = 0) (hsupp₂ : ν₂ (Icc (-R) R)ᶜ = 0) :
    ∫ t in (0 : ℝ)..T, (∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t
      ∂(ν₁.prod ν₂)) =
      ∫ p : ℝ × ℝ, (∫ t in (0 : ℝ)..T, (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t)
        ∂(ν₁.prod ν₂) := by
  rw [intervalIntegral.integral_of_le hT]
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
      (Real.cos ((q.2.1 - q.2.2) * q.1) - Real.cos q.1) / q.1)
      (μT.prod (ν₁.prod ν₂)) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦
        (Real.cos ((q.2.1 - q.2.2) * q.1) - Real.cos q.1) / q.1)
        (μT.prod (ν₁.prod ν₂)) :=
      (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) ↦
        (Real.cos ((q.2.1 - q.2.2) * q.1) - Real.cos q.1) / q.1).aestronglyMeasurable
    refine (integrable_const (2 * R + 1)).mono' hmeas ?_
    have hm : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ Ioc (0 : ℝ) T ∧
        (q.2.1 ∈ Icc (-R) R ∧ q.2.2 ∈ Icc (-R) R)} :=
      (measurableSet_Ioc.preimage measurable_fst).inter
        (((measurableSet_Icc.preimage measurable_fst).inter
          (measurableSet_Icc.preimage measurable_snd)).preimage measurable_snd)
    have hae : ∀ᵐ q ∂(μT.prod (ν₁.prod ν₂)), q.1 ∈ Ioc (0 : ℝ) T ∧
        (q.2.1 ∈ Icc (-R) R ∧ q.2.2 ∈ Icc (-R) R) := by
      rw [Measure.ae_prod_iff_ae_ae hm]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        (ae_prod_mem_Icc_of_compl hsupp₁ hsupp₂).mono fun p hp ↦ ⟨ht, hp⟩
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs]
    have hdiff : |q.2.1 - q.2.2| ≤ 2 * R :=
      abs_le.mpr ⟨by linarith [hq.2.1.1, hq.2.2.2], by linarith [hq.2.1.2, hq.2.2.1]⟩
    linarith [abs_cos_mul_sub_cos_div_le (a := q.2.1 - q.2.2) hq.1.1]
  have hfub := integral_prod_symm (fun q : ℝ × (ℝ × ℝ) ↦
      (Real.cos ((q.2.1 - q.2.2) * q.1) - Real.cos q.1) / q.1) hprod_int
  change ∫ t : ℝ, (∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t ∂(ν₁.prod ν₂))
      ∂μT = _
  rw [← integral_prod _ hprod_int, hfub]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  change ∫ t in Ioc 0 T, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t = _
  rw [← intervalIntegral.integral_of_le hT]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rcases le_total 0 (p.1 - p.2) with hp | hp
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp, neg_mul, Real.cos_neg]

private lemma tendsto_integral_cosine_frullani_prod {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {M₂ R : ℝ}
    (hν₂ : ν₂ ≤ ENNReal.ofReal M₂ • volume)
    (hsupp₁ : ν₁ (Icc (-R) R)ᶜ = 0) (hsupp₂ : ν₂ (Icc (-R) R)ᶜ = 0)
    (hint : Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (ν₁.prod ν₂)) :
    Tendsto (fun n : ℕ ↦
      ∫ p : ℝ × ℝ, (∫ t in (0 : ℝ)..((n : ℝ) + 1),
        (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) ∂(ν₁.prod ν₂))
      atTop (𝓝 (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(ν₁.prod ν₂))) := by
  rcases cosine_frullani_uniform_bound R with ⟨C, _, hC⟩
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ t in (0 : ℝ)..b n, (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) (ν₁.prod ν₂) := by
    intro n
    have heq : (fun p : ℝ × ℝ ↦
        ∫ t in (0 : ℝ)..b n, (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) =
        fun p : ℝ × ℝ ↦ Real.modifiedCosineIntegral (b n) -
          Real.modifiedCosineIntegral (|p.1 - p.2| * b n) := by
      ext p
      have h1 : (fun t : ℝ ↦ (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) =
          fun t : ℝ ↦ (Real.cos (|p.1 - p.2| * t) - Real.cos (1 * t)) / t := by
        ext t; rw [one_mul]
      rw [h1, Real.integral_cos_mul_sub_cos_mul_div, one_mul]
    rw [heq]
    have hc : Continuous fun p : ℝ × ℝ ↦
        Real.modifiedCosineIntegral (b n) - Real.modifiedCosineIntegral (|p.1 - p.2| * b n) :=
      continuous_const.sub (Real.continuous_modifiedCosineIntegral.comp (by fun_prop))
    exact hc.aestronglyMeasurable
  have hae_supp := ae_prod_mem_Icc_of_compl hsupp₁ hsupp₂
  have hae_ne : ∀ᵐ p ∂(ν₁.prod ν₂), p.1 ≠ p.2 := ae_ne_prod_of_le_smul_volume hν₂
  have hbound : ∀ n : ℕ, ∀ᵐ p ∂(ν₁.prod ν₂),
      ‖∫ t in (0 : ℝ)..b n, (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t‖ ≤
        C + |(-Real.log (|p.1 - p.2|))| := by
    intro n
    filter_upwards [hae_supp, hae_ne] with p hp hne
    rw [Real.norm_eq_abs, abs_neg]
    have hr0 : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hrR : |p.1 - p.2| ≤ 2 * R :=
      abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
    exact hC (b n) (by dsimp [b]; linarith) |p.1 - p.2| hr0 hrR
  have hdom : Integrable (fun p : ℝ × ℝ ↦ C + |(-Real.log (|p.1 - p.2|))|) (ν₁.prod ν₂) :=
    (integrable_const C).add hint.abs
  have hlim : ∀ᵐ p ∂(ν₁.prod ν₂), Tendsto (fun n : ℕ ↦
      ∫ t in (0 : ℝ)..b n, (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t)
      atTop (𝓝 (-Real.log |p.1 - p.2|)) := by
    filter_upwards [hae_ne] with p hne
    have hr0 : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hfr := (Real.tendsto_integral_cos_mul_sub_cos_mul_div_atTop hr0 zero_lt_one).comp hb_tend
    have hlog : Real.log (1 / |p.1 - p.2|) = -Real.log |p.1 - p.2| := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hfr
    refine hfr.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    simp only [one_mul]
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) hdom hlim

/-- **Frullani cosine-integral relative logarithmic energy identity**: for any two compactly
supported Borel probability measures `μ₁, μ₂` on `ℝ` with bounded densities,
`‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 / t` is integrable on `(0, ∞)` and its integral equals
`logEnergyReal μ₁ - 2 * ∫ p, -Real.log |p.1 - p.2| ∂(μ₁.prod μ₂) + logEnergyReal μ₂`. -/
theorem logEnergyReal_sub_two_mul_add_eq_integral_charFun {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {M₁ M₂ R : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hμ₁ : μ₁ ≤ ENNReal.ofReal M₁ • volume) (hμ₂ : μ₂ ≤ ENNReal.ofReal M₂ • volume)
    (hsupp₁ : μ₁ (Icc (-R) R)ᶜ = 0) (hsupp₂ : μ₂ (Icc (-R) R)ᶜ = 0) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 / t) (Ioi 0) volume ∧
      logEnergyReal μ₁ - 2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ₁.prod μ₂)) +
        logEnergyReal μ₂ =
        ∫ t in Ioi (0 : ℝ), ‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 / t := by
  let R' : ℝ := max R 1
  have hsupp₁' : μ₁ (Icc (-R') R')ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith [le_max_left R 1])
      (le_max_left R 1))) hsupp₁
  have hsupp₂' : μ₂ (Icc (-R') R')ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith [le_max_left R 1])
      (le_max_left R 1))) hsupp₂
  have hint11 := integrable_neg_log_abs_sub_prod_of_le_smul_volume hM₁ hM₁ hμ₁ hμ₁ hsupp₁' hsupp₁'
  have hint12 := integrable_neg_log_abs_sub_prod_of_le_smul_volume hM₁ hM₂ hμ₁ hμ₂ hsupp₁' hsupp₂'
  have hint22 := integrable_neg_log_abs_sub_prod_of_le_smul_volume hM₂ hM₂ hμ₂ hμ₂ hsupp₂' hsupp₂'
  let Q : ℝ :=
    (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ₁.prod μ₁)) -
      2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ₁.prod μ₂)) +
      (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ₂.prod μ₂))
  have hQ_eq : logEnergyReal μ₁ - 2 * (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ₁.prod μ₂)) +
      logEnergyReal μ₂ = Q := by
    rw [logEnergyReal_eq_integral_of_le_smul_volume_real hM₁ hμ₁
          (integrable_sq_of_compl_Icc_eq_zero hsupp₁'),
        logEnergyReal_eq_integral_of_le_smul_volume_real hM₂ hμ₂
          (integrable_sq_of_compl_Icc_eq_zero hsupp₂')]
  let g : ℝ → ℝ := fun t ↦ ‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 / t
  have hg_int_Ioc : ∀ T : ℝ, 0 ≤ T → IntegrableOn g (Ioc 0 T) volume := by
    intro T _
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 T)) :=
      (by fun_prop : Measurable fun t : ℝ ↦
        ‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 / t).aestronglyMeasurable
    refine (integrable_const ((2 * R') ^ 2 * T)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hg_nn : 0 ≤ g t := div_nonneg (sq_nonneg _) ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn, div_le_iff₀ ht.1]
    have hsub : ‖charFun μ₁ t - charFun μ₂ t‖ ≤ 2 * R' * t := by
      have h1 := norm_charFun_sub_one_le hsupp₁' t
      have h2 := norm_charFun_sub_one_le hsupp₂' t
      rw [abs_of_pos ht.1] at h1 h2
      calc ‖charFun μ₁ t - charFun μ₂ t‖
          = ‖(charFun μ₁ t - 1) - (charFun μ₂ t - 1)‖ := by congr 1; ring
        _ ≤ ‖charFun μ₁ t - 1‖ + ‖charFun μ₂ t - 1‖ := norm_sub_le _ _
        _ ≤ R' * t + R' * t := add_le_add h1 h2
        _ = 2 * R' * t := by ring
    calc ‖charFun μ₁ t - charFun μ₂ t‖ ^ 2 ≤ (2 * R' * t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsub 2
      _ = (2 * R') ^ 2 * t * t := by ring
      _ ≤ (2 * R') ^ 2 * T * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) ht.1.le
  have htrunc : ∀ T : ℝ, 0 ≤ T →
      ∫ t in (0 : ℝ)..T, g t =
        (∫ p : ℝ × ℝ, (∫ t in (0 : ℝ)..T,
          (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) ∂(μ₁.prod μ₁)) -
          2 * (∫ p : ℝ × ℝ, (∫ t in (0 : ℝ)..T,
            (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) ∂(μ₁.prod μ₂)) +
          (∫ p : ℝ × ℝ, (∫ t in (0 : ℝ)..T,
            (Real.cos (|p.1 - p.2| * t) - Real.cos t) / t) ∂(μ₂.prod μ₂)) := by
    intro T hT
    rw [← integral_cos_div_fubini hT hsupp₁' hsupp₁',
      ← integral_cos_div_fubini hT hsupp₁' hsupp₂',
      ← integral_cos_div_fubini hT hsupp₂' hsupp₂']
    have hint_t : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
        (ν₁ (Icc (-R') R')ᶜ = 0) → (ν₂ (Icc (-R') R')ᶜ = 0) →
        IntervalIntegrable (fun t : ℝ ↦
          ∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t ∂(ν₁.prod ν₂))
          volume 0 T := by
      intro ν₁ ν₂ _ _ hs₁ hs₂
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
          ∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t ∂(ν₁.prod ν₂))
          (volume.restrict (Ioc 0 T)) := by
        have hm : Measurable fun p : ℝ × (ℝ × ℝ) ↦
            (Real.cos ((p.2.1 - p.2.2) * p.1) - Real.cos p.1) / p.1 := by fun_prop
        exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine (integrable_const (2 * R' + 1)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      calc |∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t ∂(ν₁.prod ν₂)|
          ≤ ∫ p : ℝ × ℝ, ‖(Real.cos ((p.1 - p.2) * t) - Real.cos t) / t‖ ∂(ν₁.prod ν₂) := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ × ℝ, (2 * R' + 1) ∂(ν₁.prod ν₂) := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine Integrable.of_bound (by fun_prop : Continuous fun p : ℝ × ℝ ↦
                  ‖(Real.cos ((p.1 - p.2) * t) - Real.cos t) / t‖).aestronglyMeasurable
                (2 / t) (ae_of_all _ fun p ↦ ?_)
              rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
              refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) ht.1.le
              linarith [Real.abs_cos_le_one ((p.1 - p.2) * t), Real.abs_cos_le_one t]
            · filter_upwards [ae_prod_mem_Icc_of_compl hs₁ hs₂] with p hp
              rw [Real.norm_eq_abs]
              have hdiff : |p.1 - p.2| ≤ 2 * R' :=
                abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
              exact (abs_cos_mul_sub_cos_div_le (a := p.1 - p.2) ht.1).trans (by linarith)
        _ = 2 * R' + 1 := by simp
    rw [← intervalIntegral.integral_const_mul (2 : ℝ),
      ← intervalIntegral.integral_sub (hint_t μ₁ μ₁ hsupp₁' hsupp₁')
        ((hint_t μ₁ μ₂ hsupp₁' hsupp₂').const_mul 2),
      ← intervalIntegral.integral_add
        ((hint_t μ₁ μ₁ hsupp₁' hsupp₁').sub ((hint_t μ₁ μ₂ hsupp₁' hsupp₂').const_mul 2))
        (hint_t μ₂ μ₂ hsupp₂' hsupp₂')]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hlin : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
        (∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) * t) - Real.cos t) / t ∂(ν₁.prod ν₂)) =
          ((∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(ν₁.prod ν₂)) - Real.cos t) / t := by
      intro ν₁ ν₂ _ _
      have hint_c : Integrable (fun p : ℝ × ℝ ↦ Real.cos ((p.1 - p.2) * t)) (ν₁.prod ν₂) :=
        Integrable.of_bound (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.cos ((p.1 - p.2) * t)).aestronglyMeasurable 1
          (ae_of_all _ fun p ↦ Real.abs_cos_le_one _)
      rw [integral_div, integral_sub hint_c (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [hlin μ₁ μ₁, hlin μ₁ μ₂, hlin μ₂ μ₂]
    have hsq := integral_cos_sub_eq_norm_charFun_sq (μ₁ := μ₁) (μ₂ := μ₂) t
    dsimp only [g]
    have halg : ((∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₁.prod μ₁)) - Real.cos t) / t -
        2 * (((∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₁.prod μ₂)) - Real.cos t) / t) +
        ((∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₂.prod μ₂)) - Real.cos t) / t =
        ((∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₁.prod μ₁)) -
          2 * (∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₁.prod μ₂)) +
          (∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) * t) ∂(μ₂.prod μ₂))) / t := by ring
    rw [halg, hsq]
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim_Q : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..b n, g t) atTop (𝓝 Q) := by
    have h1 := tendsto_integral_cosine_frullani_prod hμ₁ hsupp₁' hsupp₁' hint11
    have h2 := tendsto_integral_cosine_frullani_prod hμ₂ hsupp₁' hsupp₂' hint12
    have h3 := tendsto_integral_cosine_frullani_prod hμ₂ hsupp₂' hsupp₂' hint22
    refine ((h1.sub (h2.const_mul 2)).add h3).congr fun n ↦ ?_
    exact (htrunc (b n) (by dsimp [b]; positivity)).symm
  have hlim_norm : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..b n, ‖g t‖) atTop (𝓝 Q) := by
    refine hlim_Q.congr fun n ↦ ?_
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le (by dsimp [b]; positivity)] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) ht.1.le)]
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto Q 0
      (fun n ↦ hg_int_Ioc (b n) (by dsimp [b]; positivity)) hb_tend hlim_norm
  have hlim_Ioi := intervalIntegral_tendsto_integral_Ioi 0 hg_int hb_tend
  refine ⟨hg_int, ?_⟩
  rw [hQ_eq]
  exact tendsto_nhds_unique hlim_Q hlim_Ioi

private lemma semicircleReal_zero_one_le_smul_volume :
    TauCeti.Probability.semicircleReal 0 1 ≤ ENNReal.ofReal (Real.pi⁻¹) • volume := by
  refine le_ofReal_smul_volume_of_withDensity
    (TauCeti.Probability.semicircleReal_eq_withDensity 0 zero_lt_one) (.of_forall fun x ↦ ?_)
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt_le : Real.sqrt (4 - x ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2) ≤ (2 * Real.pi)⁻¹ * 2 := by gcongr
    _ = Real.pi⁻¹ := by field_simp

private lemma semicircleReal_zero_one_compl_Icc_eq_zero :
    (TauCeti.Probability.semicircleReal 0 1) (Icc (-2 : ℝ) 2)ᶜ = 0 := by
  have h := TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at h
  exact h

private lemma semicircleReal_zero_one_compl_Icc_eq_zero_of_le {R : ℝ} (hR : 2 ≤ R) :
    (TauCeti.Probability.semicircleReal 0 1) (Icc (-R) R)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hR))
    semicircleReal_zero_one_compl_Icc_eq_zero

private lemma integrable_semicircleExcessPotential_of_compl {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Icc (-R) R)ᶜ = 0) :
    Integrable semicircleExcessPotential μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    continuous_semicircleExcessPotential.continuousOn (s := Icc (-R) R)
  refine (integrable_const C).mono' continuous_semicircleExcessPotential.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
  exact hC x hx

/-- Integrability of `‖charFun μ t - charFun σ t‖ ^ 2 / t` on `(0, ∞)` against the standard
semicircle law `σ = TauCeti.Probability.semicircleReal 0 1`. -/
theorem integrableOn_norm_charFun_sub_semicircle_sq_div {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M R : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) (hsupp : μ (Icc (-R) R)ᶜ = 0) :
    IntegrableOn (fun t : ℝ ↦
      ‖charFun μ t - charFun (TauCeti.Probability.semicircleReal 0 1) t‖ ^ 2 / t)
      (Ioi 0) volume := by
  let R' : ℝ := max R 2
  have hsupp' : μ (Icc (-R') R')ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith [le_max_left R 2])
      (le_max_left R 2))) hsupp
  exact (logEnergyReal_sub_two_mul_add_eq_integral_charFun hM (by positivity) hμ
    semicircleReal_zero_one_le_smul_volume hsupp'
    (semicircleReal_zero_one_compl_Icc_eq_zero_of_le (le_max_right R 2))).1

/-- **Semicircle logarithmic energy gap identity**: for any compactly supported Borel probability
measure `μ` on `ℝ` with a bounded density,
$$\mathfrak{F}_{\mathbb{R}}(\mu) - \frac{3}{4}
  = \int_{\mathbb{R}} \mathfrak{v}_{\mathrm{sc}}(x)\,d\mu(x)
  + \int_0^\infty \frac{|\hat{\mu}(t) - \hat{\sigma}(t)|^2}{t}\,dt,$$
where $\sigma = \mathrm{TauCeti.Probability.semicircleReal}\;0\;1$. -/
theorem penalizedLogEnergyRReal_sub_three_quarters_eq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M R : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) (hsupp : μ (Icc (-R) R)ᶜ = 0) :
    penalizedLogEnergyRReal μ - 3 / 4 =
      (∫ x : ℝ, semicircleExcessPotential x ∂μ) +
        ∫ t in Ioi (0 : ℝ),
          ‖charFun μ t - charFun (TauCeti.Probability.semicircleReal 0 1) t‖ ^ 2 / t := by
  let σ := TauCeti.Probability.semicircleReal 0 1
  let R' : ℝ := max R 2
  have hsupp_μ' : μ (Icc (-R') R')ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith [le_max_left R 2])
      (le_max_left R 2))) hsupp
  have hsupp_σ' : σ (Icc (-R') R')ᶜ = 0 :=
    semicircleReal_zero_one_compl_Icc_eq_zero_of_le (le_max_right R 2)
  have hrel := (logEnergyReal_sub_two_mul_add_eq_integral_charFun hM (by positivity) hμ
    semicircleReal_zero_one_le_smul_volume hsupp_μ' hsupp_σ').2
  rw [logEnergyReal_semicircleReal_zero_one] at hrel
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ.prod σ) :=
    integrable_neg_log_abs_sub_prod_of_le_smul_volume hM (by positivity) hμ
      semicircleReal_zero_one_le_smul_volume hsupp_μ' hsupp_σ'
  have hfub : (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod σ)) =
      ∫ x : ℝ, logPotential σ (x : ℂ) ∂μ := by
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [logPotential_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hfub] at hrel
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_compl_Icc_eq_zero hsupp
  have hint_exc : Integrable semicircleExcessPotential μ :=
    integrable_semicircleExcessPotential_of_compl hsupp
  have hint_pot : Integrable (fun x : ℝ ↦ logPotential σ (x : ℂ)) μ := by
    have heq : (fun x : ℝ ↦ logPotential σ (x : ℂ)) =
        fun x : ℝ ↦ (1 + semicircleExcessPotential x - x ^ 2 / 2) / 2 := by
      ext x
      linarith [half_sq_add_two_mul_logPotential_semicircle x]
    rw [heq]
    exact (((integrable_const (1 : ℝ)).add hint_exc).sub (hint_sq.div_const 2)).div_const 2
  have hpot_int : (∫ x : ℝ, x ^ 2 / 2 ∂μ) + 2 * (∫ x : ℝ, logPotential σ (x : ℂ) ∂μ) =
      1 + ∫ x : ℝ, semicircleExcessPotential x ∂μ := by
    rw [← integral_const_mul, ← integral_add (hint_sq.div_const 2) (hint_pot.const_mul 2)]
    have hpt : (fun x : ℝ ↦ x ^ 2 / 2 + 2 * logPotential σ (x : ℂ)) =
        fun x : ℝ ↦ 1 + semicircleExcessPotential x :=
      funext half_sq_add_two_mul_logPotential_semicircle
    rw [hpt, integral_add (integrable_const (1 : ℝ)) hint_exc, integral_const, probReal_univ,
      one_smul]
  have hm2 : (∫ x : ℝ, x ^ 2 / 2 ∂μ) = 2⁻¹ * secondMoment μ := by
    rw [secondMoment_def, integral_div]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have htop : logEnergyEReal μ ≠ ⊤ := logEnergyEReal_ne_top_of_le_smul_volume_real hM hμ
  have hbot : logEnergyEReal μ ≠ ⊥ := logEnergyEReal_ne_bot_of_integrable_sq_real hint_sq
  rw [penalizedLogEnergyRReal_eq_add hint_sq htop hbot]
  linarith

/-- For every compactly supported Borel probability measure `μ` on `ℝ` with a bounded density,
$\mathfrak{F}_{\mathbb{R}}(\mu) \ge \frac{3}{4}$. -/
theorem three_quarters_le_penalizedLogEnergyRReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M R : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) (hsupp : μ (Icc (-R) R)ᶜ = 0) :
    3 / 4 ≤ penalizedLogEnergyRReal μ := by
  have hgap := penalizedLogEnergyRReal_sub_three_quarters_eq hM hμ hsupp
  have h1 : 0 ≤ ∫ x : ℝ, semicircleExcessPotential x ∂μ :=
    integral_nonneg semicircleExcessPotential_nonneg
  have h2 : 0 ≤ ∫ t in Ioi (0 : ℝ),
      ‖charFun μ t - charFun (TauCeti.Probability.semicircleReal 0 1) t‖ ^ 2 / t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ div_nonneg (sq_nonneg _) ht.le
  linarith

/-- If `μ` additionally assigns positive mass to `[-2, 2]ᶜ`, then
$\mathfrak{F}_{\mathbb{R}}(\mu) > \frac{3}{4}$. -/
theorem three_quarters_lt_penalizedLogEnergyRReal_of_pos_measure_compl {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M R : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • volume) (hsupp : μ (Icc (-R) R)ᶜ = 0)
    (hpos : 0 < μ (Icc (-2 : ℝ) 2)ᶜ) :
    3 / 4 < penalizedLogEnergyRReal μ := by
  have hgap := penalizedLogEnergyRReal_sub_three_quarters_eq hM hμ hsupp
  have hint_exc : Integrable semicircleExcessPotential μ :=
    integrable_semicircleExcessPotential_of_compl hsupp
  have hsub : (Icc (-2 : ℝ) 2)ᶜ ⊆ Function.support semicircleExcessPotential := by
    intro x hx
    rw [mem_compl_iff, mem_Icc, not_and_or] at hx
    have habs : 2 < |x| := by
      rcases hx with hlt | hgt
      · push Not at hlt
        exact lt_abs.mpr (Or.inr (by linarith))
      · push Not at hgt
        exact lt_abs.mpr (Or.inl hgt)
    exact (semicircleExcessPotential_pos_of_two_lt_abs habs).ne'
  have h1 : 0 < ∫ x : ℝ, semicircleExcessPotential x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg semicircleExcessPotential_nonneg hint_exc]
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  have h2 : 0 ≤ ∫ t in Ioi (0 : ℝ),
      ‖charFun μ t - charFun (TauCeti.Probability.semicircleReal 0 1) t‖ ^ 2 / t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ div_nonneg (sq_nonneg _) ht.le
  linarith

end PaperLib.MeasureTheory
