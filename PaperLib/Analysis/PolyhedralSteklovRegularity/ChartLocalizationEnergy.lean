/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalHardyInequality
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart Localization Stability in Fractional Sobolev Spaces `H^{1+r}`

In `PolyhedralSteklovRegularity.ChartLocalizationEnergy`, proves
`lipschitzChartLocalizeL_domainH1PlusSEnergy_le`: localizing `u ∈ H^{1+r}(Ω)` (`0 < r < 1`) on a
bounded Lipschitz domain `Ω ⊂ ℝ × E` into any Lipschitz boundary chart via
`W1p.lipschitzChartLocalizeL` preserves the fractional energy `PaperLib.domainH1PlusSEnergy` up to
a chart-dependent constant independent of `u`.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace PolyhedralSteklovRegularity.ChartLocalizationEnergy

open PaperLib TauCeti

section ChartLocalizationHelpers

private lemma norm_add_sq_le_two_mul {X : Type*} [SeminormedAddCommGroup X] (a b : X) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- A smooth compactly supported scalar function on a finite-dimensional real inner product space
admits a common finite bound and global Lipschitz constant for both `ψ` and `∇ ψ`. -/
private theorem exists_bound_and_lipschitz_of_contDiff_hasCompactSupport
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x, |ψ x| ≤ M) ∧
      (∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖) ∧
      (∀ x, ‖∇ ψ x‖ ≤ M) ∧
      (∀ x y, ‖∇ ψ x - ∇ ψ y‖ ≤ M * ‖x - y‖) := by
  have hcpt1 : HasCompactSupport (fderiv ℝ ψ) := hcpt.fderiv (𝕜 := ℝ)
  have hcpt2 : HasCompactSupport (fderiv ℝ (fderiv ℝ ψ)) := hcpt1.fderiv (𝕜 := ℝ)
  have hψ1_cd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by simp)
  have hψ1_cont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hψ2_cont : Continuous (fderiv ℝ (fderiv ℝ ψ)) := hψ1_cd.continuous_fderiv one_ne_zero
  obtain ⟨C₀, hC₀⟩ := hcpt.exists_bound_of_continuous hψ.continuous
  obtain ⟨C₁, hC₁⟩ := hcpt1.exists_bound_of_continuous hψ1_cont
  obtain ⟨C₂, hC₂⟩ := hcpt2.exists_bound_of_continuous hψ2_cont
  let M : ℝ := max 0 (max C₀ (max C₁ C₂))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hC₀M : C₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁M : C₁ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₂M : C₂ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨M, hM0, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [Real.norm_eq_abs] using (hC₀ x).trans hC₀M
  · intro x y
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hψ.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ (hC₁ z).trans hC₁M) (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using hlip
  · intro x
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact (hC₁ x).trans hC₁M
  · intro x y
    have hgrad_sub : ∇ ψ x - ∇ ψ y =
        (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ ψ x - fderiv ℝ ψ y) := by
      simp only [gradient, map_sub]
    rw [hgrad_sub, LinearIsometryEquiv.norm_map]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hψ1_cd.differentiable one_ne_zero).differentiableAt)
      (fun z _ ↦ (hC₂ z).trans hC₂M) (mem_univ y) (mem_univ x)

/-- Fractional `H^r` Slobodeckij bound for the leading localized gradient term
`1_Ω (ψ · g)` on a chart epigraph `V` where `ψ` vanishes on `V \ Ω`. -/
private theorem chart_localize_grad_term_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    {V Ω : Set X} (hV : MeasurableSet V) (hΩ : MeasurableSet Ω)
    {ψ : X → ℝ} (hψ_cont : Continuous ψ) {M₁ : ℝ}
    (hψ_bd : ∀ x, |ψ x| ≤ M₁) (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M₁ * ‖x - y‖)
    (hψ_zero : ∀ x ∈ V, x ∉ Ω → ψ x = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ (g : X → X), Measurable g →
      ∫⁻ x in V, (∫⁻ y in V, ENNReal.ofReal
          (‖Ω.indicator (fun z ↦ ψ z • g z) x - Ω.indicator (fun z ↦ ψ z • g z) y‖ ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume) ∂volume ≤
        ENNReal.ofReal (2 * M₁ ^ 2) *
          (∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal
            (‖g x - g y‖ ^ 2 /
              ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume) ∂volume) +
        ENNReal.ofReal (4 * C_lip) * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
  obtain ⟨C_lip, hC_lip, hker⟩ :=
    lintegral_lipschitz_kernel_le (V := X) (W := ℝ) (M := M₁) hr0 hr1
  have hker_ψ : ∀ x : X,
      ∫⁻ y, ENNReal.ofReal
        (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume ≤
        ENNReal.ofReal C_lip := fun x ↦ by
    simpa only [Real.norm_eq_abs] using hker ψ
      (fun z ↦ by simpa only [Real.norm_eq_abs] using hψ_bd z)
      (fun a b ↦ by simpa only [Real.norm_eq_abs] using hψ_lip a b) x
  refine ⟨C_lip, hC_lip, fun g hg ↦ ?_⟩
  let α : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  let F₁ : X → X := Ω.indicator (fun z ↦ ψ z • g z)
  let A : X × X → ℝ≥0∞ := (Ω ×ˢ Ω).indicator fun p ↦
    ENNReal.ofReal (2 * M₁ ^ 2) * ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)
  let B : X × X → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal 2 * Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) p.1 *
      ENNReal.ofReal (|ψ p.1 - ψ p.2| ^ 2 / ‖p.1 - p.2‖ ^ α)
  let C : X × X → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal 2 * Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) p.2 *
      ENNReal.ofReal (|ψ p.1 - ψ p.2| ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hA_meas : Measurable A := by
    have hnum : Measurable fun p : X × X ↦ ‖g p.1 - g p.2‖ ^ 2 :=
      ((hg.comp measurable_fst).sub (hg.comp measurable_snd)).norm.pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact (measurable_const.mul (hnum.div hden).ennreal_ofReal).indicator (hΩ.prod hΩ)
  have hB_meas : Measurable B := by
    have h1 : Measurable fun p : X × X ↦ Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) p.1 :=
      ((hg.norm.pow_const 2).ennreal_ofReal.indicator hΩ).comp measurable_fst
    have h2 : Measurable fun p : X × X ↦ |ψ p.1 - ψ p.2| ^ 2 :=
      (continuous_abs.measurable.comp
        ((hψ_cont.measurable.comp measurable_fst).sub
          (hψ_cont.measurable.comp measurable_snd))).pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact (measurable_const.mul h1).mul (h2.div hden).ennreal_ofReal
  have hC_meas : Measurable C := by
    have h1 : Measurable fun p : X × X ↦ Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) p.2 :=
      ((hg.norm.pow_const 2).ennreal_ofReal.indicator hΩ).comp measurable_snd
    have h2 : Measurable fun p : X × X ↦ |ψ p.1 - ψ p.2| ^ 2 :=
      (continuous_abs.measurable.comp
        ((hψ_cont.measurable.comp measurable_fst).sub
          (hψ_cont.measurable.comp measurable_snd))).pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact (measurable_const.mul h1).mul (h2.div hden).ennreal_ofReal
  have hpt : ∀ x ∈ V, ∀ y ∈ V,
      ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ≤
        A (x, y) + B (x, y) + C (x, y) := by
    intro x hxV y hyV
    have hden_nn : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hxΩ : x ∈ Ω
    · by_cases hyΩ : y ∈ Ω
      · have hdiff : F₁ x - F₁ y = ψ x • (g x - g y) + (ψ x - ψ y) • g y := by
          simp only [F₁, indicator_of_mem hxΩ, indicator_of_mem hyΩ, smul_sub, sub_smul]
          abel
        have hsq : ‖F₁ x - F₁ y‖ ^ 2 ≤
            2 * M₁ ^ 2 * ‖g x - g y‖ ^ 2 + 2 * ‖g y‖ ^ 2 * |ψ x - ψ y| ^ 2 := by
          have h1 := norm_add_sq_le_two_mul (ψ x • (g x - g y)) ((ψ x - ψ y) • g y)
          rw [← hdiff] at h1
          have h2 : ‖ψ x • (g x - g y)‖ ^ 2 ≤ M₁ ^ 2 * ‖g x - g y‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hψ_bd x) 2) (sq_nonneg _)
          have h3 : ‖(ψ x - ψ y) • g y‖ ^ 2 = ‖g y‖ ^ 2 * |ψ x - ψ y| ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
          linarith
        have hdiv : ‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α ≤
            (2 * M₁ ^ 2) * (‖g x - g y‖ ^ 2 / ‖x - y‖ ^ α) +
            (2 * ‖g y‖ ^ 2) * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α) := by
          calc ‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α
              ≤ (2 * M₁ ^ 2 * ‖g x - g y‖ ^ 2 +
                  2 * ‖g y‖ ^ 2 * |ψ x - ψ y| ^ 2) / ‖x - y‖ ^ α :=
                div_le_div_of_nonneg_right hsq hden_nn
            _ = _ := by ring
        calc ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α)
            ≤ ENNReal.ofReal ((2 * M₁ ^ 2) * (‖g x - g y‖ ^ 2 / ‖x - y‖ ^ α) +
                (2 * ‖g y‖ ^ 2) * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α)) :=
              ENNReal.ofReal_le_ofReal hdiv
          _ = A (x, y) + C (x, y) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity)]
              simp only [A, C, indicator_of_mem (mk_mem_prod hxΩ hyΩ), indicator_of_mem hyΩ]
              congr 1
              · rw [ENNReal.ofReal_mul (by positivity)]
              · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          _ ≤ A (x, y) + B (x, y) + C (x, y) := by
              rw [add_assoc, add_comm (B (x, y)), ← add_assoc]
              exact le_self_add
      · have hψy : ψ y = 0 := hψ_zero y hyV hyΩ
        have hdiff : F₁ x - F₁ y = (ψ x - ψ y) • g x := by
          simp only [F₁, indicator_of_mem hxΩ, indicator_of_notMem hyΩ, hψy, sub_zero]
        have hsq : ‖F₁ x - F₁ y‖ ^ 2 = ‖g x‖ ^ 2 * |ψ x - ψ y| ^ 2 := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
        have hdiv : ‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α ≤
            (2 * ‖g x‖ ^ 2) * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α) := by
          rw [hsq, mul_div_assoc]
          have hnn : 0 ≤ ‖g x‖ ^ 2 * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α) := by positivity
          linarith
        calc ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α)
            ≤ ENNReal.ofReal ((2 * ‖g x‖ ^ 2) * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α)) :=
              ENNReal.ofReal_le_ofReal hdiv
          _ = B (x, y) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
              simp only [B, indicator_of_mem hxΩ]
          _ ≤ A (x, y) + B (x, y) + C (x, y) :=
              le_trans le_add_self le_self_add
    · by_cases hyΩ : y ∈ Ω
      · have hψx : ψ x = 0 := hψ_zero x hxV hxΩ
        have hdiff : F₁ x - F₁ y = (ψ x - ψ y) • g y := by
          simp only [F₁, indicator_of_notMem hxΩ, indicator_of_mem hyΩ, hψx, zero_sub, neg_smul]
        have hsq : ‖F₁ x - F₁ y‖ ^ 2 = ‖g y‖ ^ 2 * |ψ x - ψ y| ^ 2 := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
        have hdiv : ‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α ≤
            (2 * ‖g y‖ ^ 2) * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α) := by
          rw [hsq, mul_div_assoc]
          have hnn : 0 ≤ ‖g y‖ ^ 2 * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α) := by positivity
          linarith
        calc ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α)
            ≤ ENNReal.ofReal ((2 * ‖g y‖ ^ 2) * (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α)) :=
              ENNReal.ofReal_le_ofReal hdiv
          _ = C (x, y) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
              simp only [C, indicator_of_mem hyΩ]
          _ ≤ A (x, y) + B (x, y) + C (x, y) := le_add_self
      · simp only [F₁, indicator_of_notMem hxΩ, indicator_of_notMem hyΩ, sub_self, norm_zero,
          zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero, zero_le]
  have hstep1 : ∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume ≤
      (∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume) +
      (∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume) +
      (∫⁻ x, (∫⁻ y, C (x, y) ∂volume) ∂volume) := by
    calc ∫⁻ x in V, (∫⁻ y in V,
          ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume
        ≤ ∫⁻ x in V, (∫⁻ y in V, (A (x, y) + B (x, y) + C (x, y)) ∂volume) ∂volume :=
          setLIntegral_mono' hV fun x hx ↦ setLIntegral_mono' hV fun y hy ↦ hpt x hx y hy
      _ ≤ ∫⁻ x, (∫⁻ y, (A (x, y) + B (x, y) + C (x, y)) ∂volume) ∂volume :=
          (setLIntegral_le_lintegral _ _).trans <|
            lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
      _ = (∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume) +
          (∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume) +
          (∫⁻ x, (∫⁻ y, C (x, y) ∂volume) ∂volume) := by
          have hinner : ∀ x, ∫⁻ y, (A (x, y) + B (x, y) + C (x, y)) ∂volume =
              (∫⁻ y, A (x, y) ∂volume) + (∫⁻ y, B (x, y) ∂volume) +
                (∫⁻ y, C (x, y) ∂volume) := fun x ↦ by
            have mA : Measurable fun y ↦ A (x, y) :=
              hA_meas.comp (measurable_const.prodMk measurable_id)
            have mB : Measurable fun y ↦ B (x, y) :=
              hB_meas.comp (measurable_const.prodMk measurable_id)
            have mAB : Measurable fun y ↦ A (x, y) + B (x, y) := mA.add mB
            rw [lintegral_add_left mAB, lintegral_add_left mA]
          simp_rw [hinner]
          have mIA : Measurable fun x ↦ ∫⁻ y, A (x, y) ∂volume := hA_meas.lintegral_prod_right'
          have mIB : Measurable fun x ↦ ∫⁻ y, B (x, y) ∂volume := hB_meas.lintegral_prod_right'
          have mIAB : Measurable fun x ↦
              (∫⁻ y, A (x, y) ∂volume) + (∫⁻ y, B (x, y) ∂volume) := mIA.add mIB
          rw [lintegral_add_left mIAB, lintegral_add_left mIA]
  have hIA : ∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume =
      ENNReal.ofReal (2 * M₁ ^ 2) *
        ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (‖g x - g y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume := by
    have heq : ∀ x, ∫⁻ y, A (x, y) ∂volume =
        Ω.indicator (fun x' ↦ ENNReal.ofReal (2 * M₁ ^ 2) *
          ∫⁻ y in Ω, ENNReal.ofReal (‖g x' - g y‖ ^ 2 / ‖x' - y‖ ^ α) ∂volume) x := fun x ↦ by
      by_cases hxΩ : x ∈ Ω
      · rw [indicator_of_mem hxΩ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator hΩ]
        refine lintegral_congr fun y ↦ ?_
        by_cases hyΩ : y ∈ Ω
        · simp [A, indicator_of_mem (mk_mem_prod hxΩ hyΩ), indicator_of_mem hyΩ]
        · simp [A, indicator_of_notMem (show (x, y) ∉ Ω ×ˢ Ω from fun h ↦ hyΩ h.2),
            indicator_of_notMem hyΩ]
      · rw [indicator_of_notMem hxΩ]
        have hzero : ∀ y, A (x, y) = 0 := fun y ↦
          indicator_of_notMem (show (x, y) ∉ Ω ×ˢ Ω from fun h ↦ hxΩ h.1) _
        simp [hzero]
    simp_rw [heq]
    rw [lintegral_indicator hΩ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hIB : ∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume ≤
      ENNReal.ofReal (2 * C_lip) * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
    calc ∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume
        = ∫⁻ x, ENNReal.ofReal 2 * Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) x *
            (∫⁻ y, ENNReal.ofReal (|ψ x - ψ y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          have hfin :
              ENNReal.ofReal 2 * Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) x ≠ ⊤ := by
            by_cases hx : x ∈ Ω <;> simp [hx, ENNReal.mul_ne_top]
          dsimp only [B]
          exact lintegral_const_mul' _ _ hfin
      _ ≤ ∫⁻ x, ENNReal.ofReal 2 * Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) x *
            ENNReal.ofReal C_lip ∂volume :=
          lintegral_mono fun x ↦ mul_le_mul_right (hker_ψ x) _
      _ = ENNReal.ofReal (2 * C_lip) * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
          have hrew : ∀ x, ENNReal.ofReal 2 *
              Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) x * ENNReal.ofReal C_lip =
              ENNReal.ofReal (2 * C_lip) *
                Ω.indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) x := fun x ↦ by
            rw [ENNReal.ofReal_mul (by norm_num)]
            ring
          simp_rw [hrew]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hΩ]
  have hIC : ∫⁻ x, (∫⁻ y, C (x, y) ∂volume) ∂volume ≤
      ENNReal.ofReal (2 * C_lip) * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
    rw [lintegral_lintegral_swap hC_meas.aemeasurable]
    have hsym : ∀ y x, C (x, y) = B (y, x) := fun y x ↦ by
      simp only [C, B, abs_sub_comm (ψ x) (ψ y), norm_sub_rev x y]
    simp_rw [hsym]
    exact hIB
  calc ∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume
      ≤ (∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume) +
        (∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume) +
        (∫⁻ x, (∫⁻ y, C (x, y) ∂volume) ∂volume) := hstep1
    _ ≤ ENNReal.ofReal (2 * M₁ ^ 2) *
          (∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (‖g x - g y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume) +
        ENNReal.ofReal (2 * C_lip) * (∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume) +
        ENNReal.ofReal (2 * C_lip) * (∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume) := by
        rw [hIA]
        exact add_le_add (add_le_add le_rfl hIB) hIC
    _ = ENNReal.ofReal (2 * M₁ ^ 2) *
          (∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (‖g x - g y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume) +
        ENNReal.ofReal (4 * C_lip) * ∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
        rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 * C_lip + 2 * C_lip : ℝ) = 4 * C_lip by ring]

/-- Fractional `H^r` Slobodeckij bound for the lower-order localized gradient term `f · Φ` on `V`
where `Φ` is bounded and globally Lipschitz (applied to `Φ = ∇ ψ` and `f = W1p.value (T_ext u)`). -/
private theorem chart_localize_val_term_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    {V : Set X} {Φ : X → X} (hΦ_cont : Continuous Φ) {M₁ : ℝ}
    (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M₁) (hΦ_lip : ∀ x y, ‖Φ x - Φ y‖ ≤ M₁ * ‖x - y‖)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ (f : X → ℝ), Measurable f →
      ∫⁻ x in V, (∫⁻ y in V, ENNReal.ofReal
          (‖f x • Φ x - f y • Φ y‖ ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume) ∂volume ≤
        ENNReal.ofReal (2 * M₁ ^ 2) *
          (∫⁻ x, (∫⁻ y, ENNReal.ofReal
            (|f x - f y| ^ 2 /
              ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume) ∂volume) +
        ENNReal.ofReal (2 * C_lip) * ∫⁻ y, ENNReal.ofReal (|f y| ^ 2) ∂volume := by
  obtain ⟨C_lip, hC_lip, hker⟩ :=
    lintegral_lipschitz_kernel_le (V := X) (W := X) (M := M₁) hr0 hr1
  have hker_Φ : ∀ y : X,
      ∫⁻ x, ENNReal.ofReal
        (‖Φ x - Φ y‖ ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume ≤
        ENNReal.ofReal C_lip := fun y ↦ by
    have h1 := hker Φ hΦ_bd hΦ_lip y
    refine (lintegral_congr fun x ↦ ?_).trans_le h1
    rw [norm_sub_rev (Φ x) (Φ y), norm_sub_rev x y]
  refine ⟨C_lip, hC_lip, fun f hf ↦ ?_⟩
  let α : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  let A : X × X → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (2 * M₁ ^ 2) * ENNReal.ofReal (|f p.1 - f p.2| ^ 2 / ‖p.1 - p.2‖ ^ α)
  let B : X × X → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal 2 * ENNReal.ofReal (|f p.2| ^ 2) *
      ENNReal.ofReal (‖Φ p.1 - Φ p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hA_meas : Measurable A := by
    have hnum : Measurable fun p : X × X ↦ |f p.1 - f p.2| ^ 2 :=
      (continuous_abs.measurable.comp
        ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact measurable_const.mul (hnum.div hden).ennreal_ofReal
  have hB_meas : Measurable B := by
    have h1 : Measurable fun p : X × X ↦ ENNReal.ofReal (|f p.2| ^ 2) :=
      ((continuous_abs.measurable.comp (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
    have h2 : Measurable fun p : X × X ↦ ‖Φ p.1 - Φ p.2‖ ^ 2 :=
      ((hΦ_cont.measurable.comp measurable_fst).sub
        (hΦ_cont.measurable.comp measurable_snd)).norm.pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact (measurable_const.mul h1).mul (h2.div hden).ennreal_ofReal
  have hpt : ∀ x y : X,
      ENNReal.ofReal (‖f x • Φ x - f y • Φ y‖ ^ 2 / ‖x - y‖ ^ α) ≤ A (x, y) + B (x, y) := by
    intro x y
    have hdiff : f x • Φ x - f y • Φ y = (f x - f y) • Φ x + f y • (Φ x - Φ y) := by
      rw [sub_smul, smul_sub]
      abel
    have hsq : ‖f x • Φ x - f y • Φ y‖ ^ 2 ≤
        2 * M₁ ^ 2 * |f x - f y| ^ 2 + 2 * |f y| ^ 2 * ‖Φ x - Φ y‖ ^ 2 := by
      have h1 := norm_add_sq_le_two_mul ((f x - f y) • Φ x) (f y • (Φ x - Φ y))
      rw [← hdiff] at h1
      have h2 : ‖(f x - f y) • Φ x‖ ^ 2 ≤ M₁ ^ 2 * |f x - f y| ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd x) 2) (sq_nonneg _)
      have h3 : ‖f y • (Φ x - Φ y)‖ ^ 2 = |f y| ^ 2 * ‖Φ x - Φ y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
      linarith
    have hdiv : ‖f x • Φ x - f y • Φ y‖ ^ 2 / ‖x - y‖ ^ α ≤
        (2 * M₁ ^ 2) * (|f x - f y| ^ 2 / ‖x - y‖ ^ α) +
        (2 * |f y| ^ 2) * (‖Φ x - Φ y‖ ^ 2 / ‖x - y‖ ^ α) := by
      calc ‖f x • Φ x - f y • Φ y‖ ^ 2 / ‖x - y‖ ^ α
          ≤ (2 * M₁ ^ 2 * |f x - f y| ^ 2 + 2 * |f y| ^ 2 * ‖Φ x - Φ y‖ ^ 2) / ‖x - y‖ ^ α :=
            div_le_div_of_nonneg_right hsq (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by ring
    calc ENNReal.ofReal (‖f x • Φ x - f y • Φ y‖ ^ 2 / ‖x - y‖ ^ α)
        ≤ ENNReal.ofReal ((2 * M₁ ^ 2) * (|f x - f y| ^ 2 / ‖x - y‖ ^ α) +
            (2 * |f y| ^ 2) * (‖Φ x - Φ y‖ ^ 2 / ‖x - y‖ ^ α)) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = A (x, y) + B (x, y) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          · rw [ENNReal.ofReal_mul (by positivity)]
          · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
  have hstep1 : ∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖f x • Φ x - f y • Φ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume ≤
      (∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume) + (∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume) := by
    calc ∫⁻ x in V, (∫⁻ y in V,
          ENNReal.ofReal (‖f x • Φ x - f y • Φ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume
        ≤ ∫⁻ x, (∫⁻ y, (A (x, y) + B (x, y)) ∂volume) ∂volume :=
          (setLIntegral_le_lintegral _ _).trans <| lintegral_mono fun x ↦
            (setLIntegral_le_lintegral _ _).trans <| lintegral_mono fun y ↦ hpt x y
      _ = (∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume) +
          (∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume) := by
          have hinner : ∀ x, ∫⁻ y, (A (x, y) + B (x, y)) ∂volume =
              (∫⁻ y, A (x, y) ∂volume) + (∫⁻ y, B (x, y) ∂volume) := fun x ↦
            lintegral_add_left (hA_meas.comp (measurable_const.prodMk measurable_id)) _
          simp_rw [hinner]
          exact lintegral_add_left hA_meas.lintegral_prod_right' _
  have hIA : ∫⁻ x, (∫⁻ y, A (x, y) ∂volume) ∂volume =
      ENNReal.ofReal (2 * M₁ ^ 2) *
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (|f x - f y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume := by
    simp_rw [A, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hIB : ∫⁻ x, (∫⁻ y, B (x, y) ∂volume) ∂volume ≤
      ENNReal.ofReal (2 * C_lip) * ∫⁻ y, ENNReal.ofReal (|f y| ^ 2) ∂volume := by
    rw [lintegral_lintegral_swap hB_meas.aemeasurable]
    calc ∫⁻ y, (∫⁻ x, B (x, y) ∂volume) ∂volume
        = ∫⁻ y, ENNReal.ofReal 2 * ENNReal.ofReal (|f y| ^ 2) *
            (∫⁻ x, ENNReal.ofReal (‖Φ x - Φ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          dsimp only [B]
          exact lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ∫⁻ y, ENNReal.ofReal 2 * ENNReal.ofReal (|f y| ^ 2) * ENNReal.ofReal C_lip ∂volume :=
          lintegral_mono fun y ↦ mul_le_mul_right (hker_Φ y) _
      _ = ENNReal.ofReal (2 * C_lip) * ∫⁻ y, ENNReal.ofReal (|f y| ^ 2) ∂volume := by
          have hrew : ∀ y, ENNReal.ofReal 2 * ENNReal.ofReal (|f y| ^ 2) * ENNReal.ofReal C_lip =
              ENNReal.ofReal (2 * C_lip) * ENNReal.ofReal (|f y| ^ 2) := fun y ↦ by
            rw [ENNReal.ofReal_mul (by norm_num)]
            ring
          simp_rw [hrew]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hIA] at hstep1
  exact hstep1.trans (add_le_add le_rfl hIB)

end ChartLocalizationHelpers

section ChartLocalizationMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance instNontrivialWithLpProd : Nontrivial (WithLp 2 (ℝ × E)) :=
  ⟨⟨WithLp.toLp 2 (1, 0), 0, fun h0 ↦ by
    have h1 := congrArg (fun x : WithLp 2 (ℝ × E) ↦ x.fst) h0
    simp at h1⟩⟩

/-- Pointwise `‖(F₁ + F₂)(x) - (F₁ + F₂)(y)‖² ≤ 2 ‖F₁ x - F₁ y‖² + 2 ‖F₂ x - F₂ y‖²` integrated
over `V × V` with weight `‖x - y‖^{-α}`. -/
private theorem slobodeckij_add_le_two_mul
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ] {V : Set X} {α : ℝ}
    {F₁ F₂ : X → X} (hF₁ : Measurable F₁) :
    ∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ ≤
      ENNReal.ofReal 2 * (∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) +
      ENNReal.ofReal 2 * (∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) := by
  have hK1_meas : Measurable fun p : X × X ↦
      ENNReal.ofReal 2 * ENNReal.ofReal (‖F₁ p.1 - F₁ p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α) := by
    have hnum : Measurable fun p : X × X ↦ ‖F₁ p.1 - F₁ p.2‖ ^ 2 :=
      ((hF₁.comp measurable_fst).sub (hF₁.comp measurable_snd)).norm.pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact measurable_const.mul (hnum.div hden).ennreal_ofReal
  have hpt : ∀ x y : X,
      ENNReal.ofReal (‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 / ‖x - y‖ ^ α) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) +
        ENNReal.ofReal 2 * ENNReal.ofReal (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α) := fun x y ↦ by
    have hrearr : (F₁ x + F₂ x) - (F₁ y + F₂ y) = (F₁ x - F₁ y) + (F₂ x - F₂ y) := by abel
    have hsq : ‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 ≤
        2 * ‖F₁ x - F₁ y‖ ^ 2 + 2 * ‖F₂ x - F₂ y‖ ^ 2 := by
      rw [hrearr]
      exact norm_add_sq_le_two_mul _ _
    have hdiv : ‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 / ‖x - y‖ ^ α ≤
        2 * (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) + 2 * (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α) := by
      calc ‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 / ‖x - y‖ ^ α
          ≤ (2 * ‖F₁ x - F₁ y‖ ^ 2 + 2 * ‖F₂ x - F₂ y‖ ^ 2) / ‖x - y‖ ^ α :=
            div_le_div_of_nonneg_right hsq (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by ring
    calc ENNReal.ofReal (‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 / ‖x - y‖ ^ α)
        ≤ ENNReal.ofReal (2 * (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) +
            2 * (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α)) := ENNReal.ofReal_le_ofReal hdiv
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  calc ∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖(F₁ x + F₂ x) - (F₁ y + F₂ y)‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ
      ≤ ∫⁻ x in V, (∫⁻ y in V,
          (ENNReal.ofReal 2 * ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) +
            ENNReal.ofReal 2 * ENNReal.ofReal (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α))
          ∂μ) ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ENNReal.ofReal 2 * (∫⁻ x in V, (∫⁻ y in V,
          ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) +
        ENNReal.ofReal 2 * (∫⁻ x in V, (∫⁻ y in V,
          ENNReal.ofReal (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) := by
        have hinner : ∀ x, ∫⁻ y in V,
              (ENNReal.ofReal 2 * ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) +
                ENNReal.ofReal 2 * ENNReal.ofReal (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α)) ∂μ =
            (∫⁻ y in V,
              ENNReal.ofReal 2 * ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) +
            (∫⁻ y in V,
              ENNReal.ofReal 2 * ENNReal.ofReal (‖F₂ x - F₂ y‖ ^ 2 / ‖x - y‖ ^ α) ∂μ) :=
          fun x ↦ lintegral_add_left (hK1_meas.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hinner]
        rw [lintegral_add_left (hK1_meas.lintegral_prod_right' (ν := μ.restrict V))]
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Rigid-motion transport of the gradient Slobodeckij seminorm of `W1p.lipschitzChartLocalizeL`
from the normal epigraph back to the chart epigraph in ambient coordinates. -/
private theorem lipschitzChartLocalizeL_slobodeckij_transport
    {Ω : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (u : W1p volume Ω 2)
    {g₀ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {f₀ : WithLp 2 (ℝ × E) → ℝ}
    (hg₀_ae : (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume.restrict (Ω : Set _)]
      g₀)
    (hf₀_Ω : (W1p.value u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f₀)
    (hgradψ_zero : ∀ x ∈ (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
      x ∉ (Ω : Set (WithLp 2 (ℝ × E))) → ∇ ψ x = 0)
    (α : ℝ) :
    ∫⁻ z₁ in (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        (∫⁻ z₂ in (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal (‖W1p.gradient (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u) z₁ -
            W1p.gradient (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u) z₂‖ ^ 2 /
            ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume =
      ∫⁻ x in (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
        (∫⁻ y in (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal
            (‖((Ω : Set (WithLp 2 (ℝ × E))).indicator (fun z ↦ ψ z • g₀ z) x + f₀ x • ∇ ψ x) -
              ((Ω : Set (WithLp 2 (ℝ × E))).indicator (fun z ↦ ψ z • g₀ z) y + f₀ y • ∇ ψ y)‖ ^ 2 /
              ‖x - y‖ ^ α) ∂volume) ∂volume := by
  let X := WithLp 2 (ℝ × E)
  let G : Opens X := normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩
  let V : Opens X := chartEpigraph e h.lipschitzWith.continuous
  have hcoord : (G : Set X) = e.symm ⁻¹' (V : Set X) :=
    coe_normalEpigraph_eq_preimage e h.lipschitzWith.continuous
  let loc := W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u
  let hsub : (V : Set X) ∩ tsupport ψ ⊆ (Ω ⊓ V : Opens X) :=
    fun _ hx ↦ ⟨chartEpigraph_inter_tsupport_subset h hs hx, hx.1⟩
  let v := W1p.localizeL (inf_le_right : Ω ⊓ V ≤ V) ψ hψ hM
    (fun x hx ↦ hψM x hx.1) (fun x hx ↦ hgM x hx.1) hsub
    (W1p.restrictL (p := 2) inf_le_left u)
  have hloc_eq : loc = W1p.compAffineIsometryEquivL e.symm hcoord v :=
    W1p.lipschitzChartLocalizeL_apply h hψ hM hψM hgM hs u
  let F₁ : X → X := (Ω : Set X).indicator (fun z ↦ ψ z • g₀ z)
  let F₂ : X → X := fun z ↦ f₀ z • ∇ ψ z
  have hgv_ae : W1p.gradient v =ᵐ[volume.restrict (V : Set X)] fun z ↦ F₁ z + F₂ z := by
    have hgl := W1p.gradient_localizeL_ae (μ := volume) (inf_le_right : Ω ⊓ V ≤ V) hψ hM
      (fun x hx ↦ hψM x hx.1) (fun x hx ↦ hgM x hx.1) hsub
      (W1p.restrictL (p := 2) inf_le_left u)
    have hgr := (ae_restrict_iff' (Ω ⊓ V).isOpen.measurableSet).1
      (W1p.gradient_restrictL_ae (p := 2) (inf_le_left : Ω ⊓ V ≤ Ω) u)
    have hvr := (ae_restrict_iff' (Ω ⊓ V).isOpen.measurableSet).1
      (W1p.value_restrictL_ae (p := 2) (inf_le_left : Ω ⊓ V ≤ Ω) u)
    have hg₀' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hg₀_ae
    have hf₀' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hf₀_Ω
    filter_upwards [hgl, ae_restrict_of_ae hgr, ae_restrict_of_ae hvr, ae_restrict_of_ae hg₀',
      ae_restrict_of_ae hf₀', ae_restrict_mem V.isOpen.measurableSet]
      with x hx1 hxgr hxvr hxg₀ hxf₀ hxV
    rw [hx1]
    by_cases hxΩ : x ∈ (Ω : Set X)
    · have hxOV : x ∈ (Ω ⊓ V : Opens X) := ⟨hxΩ, hxV⟩
      rw [indicator_of_mem hxOV]
      simp only [F₁, F₂, indicator_of_mem hxΩ, hxgr hxOV, hxvr hxOV, hxg₀ hxΩ, hxf₀ hxΩ]
    · have hxOV : x ∉ (Ω ⊓ V : Opens X) := fun hmem ↦ hxΩ hmem.1
      rw [indicator_of_notMem hxOV]
      simp only [F₁, F₂, indicator_of_notMem hxΩ, hgradψ_zero x hxV hxΩ, smul_zero, add_zero]
  have hgloc := W1p.gradient_compAffineIsometryEquivL_ae e.symm hcoord v
  rw [← hloc_eq] at hgloc
  have h1 : ∫⁻ z₁ in (G : Set X), (∫⁻ z₂ in (G : Set X),
        ENNReal.ofReal (‖W1p.gradient loc z₁ - W1p.gradient loc z₂‖ ^ 2 /
          ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume =
      ∫⁻ z₁ in (G : Set X), (∫⁻ z₂ in (G : Set X),
        ENNReal.ofReal (‖W1p.gradient v (e.symm z₁) - W1p.gradient v (e.symm z₂)‖ ^ 2 /
          ‖e.symm z₁ - e.symm z₂‖ ^ α) ∂volume) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgloc] with z₁ hz₁
    refine lintegral_congr_ae ?_
    filter_upwards [hgloc] with z₂ hz₂
    rw [hz₁, hz₂, ← map_sub, LinearIsometryEquiv.norm_map]
    have hdist : ‖z₁ - z₂‖ = ‖e.symm z₁ - e.symm z₂‖ := by
      simpa only [dist_eq_norm] using (e.symm.isometry.dist_eq z₁ z₂).symm
    rw [hdist]
  rw [h1]
  have hme : MeasurableEmbedding e.symm :=
    e.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hmpV : MeasurePreserving e.symm (volume.restrict (G : Set X))
      (volume.restrict (V : Set X)) := by
    rw [hcoord]
    exact e.symm.measurePreserving.restrict_preimage V.isOpen.measurableSet
  have h2 : ∫⁻ z₁ in (G : Set X), (∫⁻ z₂ in (G : Set X),
        ENNReal.ofReal (‖W1p.gradient v (e.symm z₁) - W1p.gradient v (e.symm z₂)‖ ^ 2 /
          ‖e.symm z₁ - e.symm z₂‖ ^ α) ∂volume) ∂volume =
      ∫⁻ x in (V : Set X), (∫⁻ y in (V : Set X),
        ENNReal.ofReal (‖W1p.gradient v x - W1p.gradient v y‖ ^ 2 /
          ‖x - y‖ ^ α) ∂volume) ∂volume := by
    have hinner : ∀ z₁ : X, ∫⁻ z₂ in (G : Set X),
          ENNReal.ofReal (‖W1p.gradient v (e.symm z₁) - W1p.gradient v (e.symm z₂)‖ ^ 2 /
            ‖e.symm z₁ - e.symm z₂‖ ^ α) ∂volume =
        ∫⁻ y in (V : Set X),
          ENNReal.ofReal (‖W1p.gradient v (e.symm z₁) - W1p.gradient v y‖ ^ 2 /
            ‖e.symm z₁ - y‖ ^ α) ∂volume := fun z₁ ↦
      hmpV.lintegral_comp_emb hme
        (fun y ↦ ENNReal.ofReal (‖W1p.gradient v (e.symm z₁) - W1p.gradient v y‖ ^ 2 /
          ‖e.symm z₁ - y‖ ^ α))
    simp_rw [hinner]
    exact hmpV.lintegral_comp_emb hme
      (fun x ↦ ∫⁻ y in (V : Set X),
        ENNReal.ofReal (‖W1p.gradient v x - W1p.gradient v y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume)
  rw [h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hgv_ae] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hgv_ae] with y hy
  rw [hx, hy]

/-- Combined `H^r` Slobodeckij bound for the lower-order localization term `f₀ · Φ`, where `f₀`
extends `W1p.value u` from `Ω` to the whole space via a bounded extension operator `T_ext`. -/
private theorem extension_val_slobodeckij_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    {Ω : Opens X}
    (T_ext : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens X) 2)
    (hT_ext : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp T_ext = ContinuousLinearMap.id ℝ _)
    {V : Set X} {Φ : X → X} (hΦ_cont : Continuous Φ) {M₁ : ℝ}
    (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M₁) (hΦ_lip : ∀ x y, ‖Φ x - Φ y‖ ≤ M₁ * ‖x - y‖)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u : W1p volume Ω 2,
      ∃ f₀ : X → ℝ,
        (W1p.value u : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f₀ ∧
        ENNReal.ofReal 2 * (∫⁻ x in V, (∫⁻ y in V,
          ENNReal.ofReal (‖f₀ x • Φ x - f₀ y • Φ y‖ ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume) ∂volume) ≤
          ENNReal.ofReal C₂ * ENNReal.ofReal (‖u‖ ^ 2) := by
  obtain ⟨C_emb, hC_emb, hEmb⟩ := wholeSpace_slobodeckij_le_h1 (X := X) hr0 hr1
  obtain ⟨C_lip2, hC_lip2, hTerm2⟩ := chart_localize_val_term_le (V := V)
    hΦ_cont hΦ_bd hΦ_lip hr0 hr1
  let K_ext : ℝ := ‖T_ext‖
  let C₂ : ℝ := 4 * (M₁ ^ 2 * C_emb + C_lip2) * K_ext ^ 2
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sq_nonneg _) hC_emb) hC_lip2))
      (sq_nonneg _)
  refine ⟨C₂, hC₂_nn, fun u ↦ ?_⟩
  let U : W1p volume (⊤ : Opens X) 2 := T_ext u
  have hU_restrict : W1p.restrictL (le_top : Ω ≤ ⊤) U = u := by
    have h1 := DFunLike.congr_fun hT_ext u
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
  have hU_val_ae : W1p.value U =ᵐ[volume.restrict (Ω : Set X)] W1p.value u := by
    simpa only [hU_restrict] using (W1p.value_restrictL_ae (p := 2) (le_top : Ω ≤ ⊤) U).symm
  have hfU_aem : AEMeasurable (W1p.value U : X → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.aestronglyMeasurable (W1p.value U)).aemeasurable
  let f₀ : X → ℝ := hfU_aem.mk (W1p.value U)
  have hf₀_meas : Measurable f₀ := hfU_aem.measurable_mk
  have hf₀_ae : (W1p.value U : X → ℝ) =ᵐ[volume] f₀ := hfU_aem.ae_eq_mk
  refine ⟨f₀, hU_val_ae.symm.trans (ae_restrict_of_ae hf₀_ae), ?_⟩
  let α : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  have hU_norm : ‖U‖ ^ 2 ≤ K_ext ^ 2 * ‖u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (T_ext.le_opNorm u) 2).trans_eq (mul_pow _ _ _)
  have hf₀_L2 :
      ∫⁻ y, ENNReal.ofReal (|f₀ y| ^ 2) ∂volume ≤ ENNReal.ofReal (K_ext ^ 2 * ‖u‖ ^ 2) := by
    have h1 : ∫⁻ y, ENNReal.ofReal (|f₀ y| ^ 2) ∂volume = ENNReal.ofReal (‖W1p.value U‖ ^ 2) := by
      have htop_eq :
          ∫⁻ y in ((⊤ : Opens X) : Set X), ENNReal.ofReal (‖W1p.value U y‖ ^ 2) ∂volume =
            ∫⁻ y, ENNReal.ofReal (‖W1p.value U y‖ ^ 2) ∂volume :=
        congrArg (fun ν : Measure X ↦ ∫⁻ y, ENNReal.ofReal (‖W1p.value U y‖ ^ 2) ∂ν)
          (by simp : (volume : Measure X).restrict ((⊤ : Opens X) : Set X) = volume)
      rw [← lintegral_ofReal_norm_sq_lp_eq (W1p.value U), htop_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [hf₀_ae] with y hy
      rw [hy, Real.norm_eq_abs]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le U) 2).trans hU_norm)
  have hf₀_slob : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (|f₀ x - f₀ y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume ≤
      ENNReal.ofReal (C_emb * K_ext ^ 2 * ‖u‖ ^ 2) := by
    have heq : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (|f₀ x - f₀ y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal
          (|W1p.value U x - W1p.value U y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf₀_ae] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hf₀_ae] with y hy
      rw [hx, hy]
    rw [heq]
    exact (hEmb U).trans (ENNReal.ofReal_le_ofReal
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU_norm hC_emb))
  have h1 := mul_le_mul_right (hTerm2 f₀ hf₀_meas) (ENNReal.ofReal 2)
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)] at h1
  refine h1.trans ?_
  calc ENNReal.ofReal (2 * (2 * M₁ ^ 2)) *
          (∫⁻ x, (∫⁻ y, ENNReal.ofReal (|f₀ x - f₀ y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume) +
        ENNReal.ofReal (2 * (2 * C_lip2)) * (∫⁻ y, ENNReal.ofReal (|f₀ y| ^ 2) ∂volume)
      ≤ ENNReal.ofReal (2 * (2 * M₁ ^ 2)) * ENNReal.ofReal (C_emb * K_ext ^ 2 * ‖u‖ ^ 2) +
        ENNReal.ofReal (2 * (2 * C_lip2)) * ENNReal.ofReal (K_ext ^ 2 * ‖u‖ ^ 2) :=
        add_le_add (mul_le_mul_right hf₀_slob _) (mul_le_mul_right hf₀_L2 _)
    _ = ENNReal.ofReal C₂ * ENNReal.ofReal (‖u‖ ^ 2) := by
        have ha : 0 ≤ 2 * (2 * M₁ ^ 2) :=
          mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
        have hb1 : 0 ≤ 2 * (2 * C_lip2) :=
          mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hC_lip2)
        have hc1 : 0 ≤ 2 * (2 * M₁ ^ 2) * (C_emb * K_ext ^ 2 * ‖u‖ ^ 2) :=
          mul_nonneg ha (mul_nonneg (mul_nonneg hC_emb (sq_nonneg _)) (sq_nonneg _))
        have hc2 : 0 ≤ 2 * (2 * C_lip2) * (K_ext ^ 2 * ‖u‖ ^ 2) :=
          mul_nonneg hb1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb1,
          ← ENNReal.ofReal_add hc1 hc2, ← ENNReal.ofReal_mul hC₂_nn]
        congr 1
        dsimp only [C₂]
        ring


/-- Pure `ℝ≥0∞` recombination of the localized `H^1` norm bound and the split Slobodeckij bound
into a single `max`-constant bound on `domainH1PlusSEnergy`. -/
private lemma ennreal_localize_combine
    {a b s_loc s_u : ℝ≥0∞} {c₀ c₁ c₂ c_slob : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ha : a ≤ ENNReal.ofReal c₀ * b)
    (hs : s_loc ≤
      (ENNReal.ofReal c_slob * s_u + ENNReal.ofReal c₁ * b) + ENNReal.ofReal c₂ * b) :
    a + s_loc ≤ ENNReal.ofReal (max (c₀ + c₁ + c₂) c_slob) * (b + s_u) := by
  have hsum :
      ENNReal.ofReal c₀ * b +
        ((ENNReal.ofReal c_slob * s_u + ENNReal.ofReal c₁ * b) + ENNReal.ofReal c₂ * b) =
      ENNReal.ofReal (c₀ + c₁ + c₂) * b + ENNReal.ofReal c_slob * s_u := by
    rw [ENNReal.ofReal_add (add_nonneg hc₀ hc₁) hc₂, ENNReal.ofReal_add hc₀ hc₁,
      add_mul, add_mul, add_comm (ENNReal.ofReal c_slob * s_u),
      add_assoc (ENNReal.ofReal c₁ * b), add_comm (ENNReal.ofReal c_slob * s_u),
      ← add_assoc (ENNReal.ofReal c₁ * b), ← add_assoc (ENNReal.ofReal c₀ * b),
      ← add_assoc (ENNReal.ofReal c₀ * b)]
  calc a + s_loc
      ≤ ENNReal.ofReal c₀ * b +
          ((ENNReal.ofReal c_slob * s_u + ENNReal.ofReal c₁ * b) + ENNReal.ofReal c₂ * b) :=
        add_le_add ha hs
    _ = ENNReal.ofReal (c₀ + c₁ + c₂) * b + ENNReal.ofReal c_slob * s_u := hsum
    _ ≤ ENNReal.ofReal (max (c₀ + c₁ + c₂) c_slob) * b +
          ENNReal.ofReal (max (c₀ + c₁ + c₂) c_slob) * s_u :=
        add_le_add
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    _ = ENNReal.ofReal (max (c₀ + c₁ + c₂) c_slob) * (b + s_u) := (mul_add _ _ _).symm

/-- Per-function assembly of the localized `H^{1+r}` energy bound from the chart-level
gradient-cutoff bound `hTerm1` and extension value bound `hVal`. -/
private theorem lipschitzChartLocalizeL_domainH1PlusSEnergy_step
    {Ω : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {r M₁ C_lip1 C₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC_lip1 : 0 ≤ C_lip1) (hC₂_nn : 0 ≤ C₂)
    (hgradψ_zero : ∀ x ∈ (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
      x ∉ (Ω : Set (WithLp 2 (ℝ × E))) → ∇ ψ x = 0)
    (hTerm1 : ∀ (g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)), Measurable g →
      ∫⁻ x in (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
        (∫⁻ y in (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal
            (‖(Ω : Set (WithLp 2 (ℝ × E))).indicator (fun z ↦ ψ z • g z) x -
              (Ω : Set (WithLp 2 (ℝ × E))).indicator (fun z ↦ ψ z • g z) y‖ ^ 2 /
              ‖x - y‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume) ∂volume ≤
        ENNReal.ofReal (2 * M₁ ^ 2) *
          (∫⁻ x in (Ω : Set (WithLp 2 (ℝ × E))),
            (∫⁻ y in (Ω : Set (WithLp 2 (ℝ × E))), ENNReal.ofReal
              (‖g x - g y‖ ^ 2 /
                ‖x - y‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume) ∂volume) +
        ENNReal.ofReal (4 * C_lip1) *
          ∫⁻ x in (Ω : Set (WithLp 2 (ℝ × E))), ENNReal.ofReal (‖g x‖ ^ 2) ∂volume)
    (hVal : ∀ u : W1p volume Ω 2,
      ∃ f₀ : WithLp 2 (ℝ × E) → ℝ,
        (W1p.value u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f₀ ∧
        ENNReal.ofReal 2 *
          (∫⁻ x in (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
            (∫⁻ y in (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))),
              ENNReal.ofReal (‖f₀ x • ∇ ψ x - f₀ y • ∇ ψ y‖ ^ 2 /
                ‖x - y‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume) ∂volume) ≤
          ENNReal.ofReal C₂ * ENNReal.ofReal (‖u‖ ^ 2))
    (u : W1p volume Ω 2) :
    domainH1PlusSEnergy (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) r hr0 hr1
      (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u) ≤
      ENNReal.ofReal (max ((2 * M) ^ 2 + 8 * C_lip1 + C₂) (4 * M₁ ^ 2)) *
        domainH1PlusSEnergy Ω r hr0 hr1 u := by
  let X := WithLp 2 (ℝ × E)
  let V : Set X := (chartEpigraph e h.lipschitzWith.continuous : Set X)
  have hgu_aem : AEMeasurable (W1p.gradient u : X → X) (volume.restrict (Ω : Set X)) :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).aemeasurable
  let g₀ : X → X := hgu_aem.mk (W1p.gradient u)
  have hg₀_meas : Measurable g₀ := hgu_aem.measurable_mk
  have hg₀_ae : (W1p.gradient u : X → X) =ᵐ[volume.restrict (Ω : Set X)] g₀ := hgu_aem.ae_eq_mk
  rcases hVal u with ⟨f₀, hf₀_Ω, hB2⟩
  let α : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  let F₁ : X → X := (Ω : Set X).indicator (fun z ↦ ψ z • g₀ z)
  let F₂ : X → X := fun z ↦ f₀ z • ∇ ψ z
  have hF₁_meas : Measurable F₁ :=
    (hψ.continuous.measurable.smul hg₀_meas).indicator Ω.isOpen.measurableSet
  have htransport := lipschitzChartLocalizeL_slobodeckij_transport h hψ hM hψM hgM hs u
    hg₀_ae hf₀_Ω hgradψ_zero α
  have hslob_split := slobodeckij_add_le_two_mul (μ := volume) (V := V) (α := α)
    (F₂ := F₂) hF₁_meas
  have hg₀_L2 : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖g₀ x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (‖u‖ ^ 2) := by
    have h1 : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖g₀ x‖ ^ 2) ∂volume =
        ENNReal.ofReal (‖W1p.gradient u‖ ^ 2) := by
      rw [← lintegral_ofReal_norm_sq_lp_eq (W1p.gradient u)]
      refine lintegral_congr_ae ?_
      filter_upwards [hg₀_ae] with x hx
      rw [hx]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u) 2)
  have hg₀_slob : ∫⁻ x in (Ω : Set X), (∫⁻ y in (Ω : Set X),
        ENNReal.ofReal (‖g₀ x - g₀ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume =
      ∫⁻ x in (Ω : Set X), (∫⁻ y in (Ω : Set X),
        ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume)
          ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg₀_ae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hg₀_ae] with y hy
    rw [hx, hy]
  have hB1 : ENNReal.ofReal 2 * (∫⁻ x in V, (∫⁻ y in V,
        ENNReal.ofReal (‖F₁ x - F₁ y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume) ≤
      ENNReal.ofReal (4 * M₁ ^ 2) *
        (∫⁻ x in (Ω : Set X), (∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 / ‖x - y‖ ^ α) ∂volume)
            ∂volume) +
      ENNReal.ofReal (8 * C_lip1) * ENNReal.ofReal (‖u‖ ^ 2) := by
    have h1 := mul_le_mul_right (hTerm1 g₀ hg₀_meas) (ENNReal.ofReal 2)
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), hg₀_slob] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by ring : (2 : ℝ) * (2 * M₁ ^ 2) = _).le) _
    · exact (mul_le_mul_right hg₀_L2 _).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by ring : (2 : ℝ) * (4 * C_lip1) = _).le) _)
  have hloc_norm :
      ENNReal.ofReal (‖W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u‖ ^ 2) ≤
        ENNReal.ofReal ((2 * M) ^ 2) * ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := W1p.norm_lipschitzChartLocalizeL_le h hψ hM hψM hgM hs u
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
  rw [domainH1PlusSEnergy_def, domainH1PlusSEnergy_def]
  exact ennreal_localize_combine (sq_nonneg _) (mul_nonneg (by norm_num) hC_lip1) hC₂_nn
    hloc_norm (htransport.trans_le (hslob_split.trans (add_le_add hB1 hB2)))

/-- **Stage 5 (Chart localization stability in `H^{1+r}`)**: for `0 < r < 1` on a bounded
Lipschitz domain `Ω`, localizing `u ∈ H^{1+r}(Ω)` into any Lipschitz boundary chart multiplies
the fractional energy `domainH1PlusSEnergy` by a constant independent of `u`. -/
theorem lipschitzChartLocalizeL_domainH1PlusSEnergy_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L L' : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : W1p volume Ω 2,
        domainH1PlusSEnergy (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) r hr0 hr1
          (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u) ≤
          ENNReal.ofReal C * domainH1PlusSEnergy Ω r hr0 hr1 u := by
  let X := WithLp 2 (ℝ × E)
  let V : Opens X := chartEpigraph e h.lipschitzWith.continuous
  have hK : HasCompactSupport ψ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
      ((e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset hs)
  obtain ⟨M₁, _, hψ_bd, hψ_lip, hg_bd, hg_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_hasCompactSupport hψ hK
  obtain ⟨T_ext, hT_ext⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := 2) hΩ hb
  have hψ_zero : ∀ x ∈ (V : Set X), x ∉ (Ω : Set X) → ψ x = 0 := fun x hxV hxΩ ↦
    image_eq_zero_of_notMem_tsupport fun hxs ↦
      hxΩ (chartEpigraph_inter_tsupport_subset h hs ⟨hxV, hxs⟩)
  have hgradψ_zero : ∀ x ∈ (V : Set X), x ∉ (Ω : Set X) → ∇ ψ x = 0 := fun x hxV hxΩ ↦ by
    have hxs : x ∉ tsupport ψ := fun hxs ↦
      hxΩ (chartEpigraph_inter_tsupport_subset h hs ⟨hxV, hxs⟩)
    rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hxs, map_zero]
  have hgradψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  obtain ⟨C_lip1, hC_lip1, hTerm1⟩ := chart_localize_grad_term_le V.isOpen.measurableSet
    Ω.isOpen.measurableSet hψ.continuous hψ_bd hψ_lip hψ_zero hr0 hr1
  obtain ⟨C₂, hC₂_nn, hVal⟩ := extension_val_slobodeckij_bound T_ext hT_ext.1 (V := (V : Set X))
    hgradψ_cont hg_bd hg_lip hr0 hr1
  refine ⟨max ((2 * M) ^ 2 + 8 * C_lip1 + C₂) (4 * M₁ ^ 2),
    le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (le_max_right _ _), fun u ↦
      lipschitzChartLocalizeL_domainH1PlusSEnergy_step h hψ hM hψM hgM hs hr0 hr1 hC_lip1
        hC₂_nn hgradψ_zero hTerm1 hVal u⟩

end ChartLocalizationMain

end PolyhedralSteklovRegularity.ChartLocalizationEnergy
