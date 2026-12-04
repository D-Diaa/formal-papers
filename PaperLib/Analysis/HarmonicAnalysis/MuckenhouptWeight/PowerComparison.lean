/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import TauCeti.MeasureTheory.Integral.Average

/-!
# Power Compression and Power-Transfer Descent for Muckenhoupt $A_1$ Weights

This module establishes log-convex interpolation and fractional power compression (`0 ≤ θ ≤ 1`)
for Muckenhoupt $A_1(\mu)$ weights on arbitrary pseudometric measure spaces, together with the
quantitative and qualitative power-transfer descent from $A_p(\mu)$ to $A_1(\mu)$: whenever
$w \in A_p(\mu)$ (`1 < p`) and $w^\beta \in A_1(\mu)$ for some `0 < β`, one has $w \in A_1(\mu)$,
with explicit characteristic bound
`[w]_{A_1(μ)} ≤ [w]_{A_q(μ)} * [w ^ β]_{A_1(μ)} ^ (1 / β)` whenever `1 < q` and
`1 / (q - 1) ≤ β`. Nontrivial positive and hypothesis-sharpness examples on `(ℝ, volume)` are
also provided.

## Main results

* `MeasureTheory.IsMuckenhouptOneWith.rpow_mul_rpow`,
  `MeasureTheory.IsMuckenhouptOneWith.rpow`,
  `MeasureTheory.muckenhouptOneConst_rpow_mul_rpow_le`,
  `MeasureTheory.muckenhouptOneConst_rpow_le`,
  `MeasureTheory.IsMuckenhouptOne.rpow_mul_rpow`,
  `MeasureTheory.IsMuckenhouptOne.rpow`: log-convexity and power-compression stability of $A_1(\mu)$
  on general pseudometric measure spaces.
* `MeasureTheory.muckenhouptOneConst_le_of_rpow`,
  `MeasureTheory.isMuckenhouptOne_of_isMuckenhouptWeight_of_rpow`: quantitative and qualitative
  power-transfer descent from $A_p(\mu)$ and $w^\beta \in A_1(\mu)$ to $w \in A_1(\mu)$.
* `MeasureTheory.exists_isMuckenhouptWeight_and_rpow_isMuckenhouptOne_real`,
  `MeasureTheory.exists_isMuckenhouptWeight_and_not_isMuckenhouptOne_real`,
  `MeasureTheory.exists_rpow_isMuckenhouptOne_and_not_isMuckenhouptWeight_real`,
  `MeasureTheory.exists_isMuckenhouptOne_and_not_rpow_isMuckenhouptOne_real`: nontrivial positive
  and hypothesis-sharpness examples on `ℝ`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*,
  Trans. Amer. Math. Soc. **165** (1972), 207–226, `doi:10.1090/s0002-9947-1972-0293384-6`.
* J. L. Rubio de Francia, *Factorization theory and $A_p$ weights*,
  Amer. J. Math. **106** (1984), no. 3, 533–547, `doi:10.2307/2374284`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`.
* J. Duoandikoetxea, *Fourier Analysis*, Graduate Studies in Mathematics **29**,
  American Mathematical Society, Providence, RI, 2000, `doi:10.1090/gsm/029`.

## Tags

Muckenhoupt weight, power comparison, log-convexity, power compression, harmonic analysis
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Log-Convexity and Power Compression for $A_1(\mu)$ -/

section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma ae_pos_lt_top_rpow_nonneg {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ᵐ x ∂μ, 0 < w x ^ θ ∧ w x ^ θ < ∞ := by
  filter_upwards [hw] with x ⟨hx0, hxt⟩
  exact ⟨ENNReal.rpow_pos hx0 hxt.ne, ENNReal.rpow_lt_top_of_nonneg hθ hxt.ne⟩

private lemma setLAverage_rpow_mul_rpow_le_aux {μ : Measure X} (s : Set X) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ⨍⁻ y in s, f y ^ θ * g y ^ (1 - θ) ∂μ ≤
      (⨍⁻ y in s, f y ∂μ) ^ θ * (⨍⁻ y in s, g y ∂μ) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hθ0).mpr hθ1, by simp⟩
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_rpow_of_pos hθ0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop, ENNReal.zero_rpow_of_pos hθ0]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hconj
    (hf.restrict.pow_const θ) (hg.restrict.pow_const (1 - θ))
  have hfp : ∀ y, (f y ^ θ) ^ (1 / θ) = f y := fun y ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
  have hgp : ∀ y, (g y ^ (1 - θ)) ^ (1 / (1 - θ)) = g y := fun y ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel h1θ.ne', ENNReal.rpow_one]
  simp_rw [hfp, hgp, one_div_one_div] at hhold
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hθ0.le,
    ENNReal.div_rpow_of_nonneg _ _ h1θ.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul]
  have hμ_split : (μ s)⁻¹ = (μ s ^ θ)⁻¹ * (μ s ^ (1 - θ))⁻¹ := by
    rw [← ENNReal.mul_inv (.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop).ne')
      (.inl (ENNReal.rpow_ne_top_of_nonneg hθ0.le htop)),
      ← ENNReal.rpow_add _ _ h0 htop, add_sub_cancel, ENNReal.rpow_one]
  calc (μ s)⁻¹ * ∫⁻ y in s, f y ^ θ * g y ^ (1 - θ) ∂μ
    _ ≤ (μ s)⁻¹ * ((∫⁻ y in s, f y ∂μ) ^ θ * (∫⁻ y in s, g y ∂μ) ^ (1 - θ)) :=
        mul_le_mul_right hhold _
    _ = ((μ s ^ θ)⁻¹ * (∫⁻ y in s, f y ∂μ) ^ θ) *
          ((μ s ^ (1 - θ))⁻¹ * (∫⁻ y in s, g y ∂μ) ^ (1 - θ)) := by rw [hμ_split]; ring

private lemma one_le_mul_setLAverage_rpow_neg {μ : Measure X} {s : Set X}
    (hs0 : μ s ≠ 0) (hstop : μ s ≠ ∞) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ.restrict s, 0 < w y ∧ w y < ∞) (α : ℝ) :
    1 ≤ (⨍⁻ y in s, w y ^ α ∂μ) * (⨍⁻ y in s, w y ^ (-α) ∂μ) := by
  let f : X → ℝ≥0∞ := fun y ↦ w y ^ (α / 2)
  let g : X → ℝ≥0∞ := fun y ↦ w y ^ (-(α / 2))
  have h1_ae : (fun _ : X ↦ (1 : ℝ≥0∞)) =ᵐ[μ.restrict s] f * g := by
    filter_upwards [hw_pos] with y ⟨hy0, hyt⟩
    dsimp [f, g]
    rw [← ENNReal.rpow_add _ _ hy0.ne' hyt.ne, add_neg_cancel, ENNReal.rpow_zero]
  have hf2 : ∀ y, f y ^ (2 : ℝ) = w y ^ α := fun y ↦ by
    dsimp [f]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
  have hg2 : ∀ y, g y ^ (2 : ℝ) = w y ^ (-α) := fun y ↦ by
    dsimp [g]; rw [← ENNReal.rpow_mul]; congr 1; ring
  have hcs : μ s ≤ (∫⁻ y in s, w y ^ α ∂μ) ^ (1 / (2 : ℝ)) *
      (∫⁻ y in s, w y ^ (-α) ∂μ) ^ (1 / (2 : ℝ)) := by
    calc μ s = ∫⁻ y in s, (f * g) y ∂μ :=
          (setLIntegral_one s).symm.trans (lintegral_congr_ae h1_ae)
      _ ≤ (∫⁻ y in s, f y ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ y in s, g y ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) .two_two
            (hw_meas.restrict.pow_const _) (hw_meas.restrict.pow_const _)
      _ = (∫⁻ y in s, w y ^ α ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ y in s, w y ^ (-α) ∂μ) ^ (1 / (2 : ℝ)) := by
          simp_rw [hf2, hg2]
  have hsq : μ s * μ s ≤ (∫⁻ y in s, w y ^ α ∂μ) * (∫⁻ y in s, w y ^ (-α) ∂μ) := by
    calc μ s * μ s = μ s ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
      _ ≤ ((∫⁻ y in s, w y ^ α ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ y in s, w y ^ (-α) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hcs zero_le_two
      _ = (∫⁻ y in s, w y ^ α ∂μ) * (∫⁻ y in s, w y ^ (-α) ∂μ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one]
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc (1 : ℝ≥0∞)
    _ = ((μ s)⁻¹ * (μ s)⁻¹) * (μ s * μ s) := by
        rw [← ENNReal.mul_inv (.inl hs0) (.inl hstop),
          ENNReal.inv_mul_cancel (mul_ne_zero hs0 hs0) (ENNReal.mul_ne_top hstop hstop)]
    _ ≤ ((μ s)⁻¹ * (μ s)⁻¹) * ((∫⁻ y in s, w y ^ α ∂μ) * (∫⁻ y in s, w y ^ (-α) ∂μ)) :=
        mul_le_mul_right hsq _
    _ = ((μ s)⁻¹ * ∫⁻ y in s, w y ^ α ∂μ) * ((μ s)⁻¹ * ∫⁻ y in s, w y ^ (-α) ∂μ) := by ring

end Helpers

section PowerCompression

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Log-convex interpolation for `IsMuckenhouptOneWith` (`0 ≤ θ ≤ 1`): if `w₁` and `w₂` satisfy
the $A_1(\mu)$ bound with constants `C₁` and `C₂`, then `w₁ ^ θ * w₂ ^ (1 - θ)` satisfies the
$A_1(\mu)$ bound with constant `C₁ ^ θ * C₂ ^ (1 - θ)`. -/
theorem IsMuckenhouptOneWith.rpow_mul_rpow {C₁ C₂ : ℝ≥0} {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁_meas : AEMeasurable w₁ μ) (hw₂_meas : AEMeasurable w₂ μ)
    (hw₁ : IsMuckenhouptOneWith C₁ μ w₁) (hw₂ : IsMuckenhouptOneWith C₂ μ w₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptOneWith (C₁ ^ θ * C₂ ^ (1 - θ)) μ (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) := by
  rcases hθ0.eq_or_lt with rfl | hθ0'
  · simpa using hw₂
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · simpa using hw₁
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1'
  rw [isMuckenhouptOneWith_iff]
  filter_upwards [isMuckenhouptOneWith_iff.mp hw₁, isMuckenhouptOneWith_iff.mp hw₂] with x hx₁ hx₂
  refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
  simp only [eNorm_eq_self]
  calc ⨍⁻ z in ball y r, w₁ z ^ θ * w₂ z ^ (1 - θ) ∂μ
    _ ≤ (⨍⁻ z in ball y r, w₁ z ∂μ) ^ θ * (⨍⁻ z in ball y r, w₂ z ∂μ) ^ (1 - θ) :=
        setLAverage_rpow_mul_rpow_le_aux (ball y r) hw₁_meas hw₂_meas hθ0' hθ1'
    _ ≤ TauCeti.uncenteredMaximalFunction μ w₁ x ^ θ *
          TauCeti.uncenteredMaximalFunction μ w₂ x ^ (1 - θ) := by
        refine mul_le_mul (ENNReal.rpow_le_rpow ?_ hθ0'.le) (ENNReal.rpow_le_rpow ?_ h1θ.le)
          zero_le zero_le
        · simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction μ w₁ hxy
        · simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction μ w₂ hxy
    _ ≤ ((C₁ : ℝ≥0∞) * w₁ x) ^ θ * ((C₂ : ℝ≥0∞) * w₂ x) ^ (1 - θ) :=
        mul_le_mul (ENNReal.rpow_le_rpow hx₁ hθ0'.le) (ENNReal.rpow_le_rpow hx₂ h1θ.le)
          zero_le zero_le
    _ = ((C₁ ^ θ * C₂ ^ (1 - θ) : ℝ≥0) : ℝ≥0∞) * (w₁ x ^ θ * w₂ x ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0'.le, ENNReal.mul_rpow_of_nonneg _ _ h1θ.le,
          ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hθ0'.le,
          ENNReal.coe_rpow_of_nonneg _ h1θ.le]
        ring

/-- Power compression for `IsMuckenhouptOneWith` (`0 ≤ θ ≤ 1`): if `w` is `μ`-almost everywhere
measurable and satisfies `IsMuckenhouptOneWith C μ w`, then `x ↦ w x ^ θ` satisfies
`IsMuckenhouptOneWith (C ^ θ) μ`. -/
theorem IsMuckenhouptOneWith.rpow {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw : IsMuckenhouptOneWith C μ w)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptOneWith (C ^ θ) μ (fun x ↦ w x ^ θ) := by
  simpa only [NNReal.one_rpow, ENNReal.one_rpow, mul_one] using
    hw.rpow_mul_rpow hw_meas (aemeasurable_const (b := (1 : ℝ≥0∞)))
      (isMuckenhouptOneWith_one_const μ 1) hθ0 hθ1

private lemma muckenhouptOneConst_rpow_mul_rpow_eq_zero_left {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁_meas : AEMeasurable w₁ μ) (hw₂_meas : AEMeasurable w₂ μ)
    (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ∞) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hprod_pos : ∀ᵐ x ∂μ, 0 < w₁ x ^ θ * w₂ x ^ (1 - θ) ∧ w₁ x ^ θ * w₂ x ^ (1 - θ) < ∞)
    (h0₁ : muckenhouptOneConst μ w₁ = 0) :
    muckenhouptOneConst μ (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) ≤
      muckenhouptOneConst μ w₁ ^ θ * muckenhouptOneConst μ w₂ ^ (1 - θ) := by
  have h1w₁ : IsMuckenhouptOneWith 0 μ w₁ := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_zero]
    simpa [h0₁] using ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw₁_pos
  have hM0 : ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ
      (fun y ↦ w₁ y ^ θ * w₂ y ^ (1 - θ)) x ≤ 0 * (w₁ x ^ θ * w₂ x ^ (1 - θ)) := by
    filter_upwards [isMuckenhouptOneWith_iff.mp h1w₁] with x hx
    rw [zero_mul]
    refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
    simp only [eNorm_eq_self]
    have havg0 : ⨍⁻ z in ball y r, w₁ z ∂μ = 0 := nonpos_iff_eq_zero.mp <|
      ((by simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction μ w₁ hxy :
          ⨍⁻ z in ball y r, w₁ z ∂μ ≤ TauCeti.uncenteredMaximalFunction μ w₁ x)).trans
        (by simpa only [ENNReal.coe_zero, zero_mul] using hx)
    exact (setLAverage_rpow_mul_rpow_le_aux (ball y r) hw₁_meas hw₂_meas hθ0 hθ1).trans
      (by simp [havg0, ENNReal.zero_rpow_of_pos hθ0])
  exact ((muckenhouptOneConst_le_iff hprod_pos).mpr hM0).trans zero_le

/-- Log-convexity (interpolation bound) of `muckenhouptOneConst` (`0 < θ < 1`):
`[w₁ ^ θ * w₂ ^ (1 - θ)]_{A_1} ≤ [w₁]_{A_1} ^ θ * [w₂]_{A_1} ^ (1 - θ)`. -/
theorem muckenhouptOneConst_rpow_mul_rpow_le {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁_meas : AEMeasurable w₁ μ) (hw₂_meas : AEMeasurable w₂ μ)
    (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ∞) (hw₂_pos : ∀ᵐ x ∂μ, 0 < w₂ x ∧ w₂ x < ∞)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    muckenhouptOneConst μ (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) ≤
      muckenhouptOneConst μ w₁ ^ θ * muckenhouptOneConst μ w₂ ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hprod_pos : ∀ᵐ x ∂μ,
      0 < w₁ x ^ θ * w₂ x ^ (1 - θ) ∧ w₁ x ^ θ * w₂ x ^ (1 - θ) < ∞ := by
    filter_upwards [ae_pos_lt_top_rpow_nonneg hw₁_pos hθ0.le,
      ae_pos_lt_top_rpow_nonneg hw₂_pos h1θ.le] with x ⟨h10, h1t⟩ ⟨h20, h2t⟩
    exact ⟨ENNReal.mul_pos h10.ne' h20.ne', ENNReal.mul_lt_top h1t h2t⟩
  -- Step 1: handle the degenerate cases where `[w₁]_{A_1}` or `[w₂]_{A_1}` is `0` or `∞`.
  by_cases h0₁ : muckenhouptOneConst μ w₁ = 0
  · exact muckenhouptOneConst_rpow_mul_rpow_eq_zero_left hw₁_meas hw₂_meas hw₁_pos
      hθ0 hθ1 hprod_pos h0₁
  by_cases h0₂ : muckenhouptOneConst μ w₂ = 0
  · have hswap_pos : ∀ᵐ x ∂μ,
        0 < w₂ x ^ (1 - θ) * w₁ x ^ (1 - (1 - θ)) ∧
          w₂ x ^ (1 - θ) * w₁ x ^ (1 - (1 - θ)) < ∞ := by
      simpa only [sub_sub_cancel, mul_comm] using hprod_pos
    have hswap := muckenhouptOneConst_rpow_mul_rpow_eq_zero_left hw₂_meas hw₁_meas hw₂_pos
      h1θ (sub_lt_self 1 hθ0) hswap_pos h0₂
    simpa only [sub_sub_cancel, mul_comm] using hswap
  rcases eq_or_ne (muckenhouptOneConst μ w₁) ∞ with htop₁ | hfin₁
  · have h2_ne0 : muckenhouptOneConst μ w₂ ^ (1 - θ) ≠ 0 := by
      rcases eq_or_ne (muckenhouptOneConst μ w₂) ∞ with htop₂ | hfin₂
      · rw [htop₂, ENNReal.top_rpow_of_pos h1θ]; exact ENNReal.top_ne_zero
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0₂) hfin₂).ne'
    rw [htop₁, ENNReal.top_rpow_of_pos hθ0, ENNReal.top_mul h2_ne0]
    exact le_top
  rcases eq_or_ne (muckenhouptOneConst μ w₂) ∞ with htop₂ | hfin₂
  · rw [htop₂, ENNReal.top_rpow_of_pos h1θ,
      ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0₁) hfin₁).ne']
    exact le_top
  -- Step 2: reduce finite positive characteristics to `IsMuckenhouptOneWith.rpow_mul_rpow`.
  let C₁ : ℝ≥0 := (muckenhouptOneConst μ w₁).toNNReal
  let C₂ : ℝ≥0 := (muckenhouptOneConst μ w₂).toNNReal
  have hC₁ : IsMuckenhouptOneWith C₁ μ w₁ := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hfin₁]
    exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw₁_pos
  have hC₂ : IsMuckenhouptOneWith C₂ μ w₂ := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hfin₂]
    exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw₂_pos
  have hcomb := hC₁.rpow_mul_rpow hw₁_meas hw₂_meas hC₂ hθ0.le hθ1.le
  refine ((muckenhouptOneConst_le_iff hprod_pos).mpr
    (isMuckenhouptOneWith_iff.mp hcomb)).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hθ0.le, ENNReal.coe_rpow_of_nonneg _ h1θ.le,
    ENNReal.coe_toNNReal hfin₁, ENNReal.coe_toNNReal hfin₂]

/-- Power-compression bound for `muckenhouptOneConst` (`0 < θ ≤ 1`):
`[w ^ θ]_{A_1(μ)} ≤ [w]_{A_1(μ)} ^ θ`. -/
theorem muckenhouptOneConst_rpow_le {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    muckenhouptOneConst μ (fun x ↦ w x ^ θ) ≤ muckenhouptOneConst μ w ^ θ := by
  rcases eq_or_ne (muckenhouptOneConst μ w) ∞ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos hθ0]; exact le_top
  let C : ℝ≥0 := (muckenhouptOneConst μ w).toNNReal
  have hC : IsMuckenhouptOneWith C μ w := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hfin]
    exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw_pos
  have hpow := hC.rpow hw_meas hθ0.le hθ1
  exact ((muckenhouptOneConst_le_iff (ae_pos_lt_top_rpow_nonneg hw_pos hθ0.le)).mpr
    (isMuckenhouptOneWith_iff.mp hpow)).trans_eq
      (by rw [ENNReal.coe_rpow_of_nonneg _ hθ0.le, ENNReal.coe_toNNReal hfin])

/-- Log-convex interpolation stability for `IsMuckenhouptOne` (`0 ≤ θ ≤ 1`): if `w₁, w₂ ∈ A_1(μ)`,
then `w₁ ^ θ * w₂ ^ (1 - θ) ∈ A_1(μ)`. -/
theorem IsMuckenhouptOne.rpow_mul_rpow {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptOne μ w₁) (hw₂ : IsMuckenhouptOne μ w₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptOne μ (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) := by
  rcases isMuckenhouptOne_iff.mp hw₁ with ⟨hm₁, hpos₁, C₁, hC₁⟩
  rcases isMuckenhouptOne_iff.mp hw₂ with ⟨hm₂, hpos₂, C₂, hC₂⟩
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  refine isMuckenhouptOne_iff.mpr
    ⟨(hm₁.pow_const θ).mul (hm₂.pow_const (1 - θ)), ?_,
      C₁ ^ θ * C₂ ^ (1 - θ), hC₁.rpow_mul_rpow hm₁ hm₂ hC₂ hθ0 hθ1⟩
  filter_upwards [ae_pos_lt_top_rpow_nonneg hpos₁ hθ0,
    ae_pos_lt_top_rpow_nonneg hpos₂ h1θ] with x ⟨h10, h1t⟩ ⟨h20, h2t⟩
  exact ⟨ENNReal.mul_pos h10.ne' h20.ne', ENNReal.mul_lt_top h1t h2t⟩

/-- Power-compression stability for `IsMuckenhouptOne` (`0 ≤ θ ≤ 1`): if `w ∈ A_1(μ)`, then
`x ↦ w x ^ θ` belongs to $A_1(\mu)$. -/
theorem IsMuckenhouptOne.rpow {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptOne μ (fun x ↦ w x ^ θ) := by
  rcases isMuckenhouptOne_iff.mp hw with ⟨hm, hpos, C, hC⟩
  exact isMuckenhouptOne_iff.mpr
    ⟨hm.pow_const θ, ae_pos_lt_top_rpow_nonneg hpos hθ0, C ^ θ, hC.rpow hm hθ0 hθ1⟩

end PowerCompression

/-! ### 2. Power-Transfer Descent from $A_p(\mu)$ to $A_1(\mu)$ -/

section PowerTransferDescent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Quantitative power-transfer descent from $A_q(\mu)$ to $A_1(\mu)$: if `1 < q`, `0 < β`, and
`1 / (q - 1) ≤ β`, then for every `μ`-almost everywhere measurable weight `w` satisfying
`0 < w < ∞` `μ`-almost everywhere,
`[w]_{A_1(μ)} ≤ [w]_{A_q(μ)} * [w ^ β]_{A_1(μ)} ^ (1 / β)`. -/
theorem muckenhouptOneConst_le_of_rpow {μ : Measure X} {q β : ℝ} (hq : 1 < q) (hβ : 0 < β)
    (hqβ : 1 / (q - 1) ≤ β) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    muckenhouptOneConst μ w ≤
      muckenhouptConst μ q w * muckenhouptOneConst μ (fun x ↦ w x ^ β) ^ (1 / β) := by
  -- Step 1: compress `w ^ β` down to `u = w ^ s` with `s = 1 / (q - 1)`.
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let s : ℝ := 1 / (q - 1)
  have hs_pos : 0 < s := one_div_pos.mpr hq1
  let θ : ℝ := s / β
  have hθ0 : 0 < θ := div_pos hs_pos hβ
  have hθ1 : θ ≤ 1 := (div_le_one hβ).mpr hqβ
  let u : X → ℝ≥0∞ := fun x ↦ w x ^ s
  have hu_eq : u = fun x ↦ (w x ^ β) ^ θ := by
    ext x; dsimp [u, θ]; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hβ.ne']
  have hpow_le : muckenhouptOneConst μ u ^ (q - 1) ≤
      muckenhouptOneConst μ (fun x ↦ w x ^ β) ^ (1 / β) := by
    have hcomp : muckenhouptOneConst μ u ≤ muckenhouptOneConst μ (fun x ↦ w x ^ β) ^ θ := by
      rw [hu_eq]
      exact muckenhouptOneConst_rpow_le (hw_meas.pow_const β)
        (ae_pos_lt_top_rpow_nonneg hw_pos hβ.le) hθ0 hθ1
    exact (ENNReal.rpow_le_rpow hcomp hq1.le).trans_eq <| by
      rw [← ENNReal.rpow_mul]
      congr 1; dsimp [θ, s]; field_simp [hq1.ne', hβ.ne']
  -- Step 2: couple Cauchy-Schwarz with the $A_q(\mu)$ bound on every ball containing `x`.
  refine (muckenhouptOneConst_le_iff hw_pos).mpr ?_
  filter_upwards [ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
    (ae_pos_lt_top_rpow_nonneg hw_pos hs_pos.le)] with x hxu
  refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hxy
  simp only [eNorm_eq_self]
  let B := ball y r
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div]; exact zero_le
  rcases eq_or_ne (μ B) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top]; exact zero_le
  have h1_le : 1 ≤ (⨍⁻ z in B, u z ∂μ) ^ (q - 1) * (⨍⁻ z in B, w z ^ (-s) ∂μ) ^ (q - 1) := by
    calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (q - 1) := (ENNReal.one_rpow (q - 1)).symm
      _ ≤ ((⨍⁻ z in B, u z ∂μ) * (⨍⁻ z in B, w z ^ (-s) ∂μ)) ^ (q - 1) :=
          ENNReal.rpow_le_rpow
            (one_le_mul_setLAverage_rpow_neg hB0 hBtop hw_meas (ae_restrict_of_ae hw_pos) s) hq1.le
      _ = (⨍⁻ z in B, u z ∂μ) ^ (q - 1) * (⨍⁻ z in B, w z ^ (-s) ∂μ) ^ (q - 1) :=
          ENNReal.mul_rpow_of_nonneg _ _ hq1.le
  have hu_avg : (⨍⁻ z in B, u z ∂μ) ^ (q - 1) ≤
      muckenhouptOneConst μ (fun z ↦ w z ^ β) ^ (1 / β) * w x := by
    calc (⨍⁻ z in B, u z ∂μ) ^ (q - 1)
      _ ≤ (TauCeti.uncenteredMaximalFunction μ u x) ^ (q - 1) :=
          ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction μ u hxy) hq1.le
      _ ≤ (muckenhouptOneConst μ u * u x) ^ (q - 1) := ENNReal.rpow_le_rpow hxu hq1.le
      _ = muckenhouptOneConst μ u ^ (q - 1) * w x := by
          dsimp [u, s]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq1.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq1.ne', ENNReal.rpow_one]
      _ ≤ muckenhouptOneConst μ (fun z ↦ w z ^ β) ^ (1 / β) * w x :=
          mul_le_mul_left hpow_le (w x)
  calc ⨍⁻ z in B, w z ∂μ
    _ = (⨍⁻ z in B, w z ∂μ) * 1 := (mul_one _).symm
    _ ≤ (⨍⁻ z in B, w z ∂μ) *
          ((⨍⁻ z in B, u z ∂μ) ^ (q - 1) * (⨍⁻ z in B, w z ^ (-s) ∂μ) ^ (q - 1)) :=
        mul_le_mul_right h1_le _
    _ = ((⨍⁻ z in B, w z ∂μ) * (⨍⁻ z in B, w z ^ (-(1 / (q - 1))) ∂μ) ^ (q - 1)) *
          (⨍⁻ z in B, u z ∂μ) ^ (q - 1) := by dsimp [s]; ring
    _ ≤ muckenhouptConst μ q w *
          (muckenhouptOneConst μ (fun z ↦ w z ^ β) ^ (1 / β) * w x) :=
        mul_le_mul (mul_rpow_setLAverage_le_muckenhouptConst μ q w y hr) hu_avg zero_le zero_le
    _ = (muckenhouptConst μ q w * muckenhouptOneConst μ (fun z ↦ w z ^ β) ^ (1 / β)) * w x := by
        ring

/-- Qualitative power-transfer descent from $A_p(\mu)$ to $A_1(\mu)$: if `1 < p`, `0 < β`,
`w ∈ A_p(μ)`, and `w ^ β ∈ A_1(μ)`, then `w ∈ A_1(μ)`. -/
theorem isMuckenhouptOne_of_isMuckenhouptWeight_of_rpow {p β : ℝ} (hp : 1 < p) (hβ : 0 < β)
    {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    (hpow : IsMuckenhouptOne μ (fun x ↦ w x ^ β)) :
    IsMuckenhouptOne μ w := by
  let q : ℝ := max p (1 + 1 / β)
  have hq : 1 < q := hp.trans_le (le_max_left _ _)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hqβ : 1 / (q - 1) ≤ β := by
    have hle : 1 / β ≤ q - 1 := by linarith [le_max_right p (1 + 1 / β)]
    rw [div_le_iff₀ hq1]
    calc (1 : ℝ) = β * (1 / β) := (mul_one_div_cancel hβ.ne').symm
      _ ≤ β * (q - 1) := mul_le_mul_of_nonneg_left hle hβ.le
  have hwq := isMuckenhouptWeight_iff.mp (hw.mono_exponent hp (le_max_left p (1 + 1 / β)))
  have hpow' := isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hpow
  refine isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mpr ⟨hwq.1, hwq.2.1, ?_⟩
  exact (muckenhouptOneConst_le_of_rpow hq hβ hqβ hwq.1 hwq.2.1).trans_lt
    (ENNReal.mul_lt_top hwq.2.2 (ENNReal.rpow_lt_top_of_nonneg (by positivity) hpow'.2.2.ne))

end PowerTransferDescent

/-! ### 3. Nontrivial Positive and Sharpness Examples on `ℝ` -/

section Examples

private lemma realPowerWeight_rpow_eq (γ β : ℝ) :
    (fun x : ℝ ↦ realPowerWeight γ x ^ β) = realPowerWeight (γ * β) := by
  ext x; rw [realPowerWeight_apply, realPowerWeight_apply, ← ENNReal.rpow_mul]

/-- Positive example on `(ℝ, volume)`: `w x = |x| ^ (-1 / 2)` belongs to $A_3(\mathrm{d}x)$
and satisfies $w^{1/4} \in A_1(\mathrm{d}x)$ as well as $w \in A_1(\mathrm{d}x)$. -/
theorem exists_isMuckenhouptWeight_and_rpow_isMuckenhouptOne_real :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptWeight volume 3 w ∧
      IsMuckenhouptOne volume (fun x ↦ w x ^ (1 / 4 : ℝ)) ∧ IsMuckenhouptOne volume w := by
  refine ⟨realPowerWeight (-1 / 2),
    isMuckenhouptWeight_realPowerWeight (by norm_num) (by norm_num) (by norm_num), ?_,
    isMuckenhouptOne_realPowerWeight (by norm_num) (by norm_num)⟩
  rw [realPowerWeight_rpow_eq]
  exact isMuckenhouptOne_realPowerWeight (by norm_num) (by norm_num)

/-- Negative example on `(ℝ, volume)` showing $A_2(\mathrm{d}x) \not\subseteq A_1(\mathrm{d}x)$:
`w x = |x| ^ (1 / 2)` belongs to $A_2(\mathrm{d}x)$, yet $w^\beta \notin A_1(\mathrm{d}x)$ for every
`0 < β` (in particular $w \notin A_1(\mathrm{d}x)$). -/
theorem exists_isMuckenhouptWeight_and_not_isMuckenhouptOne_real :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptWeight volume 2 w ∧ ¬ IsMuckenhouptOne volume w ∧
      ∀ {β : ℝ}, 0 < β → ¬ IsMuckenhouptOne volume (fun x ↦ w x ^ β) := by
  refine ⟨realPowerWeight (1 / 2),
    isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num),
    not_isMuckenhouptOne_realPowerWeight_of_pos (by norm_num), fun {β} hβ ↦ ?_⟩
  rw [realPowerWeight_rpow_eq]
  exact not_isMuckenhouptOne_realPowerWeight_of_pos (by positivity)

/-- Sharpness example on `(ℝ, volume)` for the $w \in A_p$ hypothesis in power-transfer descent:
`w x = |x| ^ (-3 / 2)` satisfies `0 < w < ∞` a.e. and $w^{1/2} \in A_1(\mathrm{d}x)$, yet
$w \notin A_p(\mathrm{d}x)$ for every `1 < p` and $w \notin A_1(\mathrm{d}x)$. -/
theorem exists_rpow_isMuckenhouptOne_and_not_isMuckenhouptWeight_real :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w volume ∧ (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      IsMuckenhouptOne volume (fun x ↦ w x ^ (1 / 2 : ℝ)) ∧
      (∀ {p : ℝ}, 1 < p → ¬ IsMuckenhouptWeight volume p w) ∧ ¬ IsMuckenhouptOne volume w := by
  refine ⟨realPowerWeight (-3 / 2), (measurable_realPowerWeight _).aemeasurable,
    ae_realPowerWeight_pos_lt_top _, ?_,
    fun {p} hp ↦ not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one hp (by norm_num),
    not_isMuckenhouptOne_realPowerWeight_of_le_neg_one (by norm_num)⟩
  rw [realPowerWeight_rpow_eq]
  exact isMuckenhouptOne_realPowerWeight (by norm_num) (by norm_num)

/-- Sharpness example on `(ℝ, volume)` for the `θ ≤ 1` bound in `IsMuckenhouptOne.rpow`:
`w x = |x| ^ (-1 / 2)` belongs to $A_1(\mathrm{d}x)$, yet $w^2 \notin A_1(\mathrm{d}x)$. -/
theorem exists_isMuckenhouptOne_and_not_rpow_isMuckenhouptOne_real :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptOne volume w ∧
      ¬ IsMuckenhouptOne volume (fun x ↦ w x ^ (2 : ℝ)) := by
  refine ⟨realPowerWeight (-1 / 2),
    isMuckenhouptOne_realPowerWeight (by norm_num) (by norm_num), ?_⟩
  rw [realPowerWeight_rpow_eq]
  exact not_isMuckenhouptOne_realPowerWeight_of_le_neg_one (by norm_num)

end Examples

end MeasureTheory

end
