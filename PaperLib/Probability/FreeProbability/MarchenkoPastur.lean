/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.FreeConvolution.Basic
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Voiculescu and $R$-Transforms of the Marchenko–Pastur Law

Evaluates the Voiculescu transform `φ_ν(z) = F_ν⁻¹(z) - z` and free $R$-transform
`R_ν(w) = φ_ν(1 / w)` of the Marchenko–Pastur distribution `TauCeti.Probability.marchenkoPastur y`
(`y : ℝ≥0`), its real extension `marchenkoPasturMeasure q` (`0 ≤ q`), and positive dilations
`(marchenkoPasturMeasure q).map (fun x ↦ a * x)` (`0 < a`), together with free additive
convolution `freeAddConv μ _`. On truncated Stolz cones `uhpTruncCone α β`,
`φ_{μ_{MP, q}}(z) = (1 - q / z)⁻¹`, `φ_{(μ_{MP, q})_*(a ·)}(z) = a * (1 - q * a / z)⁻¹`, and
`φ_{μ ⊞ (μ_{MP, q})_*(a ·)}(z) = φ_μ(z) + a * (1 - q * a / z)⁻¹`; dually on small lower-half-plane
Stolz cones, `R_{μ_{MP, q}}(w) = (1 - q * w)⁻¹`. Proofs use only standard Lean axioms.

## Main declarations

- `ProbabilityTheory.voiculescuTransform_marchenkoPastur`,
  `ProbabilityTheory.voiculescuTransform_marchenkoPasturMeasure`: Voiculescu transform
  `(1 - q / z)⁻¹` on truncated Stolz cones.
- `ProbabilityTheory.rTransform_marchenkoPasturMeasure_of_one_div_mem`,
  `ProbabilityTheory.rTransform_marchenkoPasturMeasure`,
  `ProbabilityTheory.rTransform_marchenkoPasturMeasure_inv_mul_I`: free $R$-transform
  `(1 - q * w)⁻¹`.
- `ProbabilityTheory.voiculescuTransform_marchenkoPasturMeasure_map_mul`,
  `ProbabilityTheory.rTransform_marchenkoPasturMeasure_map_mul`,
  `ProbabilityTheory.voiculescuTransform_freeAddConv_marchenkoPastur`,
  `ProbabilityTheory.voiculescuTransform_freeAddConv_marchenkoPastur_map_mul`,
  `ProbabilityTheory.rTransform_freeAddConv_marchenkoPastur_map_mul`: positive dilations and free
  additive convolution with a (scaled) Marchenko–Pastur law.
- `ProbabilityTheory.voiculescuTransform_marchenkoPasturMeasure_zero`,
  `ProbabilityTheory.freeAddConv_marchenkoPasturMeasure_zero`,
  `ProbabilityTheory.freeAddConv_marchenkoPasturMeasure_zero_map_mul`,
  `ProbabilityTheory.voiculescuTransform_marchenkoPasturMeasure_one_mul_I`,
  `ProbabilityTheory.rTransform_marchenkoPasturMeasure_one_inv_mul_I`: `q = 0` (`δ₁`) base cases
  and `q = 1` witnesses.
-/

public section

open Complex Filter MeasureTheory Set Topology
open PaperLib.ProbabilityTheory
open scoped NNReal Topology

namespace ProbabilityTheory

section RightInverseHelpers

private noncomputable def mpRightInv (y : ℝ≥0) (z : ℂ) : ℂ :=
  z + (1 - (y : ℂ) / z)⁻¹

private theorem sub_ofReal_ne_zero_of_im_pos {y : ℝ} {z : ℂ} (hz : 0 < z.im) :
    z - (y : ℂ) ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
  linarith

private theorem mpRightInv_eq_add_div (y : ℝ≥0) {z : ℂ} (hz : 0 < z.im) :
    mpRightInv y z = z + z / (z - (y : ℂ)) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [mpRightInv, show (1 : ℂ) - (y : ℂ) / z = (z - (y : ℂ)) / z by field_simp [hz0], inv_div]

private theorem differentiableOn_mpRightInv (y : ℝ≥0) {α β : ℝ} (hβ : 0 ≤ β) :
    DifferentiableOn ℂ (mpRightInv y) (uhpTruncCone α β) := by
  intro z hz
  have him : 0 < z.im := hβ.trans_lt (mem_uhpTruncCone_iff.mp hz).1
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him
  have h1y : 1 - (y : ℂ) / z ≠ 0 := by
    rw [show (1 : ℂ) - (y : ℂ) / z = (z - (y : ℂ)) / z by field_simp [hz0]]
    exact div_ne_zero (sub_ofReal_ne_zero_of_im_pos him) hz0
  exact (differentiableAt_id.add (((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const (y : ℂ)).div differentiableAt_id hz0)).inv h1y)).differentiableWithinAt

private theorem im_mpRightInv_pos {y : ℝ≥0} {z : ℂ} (hz : 0 < z.im)
    (hy : (y : ℝ) < Complex.normSq (z - (y : ℂ))) :
    0 < (mpRightInv y z).im := by
  have hzy : z - (y : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_im_pos hz
  have hnorm : 0 < Complex.normSq (z - (y : ℂ)) := Complex.normSq_pos.mpr hzy
  have hdiv : z / (z - (y : ℂ)) = 1 + (y : ℂ) * (z - (y : ℂ))⁻¹ := by field_simp [hzy]; ring
  rw [mpRightInv_eq_add_div y hz, hdiv, Complex.add_im, Complex.add_im, Complex.one_im, zero_add,
    Complex.im_ofReal_mul, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hfrac : (y : ℝ) / Complex.normSq (z - (y : ℂ)) < 1 := (div_lt_one hnorm).mpr hy
  nlinarith [show z.im + (y : ℝ) * (-z.im / Complex.normSq (z - (y : ℂ))) =
    z.im * (1 - (y : ℝ) / Complex.normSq (z - (y : ℂ))) by ring]

private theorem lt_normSq_sub_of_add_one_lt {y : ℝ≥0} {z : ℂ} (hz : (y : ℝ) + 1 < z.im) :
    (y : ℝ) < Complex.normSq (z - (y : ℂ)) := by
  have hy_nonneg : (0 : ℝ) ≤ y := y.coe_nonneg
  have h1 : (y : ℝ) < ((y : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : ((y : ℝ) + 1) ^ 2 < z.im ^ 2 := by nlinarith
  have h3 : z.im ^ 2 ≤ Complex.normSq (z - (y : ℂ)) := by
    rw [Complex.normSq_apply, Complex.sub_im, Complex.ofReal_im, sub_zero, sq]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  exact h1.trans (h2.trans_le h3)

private theorem recipCauchyTransform_mpRightInv {y : ℝ≥0} {z : ℂ} (hz : 0 < z.im)
    (hy : (y : ℝ) < Complex.normSq (z - (y : ℂ))) :
    recipCauchyTransform (TauCeti.Probability.marchenkoPastur y) (mpRightInv y z) = z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hwim : 0 < (mpRightInv y z).im := im_mpRightInv_pos hz hy
  have him_inv : 0 < (-z⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have hquad : (y : ℂ) * mpRightInv y z * (-z⁻¹ * -z⁻¹) +
      (mpRightInv y z + (y : ℂ) - 1) * -z⁻¹ + 1 = 0 := by
    have hzy : z - (y : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_im_pos hz
    rw [mpRightInv_eq_add_div y hz]; field_simp [hz0, hzy]; ring
  have hres : -z⁻¹ = resolventTransform (TauCeti.Probability.marchenkoPastur y) (mpRightInv y z) :=
    (TauCeti.Probability.eq_resolventTransform_marchenkoPastur_iff hwim).mpr ⟨him_inv, hquad⟩
  rw [recipCauchyTransform_def, cauchyTransform_def, ← hres, neg_neg, inv_inv]

private theorem eq_mpRightInv_of_recipCauchyTransform_eq {y : ℝ≥0} {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im)
    (hFw : recipCauchyTransform (TauCeti.Probability.marchenkoPastur y) w = z) :
    w = mpRightInv y z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzy : z - (y : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_im_pos hz
  have hm_eq : (-resolventTransform (TauCeti.Probability.marchenkoPastur y) w)⁻¹ = z := by
    simpa only [recipCauchyTransform_def, cauchyTransform_def] using hFw
  have hm_val : resolventTransform (TauCeti.Probability.marchenkoPastur y) w = -z⁻¹ := by
    have h1 : -resolventTransform (TauCeti.Probability.marchenkoPastur y) w = z⁻¹ := by
      rw [← hm_eq, inv_inv]
    linear_combination -h1
  have hquad : (y : ℂ) * w * (-z⁻¹ * -z⁻¹) + (w + (y : ℂ) - 1) * -z⁻¹ + 1 = 0 := by
    rw [← hm_val]
    exact ((TauCeti.Probability.eq_resolventTransform_marchenkoPastur_iff hw).mp rfl).2
  have hquad' : (y : ℂ) * w - (w + (y : ℂ) - 1) * z + z ^ 2 = 0 := by
    have hmul := congrArg (· * z ^ 2) hquad
    simp only [zero_mul] at hmul; rw [← hmul]; field_simp [hz0]; ring
  have hw_eq : (z - (y : ℂ)) * w = z * (z - (y : ℂ)) + z := by linear_combination -hquad'
  apply mul_left_cancel₀ hzy
  rw [mpRightInv_eq_add_div y hz, mul_add, mul_div_cancel₀ _ hzy, hw_eq]; ring

private theorem tendsto_mpRightInv_div_mul_I (y : ℝ≥0) :
    Tendsto (fun t : ℝ ↦ mpRightInv y ((t : ℂ) * I) / ((t : ℂ) * I)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun t : ℝ ↦ ((t : ℂ) * I - (y : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_inv]; refine inv_anti₀ ht ?_
    have him : ((t : ℂ) * I - (y : ℂ)).im = t := by simp
    simpa [him, abs_of_pos ht] using Complex.abs_im_le_norm ((t : ℂ) * I - (y : ℂ))
  have h1 : Tendsto (fun t : ℝ ↦ (1 : ℂ) + ((t : ℂ) * I - (y : ℂ))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hsub
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_im : 0 < ((t : ℂ) * I).im := by simpa using ht
  have ht0 : (t : ℂ) * I ≠ 0 := fun h ↦ by simp [h] at ht_im
  rw [mpRightInv_eq_add_div y ht_im, add_div, div_self ht0, div_div, mul_comm ((t : ℂ) * I - _),
    ← div_div, div_self ht0, one_div]

private theorem one_div_mem_uhpTruncCone_of_im_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {w : ℂ} (hw_im : w.im < 0) (hw_cone : |w.re| < α * (-w.im))
    (hw_norm : ‖w‖ < (β * (α + 1))⁻¹) :
    1 / w ∈ uhpTruncCone α β := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hnsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hnorm_lt : ‖w‖ < (α + 1) * (-w.im) := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = |w.re| + (-w.im) := by rw [abs_of_neg hw_im]
      _ < (α + 1) * (-w.im) := by linarith
  have hβ_lt : β < (1 / w).im := by
    rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, lt_div_iff₀ (sq_pos_of_pos hnorm_pos)]
    have hmul : β * ‖w‖ < (α + 1)⁻¹ := by
      have h := mul_lt_mul_of_pos_left hw_norm hβ
      rwa [mul_inv_rev, mul_comm (α + 1)⁻¹ β⁻¹, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h
    calc β * ‖w‖ ^ 2 = (β * ‖w‖) * ‖w‖ := by ring
      _ < (α + 1)⁻¹ * ((α + 1) * (-w.im)) :=
          mul_lt_mul' hmul.le hnorm_lt (norm_nonneg w) (by positivity)
      _ = -w.im := by field_simp [show α + 1 ≠ 0 by linarith]
  refine mem_uhpTruncCone_iff.mpr ⟨hβ_lt, ?_⟩
  rw [one_div, Complex.inv_re, Complex.inv_im, abs_div, abs_of_pos hnsq_pos]
  calc |w.re| / Complex.normSq w
      < (α * (-w.im)) / Complex.normSq w := div_lt_div_of_pos_right hw_cone hnsq_pos
    _ = α * (-w.im / Complex.normSq w) := by ring

private theorem div_mem_uhpTruncCone_of_pos {a α β : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : z ∈ uhpTruncCone α (a * β)) :
    z / (a : ℂ) ∈ uhpTruncCone α β := by
  have hz' := mem_uhpTruncCone_iff.mp hz
  have him : (z / (a : ℂ)).im = z.im / a := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]; ring
  have hre : (z / (a : ℂ)).re = z.re / a := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
  refine mem_uhpTruncCone_iff.mpr ⟨by rw [him, lt_div_iff₀ ha]; linarith [hz'.1], ?_⟩
  rw [hre, him, abs_div, abs_of_pos ha, mul_div_assoc', div_lt_div_iff_of_pos_right ha]
  exact hz'.2

end RightInverseHelpers

section Transforms

/-- **Voiculescu transform of `TauCeti.Probability.marchenkoPastur`**: for `y : ℝ≥0` and any
Stolz aperture `α > 0`, `φ_{MP_y}(z) = (1 - y / z)⁻¹` on a sufficiently high truncated Stolz
cone `uhpTruncCone α β`. -/
theorem voiculescuTransform_marchenkoPastur (y : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (TauCeti.Probability.marchenkoPastur y) z = (1 - (y : ℂ) / z)⁻¹ := by
  obtain ⟨β', _, hβ', hEq⟩ := voiculescuTransform_eq_of_recipCauchyTransform_comp_eq
    (TauCeti.Probability.marchenkoPastur y) (H := mpRightInv y) (β := (y : ℝ) + 1) hα
    (differentiableOn_mpRightInv y (by positivity))
    (fun z hz ↦ recipCauchyTransform_mpRightInv
      ((by positivity : (0 : ℝ) ≤ (y : ℝ) + 1).trans_lt (mem_uhpTruncCone_iff.mp hz).1)
      (lt_normSq_sub_of_add_one_lt (mem_uhpTruncCone_iff.mp hz).1))
    (tendsto_mpRightInv_div_mul_I y)
  refine ⟨β', hβ', fun z hz ↦ ?_⟩
  rw [hEq z hz, mpRightInv]
  ring

/-- **Voiculescu transform of `marchenkoPasturMeasure`**: for `0 ≤ q` and `α > 0`,
`φ_{μ_{MP, q}}(z) = (1 - q / z)⁻¹` on a sufficiently high truncated Stolz cone. -/
theorem voiculescuTransform_marchenkoPasturMeasure {q : ℝ} (hq : 0 ≤ q) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (marchenkoPasturMeasure q) z = (1 - (q : ℂ) / z)⁻¹ := by
  rw [marchenkoPasturMeasure_eq_marchenkoPastur hq]
  exact voiculescuTransform_marchenkoPastur ⟨q, hq⟩ hα

/-- **Free $R$-transform of `marchenkoPasturMeasure` (inverted-cone form)**: for `0 ≤ q` and
`α > 0`, `R_{μ_{MP, q}}(w) = (1 - q * w)⁻¹` whenever `1 / w ∈ uhpTruncCone α β`. -/
theorem rTransform_marchenkoPasturMeasure_of_one_div_mem {q : ℝ} (hq : 0 ≤ q) {α : ℝ}
    (hα : 0 < α) :
    ∃ β > 0, ∀ w : ℂ, 1 / w ∈ uhpTruncCone α β →
      rTransform (marchenkoPasturMeasure q) w = (1 - (q : ℂ) * w)⁻¹ := by
  obtain ⟨β, hβ, hφ⟩ := voiculescuTransform_marchenkoPasturMeasure hq hα
  refine ⟨β, hβ, fun w hw ↦ ?_⟩
  rw [rTransform_def, hφ (1 / w) hw, div_div_eq_mul_div, div_one]

/-- **Free $R$-transform of `marchenkoPasturMeasure`**: for `0 ≤ q` and `α > 0`,
`R_{μ_{MP, q}}(w) = (1 - q * w)⁻¹` on a small lower-half-plane Stolz neighborhood. -/
theorem rTransform_marchenkoPasturMeasure {q : ℝ} (hq : 0 ≤ q) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ w : ℂ, w.im < 0 → |w.re| < α * (-w.im) → ‖w‖ < δ →
      rTransform (marchenkoPasturMeasure q) w = (1 - (q : ℂ) * w)⁻¹ := by
  obtain ⟨β, hβ, hR⟩ := rTransform_marchenkoPasturMeasure_of_one_div_mem hq hα
  exact ⟨(β * (α + 1))⁻¹, by positivity, fun w hw_im hw_cone hw_norm ↦
    hR w (one_div_mem_uhpTruncCone_of_im_neg hα hβ hw_im hw_cone hw_norm)⟩

/-- **Free $R$-transform of `marchenkoPasturMeasure` along imaginary reciprocals**: for `0 ≤ q`,
`R_{μ_{MP, q}}((y * I)⁻¹) = (1 - q * (y * I)⁻¹)⁻¹` for sufficiently large `y : ℝ`. -/
theorem rTransform_marchenkoPasturMeasure_inv_mul_I {q : ℝ} (hq : 0 ≤ q) :
    ∃ β > 0, ∀ y : ℝ, β < y →
      rTransform (marchenkoPasturMeasure q) (((y : ℂ) * I)⁻¹) =
        (1 - (q : ℂ) * ((y : ℂ) * I)⁻¹)⁻¹ := by
  obtain ⟨β, hβ, hφ⟩ := voiculescuTransform_marchenkoPasturMeasure hq one_pos
  refine ⟨β, hβ, fun y hy ↦ ?_⟩
  rw [rTransform_inv, hφ _ (mul_I_mem_uhpTruncCone one_pos (hβ.trans hy) hy), div_eq_mul_inv]

/-- **Voiculescu transform of a positively scaled Marchenko–Pastur law**: for `0 ≤ q`, `0 < a`,
and `α > 0`, `φ_{(μ_{MP, q})_*(a ·)}(z) = a * (1 - q * a / z)⁻¹` on a truncated Stolz cone. -/
theorem voiculescuTransform_marchenkoPasturMeasure_map_mul {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a)
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform ((marchenkoPasturMeasure q).map (fun x : ℝ ↦ a * x)) z =
        (a : ℂ) * (1 - (q * a : ℂ) / z)⁻¹ := by
  have : IsProbabilityMeasure (marchenkoPasturMeasure q) :=
    isProbabilityMeasure_marchenkoPasturMeasure hq
  obtain ⟨β₁, hβ₁, hscale⟩ := voiculescuTransform_map_mul_pos (marchenkoPasturMeasure q) ha hα
  obtain ⟨β₂, hβ₂, hmp⟩ := voiculescuTransform_marchenkoPasturMeasure hq hα
  let β := max β₁ (a * β₂)
  have hβ : 0 < β := lt_max_of_lt_left hβ₁
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hz₁ := uhpTruncCone_mono le_rfl (le_max_left β₁ (a * β₂)) hβ.le hz
  have hz₂ := uhpTruncCone_mono le_rfl (le_max_right β₁ (a * β₂)) hβ.le hz
  rw [hscale z hz₁, hmp (z / (a : ℂ)) (div_mem_uhpTruncCone_of_pos ha hz₂)]
  rw [div_div_eq_mul_div, ← Complex.ofReal_mul]

/-- **Free $R$-transform of a positively scaled Marchenko–Pastur law**: for `0 ≤ q`, `0 < a`,
and `α > 0`, `R_{(μ_{MP, q})_*(a ·)}(w) = a * (1 - q * a * w)⁻¹` on a small lower-half-plane
Stolz neighborhood. -/
theorem rTransform_marchenkoPasturMeasure_map_mul {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a)
    {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ w : ℂ, w.im < 0 → |w.re| < α * (-w.im) → ‖w‖ < δ →
      rTransform ((marchenkoPasturMeasure q).map (fun x : ℝ ↦ a * x)) w =
        (a : ℂ) * (1 - (q * a : ℂ) * w)⁻¹ := by
  obtain ⟨β, hβ, hφ⟩ := voiculescuTransform_marchenkoPasturMeasure_map_mul hq ha hα
  refine ⟨(β * (α + 1))⁻¹, by positivity, fun w hw_im hw_cone hw_norm ↦ ?_⟩
  rw [rTransform_def, hφ (1 / w) (one_div_mem_uhpTruncCone_of_im_neg hα hβ hw_im hw_cone hw_norm),
    div_div_eq_mul_div, div_one]

/-- **Voiculescu transform of `μ ⊞ μ_{MP, q}`**: for any probability measure `μ` on `ℝ`, `0 ≤ q`,
and `α > 0`, `φ_{μ ⊞ μ_{MP, q}}(z) = φ_μ(z) + (1 - q / z)⁻¹` on a truncated Stolz cone. -/
theorem voiculescuTransform_freeAddConv_marchenkoPastur (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (freeAddConv μ (marchenkoPasturMeasure q)) z =
        voiculescuTransform μ z + (1 - (q : ℂ) / z)⁻¹ := by
  have : IsProbabilityMeasure (marchenkoPasturMeasure q) :=
    isProbabilityMeasure_marchenkoPasturMeasure hq
  obtain ⟨β₁, hβ₁, hadd⟩ := voiculescuTransform_freeAddConv μ (marchenkoPasturMeasure q) hα
  obtain ⟨β₂, hβ₂, hmp⟩ := voiculescuTransform_marchenkoPasturMeasure hq hα
  let β := max β₁ β₂
  have hβ : 0 < β := lt_max_of_lt_left hβ₁
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  rw [hadd z (uhpTruncCone_mono le_rfl (le_max_left _ _) hβ.le hz),
    hmp z (uhpTruncCone_mono le_rfl (le_max_right _ _) hβ.le hz)]

/-- **Voiculescu transform of `μ ⊞ (μ_{MP, q})_*(a ·)`**: for any probability measure `μ` on `ℝ`,
`0 ≤ q`, `0 < a`, and `α > 0`,
`φ_{μ ⊞ (μ_{MP, q})_*(a ·)}(z) = φ_μ(z) + a * (1 - q * a / z)⁻¹` on a truncated Stolz cone. -/
theorem voiculescuTransform_freeAddConv_marchenkoPastur_map_mul (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (freeAddConv μ ((marchenkoPasturMeasure q).map (fun x : ℝ ↦ a * x))) z =
        voiculescuTransform μ z + (a : ℂ) * (1 - (q * a : ℂ) / z)⁻¹ := by
  have : IsProbabilityMeasure (marchenkoPasturMeasure q) :=
    isProbabilityMeasure_marchenkoPasturMeasure hq
  have : IsProbabilityMeasure ((marchenkoPasturMeasure q).map (fun x : ℝ ↦ a * x)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul a) .univ]; simp⟩
  obtain ⟨β₁, hβ₁, hadd⟩ :=
    voiculescuTransform_freeAddConv μ ((marchenkoPasturMeasure q).map (fun x : ℝ ↦ a * x)) hα
  obtain ⟨β₂, hβ₂, hmp⟩ := voiculescuTransform_marchenkoPasturMeasure_map_mul hq ha hα
  let β := max β₁ β₂
  have hβ : 0 < β := lt_max_of_lt_left hβ₁
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  rw [hadd z (uhpTruncCone_mono le_rfl (le_max_left _ _) hβ.le hz),
    hmp z (uhpTruncCone_mono le_rfl (le_max_right _ _) hβ.le hz)]

/-- **Free $R$-transform of `μ ⊞ (μ_{MP, q})_*(a ·)`**: for any probability measure `μ` on `ℝ`,
`0 ≤ q`, `0 < a`, and `α > 0`,
`R_{μ ⊞ (μ_{MP, q})_*(a ·)}(w) = R_μ(w) + a * (1 - q * a * w)⁻¹` on a small lower-half-plane
Stolz neighborhood. -/
theorem rTransform_freeAddConv_marchenkoPastur_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ w : ℂ, w.im < 0 → |w.re| < α * (-w.im) → ‖w‖ < δ →
      rTransform (freeAddConv μ ((marchenkoPasturMeasure q).map (fun x : ℝ ↦ a * x))) w =
        rTransform μ w + (a : ℂ) * (1 - (q * a : ℂ) * w)⁻¹ := by
  obtain ⟨β, hβ, hφ⟩ := voiculescuTransform_freeAddConv_marchenkoPastur_map_mul μ hq ha hα
  refine ⟨(β * (α + 1))⁻¹, by positivity, fun w hw_im hw_cone hw_norm ↦ ?_⟩
  have h1w := one_div_mem_uhpTruncCone_of_im_neg hα hβ hw_im hw_cone hw_norm
  rw [rTransform_def, rTransform_def, hφ (1 / w) h1w, div_div_eq_mul_div, div_one]

end Transforms

section BaseCasesAndWitnesses

/-- At `q = 0`, `marchenkoPasturMeasure 0 = Measure.dirac 1` has constant Voiculescu transform `1`
on `uhpTruncCone α 4`. -/
theorem voiculescuTransform_marchenkoPasturMeasure_zero {α : ℝ} {z : ℂ}
    (hz : z ∈ uhpTruncCone α 4) :
    voiculescuTransform (marchenkoPasturMeasure 0) z = 1 := by
  have hz1 : 4 < z.im := (mem_uhpTruncCone_iff.mp hz).1
  have him : 0 < z.im := (by norm_num : (0 : ℝ) < 4).trans hz1
  rw [marchenkoPasturMeasure_zero, voiculescuTransform_dirac 1 him (by simpa using hz1.le),
    Complex.ofReal_one]

/-- Free additive convolution with `marchenkoPasturMeasure 0 = Measure.dirac 1` shifts `μ` by
`+ 1`. -/
theorem freeAddConv_marchenkoPasturMeasure_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    freeAddConv μ (marchenkoPasturMeasure 0) = μ.map (fun x : ℝ ↦ x + 1) := by
  rw [marchenkoPasturMeasure_zero, freeAddConv_dirac]

/-- Free additive convolution with `(marchenkoPasturMeasure 0).map (fun x ↦ a * x)` shifts `μ` by
`+ a`. -/
theorem freeAddConv_marchenkoPasturMeasure_zero_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) :
    freeAddConv μ ((marchenkoPasturMeasure 0).map (fun x : ℝ ↦ a * x)) =
      μ.map (fun x : ℝ ↦ x + a) := by
  rw [marchenkoPasturMeasure_zero, Measure.map_dirac' (measurable_const_mul a), mul_one,
    freeAddConv_dirac]

/-- Non-degenerate concrete evaluation at `q = 1`: along `t * I` (`4 ≤ t`),
`φ_{μ_{MP, 1}}(t * I) = (1 - (t * I)⁻¹)⁻¹`. -/
theorem voiculescuTransform_marchenkoPasturMeasure_one_mul_I {t : ℝ} (ht : 4 ≤ t) :
    voiculescuTransform (marchenkoPasturMeasure 1) ((t : ℂ) * I) =
      (1 - ((t : ℂ) * I)⁻¹)⁻¹ := by
  let z : ℂ := (t : ℂ) * I
  have hz_re : z.re = 0 := by simp [z]
  have hz_im : z.im = t := by simp [z]
  have hz_pos : 0 < z.im := by rw [hz_im]; linarith
  have hz_ge : ((1 : ℝ≥0) : ℝ) + 1 < z.im := by rw [hz_im]; norm_num; linarith
  have hnorm_sq : Complex.normSq z ≤ Complex.normSq (z - (1 : ℂ)) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, hz_re, hz_im]
    nlinarith
  have hnorm_le : ‖z‖ ≤ ‖z - (1 : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt hnorm_sq
  have hzy : z - (1 : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_im_pos hz_pos
  have hball : mpRightInv 1 z ∈ Metric.closedBall z (z.im / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, mpRightInv_eq_add_div 1 hz_pos, add_sub_cancel_left,
      NNReal.coe_one, Complex.ofReal_one, norm_div]
    have hdiv_le : ‖z‖ / ‖z - (1 : ℂ)‖ ≤ 1 :=
      (div_le_one (norm_pos_iff.mpr hzy)).mpr hnorm_le
    exact hdiv_le.trans (by rw [hz_im]; linarith)
  have hu : ∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧
      recipCauchyTransform (TauCeti.Probability.marchenkoPastur 1) w = z := by
    refine ⟨mpRightInv 1 z, ⟨hball, recipCauchyTransform_mpRightInv hz_pos
      (lt_normSq_sub_of_add_one_lt hz_ge)⟩, fun w ⟨hw_ball, hw_eq⟩ ↦ ?_⟩
    have hw_im : 0 < w.im := by
      have him_abs : |w.im - z.im| ≤ z.im / 4 :=
        (Complex.abs_im_le_norm (w - z)).trans ((dist_eq_norm w z).symm.trans_le hw_ball)
      linarith [(abs_le.mp him_abs).1]
    exact eq_mpRightInv_of_recipCauchyTransform_eq hz_pos hw_im hw_eq
  rw [← NNReal.coe_one, marchenkoPasturMeasure_coe_nnreal, voiculescuTransform_def,
    recipCauchyInv_eq_of_mem_closedBall hz_pos hu hball
      (recipCauchyTransform_mpRightInv hz_pos (lt_normSq_sub_of_add_one_lt hz_ge)), mpRightInv]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_div]
  ring

/-- Non-degenerate concrete evaluation of the $R$-transform at `q = 1`: along `(t * I)⁻¹`
(`4 ≤ t`), `R_{μ_{MP, 1}}((t * I)⁻¹) = (1 - (t * I)⁻¹)⁻¹`. -/
theorem rTransform_marchenkoPasturMeasure_one_inv_mul_I {t : ℝ} (ht : 4 ≤ t) :
    rTransform (marchenkoPasturMeasure 1) (((t : ℂ) * I)⁻¹) = (1 - ((t : ℂ) * I)⁻¹)⁻¹ := by
  rw [rTransform_inv, voiculescuTransform_marchenkoPasturMeasure_one_mul_I ht]

end BaseCasesAndWitnesses

end ProbabilityTheory
