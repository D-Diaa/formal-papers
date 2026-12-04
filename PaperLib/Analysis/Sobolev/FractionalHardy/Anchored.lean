/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalHardy.UnitHardy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Scaled, Anchored, and Sharp Fractional Poincaré–Hardy Inequalities

This module scales and reflects the unit-interval dyadic estimate from
`PaperLib.Analysis.Sobolev.FractionalHardy.UnitHardy` to obtain the general anchored
fractional Poincaré–Hardy inequality on `(a, b)` for any anchor `x₀ ∈ [a, b]`
(`exists_lintegral_div_rpow_le_fracEnergy_of_mem_Icc`), its real Bochner `IntegrableOn` / `∫`
corollary (`exists_integral_div_rpow_le_of_mem_Icc`), and concrete positive and sharpness
witnesses at `β * p = 1/2 < 1` vs. `β * p = 4/3 ≥ 1`.

## Main declarations

* `MeasureTheory.exists_lintegral_div_rpow_le_fracEnergy_of_mem_Icc`
* `MeasureTheory.exists_integral_div_rpow_le_of_mem_Icc`
* `MeasureTheory.fracEnergyOn_id_Ioo_zero_one_lt_top`
* `MeasureTheory.lintegral_id_sub_half_sq_div_rpow_lt_top`
* `MeasureTheory.lintegral_id_sub_half_rpow_div_rpow_eq_top`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal Interval

/-! ### Affine Scaling, Reflection, and Anchored Fractional Poincaré–Hardy Inequalities -/

section AnchoredHardy

private lemma map_volume_restrict_add_mul {a L : ℝ} (hL : 0 < L) :
    Measure.map (fun τ ↦ a + L * τ) (volume.restrict (Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal L⁻¹ • volume.restrict (Ioo a (a + L)) := by
  have hmp_add : MeasurePreserving (a + ·) volume volume := measurePreserving_add_left volume a
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.restrict_apply ((by fun_prop : Measurable fun τ : ℝ ↦ a + L * τ) hs),
    smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hpre : (fun τ ↦ a + L * τ) ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
      (L * ·) ⁻¹' ((a + ·) ⁻¹' (s ∩ Ioo a (a + L))) := by
    ext τ
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨hsτ, h0, h1⟩; exact ⟨hsτ, by nlinarith, by nlinarith⟩
    · rintro ⟨hsτ, ha, hb⟩; exact ⟨hsτ, by nlinarith, by nlinarith⟩
  rw [hpre, Real.volume_preimage_mul_left hL.ne', abs_of_pos (inv_pos.mpr hL),
    hmp_add.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]

private lemma measurePreserving_volume_sub_left (c : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t) volume volume := by
  have hneg : MeasurePreserving (fun t : ℝ ↦ (-1 : ℝ) * t) volume volume := by
    refine ⟨measurable_const_mul _, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_mul _) hs,
      Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hcomp : (fun t : ℝ ↦ c - t) = (c + ·) ∘ fun t : ℝ ↦ (-1 : ℝ) * t := by
    ext t
    simp [sub_eq_add_neg]
  rw [hcomp]
  exact (measurePreserving_add_left volume c).comp hneg

private lemma map_volume_restrict_sub_left {a b : ℝ} :
    Measure.map (fun t ↦ a + b - t) (volume.restrict (Ioo a b)) = volume.restrict (Ioo a b) := by
  have hmp : MeasurePreserving (fun t ↦ a + b - t) volume volume :=
    measurePreserving_volume_sub_left (a + b)
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.restrict_apply ((by fun_prop : Measurable fun t : ℝ ↦ a + b - t) hs),
    Measure.restrict_apply hs]
  have hpre : (fun t ↦ a + b - t) ⁻¹' s ∩ Ioo a b =
      (fun t ↦ a + b - t) ⁻¹' (s ∩ Ioo a b) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨hst, hat, htb⟩; exact ⟨hst, by linarith, by linarith⟩
    · rintro ⟨hst, hat, htb⟩; exact ⟨hst, by linarith, by linarith⟩
  rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]

private lemma setLIntegral_inv_rpow_Ioo {L e : ℝ} (hL : 0 < L) (he_lt : e < 1) :
    ∫⁻ s in Ioo 0 L, (‖s‖ₑ ^ e)⁻¹ = ENNReal.ofReal (L ^ (1 - e) / (1 - e)) := by
  have h1e : 0 < 1 - e := sub_pos.mpr he_lt
  have hcongr : ∫⁻ s in Ioo 0 L, (‖s‖ₑ ^ e)⁻¹ =
      ∫⁻ s in Ioo 0 L, ENNReal.ofReal (s ^ (-e)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hs.1, ENNReal.ofReal_rpow_of_pos hs.1,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hs.1 _), ← Real.rpow_neg hs.1.le]
  have hint_ioo : IntegrableOn (fun s : ℝ ↦ s ^ (-e)) (Ioo 0 L) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_ioo
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg hs.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    integral_rpow (Or.inl (by linarith))]
  have hexp : -e + 1 = 1 - e := by ring
  rw [hexp, Real.zero_rpow h1e.ne', sub_zero]

private lemma avg_osc_subinterval_le {a b c d α p : ℝ} (hcd : c < d) (hab : a < b)
    (hsub : Ioo c d ⊆ Ioo a b) (hp : 1 ≤ p) (hker : 0 ≤ 1 + α * p)
    {v : ℝ → ℝ} (hv_sub : IntegrableOn v (Ioo c d)) (hv : IntegrableOn v (Ioo a b)) :
    ‖(⨍ t in Ioo c d, v t) - (⨍ s in Ioo a b, v s)‖ₑ ^ p ≤
      ENNReal.ofReal ((b - a) ^ (1 + α * p) / ((d - c) * (b - a))) *
        fracEnergyOn α p (Ioo a b) v := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hL : 0 < b - a := sub_pos.mpr hab
  have hLsub : 0 < d - c := sub_pos.mpr hcd
  have hVsub_0 : volume (Ioo c d) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr hLsub).ne'
  have hVsub_t : volume (Ioo c d) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hV_0 : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr hL).ne'
  have hV_t : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have havg := enorm_setAverage_sub_setAverage_rpow_le hp measurableSet_Ioo hVsub_0 hVsub_t
    hV_0 hV_t hv_sub hv
  have hc_top : ENNReal.ofReal (b - a) ^ (1 + α * p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hker ENNReal.ofReal_ne_top
  have hker_bd : ∫⁻ t in Ioo c d, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ p ≤
      ENNReal.ofReal (b - a) ^ (1 + α * p) * fracEnergyOn α p (Ioo a b) v := by
    rw [fracEnergyOn_def, intervalFracEnergy_def, ← lintegral_const_mul' _ _ hc_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
      (lintegral_mono_set hsub)
    rw [← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have ht' := hsub ht
    have hts : ‖t - s‖ ≤ b - a := by
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> linarith [ht'.1, ht'.2, hs.1, hs.2]
    exact enorm_rpow_le_diam_mul_kernel hL hker hp_pos hts
  have hcoef : (volume (Ioo c d))⁻¹ * (volume (Ioo a b))⁻¹ * ENNReal.ofReal (b - a) ^ (1 + α * p) =
      ENNReal.ofReal ((b - a) ^ (1 + α * p) / ((d - c) * (b - a))) := by
    rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_inv_of_pos hLsub,
      ← ENNReal.ofReal_inv_of_pos hL, ENNReal.ofReal_rpow_of_pos hL,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  calc
    ‖(⨍ t in Ioo c d, v t) - (⨍ s in Ioo a b, v s)‖ₑ ^ p
        ≤ (volume (Ioo c d))⁻¹ * (volume (Ioo a b))⁻¹ *
            ∫⁻ t in Ioo c d, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ p := havg
    _ ≤ (volume (Ioo c d))⁻¹ * (volume (Ioo a b))⁻¹ *
          (ENNReal.ofReal (b - a) ^ (1 + α * p) * fracEnergyOn α p (Ioo a b) v) := by gcongr
    _ = ENNReal.ofReal ((b - a) ^ (1 + α * p) / ((d - c) * (b - a))) *
          fracEnergyOn α p (Ioo a b) v := by rw [← mul_assoc, hcoef]

private lemma exists_lintegral_div_rpow_le_fracEnergy_left {a b α p β : ℝ} (hab : a < b)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 1 < p) (hβ₀ : 0 ≤ β) (hβα : β < α) (hβp : β * p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ → ℝ}, IntegrableOn v (Ioo a b) →
      ∫⁻ t in Ioo a b, ‖v t - ⨍ s in Ioo a b, v s‖ₑ ^ p / ‖t - a‖ₑ ^ (β * p) ≤
        ENNReal.ofReal C * fracEnergyOn α p (Ioo a b) v := by
  obtain ⟨C₀, hC₀_pos, hunit⟩ :=
    exists_lintegral_div_rpow_le_fracEnergy_unit hα₀ hα₁ hp hβ₀ hβα hβp
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hL_enorm : ‖L‖ₑ = ENNReal.ofReal L := by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hL]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine ⟨C₀ * L ^ ((α - β) * p), by positivity, fun {v} hv ↦ ?_⟩
  let φ : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.mulLeft₀ L hL.ne').trans (Homeomorph.addLeft a)).toMeasurableEquiv
  have hφ_apply : ∀ τ, φ τ = a + L * τ := fun _ ↦ rfl
  have hφ_fun : (⇑φ : ℝ → ℝ) = fun τ ↦ a + L * τ := funext hφ_apply
  have hmap : Measure.map φ (volume.restrict (Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal L⁻¹ • volume.restrict (Ioo a b) := by
    have hab_eq : a + L = b := by dsimp only [L]; ring
    rw [hφ_fun, ← hab_eq]
    exact map_volume_restrict_add_mul hL
  let w : ℝ → ℝ := fun τ ↦ v (φ τ)
  have hw_int : IntegrableOn w (Ioo 0 1) := by
    have hv_map : Integrable v (Measure.map φ (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have hv' : Integrable v (ENNReal.ofReal L⁻¹ • volume.restrict (Ioo a b)) :=
        hv.smul_measure ENNReal.ofReal_ne_top
      rwa [← hmap] at hv'
    exact φ.measurableEmbedding.integrable_map_iff.mp hv_map
  have hw_avg : ⨍ τ in Ioo (0 : ℝ) 1, w τ = ⨍ t in Ioo a b, v t := by
    have hint_eq : ∫ τ in Ioo (0 : ℝ) 1, w τ = L⁻¹ * ∫ t in Ioo a b, v t := by
      rw [← φ.measurableEmbedding.integral_map, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_pos.mpr hL).le, smul_eq_mul]
    rw [setAverage_eq, setAverage_eq, Measure.real_def, Measure.real_def,
      Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr zero_lt_one).le, sub_zero, inv_one, one_smul,
      hint_eq, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  have hunit_w := hunit hw_int
  rw [hw_avg] at hunit_w
  let m : ℝ := ⨍ t in Ioo a b, v t
  have hLHS_scale :
      ∫⁻ τ in Ioo (0 : ℝ) 1, ‖w τ - m‖ₑ ^ p / ‖τ‖ₑ ^ (β * p) =
        ENNReal.ofReal L ^ (β * p - 1) *
          ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - a‖ₑ ^ (β * p) := by
    have hpre_fun : ∀ τ, ‖w τ - m‖ₑ ^ p / ‖τ‖ₑ ^ (β * p) =
        ENNReal.ofReal L ^ (β * p) * (‖v (φ τ) - m‖ₑ ^ p / ‖φ τ - a‖ₑ ^ (β * p)) := by
      intro τ
      have hdiff : φ τ - a = L * τ := by rw [hφ_apply]; ring
      dsimp only [w]
      rw [hdiff, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hβ₀ hp_pos.le), hL_enorm]
      have hc_pos : 0 < ENNReal.ofReal L ^ (β * p) :=
        ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hL) ENNReal.ofReal_ne_top
      have hc_top : ENNReal.ofReal L ^ (β * p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hβ₀ hp_pos.le) ENNReal.ofReal_ne_top
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hc_pos.ne') (Or.inl hc_top),
        mul_left_comm _ (ENNReal.ofReal L ^ (β * p))⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel hc_pos.ne' hc_top, one_mul]
    simp_rw [hpre_fun]
    have hexp1 : β * p + -1 = β * p - 1 := by ring
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hβ₀ hp_pos.le)
      ENNReal.ofReal_ne_top), ← MeasureTheory.lintegral_map_equiv
      (fun t ↦ ‖v t - m‖ₑ ^ p / ‖t - a‖ₑ ^ (β * p)) φ,
      hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hL,
      ← ENNReal.rpow_neg_one (ENNReal.ofReal L),
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top, hexp1]
  have hRHS_scale :
      fracEnergyOn α p (Ioo (0 : ℝ) 1) w =
        ENNReal.ofReal L ^ (α * p - 1) * fracEnergyOn α p (Ioo a b) v := by
    have hker : 0 ≤ 1 + α * p := by positivity
    have hpre_fun : ∀ τ σ,
        ‖w τ - w σ‖ₑ ^ p / ‖τ - σ‖ₑ ^ (1 + α * p) =
          ENNReal.ofReal L ^ (1 + α * p) *
            (‖v (φ τ) - v (φ σ)‖ₑ ^ p / ‖φ τ - φ σ‖ₑ ^ (1 + α * p)) := by
      intro τ σ
      have hdiff : φ τ - φ σ = L * (τ - σ) := by rw [hφ_apply, hφ_apply]; ring
      dsimp only [w]
      rw [hdiff, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hker, hL_enorm]
      have hc_pos : 0 < ENNReal.ofReal L ^ (1 + α * p) :=
        ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hL) ENNReal.ofReal_ne_top
      have hc_top : ENNReal.ofReal L ^ (1 + α * p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hker ENNReal.ofReal_ne_top
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hc_pos.ne') (Or.inl hc_top),
        mul_left_comm _ (ENNReal.ofReal L ^ (1 + α * p))⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel hc_pos.ne' hc_top, one_mul]
    rw [fracEnergyOn_def, intervalFracEnergy_def, fracEnergyOn_def, intervalFracEnergy_def]
    simp_rw [hpre_fun]
    have hc_top : ENNReal.ofReal L ^ (1 + α * p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hker ENNReal.ofReal_ne_top
    have hinner : ∀ τ : ℝ,
        (∫⁻ σ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal L ^ (1 + α * p) *
            (‖v (φ τ) - v (φ σ)‖ₑ ^ p / ‖φ τ - φ σ‖ₑ ^ (1 + α * p))) =
          ENNReal.ofReal L ^ (α * p) *
            ∫⁻ s in Ioo a b, ‖v (φ τ) - v s‖ₑ ^ p / ‖φ τ - s‖ₑ ^ (1 + α * p) := by
      intro τ
      have hexp2 : 1 + α * p + -1 = α * p := by ring
      rw [lintegral_const_mul' _ _ hc_top, ← MeasureTheory.lintegral_map_equiv
        (fun s ↦ ‖v (φ τ) - v s‖ₑ ^ p / ‖φ τ - s‖ₑ ^ (1 + α * p)) φ,
        hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hL,
        ← ENNReal.rpow_neg_one (ENNReal.ofReal L),
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top, hexp2]
    simp_rw [hinner]
    have hexp3 : α * p + -1 = α * p - 1 := by ring
    rw [lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top),
      ← MeasureTheory.lintegral_map_equiv
        (fun t ↦ ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) φ,
      hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hL,
      ← ENNReal.rpow_neg_one (ENNReal.ofReal L),
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top, hexp3]
  rw [hLHS_scale, hRHS_scale] at hunit_w
  have hL_cancel : ENNReal.ofReal L ^ (1 - β * p) * ENNReal.ofReal L ^ (β * p - 1) = 1 := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top]
    have h0 : (1 - β * p) + (β * p - 1) = 0 := by ring
    rw [h0, ENNReal.rpow_zero]
  have hL_comb :
      ENNReal.ofReal L ^ (1 - β * p) * (ENNReal.ofReal C₀ * ENNReal.ofReal L ^ (α * p - 1)) =
        ENNReal.ofReal (C₀ * L ^ ((α - β) * p)) := by
    rw [mul_left_comm, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul hC₀_pos.le, ENNReal.ofReal_rpow_of_pos hL]
    congr 3; ring
  calc
    ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - a‖ₑ ^ (β * p)
        = ENNReal.ofReal L ^ (1 - β * p) * (ENNReal.ofReal L ^ (β * p - 1) *
            ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - a‖ₑ ^ (β * p)) := by
          rw [← mul_assoc, hL_cancel, one_mul]
    _ ≤ ENNReal.ofReal L ^ (1 - β * p) * (ENNReal.ofReal C₀ *
          (ENNReal.ofReal L ^ (α * p - 1) * fracEnergyOn α p (Ioo a b) v)) := by gcongr
    _ = ENNReal.ofReal (C₀ * L ^ ((α - β) * p)) * fracEnergyOn α p (Ioo a b) v := by
          rw [← mul_assoc (ENNReal.ofReal C₀), ← mul_assoc, hL_comb]

private lemma exists_lintegral_div_rpow_le_fracEnergy_right {a b α p β : ℝ} (hab : a < b)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 1 < p) (hβ₀ : 0 ≤ β) (hβα : β < α) (hβp : β * p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ → ℝ}, IntegrableOn v (Ioo a b) →
      ∫⁻ t in Ioo a b, ‖v t - ⨍ s in Ioo a b, v s‖ₑ ^ p / ‖t - b‖ₑ ^ (β * p) ≤
        ENNReal.ofReal C * fracEnergyOn α p (Ioo a b) v := by
  obtain ⟨C, hC_pos, hleft⟩ :=
    exists_lintegral_div_rpow_le_fracEnergy_left hab hα₀ hα₁ hp hβ₀ hβα hβp
  refine ⟨C, hC_pos, fun {v} hv ↦ ?_⟩
  let ψ : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft (a + b)).toMeasurableEquiv
  have hψ_apply : ∀ t, ψ t = a + b - t := fun _ ↦ rfl
  have hψ_fun : (⇑ψ : ℝ → ℝ) = fun t ↦ a + b - t := funext hψ_apply
  have hmap : Measure.map ψ (volume.restrict (Ioo a b)) = volume.restrict (Ioo a b) := by
    rw [hψ_fun]
    exact map_volume_restrict_sub_left
  let w : ℝ → ℝ := fun t ↦ v (ψ t)
  have hw_int : IntegrableOn w (Ioo a b) := by
    have hv' : Integrable v (Measure.map ψ (volume.restrict (Ioo a b))) := by rwa [hmap]
    exact ψ.measurableEmbedding.integrable_map_iff.mp hv'
  have hw_avg : ⨍ t in Ioo a b, w t = ⨍ t in Ioo a b, v t := by
    rw [setAverage_eq, setAverage_eq, ← ψ.measurableEmbedding.integral_map, hmap]
  let m : ℝ := ⨍ s in Ioo a b, v s
  have hLHS :
      ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - b‖ₑ ^ (β * p) =
        ∫⁻ s in Ioo a b, ‖w s - ⨍ r in Ioo a b, w r‖ₑ ^ p / ‖s - a‖ₑ ^ (β * p) := by
    rw [hw_avg]
    have hfun : ∀ s,
        ‖v (ψ s) - m‖ₑ ^ p / ‖ψ s - b‖ₑ ^ (β * p) =
          ‖w s - m‖ₑ ^ p / ‖s - a‖ₑ ^ (β * p) := fun s ↦ by
      have hdiff : ψ s - b = -(s - a) := by rw [hψ_apply]; ring
      dsimp only [w]
      rw [hdiff, eNorm_neg]
    calc
      ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - b‖ₑ ^ (β * p)
          = ∫⁻ s in Ioo a b, ‖v (ψ s) - m‖ₑ ^ p / ‖ψ s - b‖ₑ ^ (β * p) := by
            rw [← MeasureTheory.lintegral_map_equiv
              (fun t ↦ ‖v t - m‖ₑ ^ p / ‖t - b‖ₑ ^ (β * p)) ψ, hmap]
      _ = ∫⁻ s in Ioo a b, ‖w s - m‖ₑ ^ p / ‖s - a‖ₑ ^ (β * p) :=
            lintegral_congr hfun
  have hRHS : fracEnergyOn α p (Ioo a b) w = fracEnergyOn α p (Ioo a b) v := by
    rw [fracEnergyOn_def, intervalFracEnergy_def, fracEnergyOn_def, intervalFracEnergy_def]
    have hinner : ∀ s : ℝ,
        (∫⁻ r in Ioo a b, ‖w s - w r‖ₑ ^ p / ‖s - r‖ₑ ^ (1 + α * p)) =
          ∫⁻ t in Ioo a b, ‖v (ψ s) - v t‖ₑ ^ p / ‖ψ s - t‖ₑ ^ (1 + α * p) := by
      intro s
      have hcongr_in :
          (∫⁻ r in Ioo a b, ‖w s - w r‖ₑ ^ p / ‖s - r‖ₑ ^ (1 + α * p)) =
            ∫⁻ r in Ioo a b, ‖v (ψ s) - v (ψ r)‖ₑ ^ p / ‖ψ s - ψ r‖ₑ ^ (1 + α * p) := by
        refine lintegral_congr fun r ↦ ?_
        have hdiff : ψ s - ψ r = -(s - r) := by rw [hψ_apply, hψ_apply]; ring
        dsimp only [w]
        rw [hdiff, eNorm_neg]
      rw [hcongr_in, ← MeasureTheory.lintegral_map_equiv
        (fun t ↦ ‖v (ψ s) - v t‖ₑ ^ p / ‖ψ s - t‖ₑ ^ (1 + α * p)) ψ, hmap]
    simp_rw [hinner]
    rw [← MeasureTheory.lintegral_map_equiv
      (fun t ↦ ∫⁻ y in Ioo a b, ‖v t - v y‖ₑ ^ p / ‖t - y‖ₑ ^ (1 + α * p)) ψ, hmap]
  rw [hLHS, ← hRHS]
  exact hleft hw_int

/-- Scaled and anchored fractional Poincaré–Hardy inequality on `(a, b)` centered at any
`x₀ ∈ [a, b]`, for `0 < α < 1`, `1 < p < ∞`, `0 ≤ β < α`, and `β * p < 1`. -/
theorem exists_lintegral_div_rpow_le_fracEnergy_of_mem_Icc {a b x₀ α p β : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Icc a b)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 1 < p) (hβ₀ : 0 ≤ β) (hβα : β < α) (hβp : β * p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ → ℝ}, IntegrableOn v (Ioo a b) →
      ∫⁻ t in Ioo a b, ‖v t - ⨍ s in Ioo a b, v s‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) ≤
        ENNReal.ofReal C * fracEnergyOn α p (Ioo a b) v := by
  rcases hx₀.1.eq_or_lt with rfl | hax
  · exact exists_lintegral_div_rpow_le_fracEnergy_left hab hα₀ hα₁ hp hβ₀ hβα hβp
  rcases hx₀.2.eq_or_lt with rfl | hxb
  · exact exists_lintegral_div_rpow_le_fracEnergy_right hab hα₀ hα₁ hp hβ₀ hβα hβp
  obtain ⟨C₁, hC₁_pos, hright⟩ :=
    exists_lintegral_div_rpow_le_fracEnergy_right hax hα₀ hα₁ hp hβ₀ hβα hβp
  obtain ⟨C₂, hC₂_pos, hleft⟩ :=
    exists_lintegral_div_rpow_le_fracEnergy_left hxb hα₀ hα₁ hp hβ₀ hβα hβp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hker : 0 ≤ 1 + α * p := by positivity
  have hβp0 : 0 ≤ β * p := mul_nonneg hβ₀ hp_pos.le
  have h1βp : 0 < 1 - β * p := sub_pos.mpr hβp
  let L : ℝ := b - a
  let L₁ : ℝ := x₀ - a
  let L₂ : ℝ := b - x₀
  have hL : 0 < L := sub_pos.mpr hab
  have hL₁ : 0 < L₁ := sub_pos.mpr hax
  have hL₂ : 0 < L₂ := sub_pos.mpr hxb
  let K₁ : ℝ := L₁ ^ (1 - β * p) / (1 - β * p) * (L ^ (1 + α * p) / (L₁ * L))
  let K₂ : ℝ := L₂ ^ (1 - β * p) / (1 - β * p) * (L ^ (1 + α * p) / (L₂ * L))
  let C : ℝ := 2 ^ (p - 1) * ((C₁ + K₁) + (C₂ + K₂))
  refine ⟨C, by dsimp only [C, K₁, K₂]; positivity, fun {v} hv ↦ ?_⟩
  have hIoo_split :
      volume.restrict (Ioo a b) = volume.restrict (Ioo a x₀) + volume.restrict (Ioo x₀ b) := by
    ext s hs
    rw [Measure.restrict_apply hs, add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hdisj : Disjoint (s ∩ Ioo a x₀) (s ∩ Ioo x₀ b) := by
      rw [disjoint_left]; intro _ ht1 ht2; exact lt_asymm ht1.2.2 ht2.2.1
    have hsub1 : (s ∩ Ioo a x₀) ∪ (s ∩ Ioo x₀ b) ⊆ s ∩ Ioo a b := by
      rintro t (⟨hts, hat, htx⟩ | ⟨hts, htx, htb⟩)
      · exact ⟨hts, hat, htx.trans hxb⟩
      · exact ⟨hts, hax.trans htx, htb⟩
    have hsub2 : s ∩ Ioo a b ⊆ ((s ∩ Ioo a x₀) ∪ (s ∩ Ioo x₀ b)) ∪ ({x₀} : Set ℝ) := by
      rintro t ⟨hts, hat, htb⟩
      rcases lt_trichotomy t x₀ with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hts, hat, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hts, hgt, htb⟩)
    rw [← measure_union hdisj (hs.inter measurableSet_Ioo)]
    refine le_antisymm ?_ (measure_mono hsub1)
    calc
      volume (s ∩ Ioo a b)
          ≤ volume (((s ∩ Ioo a x₀) ∪ (s ∩ Ioo x₀ b)) ∪ ({x₀} : Set ℝ)) := measure_mono hsub2
      _ ≤ volume ((s ∩ Ioo a x₀) ∪ (s ∩ Ioo x₀ b)) + volume ({x₀} : Set ℝ) :=
            measure_union_le _ _
      _ = volume ((s ∩ Ioo a x₀) ∪ (s ∩ Ioo x₀ b)) := by simp
  have hv1 : IntegrableOn v (Ioo a x₀) := hv.mono_set (Ioo_subset_Ioo_right hxb.le)
  have hv2 : IntegrableOn v (Ioo x₀ b) := hv.mono_set (Ioo_subset_Ioo_left hax.le)
  let m := ⨍ s in Ioo a b, v s
  let m₁ := ⨍ s in Ioo a x₀, v s
  let m₂ := ⨍ s in Ioo x₀ b, v s
  have hwt_left : ∫⁻ t in Ioo a x₀, (‖t - x₀‖ₑ ^ (β * p))⁻¹ =
      ENNReal.ofReal (L₁ ^ (1 - β * p) / (1 - β * p)) := by
    let ψ : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft x₀).toMeasurableEquiv
    have hψ_fun : (⇑ψ : ℝ → ℝ) = fun t ↦ x₀ - t := funext fun _ ↦ rfl
    have hmap : Measure.map ψ (volume.restrict (Ioo 0 L₁)) = volume.restrict (Ioo a x₀) := by
      have hmp : MeasurePreserving (fun t ↦ x₀ - t) volume volume :=
        measurePreserving_volume_sub_left x₀
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, hψ_fun,
        Measure.restrict_apply ((by fun_prop : Measurable fun t : ℝ ↦ x₀ - t) hs),
        Measure.restrict_apply hs]
      have hpre : (fun t ↦ x₀ - t) ⁻¹' s ∩ Ioo 0 L₁ =
          (fun t ↦ x₀ - t) ⁻¹' (s ∩ Ioo a x₀) := by
        ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo, L₁]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]
    rw [← hmap, MeasureTheory.lintegral_map_equiv _ ψ]
    have hcongr : ∫⁻ s in Ioo 0 L₁, (‖ψ s - x₀‖ₑ ^ (β * p))⁻¹ =
        ∫⁻ s in Ioo 0 L₁, (‖s‖ₑ ^ (β * p))⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hdiff : ψ s - x₀ = -s := by simp [ψ]
      rw [hdiff, eNorm_neg]
    rw [hcongr]
    exact setLIntegral_inv_rpow_Ioo hL₁ hβp
  have hwt_right : ∫⁻ t in Ioo x₀ b, (‖t - x₀‖ₑ ^ (β * p))⁻¹ =
      ENNReal.ofReal (L₂ ^ (1 - β * p) / (1 - β * p)) := by
    let φ : ℝ ≃ᵐ ℝ := (Homeomorph.addLeft x₀).toMeasurableEquiv
    have hφ_fun : (⇑φ : ℝ → ℝ) = fun t ↦ x₀ + t := funext fun _ ↦ rfl
    have hmap : Measure.map φ (volume.restrict (Ioo 0 L₂)) = volume.restrict (Ioo x₀ b) := by
      have hmp : MeasurePreserving (fun t ↦ x₀ + t) volume volume :=
        measurePreserving_add_left volume x₀
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, hφ_fun,
        Measure.restrict_apply ((by fun_prop : Measurable fun t : ℝ ↦ x₀ + t) hs),
        Measure.restrict_apply hs]
      have hpre : (fun t ↦ x₀ + t) ⁻¹' s ∩ Ioo 0 L₂ =
          (fun t ↦ x₀ + t) ⁻¹' (s ∩ Ioo x₀ b) := by
        ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo, L₂]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]
    rw [← hmap, MeasureTheory.lintegral_map_equiv _ φ]
    have hcongr : ∫⁻ s in Ioo 0 L₂, (‖φ s - x₀‖ₑ ^ (β * p))⁻¹ =
        ∫⁻ s in Ioo 0 L₂, (‖s‖ₑ ^ (β * p))⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hdiff : φ s - x₀ = s := by simp [φ]
      rw [hdiff]
    rw [hcongr]
    exact setLIntegral_inv_rpow_Ioo hL₂ hβp
  have havg1 : ‖m₁ - m‖ₑ ^ p ≤
      ENNReal.ofReal (L ^ (1 + α * p) / (L₁ * L)) * fracEnergyOn α p (Ioo a b) v :=
    avg_osc_subinterval_le hax hab (Ioo_subset_Ioo_right hxb.le) hp.le hker hv1 hv
  have havg2 : ‖m₂ - m‖ₑ ^ p ≤
      ENNReal.ofReal (L ^ (1 + α * p) / (L₂ * L)) * fracEnergyOn α p (Ioo a b) v :=
    avg_osc_subinterval_le hxb hab (Ioo_subset_Ioo_left hax.le) hp.le hker hv2 hv
  have split_piece : ∀ (S : Set ℝ) (mS : ℝ),
      ∫⁻ t in S, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) ≤
        (2 : ℝ≥0∞) ^ (p - 1) *
          ((∫⁻ t in S, ‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)) +
            ‖mS - m‖ₑ ^ p * ∫⁻ t in S, (‖t - x₀‖ₑ ^ (β * p))⁻¹) := by
    intro S mS
    have h2p_top : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le) (by norm_num)
    have hmeas : AEMeasurable (fun t ↦ ‖mS - m‖ₑ ^ p * (‖t - x₀‖ₑ ^ (β * p))⁻¹)
        (volume.restrict S) :=
      aemeasurable_const.mul
        ((((measurable_id.sub measurable_const).eNorm).pow_const _).inv).aemeasurable
    have hsum_int :
        ∫⁻ t in S, (‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) +
            ‖mS - m‖ₑ ^ p * (‖t - x₀‖ₑ ^ (β * p))⁻¹) =
          (∫⁻ t in S, ‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)) +
            ‖mS - m‖ₑ ^ p * ∫⁻ t in S, (‖t - x₀‖ₑ ^ (β * p))⁻¹ := by
      rw [lintegral_add_right' _ hmeas,
        ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_lt_top.ne)]
    calc
      ∫⁻ t in S, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)
          ≤ ∫⁻ t in S, (2 : ℝ≥0∞) ^ (p - 1) *
              (‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) +
                ‖mS - m‖ₑ ^ p * (‖t - x₀‖ₑ ^ (β * p))⁻¹) := by
            refine lintegral_mono fun t ↦ ?_
            have htri : ‖v t - m‖ₑ ≤ ‖v t - mS‖ₑ + ‖mS - m‖ₑ := by
              have hsub : v t - m = (v t - mS) + (mS - m) := by ring
              rw [hsub]; exact eNorm_add_le _ _
            have hpow : ‖v t - m‖ₑ ^ p ≤
                (2 : ℝ≥0∞) ^ (p - 1) * (‖v t - mS‖ₑ ^ p + ‖mS - m‖ₑ ^ p) :=
              (ENNReal.rpow_le_rpow htri hp_pos.le).trans (enorm_add_rpow_le_two_rpow hp.le _ _)
            calc
              ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)
                  ≤ ((2 : ℝ≥0∞) ^ (p - 1) * (‖v t - mS‖ₑ ^ p + ‖mS - m‖ₑ ^ p)) /
                      ‖t - x₀‖ₑ ^ (β * p) := ENNReal.div_le_div_right hpow _
              _ = (2 : ℝ≥0∞) ^ (p - 1) *
                    (‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) +
                      ‖mS - m‖ₑ ^ p * (‖t - x₀‖ₑ ^ (β * p))⁻¹) := by
                  simp only [div_eq_mul_inv]; ring
      _ = (2 : ℝ≥0∞) ^ (p - 1) * ∫⁻ t in S,
              (‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) +
                ‖mS - m‖ₑ ^ p * (‖t - x₀‖ₑ ^ (β * p))⁻¹) := lintegral_const_mul' _ _ h2p_top
      _ = (2 : ℝ≥0∞) ^ (p - 1) *
            ((∫⁻ t in S, ‖v t - mS‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)) +
              ‖mS - m‖ₑ ^ p * ∫⁻ t in S, (‖t - x₀‖ₑ ^ (β * p))⁻¹) := by
            rw [hsum_int]
  have hp1 : ∫⁻ t in Ioo a x₀, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₁ + K₁) * fracEnergyOn α p (Ioo a b) v := by
    have hr : ∫⁻ t in Ioo a x₀, ‖v t - m₁‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) ≤
        ENNReal.ofReal C₁ * fracEnergyOn α p (Ioo a b) v := by
      refine (hright hv1).trans ?_
      gcongr
      exact fracEnergyOn_mono (Ioo_subset_Ioo_right hxb.le) v
    have hmulK : ‖m₁ - m‖ₑ ^ p * ∫⁻ t in Ioo a x₀, (‖t - x₀‖ₑ ^ (β * p))⁻¹ ≤
        ENNReal.ofReal K₁ * fracEnergyOn α p (Ioo a b) v := by
      rw [hwt_left]
      calc
        ‖m₁ - m‖ₑ ^ p * ENNReal.ofReal (L₁ ^ (1 - β * p) / (1 - β * p))
            ≤ (ENNReal.ofReal (L ^ (1 + α * p) / (L₁ * L)) * fracEnergyOn α p (Ioo a b) v) *
                ENNReal.ofReal (L₁ ^ (1 - β * p) / (1 - β * p)) := by gcongr
        _ = ENNReal.ofReal K₁ * fracEnergyOn α p (Ioo a b) v := by
            dsimp only [K₁]
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    calc
      ∫⁻ t in Ioo a x₀, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)
          ≤ (2 : ℝ≥0∞) ^ (p - 1) *
              (ENNReal.ofReal C₁ * fracEnergyOn α p (Ioo a b) v +
                ENNReal.ofReal K₁ * fracEnergyOn α p (Ioo a b) v) := by
            refine (split_piece (Ioo a x₀) m₁).trans ?_
            gcongr
      _ = (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₁ + K₁) * fracEnergyOn α p (Ioo a b) v := by
            rw [← add_mul, ← ENNReal.ofReal_add hC₁_pos.le (by positivity), mul_assoc]
  have hp2 : ∫⁻ t in Ioo x₀ b, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₂ + K₂) * fracEnergyOn α p (Ioo a b) v := by
    have hl : ∫⁻ t in Ioo x₀ b, ‖v t - m₂‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) ≤
        ENNReal.ofReal C₂ * fracEnergyOn α p (Ioo a b) v := by
      refine (hleft hv2).trans ?_
      gcongr
      exact fracEnergyOn_mono (Ioo_subset_Ioo_left hax.le) v
    have hmulK : ‖m₂ - m‖ₑ ^ p * ∫⁻ t in Ioo x₀ b, (‖t - x₀‖ₑ ^ (β * p))⁻¹ ≤
        ENNReal.ofReal K₂ * fracEnergyOn α p (Ioo a b) v := by
      rw [hwt_right]
      calc
        ‖m₂ - m‖ₑ ^ p * ENNReal.ofReal (L₂ ^ (1 - β * p) / (1 - β * p))
            ≤ (ENNReal.ofReal (L ^ (1 + α * p) / (L₂ * L)) * fracEnergyOn α p (Ioo a b) v) *
                ENNReal.ofReal (L₂ ^ (1 - β * p) / (1 - β * p)) := by gcongr
        _ = ENNReal.ofReal K₂ * fracEnergyOn α p (Ioo a b) v := by
            dsimp only [K₂]
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    calc
      ∫⁻ t in Ioo x₀ b, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)
          ≤ (2 : ℝ≥0∞) ^ (p - 1) *
              (ENNReal.ofReal C₂ * fracEnergyOn α p (Ioo a b) v +
                ENNReal.ofReal K₂ * fracEnergyOn α p (Ioo a b) v) := by
            refine (split_piece (Ioo x₀ b) m₂).trans ?_
            gcongr
      _ = (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₂ + K₂) * fracEnergyOn α p (Ioo a b) v := by
            rw [← add_mul, ← ENNReal.ofReal_add hC₂_pos.le (by positivity), mul_assoc]
  have h2p_eq : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_rpow_of_pos two_pos]
  have hC_eq : ENNReal.ofReal C =
      (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₁ + K₁) +
        (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₂ + K₂) := by
    dsimp only [C]
    rw [h2p_eq, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  calc
    ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)
        = (∫⁻ t in Ioo a x₀, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p)) +
            ∫⁻ t in Ioo x₀ b, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) := by
          rw [hIoo_split, lintegral_add_measure]
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₁ + K₁) * fracEnergyOn α p (Ioo a b) v +
          (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (C₂ + K₂) * fracEnergyOn α p (Ioo a b) v :=
          add_le_add hp1 hp2
    _ = ENNReal.ofReal C * fracEnergyOn α p (Ioo a b) v := by rw [← add_mul, ← hC_eq]

/-- Real Bochner `IntegrableOn` and `∫` corollary of the scaled anchored fractional
Poincaré–Hardy inequality on `(a, b)` at `x₀ ∈ [a, b]`. -/
theorem exists_integral_div_rpow_le_of_mem_Icc {a b x₀ α p β : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Icc a b)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 1 < p) (hβ₀ : 0 ≤ β) (hβα : β < α) (hβp : β * p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ → ℝ}, IntegrableOn v (Ioo a b) →
      fracEnergyOn α p (Ioo a b) v ≠ ⊤ →
        IntegrableOn (fun t ↦ |v t - ⨍ s in Ioo a b, v s| ^ p / |t - x₀| ^ (β * p)) (Ioo a b) ∧
          ∫ t in Ioo a b, |v t - ⨍ s in Ioo a b, v s| ^ p / |t - x₀| ^ (β * p) ≤
            C * (fracEnergyOn α p (Ioo a b) v).toReal := by
  obtain ⟨C, hC_pos, hlin⟩ :=
    exists_lintegral_div_rpow_le_fracEnergy_of_mem_Icc hab hx₀ hα₀ hα₁ hp hβ₀ hβα hβp
  refine ⟨C, hC_pos, fun {v} hv hE ↦ ?_⟩
  let m := ⨍ s in Ioo a b, v s
  let f : ℝ → ℝ := fun t ↦ |v t - m| ^ p / |t - x₀| ^ (β * p)
  have hnum_meas : AEMeasurable (fun t ↦ |v t - m| ^ p) (volume.restrict (Ioo a b)) :=
    (by fun_prop : Measurable fun y : ℝ ↦ |y - m| ^ p).comp_aemeasurable
      hv.aestronglyMeasurable.aemeasurable
  have hden_meas : AEMeasurable (fun t ↦ |t - x₀| ^ (β * p)) (volume.restrict (Ioo a b)) :=
    (by fun_prop : Measurable fun t : ℝ ↦ |t - x₀| ^ (β * p)).aemeasurable
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hnum_meas.div hden_meas).aestronglyMeasurable
  have hae_ne : ∀ᵐ t ∂volume.restrict (Ioo a b), t ≠ x₀ := by
    have hset : {t : ℝ | ¬ t ≠ x₀} = {x₀} := by ext t; simp
    rw [ae_iff, hset, Measure.restrict_apply (measurableSet_singleton x₀)]
    exact le_antisymm ((measure_mono inter_subset_left).trans_eq (by simp)) bot_le
  have hae_eq : (fun t ↦ ‖f t‖ₑ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) := by
    filter_upwards [hae_ne] with t ht
    have hden_pos : 0 < |t - x₀| ^ (β * p) := Real.rpow_pos_of_pos (abs_sub_pos.mpr ht) _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ENNReal.ofReal_div_of_pos hden_pos, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hp).le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (mul_nonneg hβ₀ (zero_lt_one.trans hp).le)]
  have hlint_eq : ∫⁻ t in Ioo a b, ‖f t‖ₑ =
      ∫⁻ t in Ioo a b, ‖v t - m‖ₑ ^ p / ‖t - x₀‖ₑ ^ (β * p) := lintegral_congr_ae hae_eq
  have hbound : ∫⁻ t in Ioo a b, ‖f t‖ₑ ≤ ENNReal.ofReal C * fracEnergyOn α p (Ioo a b) v :=
    hlint_eq.trans_le (hlin hv)
  have hf_fin : HasFiniteIntegral f (volume.restrict (Ioo a b)) :=
    lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.lt_top)
  refine ⟨⟨hf_meas, hf_fin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t ↦ by dsimp only [f]; positivity) hf_meas]
  have heq_real : ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) =
      ∫⁻ t in Ioo a b, ‖f t‖ₑ := by
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp only [f]; positivity)]
  rw [heq_real]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] using htoReal

end AnchoredHardy

/-! ### Positive Evaluation and Sharpness Witnesses on `(0, 1)` -/

section Sharpness

/-- Positive energy witness: `id` has finite fractional energy on `(0, 1)` for all `α ∈ (0, 1)`
and `1 ≤ p`. -/
theorem fracEnergyOn_id_Ioo_zero_one_lt_top {α p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 1 ≤ p) :
    fracEnergyOn α p (Ioo (0 : ℝ) 1) id < ⊤ := by
  let e : ℝ := p * (1 - α) - 1
  have he_gt : -1 < e := by
    dsimp only [e]
    nlinarith [sub_pos.mpr hα₁]
  have hpt : ∀ t s : ℝ, t ∈ Ioo (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 →
      ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) ≤ if t = s then 0 else ‖t - s‖ₑ ^ e := by
    intro t s _ _
    by_cases hts : t = s
    · subst hts
      simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
    · split_ifs
      have hpos : 0 < ‖t - s‖ₑ := by simp [sub_ne_zero.mpr hts]
      rw [← ENNReal.rpow_sub _ _ hpos.ne' eNorm_lt_top.ne]
      refine le_of_eq (congrArg (‖t - s‖ₑ ^ ·) (by dsimp only [e]; ring))
  rcases le_or_gt 0 e with he_nn | he_neg
  · have hle_one : fracEnergyOn α p (Ioo (0 : ℝ) 1) id ≤ 1 := by
      rw [fracEnergyOn_def, intervalFracEnergy_def]
      calc
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)
            ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦
                setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
              refine (hpt t s ht hs).trans ?_
              split_ifs
              · exact zero_le_one
              · have hnorm : ‖t - s‖ₑ ≤ 1 := by
                  rw [Real.eNorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_one.mpr
                    (abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩)
                simpa using ENNReal.rpow_le_rpow hnorm he_nn
        _ = 1 := by simp [Real.volume_Ioo]
    exact lt_of_le_of_lt hle_one ENNReal.one_lt_top
  · have hinner_bd : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫⁻ s in Ioo (0 : ℝ) 1, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) ≤
          ENNReal.ofReal (2 / (1 + e)) := by
      intro t ht
      have h1e_nn : 0 ≤ 1 + e := by linarith [he_gt]
      have hsplit : volume.restrict (Ioo (0 : ℝ) 1) =
          volume.restrict (Ioo 0 t) + volume.restrict (Ioo t 1) := by
        ext A hA
        rw [Measure.restrict_apply hA, add_apply,
          Measure.restrict_apply hA, Measure.restrict_apply hA]
        have hdisj : Disjoint (A ∩ Ioo 0 t) (A ∩ Ioo t 1) := by
          rw [disjoint_left]; intro _ h1 h2; exact lt_asymm h1.2.2 h2.2.1
        have hsub1 : (A ∩ Ioo 0 t) ∪ (A ∩ Ioo t 1) ⊆ A ∩ Ioo 0 1 := by
          rintro s (⟨hAs, h0, hst⟩ | ⟨hAs, hts, h1⟩)
          · exact ⟨hAs, h0, hst.trans ht.2⟩
          · exact ⟨hAs, ht.1.trans hts, h1⟩
        have hsub2 : A ∩ Ioo 0 1 ⊆ ((A ∩ Ioo 0 t) ∪ (A ∩ Ioo t 1)) ∪ ({t} : Set ℝ) := by
          rintro s ⟨hAs, h0, h1⟩
          rcases lt_trichotomy s t with hst | rfl | hts
          · exact Or.inl (Or.inl ⟨hAs, h0, hst⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hAs, hts, h1⟩)
        rw [← measure_union hdisj (hA.inter measurableSet_Ioo)]
        refine le_antisymm ?_ (measure_mono hsub1)
        calc
          volume (A ∩ Ioo 0 1)
              ≤ volume (((A ∩ Ioo 0 t) ∪ (A ∩ Ioo t 1)) ∪ ({t} : Set ℝ)) := measure_mono hsub2
          _ ≤ volume ((A ∩ Ioo 0 t) ∪ (A ∩ Ioo t 1)) + volume ({t} : Set ℝ) :=
                measure_union_le _ _
          _ = volume ((A ∩ Ioo 0 t) ∪ (A ∩ Ioo t 1)) := by simp
      have hleft_piece : ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) ≤
          ENNReal.ofReal (1 / (1 + e)) := by
        have h1 : ∀ s ∈ Ioo 0 t, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) = (‖t - s‖ₑ ^ (-e))⁻¹ := by
          intro s hs
          have hts : t ≠ s := hs.2.ne'
          have hpos : 0 < ‖t - s‖ₑ := by simp [sub_ne_zero.mpr hts]
          rw [← ENNReal.rpow_sub _ _ hpos.ne' eNorm_lt_top.ne, ← ENNReal.rpow_neg]
          congr 1; dsimp only [e]; ring
        rw [setLIntegral_congr_fun measurableSet_Ioo h1]
        let ψ : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft t).toMeasurableEquiv
        have hψ_fun : (⇑ψ : ℝ → ℝ) = fun u ↦ t - u := funext fun _ ↦ rfl
        have hmap : Measure.map ψ (volume.restrict (Ioo 0 t)) = volume.restrict (Ioo 0 t) := by
          rw [hψ_fun, show (fun u : ℝ ↦ t - u) = fun u ↦ 0 + t - u from funext fun u ↦ by ring]
          exact map_volume_restrict_sub_left
        rw [← hmap, MeasureTheory.lintegral_map_equiv _ ψ]
        have hcongr : ∫⁻ u in Ioo 0 t, (‖t - ψ u‖ₑ ^ (-e))⁻¹ =
            ∫⁻ u in Ioo 0 t, (‖u‖ₑ ^ (-e))⁻¹ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          have hdiff : t - ψ u = u := by simp [ψ]
          rw [hdiff]
        rw [hcongr, setLIntegral_inv_rpow_Ioo ht.1 (by linarith [he_gt]), sub_neg_eq_add]
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ h1e_nn)
        exact Real.rpow_le_one ht.1.le ht.2.le h1e_nn
      have hright_piece : ∫⁻ s in Ioo t 1, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) ≤
          ENNReal.ofReal (1 / (1 + e)) := by
        have h1 : ∀ s ∈ Ioo t 1, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) = (‖s - t‖ₑ ^ (-e))⁻¹ := by
          intro s hs
          have hts : t ≠ s := hs.1.ne
          have hpos : 0 < ‖t - s‖ₑ := by simp [sub_ne_zero.mpr hts]
          rw [← ENNReal.rpow_sub _ _ hpos.ne' eNorm_lt_top.ne, ← ENNReal.rpow_neg, eNorm_sub_rev]
          congr 1; dsimp only [e]; ring
        rw [setLIntegral_congr_fun measurableSet_Ioo h1]
        let φ : ℝ ≃ᵐ ℝ := (Homeomorph.addLeft t).toMeasurableEquiv
        have hφ_fun : (⇑φ : ℝ → ℝ) = fun u ↦ t + u := funext fun _ ↦ rfl
        have hmap :
            Measure.map φ (volume.restrict (Ioo 0 (1 - t))) = volume.restrict (Ioo t 1) := by
          have hmp : MeasurePreserving (fun u ↦ t + u) volume volume :=
            measurePreserving_add_left volume t
          ext A hA
          rw [Measure.map_apply (by fun_prop) hA, hφ_fun,
            Measure.restrict_apply ((by fun_prop : Measurable fun u : ℝ ↦ t + u) hA),
            Measure.restrict_apply hA]
          have hpre : (fun u ↦ t + u) ⁻¹' A ∩ Ioo 0 (1 - t) =
              (fun u ↦ t + u) ⁻¹' (A ∩ Ioo t 1) := by
            ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
            constructor <;> rintro ⟨hA', h2, h3⟩ <;> exact ⟨hA', by linarith, by linarith⟩
          rw [hpre, hmp.measure_preimage (hA.inter measurableSet_Ioo).nullMeasurableSet]
        rw [← hmap, MeasureTheory.lintegral_map_equiv _ φ]
        have hcongr : ∫⁻ u in Ioo 0 (1 - t), (‖φ u - t‖ₑ ^ (-e))⁻¹ =
            ∫⁻ u in Ioo 0 (1 - t), (‖u‖ₑ ^ (-e))⁻¹ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          have hdiff : φ u - t = u := by simp [φ]
          rw [hdiff]
        rw [hcongr, setLIntegral_inv_rpow_Ioo (sub_pos.mpr ht.2) (by linarith [he_gt]),
          sub_neg_eq_add]
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ h1e_nn)
        exact Real.rpow_le_one (sub_pos.mpr ht.2).le (by linarith [ht.1]) h1e_nn
      rw [hsplit, lintegral_add_measure]
      calc
        (∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) +
            ∫⁻ s in Ioo t 1, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)
            ≤ ENNReal.ofReal (1 / (1 + e)) + ENNReal.ofReal (1 / (1 + e)) :=
              add_le_add hleft_piece hright_piece
        _ = ENNReal.ofReal (2 / (1 + e)) := by
            rw [← ENNReal.ofReal_add (div_nonneg zero_le_one h1e_nn)
              (div_nonneg zero_le_one h1e_nn)]
            congr 1; ring
    have hle : fracEnergyOn α p (Ioo (0 : ℝ) 1) id ≤ ENNReal.ofReal (2 / (1 + e)) := by
      rw [fracEnergyOn_def, intervalFracEnergy_def]
      calc
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, ‖t - s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)
            ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / (1 + e)) :=
              setLIntegral_mono' measurableSet_Ioo hinner_bd
        _ = ENNReal.ofReal (2 / (1 + e)) := by simp [Real.volume_Ioo]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Subcritical finiteness witness at `(α, p, β) = (1/2, 2, 1/4)` (`β * p = 1/2 < 1`):
`∫⁻ t in Ioo 0 1, ‖t - 1 / 2‖ₑ ^ (2 : ℝ) / ‖t‖ₑ ^ ((1 / 4 : ℝ) * 2) < ⊤`. -/
theorem lintegral_id_sub_half_sq_div_rpow_lt_top :
    ∫⁻ t in Ioo (0 : ℝ) 1, ‖t - 1 / 2‖ₑ ^ (2 : ℝ) / ‖t‖ₑ ^ ((1 / 4 : ℝ) * 2) < ⊤ := by
  have hle : ∫⁻ t in Ioo (0 : ℝ) 1, ‖t - 1 / 2‖ₑ ^ (2 : ℝ) / ‖t‖ₑ ^ ((1 / 4 : ℝ) * 2) ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, (‖t‖ₑ ^ (1 / 2 : ℝ))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hnum : ‖t - 1 / 2‖ₑ ^ (2 : ℝ) ≤ 1 := by
      have h1 : ‖t - 1 / 2‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.mpr
          (abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      simpa using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, div_eq_mul_inv]
    simpa using mul_le_mul_left hnum (‖t‖ₑ ^ (1 / 2 : ℝ))⁻¹
  have hval := setLIntegral_inv_rpow_Ioo (L := 1) (e := 1 / 2) zero_lt_one (by norm_num)
  exact lt_of_le_of_lt (hle.trans_eq hval) ENNReal.ofReal_lt_top

/-- Sharpness witness at `(α, p, β) = (1/2, 4, 1/3)` (`β < α` but `β * p = 4/3 ≥ 1`):
the weighted `lintegral` diverges to `⊤`. -/
theorem lintegral_id_sub_half_rpow_div_rpow_eq_top :
    ∫⁻ t in Ioo (0 : ℝ) 1, ‖t - 1 / 2‖ₑ ^ (4 : ℝ) / ‖t‖ₑ ^ ((1 / 3 : ℝ) * 4) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ 4 / 3 * c.toReal + (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ)))
  let ε : ℝ := ((N : ℝ) + 8) ^ (-3 : ℝ)
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt : ε < 1 / 4 := by
    dsimp only [ε]
    have hpow : (8 : ℝ) ^ (-3 : ℝ) < 1 / 4 := by norm_num
    refine lt_of_le_of_lt ?_ hpow
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hsub : Ioo ε (1 / 4) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_trans hε_pos hx.1, lt_trans hx.2 (by norm_num)⟩
  have hnum_ge : ∀ t ∈ Ioo ε (1 / 4),
      ENNReal.ofReal ((1 / 4 : ℝ) ^ 4) ≤ ‖t - 1 / 2‖ₑ ^ (4 : ℝ) := by
    intro t ht
    rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 4)
    rw [abs_of_neg (by linarith [ht.2])]
    linarith [ht.2]
  have hint_ε : ∫⁻ t in Ioo ε (1 / 4), (‖t‖ₑ ^ (4 / 3 : ℝ))⁻¹ =
      ENNReal.ofReal (3 * (ε ^ (-(1 / 3 : ℝ)) - (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    have hcongr : ∫⁻ t in Ioo ε (1 / 4), (‖t‖ₑ ^ (4 / 3 : ℝ))⁻¹ =
        ∫⁻ t in Ioo ε (1 / 4), ENNReal.ofReal (t ^ (-(4 / 3 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans hε_pos ht.1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos ht_pos, ENNReal.ofReal_rpow_of_pos ht_pos,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht_pos _), ← Real.rpow_neg ht_pos.le]
    have h0_notMem : (0 : ℝ) ∉ [[ε, (1 / 4 : ℝ)]] := by
      intro h
      rcases mem_uIcc.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hint_ioo : IntegrableOn (fun t : ℝ ↦ t ^ (-(4 / 3 : ℝ))) (Ioo ε (1 / 4)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε_lt.le).mp
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_notMem))).mono_set
        Ioo_subset_Ioc_self
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_ioo
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          Real.rpow_nonneg (lt_trans hε_pos ht.1).le _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_lt.le,
      integral_rpow (Or.inr ⟨by norm_num, h0_notMem⟩)]
    congr 1
    have hexp : -(4 / 3 : ℝ) + 1 = -(1 / 3 : ℝ) := by norm_num
    rw [hexp]
    ring
  have hε_eval : ε ^ (-(1 / 3 : ℝ)) = (N : ℝ) + 8 := by
    dsimp only [ε]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hlow : c < ∫⁻ t in Ioo (0 : ℝ) 1, ‖t - 1 / 2‖ₑ ^ (4 : ℝ) / ‖t‖ₑ ^ ((1 / 3 : ℝ) * 4) := by
    have hlow_real : c.toReal < (1 / 4 : ℝ) ^ 4 *
        (3 * (ε ^ (-(1 / 3 : ℝ)) - (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ)))) := by
      rw [hε_eval]
      nlinarith
    have hc_lt_ofReal : c < ENNReal.ofReal ((1 / 4 : ℝ) ^ 4 *
        (3 * (ε ^ (-(1 / 3 : ℝ)) - (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ))))) := by
      rw [← ENNReal.toReal_lt_toReal hc.ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal]
      · exact hlow_real
      · have hquarter : (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ)) < 2 := by
          have hcube : ((1 / 4 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          by_contra! h
          have hle := pow_le_pow_left₀ (by norm_num) h 3
          rw [hcube] at hle
          norm_num at hle
        have hpos_diff : 0 ≤ ε ^ (-(1 / 3 : ℝ)) - (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [hε_eval]
          linarith
        positivity
    refine lt_of_lt_of_le hc_lt_ofReal ?_
    calc
      ENNReal.ofReal ((1 / 4 : ℝ) ^ 4 * (3 * (ε ^ (-(1 / 3 : ℝ)) - (1 / 4 : ℝ) ^ (-(1 / 3 : ℝ)))))
          = ENNReal.ofReal ((1 / 4 : ℝ) ^ 4) *
              ∫⁻ t in Ioo ε (1 / 4), (‖t‖ₑ ^ (4 / 3 : ℝ))⁻¹ := by
            rw [hint_ε, ← ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ t in Ioo ε (1 / 4), ENNReal.ofReal ((1 / 4 : ℝ) ^ 4) * (‖t‖ₑ ^ (4 / 3 : ℝ))⁻¹ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ t in Ioo ε (1 / 4), ‖t - 1 / 2‖ₑ ^ (4 : ℝ) / ‖t‖ₑ ^ ((1 / 3 : ℝ) * 4) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            rw [show (1 / 3 : ℝ) * 4 = 4 / 3 by norm_num, div_eq_mul_inv]
            exact mul_le_mul_left (hnum_ge t ht) _
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖t - 1 / 2‖ₑ ^ (4 : ℝ) / ‖t‖ₑ ^ ((1 / 3 : ℝ) * 4) :=
            lintegral_mono_set hsub
  exact hlow.le

end Sharpness

end MeasureTheory
