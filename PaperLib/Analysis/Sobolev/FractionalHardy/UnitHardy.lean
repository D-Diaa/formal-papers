/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalHardy.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic Subcritical Fractional Poincaré–Hardy Inequality on `(0, 1)`

This module establishes the unit-interval subcritical weighted fractional Poincaré–Hardy
inequality `exists_lintegral_div_rpow_le_fracEnergy_unit` on `(0, 1)` across the full range
`0 < α < 1`, `1 < p < ∞`, `0 ≤ β < α`, and `β * p < 1` via dyadic decomposition and discrete
Hölder's inequality.

## Main declarations

* `MeasureTheory.exists_lintegral_div_rpow_le_fracEnergy_unit`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Dyadic Subcritical Fractional Poincaré–Hardy Inequality on `(0, 1)` -/

section UnitIntervalHardy

private def dyadI (k : ℕ) : Set ℝ :=
  Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)

private lemma dyadI_subset_Ioo (k : ℕ) : dyadI k ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_trans (by positivity) hx.1, hx.2.trans_le (pow_le_one₀ (by positivity) (by norm_num))⟩

private lemma volume_dyadI (k : ℕ) :
    volume (dyadI k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  rw [dyadI, Real.volume_Ioo]
  congr 1
  rw [pow_succ']
  ring

private lemma dyadI_lt (k : ℕ) : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
  rw [pow_succ']
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]

private lemma pairwiseDisjoint_dyadI : Pairwise fun j k ↦ Disjoint (dyadI j) (dyadI k) := by
  intro j k hne
  rw [disjoint_left]
  intro x hxj hxk
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
    exact (hxk.2.trans_le hle).not_gt hxj.1
  · have hle : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj
    exact (hxj.2.trans_le hle).not_gt hxk.1

private lemma Ioo_zero_one_subset_iUnion_dyadI_union_range :
    Ioo (0 : ℝ) 1 ⊆ (⋃ k : ℕ, dyadI k) ∪ range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  intro t ht
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ t := by
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds ht.1)).exists
    exact ⟨n, hn.le⟩
  classical
  let n₀ := Nat.find hex
  have hn₀_spec : (1 / 2 : ℝ) ^ n₀ ≤ t := Nat.find_spec hex
  have hn₀_ne : n₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hn₀_spec
    linarith [ht.2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne
  have hk_le : (1 / 2 : ℝ) ^ (k + 1) ≤ t := by
    rw [← Nat.succ_eq_add_one, ← hk]
    exact hn₀_spec
  have hlt_k : t < (1 / 2 : ℝ) ^ k :=
    lt_of_not_ge (Nat.find_min hex (show k < n₀ by omega))
  rcases hk_le.eq_or_lt with rfl | hgt
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inl (mem_iUnion.mpr ⟨k, hgt, hlt_k⟩)

private lemma setLIntegral_Ioo_zero_one_le_tsum_dyadI (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (0 : ℝ) 1, f t ≤ ∑' k : ℕ, ∫⁻ t in dyadI k, f t := by
  have hS : volume (range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))) = 0 :=
    (countable_range _).measure_zero volume
  have hmeas_le : volume.restrict (Ioo (0 : ℝ) 1) ≤ volume.restrict (⋃ k : ℕ, dyadI k) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hsub : s ∩ Ioo (0 : ℝ) 1 ⊆
        (s ∩ ⋃ k : ℕ, dyadI k) ∪ range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
      intro t ⟨hts, htI⟩
      rcases Ioo_zero_one_subset_iUnion_dyadI_union_range htI with h1 | h2
      · exact Or.inl ⟨hts, h1⟩
      · exact Or.inr h2
    calc
      volume (s ∩ Ioo (0 : ℝ) 1)
          ≤ volume ((s ∩ ⋃ k : ℕ, dyadI k) ∪ range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))) :=
            measure_mono hsub
      _ ≤ volume (s ∩ ⋃ k : ℕ, dyadI k) + volume (range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))) :=
            measure_union_le _ _
      _ = volume (s ∩ ⋃ k : ℕ, dyadI k) := by rw [hS, add_zero]
  have hsum : volume.restrict (⋃ k : ℕ, dyadI k) =
      Measure.sum (fun k : ℕ ↦ volume.restrict (dyadI k)) :=
    Measure.restrict_iUnion pairwiseDisjoint_dyadI fun _ ↦ measurableSet_Ioo
  calc
    ∫⁻ t in Ioo (0 : ℝ) 1, f t
        ≤ ∫⁻ t in ⋃ k : ℕ, dyadI k, f t := lintegral_mono' hmeas_le le_rfl
    _ = ∑' k : ℕ, ∫⁻ t in dyadI k, f t := by rw [hsum, lintegral_sum_measure]

private lemma inv_rpow_le_on_dyadI {k : ℕ} {e : ℝ} (he : 0 ≤ e) {t : ℝ} (ht : t ∈ dyadI k) :
    (‖t‖ₑ ^ e)⁻¹ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ e := by
  have ht_pos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hlow : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≤ ‖t‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (lt_trans ht_pos ht.1)]
    exact ENNReal.ofReal_le_ofReal ht.1.le
  have hinv_eq : (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ e)⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ e := by
    rw [← ENNReal.inv_rpow, ← ENNReal.ofReal_inv_of_pos ht_pos]
    congr 2
    rw [one_div, inv_pow, inv_inv]
  calc
    (‖t‖ₑ ^ e)⁻¹ ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ e)⁻¹ := by
      gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ e := hinv_eq

private lemma dyad_intra_sum_le {α p β : ℝ} (hp : 1 ≤ p) (hker : 0 ≤ 1 + α * p)
    (hβ₀ : 0 ≤ β) (hβα : β ≤ α) {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo 0 1)) :
    ∑' k : ℕ, ∫⁻ t in dyadI k,
        ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
      fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hβp : 0 ≤ β * p := mul_nonneg hβ₀ hp0
  have hterm : ∀ k : ℕ,
      ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
        ∫⁻ t in dyadI k, ∫⁻ s in Ioo (0 : ℝ) 1,
          ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) := by
    intro k
    have hc_top : ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hβp ENNReal.ofReal_ne_top
    have hbd1 :
        ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) *
            ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p := by
      rw [← lintegral_const_mul' _ _ hc_top]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      rw [div_eq_mul_inv, mul_comm]
      gcongr
      exact inv_rpow_le_on_dyadI hβp ht
    have hlen : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ']; ring
    have hbd2 :
        ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (α * p) * fracEnergyOn α p (dyadI k) v := by
      have h' := setLIntegral_sub_setAverage_rpow_le_fracEnergy (dyadI_lt k) hp hker
        (hv.mono_set (dyadI_subset_Ioo k))
      rwa [hlen] at h'
    have hcoef_le :
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (α * p) ≤ 1 := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hle1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [ENNReal.ofReal_rpow_of_pos hpos1, ENNReal.ofReal_rpow_of_pos hpos2,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_one.mpr ?_
      have hinv2 : (2 : ℝ) ^ (k + 1) = ((1 / 2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [one_div, inv_pow, inv_inv]
      rw [hinv2, Real.inv_rpow hpos2.le, ← Real.rpow_neg hpos2.le, ← Real.rpow_add hpos2]
      exact Real.rpow_le_one hpos2.le hle1 (by nlinarith)
    have hfrac : fracEnergyOn α p (dyadI k) v ≤
        ∫⁻ t in dyadI k, ∫⁻ s in Ioo (0 : ℝ) 1, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) :=
      lintegral_mono fun _ ↦ lintegral_mono_set (dyadI_subset_Ioo k)
    calc
      ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) *
              (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (α * p) *
                fracEnergyOn α p (dyadI k) v) := by
            refine hbd1.trans ?_
            gcongr
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) *
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (α * p)) * fracEnergyOn α p (dyadI k) v :=
            (mul_assoc _ _ _).symm
      _ ≤ 1 * fracEnergyOn α p (dyadI k) v := by gcongr
      _ = fracEnergyOn α p (dyadI k) v := one_mul _
      _ ≤ ∫⁻ t in dyadI k, ∫⁻ s in Ioo (0 : ℝ) 1,
            ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) := hfrac
  have hsum_meas :
      Measure.sum (fun k : ℕ ↦ volume.restrict (dyadI k)) ≤ volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_iUnion pairwiseDisjoint_dyadI fun _ ↦ measurableSet_Ioo]
    exact Measure.restrict_mono (iUnion_subset dyadI_subset_Ioo) le_rfl
  calc
    ∑' k : ℕ, ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)
        ≤ ∑' k : ℕ, ∫⁻ t in dyadI k, ∫⁻ s in Ioo (0 : ℝ) 1,
            ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) := tsum_le_tsum hterm
    _ = ∫⁻ t, (∫⁻ s in Ioo (0 : ℝ) 1, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p))
          ∂Measure.sum (fun k : ℕ ↦ volume.restrict (dyadI k)) := (lintegral_sum_measure _ _).symm
    _ ≤ fracEnergyOn α p (Ioo (0 : ℝ) 1) v := lintegral_mono' hsum_meas le_rfl

private lemma dyad_adjacent_avg_bound {α p : ℝ} (hp : 1 < p) (hker : 0 ≤ 1 + α * p)
    {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo 0 1)) (j : ℕ) :
    ‖(⨍ t in dyadI (j + 1), v t) - (⨍ s in dyadI j, v s)‖ₑ ≤
      ENNReal.ofReal ((8 : ℝ) ^ (1 / p)) * ENNReal.ofReal ((2 : ℝ) ^ (1 / p - α)) ^ j *
        (∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j,
          ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hv1 : IntegrableOn v (dyadI (j + 1)) := hv.mono_set (dyadI_subset_Ioo (j + 1))
  have hv2 : IntegrableOn v (dyadI j) := hv.mono_set (dyadI_subset_Ioo j)
  have hV1_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) := by positivity
  have hV2_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
  have hV1_0 : volume (dyadI (j + 1)) ≠ 0 := by
    rw [volume_dyadI]; exact (ENNReal.ofReal_pos.mpr hV1_pos).ne'
  have hV1_t : volume (dyadI (j + 1)) ≠ ⊤ := by rw [volume_dyadI]; exact ENNReal.ofReal_ne_top
  have hV2_0 : volume (dyadI j) ≠ 0 := by
    rw [volume_dyadI]; exact (ENNReal.ofReal_pos.mpr hV2_pos).ne'
  have hV2_t : volume (dyadI j) ≠ ⊤ := by rw [volume_dyadI]; exact ENNReal.ofReal_ne_top
  have hpow := enorm_setAverage_sub_setAverage_rpow_le hp.le measurableSet_Ioo hV1_0 hV1_t hV2_0
    hV2_t hv1 hv2
  have hd_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hc_top : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ (1 + α * p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hker ENNReal.ofReal_ne_top
  have hker_bd :
      ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j, ‖v t - v s‖ₑ ^ p ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ (1 + α * p) *
          ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) := by
    rw [← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have h0t : 0 < t := lt_trans (by positivity) ht.1
    have hts : ‖t - s‖ ≤ (1 / 2 : ℝ) ^ j := by
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> linarith [ht.2, hs.1, hs.2, h0t]
    exact enorm_rpow_le_diam_mul_kernel hd_pos hker hp_pos hts
  have hcoef :
      (volume (dyadI (j + 1)))⁻¹ * (volume (dyadI j))⁻¹ *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ (1 + α * p) =
        ENNReal.ofReal 8 * ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p)) ^ j := by
    rw [volume_dyadI, volume_dyadI, ← ENNReal.ofReal_inv_of_pos hV1_pos,
      ← ENNReal.ofReal_inv_of_pos hV2_pos, ENNReal.ofReal_rpow_of_pos hd_pos,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hinv1 : ((1 / 2 : ℝ) ^ (j + 2))⁻¹ = (2 : ℝ) ^ (j + 2) := by
      rw [one_div, inv_pow, inv_inv]
    have hinv2 : ((1 / 2 : ℝ) ^ (j + 1))⁻¹ = (2 : ℝ) ^ (j + 1) := by
      rw [one_div, inv_pow, inv_inv]
    have hpowj : ((1 / 2 : ℝ) ^ j) ^ (1 + α * p) = (2 : ℝ) ^ (- (j : ℝ) * (1 + α * p)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg two_pos.le,
        ← Real.rpow_mul two_pos.le]
    rw [hinv1, hinv2, hpowj, ← Real.rpow_natCast (2 : ℝ) (j + 2),
      ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - α * p)) j,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hpow_le :
      ‖(⨍ t in dyadI (j + 1), v t) - (⨍ s in dyadI j, v s)‖ₑ ^ p ≤
        ENNReal.ofReal 8 * ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p)) ^ j *
          ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j,
            ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) := by
    calc
      ‖(⨍ t in dyadI (j + 1), v t) - (⨍ s in dyadI j, v s)‖ₑ ^ p
          ≤ ((volume (dyadI (j + 1)))⁻¹ * (volume (dyadI j))⁻¹) *
              ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j, ‖v t - v s‖ₑ ^ p := hpow
      _ ≤ ((volume (dyadI (j + 1)))⁻¹ * (volume (dyadI j))⁻¹) *
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ (1 + α * p) *
              ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j,
                ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) := by gcongr
      _ = ENNReal.ofReal 8 * ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p)) ^ j *
            ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j,
              ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) := by
            rw [← mul_assoc, hcoef]
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
  have hrpow := ENNReal.rpow_le_rpow hpow_le h1p
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ h1p, ENNReal.mul_rpow_of_nonneg _ _ h1p,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 8),
    ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)] at hrpow
  have hpowj_eq : (((2 : ℝ) ^ (1 - α * p)) ^ j) ^ (1 / p) = ((2 : ℝ) ^ (1 / p - α)) ^ j := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - α * p)) j,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / p - α)) j,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hp_pos.ne']
  rw [hpowj_eq, ENNReal.ofReal_pow (by positivity)] at hrpow
  exact hrpow

private lemma sum_adjacent_energy_le {α p : ℝ} (v : ℝ → ℝ) :
    ∑' j : ℕ, ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j,
        ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) ≤
      fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
  have hdisj : Pairwise fun j k : ℕ ↦ Disjoint (dyadI (j + 1)) (dyadI (k + 1)) :=
    fun _ _ hne ↦ pairwiseDisjoint_dyadI (by omega)
  have hsum_meas : Measure.sum (fun j : ℕ ↦ volume.restrict (dyadI (j + 1))) ≤
      volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_iUnion hdisj fun _ ↦ measurableSet_Ioo]
    exact Measure.restrict_mono (iUnion_subset fun j ↦ dyadI_subset_Ioo (j + 1)) le_rfl
  calc
    ∑' j : ℕ, ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j,
          ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)
        ≤ ∑' j : ℕ, ∫⁻ t in dyadI (j + 1), ∫⁻ s in Ioo (0 : ℝ) 1,
            ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) :=
          tsum_le_tsum fun j ↦ lintegral_mono fun _ ↦
            lintegral_mono_set (dyadI_subset_Ioo j)
    _ = ∫⁻ t, (∫⁻ s in Ioo (0 : ℝ) 1, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p))
          ∂Measure.sum (fun j : ℕ ↦ volume.restrict (dyadI (j + 1))) :=
          (lintegral_sum_measure _ _).symm
    _ ≤ fracEnergyOn α p (Ioo (0 : ℝ) 1) v := lintegral_mono' hsum_meas le_rfl

private lemma ofReal_two_rpow_pow_nat (a b : ℝ) (j : ℕ) :
    (ENNReal.ofReal ((2 : ℝ) ^ a) ^ j) ^ b = ENNReal.ofReal ((2 : ℝ) ^ (a * b)) ^ j := by
  rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [← Real.rpow_natCast ((2 : ℝ) ^ a) j, ← Real.rpow_natCast ((2 : ℝ) ^ (a * b)) j,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
  congr 1; ring

private lemma dyad_telescope_term_le {α p β : ℝ} (hα₀ : 0 < α) (hp : 1 < p)
    (hβp : β * p < 1) {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo 0 1)) (k : ℕ) :
    let δ : ℝ := 1 / p - β
    let η : ℝ := δ / 2
    let q : ℝ := p / (p - 1)
    let M : ℝ≥0∞ := ENNReal.ofReal (8 * (2 ^ (η * q) - 1) ^ (-(p / q)) * (1 / 2) ^ (1 - β * p))
    let r₀ : ℝ := (2 : ℝ) ^ (- (δ - η) * p)
    let A : ℕ → ℝ≥0∞ := fun j ↦
      ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
        ‖(⨍ t in dyadI k, v t) - (⨍ s in dyadI 0, v s)‖ₑ ^ p ≤
      M * ENNReal.ofReal r₀ ^ k *
        ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j := by
  intro δ η q M r₀ A
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hker : 0 ≤ 1 + α * p := by positivity
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, lt_div_iff₀ hp_pos]; linarith
  have hη_pos : 0 < η := half_pos hδ_pos
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp)
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hr_gt : 1 < (2 : ℝ) ^ (η * q) := Real.one_lt_rpow (by norm_num) (mul_pos hη_pos hq_pos)
  have htel : ∀ m : ℕ, ‖(⨍ t in dyadI m, v t) - (⨍ s in dyadI 0, v s)‖ₑ ≤
      ∑ j ∈ Finset.range m, ‖(⨍ t in dyadI (j + 1), v t) - (⨍ s in dyadI j, v s)‖ₑ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (⨍ t in dyadI (m + 1), v t) - (⨍ s in dyadI 0, v s) =
          ((⨍ t in dyadI m, v t) - (⨍ s in dyadI 0, v s)) +
            ((⨍ t in dyadI (m + 1), v t) - (⨍ s in dyadI m, v s)) := by ring
      rw [Finset.sum_range_succ, hsplit]
      exact (eNorm_add_le _ _).trans (add_le_add ih le_rfl)
  have hsum_le :
      ‖(⨍ t in dyadI k, v t) - (⨍ s in dyadI 0, v s)‖ₑ ≤
        ENNReal.ofReal ((8 : ℝ) ^ (1 / p)) *
          ∑ j ∈ Finset.range k,
            (ENNReal.ofReal ((2 : ℝ) ^ η) ^ j) *
              (ENNReal.ofReal ((2 : ℝ) ^ (1 / p - α - η)) ^ j * A j ^ (1 / p)) := by
    refine (htel k).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hadj := dyad_adjacent_avg_bound hp hker hv j
    have hexp : (2 : ℝ) ^ (1 / p - α) = (2 : ℝ) ^ η * (2 : ℝ) ^ (1 / p - α - η) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hexp, ENNReal.ofReal_mul (by positivity), mul_pow] at hadj
    simpa only [mul_assoc] using hadj
  have hholder := ENNReal.inner_le_Lp_mul_Lq (s := Finset.range k)
    (f := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ η) ^ j)
    (g := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (1 / p - α - η)) ^ j * A j ^ (1 / p)) hpq.symm
  have hf_sum :
      (∑ j ∈ Finset.range k, (ENNReal.ofReal ((2 : ℝ) ^ η) ^ j) ^ q) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (η * q) - 1)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ (η * q)) ^ k := by
    simp_rw [ofReal_two_rpow_pow_nat, ← ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le (η * q))]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub_le : ((2 : ℝ) ^ (η * q)) ^ k - 1 ≤ ((2 : ℝ) ^ (η * q)) ^ k := by linarith
    calc
      ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (η * q)) ^ j
          = (((2 : ℝ) ^ (η * q)) ^ k - 1) / ((2 : ℝ) ^ (η * q) - 1) := geom_sum_eq hr_gt.ne' k
      _ ≤ (((2 : ℝ) ^ (η * q)) ^ k) / ((2 : ℝ) ^ (η * q) - 1) :=
          div_le_div_of_nonneg_right hsub_le (sub_pos.mpr hr_gt).le
      _ = ((2 : ℝ) ^ (η * q) - 1)⁻¹ * ((2 : ℝ) ^ (η * q)) ^ k := by ring
  have hg_sum :
      ∑ j ∈ Finset.range k,
          (ENNReal.ofReal ((2 : ℝ) ^ (1 / p - α - η)) ^ j * A j ^ (1 / p)) ^ p =
        ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ofReal_two_rpow_pow_nat]
    congr 3; field_simp [hp_pos.ne']
  have hrpow_p := ENNReal.rpow_le_rpow (hsum_le.trans (mul_le_mul_right hholder _)) hp_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, hg_sum] at hrpow_p
  have hqp : 1 / q * p = p / q := by ring
  rw [hqp] at hrpow_p
  have hf_bd : ((∑ j ∈ Finset.range k, (ENNReal.ofReal ((2 : ℝ) ^ η) ^ j) ^ q) ^ (p / q)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (η * q) - 1) ^ (-(p / q))) *
        ENNReal.ofReal ((2 : ℝ) ^ (η * p)) ^ k := by
    have hpq_nn : 0 ≤ p / q := (div_pos hp_pos hq_pos).le
    refine (ENNReal.rpow_le_rpow hf_sum hpq_nn).trans_eq ?_
    have hc_inv : ((2 : ℝ) ^ (η * q) - 1)⁻¹ ^ (p / q) = ((2 : ℝ) ^ (η * q) - 1) ^ (-(p / q)) := by
      rw [Real.inv_rpow (sub_pos.mpr hr_gt).le, ← Real.rpow_neg (sub_pos.mpr hr_gt).le]
    have hpow_pq : (((2 : ℝ) ^ (η * q)) ^ k) ^ (p / q) = ((2 : ℝ) ^ (η * p)) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (η * q)) k, ← Real.rpow_natCast ((2 : ℝ) ^ (η * p)) k,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
      congr 1; field_simp [hq_pos.ne']
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq_nn,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (sub_pos.mpr hr_gt)), hc_inv,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      hpow_pq, ENNReal.ofReal_pow (by positivity)]
  have hout : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 - β * p)) * ENNReal.ofReal ((2 : ℝ) ^ (- (δ * p))) ^ k := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsplit_pow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [pow_succ', ← Real.rpow_natCast (1 / 2 : ℝ) k, one_div, Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le]
    rw [hsplit_pow, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (- (δ * p))) k,
      ← Real.rpow_mul two_pos.le]
    congr 2; dsimp only [δ]; field_simp [hp_pos.ne']
  have hrpow_p' :
      ‖(⨍ t in dyadI k, v t) - (⨍ s in dyadI 0, v s)‖ₑ ^ p ≤
        ENNReal.ofReal 8 *
          (ENNReal.ofReal (((2 : ℝ) ^ (η * q) - 1) ^ (-(p / q))) *
            ENNReal.ofReal ((2 : ℝ) ^ (η * p)) ^ k) *
          ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j := by
    refine hrpow_p.trans ?_
    rw [mul_assoc (ENNReal.ofReal 8)]
    exact mul_le_mul_right (mul_le_mul_left hf_bd _) _
  calc
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
          ‖(⨍ t in dyadI k, v t) - (⨍ s in dyadI 0, v s)‖ₑ ^ p
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 - β * p)) * ENNReal.ofReal ((2 : ℝ) ^ (- (δ * p))) ^ k *
            (ENNReal.ofReal 8 *
              (ENNReal.ofReal (((2 : ℝ) ^ (η * q) - 1) ^ (-(p / q))) *
                ENNReal.ofReal ((2 : ℝ) ^ (η * p)) ^ k) *
              ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j) := by
          rw [hout]
          gcongr
    _ = M * ENNReal.ofReal r₀ ^ k *
          ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j := by
          have hc1 : M = ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 - β * p)) * ENNReal.ofReal 8 *
              ENNReal.ofReal (((2 : ℝ) ^ (η * q) - 1) ^ (-(p / q))) := by
            dsimp only [M]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          have hk_pow : ENNReal.ofReal ((2 : ℝ) ^ (- (δ * p))) ^ k *
                ENNReal.ofReal ((2 : ℝ) ^ (η * p)) ^ k = ENNReal.ofReal r₀ ^ k := by
            dsimp only [r₀]
            rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
            congr 3; ring
          rw [hc1, ← hk_pow]; ring

private lemma dyad_telescope_sum_le {α p β : ℝ} (hα₀ : 0 < α) (hp : 1 < p) (hβα : β ≤ α)
    (hβp : β * p < 1) {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo 0 1)) :
    let δ : ℝ := 1 / p - β
    let η : ℝ := δ / 2
    let q : ℝ := p / (p - 1)
    let C₁ : ℝ := 8 * (2 ^ (η * q) - 1) ^ (-(p / q)) * (1 / 2) ^ (1 - β * p) *
      (2 ^ (- (δ - η) * p)) / (1 - 2 ^ (- (δ - η) * p))
    0 < C₁ ∧
    ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
        ‖(⨍ t in dyadI k, v t) - (⨍ s in dyadI 0, v s)‖ₑ ^ p ≤
      ENNReal.ofReal C₁ * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
  intro δ η q C₁
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, lt_div_iff₀ hp_pos]; linarith
  have hη_pos : 0 < η := half_pos hδ_pos
  have hδη_pos : 0 < δ - η := by dsimp only [η]; linarith
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp)
  have hr_gt : 1 < (2 : ℝ) ^ (η * q) := Real.one_lt_rpow (by norm_num) (mul_pos hη_pos hq_pos)
  let r₀ : ℝ := (2 : ℝ) ^ (- (δ - η) * p)
  have hr0_pos : 0 < r₀ := by positivity
  have hr0_lt : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    have h1 : 0 < (2 : ℝ) ^ (η * q) - 1 := sub_pos.mpr hr_gt
    have h2 : 0 < 1 - (2 : ℝ) ^ (- (δ - η) * p) := sub_pos.mpr hr0_lt
    positivity
  refine ⟨hC₁_pos, ?_⟩
  let A : ℕ → ℝ≥0∞ := fun j ↦
    ∫⁻ t in dyadI (j + 1), ∫⁻ s in dyadI j, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)
  let M : ℝ≥0∞ := ENNReal.ofReal (8 * (2 ^ (η * q) - 1) ^ (-(p / q)) * (1 / 2) ^ (1 - β * p))
  have htonelli :
      ∑' k : ℕ, M * ENNReal.ofReal r₀ ^ k *
          ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j =
        ∑' j : ℕ, M * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j *
          ∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0) := by
    have h1 : ∀ k : ℕ,
        M * ENNReal.ofReal r₀ ^ k *
            ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j =
          ∑' j : ℕ, if j < k then
            M * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j * ENNReal.ofReal r₀ ^ k)
          else 0 := by
      intro k
      rw [tsum_eq_sum (s := Finset.range k)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < k := Finset.mem_range.mp hj
        split_ifs
        ring
      · intro j hj
        have hj' : ¬ j < k := mt Finset.mem_range.mpr hj
        split_ifs
        rfl
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun j ↦ ?_
    have hsplit : ∀ k : ℕ, (if j < k then
          M * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j * ENNReal.ofReal r₀ ^ k)
        else 0) =
        (M * ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j) *
          (if j < k then ENNReal.ofReal r₀ ^ k else 0) := fun k ↦ by split_ifs <;> ring
    simp_rw [hsplit, ENNReal.tsum_mul_left]
    ring
  have hj_le : ∀ j : ℕ,
      M * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j *
          ∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0) ≤
        ENNReal.ofReal C₁ * A j := by
    intro j
    have hshift :
        (∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0) =
          ENNReal.ofReal r₀ ^ (j + 1) * ENNReal.ofReal ((1 - r₀)⁻¹) := by
      let e : {k : ℕ // j < k} ≃ ℕ :=
        { toFun := fun k ↦ k.1 - (j + 1)
          invFun := fun m ↦ ⟨m + (j + 1), Nat.lt_add_left m (Nat.lt_succ_self j)⟩
          left_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)
          right_inv := fun m ↦ Nat.add_sub_cancel m (j + 1) }
      have hsub : (∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0) =
            ∑' k : {k : ℕ // j < k}, ENNReal.ofReal r₀ ^ k.1 := by
        symm
        change (∑' k : {k : ℕ | j < k}, ENNReal.ofReal r₀ ^ k.1) = _
        rw [tsum_subtype {k : ℕ | j < k} (fun k ↦ ENNReal.ofReal r₀ ^ k)]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : j < k <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk]
      have hgeom : ∑' m : ℕ, ENNReal.ofReal r₀ ^ m = ENNReal.ofReal ((1 - r₀)⁻¹) := by
        simp_rw [← ENNReal.ofReal_pow hr0_pos.le]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one hr0_pos.le hr0_lt),
          tsum_geometric_of_lt_one hr0_pos.le hr0_lt]
      calc
        (∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0)
            = ∑' k : {k : ℕ // j < k}, ENNReal.ofReal r₀ ^ k.1 := hsub
        _ = ∑' k : {k : ℕ // j < k}, ENNReal.ofReal r₀ ^ (e k + (j + 1)) :=
            tsum_congr fun k ↦ congrArg (ENNReal.ofReal r₀ ^ ·)
              (by change k.1 = (k.1 - (j + 1)) + (j + 1); have := k.2; omega)
        _ = ∑' m : ℕ, ENNReal.ofReal r₀ ^ (m + (j + 1)) :=
            e.tsum_eq fun m ↦ ENNReal.ofReal r₀ ^ (m + (j + 1))
        _ = ∑' m : ℕ, ENNReal.ofReal r₀ ^ (j + 1) * ENNReal.ofReal r₀ ^ m :=
            tsum_congr fun m ↦ by rw [pow_add, mul_comm]
        _ = ENNReal.ofReal r₀ ^ (j + 1) * ENNReal.ofReal ((1 - r₀)⁻¹) := by
            rw [ENNReal.tsum_mul_left, hgeom]
    have hpow_le_one :
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * ENNReal.ofReal r₀ ^ j ≤ 1 := by
      rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
      refine pow_le_one₀ (by positivity) (ENNReal.ofReal_le_one.mpr ?_)
      dsimp only [r₀]
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      dsimp only [δ]
      have h1 : (1 / p - β) * p = 1 - β * p := by field_simp [hp_pos.ne']
      nlinarith
    have hC1_eq : M * (ENNReal.ofReal r₀ * ENNReal.ofReal ((1 - r₀)⁻¹)) = ENNReal.ofReal C₁ := by
      dsimp only [M, C₁, r₀]
      rw [← ENNReal.ofReal_mul hr0_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    calc
      M * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j *
            ∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0)
          = M * (ENNReal.ofReal r₀ * ENNReal.ofReal ((1 - r₀)⁻¹)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * ENNReal.ofReal r₀ ^ j) *
              A j := by rw [hshift, pow_succ']; ring
      _ ≤ ENNReal.ofReal C₁ * 1 * A j := by rw [hC1_eq]; gcongr
      _ = ENNReal.ofReal C₁ * A j := by rw [mul_one]
  calc
    ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
          ‖(⨍ t in dyadI k, v t) - (⨍ s in dyadI 0, v s)‖ₑ ^ p
        ≤ ∑' k : ℕ, M * ENNReal.ofReal r₀ ^ k *
            ∑ j ∈ Finset.range k, ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j :=
          tsum_le_tsum (dyad_telescope_term_le hα₀ hp hβp hv)
    _ = ∑' j : ℕ, M * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α * p - η * p)) ^ j * A j *
          ∑' k : ℕ, if j < k then ENNReal.ofReal r₀ ^ k else 0) := htonelli
    _ ≤ ∑' j : ℕ, ENNReal.ofReal C₁ * A j := tsum_le_tsum hj_le
    _ = ENNReal.ofReal C₁ * ∑' j : ℕ, A j := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C₁ * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
          gcongr
          exact sum_adjacent_energy_le v

/-- Unit-interval subcritical fractional Poincaré–Hardy inequality on `(0, 1)`: for
`0 < α < 1`, `1 < p < ∞`, `0 ≤ β < α`, and `β * p < 1`, there exists `C > 0` depending only on
`α`, `p`, and `β` such that for all `v ∈ L¹(0, 1)`,
`∫⁻ t in Ioo 0 1, ‖v t - ⨍ s in Ioo 0 1, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
  ENNReal.ofReal C * fracEnergyOn α p (Ioo 0 1) v`. -/
theorem exists_lintegral_div_rpow_le_fracEnergy_unit {α p β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 1 < p) (hβ₀ : 0 ≤ β) (hβα : β < α) (hβp : β * p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ → ℝ}, IntegrableOn v (Ioo 0 1) →
      ∫⁻ t in Ioo 0 1, ‖v t - ⨍ s in Ioo 0 1, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
        ENNReal.ofReal C * fracEnergyOn α p (Ioo 0 1) v := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hker : 0 ≤ 1 + α * p := by positivity
  have hβp0 : 0 ≤ β * p := mul_nonneg hβ₀ hp_pos.le
  let δ : ℝ := 1 / p - β
  let η : ℝ := δ / 2
  let q : ℝ := p / (p - 1)
  let C₁ : ℝ := 8 * (2 ^ (η * q) - 1) ^ (-(p / q)) * (1 / 2) ^ (1 - β * p) *
    (2 ^ (- (δ - η) * p)) / (1 - 2 ^ (- (δ - η) * p))
  let r₁ : ℝ := (1 / 2 : ℝ) ^ (1 - β * p)
  let C₂ : ℝ := r₁ / (1 - r₁)
  let C : ℝ := 2 ^ (p - 1) * (1 + 2 ^ (p - 1) * (C₁ + 2 * C₂))
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hβp)
  have hC₂_pos : 0 < C₂ := div_pos hr₁_pos (sub_pos.mpr hr₁_lt)
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, lt_div_iff₀ hp_pos]; linarith
  have hη_pos : 0 < η := half_pos hδ_pos
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp)
  have hr_gt : 1 < (2 : ℝ) ^ (η * q) := Real.one_lt_rpow (by norm_num) (mul_pos hη_pos hq_pos)
  have hr₀_lt : (2 : ℝ) ^ (- (δ - η) * p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp only [η]; nlinarith)
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    have h1 : 0 < (2 : ℝ) ^ (η * q) - 1 := sub_pos.mpr hr_gt
    have h2 : 0 < 1 - (2 : ℝ) ^ (- (δ - η) * p) := sub_pos.mpr hr₀_lt
    positivity
  refine ⟨C, by dsimp only [C]; positivity, fun {v} hv ↦ ?_⟩
  let m := ⨍ s in Ioo (0 : ℝ) 1, v s
  let m₀ := ⨍ s in dyadI 0, v s
  have hm0_bd : ‖m₀ - m‖ₑ ^ p ≤ 2 * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
    have hv0 : IntegrableOn v (dyadI 0) := hv.mono_set (dyadI_subset_Ioo 0)
    have hV0_0 : volume (dyadI 0) ≠ 0 := by rw [volume_dyadI]; norm_num
    have hV0_t : volume (dyadI 0) ≠ ⊤ := by rw [volume_dyadI]; exact ENNReal.ofReal_ne_top
    have hV_0 : volume (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
    have hV_t : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have havg := enorm_setAverage_sub_setAverage_rpow_le hp.le measurableSet_Ioo hV0_0 hV0_t
      hV_0 hV_t hv0 hv
    have hvol_eq : (volume (dyadI 0))⁻¹ * (volume (Ioo (0 : ℝ) 1))⁻¹ = 2 := by
      rw [volume_dyadI, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, mul_one,
        pow_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, inv_inv, ENNReal.ofReal_ofNat]
    have hker_bd : ∫⁻ t in dyadI 0, ∫⁻ s in Ioo (0 : ℝ) 1, ‖v t - v s‖ₑ ^ p ≤
        fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
      have hsub : ∫⁻ t in dyadI 0, ∫⁻ s in Ioo (0 : ℝ) 1, ‖v t - v s‖ₑ ^ p ≤
          ∫⁻ t in dyadI 0, ∫⁻ s in Ioo (0 : ℝ) 1,
            1 * (‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) := by
        rw [dyadI]
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦
          setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by
            have hts : ‖t - s‖ ≤ 1 := by
              have ht' := dyadI_subset_Ioo 0 ht
              rw [Real.norm_eq_abs, abs_sub_le_iff]
              constructor <;> linarith [ht'.1, ht'.2, hs.1, hs.2]
            simpa using enorm_rpow_le_diam_mul_kernel one_pos hker hp_pos hts
      refine hsub.trans ?_
      simp only [one_mul]
      rw [fracEnergyOn_def, intervalFracEnergy_def]
      exact lintegral_mono_set (dyadI_subset_Ioo 0)
    calc
      ‖m₀ - m‖ₑ ^ p
          ≤ 2 * ∫⁻ t in dyadI 0, ∫⁻ s in Ioo (0 : ℝ) 1, ‖v t - v s‖ₑ ^ p := by
            change ‖(⨍ t in dyadI 0, v t) - m‖ₑ ^ p ≤ _
            rw [← hvol_eq]
            exact havg
      _ ≤ 2 * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by gcongr
  have hr1_sum :
      ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) = ENNReal.ofReal C₂ := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) =
        ENNReal.ofReal (r₁ * r₁ ^ k) := fun k ↦ by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1; dsimp only [r₁]
      rw [pow_succ', Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 - β * p)) k,
        ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one hr₁_pos.le hr₁_lt).mul_left r₁),
      tsum_mul_left, tsum_geometric_of_lt_one hr₁_pos.le hr₁_lt]
    rfl
  have hk_term : ∀ k : ℕ,
      ∫⁻ t in dyadI k, ‖v t - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
        (2 : ℝ≥0∞) ^ (p - 1) *
          ((∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
            (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
              (‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p)) := by
    intro k
    let mk := ⨍ s in dyadI k, v s
    have h2p_top : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le) (by norm_num)
    have hmk_meas : AEMeasurable (fun t ↦ ‖v t - mk‖ₑ ^ p / ‖t‖ₑ ^ (β * p))
        (volume.restrict (dyadI k)) :=
      (((hv.mono_set (dyadI_subset_Ioo k)).aestronglyMeasurable.aemeasurable.sub
        aemeasurable_const).eNorm.pow_const p).div ((measurable_id.eNorm).pow_const _).aemeasurable
    have hpoint : ∫⁻ t in dyadI k, ‖v t - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
        (2 : ℝ≥0∞) ^ (p - 1) *
          ((∫⁻ t in dyadI k, ‖v t - mk‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
            (∫⁻ t in dyadI k, ‖mk - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p))) := by
      rw [← lintegral_add_left' hmk_meas, ← lintegral_const_mul' _ _ h2p_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t _ ↦ ?_)
      have htri : ‖v t - m‖ₑ ≤ ‖v t - mk‖ₑ + ‖mk - m‖ₑ := by
        have hsub : v t - m = (v t - mk) + (mk - m) := by ring
        rw [hsub]; exact eNorm_add_le _ _
      have hpow : ‖v t - m‖ₑ ^ p ≤
          (2 : ℝ≥0∞) ^ (p - 1) * (‖v t - mk‖ₑ ^ p + ‖mk - m‖ₑ ^ p) :=
        (ENNReal.rpow_le_rpow htri hp_pos.le).trans (enorm_add_rpow_le_two_rpow hp.le _ _)
      calc
        ‖v t - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p)
            ≤ ((2 : ℝ≥0∞) ^ (p - 1) * (‖v t - mk‖ₑ ^ p + ‖mk - m‖ₑ ^ p)) / ‖t‖ₑ ^ (β * p) :=
              ENNReal.div_le_div_right hpow _
        _ = (2 : ℝ≥0∞) ^ (p - 1) *
              (‖v t - mk‖ₑ ^ p / ‖t‖ₑ ^ (β * p) + ‖mk - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) := by
              rw [mul_div_assoc, ENNReal.add_div]
    have hconst_inv : ∫⁻ t in dyadI k, ‖mk - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) * ‖mk - m‖ₑ ^ p := by
      have hbd1 : ∫⁻ t in dyadI k, ‖mk - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p) ≤
          ∫⁻ _ in dyadI k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) * ‖mk - m‖ₑ ^ p := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        rw [div_eq_mul_inv, mul_comm]
        gcongr
        exact inv_rpow_le_on_dyadI hβp0 ht
      rw [setLIntegral_const, volume_dyadI] at hbd1
      have hpow_eq : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) =
          ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ (β * p) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
        have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
        rw [ENNReal.ofReal_rpow_of_pos hpos1, ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hinv2 : (2 : ℝ) ^ (k + 1) = ((1 / 2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [one_div, inv_pow, inv_inv]
        have hpow1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) =
            ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(β * p)) * ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hpos1]; congr 1; ring
        rw [hpow1, hinv2, Real.inv_rpow hpos1.le, ← Real.rpow_neg hpos1.le, Real.rpow_one]
      refine hbd1.trans_eq ?_
      rw [hpow_eq]; ring
    have hmk_split : ‖mk - m‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ (p - 1) * (‖mk - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p) := by
      have htri : ‖mk - m‖ₑ ≤ ‖mk - m₀‖ₑ + ‖m₀ - m‖ₑ := by
        have hsub : mk - m = (mk - m₀) + (m₀ - m) := by ring
        rw [hsub]; exact eNorm_add_le _ _
      exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans (enorm_add_rpow_le_two_rpow hp.le _ _)
    have hmk_c : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) * ‖mk - m‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
          (‖mk - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p) := by
      calc
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) * ‖mk - m‖ₑ ^ p
            ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                ((2 : ℝ≥0∞) ^ (p - 1) * (‖mk - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p)) := by gcongr
        _ = (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
              (‖mk - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p) := by ring
    calc
      ∫⁻ t in dyadI k, ‖v t - m‖ₑ ^ p / ‖t‖ₑ ^ (β * p)
          ≤ (2 : ℝ≥0∞) ^ (p - 1) *
              ((∫⁻ t in dyadI k, ‖v t - mk‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) * ‖mk - m‖ₑ ^ p) := by
            refine hpoint.trans ?_
            gcongr
      _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
            ((∫⁻ t in dyadI k, ‖v t - mk‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
              (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                (‖mk - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p)) := by
            gcongr
  have htel := (dyad_telescope_sum_le hα₀ hp hβα.le hβp hv).2
  have hintra := dyad_intra_sum_le hp.le hker hβ₀ hβα.le hv
  have hsum_all :
      ∑' k : ℕ,
          ((2 : ℝ≥0∞) ^ (p - 1) *
            ((∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
              (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                (‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p))) ≤
        ENNReal.ofReal C * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
    have hsplit_sum :
        (∑' k : ℕ,
            (2 : ℝ≥0∞) ^ (p - 1) *
              ((∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
                (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                  (‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p))) =
          (2 : ℝ≥0∞) ^ (p - 1) *
            ((∑' k : ℕ, ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
              (2 : ℝ≥0∞) ^ (p - 1) *
                ((∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                    ‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p) +
                  (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p)) *
                    ‖m₀ - m‖ₑ ^ p)) := by
      rw [ENNReal.tsum_mul_left, tsum_add]
      congr 2
      have hterm_eq : ∀ k : ℕ,
          (2 : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
              (‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p + ‖m₀ - m‖ₑ ^ p) =
            (2 : ℝ≥0∞) ^ (p - 1) *
              (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                  ‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p +
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) * ‖m₀ - m‖ₑ ^ p) :=
        fun k ↦ by ring
      simp_rw [hterm_eq, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right]
    rw [hsplit_sum, hr1_sum]
    have h2p_eq : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_pos two_pos]
    have hm0_part : ENNReal.ofReal C₂ * ‖m₀ - m‖ₑ ^ p ≤
        ENNReal.ofReal (2 * C₂) * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
      calc
        ENNReal.ofReal C₂ * ‖m₀ - m‖ₑ ^ p
            ≤ ENNReal.ofReal C₂ * (2 * fracEnergyOn α p (Ioo (0 : ℝ) 1) v) := by gcongr
        _ = ENNReal.ofReal (2 * C₂) * fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by
            rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul hC₂_pos.le, mul_comm C₂ 2]
    have hC_eq : ENNReal.ofReal C =
        (2 : ℝ≥0∞) ^ (p - 1) *
          (1 + (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal C₁ + ENNReal.ofReal (2 * C₂))) := by
      dsimp only [C]
      rw [h2p_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hC₁_pos.le (by linarith),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hC_eq]
    calc
      (2 : ℝ≥0∞) ^ (p - 1) *
            ((∑' k : ℕ, ∫⁻ t in dyadI k, ‖v t - ⨍ s in dyadI k, v s‖ₑ ^ p / ‖t‖ₑ ^ (β * p)) +
              (2 : ℝ≥0∞) ^ (p - 1) *
                ((∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 - β * p) *
                    ‖(⨍ s in dyadI k, v s) - m₀‖ₑ ^ p) +
                  ENNReal.ofReal C₂ * ‖m₀ - m‖ₑ ^ p))
          ≤ (2 : ℝ≥0∞) ^ (p - 1) *
              (fracEnergyOn α p (Ioo (0 : ℝ) 1) v +
                (2 : ℝ≥0∞) ^ (p - 1) *
                  (ENNReal.ofReal C₁ * fracEnergyOn α p (Ioo (0 : ℝ) 1) v +
                    ENNReal.ofReal (2 * C₂) * fracEnergyOn α p (Ioo (0 : ℝ) 1) v)) := by gcongr
      _ = (2 : ℝ≥0∞) ^ (p - 1) *
            (1 + (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal C₁ + ENNReal.ofReal (2 * C₂))) *
            fracEnergyOn α p (Ioo (0 : ℝ) 1) v := by ring
  exact (setLIntegral_Ioo_zero_one_le_tsum_dyadI _).trans ((tsum_le_tsum hk_term).trans hsum_all)

end UnitIntervalHardy

end MeasureTheory
