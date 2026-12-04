/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Nonlocal Fractional Gagliardo Energies and 1D Fractional Poincaré Inequality

This module introduces the one-dimensional nonlocal fractional Gagliardo energy
`intervalFracEnergy` and `fracEnergyOn` on subsets of `ℝ`, proves average-oscillation Jensen
bounds (`enorm_setAverage_sub_setAverage_rpow_le`), and establishes the 1D fractional Poincaré
inequality (`setLIntegral_sub_setAverage_rpow_le_fracEnergy`) on bounded open intervals `(a, b)`.

## Main declarations

* `MeasureTheory.intervalFracEnergy`, `MeasureTheory.fracEnergyOn`
* `MeasureTheory.enorm_setAverage_sub_setAverage_rpow_le`
* `MeasureTheory.setLIntegral_sub_setAverage_rpow_le_fracEnergy`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### Nonlocal Fractional Energy and Basic API -/

section EnergyAPI

/-- Double `lintegral` fractional Gagliardo energy over `S₁ × S₂ ⊆ ℝ × ℝ`. -/
def intervalFracEnergy (α p : ℝ) (S₁ S₂ : Set ℝ) (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in S₁, ∫⁻ s in S₂, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)

/-- Unfolding lemma for `MeasureTheory.intervalFracEnergy`. -/
theorem intervalFracEnergy_def (α p : ℝ) (S₁ S₂ : Set ℝ) (v : ℝ → ℝ) :
    intervalFracEnergy α p S₁ S₂ v =
      ∫⁻ t in S₁, ∫⁻ s in S₂, ‖v t - v s‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p) :=
  rfl

/-- Diagonal fractional Gagliardo energy on a subset `S ⊆ ℝ`. -/
def fracEnergyOn (α p : ℝ) (S : Set ℝ) (v : ℝ → ℝ) : ℝ≥0∞ :=
  intervalFracEnergy α p S S v

/-- Unfolding lemma for `MeasureTheory.fracEnergyOn`. -/
theorem fracEnergyOn_def (α p : ℝ) (S : Set ℝ) (v : ℝ → ℝ) :
    fracEnergyOn α p S v = intervalFracEnergy α p S S v :=
  rfl

@[simp]
theorem intervalFracEnergy_const (α : ℝ) {p : ℝ} (hp : 0 < p) (S₁ S₂ : Set ℝ) (c : ℝ) :
    intervalFracEnergy α p S₁ S₂ (fun _ ↦ c) = 0 := by
  simp [intervalFracEnergy_def, ENNReal.zero_rpow_of_pos hp]

@[simp]
theorem fracEnergyOn_const (α : ℝ) {p : ℝ} (hp : 0 < p) (S : Set ℝ) (c : ℝ) :
    fracEnergyOn α p S (fun _ ↦ c) = 0 :=
  intervalFracEnergy_const α hp S S c

@[simp]
theorem intervalFracEnergy_zero (α : ℝ) {p : ℝ} (hp : 0 < p) (S₁ S₂ : Set ℝ) :
    intervalFracEnergy α p S₁ S₂ 0 = 0 :=
  intervalFracEnergy_const α hp S₁ S₂ 0

@[simp]
theorem fracEnergyOn_zero (α : ℝ) {p : ℝ} (hp : 0 < p) (S : Set ℝ) :
    fracEnergyOn α p S 0 = 0 :=
  intervalFracEnergy_zero α hp S S

@[simp]
theorem intervalFracEnergy_neg (α p : ℝ) (S₁ S₂ : Set ℝ) (v : ℝ → ℝ) :
    intervalFracEnergy α p S₁ S₂ (-v) = intervalFracEnergy α p S₁ S₂ v := by
  refine lintegral_congr fun t ↦ lintegral_congr fun s ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

@[simp]
theorem fracEnergyOn_neg (α p : ℝ) (S : Set ℝ) (v : ℝ → ℝ) :
    fracEnergyOn α p S (-v) = fracEnergyOn α p S v :=
  intervalFracEnergy_neg α p S S v

/-- Monotonicity of `intervalFracEnergy` with respect to both domain factors. -/
theorem intervalFracEnergy_mono {α p : ℝ} {S₁ S₂ T₁ T₂ : Set ℝ}
    (h₁ : S₁ ⊆ T₁) (h₂ : S₂ ⊆ T₂) (v : ℝ → ℝ) :
    intervalFracEnergy α p S₁ S₂ v ≤ intervalFracEnergy α p T₁ T₂ v :=
  (lintegral_mono_set h₁).trans (lintegral_mono fun _ ↦ lintegral_mono_set h₂)

/-- Monotonicity of `fracEnergyOn` with respect to domain inclusion. -/
theorem fracEnergyOn_mono {α p : ℝ} {S T : Set ℝ} (h : S ⊆ T) (v : ℝ → ℝ) :
    fracEnergyOn α p S v ≤ fracEnergyOn α p T v :=
  intervalFracEnergy_mono h h v

/-- Congruence of `fracEnergyOn` under `a.e.` equality on `S`. -/
theorem fracEnergyOn_congr_ae {α p : ℝ} {S : Set ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict S] v) :
    fracEnergyOn α p S u = fracEnergyOn α p S v := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with t ht
  refine lintegral_congr_ae ?_
  filter_upwards [h] with s hs
  rw [ht, hs]

end EnergyAPI

/-! ### Jensen, Average Oscillation, and 1D Fractional Poincaré Inequalities -/

section PoincareAndJensen

/-- Two-term `L^p` convexity bound `(a + b)^p ≤ 2^(p - 1) (a^p + b^p)` for `1 ≤ p` in `ℝ≥0∞`. -/
theorem enorm_add_rpow_le_two_rpow {p : ℝ} (hp : 1 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hsum := ENNReal.rpow_sum_le_const_mul_sum_rpow
    (s := (Finset.univ : Finset (Fin 2))) (f := fun i : Fin 2 ↦ if i = 0 then a else b) hp
  simpa [Fin.sum_univ_two] using hsum

private lemma enorm_const_sub_setAverage_rpow_le {p : ℝ} (hp : 1 ≤ p) {S : Set ℝ}
    (hS0 : volume S ≠ 0) (hSt : volume S ≠ ⊤) {v : ℝ → ℝ} (hv : IntegrableOn v S) (c : ℝ) :
    ‖c - ⨍ s in S, v s‖ₑ ^ p ≤ (volume S)⁻¹ * ∫⁻ s in S, ‖c - v s‖ₑ ^ p := by
  have hpos : 0 < volume.real S := ENNReal.toReal_pos hS0 hSt
  have havg : ⨍ s in S, (c - v s) = c - ⨍ s in S, v s := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      integral_sub (integrableOn_const hSt) hv, integral_const, smul_eq_mul,
      Measure.real_def, Measure.real_def, Measure.restrict_apply_univ,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ (by simpa [Measure.real_def] using hpos.ne'), one_mul]
  have hvol_inv : ‖(volume.real S)⁻¹‖ₑ = (volume S)⁻¹ := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      ENNReal.ofReal_inv_of_pos hpos, Measure.real_def, ENNReal.ofReal_toReal hSt]
  have hlin : ‖c - ⨍ s in S, v s‖ₑ ≤ (volume S)⁻¹ * ∫⁻ s in S, ‖c - v s‖ₑ := by
    rw [← havg, setAverage_eq, smul_eq_mul, eNorm_mul, hvol_inv]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  rcases hp.eq_or_lt with rfl | hp_gt
  · simpa using hlin
  · have hpq : p.HolderConjugate (p / (p - 1)) := .conjExponent hp_gt
    have hae : AEMeasurable (fun s ↦ ‖c - v s‖ₑ) (volume.restrict S) :=
      (aemeasurable_const.sub hv.aestronglyMeasurable.aemeasurable).eNorm
    have hholder : ∫⁻ s in S, ‖c - v s‖ₑ ≤
        (volume S) ^ (1 / (p / (p - 1))) * (∫⁻ s in S, ‖c - v s‖ₑ ^ p) ^ (1 / p) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq.symm
        (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (volume.restrict S)) hae
      simpa [setLIntegral_const] using h
    have hcomb : ‖c - ⨍ s in S, v s‖ₑ ≤
        ((volume S)⁻¹ * (volume S) ^ (1 / (p / (p - 1)))) *
          (∫⁻ s in S, ‖c - v s‖ₑ ^ p) ^ (1 / p) :=
      hlin.trans ((mul_le_mul_right hholder _).trans_eq (mul_assoc _ _ _).symm)
    have hpow := ENNReal.rpow_le_rpow hcomb hp0
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul,
      one_div_mul_cancel (zero_lt_one.trans hp_gt).ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_mul] at hpow
    have hq_exp : 1 / (p / (p - 1)) * p = p - 1 := by
      field_simp [(show p - 1 ≠ 0 by linarith)]
    rw [hq_exp, ← ENNReal.rpow_add _ _ hS0 hSt] at hpow
    have hexp : -p + (p - 1) = -1 := by ring
    rwa [hexp, ENNReal.rpow_neg_one] at hpow

/-- Jensen average-oscillation inequality across two bounded positive-measure subsets
`S₁, S₂ ⊆ ℝ`. -/
theorem enorm_setAverage_sub_setAverage_rpow_le {p : ℝ} (hp : 1 ≤ p) {S₁ S₂ : Set ℝ}
    (hS₁_m : MeasurableSet S₁) (hS₁_0 : volume S₁ ≠ 0) (hS₁_t : volume S₁ ≠ ⊤)
    (hS₂_0 : volume S₂ ≠ 0) (hS₂_t : volume S₂ ≠ ⊤)
    {v : ℝ → ℝ} (hv₁ : IntegrableOn v S₁) (hv₂ : IntegrableOn v S₂) :
    ‖(⨍ t in S₁, v t) - (⨍ s in S₂, v s)‖ₑ ^ p ≤
      (volume S₁)⁻¹ * (volume S₂)⁻¹ * ∫⁻ t in S₁, ∫⁻ s in S₂, ‖v t - v s‖ₑ ^ p := by
  have h1 : ‖(⨍ t in S₁, v t) - ⨍ s in S₂, v s‖ₑ ^ p ≤
      (volume S₁)⁻¹ * ∫⁻ t in S₁, ‖v t - ⨍ s in S₂, v s‖ₑ ^ p := by
    have hstep := enorm_const_sub_setAverage_rpow_le hp hS₁_0 hS₁_t hv₁ (⨍ s in S₂, v s)
    simpa [eNorm_sub_rev] using hstep
  have h2 : ∫⁻ t in S₁, ‖v t - ⨍ s in S₂, v s‖ₑ ^ p ≤
      (volume S₂)⁻¹ * ∫⁻ t in S₁, ∫⁻ s in S₂, ‖v t - v s‖ₑ ^ p := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hS₂_0)]
    refine setLIntegral_mono_ae' hS₁_m (ae_of_all _ fun t _ ↦ ?_)
    exact enorm_const_sub_setAverage_rpow_le hp hS₂_0 hS₂_t hv₂ (v t)
  exact h1.trans ((mul_le_mul_right h2 _).trans_eq (mul_assoc _ _ _).symm)

/-- Kernel diameter comparison: when `‖t - s‖ ≤ d` (`d > 0`), `0 ≤ 1 + α * p`, and `0 < p`,
`‖u - v‖ₑ ^ p` is controlled by `ENNReal.ofReal d ^ (1 + α * p)` times the fractional kernel. -/
theorem enorm_rpow_le_diam_mul_kernel {α p d : ℝ} (hd : 0 < d) (hker : 0 ≤ 1 + α * p)
    (hp : 0 < p) {t s u v : ℝ} (hts : ‖t - s‖ ≤ d) :
    ‖u - v‖ₑ ^ p ≤ ENNReal.ofReal d ^ (1 + α * p) * (‖u - v‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) := by
  by_cases huv : u = v
  · subst huv
    simp [ENNReal.zero_rpow_of_pos hp]
  have ha_pos : 0 < ‖u - v‖ₑ ^ p :=
    ENNReal.rpow_pos (by simp [sub_ne_zero.mpr huv]) eNorm_lt_top.ne
  by_cases hts_eq : t = s
  · subst hts_eq
    rcases hker.eq_or_lt with h0 | hpos
    · rw [sub_self, eNorm_zero, ← h0, ENNReal.rpow_zero, ENNReal.rpow_zero, one_mul, div_one]
    · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hpos, ENNReal.div_zero ha_pos.ne',
        ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top).ne']
      exact le_top
  · have hnorm_pos : 0 < ‖t - s‖ₑ := by simp [sub_ne_zero.mpr hts_eq]
    have hc_pos : 0 < ‖t - s‖ₑ ^ (1 + α * p) := ENNReal.rpow_pos hnorm_pos eNorm_lt_top.ne
    have hc_top : ‖t - s‖ₑ ^ (1 + α * p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hker eNorm_lt_top.ne
    have hc_le : ‖t - s‖ₑ ^ (1 + α * p) ≤ ENNReal.ofReal d ^ (1 + α * p) := by
      refine ENNReal.rpow_le_rpow ?_ hker
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hts
    calc
      ‖u - v‖ₑ ^ p
          = ‖t - s‖ₑ ^ (1 + α * p) * (‖u - v‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) :=
            (ENNReal.mul_div_cancel hc_pos.ne' hc_top).symm
      _ ≤ ENNReal.ofReal d ^ (1 + α * p) * (‖u - v‖ₑ ^ p / ‖t - s‖ₑ ^ (1 + α * p)) := by
            gcongr

/-- One-dimensional fractional Poincaré inequality on a bounded open interval `(a, b)`: for `1 ≤ p`
and `0 ≤ 1 + α * p`, the `L^p` oscillation around the interval average is controlled by
`(b - a) ^ (α * p) * fracEnergyOn α p (Ioo a b) v`. -/
theorem setLIntegral_sub_setAverage_rpow_le_fracEnergy {a b α p : ℝ} (hab : a < b) (hp : 1 ≤ p)
    (hker : 0 ≤ 1 + α * p) {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b)) :
    ∫⁻ t in Ioo a b, ‖v t - ⨍ s in Ioo a b, v s‖ₑ ^ p ≤
      ENNReal.ofReal (b - a) ^ (α * p) * fracEnergyOn α p (Ioo a b) v := by
  have hvol : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have hL_pos : 0 < b - a := sub_pos.mpr hab
  have hI0 : volume (Ioo a b) ≠ 0 := by rw [hvol]; exact (ENNReal.ofReal_pos.mpr hL_pos).ne'
  have hIt : volume (Ioo a b) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hc_top : ENNReal.ofReal (b - a) ^ (1 + α * p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hker ENNReal.ofReal_ne_top
  have hstep1 :
      ∫⁻ t in Ioo a b, ‖v t - ⨍ s in Ioo a b, v s‖ₑ ^ p ≤
        (volume (Ioo a b))⁻¹ * ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ p := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI0)]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t _ ↦ ?_)
    exact enorm_const_sub_setAverage_rpow_le hp hI0 hIt hv (v t)
  have hstep2 :
      ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ p ≤
        ENNReal.ofReal (b - a) ^ (1 + α * p) * fracEnergyOn α p (Ioo a b) v := by
    rw [fracEnergyOn_def, intervalFracEnergy_def, ← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hts : ‖t - s‖ ≤ b - a := by
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    exact enorm_rpow_le_diam_mul_kernel hL_pos hker hp_pos hts
  have hcoef : (volume (Ioo a b))⁻¹ * ENNReal.ofReal (b - a) ^ (1 + α * p) =
      ENNReal.ofReal (b - a) ^ (α * p) := by
    rw [hvol, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.mpr hL_pos).ne' ENNReal.ofReal_ne_top]
    congr 1
    ring
  calc
    ∫⁻ t in Ioo a b, ‖v t - ⨍ s in Ioo a b, v s‖ₑ ^ p
        ≤ (volume (Ioo a b))⁻¹ * ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ p := hstep1
    _ ≤ (volume (Ioo a b))⁻¹ *
          (ENNReal.ofReal (b - a) ^ (1 + α * p) * fracEnergyOn α p (Ioo a b) v) := by gcongr
    _ = ENNReal.ofReal (b - a) ^ (α * p) * fracEnergyOn α p (Ioo a b) v := by
          rw [← mul_assoc, hcoef]

end PoincareAndJensen

end MeasureTheory
