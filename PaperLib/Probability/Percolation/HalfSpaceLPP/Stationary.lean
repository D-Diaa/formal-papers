/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Percolation.HalfSpaceLPP.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.SpinGlassConformalKPZ.BurkeQueue
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stationary Half-Space Exponential Last-Passage Percolation and Burke Stationarity

Pure-formalization under standard Lean axioms of the stationary half-space exponential
last-passage percolation (LPP)
model $L^\rho(E, \cdot)$ ($\rho \in (0, 1)$, $E = (k, 0)$), single-cell bulk and diagonal Burke
preservation, and half-space Burke stationarity along horizontal rows and vertical columns.

## Main declarations

- Single-cell and row Burke maps: `hsBurkeCell`, `hsBurkeCell_involutive`,
  `measurable_hsBurkeCell`, `measurePreserving_hsBurkeCell`, `hsBurkeRow`,
  `measurePreserving_hsBurkeRow`.
- Half-space LPP recurrences: `halfSpaceLPP_row0_step`, `halfSpaceLPP_leftBdry_step`,
  `halfSpaceLPP_diag_step`, `halfSpaceLPP_diag_step_sub`, `halfSpaceLPP_diag_step_from_prev`,
  `halfSpaceLPP_bulk_step`.
- Stationary weight model: `halfSpaceActiveSites`, `hsBoxSites`, `hsStatMarginal`,
  `hsStatBoxMeasure`, `extendBoxWeights`, `IsHalfSpaceStatWeights`, `isHalfSpaceStatWeights_iff`,
  `exists_isHalfSpaceStatWeights`, `not_isHalfSpaceStatWeights_zero`.
- Half-space Burke stationarity: `hsStatBox_measurePreserving_row_and_col_increments`,
  `IsHalfSpaceStatWeights.law_row_and_col_increments`,
  `IsHalfSpaceStatWeights.law_col_increments`, `IsHalfSpaceStatWeights.law_row_increments`,
  `IsHalfSpaceStatWeights.iIndepFun_col_increments`,
  `IsHalfSpaceStatWeights.iIndepFun_row_increments`, `IsHalfSpaceStatWeights.law_vert_increment`,
  `IsHalfSpaceStatWeights.law_horiz_increment`, `IsHalfSpaceStatWeights.law_col_diff`,
  `IsHalfSpaceStatWeights.law_row_diff`, `IsHalfSpaceStatWeights.law_col_rev_increments`,
  `IsHalfSpaceStatWeights.iIndepFun_col_rev_increments`, `halfSpaceLPP_col_neg_diff_eq_neg_sum`,
  `IsHalfSpaceStatWeights.law_col_neg_partialSums`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Single-Cell and Row Burke Transformations -/

section BurkeCellAndRow

/-- Single-cell bulk Burke involution
$(i, j, w) \mapsto (w + (i - j)_+, w + (j - i)_+, \min(i, j))$
sending incoming increments and bulk weight to outgoing increments and dual weight. -/
def hsBurkeCell (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.2 + max (x.1 - x.2.1) 0, x.2.2 + max (x.2.1 - x.1) 0, min x.1 x.2.1)

lemma hsBurkeCell_def (x : ℝ × ℝ × ℝ) :
    hsBurkeCell x = (x.2.2 + max (x.1 - x.2.1) 0, x.2.2 + max (x.2.1 - x.1) 0, min x.1 x.2.1) := by
  rfl

@[simp] lemma hsBurkeCell_fst (i j w : ℝ) :
    (hsBurkeCell (i, j, w)).1 = w + max (i - j) 0 := by rfl

@[simp] lemma hsBurkeCell_snd_fst (i j w : ℝ) :
    (hsBurkeCell (i, j, w)).2.1 = w + max (j - i) 0 := by rfl

@[simp] lemma hsBurkeCell_snd_snd (i j w : ℝ) : (hsBurkeCell (i, j, w)).2.2 = min i j := by rfl

/-- `hsBurkeCell` is an involution on $\mathbb{R}^3$. -/
theorem hsBurkeCell_involutive : Function.Involutive hsBurkeCell := by
  rintro ⟨i, j, w⟩; dsimp only [hsBurkeCell]
  rcases le_total i j with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), min_eq_left h, add_zero,
      show w - (w + (j - i)) = -(j - i) by ring, show w + (j - i) - w = j - i by ring,
      max_eq_right (by linarith), max_eq_left (sub_nonneg.mpr h), min_eq_left (by linarith)]
    ext <;> dsimp <;> ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), min_eq_right h, add_zero,
      show w + (i - j) - w = i - j by ring, show w - (w + (i - j)) = -(i - j) by ring,
      max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith), min_eq_right (by linarith)]
    ext <;> dsimp <;> ring

/-- Measurability of the single-cell Burke involution `hsBurkeCell`. -/
lemma measurable_hsBurkeCell : Measurable hsBurkeCell := by
  have h1 : Measurable fun x : ℝ × ℝ × ℝ ↦ x.1 := measurable_fst
  have h2 : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.1 := measurable_fst.comp measurable_snd
  have h3 : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.2 := measurable_snd.comp measurable_snd
  exact (h3.add ((h1.sub h2).max measurable_const)).prodMk
    ((h3.add ((h2.sub h1).max measurable_const)).prodMk (h1.min h2))

private lemma hsBurkeCell_shift_gt {d j w : ℝ} (hd : 0 < d) :
    hsBurkeCell (d + j, j, w) = (d + w, w, j) := by
  dsimp only [hsBurkeCell]
  rw [show d + j - j = d by ring, show j - (d + j) = -d by ring, max_eq_left hd.le,
    max_eq_right (by linarith : -d ≤ 0), min_eq_right (by linarith)]
  ext <;> dsimp <;> ring

private lemma hsBurkeCell_shift_lt {d i w : ℝ} (hd : 0 < d) :
    hsBurkeCell (i, d + i, w) = (w, d + w, i) := by
  dsimp only [hsBurkeCell]
  rw [show i - (d + i) = -d by ring, show d + i - i = d by ring,
    max_eq_right (by linarith : -d ≤ 0), max_eq_left hd.le, min_eq_left (by linarith)]
  ext <;> dsimp <;> ring

private noncomputable def hsBurkeDensity (ρ i j w : ℝ) : ℝ≥0∞ :=
  exponentialPDF (1 - ρ) i * (exponentialPDF ρ j * exponentialPDF 1 w)

private lemma hsBurkeDensity_of_nonneg {ρ i j w : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hw : 0 ≤ w) :
    hsBurkeDensity ρ i j w =
      ENNReal.ofReal ((1 - ρ) * ρ * Real.exp (-((1 - ρ) * i + ρ * j + w))) := by
  dsimp only [hsBurkeDensity]
  rw [exponentialPDF_of_nonneg hi, exponentialPDF_of_nonneg hj, exponentialPDF_of_nonneg hw,
    ← ENNReal.ofReal_mul (mul_nonneg hρ0.le (Real.exp_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (Real.exp_nonneg _))]
  congr 1
  have hexp : Real.exp (-((1 - ρ) * i)) * (Real.exp (-(ρ * j)) * Real.exp (-(1 * w))) =
      Real.exp (-((1 - ρ) * i + ρ * j + w)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (1 - ρ) * ρ * hexp

private lemma hsBurkeDensity_shift_gt {ρ d j w : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hd : 0 < d) :
    hsBurkeDensity ρ (d + j) j w = hsBurkeDensity ρ (d + w) w j := by
  by_cases hj : 0 ≤ j
  · by_cases hw : 0 ≤ w
    · rw [hsBurkeDensity_of_nonneg hρ0 hρ1 (by linarith) hj hw,
        hsBurkeDensity_of_nonneg hρ0 hρ1 (by linarith) hw hj]
      exact congrArg ENNReal.ofReal (congrArg ((1 - ρ) * ρ * ·) (congrArg Real.exp (by ring)))
    · simp [hsBurkeDensity, exponentialPDF_of_neg (not_le.mp hw)]
  · simp [hsBurkeDensity, exponentialPDF_of_neg (not_le.mp hj)]

private lemma hsBurkeDensity_shift_lt {ρ d i w : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hd : 0 < d) :
    hsBurkeDensity ρ i (d + i) w = hsBurkeDensity ρ w (d + w) i := by
  by_cases hi : 0 ≤ i
  · by_cases hw : 0 ≤ w
    · rw [hsBurkeDensity_of_nonneg hρ0 hρ1 hi (by linarith) hw,
        hsBurkeDensity_of_nonneg hρ0 hρ1 hw (by linarith) hi]
      exact congrArg ENNReal.ofReal (congrArg ((1 - ρ) * ρ * ·) (congrArg Real.exp (by ring)))
    · simp [hsBurkeDensity, exponentialPDF_of_neg (not_le.mp hw)]
  · simp [hsBurkeDensity, exponentialPDF_of_neg (not_le.mp hi)]

private lemma lintegral_lt_shift_swap {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, if a < b then g a b else 0) =
      ∫⁻ d : ℝ, if 0 < d then ∫⁻ a : ℝ, g a (d + a) else 0 := by
  have hshift : ∀ a : ℝ, (∫⁻ b : ℝ, if a < b then g a b else 0) =
      ∫⁻ d : ℝ, if 0 < d then g a (d + a) else 0 := fun a ↦ by
    rw [← lintegral_add_right_eq_self (fun b ↦ if a < b then g a b else 0) a]
    congr 1; ext d; simp only [lt_add_iff_pos_left]
  simp_rw [hshift]
  have hm : Measurable fun p : ℝ × ℝ ↦ if 0 < p.2 then g p.1 (p.2 + p.1) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hg.comp (measurable_fst.prodMk (measurable_snd.add measurable_fst))) measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun d ↦ ?_
  by_cases hd : 0 < d <;> simp [hd]

private lemma lintegral_split_gt_lt {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable fun x : ℝ × ℝ × ℝ ↦ H x.1 x.2.1 x.2.2) :
    (∫⁻ i : ℝ, ∫⁻ j : ℝ, ∫⁻ w : ℝ, H i j w) =
      (∫⁻ d : ℝ, if 0 < d then ∫⁻ j : ℝ, ∫⁻ w : ℝ, H (d + j) j w else 0) +
      (∫⁻ d : ℝ, if 0 < d then ∫⁻ i : ℝ, ∫⁻ w : ℝ, H i (d + i) w else 0) := by
  let g : ℝ → ℝ → ℝ≥0∞ := fun i j ↦ ∫⁻ w : ℝ, H i j w
  have hg : Measurable (Function.uncurry g) :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have hdiag : ∀ i : ℝ, (∫⁻ j : ℝ, g i j) =
      (∫⁻ j : ℝ, if j < i then g i j else 0) + (∫⁻ j : ℝ, if i < j then g i j else 0) :=
    fun i ↦ by
      have hae : (fun j : ℝ ↦ g i j) =ᵐ[volume]
          fun j : ℝ ↦ (if j < i then g i j else 0) + (if i < j then g i j else 0) := by
        have hne : ∀ᵐ j : ℝ ∂volume, j ≠ i := ae_iff.mpr (by simp)
        filter_upwards [hne] with j hj
        rcases lt_or_gt_of_ne hj with h | h <;> simp [h, not_lt.mpr h.le]
      rw [lintegral_congr_ae hae]
      exact lintegral_add_left (Measurable.ite measurableSet_Iio
        (hg.comp (measurable_const.prodMk measurable_id)) measurable_const) _
  have hm_gt : Measurable fun p : ℝ × ℝ ↦ if p.2 < p.1 then g p.1 p.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hg measurable_const
  change (∫⁻ i : ℝ, ∫⁻ j : ℝ, g i j) = _
  simp_rw [hdiag]
  rw [lintegral_add_left hm_gt.lintegral_prod_right', lintegral_lintegral_swap hm_gt.aemeasurable,
    lintegral_lt_shift_swap (g := fun j i ↦ g i j) (hg.comp measurable_swap),
    lintegral_lt_shift_swap hg]

private lemma lintegral_hsBurkeCell_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (hsBurkeCell x)
        ∂((expMeasure (1 - ρ)).prod ((expMeasure ρ).prod (expMeasure 1)))) =
      ∫⁻ x, F x ∂((expMeasure (1 - ρ)).prod ((expMeasure ρ).prod (expMeasure 1))) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm_pdf : ∀ r : ℝ, Measurable (exponentialPDF r) := fun r ↦
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have hexpand : ∀ G : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable G →
      (∫⁻ x, G x ∂((expMeasure (1 - ρ)).prod ((expMeasure ρ).prod (expMeasure 1)))) =
        ∫⁻ i : ℝ, ∫⁻ j : ℝ, ∫⁻ w : ℝ, G (i, j, w) * hsBurkeDensity ρ i j w :=
    fun G hG ↦ by
    rw [lintegral_prod _ hG.aemeasurable]
    have h1 : ∀ i : ℝ,
        (∫⁻ y : ℝ × ℝ, G (i, y) ∂((expMeasure ρ).prod (expMeasure 1))) =
        ∫⁻ j : ℝ, ∫⁻ w : ℝ, G (i, j, w) * (exponentialPDF ρ j * exponentialPDF 1 w) :=
      fun i ↦ by
      rw [lintegral_prod (f := fun y : ℝ × ℝ ↦ G (i, y))
          (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable,
        TauCeti.Probability.expMeasure_eq_withDensity ρ,
        lintegral_withDensity_eq_lintegral_mul _ (hm_pdf ρ)]
      · refine lintegral_congr fun j ↦ ?_
        have hm1 : Measurable fun w : ℝ ↦ G (i, j, w) :=
          hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        dsimp only [Pi.mul_apply]
        rw [TauCeti.Probability.expMeasure_eq_withDensity 1,
          lintegral_withDensity_eq_lintegral_mul _ (hm_pdf 1) hm1,
          ← lintegral_const_mul _ ((hm_pdf 1).mul hm1)]
        exact lintegral_congr fun w ↦ by dsimp only [Pi.mul_apply]; ring
      · exact (hG.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
    simp_rw [h1]
    have hm_all : Measurable fun p : (ℝ × ℝ) × ℝ ↦
        G (p.1.1, p.1.2, p.2) * (exponentialPDF ρ p.1.2 * exponentialPDF 1 p.2) :=
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (((hm_pdf ρ).comp (measurable_snd.comp measurable_fst)).mul
          ((hm_pdf 1).comp measurable_snd))
    rw [TauCeti.Probability.expMeasure_eq_withDensity (1 - ρ),
      lintegral_withDensity_eq_lintegral_mul _ (hm_pdf (1 - ρ))]
    · refine lintegral_congr fun i ↦ ?_
      dsimp only [Pi.mul_apply]
      have hm_in : Measurable fun p : ℝ × ℝ ↦
          G (i, p.1, p.2) * (exponentialPDF ρ p.1 * exponentialPDF 1 p.2) :=
        hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      rw [← lintegral_const_mul _ hm_in.lintegral_prod_right']
      refine lintegral_congr fun j ↦ ?_
      have hm2 : Measurable fun w : ℝ ↦
          G (i, j, w) * (exponentialPDF ρ j * exponentialPDF 1 w) :=
        hm_in.comp (measurable_const.prodMk measurable_id)
      dsimp only; rw [← lintegral_const_mul _ hm2]
      exact lintegral_congr fun w ↦ by dsimp only [hsBurkeDensity]; ring
    · exact hm_all.lintegral_prod_right'.lintegral_prod_right'
  have hρ_m : Measurable fun x : ℝ × ℝ × ℝ ↦ hsBurkeDensity ρ x.1 x.2.1 x.2.2 :=
    ((hm_pdf (1 - ρ)).comp measurable_fst).mul
      (((hm_pdf ρ).comp (measurable_fst.comp measurable_snd)).mul
        ((hm_pdf 1).comp (measurable_snd.comp measurable_snd)))
  rw [hexpand (fun x ↦ F (hsBurkeCell x)) (hF.comp measurable_hsBurkeCell), hexpand F hF,
    lintegral_split_gt_lt ((hF.comp measurable_hsBurkeCell).mul hρ_m),
    lintegral_split_gt_lt (hF.mul hρ_m)]
  congr 1
  · refine lintegral_congr fun d ↦ ?_
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceIte]
      have hcongr : ∀ j w : ℝ, F (hsBurkeCell (d + j, j, w)) * hsBurkeDensity ρ (d + j) j w =
          F (d + w, w, j) * hsBurkeDensity ρ (d + w) w j := fun j w ↦ by
        rw [hsBurkeCell_shift_gt hd, hsBurkeDensity_shift_gt hρ0 hρ1 hd]
      simp_rw [hcongr]
      have hm : Measurable (Function.uncurry fun j w : ℝ ↦
          F (d + w, w, j) * hsBurkeDensity ρ (d + w) w j) :=
        (hF.comp ((measurable_const.add measurable_snd).prodMk
          (measurable_snd.prodMk measurable_fst))).mul
          (hρ_m.comp ((measurable_const.add measurable_snd).prodMk
            (measurable_snd.prodMk measurable_fst)))
      exact lintegral_lintegral_swap hm.aemeasurable
    · simp only [hd, ↓reduceIte]
  · refine lintegral_congr fun d ↦ ?_
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceIte]
      have hcongr : ∀ i w : ℝ, F (hsBurkeCell (i, d + i, w)) * hsBurkeDensity ρ i (d + i) w =
          F (w, d + w, i) * hsBurkeDensity ρ w (d + w) i := fun i w ↦ by
        rw [hsBurkeCell_shift_lt hd, hsBurkeDensity_shift_lt hρ0 hρ1 hd]
      simp_rw [hcongr]
      have hm : Measurable (Function.uncurry fun i w : ℝ ↦
          F (w, d + w, i) * hsBurkeDensity ρ w (d + w) i) :=
        (hF.comp (measurable_snd.prodMk
          ((measurable_const.add measurable_snd).prodMk measurable_fst))).mul
          (hρ_m.comp (measurable_snd.prodMk
            ((measurable_const.add measurable_snd).prodMk measurable_fst)))
      exact lintegral_lintegral_swap hm.aemeasurable
    · simp only [hd, ↓reduceIte]

/-- **Single-cell bulk Burke preservation**: for $0 < \rho < 1$, `hsBurkeCell` preserves the
product measure $\mathrm{Exp}(1 - \rho) \otimes \mathrm{Exp}(\rho) \otimes \mathrm{Exp}(1)$. -/
theorem measurePreserving_hsBurkeCell {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    MeasurePreserving hsBurkeCell
      ((expMeasure (1 - ρ)).prod ((expMeasure ρ).prod (expMeasure 1)))
      ((expMeasure (1 - ρ)).prod ((expMeasure ρ).prod (expMeasure 1))) := by
  refine ⟨measurable_hsBurkeCell, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_hsBurkeCell hs,
    ← lintegral_indicator_one (measurable_hsBurkeCell hs), ← lintegral_indicator_one hs]
  have heq : (hsBurkeCell ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) =
      fun x ↦ s.indicator 1 (hsBurkeCell x) := by
    ext x; by_cases hx : hsBurkeCell x ∈ s <;> simp [hx]
  rw [heq]; exact lintegral_hsBurkeCell_eq hρ0 hρ1 (measurable_const.indicator hs)

/-- One-row Burke transformation processing $m$ bulk cells from left to right. -/
def hsBurkeRow : ∀ m : ℕ,
    (Fin m → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ) × ℝ × (Fin m → ℝ)
  | 0, x => x
  | m + 1, (I, j, w) =>
      let c := hsBurkeCell (I 0, j, w 0)
      let rest := hsBurkeRow m (Fin.tail I, c.2.1, Fin.tail w)
      (Fin.cons c.1 rest.1, rest.2.1, Fin.cons c.2.2 rest.2.2)

@[simp] lemma hsBurkeRow_zero (x : (Fin 0 → ℝ) × ℝ × (Fin 0 → ℝ)) :
    hsBurkeRow 0 x = x := by rfl

lemma hsBurkeRow_succ (m : ℕ) (I : Fin (m + 1) → ℝ) (j : ℝ) (w : Fin (m + 1) → ℝ) :
    hsBurkeRow (m + 1) (I, j, w) =
      let c := hsBurkeCell (I 0, j, w 0)
      let rest := hsBurkeRow m (Fin.tail I, c.2.1, Fin.tail w)
      (Fin.cons c.1 rest.1, rest.2.1, Fin.cons c.2.2 rest.2.2) := by rfl

private lemma measurePreserving_regroup2x2 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) :=
  (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm.comp
    (((MeasurePreserving.id μ₁).prod
      ((measurePreserving_prodAssoc μ₃ μ₂ μ₄).comp
        (((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod
          (MeasurePreserving.id μ₄)).comp
          (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm))).comp
      (measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)))

private lemma measurePreserving_swap_triple {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2))
      (μ₁.prod (μ₂.prod μ₃)) (μ₂.prod (μ₁.prod μ₃)) :=
  (measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp
    (((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)).prod
      (MeasurePreserving.id μ₃)).comp
      (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm)

/-- **One-row Burke preservation**: `hsBurkeRow m` preserves
$\mathrm{Exp}(1 - \rho)^{\otimes m} \otimes \mathrm{Exp}(\rho) \otimes \mathrm{Exp}(1)^{\otimes m}$
for $0 < \rho < 1$. -/
theorem measurePreserving_hsBurkeRow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    MeasurePreserving (hsBurkeRow m)
      ((Measure.pi fun _ : Fin m ↦ expMeasure (1 - ρ)).prod
        ((expMeasure ρ).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1)))
      ((Measure.pi fun _ : Fin m ↦ expMeasure (1 - ρ)).prod
        ((expMeasure ρ).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1))) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction m with
  | zero => exact MeasurePreserving.id _
  | succ m ih =>
    let μ₁ := expMeasure (1 - ρ); let μ₂ := expMeasure ρ; let μ₃ := expMeasure 1
    let μI := Measure.pi fun _ : Fin m ↦ μ₁; let μW := Measure.pi fun _ : Fin m ↦ μ₃
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have heI : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ₁) (μ₁.prod μI) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0
    have heW : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ₃) (μ₃.prod μW) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₃) 0
    have h1 := heI.prod ((MeasurePreserving.id μ₂).prod heW)
    have h2 := (measurePreserving_regroup2x2 μ₁ μI (μ₂.prod μ₃) μW).comp
      ((MeasurePreserving.id (μ₁.prod μI)).prod
        (measurePreserving_prodAssoc μ₂ μ₃ μW).symm)
    have h3 := (measurePreserving_hsBurkeCell hρ0 hρ1).prod (MeasurePreserving.id (μI.prod μW))
    have h4 := ((MeasurePreserving.id (μ₁.prod μ₃)).prod
      (measurePreserving_swap_triple μ₂ μI μW)).comp
      ((measurePreserving_prodAssoc (μ₁.prod μ₃) μ₂ (μI.prod μW)).comp
        ((((measurePreserving_prodAssoc μ₁ μ₃ μ₂).symm).prod
          (MeasurePreserving.id (μI.prod μW))).comp
          (((MeasurePreserving.id μ₁).prod
            (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃))).prod
            (MeasurePreserving.id (μI.prod μW)))))
    have h5 := (MeasurePreserving.id (μ₁.prod μ₃)).prod ih
    have h6 := ((MeasurePreserving.id (μ₁.prod μI)).prod
      (measurePreserving_swap_triple μ₃ μ₂ μW)).comp
      (measurePreserving_regroup2x2 μ₁ μ₃ μI (μ₂.prod μW))
    have h7 := (heI.symm e).prod ((MeasurePreserving.id μ₂).prod (heW.symm e))
    convert h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))) using 1
    have hpa : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
        (a : α) (b : β) (c : γ), MeasurableEquiv.prodAssoc ((a, b), c) = (a, (b, c)) :=
      fun _ _ _ ↦ rfl
    have hpas : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
        (a : α) (b : β) (c : γ), MeasurableEquiv.prodAssoc.symm (a, (b, c)) = ((a, b), c) :=
      fun _ _ _ ↦ rfl
    have he0 : ∀ f : Fin (m + 1) → ℝ, e f = (f 0, Fin.tail f) := fun _ ↦ rfl
    have hes : ∀ (a : ℝ) (f : Fin m → ℝ), e.symm (a, f) = Fin.cons a f := fun _ _ ↦ by
      ext c; cases c using Fin.cases <;> rfl
    funext ⟨I, j, W⟩
    dsimp only [hsBurkeRow, Function.comp_apply, Prod.map_apply, id_eq]
    rw [he0, he0, hpas]
    rcases hcell : hsBurkeCell (I 0, j, W 0) with ⟨i', j', w'⟩
    dsimp only [Prod.map_apply, Prod.swap, id_eq]; rw [hpas, hpa]
    rcases hrow : hsBurkeRow m (Fin.tail I, j', Fin.tail W) with ⟨I'', j'', W''⟩
    dsimp only [Prod.map_apply, id_eq]; rw [hes, hes]
    simp only [hcell, Prod.map_apply, Prod.swap, id_eq, hrow]

private lemma hsBurkeRow_eq_diffs (m : ℕ) (f₀ f₁ : ℕ → ℝ) (w : Fin m → ℝ)
    (hstep : ∀ c : Fin m, f₁ (c.1 + 1) = max (f₁ c.1) (f₀ (c.1 + 1)) + w c) :
    (∀ c : Fin m,
        (hsBurkeRow m (fun r : Fin m ↦ f₀ (r.1 + 1) - f₀ r.1, f₁ 0 - f₀ 0, w)).1 c =
          f₁ (c.1 + 1) - f₁ c.1) ∧
      (hsBurkeRow m (fun r : Fin m ↦ f₀ (r.1 + 1) - f₀ r.1, f₁ 0 - f₀ 0, w)).2.1 =
        f₁ m - f₀ m := by
  induction m generalizing f₀ f₁ with
  | zero => exact ⟨fun c ↦ Fin.elim0 c, rfl⟩
  | succ m ih =>
    have h0 : f₁ 1 = max (f₁ 0) (f₀ 1) + w 0 := by simpa using hstep 0
    have hc1 : (hsBurkeCell (f₀ 1 - f₀ 0, f₁ 0 - f₀ 0, w 0)).1 = f₁ 1 - f₁ 0 := by
      rw [hsBurkeCell_fst, h0]
      rcases le_total (f₁ 0) (f₀ 1) with hle | hle
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
    have hc2 : (hsBurkeCell (f₀ 1 - f₀ 0, f₁ 0 - f₀ 0, w 0)).2.1 = f₁ 1 - f₀ 1 := by
      rw [hsBurkeCell_snd_fst, h0]
      rcases le_total (f₁ 0) (f₀ 1) with hle | hle
      · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
      · rw [max_eq_left hle, max_eq_left (by linarith)]; ring
    have hih := ih (fun c ↦ f₀ (c + 1)) (fun c ↦ f₁ (c + 1)) (Fin.tail w)
      (fun c ↦ by simpa [Fin.tail] using hstep c.succ)
    have htail : Fin.tail (fun r : Fin (m + 1) ↦ f₀ (r.1 + 1) - f₀ r.1) =
        fun r : Fin m ↦ f₀ (r.1 + 1 + 1) - f₀ (r.1 + 1) := by ext r; rfl
    refine ⟨fun c ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun c' ↦ ?_) c
      · simpa only [hsBurkeRow_succ, Fin.cons_zero, Fin.val_zero, zero_add] using hc1
      · simpa only [hsBurkeRow_succ, Fin.cons_succ, Fin.val_zero, zero_add, htail, hc2,
          Fin.val_succ] using hih.1 c'
    · simpa only [hsBurkeRow_succ, Fin.val_zero, zero_add, htail, hc2] using hih.2

end BurkeCellAndRow

/-! ### 2. Half-Space LPP Dynamic-Programming Recurrences -/

section HalfSpaceDP

private lemma isHalfSpacePath_split_last {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsHalfSpacePath a b π) (hne : a ≠ b) (W : ℕ → ℕ → ℝ) :
    ∃ (p : ℕ × ℕ) (π' : List (ℕ × ℕ)), IsHalfSpacePath a p π' ∧
      (b = (p.1 + 1, p.2) ∨ b = (p.1, p.2 + 1)) ∧
      pathWeight W π = pathWeight W π' + W b.1 b.2 := by
  have hπd := (isHalfSpacePath_iff.mp hπ).1
  have hlen := hπd.length_eq; obtain ⟨hab1, hab2⟩ := coordLe_iff.mp hπd.coordLe
  have hge2 : 2 ≤ π.length := by by_contra hlt; exact hne (Prod.ext (by omega) (by omega))
  have hr : π.length - 2 < π.length := by omega
  have hr1 : π.length - 2 + 1 < π.length := by omega
  obtain ⟨hpre, _, _⟩ := hπ.split_at_index hr
  have hstep := hπd.step_getElem (r := π.length - 2) hr1
  have hlast : π[π.length - 2 + 1]'hr1 = b := by
    convert hπd.getElem_length_sub_one using 2; omega
  rw [hlast] at hstep
  have htake : π = π.take (π.length - 2 + 1) ++ [b] := by
    have h1 : π.take (π.length - 2 + 1 + 1) = π := by
      rw [show π.length - 2 + 1 + 1 = π.length by omega, List.take_length]
    conv_lhs => rw [← h1, List.take_succ_eq_append_getElem hr1, hlast]
  refine ⟨π[π.length - 2]'hr, π.take (π.length - 2 + 1), hpre, hstep, ?_⟩
  conv_lhs => rw [htake]; exact pathWeight_snoc W (isHalfSpacePath_iff.mp hpre).1.ne_nil b

private lemma halfSpaceLPP_add_step_le (W : ℕ → ℕ → ℝ) {a p b : ℕ × ℕ}
    (hap : coordLe a p) (ha : a.2 ≤ a.1) (hp : p.2 ≤ p.1) (hb : b.2 ≤ b.1)
    (hstep : b = (p.1 + 1, p.2) ∨ b = (p.1, p.2 + 1)) :
    halfSpaceLPP W a p + W b.1 b.2 ≤ halfSpaceLPP W a b := by
  obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W a p hap ha hp
  have hπ' : IsHalfSpacePath a b (π ++ [b]) :=
    isHalfSpacePath_iff.mpr
      ⟨(isHalfSpacePath_iff.mp hπ).1.snoc hstep,
        fun q hq ↦ (List.mem_append.mp hq).elim ((isHalfSpacePath_iff.mp hπ).2 q) fun hq' ↦ by
          simp only [List.mem_singleton] at hq'; exact hq' ▸ hb⟩
  rw [← hw, ← pathWeight_snoc W (isHalfSpacePath_iff.mp hπ).1.ne_nil b]
  exact pathWeight_le_halfSpaceLPP W hπ'

/-- Row-$0$ dynamic-programming step for half-space LPP starting from $(k, 0)$. -/
theorem halfSpaceLPP_row0_step (W : ℕ → ℕ → ℝ) {k i : ℕ} (hki : k ≤ i) :
    halfSpaceLPP W (k, 0) (i + 1, 0) = halfSpaceLPP W (k, 0) (i, 0) + W (i + 1) 0 := by
  apply le_antisymm
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (k, 0) (i + 1, 0)
      (coordLe_iff.mpr ⟨by omega, le_rfl⟩) (Nat.zero_le k) (Nat.zero_le _)
    obtain ⟨p, π', hπ', hstep, hpw⟩ := isHalfSpacePath_split_last hπ (by simp; omega) W
    rcases hstep with hs | hs
    · have hp : p = (i, 0) := Prod.ext (by have := congrArg Prod.fst hs; dsimp at this; omega)
        (by have := congrArg Prod.snd hs; dsimp at this; omega)
      subst hp; linarith [pathWeight_le_halfSpaceLPP W hπ']
    · exfalso; have := congrArg Prod.snd hs; dsimp at this; omega
  · exact halfSpaceLPP_add_step_le W (a := (k, 0)) (p := (i, 0)) (b := (i + 1, 0))
      (coordLe_iff.mpr ⟨hki, le_rfl⟩) (Nat.zero_le k) (Nat.zero_le i) (Nat.zero_le _) (Or.inl rfl)

/-- Left/diagonal boundary dynamic-programming step at `(max k (j + 1), j + 1)`:
the unique reachable predecessor in `halfQuadrant` is `(max k (j + 1), j)`. -/
theorem halfSpaceLPP_leftBdry_step (W : ℕ → ℕ → ℝ) (k j : ℕ) :
    halfSpaceLPP W (k, 0) (max k (j + 1), j + 1) =
      halfSpaceLPP W (k, 0) (max k (j + 1), j) + W (max k (j + 1)) (j + 1) := by
  set l := max k (j + 1)
  have hkl : k ≤ l := le_max_left k (j + 1); have hjl : j + 1 ≤ l := le_max_right k (j + 1)
  apply le_antisymm
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (k, 0) (l, j + 1)
      (coordLe_iff.mpr ⟨hkl, Nat.zero_le _⟩) (Nat.zero_le k) hjl
    obtain ⟨p, π', hπ', hstep, hpw⟩ := isHalfSpacePath_split_last hπ (by simp) W
    obtain ⟨hp1, _⟩ := coordLe_iff.mp (isHalfSpacePath_iff.mp hπ').1.coordLe
    have hp_hs : p.2 ≤ p.1 := mem_halfQuadrant.mp hπ'.end_mem_halfQuadrant
    rcases hstep with hs | hs
    · exfalso; have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs; dsimp at h1 h2
      have hl_eq : l = k ∨ l = j + 1 := max_choice k (j + 1)
      rcases hl_eq with hl | hl <;> omega
    · have hp : p = (l, j) := Prod.ext (by have := congrArg Prod.fst hs; dsimp at this; omega)
        (by have := congrArg Prod.snd hs; dsimp at this; omega)
      subst hp; linarith [pathWeight_le_halfSpaceLPP W hπ']
  · exact halfSpaceLPP_add_step_le W (a := (k, 0)) (p := (l, j)) (b := (l, j + 1))
      (coordLe_iff.mpr ⟨hkl, Nat.zero_le j⟩) (Nat.zero_le k) (by omega) hjl (Or.inr rfl)

/-- Diagonal boundary dynamic-programming step at $(i, i)$ for $i \ge \max(1, k)$. -/
theorem halfSpaceLPP_diag_step (W : ℕ → ℕ → ℝ) {k i : ℕ} (hi : max 1 k ≤ i) :
    halfSpaceLPP W (k, 0) (i, i) = halfSpaceLPP W (k, 0) (i, i - 1) + W i i := by
  have h := halfSpaceLPP_leftBdry_step W k (i - 1)
  rwa [Nat.sub_add_cancel (le_trans (le_max_left 1 k) hi),
    max_eq_right (le_trans (le_max_right 1 k) hi)] at h

/-- Diagonal vertical increment equals the diagonal site weight $\omega_{i,i}$. -/
theorem halfSpaceLPP_diag_step_sub (W : ℕ → ℕ → ℝ) {k i : ℕ} (hi : max 1 k ≤ i) :
    halfSpaceLPP W (k, 0) (i, i) - halfSpaceLPP W (k, 0) (i, i - 1) = W i i := by
  rw [halfSpaceLPP_diag_step W hi, add_sub_cancel_left]

/-- Diagonal increment decomposition along $(i - 1, i - 1) \to (i, i - 1) \to (i, i)$. -/
theorem halfSpaceLPP_diag_step_from_prev (W : ℕ → ℕ → ℝ) {k i : ℕ}
    (hi : max 1 k ≤ i) :
    halfSpaceLPP W (k, 0) (i, i) - halfSpaceLPP W (k, 0) (i - 1, i - 1) =
      (halfSpaceLPP W (k, 0) (i, i - 1) - halfSpaceLPP W (k, 0) (i - 1, i - 1)) + W i i := by
  rw [halfSpaceLPP_diag_step W hi]; ring

/-- Bulk dynamic-programming recurrence at `(i, j + 1)` when `max k (j + 1) < i`. -/
theorem halfSpaceLPP_bulk_step (W : ℕ → ℕ → ℝ) {k i j : ℕ} (hi : max k (j + 1) < i) :
    halfSpaceLPP W (k, 0) (i, j + 1) =
      max (halfSpaceLPP W (k, 0) (i - 1, j + 1)) (halfSpaceLPP W (k, 0) (i, j)) + W i (j + 1) := by
  have hki : k < i := lt_of_le_of_lt (le_max_left k (j + 1)) hi
  have hji : j + 1 < i := lt_of_le_of_lt (le_max_right k (j + 1)) hi
  apply le_antisymm
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (k, 0) (i, j + 1)
      (coordLe_iff.mpr ⟨by omega, Nat.zero_le _⟩) (Nat.zero_le k) (by omega)
    obtain ⟨p, π', hπ', hstep, hpw⟩ := isHalfSpacePath_split_last hπ (by simp) W
    rcases hstep with hs | hs
    · have hp : p = (i - 1, j + 1) := Prod.ext
        (by have := congrArg Prod.fst hs; dsimp at this; omega)
        (by have := congrArg Prod.snd hs; dsimp at this; omega)
      subst hp; linarith [pathWeight_le_halfSpaceLPP W hπ',
        le_max_left (halfSpaceLPP W (k, 0) (i - 1, j + 1)) (halfSpaceLPP W (k, 0) (i, j))]
    · have hp : p = (i, j) := Prod.ext (by have := congrArg Prod.fst hs; dsimp at this; omega)
        (by have := congrArg Prod.snd hs; dsimp at this; omega)
      subst hp; linarith [pathWeight_le_halfSpaceLPP W hπ',
        le_max_right (halfSpaceLPP W (k, 0) (i - 1, j + 1)) (halfSpaceLPP W (k, 0) (i, j))]
  · have hL := halfSpaceLPP_add_step_le W (a := (k, 0)) (p := (i - 1, j + 1)) (b := (i, j + 1))
      (coordLe_iff.mpr ⟨by omega, Nat.zero_le _⟩) (Nat.zero_le k) (by omega) (by omega)
      (Or.inl (Prod.ext (by omega) rfl))
    have hD := halfSpaceLPP_add_step_le W (a := (k, 0)) (p := (i, j)) (b := (i, j + 1))
      (coordLe_iff.mpr ⟨by omega, Nat.zero_le _⟩) (Nat.zero_le k) (by omega) (by omega)
      (Or.inr rfl)
    rcases le_total (halfSpaceLPP W (k, 0) (i - 1, j + 1)) (halfSpaceLPP W (k, 0) (i, j)) with
      hle | hle
    · rw [max_eq_right hle]; exact hD
    · rw [max_eq_left hle]; exact hL

end HalfSpaceDP

/-! ### 3. Stationary Half-Space Weights and Canonical Product Measures -/

section StationaryWeights

/-- Active sites $\mathcal{H}_E \setminus \{E\} = \{(i, j) \mid k \le i,\ j \le i,\
(i, j) \ne (k, 0)\}$ for stationary half-space LPP starting at $E = (k, 0)$. -/
def halfSpaceActiveSites (k : ℕ) : Set (ℕ × ℕ) :=
  {p | k ≤ p.1 ∧ p.2 ≤ p.1 ∧ p ≠ (k, 0)}

lemma halfSpaceActiveSites_def (k : ℕ) :
    halfSpaceActiveSites k = {p : ℕ × ℕ | k ≤ p.1 ∧ p.2 ≤ p.1 ∧ p ≠ (k, 0)} := by rfl

@[simp] lemma mem_halfSpaceActiveSites {k : ℕ} {p : ℕ × ℕ} :
    p ∈ halfSpaceActiveSites k ↔ k ≤ p.1 ∧ p.2 ≤ p.1 ∧ p ≠ (k, 0) := Iff.rfl

/-- Active sites in $[k, N] \times [0, M] \cap (\mathcal{H}_E \setminus \{E\})$. -/
def hsBoxSites (k N M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc k N ×ˢ Finset.Icc 0 M).filter fun p ↦ p.2 ≤ p.1 ∧ p ≠ (k, 0)

lemma hsBoxSites_def (k N M : ℕ) :
    hsBoxSites k N M =
      (Finset.Icc k N ×ˢ Finset.Icc 0 M).filter fun p ↦ p.2 ≤ p.1 ∧ p ≠ (k, 0) := by rfl

@[simp] lemma mem_hsBoxSites {k N M : ℕ} {p : ℕ × ℕ} :
    p ∈ hsBoxSites k N M ↔
      k ≤ p.1 ∧ p.1 ≤ N ∧ p.2 ≤ M ∧ p.2 ≤ p.1 ∧ p ≠ (k, 0) := by
  simp only [hsBoxSites_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.zero_le,
    true_and]; tauto

/-- Site marginal law in the stationary half-space model with density $\rho$ from $(k, 0)$:
$\mathrm{Exp}(1 - \rho)$ on $\mathcal{R}_x^E$, $\mathrm{Exp}(\rho)$ on
$\mathcal{R}_y^E \setminus \{E\}$, $\mathrm{Exp}(1)$ on $\mathcal{B}^E$, and $\delta_0$ else. -/
noncomputable def hsStatMarginal (k : ℕ) (ρ : ℝ) (p : ℕ × ℕ) : Measure ℝ := by
  classical
  exact if p ∈ halfSpaceHorizBdry k then expMeasure (1 - ρ)
    else if p ∈ halfSpaceVertBdry k ∧ p ≠ (k, 0) then expMeasure ρ
    else if p ∈ halfSpaceBulk k then expMeasure 1
    else Measure.dirac 0

lemma hsStatMarginal_def (k : ℕ) (ρ : ℝ) (p : ℕ × ℕ) :
    hsStatMarginal k ρ p =
      (by
        classical
        exact if p ∈ halfSpaceHorizBdry k then expMeasure (1 - ρ)
          else if p ∈ halfSpaceVertBdry k ∧ p ≠ (k, 0) then expMeasure ρ
          else if p ∈ halfSpaceBulk k then expMeasure 1
          else Measure.dirac 0) := by rfl

@[simp] lemma hsStatMarginal_horizBdry {k : ℕ} (ρ : ℝ) {i : ℕ} (hi : k < i) :
    hsStatMarginal k ρ (i, 0) = expMeasure (1 - ρ) := by
  classical simp [hsStatMarginal_def, hi]

@[simp] lemma hsStatMarginal_vertBdry {k : ℕ} (ρ : ℝ) {p : ℕ × ℕ}
    (hp : p ∈ halfSpaceVertBdry k) (hne : p ≠ (k, 0)) :
    hsStatMarginal k ρ p = expMeasure ρ := by
  classical
  have hnotH : p ∉ halfSpaceHorizBdry k := by
    simp only [mem_halfSpaceHorizBdry, not_and]; intro hlt h0
    simp only [mem_halfSpaceVertBdry] at hp; rcases hp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rw [hsStatMarginal_def, ite_eq_right hnotH, ite_eq_left ⟨hp, hne⟩]

@[simp] lemma hsStatMarginal_bulk {k : ℕ} (ρ : ℝ) {p : ℕ × ℕ}
    (hp : p ∈ halfSpaceBulk k) :
    hsStatMarginal k ρ p = expMeasure 1 := by
  classical
  have hp' := mem_halfSpaceBulk.1 hp
  have hnotH : p ∉ halfSpaceHorizBdry k := by simp only [mem_halfSpaceHorizBdry]; omega
  have hnotV : ¬ (p ∈ halfSpaceVertBdry k ∧ p ≠ (k, 0)) := by
    simp only [mem_halfSpaceVertBdry]; omega
  rw [hsStatMarginal_def, ite_eq_right hnotH, ite_eq_right hnotV, ite_eq_left hp]

@[simp] lemma hsStatMarginal_start (k : ℕ) (ρ : ℝ) :
    hsStatMarginal k ρ (k, 0) = Measure.dirac 0 := by classical simp [hsStatMarginal_def]

/-- Every marginal `hsStatMarginal k ρ p` is a probability measure for $0 < \rho < 1$. -/
lemma isProbabilityMeasure_hsStatMarginal {k : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (p : ℕ × ℕ) : IsProbabilityMeasure (hsStatMarginal k ρ p) := by
  classical
  rw [hsStatMarginal_def]; split_ifs
  · exact isProbabilityMeasure_expMeasure (by linarith)
  · exact isProbabilityMeasure_expMeasure hρ0
  · exact isProbabilityMeasure_expMeasure zero_lt_one
  · infer_instance

/-- Canonical finite product measure of stationary half-space weights on `hsBoxSites k N M`. -/
noncomputable def hsStatBoxMeasure (k N M : ℕ) (ρ : ℝ) : Measure (hsBoxSites k N M → ℝ) :=
  Measure.pi fun p : hsBoxSites k N M ↦ hsStatMarginal k ρ p.1

lemma hsStatBoxMeasure_def (k N M : ℕ) (ρ : ℝ) :
    hsStatBoxMeasure k N M ρ =
      Measure.pi fun p : hsBoxSites k N M ↦ hsStatMarginal k ρ p.1 := by rfl

/-- `hsStatBoxMeasure k N M ρ` is a probability measure for $0 < \rho < 1$. -/
lemma isProbabilityMeasure_hsStatBoxMeasure (k N M : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    IsProbabilityMeasure (hsStatBoxMeasure k N M ρ) := by
  have _ : ∀ p : hsBoxSites k N M, IsProbabilityMeasure (hsStatMarginal k ρ p.1) := fun p ↦
    isProbabilityMeasure_hsStatMarginal hρ0 hρ1 p.1
  rw [hsStatBoxMeasure_def]; infer_instance

/-- Zero-extension of a finite weight configuration on `hsBoxSites k N M`
to `ℕ → ℕ → ℝ`. -/
def extendBoxWeights {k N M : ℕ} (w : hsBoxSites k N M → ℝ) (i j : ℕ) : ℝ :=
  if h : (i, j) ∈ hsBoxSites k N M then w ⟨(i, j), h⟩ else 0

lemma extendBoxWeights_def {k N M : ℕ} (w : hsBoxSites k N M → ℝ) (i j : ℕ) :
    extendBoxWeights w i j =
      if h : (i, j) ∈ hsBoxSites k N M then w ⟨(i, j), h⟩ else 0 := by rfl

@[simp] lemma extendBoxWeights_of_mem {k N M : ℕ} (w : hsBoxSites k N M → ℝ) {i j : ℕ}
    (h : (i, j) ∈ hsBoxSites k N M) : extendBoxWeights w i j = w ⟨(i, j), h⟩ := by
  rw [extendBoxWeights_def]; exact dite_eq_left h

@[simp] lemma extendBoxWeights_of_notMem {k N M : ℕ} (w : hsBoxSites k N M → ℝ) {i j : ℕ}
    (h : (i, j) ∉ hsBoxSites k N M) : extendBoxWeights w i j = 0 := by
  rw [extendBoxWeights_def]; exact dite_eq_right h

lemma measurable_extendBoxWeights (k N M i j : ℕ) :
    Measurable fun w : hsBoxSites k N M → ℝ ↦ extendBoxWeights w i j := by
  by_cases h : (i, j) ∈ hsBoxSites k N M
  · simpa only [extendBoxWeights_of_mem _ h] using
      (measurable_pi_apply (⟨(i, j), h⟩ : hsBoxSites k N M))
  · simpa only [extendBoxWeights_of_notMem _ h] using measurable_const

/-- Predicate asserting that `W` is a stationary half-space exponential weight field on `(Ω, μ)`
with starting point $E = (k, 0)$ and density $\rho$: $W_{k,0} = 0$, active weights are mutually
independent, with laws $\mathrm{Exp}(1 - \rho)$ on $\mathcal{R}_x^E$, $\mathrm{Exp}(\rho)$ on
$\mathcal{R}_y^E \setminus \{E\}$, and $\mathrm{Exp}(1)$ on $\mathcal{B}^E$. -/
def IsHalfSpaceStatWeights {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (ρ : ℝ) (W : Ω → ℕ → ℕ → ℝ) : Prop :=
  (∀ ω, W ω k 0 = 0) ∧
    iIndepFun (fun (p : halfSpaceActiveSites k) ω ↦ W ω p.1.1 p.1.2) μ ∧
    (∀ i, k < i → μ.map (fun ω ↦ W ω i 0) = expMeasure (1 - ρ)) ∧
    (∀ p ∈ halfSpaceVertBdry k, p ≠ (k, 0) →
      μ.map (fun ω ↦ W ω p.1 p.2) = expMeasure ρ) ∧
    (∀ p ∈ halfSpaceBulk k, μ.map (fun ω ↦ W ω p.1 p.2) = expMeasure 1)

lemma isHalfSpaceStatWeights_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {ρ : ℝ} {W : Ω → ℕ → ℕ → ℝ} :
    IsHalfSpaceStatWeights μ k ρ W ↔
      (∀ ω, W ω k 0 = 0) ∧
        iIndepFun (fun (p : halfSpaceActiveSites k) ω ↦ W ω p.1.1 p.1.2) μ ∧
        (∀ i, k < i → μ.map (fun ω ↦ W ω i 0) = expMeasure (1 - ρ)) ∧
        (∀ p ∈ halfSpaceVertBdry k, p ≠ (k, 0) →
          μ.map (fun ω ↦ W ω p.1 p.2) = expMeasure ρ) ∧
        (∀ p ∈ halfSpaceBulk k, μ.map (fun ω ↦ W ω p.1 p.2) = expMeasure 1) := Iff.rfl

private lemma activeSite_trichotomy {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ halfSpaceActiveSites k) :
    (k < p.1 ∧ p.2 = 0) ∨ (p ∈ halfSpaceVertBdry k ∧ p ≠ (k, 0)) ∨
      p ∈ halfSpaceBulk k := by
  obtain ⟨hkp1, hp21, hne⟩ := mem_halfSpaceActiveSites.1 hp
  by_cases h0 : p.2 = 0
  · exact Or.inl ⟨lt_of_le_of_ne hkp1 fun h ↦ hne (Prod.ext h.symm h0), h0⟩
  · by_cases hv : p.1 = k ∨ p.1 = p.2
    · refine Or.inr (Or.inl ⟨?_, hne⟩); simp only [mem_halfSpaceVertBdry]
      rcases hv with h1 | h2
      · by_cases hlt : p.2 < k
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hkp1, by omega⟩
      · exact Or.inr ⟨hkp1, h2⟩
    · exact Or.inr (Or.inr (by simp only [mem_halfSpaceBulk]; push Not at hv; omega))

/-- Every active site of `IsHalfSpaceStatWeights` has marginal law `hsStatMarginal k ρ p`. -/
lemma IsHalfSpaceStatWeights.map_site {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {ρ : ℝ} {W : Ω → ℕ → ℕ → ℝ} (hW : IsHalfSpaceStatWeights μ k ρ W)
    {p : ℕ × ℕ} (hp : p ∈ halfSpaceActiveSites k) :
    μ.map (fun ω ↦ W ω p.1 p.2) = hsStatMarginal k ρ p := by
  rcases activeSite_trichotomy hp with ⟨hlt, h0⟩ | ⟨hvb, hne⟩ | hbk
  · have hpeq : p = (p.1, 0) := Prod.ext rfl h0
    rw [hpeq, hsStatMarginal_horizBdry ρ hlt]; exact hW.2.2.1 p.1 hlt
  · rw [hsStatMarginal_vertBdry ρ hvb hne]; exact hW.2.2.2.1 p hvb hne
  · rw [hsStatMarginal_bulk ρ hbk]; exact hW.2.2.2.2 p hbk

/-- Positive non-vacuity witness: for every $k \in \mathbb{N}$ and $\rho \in (0, 1)$, the
product space `(ℕ × ℕ → ℝ)` carries a stationary half-space weight field. -/
theorem exists_isHalfSpaceStatWeights (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (μ : Measure ((ℕ × ℕ) → ℝ)) (_ : IsProbabilityMeasure μ)
      (W : ((ℕ × ℕ) → ℝ) → ℕ → ℕ → ℝ), IsHalfSpaceStatWeights μ k ρ W := by
  have _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (hsStatMarginal k ρ p) := fun p ↦
    isProbabilityMeasure_hsStatMarginal hρ0 hρ1 p
  let μ : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi (hsStatMarginal k ρ)
  let W : ((ℕ × ℕ) → ℝ) → ℕ → ℕ → ℝ :=
    fun ω i j ↦ if (i, j) = (k, 0) then 0 else ω (i, j)
  refine ⟨μ, inferInstance, W, fun ω ↦ by simp [W], ?_, ?_, ?_, ?_⟩
  · have hind := (iIndepFun_infinitePi (P := hsStatMarginal k ρ) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)).precomp
      (Subtype.val_injective (p := fun p ↦ p ∈ halfSpaceActiveSites k))
    convert hind using 1; ext p ω; simp only [W, p.2.2.2, ↓reduceIte]
  · intro i hi
    have hne : (i, 0) ≠ (k, 0) := fun h ↦ by have := congrArg Prod.fst h; omega
    simpa only [W, hne, ↓reduceIte, hsStatMarginal_horizBdry ρ hi] using
      Measure.infinitePi_map_eval (hsStatMarginal k ρ) (i, 0)
  · intro p hp hne
    simpa only [W, hne, ↓reduceIte, hsStatMarginal_vertBdry ρ hp hne] using
      Measure.infinitePi_map_eval (hsStatMarginal k ρ) p
  · intro p hp
    have hne : p ≠ (k, 0) := fun h ↦ by simp only [h, mem_halfSpaceBulk] at hp; omega
    simpa only [W, hne, ↓reduceIte, hsStatMarginal_bulk ρ hp] using
      Measure.infinitePi_map_eval (hsStatMarginal k ρ) p

/-- Negative witness: deterministic zero weights on the nontrivial probability space
`(ℝ, Measure.dirac 0)` never satisfy `IsHalfSpaceStatWeights`. -/
theorem not_isHalfSpaceStatWeights_zero (k : ℕ) (ρ : ℝ) :
    ¬ IsHalfSpaceStatWeights (Measure.dirac (0 : ℝ)) k ρ (fun _ _ _ ↦ 0) := by
  intro hW
  have h1 : ((Measure.dirac (0 : ℝ)).map (fun _ : ℝ ↦ (0 : ℝ))) {0} = 1 := by
    rw [Measure.map_const, measure_univ, one_smul,
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  rw [hW.2.2.1 (k + 1) (Nat.lt_succ_self k), measure_singleton] at h1
  exact zero_ne_one h1

end StationaryWeights

/-! ### 4. Half-Space Burke Stationarity -/

section HalfSpaceBurkeBox

private lemma measurePreserving_pi_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ : ι₁ → Measure ℝ) (ν : ι₂ → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (e : ι₂ ≃ ι₁) (he : ∀ j, μ (e j) = ν j) :
    MeasurePreserving (fun (x : ι₁ → ℝ) (j : ι₂) ↦ x (e j))
      (Measure.pi μ) (Measure.pi ν) := by
  have h := measurePreserving_piCongrLeft ν e.symm
  convert h using 1
  · funext x j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  · exact congrArg Measure.pi (funext fun i ↦ by rw [← he (e.symm i), e.apply_symm_apply])

private lemma measurePreserving_splitBox {k N M : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hkN : k ≤ N) (hMN : M + 1 ≤ N) :
    let l := max k (M + 1); let m := N - l
    MeasurePreserving
      (fun w : hsBoxSites k N (M + 1) → ℝ ↦
        ((fun p : hsBoxSites k N M ↦ w ⟨p.1, by
            have hp := mem_hsBoxSites.1 p.2
            exact mem_hsBoxSites.2 ⟨hp.1, hp.2.1, by omega, hp.2.2.2.1, hp.2.2.2.2⟩⟩),
          (w ⟨(l, M + 1), mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩⟩,
            fun r : Fin m ↦ w ⟨(l + r.1 + 1, M + 1),
              mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩⟩)))
      (hsStatBoxMeasure k N (M + 1) ρ)
      ((hsStatBoxMeasure k N M ρ).prod
        ((expMeasure ρ).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1))) := by
  intro l m
  have _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (hsStatMarginal k ρ p) := fun p ↦
    isProbabilityMeasure_hsStatMarginal hρ0 hρ1 p
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (hsStatBoxMeasure k N M ρ) :=
    isProbabilityMeasure_hsStatBoxMeasure k N M hρ0 hρ1
  let eSplit : hsBoxSites k N M ⊕ Fin (m + 1) ≃ hsBoxSites k N (M + 1) :=
    { toFun := Sum.elim
        (fun p ↦ ⟨p.1, let hp := mem_hsBoxSites.1 p.2
          mem_hsBoxSites.2 ⟨hp.1, hp.2.1, by omega, hp.2.2.2.1, hp.2.2.2.2⟩⟩)
        (fun r ↦ ⟨(l + r.1, M + 1),
          mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩⟩)
      invFun := fun p ↦ if h : p.1.2 ≤ M then
          Sum.inl ⟨p.1, let hp := mem_hsBoxSites.1 p.2
            mem_hsBoxSites.2 ⟨hp.1, hp.2.1, h, hp.2.2.2.1, hp.2.2.2.2⟩⟩
        else Sum.inr ⟨p.1.1 - l, by have hp := mem_hsBoxSites.1 p.2; omega⟩
      left_inv := fun s ↦ by
        rcases s with p | r
        · have hp := mem_hsBoxSites.1 p.2; simp [hp.2.2.1]
        · simp only [Sum.elim_inr, show ¬ (M + 1 ≤ M) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ by
        have hp := mem_hsBoxSites.1 p.2
        by_cases h : p.1.2 ≤ M
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) }
  let μS : hsBoxSites k N M ⊕ Fin (m + 1) → Measure ℝ :=
    fun s ↦ hsStatMarginal k ρ (eSplit s).1
  have h0 := measurePreserving_pi_reindex
    (fun p : hsBoxSites k N (M + 1) ↦ hsStatMarginal k ρ p.1) μS eSplit (fun _ ↦ rfl)
  have h1 := measurePreserving_sumPiEquivProdPi μS
  have h2 := measurePreserving_piFinSuccAbove (fun r : Fin (m + 1) ↦ μS (Sum.inr r)) 0
  have hmarg0 : μS (Sum.inr 0) = expMeasure ρ := by
    have he0 : (eSplit (Sum.inr 0)).1 = (l, M + 1) := by simp [eSplit]
    dsimp only [μS]; rw [he0]
    have hmem : (l, M + 1) ∈ halfSpaceVertBdry k := by
      simp only [mem_halfSpaceVertBdry]
      by_cases hle : M + 1 < k
      · exact Or.inl ⟨by omega, hle⟩
      · exact Or.inr ⟨by omega, by omega⟩
    exact hsStatMarginal_vertBdry ρ hmem (by simp)
  have hmarg_succ : (fun j : Fin m ↦ μS (Sum.inr (Fin.succAbove 0 j))) =
      fun _ : Fin m ↦ expMeasure 1 := funext fun r ↦ by
    have her : (eSplit (Sum.inr (Fin.succAbove 0 r))).1 = (l + r.1 + 1, M + 1) := by
      simp [eSplit, Nat.add_assoc]
    dsimp only [μS]; rw [her]
    exact hsStatMarginal_bulk ρ (mem_halfSpaceBulk.2 (by omega))
  rw [hmarg0, hmarg_succ] at h2
  rw [hsStatBoxMeasure_def]
  convert ((MeasurePreserving.id (hsStatBoxMeasure k N M ρ)).prod h2).comp (h1.comp h0) using 1
  funext w; apply Prod.ext
  · ext p; rfl
  · apply Prod.ext
    · rfl
    · ext r; rfl

private lemma hsStatBox_measurePreserving_zero {k N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hkN : k ≤ N) :
    MeasurePreserving
      (fun w : hsBoxSites k N 0 → ℝ ↦
        ((fun r : Fin (N - k) ↦
            halfSpaceLPP (extendBoxWeights w) (k, 0) (k + r.1 + 1, 0) -
              halfSpaceLPP (extendBoxWeights w) (k, 0) (k + r.1, 0)),
          (fun j : Fin 0 ↦
            halfSpaceLPP (extendBoxWeights w) (k, 0) (N, j.1 + 1) -
              halfSpaceLPP (extendBoxWeights w) (k, 0) (N, j.1))))
      (hsStatBoxMeasure k N 0 ρ)
      ((Measure.pi fun _ : Fin (N - k) ↦ expMeasure (1 - ρ)).prod
        (Measure.pi fun _ : Fin 0 ↦ expMeasure ρ)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  let e0 : Fin (N - k) ≃ hsBoxSites k N 0 :=
    { toFun := fun r ↦ ⟨(k + r.1 + 1, 0),
        mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, Nat.zero_le _, by simp; omega⟩⟩
      invFun := fun p ↦ ⟨p.1.1 - k - 1, by
        have hp := mem_hsBoxSites.1 p.2; have hp2 : p.1.2 = 0 := by omega
        have hlt : k < p.1.1 := lt_of_le_of_ne hp.1 fun h ↦ hp.2.2.2.2 (Prod.ext h.symm hp2)
        omega⟩
      left_inv := fun r ↦ Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ by
        have hp := mem_hsBoxSites.1 p.2; have hp2 : p.1.2 = 0 := by omega
        have hlt : k < p.1.1 := lt_of_le_of_ne hp.1 fun h ↦ hp.2.2.2.2 (Prod.ext h.symm hp2)
        exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) }
  have hm0 := measurePreserving_pi_reindex (fun p : hsBoxSites k N 0 ↦ hsStatMarginal k ρ p.1)
    (fun _ : Fin (N - k) ↦ expMeasure (1 - ρ)) e0
    (fun r ↦ hsStatMarginal_horizBdry ρ (by omega : k < k + r.1 + 1))
  have hpair : MeasurePreserving (fun x : Fin (N - k) → ℝ ↦ (x, (Fin.elim0 : Fin 0 → ℝ)))
      (Measure.pi fun _ : Fin (N - k) ↦ expMeasure (1 - ρ))
      ((Measure.pi fun _ : Fin (N - k) ↦ expMeasure (1 - ρ)).prod
        (Measure.pi fun _ : Fin 0 ↦ expMeasure ρ)) := by
    have hm : Measurable fun x : Fin (N - k) → ℝ ↦ (x, (Fin.elim0 : Fin 0 → ℝ)) :=
      measurable_id.prodMk measurable_const
    refine ⟨hm, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply hm (hs.prod ht)]
    by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ t
    · have ht_eq : t = univ := eq_univ_iff_forall.2 fun f ↦
        (show f = Fin.elim0 from funext fun j ↦ Fin.elim0 j) ▸ h0
      have hpre : (fun x : Fin (N - k) → ℝ ↦
          (x, (Fin.elim0 : Fin 0 → ℝ))) ⁻¹' (s ×ˢ t) = s := by
        ext x; simp [h0]
      rw [hpre, ht_eq, measure_univ, mul_one]
    · have ht_eq : t = ∅ := eq_empty_iff_forall_notMem.2 fun f hf ↦
        h0 ((show f = Fin.elim0 from funext fun j ↦ Fin.elim0 j) ▸ hf)
      simp [ht_eq]
  rw [hsStatBoxMeasure_def]
  convert hpair.comp hm0 using 1
  funext w; apply Prod.ext
  · ext r; dsimp only [Function.comp_apply]
    rw [halfSpaceLPP_row0_step (extendBoxWeights w) (by omega), add_sub_cancel_left]
    exact extendBoxWeights_of_mem w (e0 r).2
  · ext j; exact Fin.elim0 j

/-- **Half-space Burke stationarity on the canonical box**: for $0 < \rho < 1$, $k \le N$, and
$M \le N$, the joint vector of top horizontal increments on row $M$ and right vertical increments
on column $N$ pushes `hsStatBoxMeasure k N M ρ` forward to
$\mathrm{Exp}(1 - \rho)^{\otimes (N - \max(k, M))} \otimes \mathrm{Exp}(\rho)^{\otimes M}$. -/
theorem hsStatBox_measurePreserving_row_and_col_increments
    {k N M : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hkN : k ≤ N) (hMN : M ≤ N) :
    MeasurePreserving
      (fun w : hsBoxSites k N M → ℝ ↦
        ((fun r : Fin (N - max k M) ↦
            halfSpaceLPP (extendBoxWeights w) (k, 0) (max k M + r.1 + 1, M) -
              halfSpaceLPP (extendBoxWeights w) (k, 0) (max k M + r.1, M)),
          (fun j : Fin M ↦
            halfSpaceLPP (extendBoxWeights w) (k, 0) (N, j.1 + 1) -
              halfSpaceLPP (extendBoxWeights w) (k, 0) (N, j.1))))
      (hsStatBoxMeasure k N M ρ)
      ((Measure.pi fun _ : Fin (N - max k M) ↦ expMeasure (1 - ρ)).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure ρ)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction M with
  | zero =>
    have hmax : max k 0 = k := Nat.max_zero k
    revert hmax; generalize max k 0 = l; rintro rfl
    exact hsStatBox_measurePreserving_zero hρ0 hρ1 hkN
  | succ M ih =>
    have ih' := ih (Nat.le_of_succ_le hMN)
    have _ : IsProbabilityMeasure (hsStatBoxMeasure k N M ρ) :=
      isProbabilityMeasure_hsStatBoxMeasure k N M hρ0 hρ1
    set l₀ := max k M; set l := max k (M + 1); set m₀ := N - l₀; set m := N - l
    let μH := Measure.pi fun _ : Fin m ↦ expMeasure (1 - ρ)
    let μV₀ := Measure.pi fun _ : Fin M ↦ expMeasure ρ
    let μJ := expMeasure ρ; let μB := Measure.pi fun _ : Fin m ↦ expMeasure 1
    let emb : Fin m ↪ Fin m₀ :=
      ⟨fun r ↦ ⟨r.1 + (l - l₀), by omega⟩, fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hsplit := measurePreserving_splitBox (k := k) (N := N) (M := M) hρ0 hρ1 hkN hMN
    have hstep1 := ih'.prod (MeasurePreserving.id (μJ.prod μB))
    have hstep2 := ((measurePreserving_pi_precomp_emb (expMeasure (1 - ρ)) emb).prod
      (MeasurePreserving.id μV₀)).prod (MeasurePreserving.id (μJ.prod μB))
    have hreg2 := (measurePreserving_prodAssoc μH (μJ.prod μB) μV₀).symm.comp
      (((MeasurePreserving.id μH).prod
        (Measure.measurePreserving_swap (μ := μV₀) (ν := μJ.prod μB))).comp
        (measurePreserving_prodAssoc μH μV₀ (μJ.prod μB)))
    have hrow := (measurePreserving_hsBurkeRow hρ0 hρ1 m).prod (MeasurePreserving.id μV₀)
    have hreg3 := (measurePreserving_prodAssoc μH μJ μV₀).comp
      (((MeasurePreserving.id μH).prod
        (MeasureTheory.measurePreserving_fst (μ := μJ) (ν := μB))).prod
        (MeasurePreserving.id μV₀))
    let eV := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) (Fin.last M)
    have hsnoc := (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ expMeasure ρ)
      (Fin.last M)).symm eV
    convert ((MeasurePreserving.id μH).prod hsnoc).comp
      (hreg3.comp (hrow.comp (hreg2.comp (hstep2.comp (hstep1.comp hsplit))))) using 1
    funext w
    let wPrev : hsBoxSites k N M → ℝ := fun p ↦ w ⟨p.1, by
      have hp := mem_hsBoxSites.1 p.2
      exact mem_hsBoxSites.2 ⟨hp.1, hp.2.1, by omega, hp.2.2.2.1, hp.2.2.2.2⟩⟩
    have hcongr_prev : ∀ i j, k ≤ i → i ≤ N → j ≤ M → j ≤ i →
        halfSpaceLPP (extendBoxWeights wPrev) (k, 0) (i, j) =
          halfSpaceLPP (extendBoxWeights w) (k, 0) (i, j) := fun i j _ hiN hjM _ ↦
      halfSpaceLPP_congr fun p hp1 hp2 _ hp4 hp5 ↦ by
        by_cases hne : p = (k, 0)
        · subst hne; simp
        · have hm1 : p ∈ hsBoxSites k N M :=
            mem_hsBoxSites.2 ⟨hp1, hp2.trans hiN, hp4.trans hjM, hp5, hne⟩
          have hm2 : p ∈ hsBoxSites k N (M + 1) :=
            mem_hsBoxSites.2 ⟨hp1, hp2.trans hiN, by omega, hp5, hne⟩
          simp [extendBoxWeights_of_mem, wPrev, hm1, hm2]
    let f₀ : ℕ → ℝ := fun c ↦ halfSpaceLPP (extendBoxWeights w) (k, 0) (l + c, M)
    let f₁ : ℕ → ℝ := fun c ↦ halfSpaceLPP (extendBoxWeights w) (k, 0) (l + c, M + 1)
    let wRow : Fin m → ℝ := fun r ↦ w ⟨(l + r.1 + 1, M + 1),
      mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩⟩
    have hI_eq : (fun r : Fin m ↦
        halfSpaceLPP (extendBoxWeights wPrev) (k, 0) (l₀ + (emb r).1 + 1, M) -
          halfSpaceLPP (extendBoxWeights wPrev) (k, 0) (l₀ + (emb r).1, M)) =
        fun r : Fin m ↦ f₀ (r.1 + 1) - f₀ r.1 := funext fun r ↦ by
      have hidx : l₀ + (emb r).1 = l + r.1 := by change l₀ + (r.1 + (l - l₀)) = l + r.1; omega
      rw [hidx, hcongr_prev (l + r.1 + 1) M (by omega) (by omega) le_rfl (by omega),
        hcongr_prev (l + r.1) M (by omega) (by omega) le_rfl (by omega)]
      simp only [f₀, Nat.add_assoc]
    have hj0_eq : w ⟨(l, M + 1),
        mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩⟩ =
        f₁ 0 - f₀ 0 := by
      have hmem : (l, M + 1) ∈ hsBoxSites k N (M + 1) :=
        mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩
      simp only [f₁, f₀, add_zero]
      rw [halfSpaceLPP_leftBdry_step (extendBoxWeights w) k M, extendBoxWeights_of_mem w hmem,
        add_sub_cancel_left]
    have hburke := hsBurkeRow_eq_diffs m f₀ f₁ wRow fun c ↦ by
      have hmem : (l + c.1 + 1, M + 1) ∈ hsBoxSites k N (M + 1) :=
        mem_hsBoxSites.2 ⟨by omega, by omega, le_rfl, by omega, by simp⟩
      have hbk := halfSpaceLPP_bulk_step (extendBoxWeights w) (k := k) (i := l + c.1 + 1) (j := M)
        (by omega)
      rw [Nat.add_sub_cancel, extendBoxWeights_of_mem w hmem] at hbk
      simpa only [f₁, f₀, wRow, Nat.add_assoc] using hbk
    have hpa : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
        (a : α) (b : β) (c : γ), MeasurableEquiv.prodAssoc ((a, b), c) = (a, (b, c)) :=
      fun _ _ _ ↦ rfl
    have hpas : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
        (a : α) (b : β) (c : γ), MeasurableEquiv.prodAssoc.symm (a, (b, c)) = ((a, b), c) :=
      fun _ _ _ ↦ rfl
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [hpa]; dsimp only [Prod.map_apply, Prod.swap, id_eq]
    rw [hpas]; dsimp only [Prod.map_apply, id_eq]
    rw [hpa]; dsimp only [Prod.map_apply, id_eq]
    rw [hI_eq, hj0_eq]
    apply Prod.ext
    · ext r; exact (hburke.1 r).symm
    · ext j
      simp only [eV, MeasurableEquiv.piFinSuccAbove_symm_apply, Prod.fst_swap, Prod.snd_swap,
        Fin.insertNthEquiv_apply]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.insertNth_apply_same, Fin.val_last]
        change _ = (hsBurkeRow m (fun r ↦ f₀ (r.1 + 1) - f₀ r.1, f₁ 0 - f₀ 0, wRow)).2.1
        rw [hburke.2]
        simp only [f₁, f₀, show l + m = N by omega]
      · conv_rhs => rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
        simp only [Fin.val_castSucc]
        rw [hcongr_prev N (j'.1 + 1) hkN le_rfl (by omega) (by omega),
          hcongr_prev N j'.1 hkN le_rfl (by omega) (by omega)]

end HalfSpaceBurkeBox

section HalfSpaceBurkeLaws

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ} {ρ : ℝ} {W : Ω → ℕ → ℕ → ℝ}

private lemma aemeasurable_of_map_expMeasure {X : Ω → ℝ} {r : ℝ}
    (hX : μ.map X = expMeasure r) : AEMeasurable X μ := by
  by_contra hnot
  have h0 := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero μ)
  have h1 : (Measure.dirac (Classical.ofNonempty : ℝ)) {Classical.ofNonempty} = 1 := by simp
  rw [← h0, hX, measure_singleton] at h1; exact zero_ne_one h1

private lemma IsHalfSpaceStatWeights.aemeasurable_site (hW : IsHalfSpaceStatWeights μ k ρ W)
    {p : ℕ × ℕ} (hp : p ∈ halfSpaceActiveSites k) :
    AEMeasurable (fun ω ↦ W ω p.1 p.2) μ := by
  rcases activeSite_trichotomy hp with ⟨hlt, h0⟩ | ⟨hvb, hne⟩ | hbk
  · exact aemeasurable_of_map_expMeasure (by simpa [h0] using hW.2.2.1 p.1 hlt)
  · exact aemeasurable_of_map_expMeasure (hW.2.2.2.1 p hvb hne)
  · exact aemeasurable_of_map_expMeasure (hW.2.2.2.2 p hbk)

private lemma IsHalfSpaceStatWeights.aemeasurable_evalBox (hW : IsHalfSpaceStatWeights μ k ρ W)
    (N M : ℕ) : AEMeasurable (fun ω (p : hsBoxSites k N M) ↦ W ω p.1.1 p.1.2) μ :=
  aemeasurable_pi_iff.2 fun p ↦ hW.aemeasurable_site
    (let hp := mem_hsBoxSites.1 p.2; mem_halfSpaceActiveSites.2 ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2⟩)

private lemma IsHalfSpaceStatWeights.map_evalBox (hW : IsHalfSpaceStatWeights μ k ρ W)
    (N M : ℕ) : μ.map (fun ω (p : hsBoxSites k N M) ↦ W ω p.1.1 p.1.2) =
      hsStatBoxMeasure k N M ρ := by
  let emb : hsBoxSites k N M → halfSpaceActiveSites k := fun p ↦
    ⟨p.1, let hp := mem_hsBoxSites.1 p.2
      mem_halfSpaceActiveSites.2 ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2⟩⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Subtype.ext (congrArg (fun x : halfSpaceActiveSites k ↦ x.1) h)
  rw [(hW.2.1.precomp hemb).map_fun_eq_pi_map (fun p ↦ hW.aemeasurable_site (emb p).2),
    hsStatBoxMeasure_def]
  exact congrArg Measure.pi (funext fun p ↦ hW.map_site (emb p).2)

private lemma halfSpaceLPP_eq_extendBoxWeights {k N M : ℕ} {W : ℕ → ℕ → ℝ}
    (hW0 : W k 0 = 0) {i j : ℕ} (hiN : i ≤ N) (hjM : j ≤ M) :
    halfSpaceLPP W (k, 0) (i, j) =
      halfSpaceLPP (extendBoxWeights fun p : hsBoxSites k N M ↦ W p.1.1 p.1.2) (k, 0) (i, j) :=
  halfSpaceLPP_congr fun p hp1 hp2 _ hp4 hp5 ↦ by
    by_cases hne : p = (k, 0)
    · subst hne; simp [hW0]
    · have hmem : p ∈ hsBoxSites k N M :=
        mem_hsBoxSites.2 ⟨hp1, hp2.trans hiN, hp4.trans hjM, hp5, hne⟩
      simp [extendBoxWeights_of_mem, hmem]

private lemma IsHalfSpaceStatWeights.aemeasurable_halfSpaceLPP
    (hW : IsHalfSpaceStatWeights μ k ρ W) (i j : ℕ) :
    AEMeasurable (fun ω ↦ halfSpaceLPP (W ω) (k, 0) (i, j)) μ := by
  have hEq : (fun ω ↦ halfSpaceLPP (W ω) (k, 0) (i, j)) =
      (fun w : hsBoxSites k i j → ℝ ↦ halfSpaceLPP (extendBoxWeights w) (k, 0) (i, j)) ∘
        (fun ω (p : hsBoxSites k i j) ↦ W ω p.1.1 p.1.2) :=
    funext fun ω ↦ halfSpaceLPP_eq_extendBoxWeights (N := i) (M := j) (hW.1 ω) le_rfl le_rfl
  rw [hEq]
  exact (measurable_halfSpaceLPP (fun a b ↦ measurable_extendBoxWeights k i j a b)
    (k, 0) (i, j)).comp_aemeasurable (hW.aemeasurable_evalBox i j)

private lemma iIndepFun_and_marginals_of_map_pi {ι : Type*} [Fintype ι]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ι → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hmap : μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : ι ↦ ν) :
    iIndepFun X μ ∧ ∀ i, μ.map (X i) = ν := by
  have hmarg : ∀ i, μ.map (X i) = ν := fun i ↦ by
    have hcomp : X i = Function.eval i ∘ fun ω j ↦ X j ω := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (aemeasurable_pi_iff.2 hmeas), hmap, (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq]
  exact ⟨(iIndepFun_iff_map_fun_eq_pi_map hmeas).2 (by simpa only [hmarg] using hmap), hmarg⟩

/-- **Half-space Burke stationarity (joint top-row and right-column law)**:
under `IsHalfSpaceStatWeights μ k ρ W` with $0 < \rho < 1$, $k \le N$, and $M \le N$, the
horizontal increments on row $M$ and vertical increments on column $N$ are jointly independent with
laws $\mathrm{Exp}(1 - \rho)^{\otimes (N - \max(k, M))} \otimes \mathrm{Exp}(\rho)^{\otimes M}$. -/
theorem IsHalfSpaceStatWeights.law_row_and_col_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N M : ℕ} (hkN : k ≤ N) (hMN : M ≤ N) :
    μ.map (fun ω ↦
        ((fun r : Fin (N - max k M) ↦
            halfSpaceLPP (W ω) (k, 0) (max k M + r.1 + 1, M) -
              halfSpaceLPP (W ω) (k, 0) (max k M + r.1, M)),
          (fun j : Fin M ↦
            halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)))) =
      (Measure.pi fun _ : Fin (N - max k M) ↦ expMeasure (1 - ρ)).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure ρ) := by
  have hmp := hsStatBox_measurePreserving_row_and_col_increments (k := k) (N := N) (M := M)
    hρ0 hρ1 hkN hMN
  have hcomp_eq :
      (fun ω ↦
        ((fun r : Fin (N - max k M) ↦
            halfSpaceLPP (W ω) (k, 0) (max k M + r.1 + 1, M) -
              halfSpaceLPP (W ω) (k, 0) (max k M + r.1, M)),
          (fun j : Fin M ↦
            halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)))) =
      (fun w : hsBoxSites k N M → ℝ ↦
        ((fun r : Fin (N - max k M) ↦
            halfSpaceLPP (extendBoxWeights w) (k, 0) (max k M + r.1 + 1, M) -
              halfSpaceLPP (extendBoxWeights w) (k, 0) (max k M + r.1, M)),
          (fun j : Fin M ↦
            halfSpaceLPP (extendBoxWeights w) (k, 0) (N, j.1 + 1) -
              halfSpaceLPP (extendBoxWeights w) (k, 0) (N, j.1)))) ∘
        (fun ω (p : hsBoxSites k N M) ↦ W ω p.1.1 p.1.2) := by
    funext ω; apply Prod.ext
    · ext r; dsimp only [Function.comp_apply]
      rw [halfSpaceLPP_eq_extendBoxWeights (N := N) (M := M) (hW.1 ω) (by omega) le_rfl,
        halfSpaceLPP_eq_extendBoxWeights (N := N) (M := M) (hW.1 ω) (by omega) le_rfl]
    · ext j; dsimp only [Function.comp_apply]
      rw [halfSpaceLPP_eq_extendBoxWeights (N := N) (M := M) (hW.1 ω) le_rfl (by omega),
        halfSpaceLPP_eq_extendBoxWeights (N := N) (M := M) (hW.1 ω) le_rfl (by omega)]
  rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable
    (hW.aemeasurable_evalBox N M), hW.map_evalBox N M, hmp.map_eq]

/-- **Vertical column stationarity**: along column $N$ ($k \le N$, $M \le N$), the vertical
increments $(L^\rho(E, (N, j + 1)) - L^\rho(E, (N, j)))_{0 \le j < M}$ have product law
$\mathrm{Exp}(\rho)^{\otimes M}$. -/
theorem IsHalfSpaceStatWeights.law_col_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N M : ℕ} (hkN : k ≤ N) (hMN : M ≤ N) :
    μ.map (fun ω (j : Fin M) ↦
        halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)) =
      Measure.pi fun _ : Fin M ↦ expMeasure ρ := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  let F : Ω → (Fin (N - max k M) → ℝ) × (Fin M → ℝ) := fun ω ↦
    ((fun r ↦ halfSpaceLPP (W ω) (k, 0) (max k M + r.1 + 1, M) -
        halfSpaceLPP (W ω) (k, 0) (max k M + r.1, M)),
      (fun j ↦ halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)))
  have hF : AEMeasurable F μ :=
    (aemeasurable_pi_iff.2 fun _ ↦
      (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _)).prodMk
      (aemeasurable_pi_iff.2 fun _ ↦
        (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
  change μ.map (Prod.snd ∘ F) = _
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hF,
    hW.law_row_and_col_increments hρ0 hρ1 hkN hMN, Measure.map_snd_prod]; simp

/-- **Horizontal row stationarity**: along row $j$ ($k \le N$, $j \le N$), the horizontal
increments $(L^\rho(E, (l + r + 1, j)) - L^\rho(E, (l + r, j)))_{0 \le r < N - l}$ where
$l = \max(k, j)$ have product law $\mathrm{Exp}(1 - \rho)^{\otimes (N - l)}$. -/
theorem IsHalfSpaceStatWeights.law_row_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N j : ℕ} (hkN : k ≤ N) (hjN : j ≤ N) :
    μ.map (fun ω (r : Fin (N - max k j)) ↦
        halfSpaceLPP (W ω) (k, 0) (max k j + r.1 + 1, j) -
          halfSpaceLPP (W ω) (k, 0) (max k j + r.1, j)) =
      Measure.pi fun _ : Fin (N - max k j) ↦ expMeasure (1 - ρ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  let F : Ω → (Fin (N - max k j) → ℝ) × (Fin j → ℝ) := fun ω ↦
    ((fun r ↦ halfSpaceLPP (W ω) (k, 0) (max k j + r.1 + 1, j) -
        halfSpaceLPP (W ω) (k, 0) (max k j + r.1, j)),
      (fun s ↦ halfSpaceLPP (W ω) (k, 0) (N, s.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, s.1)))
  have hF : AEMeasurable F μ :=
    (aemeasurable_pi_iff.2 fun _ ↦
      (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _)).prodMk
      (aemeasurable_pi_iff.2 fun _ ↦
        (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
  change μ.map (Prod.fst ∘ F) = _
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF,
    hW.law_row_and_col_increments hρ0 hρ1 hkN hjN, Measure.map_fst_prod]; simp

/-- Mutual independence and $\mathrm{Exp}(\rho)$ marginals of vertical increments on column $N$. -/
theorem IsHalfSpaceStatWeights.iIndepFun_col_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N M : ℕ} (hkN : k ≤ N) (hMN : M ≤ N) :
    iIndepFun (fun (j : Fin M) ω ↦
        halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)) μ ∧
      ∀ j : Fin M, μ.map (fun ω ↦
        halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)) =
        expMeasure ρ := by
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  exact iIndepFun_and_marginals_of_map_pi
    (fun _ ↦ (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
    (hW.law_col_increments hρ0 hρ1 hkN hMN)

/-- Mutual independence and $\mathrm{Exp}(1 - \rho)$ marginals of horizontal increments on
row $j$. -/
theorem IsHalfSpaceStatWeights.iIndepFun_row_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N j : ℕ} (hkN : k ≤ N) (hjN : j ≤ N) :
    iIndepFun (fun (r : Fin (N - max k j)) ω ↦
        halfSpaceLPP (W ω) (k, 0) (max k j + r.1 + 1, j) -
          halfSpaceLPP (W ω) (k, 0) (max k j + r.1, j)) μ ∧
      ∀ r : Fin (N - max k j), μ.map (fun ω ↦
        halfSpaceLPP (W ω) (k, 0) (max k j + r.1 + 1, j) -
          halfSpaceLPP (W ω) (k, 0) (max k j + r.1, j)) =
        expMeasure (1 - ρ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  exact iIndepFun_and_marginals_of_map_pi
    (fun _ ↦ (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
    (hW.law_row_increments hρ0 hρ1 hkN hjN)

/-- Single vertical edge increment law:
$L^\rho(E, (i, j + 1)) - L^\rho(E, (i, j)) \sim \mathrm{Exp}(\rho)$ for $k \le i$ and
$j + 1 \le i$. -/
theorem IsHalfSpaceStatWeights.law_vert_increment
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {i j : ℕ} (hki : k ≤ i) (hji : j + 1 ≤ i) :
    μ.map (fun ω ↦ halfSpaceLPP (W ω) (k, 0) (i, j + 1) - halfSpaceLPP (W ω) (k, 0) (i, j)) =
      expMeasure ρ :=
  (hW.iIndepFun_col_increments hρ0 hρ1 hki hji).2 ⟨j, Nat.lt_succ_self j⟩

/-- Single horizontal edge increment law:
$L^\rho(E, (i + 1, j)) - L^\rho(E, (i, j)) \sim \mathrm{Exp}(1 - \rho)$ for $\max(k, j) \le i$. -/
theorem IsHalfSpaceStatWeights.law_horiz_increment
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {i j : ℕ} (hi : max k j ≤ i) :
    μ.map (fun ω ↦ halfSpaceLPP (W ω) (k, 0) (i + 1, j) - halfSpaceLPP (W ω) (k, 0) (i, j)) =
      expMeasure (1 - ρ) := by
  have h := (hW.iIndepFun_row_increments (N := i + 1) (j := j) hρ0 hρ1 (by omega) (by omega)).2
    ⟨i - max k j, by omega⟩
  simpa [show max k j + (i - max k j) = i by omega] using h

end HalfSpaceBurkeLaws

/-! ### 5. Telescoping Column/Row Differences and Reversed Vertical Partial Sums -/

section IncrementSums

/-- Telescoping sum for vertical increments along column $N$. -/
lemma halfSpaceLPP_col_diff_eq_sum (W : ℕ → ℕ → ℝ) (k N : ℕ) {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) :
    halfSpaceLPP W (k, 0) (N, j₂) - halfSpaceLPP W (k, 0) (N, j₁) =
      ∑ r : Fin (j₂ - j₁),
        (halfSpaceLPP W (k, 0) (N, j₁ + r.1 + 1) - halfSpaceLPP W (k, 0) (N, j₁ + r.1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]; linarith

/-- Telescoping sum for horizontal increments along row $j$. -/
lemma halfSpaceLPP_row_diff_eq_sum (W : ℕ → ℕ → ℝ) (k j : ℕ) {i₁ i₂ : ℕ}
    (hi : i₁ ≤ i₂) :
    halfSpaceLPP W (k, 0) (i₂, j) - halfSpaceLPP W (k, 0) (i₁, j) =
      ∑ r : Fin (i₂ - i₁),
        (halfSpaceLPP W (k, 0) (i₁ + r.1 + 1, j) - halfSpaceLPP W (k, 0) (i₁ + r.1, j)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi; clear hi
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]; linarith

/-- Telescoping identity for downward vertical differences from $(N, j_2)$ to $(N, j_2 - r)$:
$L(E, (N, j_2 - r)) - L(E, (N, j_2)) =
-\sum_{s < r} (L(E, (N, j_2 - s)) - L(E, (N, j_2 - s - 1)))$. -/
theorem halfSpaceLPP_col_neg_diff_eq_neg_sum (W : ℕ → ℕ → ℝ) (k N j₂ : ℕ) {r : ℕ}
    (hr : r ≤ j₂) :
    halfSpaceLPP W (k, 0) (N, j₂ - r) - halfSpaceLPP W (k, 0) (N, j₂) =
      - ∑ s ∈ Finset.range r,
          (halfSpaceLPP W (k, 0) (N, j₂ - s) - halfSpaceLPP W (k, 0) (N, j₂ - s - 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, neg_add, ← ih (Nat.le_of_succ_le hr),
      show j₂ - r - 1 = j₂ - (r + 1) by omega]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ} {ρ : ℝ} {W : Ω → ℕ → ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma map_sum_precomp_emb {ν : Measure ℝ} [IsProbabilityMeasure ν] {m n : ℕ}
    {X : Ω → Fin m → ℝ} (hXm : AEMeasurable X μ)
    (hX : μ.map X = Measure.pi fun _ : Fin m ↦ ν) (e : Fin n ↪ Fin m) :
    μ.map (fun ω ↦ ∑ r : Fin n, X ω (e r)) =
      (Measure.pi fun _ : Fin n ↦ ν).map (fun v : Fin n → ℝ ↦ ∑ r : Fin n, v r) := by
  have hsub := measurePreserving_pi_precomp_emb ν e
  have hsum : Measurable fun v : Fin n → ℝ ↦ ∑ r : Fin n, v r :=
    Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r
  change μ.map ((fun v : Fin n → ℝ ↦ ∑ r : Fin n, v r) ∘
    ((fun (x : Fin m → ℝ) (r : Fin n) ↦ x (e r)) ∘ X)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hsum.aemeasurable
      (hsub.measurable.comp_aemeasurable hXm),
    ← AEMeasurable.map_map_of_aemeasurable hsub.measurable.aemeasurable hXm, hX, hsub.map_eq]

/-- **Column difference law**: for $0 \le j_1 \le j_2 \le N$ and $k \le N$,
$L^\rho(E, (N, j_2)) - L^\rho(E, (N, j_1))$ has the law of the sum of $j_2 - j_1$ i.i.d.
$\mathrm{Exp}(\rho)$ random variables. -/
theorem IsHalfSpaceStatWeights.law_col_diff
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N j₁ j₂ : ℕ} (hkN : k ≤ N) (hj : j₁ ≤ j₂) (hj₂N : j₂ ≤ N) :
    μ.map (fun ω ↦
        halfSpaceLPP (W ω) (k, 0) (N, j₂) - halfSpaceLPP (W ω) (k, 0) (N, j₁)) =
      (Measure.pi fun _ : Fin (j₂ - j₁) ↦ expMeasure ρ).map
        (fun v : Fin (j₂ - j₁) → ℝ ↦ ∑ r : Fin (j₂ - j₁), v r) := by
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  let emb : Fin (j₂ - j₁) ↪ Fin j₂ :=
    ⟨fun r ↦ ⟨j₁ + r.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hEq :
      (fun ω ↦ halfSpaceLPP (W ω) (k, 0) (N, j₂) - halfSpaceLPP (W ω) (k, 0) (N, j₁)) =
      fun ω ↦ ∑ r : Fin (j₂ - j₁),
        (halfSpaceLPP (W ω) (k, 0) (N, (emb r).1 + 1) -
          halfSpaceLPP (W ω) (k, 0) (N, (emb r).1)) :=
    funext fun ω ↦ halfSpaceLPP_col_diff_eq_sum (W ω) k N hj
  rw [hEq]
  exact map_sum_precomp_emb
    (aemeasurable_pi_iff.2 fun _ ↦
      (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
    (hW.law_col_increments (M := j₂) hρ0 hρ1 hkN hj₂N) emb

/-- **Row difference law**: for $\max(k, j) \le i_1 \le i_2$,
$L^\rho(E, (i_2, j)) - L^\rho(E, (i_1, j))$ has the law of the sum of $i_2 - i_1$ i.i.d.
$\mathrm{Exp}(1 - \rho)$ random variables. -/
theorem IsHalfSpaceStatWeights.law_row_diff
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {j i₁ i₂ : ℕ} (hi₁ : max k j ≤ i₁) (hi : i₁ ≤ i₂) :
    μ.map (fun ω ↦
        halfSpaceLPP (W ω) (k, 0) (i₂, j) - halfSpaceLPP (W ω) (k, 0) (i₁, j)) =
      (Measure.pi fun _ : Fin (i₂ - i₁) ↦ expMeasure (1 - ρ)).map
        (fun v : Fin (i₂ - i₁) → ℝ ↦ ∑ r : Fin (i₂ - i₁), v r) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - ρ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  set l := max k j
  let emb : Fin (i₂ - i₁) ↪ Fin (i₂ - l) :=
    ⟨fun r ↦ ⟨(i₁ - l) + r.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hEq :
      (fun ω ↦ halfSpaceLPP (W ω) (k, 0) (i₂, j) - halfSpaceLPP (W ω) (k, 0) (i₁, j)) =
      fun ω ↦ ∑ r : Fin (i₂ - i₁),
        (halfSpaceLPP (W ω) (k, 0) (l + (emb r).1 + 1, j) -
          halfSpaceLPP (W ω) (k, 0) (l + (emb r).1, j)) := funext fun ω ↦ by
    rw [halfSpaceLPP_row_diff_eq_sum (W ω) k j hi]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hidx : l + (emb r).1 = i₁ + r.1 := by change l + ((i₁ - l) + r.1) = i₁ + r.1; omega
    rw [hidx]
  rw [hEq]
  exact map_sum_precomp_emb
    (aemeasurable_pi_iff.2 fun _ ↦
      (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
    (hW.law_row_increments (N := i₂) (j := j) hρ0 hρ1 (by omega) (by omega)) emb

/-- **Reversed vertical column increment law**: moving downward from $(N, j_2)$ along column $N$
($k \le N$, $j_2 \le N$), the reversed increments
$(L^\rho(E, (N, j_2 - s)) - L^\rho(E, (N, j_2 - s - 1)))_{0 \le s < j_2}$ have product law
$\mathrm{Exp}(\rho)^{\otimes j_2}$. -/
theorem IsHalfSpaceStatWeights.law_col_rev_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N j₂ : ℕ} (hkN : k ≤ N) (hj₂N : j₂ ≤ N) :
    μ.map (fun ω (s : Fin j₂) ↦
        halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1) -
          halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1 - 1)) =
      Measure.pi fun _ : Fin j₂ ↦ expMeasure ρ := by
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  let emb : Fin j₂ ↪ Fin j₂ :=
    ⟨fun s ↦ ⟨j₂ - 1 - s.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hrev := measurePreserving_pi_precomp_emb (expMeasure ρ) emb
  have hV_meas : AEMeasurable (fun ω (j : Fin j₂) ↦
      halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)) μ :=
    aemeasurable_pi_iff.2 fun _ ↦
      (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _)
  have hEq : (fun ω (s : Fin j₂) ↦
      halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1) - halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1 - 1)) =
      (fun (x : Fin j₂ → ℝ) (s : Fin j₂) ↦ x (emb s)) ∘
        (fun ω (j : Fin j₂) ↦
          halfSpaceLPP (W ω) (k, 0) (N, j.1 + 1) - halfSpaceLPP (W ω) (k, 0) (N, j.1)) := by
    funext ω s
    have h1 : (emb s).1 + 1 = j₂ - s.1 := by change (j₂ - 1 - s.1) + 1 = j₂ - s.1; omega
    have h2 : (emb s).1 = j₂ - s.1 - 1 := by change j₂ - 1 - s.1 = j₂ - s.1 - 1; omega
    dsimp only [Function.comp_apply]; rw [h1, h2]
  rw [hEq, ← AEMeasurable.map_map_of_aemeasurable hrev.measurable.aemeasurable hV_meas,
    hW.law_col_increments (M := j₂) hρ0 hρ1 hkN hj₂N, hrev.map_eq]

/-- Mutual independence and $\mathrm{Exp}(\rho)$ marginals of the reversed downward increments along
column $N$ from $(N, j_2)$. -/
theorem IsHalfSpaceStatWeights.iIndepFun_col_rev_increments
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N j₂ : ℕ} (hkN : k ≤ N) (hj₂N : j₂ ≤ N) :
    iIndepFun (fun (s : Fin j₂) ω ↦
        halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1) -
          halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1 - 1)) μ ∧
      ∀ s : Fin j₂, μ.map (fun ω ↦
        halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1) -
          halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1 - 1)) =
        expMeasure ρ := by
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ0
  exact iIndepFun_and_marginals_of_map_pi
    (fun _ ↦ (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _))
    (hW.law_col_rev_increments hρ0 hρ1 hkN hj₂N)

/-- **Joint law of downward vertical partial sums**: for $k \le N$ and $j_2 \le N$, the process
$(L^\rho(E, (N, j_2 - r)) - L^\rho(E, (N, j_2)))_{0 \le r \le j_2}$ has the exact joint law of
negated partial sums of $j_2$ i.i.d. $\mathrm{Exp}(\rho)$ random variables. -/
theorem IsHalfSpaceStatWeights.law_col_neg_partialSums
    (hW : IsHalfSpaceStatWeights μ k ρ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N j₂ : ℕ} (hkN : k ≤ N) (hj₂N : j₂ ≤ N) :
    μ.map (fun ω (r : Fin (j₂ + 1)) ↦
        halfSpaceLPP (W ω) (k, 0) (N, j₂ - r.1) - halfSpaceLPP (W ω) (k, 0) (N, j₂)) =
      (Measure.pi fun _ : Fin j₂ ↦ expMeasure ρ).map
        (fun (v : Fin j₂ → ℝ) (r : Fin (j₂ + 1)) ↦
          - ∑ s ∈ Finset.range r.1, if h : s < j₂ then v ⟨s, h⟩ else 0) := by
  have hV_meas : AEMeasurable (fun ω (s : Fin j₂) ↦
      halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1) -
        halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1 - 1)) μ :=
    aemeasurable_pi_iff.2 fun _ ↦
      (hW.aemeasurable_halfSpaceLPP _ _).sub (hW.aemeasurable_halfSpaceLPP _ _)
  have hsum_meas : Measurable fun (v : Fin j₂ → ℝ) (r : Fin (j₂ + 1)) ↦
      - ∑ s ∈ Finset.range r.1, if h : s < j₂ then v ⟨s, h⟩ else 0 := by
    refine measurable_pi_iff.2 fun r ↦ (Finset.measurable_sum _ fun s _ ↦ ?_).neg
    by_cases h : s < j₂
    · simpa only [dite_eq_left h] using measurable_pi_apply (⟨s, h⟩ : Fin j₂)
    · simpa only [dite_eq_right h] using measurable_const
  have hEq : (fun ω (r : Fin (j₂ + 1)) ↦
      halfSpaceLPP (W ω) (k, 0) (N, j₂ - r.1) - halfSpaceLPP (W ω) (k, 0) (N, j₂)) =
      (fun (v : Fin j₂ → ℝ) (r : Fin (j₂ + 1)) ↦
        - ∑ s ∈ Finset.range r.1, if h : s < j₂ then v ⟨s, h⟩ else 0) ∘
        (fun ω (s : Fin j₂) ↦
          halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1) -
            halfSpaceLPP (W ω) (k, 0) (N, j₂ - s.1 - 1)) := by
    funext ω r
    rw [halfSpaceLPP_col_neg_diff_eq_neg_sum (W ω) k N j₂ (Nat.le_of_lt_succ r.2)]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < j₂ := lt_of_lt_of_le (Finset.mem_range.1 hs) (Nat.le_of_lt_succ r.2)
    simp [hlt]
  rw [hEq, ← AEMeasurable.map_map_of_aemeasurable hsum_meas.aemeasurable hV_meas,
    hW.law_col_rev_increments hρ0 hρ1 hkN hj₂N]

end IncrementSums

end PaperLib.ProbabilityTheory
