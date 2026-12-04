/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockResolvent
public import PaperLib.Probability.RandomMatrixUniversality.BulkResolventProd

import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierTuning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Centered Bulk Block Geometry and Resolvent Tail Truncation

Constructs and analyzes centered eigenvalue blocks and full-spectrum Lorentzian resolvent sums
around an interior bulk energy `E₀ ∈ (-2, 2)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Centered bulk block geometry**: `PaperLib.ProbabilityTheory.centeredBlockK`,
   `PaperLib.ProbabilityTheory.centeredBlockA`, `PaperLib.ProbabilityTheory.centeredBulkMargin`,
   `PaperLib.ProbabilityTheory.centeredBlock_bounds_of_le`, and
   `PaperLib.ProbabilityTheory.exists_centeredBlock_bounds` (covering `1 ≤ a`, `a + K < N`,
   bulk margin `κ' ∈ (0, 1/2)`, `|γ_{a + K/2} - E₀| ≤ 4/(ρ₀ N)`, and exterior index
   separation `|i - (a + K/2)| ≥ K/4`).
2. **Full-spectrum Lorentzian resolvent sums and exterior tail truncation**:
   `PaperLib.ProbabilityTheory.imResFull`, `PaperLib.ProbabilityTheory.fullResProd`,
   `PaperLib.ProbabilityTheory.imResBlk_le_imResFull`,
   `PaperLib.ProbabilityTheory.bulkResolventProd_symMatrixOfUpper_eq_fullResProd`,
   `PaperLib.ProbabilityTheory.imResFull_le_div_mul_im_mN`,
   `PaperLib.ProbabilityTheory.abs_imResFull_sub_imResBlk_le_of_rigid`, and
   `PaperLib.ProbabilityTheory.exists_abs_imResFull_sub_imResBlk_le_of_rigid`.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Centered bulk block around `E₀ ∈ (-2, 2)` -/

section CenteredBlock

/-- Polynomial-scale centered block length `K = ⌊c * N^α⌋`. -/
@[expose] public def centeredBlockK (c α : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (c * (N : ℝ) ^ α)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.centeredBlockK`. -/
public theorem centeredBlockK_def (c α : ℝ) (N : ℕ) :
    centeredBlockK c α N = Nat.floor (c * (N : ℝ) ^ α) := (rfl)

/-- Centered block starting index `a = ⌊F_sc(E₀) * N⌋ - ⌊K / 2⌋` for block length `K`. -/
@[expose] public def centeredBlockA (N K : ℕ) (E₀ : ℝ) : ℕ :=
  Nat.floor (cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ)) - K / 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.centeredBlockA`. -/
public theorem centeredBlockA_def (N K : ℕ) (E₀ : ℝ) :
    centeredBlockA N K E₀ =
      Nat.floor (cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ)) - K / 2 := (rfl)

/-- Bulk safety margin `κ' = min (θ * F_sc(E₀), θ * (1 - F_sc(E₀)))` for ratio `θ`. -/
@[expose] public def centeredBulkMargin (E₀ θ : ℝ) : ℝ :=
  min (θ * cdf (TauCeti.Probability.semicircleReal 0 1) E₀)
    (θ * (1 - cdf (TauCeti.Probability.semicircleReal 0 1) E₀))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.centeredBulkMargin`. -/
public theorem centeredBulkMargin_def (E₀ θ : ℝ) :
    centeredBulkMargin E₀ θ =
      min (θ * cdf (TauCeti.Probability.semicircleReal 0 1) E₀)
        (θ * (1 - cdf (TauCeti.Probability.semicircleReal 0 1) E₀)) := (rfl)

private lemma cdf_semicircle_sub_eq_integral' {x y : ℝ} :
    cdf (TauCeti.Probability.semicircleReal 0 1) y -
        cdf (TauCeti.Probability.semicircleReal 0 1) x =
      ∫ t in x..y, stdSemicircleDensity t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cdf_semicircleReal_zero_one t)
    (continuous_stdSemicircleDensity.intervalIntegrable x y)).symm

/-- For every interior energy `E₀ ∈ (-2, 2)`, the standard semicircle CDF satisfies
`F_sc(E₀) ∈ (0, 1)`. -/
public theorem cdf_semicircleReal_zero_one_mem_Ioo {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) :
    cdf (TauCeti.Probability.semicircleReal 0 1) E₀ ∈ Ioo (0 : ℝ) 1 := by
  have hcont := continuous_stdSemicircleDensity
  have hcdf_lo : cdf (TauCeti.Probability.semicircleReal 0 1) E₀ =
      ∫ t in (-2 : ℝ)..E₀, stdSemicircleDensity t := by
    have hsub := cdf_semicircle_sub_eq_integral' (x := -2) (y := E₀)
    rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero] at hsub
    exact hsub
  have hcdf_hi : 1 - cdf (TauCeti.Probability.semicircleReal 0 1) E₀ =
      ∫ t in E₀..2, stdSemicircleDensity t := by
    have hsub := cdf_semicircle_sub_eq_integral' (x := E₀) (y := 2)
    have h2 : cdf (TauCeti.Probability.semicircleReal 0 1) 2 = 1 := by
      have hneg := cdf_semicircleReal_zero_one_neg 2
      rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl] at hneg
      linarith
    linarith
  have hpos_lo : 0 < cdf (TauCeti.Probability.semicircleReal 0 1) E₀ := by
    rw [hcdf_lo]
    let m : ℝ := (-2 + E₀) / 2
    have hm_gt : -2 < m := by dsimp only [m]; linarith [hE₀.1]
    have hm_lt : m < E₀ := by dsimp only [m]; linarith [hE₀.1]
    have hm_mem : m ∈ Ioo (-2 : ℝ) 2 := ⟨hm_gt, hm_lt.trans hE₀.2⟩
    have hm_pos : 0 < stdSemicircleDensity m := stdSemicircleDensity_pos_iff.mpr hm_mem
    have hsplit : ∫ t in (-2 : ℝ)..E₀, stdSemicircleDensity t =
        (∫ t in (-2 : ℝ)..m, stdSemicircleDensity t) +
          ∫ t in m..E₀, stdSemicircleDensity t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have h1 : 0 ≤ ∫ t in (-2 : ℝ)..m, stdSemicircleDensity t :=
      intervalIntegral.integral_nonneg hm_gt.le fun t _ ↦ stdSemicircleDensity_nonneg t
    have h2 : 0 < ∫ t in m..E₀, stdSemicircleDensity t :=
      intervalIntegral.integral_pos hm_lt hcont.continuousOn
        (fun t _ ↦ stdSemicircleDensity_nonneg t) ⟨m, left_mem_Icc.mpr hm_lt.le, hm_pos⟩
    linarith
  have hpos_hi : 0 < 1 - cdf (TauCeti.Probability.semicircleReal 0 1) E₀ := by
    rw [hcdf_hi]
    let m : ℝ := (E₀ + 2) / 2
    have hm_gt : E₀ < m := by dsimp only [m]; linarith [hE₀.2]
    have hm_lt : m < 2 := by dsimp only [m]; linarith [hE₀.2]
    have hm_mem : m ∈ Ioo (-2 : ℝ) 2 := ⟨hE₀.1.trans hm_gt, hm_lt⟩
    have hm_pos : 0 < stdSemicircleDensity m := stdSemicircleDensity_pos_iff.mpr hm_mem
    have hsplit : ∫ t in E₀..2, stdSemicircleDensity t =
        (∫ t in E₀..m, stdSemicircleDensity t) +
          ∫ t in m..2, stdSemicircleDensity t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have h1 : 0 < ∫ t in E₀..m, stdSemicircleDensity t :=
      intervalIntegral.integral_pos hm_gt hcont.continuousOn
        (fun t _ ↦ stdSemicircleDensity_nonneg t) ⟨m, right_mem_Icc.mpr hm_gt.le, hm_pos⟩
    have h2 : 0 ≤ ∫ t in m..2, stdSemicircleDensity t :=
      intervalIntegral.integral_nonneg hm_lt.le fun t _ ↦ stdSemicircleDensity_nonneg t
    linarith
  exact ⟨hpos_lo, by linarith⟩

/-- For `E₀ ∈ (-2, 2)` and `θ ∈ (0, 1)`, the bulk safety margin lies in `(0, 1/2)`. -/
public theorem centeredBulkMargin_mem_Ioo {E₀ θ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    centeredBulkMargin E₀ θ ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hp := cdf_semicircleReal_zero_one_mem_Ioo hE₀
  rw [centeredBulkMargin_def]
  set p₀ := cdf (TauCeti.Probability.semicircleReal 0 1) E₀
  have hlo : 0 < min (θ * p₀) (θ * (1 - p₀)) :=
    lt_min (mul_pos hθ.1 hp.1) (mul_pos hθ.1 (by linarith [hp.2]))
  have hmin : min (θ * p₀) (θ * (1 - p₀)) ≤ θ / 2 := by
    linarith [min_le_left (θ * p₀) (θ * (1 - p₀)), min_le_right (θ * p₀) (θ * (1 - p₀))]
  exact ⟨hlo, lt_of_le_of_lt hmin (by linarith [hθ.2])⟩

private lemma exists_nat_rpow_neg_le' {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  by_cases hC : C ≤ 0
  · refine ⟨1, le_rfl, fun N hN ↦ ?_⟩
    have hN_nn : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg N) α
    exact (mul_nonpos_of_nonpos_of_nonneg hC hN_nn).trans hε.le
  · push Not at hC
    have hten : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ α) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -α)).comp
        tendsto_natCast_atTop_atTop |>.const_mul C
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hten.eventually (Iic_mem_nhds hε))
    exact ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ hN₀ N ((le_max_right _ _).trans hN)⟩

private lemma exists_half_density_nbhd {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) :
    ∃ r₀ > (0 : ℝ),
      E₀ - r₀ ∈ Ioo (-2 : ℝ) 2 ∧ E₀ + r₀ ∈ Ioo (-2 : ℝ) 2 ∧
      ∀ t ∈ Icc (E₀ - r₀) (E₀ + r₀),
        stdSemicircleDensity E₀ / 2 ≤ stdSemicircleDensity t := by
  let ρ₀ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  have hcont := continuous_stdSemicircleDensity.continuousAt (x := E₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ρ₀ / 2) (by positivity)
  let r₀ := min (δ / 2) (min ((E₀ + 2) / 2) ((2 - E₀) / 2))
  have hr₀_pos : 0 < r₀ := by
    have h1 : 0 < E₀ + 2 := by linarith [hE₀.1]
    have h2 : 0 < 2 - E₀ := by linarith [hE₀.2]
    positivity
  refine ⟨r₀, hr₀_pos, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · have : r₀ ≤ (E₀ + 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hE₀.1]
  · have : r₀ ≤ (2 - E₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hE₀.2]
  · have : r₀ ≤ (E₀ + 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hE₀.1]
  · have : r₀ ≤ (2 - E₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hE₀.2]
  · have hlt : dist t E₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have : r₀ ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdist := hδ hlt
    rw [Real.dist_eq, abs_lt] at hdist
    dsimp only [ρ₀] at hdist ⊢
    linarith [hdist.1]

private lemma centered_jmid_dist_le {E₀ r₀ : ℝ} {N K : ℕ} (hN1 : 1 ≤ N)
    (hρ₀ : 0 < stdSemicircleDensity E₀)
    (hdens_lo : ∀ t ∈ Icc (E₀ - r₀) (E₀ + r₀),
      stdSemicircleDensity E₀ / 2 ≤ stdSemicircleDensity t)
    (hr₀_pos : 0 < r₀)
    (hfl_ge : cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ) - 1 <
      (Nat.floor (cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ)) : ℝ))
    (hfl_le : (Nat.floor (cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ)) : ℝ) ≤
      cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ))
    (h1N_lo : cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ - r₀) <
      cdf (TauCeti.Probability.semicircleReal 0 1) E₀ - 1 / (N : ℝ))
    (h1N_hi : cdf (TauCeti.Probability.semicircleReal 0 1) E₀ + 1 / (N : ℝ) <
      cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ + r₀))
    (haK_lt : centeredBlockA N K E₀ + K < N)
    (hK_ge4 : 4 ≤ K)
    (ha_sub_ge : K / 2 + 1 ≤
      Nat.floor (cdf (TauCeti.Probability.semicircleReal 0 1) E₀ * (N : ℝ))) :
    |classicalIncLoc N ⟨centeredBlockA N K E₀ + K / 2, by omega⟩ - E₀| ≤
      4 / (stdSemicircleDensity E₀ * (N : ℝ)) := by
  let p₀ : ℝ := cdf (TauCeti.Probability.semicircleReal 0 1) E₀
  let ρ₀ : ℝ := stdSemicircleDensity E₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let jmid : Fin N := ⟨centeredBlockA N K E₀ + K / 2, by omega⟩
  have hjmid_val : (jmid.val : ℕ) = Nat.floor (p₀ * (N : ℝ)) := by
    dsimp only [jmid, centeredBlockA, p₀]
    omega
  have hcdf_jmid : cdf (TauCeti.Probability.semicircleReal 0 1) (classicalIncLoc N jmid) =
      ((Nat.floor (p₀ * (N : ℝ)) : ℝ) + 1 / 2) / (N : ℝ) := by
    have h1 : cdf (TauCeti.Probability.semicircleReal 0 1) (classicalIncLoc N jmid) =
        ((jmid.val : ℝ) + 1 / 2) / (N : ℝ) := by
      rw [classicalIncLoc_def, semicircleClassicalLocation_def]
      have hj_lt : jmid.val < N := jmid.isLt
      have hj_succ : (jmid.val : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hj_lt
      have hrew : (((N : ℝ) - (jmid.rev.val : ℝ)) - 1 / 2) / (N : ℝ) =
          ((jmid.val : ℝ) + 1 / 2) / (N : ℝ) := by
        simp only [Fin.val_rev]
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
      rw [hrew]
      exact cdf_semicircleQuantile ⟨div_pos (by positivity) hN_pos,
        (div_lt_one hN_pos).mpr (by linarith)⟩
    rw [h1, hjmid_val]
  have hcdf_diff :
      |cdf (TauCeti.Probability.semicircleReal 0 1) (classicalIncLoc N jmid) - p₀| ≤
        1 / (N : ℝ) := by
    rw [hcdf_jmid]
    have hsub : ((Nat.floor (p₀ * (N : ℝ)) : ℝ) + 1 / 2) / (N : ℝ) - p₀ =
        ((Nat.floor (p₀ * (N : ℝ)) : ℝ) - p₀ * (N : ℝ) + 1 / 2) / (N : ℝ) := by
      field_simp [hN_pos.ne']; ring
    rw [hsub, abs_div, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    rw [abs_le]
    dsimp only [p₀] at hfl_ge hfl_le ⊢
    exact ⟨by linarith, by linarith⟩
  have hjmid_in_nbhd : classicalIncLoc N jmid ∈ Icc (E₀ - r₀) (E₀ + r₀) := by
    have hlt1 : cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ - r₀) <
        cdf (TauCeti.Probability.semicircleReal 0 1) (classicalIncLoc N jmid) := by
      have := (abs_le.mp hcdf_diff).1
      dsimp only [p₀] at this
      linarith
    have hlt2 : cdf (TauCeti.Probability.semicircleReal 0 1) (classicalIncLoc N jmid) <
        cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ + r₀) := by
      have := (abs_le.mp hcdf_diff).2
      dsimp only [p₀] at this
      linarith
    have hle1 : E₀ - r₀ ≤ classicalIncLoc N jmid := by
      by_contra hnot
      push Not at hnot
      have hm := (cdf (TauCeti.Probability.semicircleReal 0 1)).mono hnot.le
      linarith
    have hle2 : classicalIncLoc N jmid ≤ E₀ + r₀ := by
      by_contra hnot
      push Not at hnot
      have hm := (cdf (TauCeti.Probability.semicircleReal 0 1)).mono hnot.le
      linarith
    exact ⟨hle1, hle2⟩
  have hint_ge : (ρ₀ / 2) * |classicalIncLoc N jmid - E₀| ≤
      |cdf (TauCeti.Probability.semicircleReal 0 1) (classicalIncLoc N jmid) - p₀| := by
    rcases le_total E₀ (classicalIncLoc N jmid) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr
          ((cdf (TauCeti.Probability.semicircleReal 0 1)).mono hle))]
      have hcdf_eq := cdf_semicircle_sub_eq_integral' (x := E₀) (y := classicalIncLoc N jmid)
      rw [hcdf_eq]
      calc (ρ₀ / 2) * (classicalIncLoc N jmid - E₀)
          = ∫ _t in E₀..(classicalIncLoc N jmid), ρ₀ / 2 := by simp [mul_comm]; ring
        _ ≤ ∫ t in E₀..(classicalIncLoc N jmid), stdSemicircleDensity t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (continuous_stdSemicircleDensity.intervalIntegrable _ _)
              fun t ht ↦ hdens_lo t ⟨(by linarith : E₀ - r₀ ≤ E₀).trans ht.1,
                ht.2.trans hjmid_in_nbhd.2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hle),
        abs_of_nonpos (sub_nonpos.mpr
          ((cdf (TauCeti.Probability.semicircleReal 0 1)).mono hle)),
        neg_sub, neg_sub]
      have hcdf_eq := cdf_semicircle_sub_eq_integral' (x := classicalIncLoc N jmid) (y := E₀)
      rw [hcdf_eq]
      calc (ρ₀ / 2) * (E₀ - classicalIncLoc N jmid)
          = ∫ _t in (classicalIncLoc N jmid)..E₀, ρ₀ / 2 := by simp [mul_comm]; ring
        _ ≤ ∫ t in (classicalIncLoc N jmid)..E₀, stdSemicircleDensity t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (continuous_stdSemicircleDensity.intervalIntegrable _ _)
              fun t ht ↦ hdens_lo t ⟨hjmid_in_nbhd.1.trans ht.1,
                ht.2.trans (by linarith : E₀ ≤ E₀ + r₀)⟩
  have hdiv := (le_div_iff₀' (by positivity : 0 < ρ₀ / 2)).mpr (hint_ge.trans hcdf_diff)
  calc |classicalIncLoc N jmid - E₀|
      ≤ 1 / (N : ℝ) / (ρ₀ / 2) := hdiv
    _ = 2 / (ρ₀ * (N : ℝ)) := by field_simp [hρ₀.ne', hN_pos.ne']
    _ ≤ 4 / (ρ₀ * (N : ℝ)) := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Deterministic geometric bounds for a centered block of arbitrary length `K ≥ 4` around
`E₀ ∈ (-2, 2)` with bulk safety margin `κ' > 0`. -/
public theorem centeredBlock_bounds_of_le {E₀ κ' : ℝ} {N K : ℕ}
    (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hN1 : 1 ≤ N) (hK4 : 4 ≤ K) (hκ'_pos : 0 < κ')
    (hK_lo : ((K / 2 : ℕ) : ℝ) + 2 ≤
      (cdf (TauCeti.Probability.semicircleReal 0 1) E₀ - κ') * (N : ℝ))
    (hK_hi : (K : ℝ) - ((K / 2 : ℕ) : ℝ) ≤
      (1 - κ' - cdf (TauCeti.Probability.semicircleReal 0 1) E₀) * (N : ℝ)) :
    let a := centeredBlockA N K E₀
    1 ≤ a ∧ ∃ (hN : a + K < N),
      κ' * (N : ℝ) ≤ (a : ℝ) + 1 ∧
      ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) ∧
      (∀ i : Fin N,
        (¬ ∃ j ∈ blkInSet K, blockIdx (le_of_lt hN) j = i) →
        K / 4 ≤ Int.natAbs ((i.val : ℤ) - ((a + K / 2 : ℕ) : ℤ))) := by
  let p₀ := cdf (TauCeti.Probability.semicircleReal 0 1) E₀
  have hp₀ := cdf_semicircleReal_zero_one_mem_Ioo hE₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hfl_ge : p₀ * (N : ℝ) - 1 < (Nat.floor (p₀ * (N : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (p₀ * (N : ℝ))]
  have hfl_le : (Nat.floor (p₀ * (N : ℝ)) : ℝ) ≤ p₀ * (N : ℝ) :=
    Nat.floor_le (mul_nonneg hp₀.1.le hN_pos.le)
  have hκN_pos : 0 < κ' * (N : ℝ) := mul_pos hκ'_pos hN_pos
  have ha_sub_ge : K / 2 + 1 ≤ Nat.floor (p₀ * (N : ℝ)) := by
    have hr : ((K / 2 : ℕ) : ℝ) + 1 < (Nat.floor (p₀ * (N : ℝ)) : ℝ) := by
      dsimp only [p₀] at hK_lo hfl_ge ⊢
      linarith
    exact_mod_cast hr.le
  have ha_ge1 : 1 ≤ centeredBlockA N K E₀ := by
    dsimp only [centeredBlockA, p₀] at ha_sub_ge ⊢
    omega
  have ha_cast : (centeredBlockA N K E₀ : ℝ) =
      (Nat.floor (p₀ * (N : ℝ)) : ℝ) - ((K / 2 : ℕ) : ℝ) := by
    dsimp only [centeredBlockA, p₀] at ha_sub_ge ⊢
    exact Nat.cast_sub (by omega)
  have haK_le : ((centeredBlockA N K E₀ + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) := by
    rw [Nat.cast_add, ha_cast]
    dsimp only [p₀] at hfl_le hK_hi
    linarith
  have haK_lt : centeredBlockA N K E₀ + K < N := by
    have hlt_N : ((centeredBlockA N K E₀ + K : ℕ) : ℝ) < (N : ℝ) := by
      linarith
    exact_mod_cast hlt_N
  refine ⟨ha_ge1, haK_lt, ?_, haK_le, ?_⟩
  · rw [ha_cast]
    dsimp only [p₀] at hfl_ge hK_lo
    linarith
  · intro i hi
    by_cases hlt : i.val < centeredBlockA N K E₀
    · omega
    · by_cases hgt : centeredBlockA N K E₀ + K ≤ i.val
      · omega
      · let j : Fin K := ⟨i.val - centeredBlockA N K E₀, by omega⟩
        have hjeq : blockIdx (le_of_lt haK_lt) j = i := by
          ext; rw [blockIdx_def]; dsimp only [j]; omega
        have hj_not : j ∉ blkInSet K := fun hmem ↦ hi ⟨j, hmem, hjeq⟩
        rw [mem_blkInSet, not_and_or, not_le, not_le] at hj_not
        dsimp only [j] at hj_not
        rcases hj_not with h1 | h2 <;> omega

/-- Asymptotic geometric and centering bounds for polynomial-scale centered blocks
`K = ⌊c * N^α⌋` (`c > 0`, `α ∈ (0, 1)`) around `E₀ ∈ (-2, 2)` with margin ratio `θ ∈ (0, 1/2)`.
-/
public theorem exists_centeredBlock_bounds {c α θ E₀ : ℝ}
    (hc : 0 < c) (hα : α ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2))
    (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let K := centeredBlockK c α N
      let a := centeredBlockA N K E₀
      let κ' := centeredBulkMargin E₀ θ
      let ρ₀ := stdSemicircleDensity E₀
      1 ≤ a ∧ ∃ (hN : a + K < N),
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 ∧
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) ∧
        (2 / 3 : ℝ) * c * (N : ℝ) ^ α ≤ (K : ℝ) ∧
        (K : ℝ) ≤ c * (N : ℝ) ^ α ∧
        4 ≤ K ∧
        |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E₀| ≤ 4 / (ρ₀ * (N : ℝ)) ∧
        (∀ i : Fin N,
          (¬ ∃ j ∈ blkInSet K, blockIdx (le_of_lt hN) j = i) →
          K / 4 ≤ Int.natAbs ((i.val : ℤ) - ((a + K / 2 : ℕ) : ℤ))) := by
  let p₀ := cdf (TauCeti.Probability.semicircleReal 0 1) E₀
  let ρ₀ := stdSemicircleDensity E₀
  let κ' := centeredBulkMargin E₀ θ
  have hp₀ := cdf_semicircleReal_zero_one_mem_Ioo hE₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  have hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2) :=
    centeredBulkMargin_mem_Ioo hE₀ ⟨hθ.1, hθ.2.trans (by norm_num)⟩
  have hκ_p0 : κ' ≤ θ * p₀ := min_le_left _ _
  have hκ_p1 : κ' ≤ θ * (1 - p₀) := min_le_right _ _
  have hδ_lo_pos : 0 < p₀ - κ' := by
    have : θ * p₀ < p₀ / 2 := by nlinarith [hp₀.1, hθ.2]
    linarith [hp₀.1]
  have hδ_hi_pos : 0 < 1 - κ' - p₀ := by
    have : θ * (1 - p₀) < (1 - p₀) / 2 := by nlinarith [hp₀.2, hθ.2]
    linarith [hp₀.2]
  let δ : ℝ := min (p₀ - κ') (1 - κ' - p₀)
  have hδ_pos : 0 < δ := lt_min hδ_lo_pos hδ_hi_pos
  obtain ⟨r₀, hr₀_pos, _, _, hdens_lo⟩ := exists_half_density_nbhd hE₀
  have hcdf_lo_lt : cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ - r₀) < p₀ := by
    have hsub := cdf_semicircle_sub_eq_integral' (x := E₀ - r₀) (y := E₀)
    have hpos : 0 < ∫ t in (E₀ - r₀)..E₀, stdSemicircleDensity t :=
      intervalIntegral.integral_pos (by linarith) continuous_stdSemicircleDensity.continuousOn
        (fun t _ ↦ stdSemicircleDensity_nonneg t)
        ⟨E₀, right_mem_Icc.mpr (by linarith), hρ₀⟩
    dsimp only [p₀]; linarith
  have hcdf_hi_gt : p₀ < cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ + r₀) := by
    have hsub := cdf_semicircle_sub_eq_integral' (x := E₀) (y := E₀ + r₀)
    have hpos : 0 < ∫ t in E₀..(E₀ + r₀), stdSemicircleDensity t :=
      intervalIntegral.integral_pos (by linarith) continuous_stdSemicircleDensity.continuousOn
        (fun t _ ↦ stdSemicircleDensity_nonneg t)
        ⟨E₀, left_mem_Icc.mpr (by linarith), hρ₀⟩
    dsimp only [p₀]; linarith
  let ε₀ : ℝ := min (p₀ - cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ - r₀))
    (cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ + r₀) - p₀)
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (by linarith)
  obtain ⟨N₁, _, hN₁⟩ :=
    exists_nat_rpow_neg_le' (C := (1 : ℝ)) (α := -α) (ε := c / 6)
      (by linarith [hα.1]) (by positivity)
  obtain ⟨N₂, _, hN₂⟩ :=
    exists_nat_rpow_neg_le' (C := c) (α := α - 1) (ε := δ / 2)
      (by linarith [hα.2]) (by positivity)
  obtain ⟨N₃, _, hN₃⟩ :=
    exists_nat_rpow_neg_le' (C := (2 : ℝ)) (α := -1) (ε := δ / 2)
      (by norm_num) (by positivity)
  obtain ⟨N₄, _, hN₄⟩ :=
    exists_nat_rpow_neg_le' (C := (1 : ℝ)) (α := -1) (ε := ε₀ / 2)
      (by norm_num) (by positivity)
  refine ⟨max 2 (max N₁ (max N₂ (max N₃ N₄))), le_max_left _ _, fun N hN_ge ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have h_N1 := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge)
  have h_N2 := hN₂ N
    (((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN_ge)
  have h_N3 := hN₃ N
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _) |>.trans hN_ge)
  have h_N4 := hN₄ N
    ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _) |>.trans hN_ge)
  have hcN_ge6 : (6 : ℝ) ≤ c * (N : ℝ) ^ α := by
    rw [one_mul, Real.rpow_neg hN_pos.le, inv_eq_one_div, div_le_iff₀ hα_pos] at h_N1
    linarith
  have hK_real_le : (centeredBlockK c α N : ℝ) ≤ c * (N : ℝ) ^ α := by
    dsimp only [centeredBlockK]
    exact Nat.floor_le (by positivity)
  have hK_real_lo : (2 / 3 : ℝ) * c * (N : ℝ) ^ α ≤ (centeredBlockK c α N : ℝ) := by
    have hfl := Nat.lt_floor_add_one (c * (N : ℝ) ^ α)
    dsimp only [centeredBlockK]
    linarith
  have hK_ge4 : 4 ≤ centeredBlockK c α N := by
    have h1 : (4 : ℝ) ≤ (centeredBlockK c α N : ℝ) := by linarith
    exact_mod_cast h1
  have hcN_eq : c * (N : ℝ) ^ α = c * (N : ℝ) ^ (α - 1) * (N : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add_one hN_pos.ne', show α - 1 + 1 = α by ring]
  have h2N_eq : (2 : ℝ) = 2 * (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) := by
    rw [Real.rpow_neg_one]; field_simp [hN_pos.ne']
  have hK_δ : (centeredBlockK c α N : ℝ) + 2 ≤ δ * (N : ℝ) := by
    have h1 : c * (N : ℝ) ^ α ≤ (δ / 2) * (N : ℝ) := by
      rw [hcN_eq]
      exact mul_le_mul_of_nonneg_right h_N2 hN_pos.le
    have h2 : (2 : ℝ) ≤ (δ / 2) * (N : ℝ) := by
      calc (2 : ℝ) = 2 * (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) := h2N_eq
        _ ≤ (δ / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right h_N3 hN_pos.le
    linarith
  have hK2_le : ((centeredBlockK c α N / 2 : ℕ) : ℝ) ≤ (centeredBlockK c α N : ℝ) / 2 := by
    have h' : ((centeredBlockK c α N / 2 : ℕ) : ℝ) * 2 ≤ (centeredBlockK c α N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (centeredBlockK c α N) 2
    linarith
  have hK2_nn : (0 : ℝ) ≤ ((centeredBlockK c α N / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK_lo_bd : ((centeredBlockK c α N / 2 : ℕ) : ℝ) + 2 ≤ (p₀ - κ') * (N : ℝ) := by
    have hδ1 : δ * (N : ℝ) ≤ (p₀ - κ') * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le
    linarith
  have hK_hi_bd : (centeredBlockK c α N : ℝ) - ((centeredBlockK c α N / 2 : ℕ) : ℝ) ≤
      (1 - κ' - p₀) * (N : ℝ) := by
    have hδ2 : δ * (N : ℝ) ≤ (1 - κ' - p₀) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le
    linarith
  obtain ⟨ha_ge1, haK_lt, ha_lo, haK_hi, hout_m⟩ :=
    centeredBlock_bounds_of_le hE₀ hN1 hK_ge4 hκ'.1 hK_lo_bd hK_hi_bd
  refine ⟨ha_ge1, haK_lt, ha_lo, haK_hi, hK_real_lo, hK_real_le, hK_ge4, ?_, hout_m⟩
  have hfl_ge : p₀ * (N : ℝ) - 1 < (Nat.floor (p₀ * (N : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (p₀ * (N : ℝ))]
  have hfl_le : (Nat.floor (p₀ * (N : ℝ)) : ℝ) ≤ p₀ * (N : ℝ) :=
    Nat.floor_le (mul_nonneg hp₀.1.le hN_pos.le)
  have ha_sub_ge : centeredBlockK c α N / 2 + 1 ≤ Nat.floor (p₀ * (N : ℝ)) := by
    dsimp only [centeredBlockA, p₀] at ha_ge1 ⊢
    omega
  have h1N_lt : 1 / (N : ℝ) < ε₀ := by
    rw [one_mul, Real.rpow_neg_one, ← one_div] at h_N4
    linarith
  have h1N_lo : cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ - r₀) < p₀ - 1 / (N : ℝ) := by
    have : ε₀ ≤ p₀ - cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ - r₀) := min_le_left _ _
    linarith
  have h1N_hi : p₀ + 1 / (N : ℝ) < cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ + r₀) := by
    have : ε₀ ≤ cdf (TauCeti.Probability.semicircleReal 0 1) (E₀ + r₀) - p₀ := min_le_right _ _
    linarith
  exact centered_jmid_dist_le hN1 hρ₀ hdens_lo hr₀_pos hfl_ge hfl_le h1N_lo h1N_hi
    haK_lt hK_ge4 ha_sub_ge

end CenteredBlock

/-! ### 2. Full-spectrum resolvent product and bulk-vs-edge tail truncation -/

section TailTruncation

/-- Full-spectrum Lorentzian sum at energy `E'` with fixed density `ρ₀`. -/
@[expose] public def imResFull (ρ₀ : ℝ) (N : ℕ) (x_val η E' : ℝ) (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, lorentzTerm ρ₀ N x_val η E' (u i)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.imResFull`. -/
public theorem imResFull_def (ρ₀ : ℝ) (N : ℕ) (x_val η E' : ℝ) (u : Fin N → ℝ) :
    imResFull ρ₀ N x_val η E' u = ∑ i : Fin N, lorentzTerm ρ₀ N x_val η E' (u i) := (rfl)

/-- Nonnegativity of `PaperLib.ProbabilityTheory.imResFull` for `ρ₀ ≥ 0` and `η ≥ 0`. -/
public theorem imResFull_nonneg {ρ₀ η : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η) (N : ℕ)
    (x_val E' : ℝ) (u : Fin N → ℝ) :
    0 ≤ imResFull ρ₀ N x_val η E' u :=
  Finset.sum_nonneg fun i _ ↦ lorentzTerm_nonneg hρ hη N x_val E' (u i)

/-- Full-spectrum multi-point resolvent product at energy `E'`. -/
@[expose] public def fullResProd (ρ₀ : ℝ) (N k : ℕ) (x : Fin k → ℝ) (η E' : ℝ) (u : Fin N → ℝ) :
    ℝ :=
  ∏ r : Fin k, imResFull ρ₀ N (x r) η E' u

/-- Definitional expansion of `PaperLib.ProbabilityTheory.fullResProd`. -/
public theorem fullResProd_def (ρ₀ : ℝ) (N k : ℕ) (x : Fin k → ℝ) (η E' : ℝ) (u : Fin N → ℝ) :
    fullResProd ρ₀ N k x η E' u = ∏ r : Fin k, imResFull ρ₀ N (x r) η E' u := (rfl)

/-- Interior block Lorentzian sum is bounded above by the full-spectrum Lorentzian sum. -/
public theorem imResBlk_le_imResFull {ρ₀ η : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η)
    {N a K : ℕ} (h : a + K ≤ N) (x_val E' : ℝ) (u : Fin N → ℝ) :
    imResBlk ρ₀ N K x_val η E' (fun j ↦ u (blockIdx h j)) ≤
      imResFull ρ₀ N x_val η E' u := by
  rw [imResBlk_def, imResFull_def]
  have hinj : ∀ j₁ ∈ blkInSet K, ∀ j₂ ∈ blkInSet K,
      blockIdx h j₁ = blockIdx h j₂ → j₁ = j₂ := fun j₁ _ j₂ _ heq ↦ by
    ext
    have := congrArg Fin.val heq
    simp only [blockIdx_def] at this
    omega
  calc ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η E' (u (blockIdx h j))
      = ∑ i ∈ (blkInSet K).image (blockIdx h), lorentzTerm ρ₀ N x_val η E' (u i) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ i : Fin N, lorentzTerm ρ₀ N x_val η E' (u i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ lorentzTerm_nonneg hρ hη N x_val E' (u i)

/-- Spectral-measure representation of `bulkResolventProd` on `symMatrixOfUpper u` as
`fullResProd` evaluated on increasing eigenvalues. -/
public theorem bulkResolventProd_symMatrixOfUpper_eq_fullResProd {N k : ℕ} [NeZero N]
    {E₀ η : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hη : 0 < η) (x : Fin k → ℝ)
    (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (symMatrixOfUpper u) =
      fullResProd (stdSemicircleDensity E₀) N k x η E₀
        (fun i ↦ (isHermitian_symMatrixOfUpper u).eigenvalues₀
          (i.rev.cast (Fintype.card_fin N).symm)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let A := symMatrixOfUpper u
  have hA := isHermitian_symMatrixOfUpper u
  let ρ₀ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  have hz_ne : ∀ r, (bulkScaledZ E₀ N (x r) η).im ≠ 0 := fun r ↦ by
    rw [bulkScaledZ_im]; positivity
  rw [← bulkResolventProd_eq_spectralMeasure hA hz_ne, fullResProd_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hsum := im_resolventTransform_spectralMeasure_eq_sum A hA E₀ hρ₀ (x r) hη
  rw [bulkScaledZ_def]
  rw [hsum, imResFull_def, Finset.mul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  rw [lorentzTerm_def]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  dsimp only [ρ₀]
  ring

/-- Vertical drop inequality comparing microscopic `imResFull` at imaginary part `η / (N * ρ₀)`
against the macroscopic Stieltjes transform imaginary part at height `η_top ≥ η / (N * ρ₀)`. -/
public theorem imResFull_le_div_mul_im_mN {N : ℕ} [NeZero N]
    {E₀ η η_top : ℝ} (hρ₀ : 0 < stdSemicircleDensity E₀) (hη : 0 < η)
    (hη_top : η / ((N : ℝ) * stdSemicircleDensity E₀) ≤ η_top)
    (x_val : ℝ) (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    let ρ₀ := stdSemicircleDensity E₀
    let A := symMatrixOfUpper u
    let z_top : ℂ := ⟨E₀ + x_val / ((N : ℝ) * ρ₀), η_top⟩
    imResFull ρ₀ N x_val η E₀
        (fun i ↦ (isHermitian_symMatrixOfUpper u).eigenvalues₀
          (i.rev.cast (Fintype.card_fin N).symm)) ≤
      (η_top / (η / ((N : ℝ) * ρ₀))) *
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z_top • 1)⁻¹ i i)).im := by
  have hN : 1 ≤ N := NeZero.pos N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ρ₀ := stdSemicircleDensity E₀
  let A := symMatrixOfUpper u
  have hA := isHermitian_symMatrixOfUpper u
  let y₀ : ℝ := η / ((N : ℝ) * ρ₀)
  have hy₀ : 0 < y₀ := by positivity
  have hη_top_pos : 0 < η_top := lt_of_lt_of_le hy₀ hη_top
  let z_top : ℂ := ⟨E₀ + x_val / ((N : ℝ) * ρ₀), η_top⟩
  have hz_ne : RCLike.im z_top ≠ 0 := hη_top_pos.ne'
  have htr : ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z_top • 1)⁻¹ i i) =
      resolventTransform (A.spectralMeasure hA : Measure ℝ) z_top := by
    have h1 := Matrix.resolventTransform_spectralMeasure A hA
      (hA.notMem_spectrum_of_im_ne_zero hz_ne)
    rw [Fintype.card_fin, Matrix.trace] at h1
    simpa [Matrix.diag_apply] using h1.symm
  dsimp only
  rw [htr, MeasureTheory.im_resolventTransform, Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀,
    smul_eq_mul, imResFull_def]
  have hL : ∑ i : Fin N, lorentzTerm ρ₀ N x_val η E₀
        (hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        y₀ / ((hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) -
          (E₀ + x_val / ((N : ℝ) * ρ₀))) ^ 2 + y₀ ^ 2) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    rw [lorentzTerm_def]
    simp only [Fin.revPerm_apply]
    set t : ℝ := hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)
    have hρ₀' : ρ₀ ≠ 0 := hρ₀.ne'
    dsimp only [y₀]
    field_simp [hN_pos.ne', hρ₀']
    ring
  have hR : (N : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin N)),
        (z_top.im / ((hA.eigenvalues₀ i - z_top.re) ^ 2 + z_top.im ^ 2)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        η_top / ((hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) -
          (E₀ + x_val / ((N : ℝ) * ρ₀))) ^ 2 + η_top ^ 2) := by
    congr 1
    refine (Fintype.sum_equiv (finCongr (Fintype.card_fin N)).symm _ _ fun j ↦ ?_).symm
    have hj : (finCongr (Fintype.card_fin N)).symm j =
        j.cast (Fintype.card_fin N).symm := by ext; simp
    rw [hj]
  rw [show (Fintype.card (Fin N) : ℝ) = (N : ℝ) by rw [Fintype.card_fin]]
  rw [hL, hR, ← mul_assoc, mul_comm (η_top / y₀) (N : ℝ)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set d : ℝ := hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) -
    (E₀ + x_val / ((N : ℝ) * ρ₀))
  have hden1 : 0 < d ^ 2 + y₀ ^ 2 := by positivity
  have hden2 : 0 < d ^ 2 + η_top ^ 2 := by positivity
  have hnum : y₀ ^ 2 * (d ^ 2 + η_top ^ 2) ≤ η_top ^ 2 * (d ^ 2 + y₀ ^ 2) := by
    have hsq : y₀ ^ 2 ≤ η_top ^ 2 := by nlinarith
    nlinarith [sq_nonneg d]
  have hdiv : y₀ / (d ^ 2 + y₀ ^ 2) ≤ (η_top / y₀) * (η_top / (d ^ 2 + η_top ^ 2)) := by
    rw [div_le_iff₀ hden1, show (η_top / y₀) * (η_top / (d ^ 2 + η_top ^ 2)) * (d ^ 2 + y₀ ^ 2) =
      (η_top ^ 2 * (d ^ 2 + y₀ ^ 2)) / (y₀ * (d ^ 2 + η_top ^ 2)) by
      field_simp [hy₀.ne', hden2.ne']]
    rw [le_div_iff₀ (mul_pos hy₀ hden2)]
    nlinarith
  exact hdiv

private lemma sum_inv_sq_ge_of_ge {M₀ N : ℕ} (hM₀ : 2 ≤ M₀) :
    ∑ m ∈ Finset.Ico M₀ (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (M₀ : ℝ) := by
  by_cases hle : M₀ ≤ N
  · have hterm : ∀ m ∈ Finset.Ico M₀ (N + 1),
        (1 : ℝ) / (m : ℝ) ^ 2 ≤
          (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm2 : 2 ≤ m := hM₀.trans hm.1
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hdiff : (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) =
          1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne' ∘ (hcast ▸ ·)
        rw [hcast]; field_simp [hm_pos.ne', hm1_ne]; ring
      rw [hdiff]
      have hmul : ((m - 1 : ℕ) : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        rw [hcast]; nlinarith
      exact one_div_le_one_div_of_le (by positivity) hmul
    have hIco : Finset.Ico M₀ (N + 1) =
        (Finset.range (N + 1 - M₀)).map
          ⟨fun k ↦ M₀ + k, fun a b hab ↦ Nat.add_left_cancel hab⟩ := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
      constructor
      · intro hm; exact ⟨m - M₀, by omega, by change M₀ + (m - M₀) = m; omega⟩
      · rintro ⟨k, hk, hmk⟩; change M₀ + k = m at hmk; omega
    calc ∑ m ∈ Finset.Ico M₀ (N + 1), (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Ico M₀ (N + 1),
            ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.range (N + 1 - M₀),
            ((1 : ℝ) / (((M₀ + k) - 1 : ℕ) : ℝ) - (1 : ℝ) / ((M₀ + k : ℕ) : ℝ)) := by
          rw [hIco, Finset.sum_map]; rfl
      _ = ∑ k ∈ Finset.range (N + 1 - M₀),
            ((1 : ℝ) / (((M₀ - 1) + k : ℕ) : ℝ) -
              (1 : ℝ) / (((M₀ - 1) + (k + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 2 <;> congr 1 <;> omega
      _ = (1 : ℝ) / (((M₀ - 1) + 0 : ℕ) : ℝ) -
            (1 : ℝ) / (((M₀ - 1) + (N + 1 - M₀) : ℕ) : ℝ) :=
          Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / (((M₀ - 1) + k : ℕ) : ℝ)) _
      _ ≤ (1 : ℝ) / ((M₀ - 1 : ℕ) : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 : ℝ) / (((M₀ - 1) + (N + 1 - M₀) : ℕ) : ℝ) := by positivity
          simp only [add_zero]; linarith
      _ ≤ 2 / (M₀ : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hM_real : (2 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
  · have hmt : Finset.Ico M₀ (N + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hmt, Finset.sum_empty]
    positivity

private lemma sum_edge_lorentz_le {N a K : ℕ} (hN1 : 1 ≤ N) (hN : a + K < N)
    {E₀ η τ ρ₀ κ' x_val C_TE : ℝ} (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (ha_κ : κ' * (N : ℝ) ≤ (a : ℝ) + 1) (haK_κ : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (h_rig_edge : (40 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' / 4)
    (h_TE_edge : C_TE ≤ κ' / 4)
    (h_1N_edge : 1 / (N : ℝ) ≤ κ' / 4)
    (hjmid_T : |classicalIncLoc N ⟨a + K / 2, by omega⟩ - (E₀ + x_val / ((N : ℝ) * ρ₀))| ≤
      C_TE)
    {u : Fin N → ℝ} (hu_rig : ∀ i : Fin N, |u i - classicalIncLoc N i| ≤ rigidityTol N τ i)
    (S_edge : Finset (Fin N))
    (hS_sub : ∀ i ∈ S_edge,
      ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) < (κ' / 2) * (N : ℝ)) :
    ∑ i ∈ S_edge, lorentzTerm ρ₀ N x_val η E₀ (u i) ≤
      16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let γ := classicalIncLoc N
  let jmid : Fin N := ⟨a + K / 2, by omega⟩
  let T : ℝ := E₀ + x_val / ((N : ℝ) * ρ₀)
  have hpt : ∀ i ∈ S_edge,
      lorentzTerm ρ₀ N x_val η E₀ (u i) ≤ 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ) ^ 2) := by
    intro i hi
    have hi_edge := hS_sub i hi
    let m : ℕ := Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ))
    have hm_int : (m : ℤ) = |(i.val : ℤ) - (jmid.val : ℤ)| := Int.natCast_natAbs _
    have hm_real : (m : ℝ) = |(i.val : ℝ) - (jmid.val : ℝ)| := by exact_mod_cast hm_int
    have hm_ge : (κ' / 2) * (N : ℝ) - 1 ≤ (m : ℝ) := by
      have hmin_cases :
          ((i.val + 1 : ℕ) : ℝ) < (κ' / 2) * (N : ℝ) ∨
            ((N - i.val : ℕ) : ℝ) < (κ' / 2) * (N : ℝ) := by
        rcases le_total (i.val + 1) (N - i.val) with h1 | h2
        · rw [min_eq_left h1] at hi_edge; exact Or.inl hi_edge
        · rw [min_eq_right h2] at hi_edge; exact Or.inr hi_edge
      have hj_lo : κ' * (N : ℝ) - 1 ≤ (jmid.val : ℝ) := by
        have : a ≤ jmid.val := by dsimp only [jmid]; omega
        have h1 : (a : ℝ) ≤ (jmid.val : ℝ) := by exact_mod_cast this
        linarith
      have hj_hi : (jmid.val : ℝ) ≤ (1 - κ') * (N : ℝ) := by
        have : jmid.val ≤ a + K := by dsimp only [jmid]; omega
        have h1 : (jmid.val : ℝ) ≤ ((a + K : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rcases hmin_cases with hlt | hlt
      · have hi_lt : (i.val : ℝ) + 1 < (κ' / 2) * (N : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hlt
        rw [hm_real, abs_sub_comm]
        have : (κ' / 2) * (N : ℝ) - 1 ≤ (jmid.val : ℝ) - (i.val : ℝ) := by
          linarith [mul_pos hκ'.1 hN_pos]
        exact this.trans (le_abs_self _)
      · have hi_gt : (1 - κ' / 2) * (N : ℝ) < (i.val : ℝ) := by
          have hsub : ((N - i.val : ℕ) : ℝ) = (N : ℝ) - (i.val : ℝ) :=
            Nat.cast_sub i.isLt.le
          linarith
        rw [hm_real]
        have : (κ' / 2) * (N : ℝ) - 1 ≤ (i.val : ℝ) - (jmid.val : ℝ) := by linarith
        exact this.trans (le_abs_self _)
    have hgap : (3 : ℝ) * (m : ℝ) / (N : ℝ) ≤ |γ i - γ jmid| := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi : Real.pi * (m : ℝ) / (N : ℝ) ≤ |γ i - γ jmid| := by
        rcases le_total jmid i with hle | hle
        · have hsub := classicalIncLoc_sub_ge hN1 hle
          have hcard : i.val - jmid.val = m := by dsimp only [m]; omega
          rw [hcard] at hsub
          exact hsub.trans (le_abs_self _)
        · have hsub := classicalIncLoc_sub_ge hN1 hle
          have hcard : jmid.val - i.val = m := by dsimp only [m]; omega
          rw [hcard] at hsub
          rw [abs_sub_comm]
          exact hsub.trans (le_abs_self _)
      calc (3 : ℝ) * (m : ℝ) / (N : ℝ) ≤ Real.pi * (m : ℝ) / (N : ℝ) := by gcongr
        _ ≤ |γ i - γ jmid| := hpi
    have h3m_ge : (3 / 2 : ℝ) * κ' - 3 / (N : ℝ) ≤ |γ i - γ jmid| := by
      have h1 : (3 / 2 : ℝ) * κ' - 3 / (N : ℝ) ≤ 3 * (m : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos, sub_mul, div_mul_cancel₀ _ hN_pos.ne']
        nlinarith
      exact h1.trans hgap
    have hrig_edge : |u i - γ i| ≤ κ' / 4 :=
      (hu_rig i).trans ((rigidityTol_le_global hN1 τ i).trans h_rig_edge)
    have hTE_edge' : |γ jmid - T| ≤ κ' / 4 := hjmid_T.trans h_TE_edge
    have huT_ge : κ' / 4 ≤ |u i - T| := by
      have htri1 : |γ i - γ jmid| ≤ |γ i - T| + |γ jmid - T| := by
        calc |γ i - γ jmid| = |(γ i - T) - (γ jmid - T)| := by ring_nf
          _ ≤ |γ i - T| + |γ jmid - T| := abs_sub _ _
      have htri2 : |γ i - T| ≤ |u i - T| + |u i - γ i| := by
        calc |γ i - T| = |(u i - T) - (u i - γ i)| := by ring_nf
          _ ≤ |u i - T| + |u i - γ i| := abs_sub _ _
      have h3N : 3 / (N : ℝ) ≤ 3 * (κ' / 4) := by
        rw [show (3 : ℝ) / (N : ℝ) = 3 * (1 / (N : ℝ)) by ring]
        linarith
      linarith
    have hden_ge : ((N : ℝ) * ρ₀ * (κ' / 4)) ^ 2 ≤
        (x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 + η ^ 2 := by
      have hrew : x_val - (N : ℝ) * ρ₀ * (u i - E₀) = -(N : ℝ) * ρ₀ * (u i - T) := by
        dsimp only [T]; field_simp [hN_pos.ne', hρ₀.ne']; ring
      have hsq : ((N : ℝ) * ρ₀ * (κ' / 4)) ^ 2 ≤ (x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 := by
        rw [hrew, show (-(N : ℝ) * ρ₀ * (u i - T)) ^ 2 =
          ((N : ℝ) * ρ₀) ^ 2 * (u i - T) ^ 2 by ring, ← sq_abs (u i - T),
          show ((N : ℝ) * ρ₀) ^ 2 * |u i - T| ^ 2 =
            ((N : ℝ) * ρ₀ * |u i - T|) ^ 2 by ring]
        have hκ4_nn : 0 ≤ (N : ℝ) * ρ₀ * (κ' / 4) :=
          mul_nonneg (mul_nonneg hN_pos.le hρ₀.le) (by linarith [hκ'.1])
        gcongr
      exact hsq.trans (le_add_of_nonneg_right (sq_nonneg η))
    have hden_pos : 0 < ((N : ℝ) * ρ₀ * (κ' / 4)) ^ 2 :=
      pow_pos (mul_pos (mul_pos hN_pos hρ₀) (by linarith [hκ'.1])) 2
    rw [lorentzTerm_def]
    calc ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 + η ^ 2)
        ≤ ρ₀ * η / ((N : ℝ) * ρ₀ * (κ' / 4)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ) ^ 2) := by
          field_simp [hρ₀.ne', hκ'.1.ne', hN_pos.ne']; ring
  calc ∑ i ∈ S_edge, lorentzTerm ρ₀ N x_val η E₀ (u i)
      ≤ ∑ _i ∈ S_edge, 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ) ^ 2) := Finset.sum_le_sum hpt
    _ = (S_edge.card : ℝ) * (16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ) ^ 2)) := by simp
    _ ≤ (N : ℝ) * (16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (S_edge.card_le_univ.trans_eq (Fintype.card_fin N))
    _ = 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ)) := by
        field_simp [hN_pos.ne', hρ₀.ne', hκ'.1.ne']

private lemma sum_bulk_lorentz_le {N a K : ℕ} (hN1 : 1 ≤ N) (hN : a + K < N)
    {E₀ η τ ρ₀ κ' x_val C_TE : ℝ} (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hK4_ge2 : 2 ≤ K / 4)
    (h_rig_bulk : 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
      ((K / 4 : ℕ) : ℝ) / (N : ℝ))
    (h_TE_bulk : C_TE ≤ ((K / 4 : ℕ) : ℝ) / (N : ℝ))
    (hjmid_T : |classicalIncLoc N ⟨a + K / 2, by omega⟩ - (E₀ + x_val / ((N : ℝ) * ρ₀))| ≤
      C_TE)
    {u : Fin N → ℝ} (hu_rig : ∀ i : Fin N, |u i - classicalIncLoc N i| ≤ rigidityTol N τ i)
    (S_bulk : Finset (Fin N))
    (hS_out : ∀ i ∈ S_bulk, ¬ ∃ j ∈ blkInSet K, blockIdx (le_of_lt hN) j = i)
    (hS_bulk : ∀ i ∈ S_bulk,
      (κ' / 2) * (N : ℝ) ≤ ((min (i.val + 1) (N - i.val) : ℕ) : ℝ))
    (hout_m : ∀ i : Fin N,
      (¬ ∃ j ∈ blkInSet K, blockIdx (le_of_lt hN) j = i) →
      K / 4 ≤ Int.natAbs ((i.val : ℤ) - ((a + K / 2 : ℕ) : ℤ))) :
    ∑ i ∈ S_bulk, lorentzTerm ρ₀ N x_val η E₀ (u i) ≤
      4 * η / (ρ₀ * ((K / 4 : ℕ) : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let γ := classicalIncLoc N
  let jmid : Fin N := ⟨a + K / 2, by omega⟩
  let T : ℝ := E₀ + x_val / ((N : ℝ) * ρ₀)
  have hpt : ∀ i ∈ S_bulk, lorentzTerm ρ₀ N x_val η E₀ (u i) ≤
      (η / ρ₀) * ((1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2) := by
    intro i hi
    have hi_out := hS_out i hi
    let m : ℕ := Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ))
    have hm_ge : K / 4 ≤ m := hout_m i hi_out
    have hm_real_ge : ((K / 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hm_pos : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hK4_ge2.trans hm_ge)
      linarith
    have hmN_lo : ((K / 4 : ℕ) : ℝ) / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hm_real_ge hN_pos.le
    have hgap : (3 : ℝ) * ((m : ℝ) / (N : ℝ)) ≤ |γ i - γ jmid| := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi : Real.pi * (m : ℝ) / (N : ℝ) ≤ |γ i - γ jmid| := by
        rcases le_total jmid i with hle | hle
        · have hsub := classicalIncLoc_sub_ge hN1 hle
          have hcard : i.val - jmid.val = m := by dsimp only [m]; omega
          rw [hcard] at hsub
          exact hsub.trans (le_abs_self _)
        · have hsub := classicalIncLoc_sub_ge hN1 hle
          have hcard : jmid.val - i.val = m := by dsimp only [m]; omega
          rw [hcard] at hsub
          rw [abs_sub_comm]
          exact hsub.trans (le_abs_self _)
      calc (3 : ℝ) * ((m : ℝ) / (N : ℝ)) = 3 * (m : ℝ) / (N : ℝ) := by ring
        _ ≤ Real.pi * (m : ℝ) / (N : ℝ) := by gcongr
        _ ≤ |γ i - γ jmid| := hpi
    have hrig_bulk : |u i - γ i| ≤ (m : ℝ) / (N : ℝ) := by
      have hmin_ge : (κ' / 2) * (N : ℝ) ≤ ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) :=
        hS_bulk i hi
      have hrpow_min : ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
          ((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith [hκ'.1]) hN_pos) hmin_ge (by norm_num)
      have htol_le : rigidityTol N τ i ≤
          40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
        rw [rigidityTol_def]
        have hrpow_prod : ((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ)) =
            (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.mul_rpow (by linarith [hκ'.1]) hN_pos.le
        have hpowN : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
            (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 1; ring
        calc 40 * (N : ℝ) ^ (4 * τ) *
              ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
              (N : ℝ) ^ (-(2 / 3 : ℝ))
            ≤ 40 * (N : ℝ) ^ (4 * τ) *
                ((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
              gcongr
          _ = 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) *
                ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by
              rw [hrpow_prod]; ring
          _ = 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by rw [hpowN]
      exact (hu_rig i).trans (htol_le.trans (h_rig_bulk.trans hmN_lo))
    have hTE_bulk' : |γ jmid - T| ≤ (m : ℝ) / (N : ℝ) :=
      hjmid_T.trans (h_TE_bulk.trans hmN_lo)
    have huT_ge : (m : ℝ) / (N : ℝ) ≤ |u i - T| := by
      have htri1 : |γ i - γ jmid| ≤ |γ i - T| + |γ jmid - T| := by
        calc |γ i - γ jmid| = |(γ i - T) - (γ jmid - T)| := by ring_nf
          _ ≤ |γ i - T| + |γ jmid - T| := abs_sub _ _
      have htri2 : |γ i - T| ≤ |u i - T| + |u i - γ i| := by
        calc |γ i - T| = |(u i - T) - (u i - γ i)| := by ring_nf
          _ ≤ |u i - T| + |u i - γ i| := abs_sub _ _
      linarith
    have hden_ge : ((N : ℝ) * ρ₀ * ((m : ℝ) / (N : ℝ))) ^ 2 ≤
        (x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 + η ^ 2 := by
      have hrew : x_val - (N : ℝ) * ρ₀ * (u i - E₀) = -(N : ℝ) * ρ₀ * (u i - T) := by
        dsimp only [T]; field_simp [hN_pos.ne', hρ₀.ne']; ring
      have hsq : ((N : ℝ) * ρ₀ * ((m : ℝ) / (N : ℝ))) ^ 2 ≤
          (x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 := by
        rw [hrew, show (-(N : ℝ) * ρ₀ * (u i - T)) ^ 2 =
          ((N : ℝ) * ρ₀) ^ 2 * (u i - T) ^ 2 by ring, ← sq_abs (u i - T),
          show ((N : ℝ) * ρ₀) ^ 2 * |u i - T| ^ 2 =
            ((N : ℝ) * ρ₀ * |u i - T|) ^ 2 by ring]
        gcongr
      exact hsq.trans (le_add_of_nonneg_right (sq_nonneg η))
    rw [lorentzTerm_def]
    calc ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 + η ^ 2)
        ≤ ρ₀ * η / ((N : ℝ) * ρ₀ * ((m : ℝ) / (N : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (η / ρ₀) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
          field_simp [hρ₀.ne', hN_pos.ne', hm_pos.ne']
  let S₁ := S_bulk.filter fun i : Fin N ↦ jmid.val < i.val
  let S₂ := S_bulk.filter fun i : Fin N ↦ i.val < jmid.val
  have heq_union : S_bulk = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      have hm_ge := hout_m i (hS_out i hi)
      have hne : i.val ≠ jmid.val := by
        intro heq; rw [heq, sub_self, Int.natAbs_zero] at hm_ge; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hsum_12 :
      (∑ i ∈ S_bulk, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2) =
        (∑ i ∈ S₁, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2) +
          (∑ i ∈ S₂, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2) := by
    rw [heq_union, Finset.sum_union hdisj]
  have hS1_sum :
      ∑ i ∈ S₁, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2 ≤
        2 / ((K / 4 : ℕ) : ℝ) := by
    have hinj1 : Set.InjOn (fun i : Fin N ↦ i.val - jmid.val) S₁ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      ext; omega
    have hmap1 : ∀ i ∈ S₁, i.val - jmid.val ∈ Finset.Ico (K / 4) (N + 1) := fun i hi ↦ by
      have hi_mem := Finset.mem_filter.mp hi
      have hm_ge := hout_m i (hS_out i hi_mem.1)
      have hlt := hi_mem.2
      have hi_lt : i.val < N := i.isLt
      have hj_val : jmid.val = a + K / 2 := rfl
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hterm1 : ∀ i ∈ S₁,
        (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2 =
          (1 : ℝ) / ((i.val - jmid.val : ℕ) : ℝ) ^ 2 := fun i hi ↦ by
      have hlt := (Finset.mem_filter.mp hi).2
      have hcard : Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) = i.val - jmid.val := by omega
      rw [hcard]
    calc ∑ i ∈ S₁, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2
        = ∑ i ∈ S₁, (1 : ℝ) / ((i.val - jmid.val : ℕ) : ℝ) ^ 2 :=
          Finset.sum_congr rfl hterm1
      _ = ∑ m ∈ S₁.image (fun i : Fin N ↦ i.val - jmid.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj1]
      _ ≤ ∑ m ∈ Finset.Ico (K / 4) (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap1)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 / ((K / 4 : ℕ) : ℝ) := sum_inv_sq_ge_of_ge hK4_ge2
  have hS2_sum :
      ∑ i ∈ S₂, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2 ≤
        2 / ((K / 4 : ℕ) : ℝ) := by
    have hinj2 : Set.InjOn (fun i : Fin N ↦ jmid.val - i.val) S₂ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      ext; omega
    have hmap2 : ∀ i ∈ S₂, jmid.val - i.val ∈ Finset.Ico (K / 4) (N + 1) := fun i hi ↦ by
      have hi_mem := Finset.mem_filter.mp hi
      have hm_ge := hout_m i (hS_out i hi_mem.1)
      have hlt := hi_mem.2
      have hj_lt : jmid.val < N := jmid.isLt
      have hj_val : jmid.val = a + K / 2 := rfl
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hterm2 : ∀ i ∈ S₂,
        (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2 =
          (1 : ℝ) / ((jmid.val - i.val : ℕ) : ℝ) ^ 2 := fun i hi ↦ by
      have hlt := (Finset.mem_filter.mp hi).2
      have hcard : Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) = jmid.val - i.val := by omega
      rw [hcard]
    calc ∑ i ∈ S₂, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2
        = ∑ i ∈ S₂, (1 : ℝ) / ((jmid.val - i.val : ℕ) : ℝ) ^ 2 :=
          Finset.sum_congr rfl hterm2
      _ = ∑ m ∈ S₂.image (fun i : Fin N ↦ jmid.val - i.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj2]
      _ ≤ ∑ m ∈ Finset.Ico (K / 4) (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap2)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 / ((K / 4 : ℕ) : ℝ) := sum_inv_sq_ge_of_ge hK4_ge2
  have hηρ_nn : 0 ≤ η / ρ₀ := div_nonneg hη.le hρ₀.le
  have hsum_out : ∑ i ∈ S_bulk, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2 ≤
      4 / ((K / 4 : ℕ) : ℝ) := by
    rw [hsum_12]
    calc (∑ i ∈ S₁, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2) +
          ∑ i ∈ S₂, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2
        ≤ 2 / ((K / 4 : ℕ) : ℝ) + 2 / ((K / 4 : ℕ) : ℝ) := add_le_add hS1_sum hS2_sum
      _ = 4 / ((K / 4 : ℕ) : ℝ) := by ring
  calc ∑ i ∈ S_bulk, lorentzTerm ρ₀ N x_val η E₀ (u i)
      ≤ ∑ i ∈ S_bulk, (η / ρ₀) *
          ((1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = (η / ρ₀) *
          ∑ i ∈ S_bulk, (1 : ℝ) / ((Int.natAbs ((i.val : ℤ) - (jmid.val : ℤ)) : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (η / ρ₀) * (4 / ((K / 4 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsum_out hηρ_nn
    _ = 4 * η / (ρ₀ * ((K / 4 : ℕ) : ℝ)) := by ring

/-- Deterministic exterior resolvent tail bound on any rigid spectrum for an arbitrary block
`[a, a + K)` with bulk margin `κ' ∈ (0, 1/2)` and `K ≥ 8`. -/
public theorem abs_imResFull_sub_imResBlk_le_of_rigid {N a K : ℕ} (hN1 : 1 ≤ N)
    (hN : a + K < N) {E₀ η τ κ' C_TE x_val : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2)
    (hη : 0 < η) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hK4_ge2 : 2 ≤ K / 4)
    (ha_κ : κ' * (N : ℝ) ≤ (a : ℝ) + 1) (haK_κ : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (h_rig_edge : (40 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' / 4)
    (h_1N_edge : 1 / (N : ℝ) ≤ κ' / 4)
    (h_rig_bulk : 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
      ((K / 4 : ℕ) : ℝ) / (N : ℝ))
    (h_TE_edge : C_TE ≤ κ' / 4)
    (h_TE_bulk : C_TE ≤ ((K / 4 : ℕ) : ℝ) / (N : ℝ))
    (hjmid_T : |classicalIncLoc N ⟨a + K / 2, by omega⟩ -
        (E₀ + x_val / ((N : ℝ) * stdSemicircleDensity E₀))| ≤ C_TE)
    (hout_m : ∀ i : Fin N,
      (¬ ∃ j ∈ blkInSet K, blockIdx (le_of_lt hN) j = i) →
      K / 4 ≤ Int.natAbs ((i.val : ℤ) - ((a + K / 2 : ℕ) : ℤ)))
    {u : Fin N → ℝ} (hu_rig : ∀ i : Fin N, |u i - classicalIncLoc N i| ≤ rigidityTol N τ i) :
    let ρ₀ := stdSemicircleDensity E₀
    |imResFull ρ₀ N x_val η E₀ u -
      imResBlk ρ₀ N K x_val η E₀ (fun j ↦ u (blockIdx (le_of_lt hN) j))| ≤
      4 * η / (ρ₀ * ((K / 4 : ℕ) : ℝ)) + 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ)) := by
  let ρ₀ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  let blkImg : Finset (Fin N) := (blkInSet K).image (blockIdx (le_of_lt hN))
  have hinj : ∀ j₁ ∈ blkInSet K, ∀ j₂ ∈ blkInSet K,
      blockIdx (le_of_lt hN) j₁ = blockIdx (le_of_lt hN) j₂ → j₁ = j₂ := fun j₁ _ j₂ _ heq ↦ by
    ext
    have := congrArg Fin.val heq
    simp only [blockIdx_def] at this
    omega
  have hblk_eq : imResBlk ρ₀ N K x_val η E₀ (fun j ↦ u (blockIdx (le_of_lt hN) j)) =
      ∑ i ∈ blkImg, lorentzTerm ρ₀ N x_val η E₀ (u i) := by
    rw [imResBlk_def, Finset.sum_image hinj]
  have hdiff_eq : imResFull ρ₀ N x_val η E₀ u -
        imResBlk ρ₀ N K x_val η E₀ (fun j ↦ u (blockIdx (le_of_lt hN) j)) =
      ∑ i ∈ Finset.univ \ blkImg, lorentzTerm ρ₀ N x_val η E₀ (u i) := by
    rw [imResFull_def, hblk_eq]
    have hsum := Finset.sum_sdiff (Finset.subset_univ blkImg)
      (f := fun i ↦ lorentzTerm ρ₀ N x_val η E₀ (u i))
    linarith
  dsimp only
  rw [hdiff_eq, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
    lorentzTerm_nonneg hρ₀.le hη.le N x_val E₀ (u i))]
  let S_out := Finset.univ \ blkImg
  let S_edge := S_out.filter fun i : Fin N ↦
    ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) < (κ' / 2) * (N : ℝ)
  let S_bulk := S_out.filter fun i : Fin N ↦
    (κ' / 2) * (N : ℝ) ≤ ((min (i.val + 1) (N - i.val) : ℕ) : ℝ)
  have hsplit_out : ∑ i ∈ S_out, lorentzTerm ρ₀ N x_val η E₀ (u i) =
      (∑ i ∈ S_bulk, lorentzTerm ρ₀ N x_val η E₀ (u i)) +
        ∑ i ∈ S_edge, lorentzTerm ρ₀ N x_val η E₀ (u i) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_out
      (fun i : Fin N ↦ (κ' / 2) * (N : ℝ) ≤ ((min (i.val + 1) (N - i.val) : ℕ) : ℝ))]
    simp only [not_le, S_bulk, S_edge]
  have hS_edge := sum_edge_lorentz_le hN1 hN hρ₀ hη hκ' ha_κ haK_κ h_rig_edge
    h_TE_edge h_1N_edge hjmid_T hu_rig S_edge (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hS_bulk := sum_bulk_lorentz_le hN1 hN hρ₀ hη hκ' hK4_ge2 h_rig_bulk h_TE_bulk
    hjmid_T hu_rig S_bulk
    (fun i hi ⟨j, hj, hjeq⟩ ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
        (Finset.mem_image.mpr ⟨j, hj, hjeq⟩))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) hout_m
  rw [hsplit_out]
  exact add_le_add hS_bulk hS_edge

/-- Asymptotic `O(N^{-α})` exterior resolvent tail bound on rigid spectra for polynomial-scale
centered blocks `K = ⌊c * N^α⌋` (`c > 0`, `α ∈ (0, 2/3)`) and margin ratio `θ ∈ (0, 1/2)`. -/
public theorem exists_abs_imResFull_sub_imResBlk_le_of_rigid
    {c α θ E₀ R η : ℝ} (hc : 0 < c) (hα : α ∈ Ioo (0 : ℝ) (2 / 3))
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2))
    (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (_hR : 0 < R) (hη : 0 < η) :
    let ρ₀ := stdSemicircleDensity E₀
    let κ' := centeredBulkMargin E₀ θ
    ∃ N_tail : ℕ, 16 ≤ N_tail ∧ ∀ {N : ℕ} {τ : ℝ},
      N_tail ≤ N → 0 < τ → τ ≤ min (α / 8) (1 / 12) →
      ∀ (hN : centeredBlockA N (centeredBlockK c α N) E₀ + centeredBlockK c α N < N)
        (x_val : ℝ) (_hx : |x_val| ≤ R) (u : Fin N → ℝ),
        (∀ i : Fin N, |u i - classicalIncLoc N i| ≤ rigidityTol N τ i) →
        |imResFull ρ₀ N x_val η E₀ u -
          imResBlk ρ₀ N (centeredBlockK c α N) x_val η E₀
            (fun j ↦ u (blockIdx (le_of_lt hN) j))| ≤
          (48 * η / (ρ₀ * c) + 16 * η / (ρ₀ * κ' ^ 2)) * (N : ℝ) ^ (-α) := by
  let ρ₀ := stdSemicircleDensity E₀
  let κ' := centeredBulkMargin E₀ θ
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  have hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2) :=
    centeredBulkMargin_mem_Ioo hE₀ ⟨hθ.1, hθ.2.trans (by norm_num)⟩
  obtain ⟨N_blk, _, hblk_all⟩ :=
    exists_centeredBlock_bounds hc ⟨hα.1, hα.2.trans (by norm_num)⟩ hθ hE₀
  let C_rig : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_rpow_neg_le'
    (C := C_rig) (α := -(α / 2)) (ε := c / 12) (by linarith [hα.1]) (by positivity)
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_rpow_neg_le'
    (C := 4 / ρ₀ + R / ρ₀) (α := -α) (ε := c / 12) (by linarith [hα.1]) (by positivity)
  obtain ⟨N₃, _, hN₃⟩ := exists_nat_rpow_neg_le'
    (C := (40 : ℝ)) (α := -(1 / 3 : ℝ)) (ε := κ' / 4) (by norm_num) (by linarith [hκ'.1])
  obtain ⟨N₄, _, hN₄⟩ := exists_nat_rpow_neg_le'
    (C := 4 / ρ₀ + R / ρ₀) (α := -(1 : ℝ)) (ε := κ' / 4) (by norm_num) (by linarith [hκ'.1])
  obtain ⟨N₅, _, hN₅⟩ := exists_nat_rpow_neg_le'
    (C := (1 : ℝ)) (α := -(1 : ℝ)) (ε := κ' / 4) (by norm_num) (by linarith [hκ'.1])
  obtain ⟨N₆, _, hN₆⟩ := exists_nat_rpow_neg_le'
    (C := (1 : ℝ)) (α := -α) (ε := c / 24) (by linarith [hα.1]) (by positivity)
  refine ⟨max 16 (max N_blk (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))))),
    le_max_left _ _, fun {N τ} hN_ge hτ_pos hτ_le hN x_val hx u hu_rig ↦ ?_⟩
  have hN_blk' : N_blk ≤ N := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hN_ge
  have hN1_le : N₁ ≤ N :=
    ((le_max_left _ _ |>.trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN2_le : N₂ ≤ N :=
    (((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN3_le : N₃ ≤ N :=
    ((((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN4_le : N₄ ≤ N :=
    (((((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN5_le : N₅ ≤ N :=
    ((((((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN6_le : N₆ ≤ N :=
    ((((((le_max_right _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hblk := hblk_all N hN_blk'
  let K := centeredBlockK c α N
  let a := centeredBlockA N K E₀
  let γ := classicalIncLoc N
  let jmid : Fin N := ⟨a + K / 2, by dsimp only [a, K]; omega⟩
  have hcN_ge24 : (24 : ℝ) ≤ c * (N : ℝ) ^ α := by
    have hinv := hN₆ N hN6_le
    rw [one_mul, Real.rpow_neg hN_pos.le, inv_eq_one_div, div_le_iff₀ hα_pos] at hinv
    linarith
  have hK4_real : (c / 12) * (N : ℝ) ^ α ≤ ((K / 4 : ℕ) : ℝ) := by
    have hK_div : (K : ℝ) / 4 - 1 < ((K / 4 : ℕ) : ℝ) := by
      have h1 : (K : ℝ) < ((K / 4 : ℕ) : ℝ) * 4 + 4 := by
        exact_mod_cast (by omega : K < (K / 4) * 4 + 4)
      linarith
    linarith [hblk.2.2.2.2.1]
  have hK4_ge2 : 2 ≤ K / 4 := by
    have h1 : (2 : ℝ) ≤ ((K / 4 : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  have hT_E₀ : |x_val / ((N : ℝ) * ρ₀)| ≤ R / (ρ₀ * (N : ℝ)) := by
    rw [abs_div, abs_of_pos (mul_pos hN_pos hρ₀)]
    calc |x_val| / ((N : ℝ) * ρ₀) ≤ R / ((N : ℝ) * ρ₀) :=
          div_le_div_of_nonneg_right hx (by positivity)
      _ = R / (ρ₀ * (N : ℝ)) := by ring
  let T : ℝ := E₀ + x_val / ((N : ℝ) * ρ₀)
  let C_TE : ℝ := (4 / ρ₀ + R / ρ₀) / (N : ℝ)
  have hjmid_T : |γ jmid - T| ≤ C_TE := by
    have hrew : γ jmid - T = (γ jmid - E₀) - x_val / ((N : ℝ) * ρ₀) := by dsimp only [T]; ring
    rw [hrew]
    calc |(γ jmid - E₀) - x_val / ((N : ℝ) * ρ₀)|
        ≤ |γ jmid - E₀| + |x_val / ((N : ℝ) * ρ₀)| := abs_sub _ _
      _ ≤ 4 / (ρ₀ * (N : ℝ)) + R / (ρ₀ * (N : ℝ)) :=
          add_le_add hblk.2.2.2.2.2.2.2.1 hT_E₀
      _ = C_TE := by dsimp only [C_TE]; ring
  have hτ_12 : τ ≤ 1 / 12 := hτ_le.trans (min_le_right _ _)
  have hτ_α : τ ≤ α / 8 := hτ_le.trans (min_le_left _ _)
  have h_rig_edge : (40 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' / 4 := by
    have hpow : (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans (hN₃ N hN3_le)
  have h_1N_edge : 1 / (N : ℝ) ≤ κ' / 4 := by
    have h := hN₅ N hN5_le
    rwa [one_mul, Real.rpow_neg_one, ← one_div] at h
  have h_TE_edge : C_TE ≤ κ' / 4 := by
    have h := hN₄ N hN4_le
    rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at h
  have hN_α_rel : (N : ℝ) ^ (-α) * ((N : ℝ) ^ α / (N : ℝ)) = (N : ℝ) ^ (-1 : ℝ) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel,
      Real.rpow_zero, one_mul, Real.rpow_neg_one]
  have h_TE_bulk : C_TE ≤ ((K / 4 : ℕ) : ℝ) / (N : ℝ) := by
    have h2 := hN₂ N hN2_le
    have hC_eq : C_TE = (4 / ρ₀ + R / ρ₀) * (N : ℝ) ^ (-α) * ((N : ℝ) ^ α / (N : ℝ)) := by
      dsimp only [C_TE]
      rw [mul_assoc, hN_α_rel, Real.rpow_neg_one, div_eq_mul_inv]
    calc C_TE
        = (4 / ρ₀ + R / ρ₀) * (N : ℝ) ^ (-α) * ((N : ℝ) ^ α / (N : ℝ)) := hC_eq
      _ ≤ (c / 12) * ((N : ℝ) ^ α / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (c / 12) * (N : ℝ) ^ α / (N : ℝ) := by ring
      _ ≤ ((K / 4 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hK4_real hN_pos.le
  have h_rig_bulk : 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
      ((K / 4 : ℕ) : ℝ) / (N : ℝ) := by
    have h1 := hN₁ N hN1_le
    have hpow_le : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
        (N : ℝ) ^ (-(α / 2)) * ((N : ℝ) ^ α / (N : ℝ)) := by
      rw [show (N : ℝ) ^ α / (N : ℝ) = (N : ℝ) ^ α * (N : ℝ) ^ (-1 : ℝ) by
        rw [div_eq_mul_inv, Real.rpow_neg_one]]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
        ≤ C_rig * ((N : ℝ) ^ (-(α / 2)) * ((N : ℝ) ^ α / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hκ'.1]) _))
      _ = C_rig * (N : ℝ) ^ (-(α / 2)) * ((N : ℝ) ^ α / (N : ℝ)) := by ring
      _ ≤ (c / 12) * ((N : ℝ) ^ α / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (c / 12) * (N : ℝ) ^ α / (N : ℝ) := by ring
      _ ≤ ((K / 4 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hK4_real hN_pos.le
  have hdet := abs_imResFull_sub_imResBlk_le_of_rigid hN1 hN hE₀ hη hκ' hK4_ge2
    hblk.2.2.1 hblk.2.2.2.1 h_rig_edge h_1N_edge h_rig_bulk h_TE_edge h_TE_bulk
    hjmid_T hblk.2.2.2.2.2.2.2.2 hu_rig
  have hbulk_bd : 4 * η / (ρ₀ * ((K / 4 : ℕ) : ℝ)) ≤
      (48 * η / (ρ₀ * c)) * (N : ℝ) ^ (-α) := by
    calc 4 * η / (ρ₀ * ((K / 4 : ℕ) : ℝ))
        ≤ 4 * η / (ρ₀ * ((c / 12) * (N : ℝ) ^ α)) := by gcongr
      _ = (48 * η / (ρ₀ * c)) * (N : ℝ) ^ (-α) := by
          rw [Real.rpow_neg hN_pos.le]
          field_simp [hρ₀.ne', hc.ne', hα_pos.ne']
          ring
  have hedge_bd : 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ)) ≤
      (16 * η / (ρ₀ * κ' ^ 2)) * (N : ℝ) ^ (-α) := by
    have hpow : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hα.2])
    calc 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ))
        = (16 * η / (ρ₀ * κ' ^ 2)) * (N : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; field_simp [hρ₀.ne', hκ'.1.ne', hN_pos.ne']
      _ ≤ (16 * η / (ρ₀ * κ' ^ 2)) * (N : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  calc |imResFull ρ₀ N x_val η E₀ u -
        imResBlk ρ₀ N K x_val η E₀ (fun j ↦ u (blockIdx (le_of_lt hN) j))|
      ≤ 4 * η / (ρ₀ * ((K / 4 : ℕ) : ℝ)) + 16 * η / (ρ₀ * κ' ^ 2 * (N : ℝ)) := hdet
    _ ≤ (48 * η / (ρ₀ * c)) * (N : ℝ) ^ (-α) +
        (16 * η / (ρ₀ * κ' ^ 2)) * (N : ℝ) ^ (-α) := add_le_add hbulk_bd hedge_bd
    _ = (48 * η / (ρ₀ * c) + 16 * η / (ρ₀ * κ' ^ 2)) * (N : ℝ) ^ (-α) := by ring

end TailTruncation

end PaperLib.ProbabilityTheory
