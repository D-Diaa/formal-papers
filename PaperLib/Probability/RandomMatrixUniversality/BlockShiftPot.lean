/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockResolvent
public import PaperLib.Probability.RandomMatrixUniversality.WallRepulsion
public import PaperLib.Probability.RandomMatrixUniversality.DysonDrift

import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleCells
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted Block Potential and Quantile-Shift Estimates

Provides translation invariance of `blockResProd`, semicircle quantile-shift error bounds,
elementary logarithm comparison inequalities, and shifted block exterior potential decompositions
and edge bounds (`shiftPotConst`, `extShiftFinset0`, `shiftBlockExt`, `extSum_split_shift`,
`abs_farEdge_shift_le`).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Translation invariance of `blockResProd` -/

theorem lorentzTerm_translate (ρ₀ : ℝ) (N : ℕ) (x_val η E' Δ t : ℝ) :
    lorentzTerm ρ₀ N x_val η (E' + Δ) (t + Δ) = lorentzTerm ρ₀ N x_val η E' t := by
  rw [lorentzTerm_def, lorentzTerm_def]
  ring_nf

theorem imResBlk_translate (ρ₀ : ℝ) (N K : ℕ) (x_val η E' Δ : ℝ) (v : Fin K → ℝ) :
    imResBlk ρ₀ N K x_val η (E' + Δ) (fun j ↦ v j + Δ) = imResBlk ρ₀ N K x_val η E' v := by
  rw [imResBlk_def, imResBlk_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact lorentzTerm_translate ρ₀ N x_val η E' Δ (v j)

theorem blockResProd_translate (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ) (η M E' Δ : ℝ)
    (v : Fin K → ℝ) :
    blockResProd ρ₀ N K k x η M (E' + Δ) (fun j ↦ v j + Δ) =
      blockResProd ρ₀ N K k x η M E' v := by
  rw [blockResProd_def, blockResProd_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [imResBlk_translate]

/-! ### 2. Semicircle quantile-shift error bounds -/

lemma classicalIncLoc_mem_bulk_Icc {N : ℕ} (hN : 1 ≤ N) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hNκ : 2 ≤ κ * (N : ℝ)) {k : Fin N}
    (hkL : κ * (N : ℝ) ≤ (k.val + 1 : ℝ)) (hkR : (k.val + 1 : ℝ) ≤ (1 - κ) * (N : ℝ)) :
    classicalIncLoc N k ∈ Icc (-2 + κ / 2) (2 - κ / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set γ := classicalIncLoc N k
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := classicalIncLoc_mem_Ioo N k
  have hdens : ∀ t : ℝ, stdSemicircleDensity t ≤ (Real.pi)⁻¹ := fun t ↦ by
    rw [stdSemicircleDensity_def]
    have hsq : Real.sqrt (4 - t ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
  have hcont := continuous_stdSemicircleDensity
  have hcdf_lo : cdf (TauCeti.Probability.semicircleReal 0 1) γ ≤ (Real.pi)⁻¹ * (γ - (-2)) := by
    have hsub := cdf_semicircle_sub_eq_integral (x := -2) (y := γ)
    rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero] at hsub
    rw [hsub]
    calc ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t
        ≤ ∫ _t in (-2 : ℝ)..γ, (Real.pi)⁻¹ :=
          intervalIntegral.integral_mono_on hγ_mem.1.le (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ hdens t
      _ = (Real.pi)⁻¹ * (γ - (-2)) := by simp [mul_comm]
  have hcdf_hi : 1 - cdf (TauCeti.Probability.semicircleReal 0 1) γ ≤ (Real.pi)⁻¹ * (2 - γ) := by
    have hsub := cdf_semicircle_sub_eq_integral (x := γ) (y := 2)
    have h2 : cdf (TauCeti.Probability.semicircleReal 0 1) 2 = 1 := by
      have hneg := cdf_semicircleReal_zero_one_neg 2
      rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl] at hneg
      linarith
    rw [h2] at hsub
    rw [hsub]
    calc ∫ t in γ..2, stdSemicircleDensity t
        ≤ ∫ _t in γ..2, (Real.pi)⁻¹ :=
          intervalIntegral.integral_mono_on hγ_mem.2.le (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ hdens t
      _ = (Real.pi)⁻¹ * (2 - γ) := by simp [mul_comm]
  have hcdf_eq := cdf_classicalIncLoc_eq N k
  have hnum_lo : (κ / 2) * (N : ℝ) ≤ (k.val : ℝ) + 1 / 2 := by
    have : κ / 2 * (N : ℝ) ≤ κ * (N : ℝ) - 1 := by linarith
    linarith
  have hnum_hi : (κ / 2) * (N : ℝ) ≤ (N : ℝ) - ((k.val : ℝ) + 1 / 2) := by
    have : κ / 2 * (N : ℝ) ≤ κ * (N : ℝ) - 1 := by linarith
    linarith
  have hc_lo : κ / 2 ≤ cdf (TauCeti.Probability.semicircleReal 0 1) γ := by
    rw [hcdf_eq, le_div_iff₀ hN_pos]
    exact hnum_lo
  have hc_hi : κ / 2 ≤ 1 - cdf (TauCeti.Probability.semicircleReal 0 1) γ := by
    rw [hcdf_eq]
    have heq : 1 - ((k.val : ℝ) + 1 / 2) / (N : ℝ) =
        ((N : ℝ) - ((k.val : ℝ) + 1 / 2)) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [heq, le_div_iff₀ hN_pos]
    exact hnum_hi
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hL : -2 + κ / 2 ≤ γ := by
    have h1 : (κ / 2) * Real.pi ≤ γ - (-2) := by
      have := mul_le_mul_of_nonneg_left (hc_lo.trans hcdf_lo) Real.pi_pos.le
      rwa [mul_comm (Real.pi), ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
    have h2 : κ / 2 ≤ (κ / 2) * (Real.pi / 2) :=
      le_mul_of_one_le_right (by linarith [hκ.1]) (by linarith)
    nlinarith [hκ.1]
  have hR : γ ≤ 2 - κ / 2 := by
    have h1 : (κ / 2) * Real.pi ≤ 2 - γ := by
      have := mul_le_mul_of_nonneg_left (hc_hi.trans hcdf_hi) Real.pi_pos.le
      rwa [mul_comm (Real.pi), ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
    nlinarith [hκ.1]
  exact ⟨hL, hR⟩

lemma abs_classicalIncLoc_shift_sub_le {N : ℕ} (hN : 1 ≤ N) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hNκ : 2 ≤ κ * (N : ℝ))
    {E₀ : ℝ} (hE₀ : E₀ ∈ Icc (-2 + κ / 2) (2 - κ / 2))
    {m : ℤ} {r r' : Fin N} (hm : (r'.val : ℤ) = (r.val : ℤ) + m)
    (hrL : κ * (N : ℝ) ≤ (r.val + 1 : ℝ)) (hrR : (r.val + 1 : ℝ) ≤ (1 - κ) * (N : ℝ))
    (hr'L : κ * (N : ℝ) ≤ (r'.val + 1 : ℝ)) (hr'R : (r'.val + 1 : ℝ) ≤ (1 - κ) * (N : ℝ)) :
    let ρ₀ := stdSemicircleDensity E₀
    let Δ := (m : ℝ) / ((N : ℝ) * ρ₀)
    let L_ρ := 1 / (Real.pi * Real.sqrt ((κ / 2) * (4 - κ / 2)))
    let C_sp := 2 * Real.pi / Real.sqrt κ
    |classicalIncLoc N r' - classicalIncLoc N r - Δ| ≤
      (L_ρ * C_sp / ρ₀) * (|(m : ℝ)| / (N : ℝ)) *
        (|classicalIncLoc N r - E₀| + C_sp * (|(m : ℝ)| / (N : ℝ))) := by
  intro ρ₀ Δ L_ρ C_sp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE₀_oo : E₀ ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith [hE₀.1, hκ.1], by linarith [hE₀.2, hκ.1]⟩
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀_oo
  set γ := classicalIncLoc N r
  set γ' := classicalIncLoc N r'
  have hγ_mem : γ ∈ Icc (-2 + κ / 2) (2 - κ / 2) :=
    classicalIncLoc_mem_bulk_Icc hN hκ hNκ hrL hrR
  have hγ'_mem : γ' ∈ Icc (-2 + κ / 2) (2 - κ / 2) :=
    classicalIncLoc_mem_bulk_Icc hN hκ hNκ hr'L hr'R
  have hsp : |γ' - γ| ≤ C_sp * (|(m : ℝ)| / (N : ℝ)) := by
    rcases le_total r r' with hle | hle
    · have hm' : (r'.val : ℝ) = (r.val : ℝ) + (m : ℝ) := by exact_mod_cast hm
      have h1r : (r.val : ℝ) ≤ (r'.val : ℝ) := by exact_mod_cast (hle : r.val ≤ r'.val)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by linarith
      have hdiff_nat : ((r'.val - r.val : ℕ) : ℝ) = |(m : ℝ)| := by
        have h1 : r.val ≤ r'.val := hle
        rw [Nat.cast_sub h1, abs_of_nonneg hm_nn]
        linarith
      have hsub := classicalIncLoc_sub_le_bulk hN hκ hle hrL hr'R
      rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
      rw [hdiff_nat] at hsub
      simpa [C_sp, mul_div_assoc] using hsub
    · have hm' : (r'.val : ℝ) = (r.val : ℝ) + (m : ℝ) := by exact_mod_cast hm
      have h1r : (r'.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast (hle : r'.val ≤ r.val)
      have hm_np : (m : ℝ) ≤ 0 := by linarith
      have hdiff_nat : ((r.val - r'.val : ℕ) : ℝ) = |(m : ℝ)| := by
        have h1 : r'.val ≤ r.val := hle
        rw [Nat.cast_sub h1, abs_of_nonpos hm_np]
        linarith
      have hsub := classicalIncLoc_sub_le_bulk hN hκ hle hr'L hrR
      rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
      rw [hdiff_nat] at hsub
      simpa [C_sp, mul_div_assoc] using hsub
  have hint_eq : ∫ t in γ..γ', stdSemicircleDensity t = ρ₀ * Δ := by
    rw [← cdf_semicircle_sub_eq_integral, cdf_classicalIncLoc_eq, cdf_classicalIncLoc_eq]
    have hm' : (r'.val : ℝ) = (r.val : ℝ) + (m : ℝ) := by exact_mod_cast hm
    dsimp only [Δ]
    field_simp [hN_pos.ne', hρ₀.ne']
    linarith
  have hconst_eq : ∫ _t in γ..γ', ρ₀ = ρ₀ * (γ' - γ) := by
    simp [mul_comm]
  have hsub_eq : ρ₀ * (γ' - γ - Δ) = ∫ t in γ..γ', (ρ₀ - stdSemicircleDensity t) := by
    have hi1 : IntervalIntegrable (fun _ ↦ ρ₀) volume γ γ' := intervalIntegrable_const
    have hi2 : IntervalIntegrable stdSemicircleDensity volume γ γ' :=
      continuous_stdSemicircleDensity.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, hconst_eq, hint_eq]
    ring
  have hlip : ∀ t ∈ uIcc γ γ',
      |ρ₀ - stdSemicircleDensity t| ≤ L_ρ * (|γ - E₀| + |γ' - γ|) := by
    intro t ht
    have ht_mem : t ∈ Icc (-2 + κ / 2) (2 - κ / 2) := by
      rcases le_total γ γ' with hle | hle
      · rw [Set.uIcc_of_le hle] at ht
        exact ⟨hγ_mem.1.trans ht.1, ht.2.trans hγ'_mem.2⟩
      · rw [Set.uIcc_of_ge hle] at ht
        exact ⟨hγ'_mem.1.trans ht.1, ht.2.trans hγ_mem.2⟩
    have hL := stdSemicircleDensity_lipschitz_on_bulk
      (κ := κ / 2) (by linarith [hκ.1]) (by linarith [hκ.2]) hE₀ ht_mem
    rw [abs_sub_comm E₀ t] at hL
    have ht_dist : |t - E₀| ≤ |γ - E₀| + |γ' - γ| := by
      have htg : |t - γ| ≤ |γ' - γ| := by
        rcases le_total γ γ' with hle | hle
        · rw [Set.uIcc_of_le hle] at ht
          rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
          linarith [ht.2]
        · rw [Set.uIcc_of_ge hle] at ht
          rw [abs_sub_comm t γ, abs_sub_comm γ' γ,
            abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg (by linarith)]
          linarith [ht.1]
      calc |t - E₀| = |(t - γ) + (γ - E₀)| := by ring_nf
        _ ≤ |t - γ| + |γ - E₀| := abs_add_le _ _
        _ ≤ |γ - E₀| + |γ' - γ| := by linarith
    calc |ρ₀ - stdSemicircleDensity t|
        ≤ L_ρ * |t - E₀| := hL
      _ ≤ L_ρ * (|γ - E₀| + |γ' - γ|) :=
          mul_le_mul_of_nonneg_left ht_dist (by dsimp only [L_ρ]; positivity)
  have hint_bd : |∫ t in γ..γ', (ρ₀ - stdSemicircleDensity t)| ≤
      (L_ρ * (|γ - E₀| + |γ' - γ|)) * |γ' - γ| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := γ) (b := γ')
      (f := fun t ↦ ρ₀ - stdSemicircleDensity t) (C := L_ρ * (|γ - E₀| + |γ' - γ|))
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hlip t (Set.uIoc_subset_uIcc ht))
    simpa only [Real.norm_eq_abs] using hnorm
  rw [← hsub_eq, abs_mul, abs_of_pos hρ₀] at hint_bd
  have h1 : |γ' - γ - Δ| ≤ (L_ρ / ρ₀) * (|γ - E₀| + |γ' - γ|) * |γ' - γ| := by
    calc |γ' - γ - Δ| = (ρ₀ * |γ' - γ - Δ|) / ρ₀ := by field_simp [hρ₀.ne']
      _ ≤ (L_ρ * (|γ - E₀| + |γ' - γ|) * |γ' - γ|) / ρ₀ :=
          div_le_div_of_nonneg_right hint_bd hρ₀.le
      _ = (L_ρ / ρ₀) * (|γ - E₀| + |γ' - γ|) * |γ' - γ| := by ring
  have hLρ_nn : 0 ≤ L_ρ := by dsimp only [L_ρ]; positivity
  have h2 : (L_ρ / ρ₀) * (|γ - E₀| + |γ' - γ|) * |γ' - γ| ≤
      (L_ρ / ρ₀) * (|γ - E₀| + C_sp * (|(m : ℝ)| / (N : ℝ))) *
        (C_sp * (|(m : ℝ)| / (N : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsp) (div_nonneg hLρ_nn hρ₀.le))
      hsp (abs_nonneg _) (mul_nonneg (div_nonneg hLρ_nn hρ₀.le)
        (add_nonneg (abs_nonneg _) (by positivity)))
  refine h1.trans (h2.trans_eq ?_)
  ring

lemma sum_abs_classicalIncLoc_shift_le {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∑ r : Fin N,
      (if h : 0 ≤ (r.val : ℤ) + m ∧ (r.val : ℤ) + m < (N : ℤ) then
        |classicalIncLoc N ⟨((r.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r|
      else 0) ≤ 4 * |(m : ℝ)| := by
  rcases le_total (0 : ℤ) m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hsum_step : ∀ (j : ℕ),
        ∑ r : Fin N,
          (if h : r.val + j + 1 < N then
            classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
          else 0) ≤ 4 := fun j ↦ by
      have hnn : ∀ r : Fin N,
          0 ≤ (if h : r.val + j + 1 < N then
            classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
          else 0) := fun r ↦ by
        split_ifs with h
        · exact sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone
            (by rw [Fin.le_def]; dsimp; omega))
        · exact le_rfl
      have hle_shift :
          ∑ r : Fin N,
            (if h : r.val + j + 1 < N then
              classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
            else 0) ≤
          ∑ s : Fin N,
            (if hs : s.val + 1 < N then
              classicalIncLoc N ⟨s.val + 1, hs⟩ - classicalIncLoc N s
            else 0) := by
        let f : ℕ → ℝ := fun s ↦
          if hs : s + 1 < N then
            classicalIncLoc N ⟨s + 1, hs⟩ - classicalIncLoc N ⟨s, by omega⟩
          else 0
        have hf_nn : ∀ s, 0 ≤ f s := fun s ↦ by
          dsimp only [f]
          split_ifs with hs
          · exact sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone
              (by rw [Fin.le_def]; dsimp; omega))
          · exact le_rfl
        have hlhs :
            ∑ r : Fin N,
              (if h : r.val + j + 1 < N then
                classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
              else 0) =
            ∑ r ∈ Finset.range N, f (r + j) := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦ f (r + j)) N]
        have hrhs :
            ∑ s : Fin N,
              (if hs : s.val + 1 < N then
                classicalIncLoc N ⟨s.val + 1, hs⟩ - classicalIncLoc N s
              else 0) =
            ∑ s ∈ Finset.range N, f s := by
          rw [← Fin.sum_univ_eq_sum_range f N]
        rw [hlhs, hrhs]
        calc ∑ r ∈ Finset.range N, f (r + j)
            = ∑ s ∈ (Finset.range N).image (· + j), f s :=
              (Finset.sum_image (f := f) (fun a _ b _ h ↦ by omega)).symm
          _ ≤ ∑ s ∈ Finset.range (N + j), f s :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr fun a ha ↦
                  Finset.mem_range.mpr (by rw [Finset.mem_range] at ha; omega))
                fun s _ _ ↦ hf_nn s
          _ = ∑ s ∈ Finset.range N, f s + ∑ s ∈ Finset.Ico N (N + j), f s := by
              rw [← Nat.Ico_zero_eq_range,
                ← Finset.sum_Ico_consecutive f (Nat.zero_le N) (Nat.le_add_right N j),
                Nat.Ico_zero_eq_range]
          _ = ∑ s ∈ Finset.range N, f s := by
              have hzero : ∑ s ∈ Finset.Ico N (N + j), f s = 0 :=
                Finset.sum_eq_zero fun s hs ↦ by
                  rw [Finset.mem_Ico] at hs
                  dsimp only [f]
                  split_ifs
                  · omega
                  · rfl
              rw [hzero, add_zero]
      have htel :
          ∑ s : Fin N,
            (if hs : s.val + 1 < N then
              classicalIncLoc N ⟨s.val + 1, hs⟩ - classicalIncLoc N s
            else 0) =
          classicalIncLoc N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
            classicalIncLoc N ⟨0, hN⟩ := by
        let F : ℕ → ℝ := fun s ↦
          if hs : s + 1 < N then
            classicalIncLoc N ⟨s + 1, hs⟩ - classicalIncLoc N ⟨s, by omega⟩
          else 0
        let g : ℕ → ℝ := fun s ↦
          if hs : s < N then classicalIncLoc N ⟨s, hs⟩
          else classicalIncLoc N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        have hstep : ∀ s ∈ Finset.range (N - 1), F s = g (s + 1) - g s := fun s hs ↦ by
          rw [Finset.mem_range] at hs
          dsimp only [F, g]
          split_ifs
          · rfl
          all_goals exfalso; omega
        rw [Fin.sum_univ_eq_sum_range F N]
        have hsplit : ∑ s ∈ Finset.range N, F s =
          ∑ s ∈ Finset.range (N - 1), (g (s + 1) - g s) := by
          have hN_eq : Finset.range N = Finset.range ((N - 1) + 1) := by
            congr 1; exact (Nat.sub_add_cancel hN).symm
          rw [hN_eq, Finset.sum_range_succ]
          have hlast : F (N - 1) = 0 := by
            dsimp only [F]
            split_ifs
            · omega
            · rfl
          rw [hlast, add_zero]
          exact Finset.sum_congr rfl hstep
        rw [hsplit, Finset.sum_range_sub g (N - 1)]
        dsimp only [g]
        split_ifs
        · rfl
        all_goals exfalso; omega
      have hmem1 := classicalIncLoc_mem_Ioo N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hmem0 := classicalIncLoc_mem_Ioo N ⟨0, hN⟩
      linarith [hle_shift, htel, hmem1.2, hmem0.1]
    have hpt : ∀ r : Fin N,
        (if h : 0 ≤ (r.val : ℤ) + (k : ℤ) ∧ (r.val : ℤ) + (k : ℤ) < (N : ℤ) then
          |classicalIncLoc N ⟨((r.val : ℤ) + (k : ℤ)).toNat, by omega⟩ - classicalIncLoc N r|
        else 0) ≤
        ∑ j ∈ Finset.range k,
          (if h : r.val + j + 1 < N then
            classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
          else 0) := fun r ↦ by
      split_ifs with h
      · have htoNat : ((r.val : ℤ) + (k : ℤ)).toNat = r.val + k := by omega
        have hle : r ≤ ⟨((r.val : ℤ) + (k : ℤ)).toNat, by omega⟩ := by
          rw [Fin.le_def]; dsimp; omega
        rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
        have hcongr :
            ∑ j ∈ Finset.range k,
              (if hj : r.val + j + 1 < N then
                classicalIncLoc N ⟨r.val + j + 1, hj⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
              else 0) =
            ∑ j ∈ Finset.range k,
              (classicalIncLoc N ⟨min (r.val + (j + 1)) (N - 1), by omega⟩ -
                classicalIncLoc N ⟨min (r.val + j) (N - 1), by omega⟩) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          split_ifs
          · congr 2 <;> ext <;> dsimp <;> omega
          · exfalso; omega
        rw [hcongr, Finset.sum_range_sub
          (fun j ↦ classicalIncLoc N ⟨min (r.val + j) (N - 1), by omega⟩) k]
        have heq1 : (⟨min (r.val + k) (N - 1), by omega⟩ : Fin N) =
            ⟨((r.val : ℤ) + (k : ℤ)).toNat, by omega⟩ := by
          ext; dsimp; omega
        have heq0 : (⟨min (r.val + 0) (N - 1), by omega⟩ : Fin N) = r := by
          ext; dsimp; omega
        rw [heq1, heq0]
      · refine Finset.sum_nonneg fun j _ ↦ ?_
        split_ifs with hj
        · exact sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone
            (by rw [Fin.le_def]; dsimp; omega))
        · exact le_rfl
    calc ∑ r : Fin N,
          (if h : 0 ≤ (r.val : ℤ) + (k : ℤ) ∧ (r.val : ℤ) + (k : ℤ) < (N : ℤ) then
            |classicalIncLoc N ⟨((r.val : ℤ) + (k : ℤ)).toNat, by omega⟩ - classicalIncLoc N r|
          else 0)
        ≤ ∑ r : Fin N, ∑ j ∈ Finset.range k,
            (if h : r.val + j + 1 < N then
              classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
            else 0) := Finset.sum_le_sum fun r _ ↦ hpt r
      _ = ∑ j ∈ Finset.range k, ∑ r : Fin N,
            (if h : r.val + j + 1 < N then
              classicalIncLoc N ⟨r.val + j + 1, h⟩ - classicalIncLoc N ⟨r.val + j, by omega⟩
            else 0) := Finset.sum_comm
      _ ≤ ∑ _j ∈ Finset.range k, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ hsum_step j
      _ = 4 * |((k : ℤ) : ℝ)| := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
          ring
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm0)
    have hm_eq : m = -(k : ℤ) := by omega
    subst hm_eq
    have hsum_step : ∀ (j : ℕ),
        ∑ r : Fin N,
          (if h : j + 1 ≤ r.val then
            classicalIncLoc N ⟨r.val - j, by omega⟩ - classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
          else 0) ≤ 4 := fun j ↦ by
      let f : ℕ → ℝ := fun s ↦
        if hs : s + 1 < N then
          classicalIncLoc N ⟨s + 1, hs⟩ - classicalIncLoc N ⟨s, by omega⟩
        else 0
      have hf_nn : ∀ s, 0 ≤ f s := fun s ↦ by
        dsimp only [f]
        split_ifs with hs
        · exact sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone
            (by rw [Fin.le_def]; dsimp; omega))
        · exact le_rfl
      have hlhs :
          ∑ r : Fin N,
            (if h : j + 1 ≤ r.val then
              classicalIncLoc N ⟨r.val - j, by omega⟩ -
                classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
            else 0) =
          ∑ r ∈ Finset.Ico (j + 1) N, f (r - (j + 1)) := by
        let G : ℕ → ℝ := fun r ↦
          if h : j + 1 ≤ r ∧ r < N then
            classicalIncLoc N ⟨r - j, by omega⟩ - classicalIncLoc N ⟨r - (j + 1), by omega⟩
          else 0
        have hG :
            (∑ r : Fin N,
              if h : j + 1 ≤ r.val then
                classicalIncLoc N ⟨r.val - j, by omega⟩ -
                  classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
              else 0) = ∑ r : Fin N, G r.val := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [G]
          have hr := r.isLt
          split_ifs
          · rfl
          · exfalso; omega
          · exfalso; omega
          · rfl
        rw [hG, Fin.sum_univ_eq_sum_range G N]
        rcases le_or_gt N (j + 1) with hNj | hNj
        · rw [Finset.Ico_eq_empty_of_le hNj, Finset.sum_empty]
          exact Finset.sum_eq_zero fun r hr ↦ by
            rw [Finset.mem_range] at hr
            dsimp only [G]
            split_ifs
            · exfalso; omega
            · rfl
        · rw [← Nat.Ico_zero_eq_range,
            ← Finset.sum_Ico_consecutive G (Nat.zero_le (j + 1)) hNj.le,
            Nat.Ico_zero_eq_range]
          have hz : ∑ r ∈ Finset.range (j + 1), G r = 0 := Finset.sum_eq_zero fun r hr ↦ by
            rw [Finset.mem_range] at hr
            dsimp only [G]
            split_ifs
            · exfalso; omega
            · rfl
          rw [hz, zero_add]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          dsimp only [G, f]
          split_ifs
          · congr 2; ext; dsimp; omega
          all_goals exfalso; omega
      have htel : ∑ s ∈ Finset.range N, f s ≤ 4 := by
        let g : ℕ → ℝ := fun s ↦
          if hs : s < N then classicalIncLoc N ⟨s, hs⟩
          else classicalIncLoc N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        have hstep : ∀ s ∈ Finset.range (N - 1), f s = g (s + 1) - g s := fun s hs ↦ by
          rw [Finset.mem_range] at hs
          dsimp only [f, g]
          split_ifs
          · rfl
          all_goals exfalso; omega
        have hsplit : ∑ s ∈ Finset.range N, f s =
            ∑ s ∈ Finset.range (N - 1), (g (s + 1) - g s) := by
          have hN_eq : Finset.range N = Finset.range ((N - 1) + 1) := by
            congr 1; exact (Nat.sub_add_cancel hN).symm
          rw [hN_eq, Finset.sum_range_succ]
          have hlast : f (N - 1) = 0 := by
            dsimp only [f]
            split_ifs
            · omega
            · rfl
          rw [hlast, add_zero]
          exact Finset.sum_congr rfl hstep
        rw [hsplit, Finset.sum_range_sub g (N - 1)]
        dsimp only [g]
        split_ifs
        · have hmem1 := classicalIncLoc_mem_Ioo N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          have hmem0 := classicalIncLoc_mem_Ioo N ⟨0, hN⟩
          linarith [hmem1.2, hmem0.1]
        all_goals exfalso; omega
      rw [hlhs]
      calc ∑ r ∈ Finset.Ico (j + 1) N, f (r - (j + 1))
          = ∑ s ∈ (Finset.Ico (j + 1) N).image (· - (j + 1)), f s := by
            refine (Finset.sum_image (f := f) ?_).symm
            intro a ha b hb hab
            dsimp only at hab
            rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
            omega
        _ ≤ ∑ s ∈ Finset.range N, f s :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr fun a ha ↦
                Finset.mem_range.mpr (by rw [Finset.mem_Ico] at ha; omega))
              fun s _ _ ↦ hf_nn s
        _ ≤ 4 := htel
    have hpt : ∀ r : Fin N,
        (if h : 0 ≤ (r.val : ℤ) + -(k : ℤ) ∧ (r.val : ℤ) + -(k : ℤ) < (N : ℤ) then
          |classicalIncLoc N ⟨((r.val : ℤ) + -(k : ℤ)).toNat, by omega⟩ - classicalIncLoc N r|
        else 0) ≤
        ∑ j ∈ Finset.range k,
          (if h : j + 1 ≤ r.val then
            classicalIncLoc N ⟨r.val - j, by omega⟩ - classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
          else 0) := fun r ↦ by
      split_ifs with h
      · have hle : (⟨((r.val : ℤ) + -(k : ℤ)).toNat, by omega⟩ : Fin N) ≤ r := by
          rw [Fin.le_def]; dsimp; omega
        rw [abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
        have hcongr :
            ∑ j ∈ Finset.range k,
              (if hj : j + 1 ≤ r.val then
                classicalIncLoc N ⟨r.val - j, by omega⟩ -
                  classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
              else 0) =
            ∑ j ∈ Finset.range k,
              (classicalIncLoc N ⟨r.val - j, by omega⟩ -
                classicalIncLoc N ⟨r.val - (j + 1), by omega⟩) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          split_ifs
          · rfl
          · exfalso; omega
        rw [hcongr]
        let g : ℕ → ℝ := fun j ↦ classicalIncLoc N ⟨r.val - j, by omega⟩
        have htel :
            ∑ j ∈ Finset.range k,
              (classicalIncLoc N ⟨r.val - j, by omega⟩ -
                classicalIncLoc N ⟨r.val - (j + 1), by omega⟩) =
            g 0 - g k := by
          have := Finset.sum_range_sub g k
          have hneg :
              ∑ j ∈ Finset.range k, (g j - g (j + 1)) =
                -∑ j ∈ Finset.range k, (g (j + 1) - g j) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          dsimp only [g] at hneg this ⊢
          linarith
        rw [htel]
        dsimp only [g]
        have heq0 : (⟨r.val - 0, by omega⟩ : Fin N) = r := by ext; simp
        have heqk : (⟨r.val - k, by omega⟩ : Fin N) =
            ⟨((r.val : ℤ) + -(k : ℤ)).toNat, by omega⟩ := by ext; dsimp; omega
        rw [heq0, heqk]
      · refine Finset.sum_nonneg fun j _ ↦ ?_
        split_ifs with hj
        · exact sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone
            (by rw [Fin.le_def]; dsimp; omega))
        · exact le_rfl
    calc ∑ r : Fin N,
          (if h : 0 ≤ (r.val : ℤ) + -(k : ℤ) ∧ (r.val : ℤ) + -(k : ℤ) < (N : ℤ) then
            |classicalIncLoc N ⟨((r.val : ℤ) + -(k : ℤ)).toNat, by omega⟩ - classicalIncLoc N r|
          else 0)
        ≤ ∑ r : Fin N, ∑ j ∈ Finset.range k,
            (if h : j + 1 ≤ r.val then
              classicalIncLoc N ⟨r.val - j, by omega⟩ -
                classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
            else 0) := Finset.sum_le_sum fun r _ ↦ hpt r
      _ = ∑ j ∈ Finset.range k, ∑ r : Fin N,
            (if h : j + 1 ≤ r.val then
              classicalIncLoc N ⟨r.val - j, by omega⟩ -
                classicalIncLoc N ⟨r.val - (j + 1), by omega⟩
            else 0) := Finset.sum_comm
      _ ≤ ∑ _j ∈ Finset.range k, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ hsum_step j
      _ = 4 * |((-(k : ℤ) : ℤ) : ℝ)| := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.cast_neg,
            Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
          ring

/-! ### 3. Elementary logarithm comparison bounds -/

lemma abs_log_sub_log_le_of_pos {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha_pos : 0 < a := lt_of_lt_of_le hm ha
  have hb_pos : 0 < b := lt_of_lt_of_le hm hb
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha_pos hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub,
      ← Real.log_div hb_pos.ne' ha_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    calc Real.log (b / a) ≤ b / a - 1 := hlog
      _ = (b - a) / a := by field_simp [ha_pos.ne']
      _ ≤ (b - a) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hm ha
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb_pos hab)),
      abs_of_nonneg (sub_nonneg.mpr hab), ← Real.log_div ha_pos.ne' hb_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    calc Real.log (a / b) ≤ a / b - 1 := hlog
      _ = (a - b) / b := by field_simp [hb_pos.ne']
      _ ≤ (a - b) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hm hb

lemma abs_log_one_add_sub_le {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ 2 * |x - y| := by
  have hx1 : (1 / 2 : ℝ) ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hy1 : (1 / 2 : ℝ) ≤ 1 + y := by linarith [(abs_le.mp hy).1]
  have h := abs_log_sub_log_le_of_pos (by norm_num : (0 : ℝ) < 1 / 2) hx1 hy1
  simpa [show |(1 + x) - (1 + y)| = |x - y| by ring_nf, div_eq_mul_inv, mul_comm] using h

lemma sum_Icc_inv_le_log_add_one (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ Real.log (max 1 n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := hk
      have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsub, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at h1
        have heq : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) =
            1 / ((k + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
          ring
        linarith
      have hm1 : max (1 : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right (by exact_mod_cast hk1)
      have hm2 : max (1 : ℝ) ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ k + 1))
      rw [hm1] at ih
      rw [hm2]
      linarith

lemma log_nat_le_mul_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    Real.log (N : ℝ) ≤ (1 / α) * (N : ℝ) ^ α := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos α)
  rw [Real.log_rpow hN_pos] at h1
  have h2 : α * Real.log (N : ℝ) ≤ (N : ℝ) ^ α := by linarith
  calc Real.log (N : ℝ) = (1 / α) * (α * Real.log (N : ℝ)) := by field_simp [hα.ne']
    _ ≤ (1 / α) * (N : ℝ) ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### 4. Shifted block potential constant bound -/

/-- Constant offset between shifted and unshifted block exterior Gibbs potentials at energy `E`. -/
@[expose] def shiftPotConst {N a a' K : ℕ} (_ha : 1 ≤ a) (hN : a + K < N)
    (_ha' : 1 ≤ a') (hN' : a' + K < N) (E : ℝ) : ℝ :=
  let ρ₀ := stdSemicircleDensity E
  let m : ℤ := (a' : ℤ) - (a : ℤ)
  let Δ : ℝ := (m : ℝ) / ((N : ℝ) * ρ₀)
  let C_quad : ℝ := (N : ℝ) / 4 *
    ∑ j : Fin K, (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2)
  let R_far0 : Finset (BlockExt N a K) := Finset.univ.filter fun r ↦
    r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val
  let R_far1 : Finset (BlockExt N a' K) := Finset.univ.filter fun r' ↦
    r'.1.val + K ≤ a' ∨ a' + 2 * K ≤ r'.1.val
  let C_ext0 : ℝ := ∑ j : Fin K, ∑ r ∈ R_far0,
    Real.log (if r.1.val < a then
      classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
    else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))
  let C_ext1 : ℝ := ∑ j : Fin K, ∑ r' ∈ R_far1,
    Real.log (if r'.1.val < a' then
      classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N r'.1
    else classicalIncLoc N r'.1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))
  C_quad + C_ext0 - C_ext1

/-- Definitional expansion of `ProbabilityTheory.shiftPotConst`. -/
theorem shiftPotConst_def {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (ha' : 1 ≤ a') (hN' : a' + K < N) (E : ℝ) :
    shiftPotConst ha hN ha' hN' E =
      let ρ₀ := stdSemicircleDensity E
      let m : ℤ := (a' : ℤ) - (a : ℤ)
      let Δ : ℝ := (m : ℝ) / ((N : ℝ) * ρ₀)
      let C_quad : ℝ := (N : ℝ) / 4 *
        ∑ j : Fin K, (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2)
      let R_far0 : Finset (BlockExt N a K) := Finset.univ.filter fun r ↦
        r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val
      let R_far1 : Finset (BlockExt N a' K) := Finset.univ.filter fun r' ↦
        r'.1.val + K ≤ a' ∨ a' + 2 * K ≤ r'.1.val
      let C_ext0 : ℝ := ∑ j : Fin K, ∑ r ∈ R_far0,
        Real.log (if r.1.val < a then
          classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
        else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))
      let C_ext1 : ℝ := ∑ j : Fin K, ∑ r' ∈ R_far1,
        Real.log (if r'.1.val < a' then
          classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N r'.1
        else classicalIncLoc N r'.1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))
      C_quad + C_ext0 - C_ext1 := rfl

@[simp] theorem shiftPotConst_self {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (E : ℝ) :
    shiftPotConst ha hN ha hN E = 0 := by
  simp [shiftPotConst]

lemma abs_quad_shift_sub_le {N a K : ℕ} (hN : a + K < N) (Δ : ℝ)
    (v : Fin K → ℝ) {B : ℝ}
    (hv : ∀ j : Fin K, |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ B) :
    |(N : ℝ) / 4 * (∑ j : Fin K, (v j + Δ) ^ 2) -
      (N : ℝ) / 4 * (∑ j : Fin K, (v j) ^ 2) -
      (N : ℝ) / 4 * ∑ j : Fin K,
        (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2)| ≤
      (N : ℝ) / 2 * |Δ| * (K : ℝ) * B := by
  have heq : (N : ℝ) / 4 * (∑ j : Fin K, (v j + Δ) ^ 2) -
      (N : ℝ) / 4 * (∑ j : Fin K, (v j) ^ 2) -
      (N : ℝ) / 4 * ∑ j : Fin K,
        (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2) =
      (N : ℝ) / 2 * Δ *
        ∑ j : Fin K, (v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) := by
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / 2)]
  calc (N : ℝ) / 2 * |Δ| * |∑ j : Fin K, (v j - classicalIncLoc N (blockIdx (le_of_lt hN) j))|
      ≤ (N : ℝ) / 2 * |Δ| * ∑ j : Fin K, |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ) / 2 * |Δ| * ∑ _j : Fin K, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hv j) (by positivity)
    _ = (N : ℝ) / 2 * |Δ| * (K : ℝ) * B := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma vandermonde_shift_eq {K : ℕ} (v : Fin K → ℝ) (Δ : ℝ) :
    (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        Real.log ((v p.1.2 + Δ) - (v p.1.1 + Δ))) =
      ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (v p.1.2 - v p.1.1) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring_nf

/-- Partition of `BlockExt N a K` into near-block, shift-in-range far,
and out-of-range far indices. -/
@[expose] def extShiftFinset0 {N a K : ℕ} (m : ℤ) :
    Finset (BlockExt N a K) × Finset (BlockExt N a K) × Finset (BlockExt N a K) :=
  (Finset.univ.filter fun r : BlockExt N a K ↦ ¬(r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val),
   Finset.univ.filter fun r : BlockExt N a K ↦
     (r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val) ∧
       (0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ)),
   Finset.univ.filter fun r : BlockExt N a K ↦
     (r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val) ∧
       ¬(0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ)))

/-- Definitional expansion of `ProbabilityTheory.extShiftFinset0`. -/
theorem extShiftFinset0_def {N a K : ℕ} (m : ℤ) :
    extShiftFinset0 (N := N) (a := a) (K := K) m =
      (Finset.univ.filter fun r : BlockExt N a K ↦ ¬(r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val),
       Finset.univ.filter fun r : BlockExt N a K ↦
         (r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val) ∧
           (0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ)),
       Finset.univ.filter fun r : BlockExt N a K ↦
         (r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val) ∧
           ¬(0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ))) := rfl

/-- Shift exterior index `r : BlockExt N a K` by `m`, falling back to `blockLeftIdx`
when shifted out of bounds. -/
@[expose] def shiftBlockExt {N a a' K : ℕ} (ha' : 1 ≤ a') (hN' : a' + K < N)
    (m : ℤ) (r : BlockExt N a K) : BlockExt N a' K :=
  if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) ∧
      (((r.1.val : ℤ) + m).toNat < a' ∨ a' + K ≤ ((r.1.val : ℤ) + m).toNat) then
    ⟨⟨((r.1.val : ℤ) + m).toNat, by omega⟩, h.2.2⟩
  else blockLeftIdx ha' hN'

lemma shiftBlockExt_val {N a a' K : ℕ} (ha' : 1 ≤ a') (hN' : a' + K < N)
    {r : BlockExt N a K}
    (h1 : 0 ≤ (r.1.val : ℤ) + ((a' : ℤ) - (a : ℤ)))
    (h2 : (r.1.val : ℤ) + ((a' : ℤ) - (a : ℤ)) < (N : ℤ)) :
    (shiftBlockExt ha' hN' ((a' : ℤ) - (a : ℤ)) r).1.val =
      ((r.1.val : ℤ) + ((a' : ℤ) - (a : ℤ))).toNat := by
  have hr := r.2
  dsimp only [shiftBlockExt]
  split_ifs with h
  · rfl
  · exfalso; omega

lemma extSum_split_shift {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (ha' : 1 ≤ a') (hN' : a' + K < N) (Δ : ℝ) (v : Fin K → ℝ)
    (hm_lo : K + ((a' : ℤ) - (a : ℤ)).natAbs < a)
    (hm_hi : a + 2 * K + ((a' : ℤ) - (a : ℤ)).natAbs < N) :
    let m : ℤ := (a' : ℤ) - (a : ℤ)
    let R0 := extShiftFinset0 (N := N) (a := a) (K := K) m
    let R1 := extShiftFinset0 (N := N) (a := a') (K := K) (-m)
    let sh := shiftBlockExt (N := N) (a := a) (K := K) ha' hN' m
    let f0 : Fin K → BlockExt N a K → ℝ := fun j r ↦
      Real.log (if r.1.val < a then v j - classicalIncLoc N r.1 else classicalIncLoc N r.1 - v j)
    let g0 : Fin K → BlockExt N a K → ℝ := fun j r ↦
      Real.log (if r.1.val < a then
        classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
      else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))
    let f1 : Fin K → BlockExt N a' K → ℝ := fun j r' ↦
      Real.log (if r'.1.val < a' then (v j + Δ) - classicalIncLoc N r'.1
        else classicalIncLoc N r'.1 - (v j + Δ))
    let g1 : Fin K → BlockExt N a' K → ℝ := fun j r' ↦
      Real.log (if r'.1.val < a' then
        classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N r'.1
      else classicalIncLoc N r'.1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))
    let C_ext0 := ∑ j : Fin K, ∑ r ∈ R0.2.1 ∪ R0.2.2, g0 j r
    let C_ext1 := ∑ j : Fin K, ∑ r' ∈ R1.2.1 ∪ R1.2.2, g1 j r'
    (∑ j : Fin K, ∑ r' : BlockExt N a' K, f1 j r') -
      (∑ j : Fin K, ∑ r : BlockExt N a K, f0 j r) - (C_ext1 - C_ext0) =
      (∑ j : Fin K, ∑ r ∈ R0.1, (f1 j (sh r) - f0 j r)) +
      (∑ j : Fin K, ∑ r ∈ R0.2.1, ((f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r))) -
      (∑ j : Fin K, ∑ r ∈ R0.2.2, (f0 j r - g0 j r)) +
      (∑ j : Fin K, ∑ r' ∈ R1.2.2, (f1 j r' - g1 j r')) := by
  intro m R0 R1 sh f0 g0 f1 g1 C_ext0 C_ext1
  have hsplit0 : ∀ F : Fin K → BlockExt N a K → ℝ,
      (∑ j : Fin K, ∑ r : BlockExt N a K, F j r) =
      (∑ j : Fin K, ∑ r ∈ R0.1, F j r) +
      (∑ j : Fin K, ∑ r ∈ R0.2.1, F j r) +
      (∑ j : Fin K, ∑ r ∈ R0.2.2, F j r) := fun F ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BlockExt N a K))
      (fun r ↦ r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val) (F j)
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun r : BlockExt N a K ↦ r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val)
      (fun r ↦ 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ)) (F j)
    simp only [Finset.filter_filter] at h2
    change (∑ r : BlockExt N a K, F j r) =
      (∑ r ∈ R0.1, F j r) + (∑ r ∈ R0.2.1, F j r) + (∑ r ∈ R0.2.2, F j r)
    dsimp only [R0, extShiftFinset0]
    linarith
  have hsplit1 : ∀ F : Fin K → BlockExt N a' K → ℝ,
      (∑ j : Fin K, ∑ r' : BlockExt N a' K, F j r') =
      (∑ j : Fin K, ∑ r' ∈ R1.1, F j r') +
      (∑ j : Fin K, ∑ r' ∈ R1.2.1, F j r') +
      (∑ j : Fin K, ∑ r' ∈ R1.2.2, F j r') := fun F ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BlockExt N a' K))
      (fun r' ↦ r'.1.val + K ≤ a' ∨ a' + 2 * K ≤ r'.1.val) (F j)
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun r' : BlockExt N a' K ↦
        r'.1.val + K ≤ a' ∨ a' + 2 * K ≤ r'.1.val)
      (fun r' ↦ 0 ≤ (r'.1.val : ℤ) + (-m) ∧ (r'.1.val : ℤ) + (-m) < (N : ℤ)) (F j)
    simp only [Finset.filter_filter] at h2
    change (∑ r' : BlockExt N a' K, F j r') =
      (∑ r' ∈ R1.1, F j r') + (∑ r' ∈ R1.2.1, F j r') + (∑ r' ∈ R1.2.2, F j r')
    dsimp only [R1, extShiftFinset0]
    linarith
  have hC0 : C_ext0 =
      (∑ j : Fin K, ∑ r ∈ R0.2.1, g0 j r) + (∑ j : Fin K, ∑ r ∈ R0.2.2, g0 j r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        dsimp only [R0, extShiftFinset0] at hr1 hr2
        rw [Finset.mem_filter] at hr1 hr2
        exact hr2.2.2 hr1.2.2)
  have hC1 : C_ext1 =
      (∑ j : Fin K, ∑ r' ∈ R1.2.1, g1 j r') + (∑ j : Fin K, ∑ r' ∈ R1.2.2, g1 j r') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_union (Finset.disjoint_left.mpr fun r' hr1 hr2 ↦ by
        dsimp only [R1, extShiftFinset0] at hr1 hr2
        rw [Finset.mem_filter] at hr1 hr2
        exact hr2.2.2 hr1.2.2)
  have hbij_near : ∀ j : Fin K, ∑ r' ∈ R1.1, f1 j r' = ∑ r ∈ R0.1, f1 j (sh r) := fun j ↦ by
    symm
    refine Finset.sum_bij (fun r _ ↦ sh r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      dsimp only [R0, R1, extShiftFinset0] at hr ⊢
      rw [Finset.mem_filter] at hr ⊢
      have hv := shiftBlockExt_val ha' hN' (r := r) (by omega) (by omega)
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hv]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only [R0, extShiftFinset0] at hr₁ hr₂
      rw [Finset.mem_filter] at hr₁ hr₂
      have hv₁ := shiftBlockExt_val ha' hN' (r := r₁) (by omega) (by omega)
      have hv₂ := shiftBlockExt_val ha' hN' (r := r₂) (by omega) (by omega)
      have hval : (sh r₁).1.val = (sh r₂).1.val := congrArg (fun x : BlockExt N a' K ↦ x.1.val) heq
      rw [hv₁, hv₂] at hval
      ext; omega
    · intro r' hr'
      dsimp only [R0, R1, extShiftFinset0] at hr' ⊢
      rw [Finset.mem_filter] at hr'
      refine ⟨⟨⟨((r'.1.val : ℤ) - m).toNat, by omega⟩, by dsimp; have := r'.2; omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · ext; rw [shiftBlockExt_val ha' hN' (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  have hbij_far : ∀ j : Fin K, ∑ r' ∈ R1.2.1, (f1 j r' - g1 j r') =
      ∑ r ∈ R0.2.1, (f1 j (sh r) - g1 j (sh r)) := fun j ↦ by
    symm
    refine Finset.sum_bij (fun r _ ↦ sh r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      dsimp only [R0, R1, extShiftFinset0] at hr ⊢
      rw [Finset.mem_filter] at hr ⊢
      have hv := shiftBlockExt_val ha' hN' (r := r) hr.2.2.1 hr.2.2.2
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hv]; omega
      · rw [hv]; have hlt := r.1.isLt; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only [R0, extShiftFinset0] at hr₁ hr₂
      rw [Finset.mem_filter] at hr₁ hr₂
      have hv₁ := shiftBlockExt_val ha' hN' hr₁.2.2.1 hr₁.2.2.2
      have hv₂ := shiftBlockExt_val ha' hN' hr₂.2.2.1 hr₂.2.2.2
      have hval : (sh r₁).1.val = (sh r₂).1.val := congrArg (fun x : BlockExt N a' K ↦ x.1.val) heq
      rw [hv₁, hv₂] at hval
      ext; omega
    · intro r' hr'
      dsimp only [R0, R1, extShiftFinset0] at hr' ⊢
      rw [Finset.mem_filter] at hr'
      refine ⟨⟨⟨((r'.1.val : ℤ) + (-m)).toNat, by omega⟩,
        by dsimp; have := r'.2; omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega,
          by dsimp; have := r'.1.isLt; omega⟩
      · ext; rw [shiftBlockExt_val ha' hN' (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  rw [hsplit1 f1, hsplit0 f0, hC1, hC0]
  have h1 : (∑ j : Fin K, ∑ r' ∈ R1.1, f1 j r') - (∑ j : Fin K, ∑ r ∈ R0.1, f0 j r) =
      ∑ j : Fin K, ∑ r ∈ R0.1, (f1 j (sh r) - f0 j r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbij_near j, ← Finset.sum_sub_distrib]
  have h2 : (∑ j : Fin K, ∑ r' ∈ R1.2.1, f1 j r') - (∑ j : Fin K, ∑ r ∈ R0.2.1, f0 j r) -
      ((∑ j : Fin K, ∑ r' ∈ R1.2.1, g1 j r') - (∑ j : Fin K, ∑ r ∈ R0.2.1, g0 j r)) =
      ∑ j : Fin K, ∑ r ∈ R0.2.1, ((f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r)) := by
    have heq : (∑ j : Fin K, ∑ r' ∈ R1.2.1, f1 j r') - (∑ j : Fin K, ∑ r ∈ R0.2.1, f0 j r) -
        ((∑ j : Fin K, ∑ r' ∈ R1.2.1, g1 j r') - (∑ j : Fin K, ∑ r ∈ R0.2.1, g0 j r)) =
        (∑ j : Fin K, ∑ r' ∈ R1.2.1, (f1 j r' - g1 j r')) -
          (∑ j : Fin K, ∑ r ∈ R0.2.1, (f0 j r - g0 j r)) := by
      simp only [Finset.sum_sub_distrib]; ring
    rw [heq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbij_far j, ← Finset.sum_sub_distrib]
  have h3 : (∑ j : Fin K, ∑ r' ∈ R1.2.2, f1 j r') - (∑ j : Fin K, ∑ r' ∈ R1.2.2, g1 j r') =
      ∑ j : Fin K, ∑ r' ∈ R1.2.2, (f1 j r' - g1 j r') := by
    simp only [Finset.sum_sub_distrib]
  have h4 : (∑ j : Fin K, ∑ r ∈ R0.2.2, f0 j r) - (∑ j : Fin K, ∑ r ∈ R0.2.2, g0 j r) =
      ∑ j : Fin K, ∑ r ∈ R0.2.2, (f0 j r - g0 j r) := by
    simp only [Finset.sum_sub_distrib]
  linarith

lemma abs_farEdge_shift_le {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (hN1 : 1 ≤ N)
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (m : ℤ) (hm_small : (m.natAbs : ℝ) + 2 ≤ (κ' / 4) * (N : ℝ))
    (w : Fin K → ℝ) {B : ℝ} (hB_nn : 0 ≤ B) (hB_le : B ≤ κ' / 2)
    (hw : ∀ j : Fin K, |w j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ B) :
    |(∑ j : Fin K, ∑ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) m).2.2,
      (Real.log (if r.1.val < a then w j - classicalIncLoc N r.1
        else classicalIncLoc N r.1 - w j) -
       Real.log (if r.1.val < a then
         classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
       else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))))| ≤
      (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hmN : m.natAbs ≤ N := by
    have h1 : (m.natAbs : ℝ) ≤ (N : ℝ) := by nlinarith [hκ'.2]
    exact_mod_cast h1
  set R_edge := (extShiftFinset0 (N := N) (a := a) (K := K) m).2.2
  have hcard : R_edge.card ≤ 2 * m.natAbs := by
    have hinj : Function.Injective (fun r : BlockExt N a K ↦ r.1.val) := by
      intro r₁ r₂ h; ext; exact h
    have hsub : R_edge.image (fun r : BlockExt N a K ↦ r.1.val) ⊆
        Finset.range m.natAbs ∪ Finset.Ico (N - m.natAbs) N := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      dsimp only [R_edge, extShiftFinset0] at hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hlt := r.1.isLt
      omega
    have h1 : R_edge.card = (R_edge.image (fun r : BlockExt N a K ↦ r.1.val)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range, Nat.card_Ico] at h2
    omega
  have hterm : ∀ j : Fin K, ∀ r ∈ R_edge,
      |Real.log (if r.1.val < a then w j - classicalIncLoc N r.1
         else classicalIncLoc N r.1 - w j) -
       Real.log (if r.1.val < a then
         classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
       else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))| ≤
      (2 / κ') * B := fun j r hr ↦ by
    dsimp only [R_edge, extShiftFinset0] at hr
    rw [Finset.mem_filter] at hr
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnot : r.1.val < m.natAbs ∨ N - m.natAbs ≤ r.1.val := by omega
    have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by
      have : ((a + K : ℕ) : ℝ) = (a : ℝ) + (K : ℝ) := Nat.cast_add a K
      linarith
    have hgap : κ' ≤
        (if r.1.val < a then
          classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
        else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) := by
      split_ifs with hlt
      · have hrm : r.1.val < m.natAbs := by
          rcases hnot with h1 | h1
          · exact h1
          · exfalso
            have h1R : (N : ℝ) - (m.natAbs : ℝ) ≤ (r.1.val : ℝ) := by
              have hle : ((N - m.natAbs : ℕ) : ℝ) ≤ (r.1.val : ℝ) := by exact_mod_cast h1
              rw [Nat.cast_sub hmN] at hle
              exact hle
            have hr_lt : (r.1.val : ℝ) < (a : ℝ) := by exact_mod_cast hlt
            linarith [Nat.cast_nonneg (α := ℝ) K]
        have hle_idx : r.1 ≤ blockIdx (le_of_lt hN) j := by
          rw [Fin.le_def, blockIdx_def]; dsimp; omega
        have hsub := classicalIncLoc_sub_ge hN1 hle_idx
        have hdiff : ((κ' / 2) * (N : ℝ)) ≤
            (((blockIdx (le_of_lt hN) j).val - r.1.val : ℕ) : ℝ) := by
          rw [blockIdx_def]; dsimp
          rw [Nat.cast_sub (by omega), Nat.cast_add]
          have : (r.1.val : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast hrm
          linarith [Nat.cast_nonneg (α := ℝ) j.val]
        calc κ' ≤ Real.pi * (κ' / 2) := by nlinarith
          _ = Real.pi * ((κ' / 2) * (N : ℝ)) / (N : ℝ) := by
              field_simp [hN_pos.ne']
          _ ≤ Real.pi * (((blockIdx (le_of_lt hN) j).val - r.1.val : ℕ) : ℝ) / (N : ℝ) := by
              gcongr
          _ ≤ classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1 := hsub
      · have hrm : N - m.natAbs ≤ r.1.val := by
          rcases hnot with h1 | h1
          · exfalso
            have hr_lt : (r.1.val : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast h1
            have ha_le : (a : ℝ) ≤ (r.1.val : ℝ) := by
              have : a ≤ r.1.val := by have := r.2; omega
              exact_mod_cast this
            linarith
          · exact h1
        have hle_idx : blockIdx (le_of_lt hN) j ≤ r.1 := by
          rw [Fin.le_def, blockIdx_def]; dsimp; have := r.2; omega
        have hsub := classicalIncLoc_sub_ge hN1 hle_idx
        have hdiff : ((κ' / 2) * (N : ℝ)) ≤
            ((r.1.val - (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) := by
          rw [blockIdx_def]; dsimp
          have h1 : N - m.natAbs ≤ r.1.val := hrm
          have h2 : a + j.val ≤ r.1.val := by have := r.2; omega
          have h3 : ((N - m.natAbs : ℕ) : ℝ) ≤ (r.1.val : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_sub h2, Nat.cast_add]
          rw [Nat.cast_sub hmN] at h3
          have hj_lt : (j.val : ℝ) < (K : ℝ) := by exact_mod_cast j.isLt
          linarith
        calc κ' ≤ Real.pi * (κ' / 2) := by nlinarith
          _ = Real.pi * ((κ' / 2) * (N : ℝ)) / (N : ℝ) := by
              field_simp [hN_pos.ne']
          _ ≤ Real.pi * ((r.1.val - (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) / (N : ℝ) := by
              gcongr
          _ ≤ classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j) := hsub
    have hbd_diff : |w j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ B := hw j
    have hm_pos : (0 : ℝ) < κ' / 2 := by positivity
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hgap
      have ha1 : κ' / 2 ≤ w j - classicalIncLoc N r.1 := by
        linarith [(abs_le.mp hbd_diff).1]
      have ha2 : κ' / 2 ≤ classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1 :=
        by linarith
      have hlog := abs_log_sub_log_le_of_pos hm_pos ha1 ha2
      have heq : |(w j - classicalIncLoc N r.1) -
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1)| =
          |w j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| := by ring_nf
      rw [heq] at hlog
      calc |Real.log (w j - classicalIncLoc N r.1) -
              Real.log (classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1)|
          ≤ |w j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| / (κ' / 2) := hlog
        _ ≤ B / (κ' / 2) := div_le_div_of_nonneg_right hbd_diff hm_pos.le
        _ = (2 / κ') * B := by ring
    · simp only [hlt, ↓reduceIte] at hgap
      have ha1 : κ' / 2 ≤ classicalIncLoc N r.1 - w j := by
        linarith [(abs_le.mp hbd_diff).2]
      have ha2 : κ' / 2 ≤ classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j) :=
        by linarith
      have hlog := abs_log_sub_log_le_of_pos hm_pos ha1 ha2
      have heq : |(classicalIncLoc N r.1 - w j) -
          (classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))| =
          |w j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| := by
        rw [abs_sub_comm]; ring_nf
      rw [heq] at hlog
      calc |Real.log (classicalIncLoc N r.1 - w j) -
              Real.log (classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))|
          ≤ |w j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| / (κ' / 2) := hlog
        _ ≤ B / (κ' / 2) := div_le_div_of_nonneg_right hbd_diff hm_pos.le
        _ = (2 / κ') * B := by ring
  calc |∑ j : Fin K, ∑ r ∈ R_edge, _|
      ≤ ∑ j : Fin K, |∑ r ∈ R_edge, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin K, ∑ r ∈ R_edge, |(_ : ℝ)| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin K, ∑ _r ∈ R_edge, (2 / κ') * B :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r hr ↦ hterm j r hr
    _ = (K : ℝ) * (R_edge.card : ℝ) * ((2 / κ') * B) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B := by
        have hcardR : (R_edge.card : ℝ) ≤ 2 * (m.natAbs : ℝ) := by exact_mod_cast hcard
        have h1 : (K : ℝ) * (R_edge.card : ℝ) ≤ (K : ℝ) * (2 * (m.natAbs : ℝ)) :=
          mul_le_mul_of_nonneg_left hcardR (Nat.cast_nonneg _)
        calc (K : ℝ) * (R_edge.card : ℝ) * ((2 / κ') * B)
            ≤ (K : ℝ) * (2 * (m.natAbs : ℝ)) * ((2 / κ') * B) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) hB_nn)
          _ = (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B := by ring

lemma sum_inv_dist_finset_le {N a K : ℕ} (S : Finset (BlockExt N a K)) (idx : ℕ)
    (hidx : idx ≤ N) (h_ne : ∀ r ∈ S, r.1.val ≠ idx) :
    ∑ r ∈ S, (1 : ℝ) / (((r.1.val : ℤ) - (idx : ℤ)).natAbs : ℝ) ≤
      2 * (Real.log (max 1 N : ℝ) + 1) := by
  let SL := S.filter fun r ↦ r.1.val < idx
  let SR := S.filter fun r ↦ idx < r.1.val
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    dsimp only [SL, SR] at h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  have hunion : S = SL ∪ SR := by
    ext r
    simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      have hne := h_ne r hr
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr ⟨hr, hgt⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hL : ∑ r ∈ SL, (1 : ℝ) / (((r.1.val : ℤ) - (idx : ℤ)).natAbs : ℝ) ≤
      Real.log (max 1 N : ℝ) + 1 := by
    have hinj : ∀ r₁ ∈ SL, ∀ r₂ ∈ SL, idx - r₁.1.val = idx - r₂.1.val → r₁ = r₂ := by
      intro r₁ h1 r₂ h2 heq
      dsimp only [SL] at h1 h2
      rw [Finset.mem_filter] at h1 h2
      ext; omega
    have hcongr : ∑ r ∈ SL, (1 : ℝ) / (((r.1.val : ℤ) - (idx : ℤ)).natAbs : ℝ) =
        ∑ r ∈ SL, (1 : ℝ) / ((idx - r.1.val : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [SL] at hr
      rw [Finset.mem_filter] at hr
      have hna : ((r.1.val : ℤ) - (idx : ℤ)).natAbs = idx - r.1.val := by omega
      rw [hna]
    rw [hcongr, ← Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)).trans
      (sum_Icc_inv_le_log_add_one N)
    rw [Finset.mem_image] at hd
    rcases hd with ⟨r, hr, rfl⟩
    dsimp only [SL] at hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_Icc]
    omega
  have hR : ∑ r ∈ SR, (1 : ℝ) / (((r.1.val : ℤ) - (idx : ℤ)).natAbs : ℝ) ≤
      Real.log (max 1 N : ℝ) + 1 := by
    have hinj : ∀ r₁ ∈ SR, ∀ r₂ ∈ SR, r₁.1.val - idx = r₂.1.val - idx → r₁ = r₂ := by
      intro r₁ h1 r₂ h2 heq
      dsimp only [SR] at h1 h2
      rw [Finset.mem_filter] at h1 h2
      ext; omega
    have hcongr : ∑ r ∈ SR, (1 : ℝ) / (((r.1.val : ℤ) - (idx : ℤ)).natAbs : ℝ) =
        ∑ r ∈ SR, (1 : ℝ) / ((r.1.val - idx : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [SR] at hr
      rw [Finset.mem_filter] at hr
      have hna : ((r.1.val : ℤ) - (idx : ℤ)).natAbs = r.1.val - idx := by omega
      rw [hna]
    rw [hcongr, ← Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)).trans
      (sum_Icc_inv_le_log_add_one N)
    rw [Finset.mem_image] at hd
    rcases hd with ⟨r, hr, rfl⟩
    dsimp only [SR] at hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_Icc]
    have hlt := r.1.isLt
    omega
  rw [hunion, Finset.sum_union hdisj]
  linarith

end ProbabilityTheory
