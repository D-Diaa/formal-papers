/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleCells

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exterior Semicircle Riemann-Sum Error Bounds

Quantile-cell Riemann-sum approximation bounds comparing discrete particle sums over a rigid
configuration `z : Fin N → ℝ` against `N * ∫ ρ(t) / (x - t)^p dt` (`p = 1, 2`) on `(-2, s_L]`
(`riemann_ext_left_err`) and `[s_R, 2)` (`riemann_ext_right_err`, deduced by reflection).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 5. Exterior `1 / (x - t)` and `1 / (x - t)²` Riemann-sum error bounds -/

private lemma integral_inv_sub_pow_two_le {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) :
    ∫ t in a..b, 1 / (x - t) ^ 2 ≤ 1 / (x - b) := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun r : ℝ ↦ 1 / (x - r)) (1 / (x - t) ^ 2) t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have hne : x - t ≠ 0 := by linarith only [ht.2, hbx]
    have hsub : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    exact ((hasDerivAt_const t (1 : ℝ)).div hsub hne).congr_deriv (by ring)
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (x - t) ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hbx])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have hnn : 0 ≤ 1 / (x - a) := div_nonneg zero_le_one (by linarith only [hab, hbx])
  linarith only [hnn]

private lemma integral_inv_sub_pow_three_le {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) :
    ∫ t in a..b, 1 / (x - t) ^ 3 ≤ 1 / (2 * (x - b) ^ 2) := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun r : ℝ ↦ 1 / (2 * (x - r) ^ 2)) (1 / (x - t) ^ 3) t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have hne : x - t ≠ 0 := by linarith only [ht.2, hbx]
    have hsub : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hsq : HasDerivAt (fun r : ℝ ↦ (x - r) ^ 2) (-2 * (x - t)) t := by
      have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (x - t)) (x - t) := by
        simpa using hasDerivAt_pow 2 (x - t)
      exact (hp.comp t hsub).congr_deriv (by ring)
    refine ((hasDerivAt_const t (1 : ℝ)).div (hsq.const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))).congr_deriv ?_
    field_simp [hne]; ring
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (x - t) ^ 3) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
      fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.2, hbx])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have hnn : 0 ≤ 1 / (2 * (x - a) ^ 2) := by positivity
  linarith only [hnn]

private lemma abs_inv_sub_le {x u v : ℝ} (hu : u < x) (hv : v < x) :
    |1 / (x - u) - 1 / (x - v)| ≤ |u - v| / (min (x - u) (x - v)) ^ 2 := by
  have h1 : 0 < x - u := sub_pos.mpr hu
  have h2 : 0 < x - v := sub_pos.mpr hv
  have hm : 0 < min (x - u) (x - v) := lt_min h1 h2
  rw [show 1 / (x - u) - 1 / (x - v) = (u - v) / ((x - u) * (x - v)) by
    field_simp [h1.ne', h2.ne']; ring, abs_div, abs_of_pos (mul_pos h1 h2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) (by
    rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm.le h1.le)

private lemma abs_inv_sub_sq_le {x u v : ℝ} (hu : u < x) (hv : v < x) :
    |1 / (x - u) ^ 2 - 1 / (x - v) ^ 2| ≤ 2 * |u - v| / (min (x - u) (x - v)) ^ 3 := by
  have h1 : 0 < x - u := sub_pos.mpr hu
  have h2 : 0 < x - v := sub_pos.mpr hv
  have hm : 0 < min (x - u) (x - v) := lt_min h1 h2
  have hid : 1 / (x - u) ^ 2 - 1 / (x - v) ^ 2 =
      (u - v) * ((x - u) + (x - v)) / ((x - u) ^ 2 * (x - v) ^ 2) := by
    field_simp [h1.ne', h2.ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_pos (add_pos h1 h2),
    abs_of_pos (mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos h2))]
  have hfrac : ((x - u) + (x - v)) / ((x - u) ^ 2 * (x - v) ^ 2) ≤
      2 / (min (x - u) (x - v)) ^ 3 := by
    rw [show ((x - u) + (x - v)) / ((x - u) ^ 2 * (x - v) ^ 2) =
      1 / ((x - u) * (x - v) ^ 2) + 1 / ((x - u) ^ 2 * (x - v)) by
      field_simp [h1.ne', h2.ne']]
    have ha : min (x - u) (x - v) ^ 3 ≤ (x - u) * (x - v) ^ 2 := by
      have hml := min_le_left (x - u) (x - v)
      have hmr := min_le_right (x - u) (x - v)
      have hsq : min (x - u) (x - v) ^ 2 ≤ (x - v) ^ 2 := by nlinarith only [hm, hmr]
      calc min (x - u) (x - v) ^ 3 = min (x - u) (x - v) * min (x - u) (x - v) ^ 2 := by ring
        _ ≤ (x - u) * (x - v) ^ 2 := mul_le_mul hml hsq (sq_nonneg _) h1.le
    have hb : min (x - u) (x - v) ^ 3 ≤ (x - u) ^ 2 * (x - v) := by
      have hml := min_le_left (x - u) (x - v)
      have hmr := min_le_right (x - u) (x - v)
      have hsq : min (x - u) (x - v) ^ 2 ≤ (x - u) ^ 2 := by nlinarith only [hm, hml]
      calc min (x - u) (x - v) ^ 3 = min (x - u) (x - v) ^ 2 * min (x - u) (x - v) := by ring
        _ ≤ (x - u) ^ 2 * (x - v) := mul_le_mul hsq hmr hm.le (sq_nonneg _)
    have h1' := div_le_div_of_nonneg_left zero_le_one (pow_pos hm 3) ha
    have h2' := div_le_div_of_nonneg_left zero_le_one (pow_pos hm 3) hb
    have hadd := add_le_add h1' h2'
    calc 1 / ((x - u) * (x - v) ^ 2) + 1 / ((x - u) ^ 2 * (x - v))
        ≤ 1 / min (x - u) (x - v) ^ 3 + 1 / min (x - u) (x - v) ^ 3 := hadd
      _ = 2 / min (x - u) (x - v) ^ 3 := by ring
  calc |u - v| * ((x - u) + (x - v)) / ((x - u) ^ 2 * (x - v) ^ 2)
      = |u - v| * (((x - u) + (x - v)) / ((x - u) ^ 2 * (x - v) ^ 2)) := by ring
    _ ≤ |u - v| * (2 / (min (x - u) (x - v)) ^ 3) :=
        mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
    _ = 2 * |u - v| / (min (x - u) (x - v)) ^ 3 := by ring

/-- Left exterior Riemann-sum error bound for both `1 / (x - t)` and `1 / (x - t)²` on
`(-2, s_L]`. -/
theorem riemann_ext_left_err {N : ℕ} (hN : 1 ≤ N) {κ' τ Δ_b s_L x : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b)
    (hN_bulk : 16 ≤ κ' * (N : ℝ))
    (hsL_cdf_lo : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_L)
    (hsL_cdf_hi : cdf (semicircleReal 0 1) s_L ≤ 1 - 5 * κ' / 8)
    (hsL_mem : s_L ∈ Ioo (-2 : ℝ) 2) (hxs : s_L < x)
    (z : Fin N → ℝ)
    (hz_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |z m - classicalIncLoc N m| ≤ Δ_b)
    (hz_all : ∀ m : Fin N, |z m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (hxs_sep : 2 * (Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) ≤ x - s_L) :
    let w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
    let R := Δ_b + w
    let S_L := Finset.univ.filter fun m : Fin N ↦ z m ≤ s_L
    |∑ m ∈ S_L, 1 / (x - z m) -
        (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t)| ≤
      ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 +
        (4 / Real.pi) * (N : ℝ) * R / (x - s_L) +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (x - s_L)) ∧
    |∑ m ∈ S_L, 1 / (x - z m) ^ 2 -
        (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t) ^ 2| ≤
      (2 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 3 +
        (8 / Real.pi) * (N : ℝ) * R / (x - s_L) ^ 2 +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2) := by
  intro w R S_L
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hκ'_pos : 0 < κ' := hκ'.1
  have hxs_pos : 0 < x - s_L := sub_pos.mpr hxs
  have hw_pos : 0 < w := by
    have : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hR_pos : 0 < R := add_pos hΔb hw_pos
  have hm_e : 0 < κ' * Real.pi / 16 := by positivity
  let I_L := Finset.univ.filter fun m : Fin N ↦ semicircleCell N (m.val + 1) ≤ s_L
  -- Right-tail exclusion: if `(m+1) > (1 - κ'/2) * N`, then `m ∉ S_L` and `m ∉ I_L`.
  have hright_excl : ∀ m : Fin N, (1 - κ' / 2) * (N : ℝ) < (m.val + 1 : ℝ) →
      s_L < semicircleCell N m.val ∧ s_L < z m := by
    intro m hm
    have hqm_cdf : 1 - 9 * κ' / 16 < cdf (semicircleReal 0 1) (semicircleCell N m.val) := by
      rw [cdf_semicircleCell hN m.isLt.le]
      rw [lt_div_iff₀ hN_pos]
      linarith only [hm, hN_bulk]
    have hqm_gt : s_L < semicircleCell N m.val := by
      by_contra hle; push Not at hle
      have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
        (semicircleCell_mem_Icc N m.val) ⟨hsL_mem.1.le, hsL_mem.2.le⟩ hle
      linarith only [hc, hqm_cdf, hsL_cdf_hi, hκ'_pos]
    have hgap := cdf_semicircle_sub_le hqm_gt.le
    have hsep : κ' * Real.pi / 16 ≤ semicircleCell N m.val - s_L := by
      have h1 : κ' / 16 ≤ Real.pi⁻¹ * (semicircleCell N m.val - s_L) := by
        linarith only [hgap, hqm_cdf, hsL_cdf_hi]
      have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at h2
      linarith only [h2]
    have hγ_gt := (classicalIncLoc_mem_cell_Ioo m).1
    have hz_err : |z m - classicalIncLoc N m| ≤ κ' * Real.pi / 32 := by
      have h1 := hz_all m
      have h2 := rigidityTol_le_global hN τ m
      linarith only [h1, h2, hedge_sep]
    exact ⟨hqm_gt, by linarith only [hsep, hγ_gt, (abs_le.mp hz_err).1, hm_e]⟩
  -- Left-edge: for `(m+1) < (κ'/2)*N`, `q_{m+1} ≤ s_L - κ'*π/8` and `z m ≤ s_L - κ'*π/16`.
  have hleft_edge : ∀ m : Fin N, (m.val + 1 : ℝ) < (κ' / 2) * (N : ℝ) →
      semicircleCell N (m.val + 1) ≤ s_L - κ' * Real.pi / 8 ∧
      z m ≤ s_L - κ' * Real.pi / 16 := by
    intro m hmlt
    have hcdf_m : cdf (semicircleReal 0 1) (semicircleCell N (m.val + 1)) < κ' / 2 := by
      rw [cdf_semicircleCell hN m.isLt, Nat.cast_succ]
      exact (div_lt_iff₀ hN_pos).mpr hmlt
    have hq_le : semicircleCell N (m.val + 1) ≤ s_L := by
      by_contra hgt; push Not at hgt
      have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
        ⟨hsL_mem.1.le, hsL_mem.2.le⟩ (semicircleCell_mem_Icc N (m.val + 1)) hgt.le
      linarith only [hc, hcdf_m, hsL_cdf_lo, hκ'_pos]
    have hgap := cdf_semicircle_sub_le hq_le
    have h1 : κ' / 8 ≤ Real.pi⁻¹ * (s_L - semicircleCell N (m.val + 1)) := by
      have hc1 : cdf (semicircleReal 0 1) s_L -
          cdf (semicircleReal 0 1) (semicircleCell N (m.val + 1)) ≤
          Real.pi⁻¹ * (s_L - semicircleCell N (m.val + 1)) := hgap
      linarith only [hc1, hcdf_m, hsL_cdf_lo]
    have hq_sep : semicircleCell N (m.val + 1) ≤ s_L - κ' * Real.pi / 8 := by
      have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at h2
      linarith only [h2]
    have hγ_lt := (classicalIncLoc_mem_cell_Ioo m).2
    have hz_err : |z m - classicalIncLoc N m| ≤ κ' * Real.pi / 32 := by
      have h1 := hz_all m
      have h2 := rigidityTol_le_global hN τ m
      linarith only [h1, h2, hedge_sep]
    exact ⟨hq_sep, by linarith only [hγ_lt, hq_sep, (abs_le.mp hz_err).2, hm_e]⟩
  -- Bulk cell width & displacement for `(κ'/2)*N ≤ m+1 ≤ (1 - κ'/2)*N`.
  have hbulk_cell : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
      |z m - classicalIncLoc N m| ≤ Δ_b ∧
      semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ w := by
    intro m hmL hmR
    refine ⟨hz_bulk m hmL (by linarith only [hmR]), ?_⟩
    have hm_lo : (κ' / 4) * (N : ℝ) ≤ (m.val : ℝ) := by linarith only [hmL, hN_bulk]
    have hm_hi : (m.val : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := by
      nlinarith only [hmR, hκ'_pos, hN_pos]
    have hm1_lo : (κ' / 4) * (N : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; nlinarith only [hmL, hκ'_pos, hN_pos]
    have hm1_hi : ((m.val + 1 : ℕ) : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; nlinarith only [hmR, hκ'_pos, hN_pos]
    have hL := (semicircleCell_mem_Icc_of_bulk hN m.isLt.le hm_lo hm_hi).1
    have hR := (semicircleCell_mem_Icc_of_bulk hN m.isLt hm1_lo hm1_hi).2
    have hcm := semicircleCell_width_le_of_margin m (c := κ' / 4 * Real.pi) (by positivity) hL hR
    have heq : 2 * (κ' / 4 * Real.pi) = κ' * Real.pi / 2 := by ring
    rwa [heq] at hcm
  -- Partition `S_L ∩ I_L` into `E` (edge) and `B` (bulk).
  let M := S_L ∩ I_L
  let E := M.filter fun m : Fin N ↦ (m.val + 1 : ℝ) < (κ' / 2) * (N : ℝ)
  let B := M.filter fun m : Fin N ↦ (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ)
  have hM_part : M = E ∪ B := by
    ext m; simp only [E, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm; rcases lt_or_ge (m.val + 1 : ℝ) ((κ' / 2) * (N : ℝ)) with h | h
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, h⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hEB_disj : Disjoint E B := Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ not_lt_of_ge h2 h1
  -- Cardinality bounds for `S_L \ I_L` and `I_L \ S_L`.
  have hcard_SL : ((S_L \ I_L).card : ℝ) ≤ 1 + 2 * R * (N : ℝ) / Real.pi := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (s := S_L \ I_L)
      (t := Finset.univ.filter fun m : Fin N ↦
        s_L - R ≤ classicalIncLoc N m ∧ classicalIncLoc N m ≤ s_L + R)
      fun m hm ↦ ?_)).trans ?_
    · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hm
      have hz_le : z m ≤ s_L := hm.1.2
      have hq_gt : s_L < semicircleCell N (m.val + 1) := by
        by_contra hle; push Not at hle; exact hm.2 ⟨Finset.mem_univ _, hle⟩
      have hmL : (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) := by
        by_contra hlt; push Not at hlt
        linarith only [(hleft_edge m hlt).1, hq_gt, hm_e]
      have hmR : (m.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
        by_contra hgt; push Not at hgt
        linarith only [(hright_excl m hgt).2, hz_le]
      have ⟨hd, hw⟩ := hbulk_cell m hmL hmR
      have hγ_mem := classicalIncLoc_mem_cell_Ioo m
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        by linarith only [hq_gt, hw, hγ_mem.1, hΔb],
        by linarith only [hz_le, (abs_le.mp hd).1, hw_pos]⟩
    · have hc := card_classicalIncLoc_mem_Icc_le hN (a := s_L - R) (b := s_L + R)
        (by linarith only [hR_pos])
      rwa [show s_L + R - (s_L - R) = 2 * R by ring] at hc
  have hcard_IL : ((I_L \ S_L).card : ℝ) ≤ 1 + R * (N : ℝ) / Real.pi := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (s := I_L \ S_L)
      (t := Finset.univ.filter fun m : Fin N ↦
        s_L - R ≤ classicalIncLoc N m ∧ classicalIncLoc N m ≤ s_L) fun m hm ↦ ?_)).trans ?_
    · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hm
      have hq_le : semicircleCell N (m.val + 1) ≤ s_L := hm.1.2
      have hz_gt : s_L < z m := by
        by_contra hle; push Not at hle; exact hm.2 ⟨Finset.mem_univ _, hle⟩
      have hmL : (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) := by
        by_contra hlt; push Not at hlt
        linarith only [(hleft_edge m hlt).2, hz_gt, hm_e]
      have hmR : (m.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
        by_contra hgt; push Not at hgt
        have hq0 := (hright_excl m hgt).1
        have hq_le0 := semicircleCell_le_of_le hN (Nat.le_succ m.val) m.isLt
        linarith only [hq0, hq_le0, hq_le]
      have ⟨hd, _⟩ := hbulk_cell m hmL hmR
      have hγ_mem := classicalIncLoc_mem_cell_Ioo m
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        by linarith only [hz_gt, (abs_le.mp hd).2, hw_pos],
        by linarith only [hγ_mem.2, hq_le]⟩
    · have hc := card_classicalIncLoc_mem_Icc_le hN (a := s_L - R) (b := s_L)
        (by linarith only [hR_pos])
      rwa [show s_L - (s_L - R) = R by ring] at hc
  -- Integrability of `ρ / (x - t)` and `ρ / (x - t)²` on `[-2, s_L]`.
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 / (x - t)) * stdSemicircleDensity t)
      volume (-2 : ℝ) s_L := by
    have hc : ContinuousOn (fun t : ℝ ↦ (1 / (x - t)) * stdSemicircleDensity t)
        (Icc (-2 : ℝ) s_L) :=
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ by dsimp; linarith only [ht.2, hxs]).mul
        continuous_stdSemicircleDensity.continuousOn
    exact hc.intervalIntegrable_of_Icc hsL_mem.1.le
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 / (x - t) ^ 2) * stdSemicircleDensity t)
      volume (-2 : ℝ) s_L := by
    have hc : ContinuousOn (fun t : ℝ ↦ (1 / (x - t) ^ 2) * stdSemicircleDensity t)
        (Icc (-2 : ℝ) s_L) :=
      (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxs])).mul
        continuous_stdSemicircleDensity.continuousOn
    exact hc.intervalIntegrable_of_Icc hsL_mem.1.le
  have hB_in : ∀ m ∈ B, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) ∧
      (m.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) ∧
      semicircleCell N (m.val + 1) ≤ s_L ∧ z m ≤ s_L := by
    intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hmM := Finset.mem_inter.mp hmf.1
    have hq_le : semicircleCell N (m.val + 1) ≤ s_L := (Finset.mem_filter.mp hmM.2).2
    have hz_le : z m ≤ s_L := (Finset.mem_filter.mp hmM.1).2
    have hmR : (m.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
      by_contra hgt; push Not at hgt
      linarith only [(hright_excl m hgt).2, hz_le]
    exact ⟨hmf.2, hmR, hq_le, hz_le⟩
  have hsum_edge_width : ∑ m ∈ E, (Δ_b + rigidityTol N τ m +
      (semicircleCell N (m.val + 1) - semicircleCell N m.val)) ≤
      120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4 := by
    have h1 : ∑ m ∈ E, Δ_b ≤ (N : ℝ) * Δ_b := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hΔb.le
      exact_mod_cast (Finset.card_le_univ E).trans (by simp)
    have h2 : ∑ m ∈ E, rigidityTol N τ m ≤ 120 * (N : ℝ) ^ (4 * τ) :=
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦ rigidityTol_nonneg N τ m).trans
        (sum_rigidityTol_le hN τ)
    have h3 := sum_semicircleCell_width_le hN E
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith only [h1, h2, h3]
  -- Algebraic 4-piece splitting identity for any function `f`.
  have hsplit : ∀ f : ℝ → ℝ,
      let F := fun t ↦ f t * stdSemicircleDensity t
      ∑ m ∈ S_L, f (z m) - (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, F t =
        (∑ m ∈ E, (f (z m) - (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t)) +
        (∑ m ∈ B, (f (z m) - (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t)) +
        (∑ m ∈ S_L \ I_L, f (z m)) -
        (∑ m ∈ I_L \ S_L, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) -
        (N : ℝ) * ((∫ t in (-2 : ℝ)..s_L, F t) -
          ∑ m ∈ I_L, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) := by
    intro f F
    have hSL : ∑ m ∈ S_L, f (z m) =
        (∑ m ∈ M, f (z m)) + ∑ m ∈ S_L \ I_L, f (z m) := by
      have hd : Disjoint M (S_L \ I_L) := Finset.disjoint_left.mpr fun m h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      rw [← Finset.sum_union hd, show M ∪ S_L \ I_L = S_L by
        ext m; simp only [M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto]
    have hIL : ∑ m ∈ I_L, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
        (∑ m ∈ M, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) +
        ∑ m ∈ I_L \ S_L, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t := by
      have hd : Disjoint M (I_L \ S_L) := Finset.disjoint_left.mpr fun m h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      rw [← Finset.sum_union hd, show M ∪ I_L \ S_L = I_L by
        ext m; simp only [M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto]
    rw [hSL, hM_part, Finset.sum_union hEB_disj, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hmul : (N : ℝ) * ∑ m ∈ I_L,
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
        ∑ m ∈ I_L, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t := by
      rw [Finset.mul_sum]
    rw [mul_sub, hmul, hIL, hM_part, Finset.sum_union hEB_disj]
    ring
  -- Helper: cell integrability on `m ∈ I_L`.
  have hcell_int1 : ∀ m ∈ I_L, IntervalIntegrable
      (fun t : ℝ ↦ (1 / (x - t)) * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)) := by
    intro m hm
    have hq_le : semicircleCell N (m.val + 1) ≤ s_L := (Finset.mem_filter.mp hm).2
    exact hint1.mono_set (by
      rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt), uIcc_of_le hsL_mem.1.le]
      exact Icc_subset_Icc (semicircleCell_mem_Icc N m.val).1 hq_le)
  have hcell_int2 : ∀ m ∈ I_L, IntervalIntegrable
      (fun t : ℝ ↦ (1 / (x - t) ^ 2) * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)) := by
    intro m hm
    have hq_le : semicircleCell N (m.val + 1) ≤ s_L := (Finset.mem_filter.mp hm).2
    exact hint2.mono_set (by
      rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt), uIcc_of_le hsL_mem.1.le]
      exact Icc_subset_Icc (semicircleCell_mem_Icc N m.val).1 hq_le)
  constructor
  · -- Case `p = 1`: `f(t) = 1 / (x - t)`
    have hrew : (fun t : ℝ ↦ stdSemicircleDensity t / (x - t)) =
        fun t ↦ (1 / (x - t)) * stdSemicircleDensity t := funext fun t ↦ by ring
    rw [hrew, hsplit (fun t ↦ 1 / (x - t))]
    have hE_bnd : |∑ m ∈ E, (1 / (x - z m) - (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t)) * stdSemicircleDensity t)| ≤
        (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ E,
          |1 / (x - z m) - (N : ℝ) *
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              (1 / (x - t)) * stdSemicircleDensity t| ≤
          (Δ_b + rigidityTol N τ m +
            (semicircleCell N (m.val + 1) - semicircleCell N m.val)) /
            (κ' * Real.pi / 16) ^ 2 := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hIL : m ∈ I_L := (Finset.mem_inter.mp hmf.1).2
        have ⟨hq_sep, hz_sep⟩ := hleft_edge m hmf.2
        refine abs_sub_N_mul_integral_cell_le m (hcell_int1 m hIL) fun t ht ↦ ?_
        have hxt : κ' * Real.pi / 16 ≤ x - t := by linarith only [ht.2, hq_sep, hxs, hm_e]
        have hxz : κ' * Real.pi / 16 ≤ x - z m := by linarith only [hz_sep, hxs]
        have hmin : κ' * Real.pi / 16 ≤ min (x - z m) (x - t) := le_min hxz hxt
        have hdist : |z m - t| ≤ Δ_b + rigidityTol N τ m +
            (semicircleCell N (m.val + 1) - semicircleCell N m.val) := by
          have hγ := classicalIncLoc_mem_cell_Ioo m
          have h1 : |z m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m := hz_all m
          have h2 : |classicalIncLoc N m - t| ≤
              semicircleCell N (m.val + 1) - semicircleCell N m.val :=
            abs_le.mpr ⟨by linarith only [hγ.1, ht.2], by linarith only [hγ.2, ht.1]⟩
          calc |z m - t| = |(z m - classicalIncLoc N m) + (classicalIncLoc N m - t)| := by ring_nf
            _ ≤ |z m - classicalIncLoc N m| + |classicalIncLoc N m - t| := abs_add_le _ _
            _ ≤ _ := add_le_add h1 h2
        refine (abs_inv_sub_le (by linarith only [hxz, hm_e])
          (by linarith only [hxt, hm_e])).trans ?_
        calc |z m - t| / (min (x - z m) (x - t)) ^ 2
            ≤ (Δ_b + rigidityTol N τ m +
                (semicircleCell N (m.val + 1) - semicircleCell N m.val)) /
                (min (x - z m) (x - t)) ^ 2 :=
              div_le_div_of_nonneg_right hdist (sq_nonneg _)
          _ ≤ _ := div_le_div_of_nonneg_left
              (by linarith only [hdist, abs_nonneg (z m - t)])
              (sq_pos_of_pos hm_e) (by nlinarith only [hmin, hm_e])
      calc ∑ m ∈ E, |1 / (x - z m) - (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (1 / (x - t)) * stdSemicircleDensity t|
          ≤ ∑ m ∈ E, (Δ_b + rigidityTol N τ m +
              (semicircleCell N (m.val + 1) - semicircleCell N m.val)) /
              (κ' * Real.pi / 16) ^ 2 := Finset.sum_le_sum hterm
        _ = (∑ m ∈ E, (Δ_b + rigidityTol N τ m +
              (semicircleCell N (m.val + 1) - semicircleCell N m.val))) /
              (κ' * Real.pi / 16) ^ 2 := (Finset.sum_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right hsum_edge_width (sq_nonneg _)
    have hB_bnd : |∑ m ∈ B, (1 / (x - z m) - (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t)) * stdSemicircleDensity t)| ≤
        (4 / Real.pi) * (N : ℝ) * R / (x - s_L) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hg_int : IntervalIntegrable (fun t : ℝ ↦ (4 * R / (x - t) ^ 2) *
          stdSemicircleDensity t) volume (-2 : ℝ) s_L := by
        have hmul := hint2.const_mul (4 * R)
        rwa [show (fun t : ℝ ↦ 4 * R * ((1 / (x - t) ^ 2) * stdSemicircleDensity t)) =
            (fun t : ℝ ↦ (4 * R / (x - t) ^ 2) * stdSemicircleDensity t) from
          funext fun t ↦ by ring] at hmul
      have hterm : ∀ m ∈ B,
          |1 / (x - z m) - (N : ℝ) *
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              (1 / (x - t)) * stdSemicircleDensity t| ≤
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (4 * R / (x - t) ^ 2) * stdSemicircleDensity t := by
        intro m hm
        have ⟨hmL, hmR, hq_le, hz_le⟩ := hB_in m hm
        have ⟨hd, hw⟩ := hbulk_cell m hmL hmR
        have hIL : m ∈ I_L := (Finset.mem_inter.mp (Finset.mem_filter.mp hm).1).2
        have hgi := hg_int.mono_set (by
          rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt),
            uIcc_of_le hsL_mem.1.le]
          exact Icc_subset_Icc (semicircleCell_mem_Icc N m.val).1 hq_le)
        refine abs_sub_N_mul_integral_cell_le_integral m (hcell_int1 m hIL) hgi fun t ht ↦ ?_
        have hxt : x - s_L ≤ x - t := by linarith only [ht.2, hq_le]
        have hdist : |z m - t| ≤ R := by
          have hγ := classicalIncLoc_mem_cell_Ioo m
          have h2 : |classicalIncLoc N m - t| ≤ w :=
            (abs_le.mpr ⟨by linarith only [hγ.1, ht.2],
              by linarith only [hγ.2, ht.1]⟩).trans hw
          calc |z m - t| = |(z m - classicalIncLoc N m) + (classicalIncLoc N m - t)| := by ring_nf
            _ ≤ |z m - classicalIncLoc N m| + |classicalIncLoc N m - t| := abs_add_le _ _
            _ ≤ Δ_b + w := add_le_add hd h2
        have hxz_ge : (x - t) / 2 ≤ x - z m := by
          have := (abs_le.mp hdist).2; linarith only [this, hxs_sep, hxt]
        have hmin : (x - t) / 2 ≤ min (x - z m) (x - t) :=
          le_min hxz_ge (by linarith only [hxt, hxs_pos])
        have hxt_pos : 0 < x - t := lt_of_lt_of_le hxs_pos hxt
        refine (abs_inv_sub_le (by linarith only [hxz_ge, hxt_pos])
          (by linarith only [hxt_pos])).trans ?_
        calc |z m - t| / (min (x - z m) (x - t)) ^ 2
            ≤ R / (min (x - z m) (x - t)) ^ 2 :=
              div_le_div_of_nonneg_right hdist (sq_nonneg _)
          _ ≤ R / ((x - t) / 2) ^ 2 :=
              div_le_div_of_nonneg_left hR_pos.le (by positivity)
                (by nlinarith only [hmin, hxt_pos])
          _ = 4 * R / (x - t) ^ 2 := by field_simp [hxt_pos.ne']; ring
      have hsum_cells := sum_integral_cell_le_integral hN B hsL_mem.1.le hg_int
        (fun t ht ↦ mul_nonneg (div_nonneg (by positivity) (sq_nonneg _))
          (stdSemicircleDensity_nonneg t))
        (fun m hm ↦ ⟨(semicircleCell_mem_Icc N m.val).1, (hB_in m hm).2.2.1⟩)
      have hint_bnd : ∫ t in (-2 : ℝ)..s_L,
          (4 * R / (x - t) ^ 2) * stdSemicircleDensity t ≤
          (4 * R / Real.pi) * (1 / (x - s_L)) := by
        have hc2 : ContinuousOn (fun t : ℝ ↦ (4 * R / Real.pi) * (1 / (x - t) ^ 2))
            (Icc (-2 : ℝ) s_L) :=
          continuousOn_const.mul (continuousOn_const.div
            ((continuousOn_const.sub continuousOn_id).pow 2)
            fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxs]))
        calc ∫ t in (-2 : ℝ)..s_L, (4 * R / (x - t) ^ 2) * stdSemicircleDensity t
            ≤ ∫ t in (-2 : ℝ)..s_L, (4 * R / Real.pi) * (1 / (x - t) ^ 2) := by
              refine intervalIntegral.integral_mono_on hsL_mem.1.le hg_int
                (hc2.intervalIntegrable_of_Icc hsL_mem.1.le) fun t _ ↦ ?_
              have hρ := stdSemicircleDensity_le_inv_pi t
              rw [show (4 * R / Real.pi) * (1 / (x - t) ^ 2) =
                (4 * R / (x - t) ^ 2) * Real.pi⁻¹ by ring]
              exact mul_le_mul_of_nonneg_left hρ (by positivity)
          _ = (4 * R / Real.pi) * ∫ t in (-2 : ℝ)..s_L, 1 / (x - t) ^ 2 :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (4 * R / Real.pi) * (1 / (x - s_L)) :=
              mul_le_mul_of_nonneg_left (integral_inv_sub_pow_two_le hsL_mem.1.le hxs)
                (by positivity)
      calc ∑ m ∈ B, |1 / (x - z m) - (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (1 / (x - t)) * stdSemicircleDensity t|
          ≤ ∑ m ∈ B, (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (4 * R / (x - t) ^ 2) * stdSemicircleDensity t := Finset.sum_le_sum hterm
        _ = (N : ℝ) * ∑ m ∈ B,
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (4 * R / (x - t) ^ 2) * stdSemicircleDensity t := (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ) * ∫ t in (-2 : ℝ)..s_L,
              (4 * R / (x - t) ^ 2) * stdSemicircleDensity t :=
            mul_le_mul_of_nonneg_left hsum_cells hN_pos.le
        _ ≤ (N : ℝ) * ((4 * R / Real.pi) * (1 / (x - s_L))) :=
            mul_le_mul_of_nonneg_left hint_bnd hN_pos.le
        _ = (4 / Real.pi) * (N : ℝ) * R / (x - s_L) := by ring
    have hSL_bnd : |∑ m ∈ S_L \ I_L, 1 / (x - z m)| ≤
        (1 + 2 * R * (N : ℝ) / Real.pi) / (x - s_L) := by
      have hnn : ∀ m ∈ S_L \ I_L, 0 ≤ 1 / (x - z m) := fun m hm ↦ by
        have hz_le : z m ≤ s_L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
        exact div_nonneg zero_le_one (by linarith only [hz_le, hxs])
      rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
      calc ∑ m ∈ S_L \ I_L, 1 / (x - z m)
          ≤ ∑ _m ∈ S_L \ I_L, 1 / (x - s_L) := Finset.sum_le_sum fun m hm ↦ by
            have hz_le : z m ≤ s_L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
            exact div_le_div_of_nonneg_left zero_le_one hxs_pos (by linarith only [hz_le])
        _ = ((S_L \ I_L).card : ℝ) / (x - s_L) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 + 2 * R * (N : ℝ) / Real.pi) / (x - s_L) :=
            div_le_div_of_nonneg_right hcard_SL hxs_pos.le
    have hIL_bnd : |∑ m ∈ I_L \ S_L, (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t)) * stdSemicircleDensity t| ≤
        (1 + R * (N : ℝ) / Real.pi) / (x - s_L) := by
      have hnn : ∀ m ∈ I_L \ S_L, 0 ≤ (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (1 / (x - t)) * stdSemicircleDensity t := fun m hm ↦ by
        have hq_le : semicircleCell N (m.val + 1) ≤ s_L :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
        exact mul_nonneg hN_pos.le (intervalIntegral.integral_nonneg
          (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt) fun t ht ↦
            mul_nonneg (div_nonneg zero_le_one (by linarith only [ht.2, hq_le, hxs]))
              (stdSemicircleDensity_nonneg t))
      rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
      calc ∑ m ∈ I_L \ S_L, (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (1 / (x - t)) * stdSemicircleDensity t
          ≤ ∑ _m ∈ I_L \ S_L, 1 / (x - s_L) := Finset.sum_le_sum fun m hm ↦ by
            have hmIL : m ∈ I_L := (Finset.mem_sdiff.mp hm).1
            have hq_le : semicircleCell N (m.val + 1) ≤ s_L := (Finset.mem_filter.mp hmIL).2
            have hi := intervalIntegral.integral_mono_on
              (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt) (hcell_int1 m hmIL)
              ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul (1 / (x - s_L)))
              fun t ht ↦ mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left zero_le_one hxs_pos (by linarith only [ht.2, hq_le]))
                (stdSemicircleDensity_nonneg t)
            rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m] at hi
            calc (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                    (1 / (x - t)) * stdSemicircleDensity t
                ≤ (N : ℝ) * (1 / (x - s_L) * (1 / (N : ℝ))) :=
                  mul_le_mul_of_nonneg_left hi hN_pos.le
              _ = 1 / (x - s_L) := by field_simp [hN_pos.ne']
        _ = ((I_L \ S_L).card : ℝ) / (x - s_L) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 + R * (N : ℝ) / Real.pi) / (x - s_L) :=
            div_le_div_of_nonneg_right hcard_IL hxs_pos.le
    have hrem := integral_split_cells_left hN hsL_mem hint1
      (fun t ht ↦ mul_nonneg (div_nonneg zero_le_one (by linarith only [ht.2, hxs]))
        (stdSemicircleDensity_nonneg t))
      (M := 1 / (x - s_L)) fun t ht ↦ mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one hxs_pos (by linarith only [ht.2]))
        (stdSemicircleDensity_nonneg t)
    have hrem_bnd : |(N : ℝ) * ((∫ t in (-2 : ℝ)..s_L,
          (1 / (x - t)) * stdSemicircleDensity t) -
        ∑ m ∈ I_L, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t)) * stdSemicircleDensity t)| ≤ 1 / (x - s_L) := by
      rw [abs_mul, abs_of_pos hN_pos, abs_of_nonneg hrem.1]
      calc (N : ℝ) * _ ≤ (N : ℝ) * (1 / (x - s_L) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem.2 hN_pos.le
        _ = 1 / (x - s_L) := by field_simp [hN_pos.ne']
    have htri : ∀ a b c d e : ℝ, |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      have h1 := abs_sub (a + b + c - d) e
      have h2 := abs_sub (a + b + c) d
      have h3 := abs_add_le (a + b) c
      have h4 := abs_add_le a b
      linarith only [h1, h2, h3, h4]
    refine (htri _ _ _ _ _).trans ?_
    have hsum3 : (1 + 2 * R * (N : ℝ) / Real.pi) / (x - s_L) +
        (1 + R * (N : ℝ) / Real.pi) / (x - s_L) + 1 / (x - s_L) =
        (3 + 3 * R * (N : ℝ) / Real.pi) / (x - s_L) := by ring
    linarith only [hE_bnd, hB_bnd, hSL_bnd, hIL_bnd, hrem_bnd, hsum3]
  · -- Case `p = 2`: `f(t) = 1 / (x - t) ^ 2`
    have hrew : (fun t : ℝ ↦ stdSemicircleDensity t / (x - t) ^ 2) =
        fun t ↦ (1 / (x - t) ^ 2) * stdSemicircleDensity t := funext fun t ↦ by ring
    rw [hrew, hsplit (fun t ↦ 1 / (x - t) ^ 2)]
    have hE_bnd : |∑ m ∈ E, (1 / (x - z m) ^ 2 - (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t) ^ 2) * stdSemicircleDensity t)| ≤
        2 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ E,
          |1 / (x - z m) ^ 2 - (N : ℝ) *
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              (1 / (x - t) ^ 2) * stdSemicircleDensity t| ≤
          2 * (Δ_b + rigidityTol N τ m +
            (semicircleCell N (m.val + 1) - semicircleCell N m.val)) /
            (κ' * Real.pi / 16) ^ 3 := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hIL : m ∈ I_L := (Finset.mem_inter.mp hmf.1).2
        have ⟨hq_sep, hz_sep⟩ := hleft_edge m hmf.2
        refine abs_sub_N_mul_integral_cell_le m (hcell_int2 m hIL) fun t ht ↦ ?_
        have hxt : κ' * Real.pi / 16 ≤ x - t := by linarith only [ht.2, hq_sep, hxs, hm_e]
        have hxz : κ' * Real.pi / 16 ≤ x - z m := by linarith only [hz_sep, hxs]
        have hmin : κ' * Real.pi / 16 ≤ min (x - z m) (x - t) := le_min hxz hxt
        have hdist : |z m - t| ≤ Δ_b + rigidityTol N τ m +
            (semicircleCell N (m.val + 1) - semicircleCell N m.val) := by
          have hγ := classicalIncLoc_mem_cell_Ioo m
          have h1 : |z m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m := hz_all m
          have h2 : |classicalIncLoc N m - t| ≤
              semicircleCell N (m.val + 1) - semicircleCell N m.val :=
            abs_le.mpr ⟨by linarith only [hγ.1, ht.2], by linarith only [hγ.2, ht.1]⟩
          calc |z m - t| = |(z m - classicalIncLoc N m) + (classicalIncLoc N m - t)| := by ring_nf
            _ ≤ |z m - classicalIncLoc N m| + |classicalIncLoc N m - t| := abs_add_le _ _
            _ ≤ _ := add_le_add h1 h2
        refine (abs_inv_sub_sq_le (by linarith only [hxz, hm_e])
          (by linarith only [hxt, hm_e])).trans ?_
        have hpow3 : (κ' * Real.pi / 16) ^ 3 ≤ (min (x - z m) (x - t)) ^ 3 :=
          pow_le_pow_left₀ hm_e.le hmin 3
        have hmin_nn : 0 ≤ (min (x - z m) (x - t)) ^ 3 :=
          pow_nonneg (hm_e.le.trans hmin) 3
        calc 2 * |z m - t| / (min (x - z m) (x - t)) ^ 3
            ≤ 2 * (Δ_b + rigidityTol N τ m +
                (semicircleCell N (m.val + 1) - semicircleCell N m.val)) /
                (min (x - z m) (x - t)) ^ 3 :=
              div_le_div_of_nonneg_right (by linarith only [hdist]) hmin_nn
          _ ≤ _ := div_le_div_of_nonneg_left
              (by linarith only [hdist, abs_nonneg (z m - t)]) (pow_pos hm_e 3) hpow3
      calc ∑ m ∈ E, |1 / (x - z m) ^ 2 - (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (1 / (x - t) ^ 2) * stdSemicircleDensity t|
          ≤ ∑ m ∈ E, 2 * (Δ_b + rigidityTol N τ m +
              (semicircleCell N (m.val + 1) - semicircleCell N m.val)) /
              (κ' * Real.pi / 16) ^ 3 := Finset.sum_le_sum hterm
        _ = 2 * (∑ m ∈ E, (Δ_b + rigidityTol N τ m +
              (semicircleCell N (m.val + 1) - semicircleCell N m.val))) /
              (κ' * Real.pi / 16) ^ 3 := by
            rw [← Finset.sum_div, Finset.mul_sum]
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hsum_edge_width]) (by positivity)
    have hB_bnd : |∑ m ∈ B, (1 / (x - z m) ^ 2 - (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t) ^ 2) * stdSemicircleDensity t)| ≤
        (8 / Real.pi) * (N : ℝ) * R / (x - s_L) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hg_int : IntervalIntegrable (fun t : ℝ ↦ (16 * R / (x - t) ^ 3) *
          stdSemicircleDensity t) volume (-2 : ℝ) s_L := by
        have hc : ContinuousOn (fun t : ℝ ↦ (16 * R / (x - t) ^ 3) * stdSemicircleDensity t)
            (Icc (-2 : ℝ) s_L) :=
          (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
            fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.2, hxs])).mul
            continuous_stdSemicircleDensity.continuousOn
        exact hc.intervalIntegrable_of_Icc hsL_mem.1.le
      have hterm : ∀ m ∈ B,
          |1 / (x - z m) ^ 2 - (N : ℝ) *
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              (1 / (x - t) ^ 2) * stdSemicircleDensity t| ≤
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (16 * R / (x - t) ^ 3) * stdSemicircleDensity t := by
        intro m hm
        have ⟨hmL, hmR, hq_le, hz_le⟩ := hB_in m hm
        have ⟨hd, hw⟩ := hbulk_cell m hmL hmR
        have hIL : m ∈ I_L := (Finset.mem_inter.mp (Finset.mem_filter.mp hm).1).2
        have hgi := hg_int.mono_set (by
          rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt),
            uIcc_of_le hsL_mem.1.le]
          exact Icc_subset_Icc (semicircleCell_mem_Icc N m.val).1 hq_le)
        refine abs_sub_N_mul_integral_cell_le_integral m (hcell_int2 m hIL) hgi fun t ht ↦ ?_
        have hxt : x - s_L ≤ x - t := by linarith only [ht.2, hq_le]
        have hdist : |z m - t| ≤ R := by
          have hγ := classicalIncLoc_mem_cell_Ioo m
          have h2 : |classicalIncLoc N m - t| ≤ w :=
            (abs_le.mpr ⟨by linarith only [hγ.1, ht.2],
              by linarith only [hγ.2, ht.1]⟩).trans hw
          calc |z m - t| = |(z m - classicalIncLoc N m) + (classicalIncLoc N m - t)| := by ring_nf
            _ ≤ |z m - classicalIncLoc N m| + |classicalIncLoc N m - t| := abs_add_le _ _
            _ ≤ Δ_b + w := add_le_add hd h2
        have hxz_ge : (x - t) / 2 ≤ x - z m := by
          have := (abs_le.mp hdist).2; linarith only [this, hxs_sep, hxt]
        have hmin : (x - t) / 2 ≤ min (x - z m) (x - t) :=
          le_min hxz_ge (by linarith only [hxt, hxs_pos])
        have hxt_pos : 0 < x - t := lt_of_lt_of_le hxs_pos hxt
        refine (abs_inv_sub_sq_le (by linarith only [hxz_ge, hxt_pos])
          (by linarith only [hxt_pos])).trans ?_
        have hpow3 : ((x - t) / 2) ^ 3 ≤ (min (x - z m) (x - t)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hmin 3
        have hmin_nn : 0 ≤ (min (x - z m) (x - t)) ^ 3 :=
          pow_nonneg (le_trans (by positivity) hmin) 3
        calc 2 * |z m - t| / (min (x - z m) (x - t)) ^ 3
            ≤ 2 * R / (min (x - z m) (x - t)) ^ 3 :=
              div_le_div_of_nonneg_right (by linarith only [hdist]) hmin_nn
          _ ≤ 2 * R / ((x - t) / 2) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow3
          _ = 16 * R / (x - t) ^ 3 := by field_simp [hxt_pos.ne']; ring
      have hsum_cells := sum_integral_cell_le_integral hN B hsL_mem.1.le hg_int
        (fun t ht ↦ mul_nonneg (div_nonneg (by positivity)
          (pow_nonneg (by linarith only [ht.2, hxs]) 3)) (stdSemicircleDensity_nonneg t))
        (fun m hm ↦ ⟨(semicircleCell_mem_Icc N m.val).1, (hB_in m hm).2.2.1⟩)
      have hint_bnd : ∫ t in (-2 : ℝ)..s_L,
          (16 * R / (x - t) ^ 3) * stdSemicircleDensity t ≤
          (16 * R / Real.pi) * (1 / (2 * (x - s_L) ^ 2)) := by
        have hc3 : ContinuousOn (fun t : ℝ ↦ (16 * R / Real.pi) * (1 / (x - t) ^ 3))
            (Icc (-2 : ℝ) s_L) :=
          continuousOn_const.mul (continuousOn_const.div
            ((continuousOn_const.sub continuousOn_id).pow 3)
            fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.2, hxs]))
        calc ∫ t in (-2 : ℝ)..s_L, (16 * R / (x - t) ^ 3) * stdSemicircleDensity t
            ≤ ∫ t in (-2 : ℝ)..s_L, (16 * R / Real.pi) * (1 / (x - t) ^ 3) := by
              refine intervalIntegral.integral_mono_on hsL_mem.1.le hg_int
                (hc3.intervalIntegrable_of_Icc hsL_mem.1.le) fun t ht ↦ ?_
              have hρ := stdSemicircleDensity_le_inv_pi t
              rw [show (16 * R / Real.pi) * (1 / (x - t) ^ 3) =
                (16 * R / (x - t) ^ 3) * Real.pi⁻¹ by ring]
              exact mul_le_mul_of_nonneg_left hρ
                (div_nonneg (by positivity) (pow_nonneg (by linarith only [ht.2, hxs]) 3))
          _ = (16 * R / Real.pi) * ∫ t in (-2 : ℝ)..s_L, 1 / (x - t) ^ 3 :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (16 * R / Real.pi) * (1 / (2 * (x - s_L) ^ 2)) :=
              mul_le_mul_of_nonneg_left (integral_inv_sub_pow_three_le hsL_mem.1.le hxs)
                (by positivity)
      calc ∑ m ∈ B, |1 / (x - z m) ^ 2 - (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (1 / (x - t) ^ 2) * stdSemicircleDensity t|
          ≤ ∑ m ∈ B, (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (16 * R / (x - t) ^ 3) * stdSemicircleDensity t := Finset.sum_le_sum hterm
        _ = (N : ℝ) * ∑ m ∈ B,
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (16 * R / (x - t) ^ 3) * stdSemicircleDensity t := (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ) * ∫ t in (-2 : ℝ)..s_L,
              (16 * R / (x - t) ^ 3) * stdSemicircleDensity t :=
            mul_le_mul_of_nonneg_left hsum_cells hN_pos.le
        _ ≤ (N : ℝ) * ((16 * R / Real.pi) * (1 / (2 * (x - s_L) ^ 2))) :=
            mul_le_mul_of_nonneg_left hint_bnd hN_pos.le
        _ = (8 / Real.pi) * (N : ℝ) * R / (x - s_L) ^ 2 := by
            field_simp [Real.pi_pos.ne', hxs_pos.ne']; ring
    have hSL_bnd : |∑ m ∈ S_L \ I_L, 1 / (x - z m) ^ 2| ≤
        (1 + 2 * R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ by positivity)]
      calc ∑ m ∈ S_L \ I_L, 1 / (x - z m) ^ 2
          ≤ ∑ _m ∈ S_L \ I_L, 1 / (x - s_L) ^ 2 := Finset.sum_le_sum fun m hm ↦ by
            have hz_le : z m ≤ s_L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
            exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hxs_pos)
              (by nlinarith only [hz_le, hxs])
        _ = ((S_L \ I_L).card : ℝ) / (x - s_L) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 + 2 * R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 :=
            div_le_div_of_nonneg_right hcard_SL (sq_nonneg _)
    have hIL_bnd : |∑ m ∈ I_L \ S_L, (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t) ^ 2) * stdSemicircleDensity t| ≤
        (1 + R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 := by
      have hnn : ∀ m ∈ I_L \ S_L, 0 ≤ (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (1 / (x - t) ^ 2) * stdSemicircleDensity t := fun m _ ↦
        mul_nonneg hN_pos.le (intervalIntegral.integral_nonneg
          (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt) fun t _ ↦
            mul_nonneg (by positivity) (stdSemicircleDensity_nonneg t))
      rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
      calc ∑ m ∈ I_L \ S_L, (N : ℝ) *
              ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                (1 / (x - t) ^ 2) * stdSemicircleDensity t
          ≤ ∑ _m ∈ I_L \ S_L, 1 / (x - s_L) ^ 2 := Finset.sum_le_sum fun m hm ↦ by
            have hmIL : m ∈ I_L := (Finset.mem_sdiff.mp hm).1
            have hq_le : semicircleCell N (m.val + 1) ≤ s_L := (Finset.mem_filter.mp hmIL).2
            have hi := intervalIntegral.integral_mono_on
              (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt) (hcell_int2 m hmIL)
              ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul
                (1 / (x - s_L) ^ 2))
              fun t ht ↦ mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hxs_pos)
                  (by nlinarith only [ht.2, hq_le, hxs]))
                (stdSemicircleDensity_nonneg t)
            rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m] at hi
            calc (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                    (1 / (x - t) ^ 2) * stdSemicircleDensity t
                ≤ (N : ℝ) * (1 / (x - s_L) ^ 2 * (1 / (N : ℝ))) :=
                  mul_le_mul_of_nonneg_left hi hN_pos.le
              _ = 1 / (x - s_L) ^ 2 := by field_simp [hN_pos.ne']
        _ = ((I_L \ S_L).card : ℝ) / (x - s_L) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 + R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 :=
            div_le_div_of_nonneg_right hcard_IL (sq_nonneg _)
    have hrem := integral_split_cells_left hN hsL_mem hint2
      (fun t _ ↦ mul_nonneg (by positivity) (stdSemicircleDensity_nonneg t))
      (M := 1 / (x - s_L) ^ 2) fun t ht ↦ mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hxs_pos)
          (by nlinarith only [ht.2, hxs]))
        (stdSemicircleDensity_nonneg t)
    have hrem_bnd : |(N : ℝ) * ((∫ t in (-2 : ℝ)..s_L,
          (1 / (x - t) ^ 2) * stdSemicircleDensity t) -
        ∑ m ∈ I_L, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (1 / (x - t) ^ 2) * stdSemicircleDensity t)| ≤ 1 / (x - s_L) ^ 2 := by
      rw [abs_mul, abs_of_pos hN_pos, abs_of_nonneg hrem.1]
      calc (N : ℝ) * _ ≤ (N : ℝ) * (1 / (x - s_L) ^ 2 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem.2 hN_pos.le
        _ = 1 / (x - s_L) ^ 2 := by field_simp [hN_pos.ne']
    have htri : ∀ a b c d e : ℝ, |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      have h1 := abs_sub (a + b + c - d) e
      have h2 := abs_sub (a + b + c) d
      have h3 := abs_add_le (a + b) c
      have h4 := abs_add_le a b
      linarith only [h1, h2, h3, h4]
    refine (htri _ _ _ _ _).trans ?_
    have hsum3 : (1 + 2 * R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 +
        (1 + R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 + 1 / (x - s_L) ^ 2 =
        (3 + 3 * R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 := by ring
    linarith only [hE_bnd, hB_bnd, hSL_bnd, hIL_bnd, hrem_bnd, hsum3]

/-- Right exterior Riemann-sum error bound for `1 / (x - t)` and `1 / (x - t)²` on `[s_R, 2)`,
deduced by reflection `t ↦ -t` and `m ↦ m.rev` from `riemann_ext_left_err`. -/
theorem riemann_ext_right_err {N : ℕ} (hN : 1 ≤ N) {κ' τ Δ_b s_R x : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b)
    (hN_bulk : 16 ≤ κ' * (N : ℝ))
    (hsR_cdf_lo : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_R)
    (hsR_cdf_hi : cdf (semicircleReal 0 1) s_R ≤ 1 - 5 * κ' / 8)
    (hsR_mem : s_R ∈ Ioo (-2 : ℝ) 2) (hxs : x < s_R)
    (z : Fin N → ℝ)
    (hz_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |z m - classicalIncLoc N m| ≤ Δ_b)
    (hz_all : ∀ m : Fin N, |z m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (hxs_sep : 2 * (Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) ≤ s_R - x) :
    let w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
    let R := Δ_b + w
    let S_R := Finset.univ.filter fun m : Fin N ↦ s_R ≤ z m
    |∑ m ∈ S_R, 1 / (x - z m) -
        (N : ℝ) * ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (x - t)| ≤
      ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 +
        (4 / Real.pi) * (N : ℝ) * R / (s_R - x) +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (s_R - x)) ∧
    |∑ m ∈ S_R, 1 / (x - z m) ^ 2 -
        (N : ℝ) * ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (x - t) ^ 2| ≤
      (2 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 3 +
        (8 / Real.pi) * (N : ℝ) * R / (s_R - x) ^ 2 +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (s_R - x) ^ 2) := by
  intro w R S_R
  let z' : Fin N → ℝ := fun m ↦ -z m.rev
  have hcdf_neg := cdf_semicircleReal_zero_one_neg s_R
  have hz'_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
      |z' m - classicalIncLoc N m| ≤ Δ_b := by
    intro m hmL hmR
    have hrev_eq : (m.rev.val : ℝ) + 1 = (N : ℝ) - (m.val : ℝ) := by
      simp only [Fin.val_rev]
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    have h1 : (κ' / 2) * (N : ℝ) ≤ (m.rev.val + 1 : ℝ) := by linarith only [hrev_eq, hmR]
    have h2 : (m.rev.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hrev_eq, hmL]
    have hneg : z' m - classicalIncLoc N m = -(z m.rev - classicalIncLoc N m.rev) := by
      dsimp only [z']; rw [classicalIncLoc_rev_eq_neg]; ring
    rw [hneg, abs_neg]
    exact hz_bulk m.rev h1 h2
  have hz'_all : ∀ m : Fin N, |z' m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m := by
    intro m
    have hneg : z' m - classicalIncLoc N m = -(z m.rev - classicalIncLoc N m.rev) := by
      dsimp only [z']; rw [classicalIncLoc_rev_eq_neg]; ring
    rw [hneg, abs_neg, ← rigidityTol_rev N τ m]
    exact hz_all m.rev
  have hL := riemann_ext_left_err hN hκ' hΔb hN_bulk
    (s_L := -s_R) (x := -x) (by linarith only [hcdf_neg, hsR_cdf_hi])
    (by linarith only [hcdf_neg, hsR_cdf_lo])
    ⟨by linarith only [hsR_mem.2], by linarith only [hsR_mem.1]⟩
    (by linarith only [hxs]) z' hz'_bulk hz'_all hedge_sep
    (by linarith only [hxs_sep])
  have hrev_sum1 : ∑ m ∈ S_R, 1 / (x - z m) =
      -∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ z' m ≤ -s_R), 1 / ((-x) - z' m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ m.rev) (fun m hm ↦ ?_)
      (fun a _ b _ h ↦ Fin.rev_injective h)
      (fun m hm ↦ ⟨m.rev, ?_, Fin.rev_rev m⟩) fun m _ ↦ ?_
    · rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [z']; rw [Fin.rev_rev]; linarith only [hm.2]
    · rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [z'] at hm; linarith only [hm.2]
    · dsimp only [z']; rw [Fin.rev_rev]
      rw [show (-x) - (-z m) = -(x - z m) by ring, div_neg, neg_neg]
  have hrev_sum2 : ∑ m ∈ S_R, 1 / (x - z m) ^ 2 =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ z' m ≤ -s_R), 1 / ((-x) - z' m) ^ 2 := by
    refine Finset.sum_bij (fun m _ ↦ m.rev) (fun m hm ↦ ?_)
      (fun a _ b _ h ↦ Fin.rev_injective h)
      (fun m hm ↦ ⟨m.rev, ?_, Fin.rev_rev m⟩) fun m _ ↦ ?_
    · rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [z']; rw [Fin.rev_rev]; linarith only [hm.2]
    · rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [z'] at hm; linarith only [hm.2]
    · dsimp only [z']; rw [Fin.rev_rev, show (-x) - (-z m) = -(x - z m) by ring, neg_sq]
  have hint_neg1 : ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (x - t) =
      -∫ t in (-2 : ℝ)..(-s_R), stdSemicircleDensity t / ((-x) - t) := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ stdSemicircleDensity t / ((-x) - t)) (a := s_R) (b := 2)
    have h2 : ∫ t in s_R..(2 : ℝ), stdSemicircleDensity (-t) / ((-x) - (-t)) =
        -∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (x - t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [stdSemicircleDensity_neg, show (-x) - (-t) = -(x - t) by ring, div_neg]
    linarith only [h1, h2]
  have hint_neg2 : ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (x - t) ^ 2 =
      ∫ t in (-2 : ℝ)..(-s_R), stdSemicircleDensity t / ((-x) - t) ^ 2 := by
    have h2 : ∫ t in s_R..(2 : ℝ), stdSemicircleDensity (-t) / ((-x) - (-t)) ^ 2 =
        ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (x - t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [stdSemicircleDensity_neg, show (-x) - (-t) = -(x - t) by ring, neg_sq]
    rw [← h2]
    exact intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ stdSemicircleDensity t / ((-x) - t) ^ 2)
  have hsub : (-x) - (-s_R) = s_R - x := by ring
  constructor
  · rw [hrev_sum1, hint_neg1]
    have hneg_eq :
        (-∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ z' m ≤ -s_R), 1 / (-x - z' m)) -
          (N : ℝ) * -∫ t in (-2 : ℝ)..(-s_R), stdSemicircleDensity t / (-x - t) =
        -(∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ z' m ≤ -s_R), 1 / (-x - z' m) -
          (N : ℝ) * ∫ t in (-2 : ℝ)..(-s_R), stdSemicircleDensity t / (-x - t)) := by ring
    rw [hneg_eq, abs_neg]
    simpa only [hsub] using hL.1
  · rw [hrev_sum2, hint_neg2]
    simpa only [hsub] using hL.2

end ProbabilityTheory

