/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.DiscreteOpApprox

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unified Discrete Operator Approximation Bound

Proves linearity of `blockDiscreteOp`, elementary `rpow` comparison inequalities, and the unified
operator error bound `operator_error_bound_of_deriv_bounds` combining:
* `blockDiscreteOp_sub_continuumOp_eq` (exact algebraic split),
* `quadDiff_riemann_err_le` (interior `quadDiff` Riemann sum),
* `riemann_ext_left_err` and `riemann_ext_right_err` (exterior `1/(x-t)` and `1/(x-t)²` sums).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Linearity of `blockDiscreteOp` and `rpow` comparison lemmas -/

/-- Linearity of `blockDiscreteOp` under addition. -/
theorem blockDiscreteOp_add {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ₁ φ₁' φ₁'' φ₂ φ₂' φ₂'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y (fun t ↦ φ₁ t + φ₂ t) (fun t ↦ φ₁' t + φ₂' t)
      (fun t ↦ φ₁'' t + φ₂'' t) u k =
      blockDiscreteOp y φ₁ φ₁' φ₁'' u k + blockDiscreteOp y φ₂ φ₂' φ₂'' u k := by
  simp only [blockDiscreteOp_def]
  have h1 : ∑ j ∈ Finset.univ.erase k,
      (φ₁ (u k) + φ₂ (u k) - (φ₁ (u j) + φ₂ (u j))) / (u k - u j) ^ 2 =
      (∑ j ∈ Finset.univ.erase k, (φ₁ (u k) - φ₁ (u j)) / (u k - u j) ^ 2) +
        ∑ j ∈ Finset.univ.erase k, (φ₂ (u k) - φ₂ (u j)) / (u k - u j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ r : BlockExt N a K, (φ₁ (u k) + φ₂ (u k)) / (u k - y r) ^ 2 =
      (∑ r : BlockExt N a K, φ₁ (u k) / (u k - y r) ^ 2) +
        ∑ r : BlockExt N a K, φ₂ (u k) / (u k - y r) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h1, h2]; ring

/-- Linearity of `blockDiscreteOp` under scalar multiplication. -/
theorem blockDiscreteOp_const_mul {N a K : ℕ} (y : BlockExt N a K → ℝ) (c : ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y (fun t ↦ c * φ t) (fun t ↦ c * φ' t) (fun t ↦ c * φ'' t) u k =
      c * blockDiscreteOp y φ φ' φ'' u k := by
  simp only [blockDiscreteOp_def]
  have h1 : ∑ j ∈ Finset.univ.erase k, (c * φ (u k) - c * φ (u j)) / (u k - u j) ^ 2 =
      c * ∑ j ∈ Finset.univ.erase k, (φ (u k) - φ (u j)) / (u k - u j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ r : BlockExt N a K, (c * φ (u k)) / (u k - y r) ^ 2 =
      c * ∑ r : BlockExt N a K, φ (u k) / (u k - y r) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h1, h2]; ring

/-- Exact value of `blockDiscreteOp` on a constant function `C_0` (`0` approximation error!). -/
theorem blockDiscreteOp_const {N a K : ℕ} (y : BlockExt N a K → ℝ) (C_0 : ℝ)
    (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y (fun _ ↦ C_0) (fun _ ↦ 0) (fun _ ↦ 0) u k =
      (N : ℝ) / 2 * C_0 + ∑ r : BlockExt N a K, C_0 / (u k - y r) ^ 2 := by
  simp [blockDiscreteOp_def]

/-- Power comparison: for `0 < L_0 ≤ d`, `1 / d² ≤ L_0^(-3/4) * d^(-5/4)`. -/
theorem inv_sq_le_rpow_five_fourths {L_0 d : ℝ} (hL0 : 0 < L_0) (hLd : L_0 ≤ d) :
    1 / d ^ 2 ≤ L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ)) := by
  have hd : 0 < d := lt_of_lt_of_le hL0 hLd
  have hpow : d ^ (3 / 4 : ℝ) * d ^ (5 / 4 : ℝ) = d ^ 2 := by
    rw [← Real.rpow_add hd, show (3 / 4 : ℝ) + 5 / 4 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hL : L_0 ^ (3 / 4 : ℝ) ≤ d ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hL0.le hLd (by norm_num)
  have h1 : d ^ (-(5 / 4 : ℝ)) = (d ^ (5 / 4 : ℝ))⁻¹ := Real.rpow_neg hd.le _
  have h2 : L_0 ^ (-(3 / 4 : ℝ)) = (L_0 ^ (3 / 4 : ℝ))⁻¹ := Real.rpow_neg hL0.le _
  rw [h1, h2, ← hpow, one_div, mul_inv]
  have hposL : 0 < L_0 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hposd5 : 0 < d ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hd _
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hposL hL) (inv_nonneg.mpr hposd5.le)

/-- Power comparison on `(0, 4]`: `1 ≤ 8 * d^(-5/4)` and `1 / d ≤ 2 * d^(-5/4)`. -/
theorem rpow_neg_five_fourths_bounds {d : ℝ} (hd : 0 < d) (hd4 : d ≤ 4) :
    1 ≤ 8 * d ^ (-(5 / 4 : ℝ)) ∧ 1 / d ≤ 2 * d ^ (-(5 / 4 : ℝ)) := by
  have h4_14 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have hle : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4h : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hle, h4h]
  have hd_14 : d ^ (1 / 4 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow hd.le hd4 (by norm_num)).trans h4_14
  have hmul1 : d ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) = 1 / d := by
    rw [← Real.rpow_add hd, show (1 / 4 : ℝ) + -(5 / 4 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hmul2 : d * d ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) = 1 := by
    rw [mul_assoc, hmul1]; field_simp [hd.ne']
  have hnn : 0 ≤ d ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hd.le _
  refine ⟨?_, ?_⟩
  · have hprod : d * d ^ (1 / 4 : ℝ) ≤ 8 := by
      have : 0 ≤ d ^ (1 / 4 : ℝ) := Real.rpow_nonneg hd.le _
      nlinarith only [hd, hd4, hd_14, this]
    calc (1 : ℝ) = d * d ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) := hmul2.symm
      _ ≤ 8 * d ^ (-(5 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hprod hnn
  · calc 1 / d = d ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) := hmul1.symm
      _ ≤ 2 * d ^ (-(5 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hd_14 hnn

/-! ### 2. Unified operator error bound -/

/-- Under the margin `κ' ∈ (0, 1/2)`, `1 ≤ N * w` where
`w = (2 π / √(κ' π / 2)) / N`. -/
private lemma one_le_N_mul_w {N : ℕ} (hN : 1 ≤ N) {κ' : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) :
    1 ≤ (N : ℝ) * ((2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsq : Real.sqrt (κ' * Real.pi / 2) ≤ 2 * Real.pi := by
    have h1 : κ' * Real.pi / 2 ≤ 1 := by nlinarith only [hκ'.1, hκ'.2, hpi4]
    have h2 : Real.sqrt (κ' * Real.pi / 2) ≤ 1 := by
      calc Real.sqrt (κ' * Real.pi / 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    linarith only [h2, hpi3]
  have hκ'_pos : 0 < κ' := hκ'.1
  have hsq_pos : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_div_cancel₀ _ hN_pos.ne', one_le_div hsq_pos]
  exact hsq

/-- Unified error bound combining `blockDiscreteOp_sub_continuumOp_eq`, `quadDiff_riemann_err_le`,
`riemann_ext_left_err`, and `riemann_ext_right_err` for any `C³` profile `(φ, φ', φ'', φ''')`
on `[s_L, s_R] ⊂ (p_L, p_R)`. -/
theorem operator_error_bound_of_deriv_bounds {N a K : ℕ} (h : a + K ≤ N) (hN : 1 ≤ N)
    {κ' τ Δ_b p_L p_R s_L s_R L_0 M₀ M₁ M₂ M₃ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b) (hN_bulk : 16 ≤ κ' * (N : ℝ))
    (hL0 : 0 < L_0) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hpL : p_L + L_0 ≤ s_L) (hpR : s_R + L_0 ≤ p_R)
    (hpL2 : -2 < p_L) (hpR2 : p_R < 2)
    (hsL_cdf : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_L)
    (hsR_cdf : cdf (semicircleReal 0 1) s_R ≤ 1 - 5 * κ' / 8)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) (k : Fin K)
    (hu_in : ∀ j : Fin K, s_L < u j ∧ u j < s_R)
    (hu_ne : ∀ j : Fin K, j ≠ k → u j ≠ u k)
    (hy_ne : ∀ r : BlockExt N a K, y r ≠ u k)
    (hz_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
      |blockMerge h u y m - classicalIncLoc N m| ≤ Δ_b)
    (hz_all : ∀ m : Fin N, |blockMerge h u y m - classicalIncLoc N m| ≤
      Δ_b + rigidityTol N τ m)
    (hx_margin : min (u k - p_L) (p_R - u k) / 4 ≤ min (u k - s_L) (s_R - u k))
    (hRL : Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) ≤ L_0 / 16)
    (hRD : Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) ≤
      min (u k - p_L) (p_R - u k) / 16)
    {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc s_L s_R, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc s_L s_R, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ∀ t ∈ Icc s_L s_R, HasDerivAt φ'' (φ''' t) t)
    (hbd0 : ∀ t ∈ Icc s_L s_R, |φ t| ≤ M₀)
    (hbd1 : ∀ t ∈ Icc s_L s_R, |φ' t| ≤ M₁ / min (t - p_L) (p_R - t))
    (hbd2 : ∀ t ∈ Icc s_L s_R, |φ'' t| ≤ M₂ / min (t - p_L) (p_R - t) ^ 2)
    (hbd3 : ∀ t ∈ Icc s_L s_R, |φ''' t| ≤ M₃ / min (t - p_L) (p_R - t) ^ 3) :
    let x := u k
    let w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
    let R := Δ_b + w
    let D := min (x - p_L) (p_R - x)
    let E_edge := 120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4
    let m_e := κ' * Real.pi / 16
    let E_in := Finset.univ.filter fun r : BlockExt N a K ↦ s_L < y r ∧ y r < s_R
    |blockDiscreteOp y φ φ' φ'' u k - (N : ℝ) * continuumOp s_L s_R φ φ' x -
        ∑ r ∈ E_in, φ (y r) / (x - y r) ^ 2| ≤
      (N : ℝ) * R * (3776 * M₀ + (480 + 64 * max 0 (Real.log (4 / L_0))) * M₁ +
          3 * M₂ + M₃) / D ^ 2 +
        4 * E_edge / m_e ^ 3 * M₀ + 2 * E_edge / m_e ^ 2 * (M₁ / D) := by
  intro x w R D E_edge m_e E_in
  set z := blockMerge h u y
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hκ'_pos : 0 < κ' := hκ'.1
  have hme_pos : 0 < m_e := by dsimp only [m_e]; positivity
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hw_pos : 0 < w := by
    have : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [w]; positivity
  have hR_pos : 0 < R := add_pos hΔb hw_pos
  have hNR_ge1 : 1 ≤ (N : ℝ) * R := by
    have h1 := one_le_N_mul_w hN hκ'
    have h2 : w ≤ R := by dsimp only [R]; linarith only [hΔb]
    calc (1 : ℝ) ≤ (N : ℝ) * w := h1
      _ ≤ (N : ℝ) * R := mul_le_mul_of_nonneg_left h2 hN_pos.le
  have hxL_s : s_L < x := (hu_in k).1
  have hxR_s : x < s_R := (hu_in k).2
  have hLR : s_L < s_R := lt_trans hxL_s hxR_s
  have hsL_mem : s_L ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith only [hpL2, hpL, hL0], by linarith only [hLR, hpR, hL0, hpR2]⟩
  have hsR_mem : s_R ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith only [hsL_mem.1, hLR], by linarith only [hpR, hL0, hpR2]⟩
  have hsL_hi : cdf (semicircleReal 0 1) s_L ≤ 1 - 5 * κ' / 8 :=
    ((cdf (semicircleReal 0 1)).mono hLR.le).trans hsR_cdf
  have hsR_lo : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_R :=
    hsL_cdf.trans ((cdf (semicircleReal 0 1)).mono hLR.le)
  have hxL_p : p_L < x := by linarith only [hpL, hL0, hxL_s]
  have hxR_p : x < p_R := by linarith only [hpR, hL0, hxR_s]
  have hD_pos : 0 < D := lt_min (sub_pos.mpr hxL_p) (sub_pos.mpr hxR_p)
  have hD_L : D / 4 ≤ x - s_L := hx_margin.trans (min_le_left _ _)
  have hD_R : D / 4 ≤ s_R - x := hx_margin.trans (min_le_right _ _)
  have hspan_L : x - p_L ≤ 4 := by linarith only [hpL2, hxR_p, hpR2]
  have hspan_R : p_R - x ≤ 4 := by linarith only [hpL2, hxL_p, hpR2]
  -- Bulk membership of cells touching `[s_L, s_R]`.
  have hnot_bulk_sep : ∀ m : Fin N,
      ¬((κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) ∧
        (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) →
      (semicircleCell N (m.val + 1) ≤ s_L - κ' * Real.pi / 16 ∧
        z m ≤ s_L - κ' * Real.pi / 32) ∨
      (s_R + κ' * Real.pi / 16 ≤ semicircleCell N m.val ∧
        s_R + κ' * Real.pi / 32 ≤ z m) := by
    intro m hm
    have hlt_or : (m.val + 1 : ℝ) < (κ' / 2) * (N : ℝ) ∨
        (1 - κ' / 2) * (N : ℝ) < (m.val : ℝ) := by
      by_contra hnot; push Not at hnot; exact hm hnot
    have htol : rigidityTol N τ m ≤ 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) :=
      rigidityTol_le_global hN τ m
    have hcls_mem := classicalIncLoc_mem_cell_Ioo m
    have hzm_all := hz_all m
    rcases hlt_or with hL | hR
    · left
      have hcdf_q : cdf (semicircleReal 0 1) (semicircleCell N (m.val + 1)) =
          ((m.val + 1 : ℝ) / (N : ℝ)) := by
        rw [cdf_semicircleCell hN (Nat.le_of_lt_succ (Nat.lt_succ_of_le m.isLt))]
        push_cast; rfl
      have hq_le_sL : semicircleCell N (m.val + 1) ≤ s_L := by
        by_contra hgt; push Not at hgt
        have := (cdf (semicircleReal 0 1)).mono hgt.le
        rw [hcdf_q] at this
        have hlt1 : (m.val + 1 : ℝ) / (N : ℝ) < κ' / 2 := (div_lt_iff₀ hN_pos).mpr hL
        linarith only [hsL_cdf, this, hlt1, hκ'_pos]
      have hdiff := cdf_semicircle_sub_le hq_le_sL
      rw [hcdf_q] at hdiff
      have hlt1 : (m.val + 1 : ℝ) / (N : ℝ) < κ' / 2 := (div_lt_iff₀ hN_pos).mpr hL
      have hgap : κ' / 8 ≤ Real.pi⁻¹ * (s_L - semicircleCell N (m.val + 1)) := by
        linarith only [hsL_cdf, hlt1, hdiff]
      have hsep_q : semicircleCell N (m.val + 1) ≤ s_L - κ' * Real.pi / 16 := by
        have := mul_le_mul_of_nonneg_left hgap Real.pi_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
        have hpk : 0 < κ' * Real.pi := by positivity
        linarith only [this, hpk]
      refine ⟨hsep_q, ?_⟩
      linarith only [(abs_le.mp hzm_all).2, hcls_mem.2, hsep_q, htol, hedge_sep]
    · right
      have hcdf_q : cdf (semicircleReal 0 1) (semicircleCell N m.val) =
          (m.val : ℝ) / (N : ℝ) :=
        cdf_semicircleCell hN m.isLt.le
      have hsR_le_q : s_R ≤ semicircleCell N m.val := by
        by_contra hlt; push Not at hlt
        have := (cdf (semicircleReal 0 1)).mono hlt.le
        rw [hcdf_q] at this
        have hgt1 : 1 - κ' / 2 < (m.val : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hR
        linarith only [hsR_cdf, this, hgt1, hκ'_pos]
      have hdiff := cdf_semicircle_sub_le hsR_le_q
      rw [hcdf_q] at hdiff
      have hgt1 : 1 - κ' / 2 < (m.val : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hR
      have hgap : κ' / 8 ≤ Real.pi⁻¹ * (semicircleCell N m.val - s_R) := by
        linarith only [hsR_cdf, hgt1, hdiff]
      have hsep_q : s_R + κ' * Real.pi / 16 ≤ semicircleCell N m.val := by
        have := mul_le_mul_of_nonneg_left hgap Real.pi_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
        have hpk : 0 < κ' * Real.pi := by positivity
        linarith only [this, hpk]
      refine ⟨hsep_q, ?_⟩
      linarith only [(abs_le.mp hzm_all).1, hcls_mem.1, hsep_q, htol, hedge_sep]
  have hbulk_w : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
      semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ w := by
    intro m hmL hmR
    have hm_lo : (κ' / 4) * (N : ℝ) ≤ (m.val : ℝ) := by linarith only [hmL, hN_bulk]
    have hm_hi : (m.val : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := by
      nlinarith only [hmR, hκ'_pos, hN_pos]
    have hm1_lo : (κ' / 4) * (N : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; nlinarith only [hmL, hκ'_pos, hN_pos]
    have hm1_hi : ((m.val + 1 : ℕ) : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith only [hmR, hN_bulk]
    have hL := (semicircleCell_mem_Icc_of_bulk hN m.isLt.le hm_lo hm_hi).1
    have hR := (semicircleCell_mem_Icc_of_bulk hN m.isLt hm1_lo hm1_hi).2
    have hcm := semicircleCell_width_le_of_margin m (c := κ' / 4 * Real.pi)
      (by positivity) hL hR
    have heq : 2 * (κ' / 4 * Real.pi) = κ' * Real.pi / 2 := by ring
    rwa [heq] at hcm
  have hcell_of_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) ∧
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
      (∀ t ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)), |z m - t| ≤ R) ∧
        semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ R := fun m ⟨h1, h2⟩ ↦ by
    have hw_m : semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ w := hbulk_w m h1 h2
    have hcls := classicalIncLoc_mem_cell_Ioo m
    have hz_m := hz_bulk m h1 h2
    refine ⟨fun t ht ↦ ?_, by dsimp only [R]; linarith only [hw_m, hΔb]⟩
    have htri := abs_sub_le (z m) (classicalIncLoc N m) t
    have hct : |classicalIncLoc N m - t| ≤ w := abs_le.mpr
      ⟨by linarith only [hcls.1, ht.2, hw_m], by linarith only [hcls.2, ht.1, hw_m]⟩
    dsimp only [R]; linarith only [htri, hz_m, hct]
  have hpk_pos : 0 < κ' * Real.pi := by positivity
  have hcell_bulk : ∀ m : Fin N,
      (s_L < z m ∧ z m < s_R) ∨
        (s_L < semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ s_R) →
      (∀ t ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)), |z m - t| ≤ R) ∧
        semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ R := by
    intro m hm
    refine hcell_of_bulk m ?_
    by_contra hnb
    rcases hnot_bulk_sep m hnb with ⟨hq, hz⟩ | ⟨hq, hz⟩
    · rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith only [h1, hz, hpk_pos]
      · have hqle := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        linarith only [h1, hq, hqle, hpk_pos]
    · rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩
      · linarith only [h2, hz, hpk_pos]
      · have hqle := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        linarith only [h2, hq, hqle, hpk_pos]
  have hw_edge : ∀ m : Fin N,
      (semicircleCell N m.val ≤ s_L ∧ s_L < semicircleCell N (m.val + 1)) ∨
        (semicircleCell N m.val ≤ s_R ∧ s_R < semicircleCell N (m.val + 1)) →
      semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ R := by
    intro m hm
    refine (hcell_of_bulk m ?_).2
    by_contra hnb
    rcases hnot_bulk_sep m hnb with ⟨hq, _⟩ | ⟨hq, _⟩
    · rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩
      · linarith only [h2, hq, hpk_pos]
      · linarith only [h2, hq, hLR, hpk_pos]
    · rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith only [h1, hq, hLR, hpk_pos]
      · linarith only [h1, hq, hpk_pos]
  -- Exact decomposition + interior `quadDiff` bound + exterior `SemicircleRiemann` bounds.
  have hdecomp := blockDiscreteOp_sub_continuumOp_eq h hsL_mem.1.le hsR_mem.2.le y u k
    hu_in hu_ne hy_ne φ φ' φ''
  have hq_err := quadDiff_riemann_err_le hN hL0 hR_pos hM0 hM1 hM2 hM3 hpL hpR
    hspan_L hspan_R hx_margin hsL_mem.1 hsR_mem.2 hRL hRD z (blockIdx h k)
    (blockMerge_blockIdx h u y k) hcell_bulk hw_edge hφ hφ' hφ'' hbd0 hbd1 hbd2 hbd3
  have hxsL_sep : 2 * R ≤ x - s_L := by
    have hRD' : R ≤ D / 16 := hRD
    linarith only [hD_L, hRD', hD_pos]
  have hxsR_sep : 2 * R ≤ s_R - x := by
    have hRD' : R ≤ D / 16 := hRD
    linarith only [hD_R, hRD', hD_pos]
  have hextL := riemann_ext_left_err hN hκ' hΔb hN_bulk hsL_cdf hsL_hi hsL_mem hxL_s z
    hz_bulk hz_all hedge_sep hxsL_sep
  have hextR := riemann_ext_right_err hN hκ' hΔb hN_bulk hsR_lo hsR_cdf hsR_mem hxR_s z
    hz_bulk hz_all hedge_sep hxsR_sep
  -- Bound each of the four pieces in `hdecomp`.
  set S_in := Finset.univ.filter fun m : Fin N ↦ s_L < z m ∧ z m < s_R
  set S_L := Finset.univ.filter fun m : Fin N ↦ z m ≤ s_L
  set S_R := Finset.univ.filter fun m : Fin N ↦ s_R ≤ z m
  set errQ := (∑ m ∈ S_in.erase (blockIdx h k), quadDiff φ φ' φ'' x (z m)) -
    (N : ℝ) * ∫ t in s_L..s_R, quadDiff φ φ' φ'' x t * stdSemicircleDensity t
  set err2L := (∑ m ∈ S_L, 1 / (x - z m) ^ 2) -
    (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t) ^ 2
  set err2R := (∑ m ∈ S_R, 1 / (x - z m) ^ 2) -
    (N : ℝ) * ∫ t in s_R..2, stdSemicircleDensity t / (x - t) ^ 2
  set err1L := (∑ m ∈ S_L, 1 / (x - z m)) -
    (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t)
  set err1R := (∑ m ∈ S_R, 1 / (x - z m)) -
    (N : ℝ) * ∫ t in s_R..2, stdSemicircleDensity t / (x - t)
  have hdiff : blockDiscreteOp y φ φ' φ'' u k - (N : ℝ) * continuumOp s_L s_R φ φ' x -
      ∑ r ∈ E_in, φ (y r) / (x - y r) ^ 2 =
      errQ + φ x * (err2L + err2R) - φ' x * (err1L + err1R) - φ'' x := by
    dsimp only [errQ, err2L, err2R, err1L, err1R]
    linarith only [hdecomp]
  have htri : |errQ + φ x * (err2L + err2R) - φ' x * (err1L + err1R) - φ'' x| ≤
      |errQ| + |φ x| * (|err2L| + |err2R|) + |φ' x| * (|err1L| + |err1R|) + |φ'' x| := by
    have t1 := abs_sub (errQ + φ x * (err2L + err2R) - φ' x * (err1L + err1R)) (φ'' x)
    have t2 := abs_sub (errQ + φ x * (err2L + err2R)) (φ' x * (err1L + err1R))
    have t3 := abs_add_le errQ (φ x * (err2L + err2R))
    have t4 : |φ x * (err2L + err2R)| ≤ |φ x| * (|err2L| + |err2R|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    have t5 : |φ' x * (err1L + err1R)| ≤ |φ' x| * (|err1L| + |err1R|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    linarith only [t1, t2, t3, t4, t5]
  -- Simplify `|errQ|`.
  set Llog := max 0 (Real.log (4 / L_0))
  have hLlog_nn : 0 ≤ Llog := le_max_left _ _
  have hpi_inv : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; exact hpi1
  have hQ_le : |errQ| ≤
      (N : ℝ) * R * (3328 * M₀ + (400 + 64 * Llog) * M₁ + 2 * M₂ + M₃) / D ^ 2 := by
    have hnr_pi : (N : ℝ) * R / Real.pi ≤ (N : ℝ) * R := by
      rw [div_eq_mul_inv]
      calc (N : ℝ) * R * Real.pi⁻¹ ≤ (N : ℝ) * R * 1 :=
            mul_le_mul_of_nonneg_left (by rwa [← one_div]) (by positivity)
        _ = (N : ℝ) * R := mul_one _
    have hnum_nn : 0 ≤ (3072 * M₀ + (384 + 64 * Llog) * M₁ + M₃) / D ^ 2 := by positivity
    have h1 : ((N : ℝ) * R / Real.pi) *
        ((3072 * M₀ + (384 + 64 * Llog) * M₁ + M₃) / D ^ 2) ≤
        ((N : ℝ) * R) * ((3072 * M₀ + (384 + 64 * Llog) * M₁ + M₃) / D ^ 2) :=
      mul_le_mul_of_nonneg_right hnr_pi hnum_nn
    have h2 : (256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2 ≤
        (N : ℝ) * R * ((256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2) := by
      have hnn : 0 ≤ (256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2 := by positivity
      calc (256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2
          = 1 * ((256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2) := (one_mul _).symm
        _ ≤ (N : ℝ) * R * ((256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2) :=
            mul_le_mul_of_nonneg_right hNR_ge1 hnn
    have hsum : ((N : ℝ) * R) * ((3072 * M₀ + (384 + 64 * Llog) * M₁ + M₃) / D ^ 2) +
        (N : ℝ) * R * ((256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2) =
        (N : ℝ) * R * (3328 * M₀ + (400 + 64 * Llog) * M₁ + 2 * M₂ + M₃) / D ^ 2 := by
      ring
    linarith only [hq_err, h1, h2, hsum]
  -- Bound `|err2L| + |err2R|` and `|err1L| + |err1R|`.
  have h14 : (8 / Real.pi) * (N : ℝ) * R + (3 + 3 * R * (N : ℝ) / Real.pi) ≤
      14 * (N : ℝ) * R := by
    have h8 : (8 / Real.pi) * (N : ℝ) * R ≤ 8 * (N : ℝ) * R := by
      rw [show (8 / Real.pi) * (N : ℝ) * R = (1 / Real.pi) * (8 * (N : ℝ) * R) by ring]
      calc (1 / Real.pi) * (8 * (N : ℝ) * R) ≤ 1 * (8 * (N : ℝ) * R) :=
            mul_le_mul_of_nonneg_right hpi_inv (by positivity)
        _ = 8 * (N : ℝ) * R := one_mul _
    have h3 : 3 * R * (N : ℝ) / Real.pi ≤ 3 * (N : ℝ) * R := by
      rw [show 3 * R * (N : ℝ) / Real.pi = (1 / Real.pi) * (3 * (N : ℝ) * R) by ring]
      calc (1 / Real.pi) * (3 * (N : ℝ) * R) ≤ 1 * (3 * (N : ℝ) * R) :=
            mul_le_mul_of_nonneg_right hpi_inv (by positivity)
        _ = 3 * (N : ℝ) * R := one_mul _
    linarith only [h8, h3, hNR_ge1]
  have h10 : (4 / Real.pi) * (N : ℝ) * R + (3 + 3 * R * (N : ℝ) / Real.pi) ≤
      10 * (N : ℝ) * R := by
    have h4 : (4 / Real.pi) * (N : ℝ) * R ≤ 4 * (N : ℝ) * R := by
      rw [show (4 / Real.pi) * (N : ℝ) * R = (1 / Real.pi) * (4 * (N : ℝ) * R) by ring]
      calc (1 / Real.pi) * (4 * (N : ℝ) * R) ≤ 1 * (4 * (N : ℝ) * R) :=
            mul_le_mul_of_nonneg_right hpi_inv (by positivity)
        _ = 4 * (N : ℝ) * R := one_mul _
    have h3 : 3 * R * (N : ℝ) / Real.pi ≤ 3 * (N : ℝ) * R := by
      rw [show 3 * R * (N : ℝ) / Real.pi = (1 / Real.pi) * (3 * (N : ℝ) * R) by ring]
      calc (1 / Real.pi) * (3 * (N : ℝ) * R) ≤ 1 * (3 * (N : ℝ) * R) :=
            mul_le_mul_of_nonneg_right hpi_inv (by positivity)
        _ = 3 * (N : ℝ) * R := one_mul _
    linarith only [h4, h3, hNR_ge1]
  have hinvL1 : 1 / (x - s_L) ≤ 4 / D := by
    calc 1 / (x - s_L) ≤ 1 / (D / 4) := div_le_div_of_nonneg_left zero_le_one (by positivity) hD_L
      _ = 4 / D := by ring
  have hinvR1 : 1 / (s_R - x) ≤ 4 / D := by
    calc 1 / (s_R - x) ≤ 1 / (D / 4) := div_le_div_of_nonneg_left zero_le_one (by positivity) hD_R
      _ = 4 / D := by ring
  have hinvL2 : 1 / (x - s_L) ^ 2 ≤ 16 / D ^ 2 := by
    have hsq : (D / 4) ^ 2 ≤ (x - s_L) ^ 2 := pow_le_pow_left₀ (by positivity) hD_L 2
    calc 1 / (x - s_L) ^ 2 ≤ 1 / (D / 4) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      _ = 16 / D ^ 2 := by ring
  have hinvR2 : 1 / (s_R - x) ^ 2 ≤ 16 / D ^ 2 := by
    have hsq : (D / 4) ^ 2 ≤ (s_R - x) ^ 2 := pow_le_pow_left₀ (by positivity) hD_R 2
    calc 1 / (s_R - x) ^ 2 ≤ 1 / (D / 4) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      _ = 16 / D ^ 2 := by ring
  have h2L : |err2L| ≤ 2 * E_edge / m_e ^ 3 + 224 * (N : ℝ) * R / D ^ 2 := by
    have hsum : (8 / Real.pi) * (N : ℝ) * R / (x - s_L) ^ 2 +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (x - s_L) ^ 2 ≤ 224 * (N : ℝ) * R / D ^ 2 := by
      rw [← add_div, div_eq_mul_inv]
      have hi : ((x - s_L) ^ 2)⁻¹ ≤ 16 / D ^ 2 := by simpa only [one_div] using hinvL2
      calc _ ≤ (14 * (N : ℝ) * R) * (16 / D ^ 2) :=
            mul_le_mul h14 hi (by positivity) (by positivity)
        _ = 224 * (N : ℝ) * R / D ^ 2 := by ring
    linarith only [hextL.2, hsum]
  have h2R : |err2R| ≤ 2 * E_edge / m_e ^ 3 + 224 * (N : ℝ) * R / D ^ 2 := by
    have hsum : (8 / Real.pi) * (N : ℝ) * R / (s_R - x) ^ 2 +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (s_R - x) ^ 2 ≤ 224 * (N : ℝ) * R / D ^ 2 := by
      rw [← add_div, div_eq_mul_inv]
      have hi : ((s_R - x) ^ 2)⁻¹ ≤ 16 / D ^ 2 := by simpa only [one_div] using hinvR2
      calc _ ≤ (14 * (N : ℝ) * R) * (16 / D ^ 2) :=
            mul_le_mul h14 hi (by positivity) (by positivity)
        _ = 224 * (N : ℝ) * R / D ^ 2 := by ring
    linarith only [hextR.2, hsum]
  have h1L : |err1L| ≤ E_edge / m_e ^ 2 + 40 * (N : ℝ) * R / D := by
    have hsum : (4 / Real.pi) * (N : ℝ) * R / (x - s_L) +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (x - s_L) ≤ 40 * (N : ℝ) * R / D := by
      rw [← add_div, div_eq_mul_inv]
      have hi : (x - s_L)⁻¹ ≤ 4 / D := by simpa only [one_div] using hinvL1
      calc _ ≤ (10 * (N : ℝ) * R) * (4 / D) :=
            mul_le_mul h10 hi (by positivity) (by positivity)
        _ = 40 * (N : ℝ) * R / D := by ring
    linarith only [hextL.1, hsum]
  have h1R : |err1R| ≤ E_edge / m_e ^ 2 + 40 * (N : ℝ) * R / D := by
    have hsum : (4 / Real.pi) * (N : ℝ) * R / (s_R - x) +
        (3 + 3 * R * (N : ℝ) / Real.pi) / (s_R - x) ≤ 40 * (N : ℝ) * R / D := by
      rw [← add_div, div_eq_mul_inv]
      have hi : (s_R - x)⁻¹ ≤ 4 / D := by simpa only [one_div] using hinvR1
      calc _ ≤ (10 * (N : ℝ) * R) * (4 / D) :=
            mul_le_mul h10 hi (by positivity) (by positivity)
        _ = 40 * (N : ℝ) * R / D := by ring
    linarith only [hextR.1, hsum]
  have hx_in : x ∈ Icc s_L s_R := ⟨hxL_s.le, hxR_s.le⟩
  have hE_nn : 0 ≤ E_edge := by dsimp only [E_edge]; positivity
  have hφ2_le : |φ'' x| ≤ (N : ℝ) * R * M₂ / D ^ 2 := by
    calc |φ'' x| ≤ M₂ / D ^ 2 := hbd2 x hx_in
      _ = 1 * (M₂ / D ^ 2) := (one_mul _).symm
      _ ≤ (N : ℝ) * R * (M₂ / D ^ 2) := mul_le_mul_of_nonneg_right hNR_ge1 (by positivity)
      _ = (N : ℝ) * R * M₂ / D ^ 2 := by ring
  have hterm0 : |φ x| * (|err2L| + |err2R|) ≤
      M₀ * (4 * E_edge / m_e ^ 3 + 448 * (N : ℝ) * R / D ^ 2) :=
    mul_le_mul (hbd0 x hx_in)
      (by linarith only [h2L, h2R,
        show (2 * E_edge / m_e ^ 3 + 224 * (N : ℝ) * R / D ^ 2) +
          (2 * E_edge / m_e ^ 3 + 224 * (N : ℝ) * R / D ^ 2) =
          4 * E_edge / m_e ^ 3 + 448 * (N : ℝ) * R / D ^ 2 by ring])
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) hM0
  have hterm1 : |φ' x| * (|err1L| + |err1R|) ≤
      (M₁ / D) * (2 * E_edge / m_e ^ 2 + 80 * (N : ℝ) * R / D) :=
    mul_le_mul (hbd1 x hx_in)
      (by linarith only [h1L, h1R,
        show (E_edge / m_e ^ 2 + 40 * (N : ℝ) * R / D) +
          (E_edge / m_e ^ 2 + 40 * (N : ℝ) * R / D) =
          2 * E_edge / m_e ^ 2 + 80 * (N : ℝ) * R / D by ring])
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  rw [hdiff]
  have halg : (N : ℝ) * R * (3328 * M₀ + (400 + 64 * Llog) * M₁ + 2 * M₂ + M₃) / D ^ 2 +
      M₀ * (4 * E_edge / m_e ^ 3 + 448 * (N : ℝ) * R / D ^ 2) +
      (M₁ / D) * (2 * E_edge / m_e ^ 2 + 80 * (N : ℝ) * R / D) +
      (N : ℝ) * R * M₂ / D ^ 2 =
      (N : ℝ) * R * (3776 * M₀ + (480 + 64 * Llog) * M₁ + 3 * M₂ + M₃) / D ^ 2 +
        4 * E_edge / m_e ^ 3 * M₀ + 2 * E_edge / m_e ^ 2 * (M₁ / D) := by ring
  linarith only [htri, hQ_le, hterm0, hterm1, hφ2_le, halg]

end ProbabilityTheory
