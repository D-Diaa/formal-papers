module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyMatrix

/-!
# Disjoint and Nested Schur-Test Estimates for the Lipschitz Cauchy Operator

This module proves the two finite Schur-test bounds on the dyadic Haar matrix of
`Complex.lipschitzCauchyOp`:

1. `Complex.sum_disjoint_haarMatrix_le`: uniform scale-independent bound for any subset of
   disjoint dyadic pairs `(I, J)` with `I.1 ≤ J.1`.
2. `Complex.sum_nested_rem_haarMatrix_le`: uniform scale-independent bound for the exterior and
   sibling remainder `Complex.haarMatrixNestedRem` on strictly nested pairs $I \subsetneq J$.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Disjoint Haar matrix entry bounds and scale-by-scale row/column sums -/

private lemma norm_haarMatrix_le_of_disj {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {I J : ℤ × ℤ} (hdisj : dyadicDisjLe I J) :
    ‖haarMatrix φ ε I J‖ ≤
      (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * (Real.sqrt ((2 : ℝ) ^ (J.1 - I.1).toNat))⁻¹ := by
  set d : ℕ := (J.1 - I.1).toNat
  have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
  have h2J : (0 : ℝ) < (2 : ℝ) ^ J.1 := zpow_pos two_pos J.1
  have hsr : (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ * Real.sqrt ((2 : ℝ) ^ I.1) =
      (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
    rw [zpow_eq_pow_mul_zpow hdisj.1, Real.sqrt_mul (by positivity), mul_inv, mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr h2I).ne', mul_one]
  have hlint_le : ∫⁻ x in Set.Icc ((J.2 : ℝ) * (2 : ℝ) ^ J.1) (((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1),
      ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * Real.sqrt ((2 : ℝ) ^ I.1)) := by
    have hcd : (J.2 : ℝ) * (2 : ℝ) ^ J.1 ≤ ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 := by linarith
    rcases hdisj.2 with hright | hleft
    · have hbc : ((I.2 : ℝ) + 1) * (2 : ℝ) ^ I.1 ≤ (J.2 : ℝ) * (2 : ℝ) ^ J.1 := by
        rw [zpow_eq_pow_mul_zpow hdisj.1]
        have h' : (I.2 : ℝ) + 1 ≤ (J.2 : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hright
        nlinarith
      exact lintegral_lipschitzCauchyOp_haarFun_Icc_univ_right hφ hε I.1 I.2 hbc hcd
    · have hda : ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 ≤ (I.2 : ℝ) * (2 : ℝ) ^ I.1 := by
        rw [zpow_eq_pow_mul_zpow hdisj.1]
        have h' : ((J.2 : ℝ) + 1) * (2 : ℝ) ^ d ≤ (I.2 : ℝ) := by exact_mod_cast hleft
        nlinarith
      exact lintegral_lipschitzCauchyOp_haarFun_Icc_univ_left hφ hε I.1 I.2 hcd hda
  have hen : ‖haarMatrix φ ε I J‖ₑ ≤
      ENNReal.ofReal ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
    calc ‖haarMatrix φ ε I J‖ₑ
        ≤ ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x *
            (haarFun J.1 J.2 x : ℂ)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x : ℝ, Set.indicator
            (Set.Icc ((J.2 : ℝ) * (2 : ℝ) ^ J.1) (((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1))
            (fun x ↦ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
              ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x‖ₑ) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ dyadicIco J.1 J.2
          · rw [Set.indicator_of_mem (Set.Ico_subset_Icc_self hx), eNorm_mul, mul_comm]
            have hle_h : ‖(haarFun J.1 J.2 x : ℂ)‖ₑ ≤
                ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ := by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
              exact ENNReal.ofReal_le_ofReal (abs_haarFun_le J.1 J.2 x)
            exact mul_le_mul_left hle_h _
          · rw [haarFun_eq_zero_of_not_mem hx, Complex.ofReal_zero, mul_zero, eNorm_zero]
            exact bot_le
      _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
            ∫⁻ x in Set.Icc ((J.2 : ℝ) * (2 : ℝ) ^ J.1) (((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1),
              ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x‖ₑ := by
          rw [lintegral_indicator measurableSet_Icc,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
            ENNReal.ofReal ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * Real.sqrt ((2 : ℝ) ^ I.1)) :=
          mul_le_mul_right hlint_le _
      _ = ENNReal.ofReal ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
                  ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * Real.sqrt ((2 : ℝ) ^ I.1))
              = (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) *
                  ((Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ * Real.sqrt ((2 : ℝ) ^ I.1)) := by ring
            _ = (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by rw [hsr]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
  exact hen

private lemma norm_haarMatrix_le_of_disj_gap {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {I J : ℤ × ℤ} (hle : I.1 ≤ J.1) {j : ℕ}
    (hjL : (1 + (L₀ : ℝ)) ≤ (j : ℝ))
    (hgap : (I.2 + 1 + (j : ℤ) ≤ J.2 * 2 ^ (J.1 - I.1).toNat) ∨
      ((J.2 + 1) * 2 ^ (J.1 - I.1).toNat + (j : ℤ) ≤ I.2)) :
    ‖haarMatrix φ ε I J‖ ≤
      3 * (1 + (L₀ : ℝ)) * Real.sqrt ((2 : ℝ) ^ (J.1 - I.1).toNat) /
        ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ (J.1 - I.1).toNat)) := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set d : ℕ := (J.1 - I.1).toNat
  have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
  have h2J : (0 : ℝ) < (2 : ℝ) ^ J.1 := zpow_pos two_pos J.1
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos two_pos d
  have hjpos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < L₁) hjL
  have hlint_le : ∫⁻ x in Set.Icc ((J.2 : ℝ) * (2 : ℝ) ^ J.1) (((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1),
      ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (3 * L₁ * Real.sqrt ((2 : ℝ) ^ I.1) * (2 : ℝ) ^ d /
        ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ d))) := by
    have hcd : (J.2 : ℝ) * (2 : ℝ) ^ J.1 ≤ ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 := by linarith
    rcases hgap with hr | hl
    · have hr' : (I.2 : ℝ) + 1 + (j : ℝ) ≤ (J.2 : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hr
      have hfar : ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 + L₁ * (2 : ℝ) ^ I.1 ≤
          (J.2 : ℝ) * (2 : ℝ) ^ J.1 := by
        rw [zpow_eq_pow_mul_zpow hle]; nlinarith
      refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_right hφ hε I.1 I.2 hfar hcd).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hlen : ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 - (J.2 : ℝ) * (2 : ℝ) ^ J.1 =
          (2 : ℝ) ^ d * (2 : ℝ) ^ I.1 := by rw [zpow_eq_pow_mul_zpow hle]; ring
      have hc1 : (j : ℝ) * (2 : ℝ) ^ I.1 ≤
          (J.2 : ℝ) * (2 : ℝ) ^ J.1 - ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 := by
        rw [zpow_eq_pow_mul_zpow hle]; nlinarith
      have hd1 : ((j : ℝ) + (2 : ℝ) ^ d) * (2 : ℝ) ^ I.1 ≤
          ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 - ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 := by
        rw [zpow_eq_pow_mul_zpow hle]; nlinarith
      rw [hlen]
      calc 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * ((2 : ℝ) ^ d * (2 : ℝ) ^ I.1) /
              (((J.2 : ℝ) * (2 : ℝ) ^ J.1 - ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1) *
                (((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 - ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1))
          ≤ 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * ((2 : ℝ) ^ d * (2 : ℝ) ^ I.1) /
              (((j : ℝ) * (2 : ℝ) ^ I.1) * (((j : ℝ) + (2 : ℝ) ^ d) * (2 : ℝ) ^ I.1)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul hc1 hd1 (by positivity)
              (by linarith [show (0 : ℝ) < (j : ℝ) * (2 : ℝ) ^ I.1 by positivity])
        _ = 3 * L₁ * Real.sqrt ((2 : ℝ) ^ I.1) * (2 : ℝ) ^ d /
              ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ d)) := by
            field_simp [h2I.ne', hjpos.ne', (by positivity : (j : ℝ) + (2 : ℝ) ^ d ≠ 0)]
    · have hl' : ((J.2 : ℝ) + 1) * (2 : ℝ) ^ d + (j : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hl
      have hfar : ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 ≤
          ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 - L₁ * (2 : ℝ) ^ I.1 := by
        rw [zpow_eq_pow_mul_zpow hle]; nlinarith
      refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_left hφ hε I.1 I.2 hcd hfar).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hlen : ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 - (J.2 : ℝ) * (2 : ℝ) ^ J.1 =
          (2 : ℝ) ^ d * (2 : ℝ) ^ I.1 := by rw [zpow_eq_pow_mul_zpow hle]; ring
      have hd1 : (j : ℝ) * (2 : ℝ) ^ I.1 ≤
          ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 - ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1 := by
        rw [zpow_eq_pow_mul_zpow hle]; nlinarith
      have hc1 : ((j : ℝ) + (2 : ℝ) ^ d) * (2 : ℝ) ^ I.1 ≤
          ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 - (J.2 : ℝ) * (2 : ℝ) ^ J.1 := by
        rw [zpow_eq_pow_mul_zpow hle]; nlinarith
      rw [hlen]
      calc 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * ((2 : ℝ) ^ d * (2 : ℝ) ^ I.1) /
              ((((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 - ((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1) *
                (((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 - (J.2 : ℝ) * (2 : ℝ) ^ J.1))
          ≤ 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * ((2 : ℝ) ^ d * (2 : ℝ) ^ I.1) /
              (((j : ℝ) * (2 : ℝ) ^ I.1) * (((j : ℝ) + (2 : ℝ) ^ d) * (2 : ℝ) ^ I.1)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul hd1 hc1 (by positivity)
              (by linarith [show (0 : ℝ) < (j : ℝ) * (2 : ℝ) ^ I.1 by positivity])
        _ = 3 * L₁ * Real.sqrt ((2 : ℝ) ^ I.1) * (2 : ℝ) ^ d /
              ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ d)) := by
            field_simp [h2I.ne', hjpos.ne', (by positivity : (j : ℝ) + (2 : ℝ) ^ d ≠ 0)]
  have hen : ‖haarMatrix φ ε I J‖ₑ ≤
      ENNReal.ofReal (3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) / ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ d))) := by
    calc ‖haarMatrix φ ε I J‖ₑ
        ≤ ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x *
            (haarFun J.1 J.2 x : ℂ)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
            ∫⁻ x in Set.Icc ((J.2 : ℝ) * (2 : ℝ) ^ J.1) (((J.2 : ℝ) + 1) * (2 : ℝ) ^ J.1),
              ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_Icc]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ dyadicIco J.1 J.2
          · rw [Set.indicator_of_mem (Set.Ico_subset_Icc_self hx), eNorm_mul, mul_comm]
            have hle_h : ‖(haarFun J.1 J.2 x : ℂ)‖ₑ ≤
                ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ := by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
              exact ENNReal.ofReal_le_ofReal (abs_haarFun_le J.1 J.2 x)
            exact mul_le_mul_left hle_h _
          · rw [haarFun_eq_zero_of_not_mem hx, Complex.ofReal_zero, mul_zero, eNorm_zero]
            exact bot_le
      _ ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
            ENNReal.ofReal (3 * L₁ * Real.sqrt ((2 : ℝ) ^ I.1) * (2 : ℝ) ^ d /
              ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ d))) := mul_le_mul_right hlint_le _
      _ = ENNReal.ofReal (3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) /
            ((j : ℝ) * ((j : ℝ) + (2 : ℝ) ^ d))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [zpow_eq_pow_mul_zpow hle, Real.sqrt_mul (by positivity)]
          have hsq : Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ d) = (2 : ℝ) ^ d :=
            Real.mul_self_sqrt h2d.le
          field_simp [(Real.sqrt_pos.mpr h2I).ne', (Real.sqrt_pos.mpr h2d).ne',
            hjpos.ne', (by positivity : (j : ℝ) + (2 : ℝ) ^ d ≠ 0)]
          nlinarith [hsq]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
  exact hen

private lemma row_sum_disj_fixed_scale {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ)) (I : ℤ × ℤ) (d : ℕ) :
    ∑ J ∈ S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ dyadicDisjLe I J), ‖haarMatrix φ ε I J‖ ≤
      2 * ((⌈1 + (L₀ : ℝ)⌉₊ + 1 : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) +
        3 * (1 + (L₀ : ℝ))) * (3 / 4 : ℝ) ^ d := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set N₀ : ℕ := ⌈L₁⌉₊
  set U : ℝ := 2 * Real.sqrt L₁ + 3
  have hN₀_ge : L₁ ≤ (N₀ : ℝ) := Nat.le_ceil L₁
  have h2d_r : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos two_pos d
  set n₀ : ℤ := ⌊(I.2 : ℝ) / (2 : ℝ) ^ d⌋
  have hmod_lo : n₀ * (2 ^ d : ℤ) ≤ I.2 := by
    have h1 : ((n₀ * (2 ^ d : ℤ) : ℤ) : ℝ) ≤ (I.2 : ℝ) := by
      push_cast
      exact (le_div_iff₀ h2d_r).mp (Int.floor_le ((I.2 : ℝ) / (2 : ℝ) ^ d))
    exact_mod_cast h1
  have hmod_hi : I.2 < (n₀ + 1) * (2 ^ d : ℤ) := by
    have h1 : (I.2 : ℝ) < (((n₀ + 1) * (2 ^ d : ℤ) : ℤ) : ℝ) := by
      push_cast
      exact (div_lt_iff₀ h2d_r).mp (Int.lt_floor_add_one ((I.2 : ℝ) / (2 : ℝ) ^ d))
    exact_mod_cast h1
  set F := S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ dyadicDisjLe I J)
  set F_right := F.filter (fun J ↦ n₀ < J.2)
  set F_left := F.filter (fun J ↦ J.2 < n₀)
  have hF_sub : F ⊆ F_right ∪ F_left := by
    intro J hJ
    rw [Finset.mem_union]
    have hspec := (Finset.mem_filter.mp hJ).2
    have hne : J.2 ≠ n₀ := by
      intro heq
      have hd_eq : (J.1 - I.1).toNat = d := by omega
      rcases hspec.2.2 with h1 | h2
      · rw [hd_eq, heq] at h1; linarith
      · rw [hd_eq, heq] at h2; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (Finset.mem_filter.mpr ⟨hJ, hlt⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hJ, hgt⟩)
  have hside : ∀ (G : Finset (ℤ × ℤ)) (qfn : ℤ × ℤ → ℕ),
      (∀ J ∈ G, J ∈ F) →
      Set.InjOn qfn (G : Set (ℤ × ℤ)) →
      (∀ J ∈ G, 1 ≤ qfn J) →
      (∀ J ∈ G, N₀ + 2 ≤ qfn J →
        ‖haarMatrix φ ε I J‖ ≤
          3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
            ((((qfn J - 1 : ℕ) : ℝ) * (((qfn J - 1 : ℕ) : ℝ) + 1))⁻¹)) →
      ∑ J ∈ G, ‖haarMatrix φ ε I J‖ ≤
        (((N₀ : ℝ) + 1) * U + 3 * L₁) * (3 / 4 : ℝ) ^ d := by
    intro G qfn hGF hinj hq1 hqfar
    set G_near := G.filter (fun J ↦ qfn J < N₀ + 2)
    set G_far := G.filter (fun J ↦ N₀ + 2 ≤ qfn J)
    have hsplit : ∑ J ∈ G, ‖haarMatrix φ ε I J‖ =
        (∑ J ∈ G_near, ‖haarMatrix φ ε I J‖) + ∑ J ∈ G_far, ‖haarMatrix φ ε I J‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not G (fun J ↦ qfn J < N₀ + 2)]
      congr 1
      refine Finset.sum_congr (by ext J; simp only [Finset.mem_filter, not_lt, G_far])
        (fun _ _ ↦ rfl)
    have hnear_card : G_near.card ≤ N₀ + 1 := by
      have himg : G_near.image qfn ⊆ Finset.Ico 1 (N₀ + 2) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨J, hJ, rfl⟩
        have hJG := (Finset.mem_filter.mp hJ).1
        exact Finset.mem_Ico.mpr ⟨hq1 J hJG, (Finset.mem_filter.mp hJ).2⟩
      calc G_near.card = (G_near.image qfn).card :=
            (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
        _ ≤ (Finset.Ico 1 (N₀ + 2)).card := Finset.card_le_card himg
        _ = N₀ + 1 := by rw [Nat.card_Ico]; omega
    have hnear_bd : ∑ J ∈ G_near, ‖haarMatrix φ ε I J‖ ≤
        ((N₀ : ℝ) + 1) * U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
      calc ∑ J ∈ G_near, ‖haarMatrix φ ε I J‖
          ≤ ∑ _ ∈ G_near, (U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
            refine Finset.sum_le_sum fun J hJ ↦ ?_
            have hspec := (Finset.mem_filter.mp (hGF J (Finset.mem_filter.mp hJ).1)).2
            have hd_eq : (J.1 - I.1).toNat = d := by omega
            simpa [hd_eq, U, L₁] using norm_haarMatrix_le_of_disj hφ hε hspec.2
        _ = (G_near.card : ℝ) * (U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N₀ : ℝ) + 1) * (U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hnear_card
        _ = ((N₀ : ℝ) + 1) * U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by ring
    set M_max : ℕ := (G_far.image qfn).sup id + 1
    have hfar_bd : ∑ J ∈ G_far, ‖haarMatrix φ ε I J‖ ≤
        3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
      have himg : G_far.image (fun J ↦ qfn J - 1) ⊆ Finset.Ico (N₀ + 1) M_max := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨J, hJ, rfl⟩
        have hqge : N₀ + 2 ≤ qfn J := (Finset.mem_filter.mp hJ).2
        have hle_sup : qfn J ≤ (G_far.image qfn).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem qfn hJ)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hinj_sub : Set.InjOn (fun J ↦ qfn J - 1) (G_far : Set (ℤ × ℤ)) := by
        intro J₁ hJ₁ J₂ hJ₂ heq
        dsimp only at heq
        have h1 : N₀ + 2 ≤ qfn J₁ := (Finset.mem_filter.mp hJ₁).2
        have h2 : N₀ + 2 ≤ qfn J₂ := (Finset.mem_filter.mp hJ₂).2
        exact hinj (Finset.mem_filter.mp hJ₁).1 (Finset.mem_filter.mp hJ₂).1 (by omega)
      calc ∑ J ∈ G_far, ‖haarMatrix φ ε I J‖
          ≤ ∑ J ∈ G_far, 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
              ((((qfn J - 1 : ℕ) : ℝ) * (((qfn J - 1 : ℕ) : ℝ) + 1))⁻¹) :=
            Finset.sum_le_sum fun J hJ ↦
              hqfar J (Finset.mem_filter.mp hJ).1 (Finset.mem_filter.mp hJ).2
        _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
              ∑ J ∈ G_far, ((((qfn J - 1 : ℕ) : ℝ) * (((qfn J - 1 : ℕ) : ℝ) + 1))⁻¹) := by
            rw [← Finset.mul_sum]
        _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
              ∑ r ∈ G_far.image (fun J ↦ qfn J - 1), (((r : ℝ) * ((r : ℝ) + 1))⁻¹) := by
            rw [Finset.sum_image (fun a ha b hb h ↦ hinj_sub ha hb h)]
        _ ≤ 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
              ∑ r ∈ Finset.Ico (N₀ + 1) M_max, (((r : ℝ) * ((r : ℝ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity)
              (by positivity)
        _ ≤ 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ((N₀ + 1 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le (by omega)) (by positivity)
        _ ≤ 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N₀ + 1))) (by positivity)
        _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by ring
    rw [hsplit]
    calc (∑ J ∈ G_near, ‖haarMatrix φ ε I J‖) + ∑ J ∈ G_far, ‖haarMatrix φ ε I J‖
        ≤ (((N₀ : ℝ) + 1) * U + 3 * L₁) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by linarith
      _ ≤ (((N₀ : ℝ) + 1) * U + 3 * L₁) * (3 / 4 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (inv_sqrt_two_pow_le d) (by positivity)
  have hfar_reduce : ∀ (q : ℕ), N₀ + 2 ≤ q →
      3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) /
        (((q - 1) * 2 ^ d : ℕ) * ((((q - 1) * 2 ^ d : ℕ) : ℝ) + (2 : ℝ) ^ d)) ≤
      3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
        ((((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1))⁻¹) := by
    intro q hq
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hsq : Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ d) = (2 : ℝ) ^ d :=
      Real.mul_self_sqrt h2d_r.le
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    push_cast
    have hden : ((q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ d *
        (((q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ d + (2 : ℝ) ^ d) =
        (2 : ℝ) ^ d * (2 : ℝ) ^ d * (((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1)) := by ring
    rw [hden]
    calc 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) /
            ((2 : ℝ) ^ d * (2 : ℝ) ^ d * (((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1)))
        = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
            ((((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1))⁻¹) * ((2 : ℝ) ^ d)⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr h2d_r).ne', h2d_r.ne', hq1_pos.ne',
            (by positivity : ((q - 1 : ℕ) : ℝ) + 1 ≠ 0)]
          nlinarith [hsq]
      _ ≤ 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
            ((((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hge1) (by positivity)
      _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
            ((((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1))⁻¹) := by ring
  have hright_bd : ∑ J ∈ F_right, ‖haarMatrix φ ε I J‖ ≤
      (((N₀ : ℝ) + 1) * U + 3 * L₁) * (3 / 4 : ℝ) ^ d := by
    refine hside F_right (fun J ↦ (J.2 - n₀).toNat)
      (fun J hJ ↦ (Finset.mem_filter.mp hJ).1) ?_ ?_ ?_
    · intro J₁ hJ₁ J₂ hJ₂ heq
      dsimp only at heq
      have h1F := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ₁).1).2.1
      have h2F := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ₂).1).2.1
      have h1gt := (Finset.mem_filter.mp hJ₁).2
      have h2gt := (Finset.mem_filter.mp hJ₂).2
      exact Prod.ext (by omega) (by omega)
    · intro J hJ; have := (Finset.mem_filter.mp hJ).2; omega
    · intro J hJ hq
      have hspec := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
      have hd_eq : (J.1 - I.1).toNat = d := by omega
      set q : ℕ := (J.2 - n₀).toNat
      set j : ℕ := (q - 1) * 2 ^ d
      have hjL : L₁ ≤ (j : ℝ) := by
        have : N₀ ≤ j := calc N₀ ≤ q - 1 := by omega
          _ = (q - 1) * 1 := (mul_one _).symm
          _ ≤ (q - 1) * 2 ^ d := Nat.mul_le_mul_left _ Nat.one_le_two_pow
        exact hN₀_ge.trans (by exact_mod_cast this)
      have hgap : I.2 + 1 + (j : ℤ) ≤ J.2 * 2 ^ (J.1 - I.1).toNat := by
        rw [hd_eq]
        have hgt := (Finset.mem_filter.mp hJ).2
        have hJ2 : J.2 = n₀ + (q : ℤ) := by dsimp [q]; omega
        have hj_cast : (j : ℤ) = ((q : ℤ) - 1) * (2 ^ d : ℤ) := by
          dsimp [j]; push_cast [show 1 ≤ q by omega]; ring
        rw [hJ2, hj_cast]; nlinarith
      have hbd := norm_haarMatrix_le_of_disj_gap hφ hε hspec.2.1 hjL (Or.inl hgap)
      rw [hd_eq] at hbd
      exact hbd.trans (hfar_reduce q hq)
  have hleft_bd : ∑ J ∈ F_left, ‖haarMatrix φ ε I J‖ ≤
      (((N₀ : ℝ) + 1) * U + 3 * L₁) * (3 / 4 : ℝ) ^ d := by
    refine hside F_left (fun J ↦ (n₀ - J.2).toNat)
      (fun J hJ ↦ (Finset.mem_filter.mp hJ).1) ?_ ?_ ?_
    · intro J₁ hJ₁ J₂ hJ₂ heq
      dsimp only at heq
      have h1F := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ₁).1).2.1
      have h2F := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ₂).1).2.1
      have h1lt := (Finset.mem_filter.mp hJ₁).2
      have h2lt := (Finset.mem_filter.mp hJ₂).2
      exact Prod.ext (by omega) (by omega)
    · intro J hJ; have := (Finset.mem_filter.mp hJ).2; omega
    · intro J hJ hq
      have hspec := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
      have hd_eq : (J.1 - I.1).toNat = d := by omega
      set q : ℕ := (n₀ - J.2).toNat
      set j : ℕ := (q - 1) * 2 ^ d
      have hjL : L₁ ≤ (j : ℝ) := by
        have : N₀ ≤ j := calc N₀ ≤ q - 1 := by omega
          _ = (q - 1) * 1 := (mul_one _).symm
          _ ≤ (q - 1) * 2 ^ d := Nat.mul_le_mul_left _ Nat.one_le_two_pow
        exact hN₀_ge.trans (by exact_mod_cast this)
      have hgap : (J.2 + 1) * 2 ^ (J.1 - I.1).toNat + (j : ℤ) ≤ I.2 := by
        rw [hd_eq]
        have hlt := (Finset.mem_filter.mp hJ).2
        have hJ2 : J.2 = n₀ - (q : ℤ) := by dsimp [q]; omega
        have hj_cast : (j : ℤ) = ((q : ℤ) - 1) * (2 ^ d : ℤ) := by
          dsimp [j]; push_cast [show 1 ≤ q by omega]; ring
        rw [hJ2, hj_cast]; nlinarith
      have hbd := norm_haarMatrix_le_of_disj_gap hφ hε hspec.2.1 hjL (Or.inr hgap)
      rw [hd_eq] at hbd
      exact hbd.trans (hfar_reduce q hq)
  calc ∑ J ∈ F, ‖haarMatrix φ ε I J‖
      ≤ ∑ J ∈ F_right ∪ F_left, ‖haarMatrix φ ε I J‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ ↦ norm_nonneg _)
    _ ≤ (∑ J ∈ F_right, ‖haarMatrix φ ε I J‖) + ∑ J ∈ F_left, ‖haarMatrix φ ε I J‖ :=
        sum_union_le_add (fun _ ↦ norm_nonneg _)
    _ ≤ 2 * (((N₀ : ℝ) + 1) * U + 3 * L₁) * (3 / 4 : ℝ) ^ d := by linarith

private lemma col_sum_disj_fixed_scale {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ)) (J : ℤ × ℤ) (d : ℕ) :
    ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicDisjLe I J), ‖haarMatrix φ ε I J‖ ≤
      2 * ((⌈1 + (L₀ : ℝ)⌉₊ : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) +
        3 * (1 + (L₀ : ℝ))) * ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set N₀ : ℕ := ⌈L₁⌉₊
  set U : ℝ := 2 * Real.sqrt L₁ + 3
  have hN₀_ge : L₁ ≤ (N₀ : ℝ) := Nat.le_ceil L₁
  have hN₀_pos : 1 ≤ N₀ := by
    have : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le (by positivity) hN₀_ge
    exact_mod_cast (by linarith : (0 : ℝ) < N₀)
  set F := S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicDisjLe I J)
  set F_left := F.filter (fun I ↦ I.2 + 1 ≤ J.2 * 2 ^ d)
  set F_right := F.filter (fun I ↦ (J.2 + 1) * 2 ^ d ≤ I.2)
  have hF_sub : F ⊆ F_left ∪ F_right := by
    intro I hI
    rw [Finset.mem_union]
    have hspec := (Finset.mem_filter.mp hI).2
    have hd_eq : (J.1 - I.1).toNat = d := by omega
    rcases hspec.2.2 with h1 | h2
    · rw [hd_eq] at h1; exact Or.inl (Finset.mem_filter.mpr ⟨hI, h1⟩)
    · rw [hd_eq] at h2; exact Or.inr (Finset.mem_filter.mpr ⟨hI, h2⟩)
  have hside : ∀ (G : Finset (ℤ × ℤ)) (jfn : ℤ × ℤ → ℕ),
      (∀ I ∈ G, I ∈ F) →
      Set.InjOn jfn (G : Set (ℤ × ℤ)) →
      (∀ I ∈ G, N₀ ≤ jfn I →
        ‖haarMatrix φ ε I J‖ ≤
          3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) / ((jfn I : ℝ) * ((jfn I : ℝ) + (2 : ℝ) ^ d))) →
      ∑ I ∈ G, ‖haarMatrix φ ε I J‖ ≤
        ((N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1)) * (3 / 4 : ℝ) ^ d := by
    intro G jfn hGF hinj hfar
    set G_near := G.filter (fun I ↦ jfn I < N₀)
    set G_mid := G.filter (fun I ↦ N₀ ≤ jfn I ∧ jfn I < 2 ^ d)
    set G_tail := G.filter (fun I ↦ N₀ ≤ jfn I ∧ 2 ^ d ≤ jfn I)
    have hsub3 : G ⊆ G_near ∪ G_mid ∪ G_tail := by
      intro I hI
      by_cases h1 : jfn I < N₀
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, h1⟩))
      · by_cases h2 : jfn I < 2 ^ d
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, by omega, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, by omega, by omega⟩)
    have hnear_bd : ∑ I ∈ G_near, ‖haarMatrix φ ε I J‖ ≤
        (N₀ : ℝ) * U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
      have hcard : G_near.card ≤ N₀ := by
        have himg : G_near.image jfn ⊆ Finset.range N₀ := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨I, hI, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hI).2
        calc G_near.card = (G_near.image jfn).card :=
              (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
          _ ≤ (Finset.range N₀).card := Finset.card_le_card himg
          _ = N₀ := Finset.card_range N₀
      calc ∑ I ∈ G_near, ‖haarMatrix φ ε I J‖
          ≤ ∑ _ ∈ G_near, (U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hspec := (Finset.mem_filter.mp (hGF I (Finset.mem_filter.mp hI).1)).2
            have hd_eq : (J.1 - I.1).toNat = d := by omega
            simpa [hd_eq, U, L₁] using norm_haarMatrix_le_of_disj hφ hε hspec.2
        _ = (G_near.card : ℝ) * (U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N₀ : ℝ) * (U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (N₀ : ℝ) * U * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by ring
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos two_pos d
    have hsq : Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ d) = (2 : ℝ) ^ d :=
      Real.mul_self_sqrt h2d.le
    have hmid_bd : ∑ I ∈ G_mid, ‖haarMatrix φ ε I J‖ ≤
        3 * L₁ * (d : ℝ) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
      have himg : G_mid.image jfn ⊆ Finset.Ico (1 : ℕ) (2 ^ d) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨I, hI, rfl⟩
        have hm := (Finset.mem_filter.mp hI).2
        exact Finset.mem_Ico.mpr ⟨by omega, hm.2⟩
      calc ∑ I ∈ G_mid, ‖haarMatrix φ ε I J‖
          ≤ ∑ I ∈ G_mid, 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ((jfn I : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hm := (Finset.mem_filter.mp hI).2
            have hjpos : (0 : ℝ) < (jfn I : ℝ) := by exact_mod_cast (by omega : 0 < jfn I)
            refine (hfar I (Finset.mem_filter.mp hI).1 hm.1).trans ?_
            calc 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) / ((jfn I : ℝ) * ((jfn I : ℝ) + (2 : ℝ) ^ d))
                ≤ 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) / ((jfn I : ℝ) * (2 : ℝ) ^ d) := by
                  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                  nlinarith
              _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ((jfn I : ℝ)⁻¹) := by
                  field_simp [(Real.sqrt_pos.mpr h2d).ne', h2d.ne', hjpos.ne']
                  nlinarith [hsq]
        _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ∑ I ∈ G_mid, ((jfn I : ℝ)⁻¹) := by
            rw [← Finset.mul_sum]
        _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ∑ j ∈ G_mid.image jfn, ((j : ℝ)⁻¹) := by
            rw [Finset.sum_image (fun a ha b hb h ↦
              hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)]
        _ ≤ 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
              ∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ d), ((j : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) (by positivity)
        _ ≤ 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * (d : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_dyadic_sum_le d) (by positivity)
        _ = 3 * L₁ * (d : ℝ) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by ring
    set M_max : ℕ := (G_tail.image jfn).sup id + 1
    have htail_bd : ∑ I ∈ G_tail, ‖haarMatrix φ ε I J‖ ≤
        3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
      have himg : G_tail.image jfn ⊆ Finset.Ico (2 ^ d) M_max := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨I, hI, rfl⟩
        have hm := (Finset.mem_filter.mp hI).2
        have hsup := Finset.le_sup (f := id) (Finset.mem_image_of_mem jfn hI)
        dsimp only [id] at hsup
        exact Finset.mem_Ico.mpr ⟨hm.2, by omega⟩
      calc ∑ I ∈ G_tail, ‖haarMatrix φ ε I J‖
          ≤ ∑ I ∈ G_tail, 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) *
              (((jfn I : ℝ) * ((jfn I : ℝ) + 1))⁻¹) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hm := (Finset.mem_filter.mp hI).2
            have hjpos : (0 : ℝ) < (jfn I : ℝ) := by exact_mod_cast (by omega : 0 < jfn I)
            have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            refine (hfar I (Finset.mem_filter.mp hI).1 hm.1).trans ?_
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
        _ = 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) *
              ∑ I ∈ G_tail, (((jfn I : ℝ) * ((jfn I : ℝ) + 1))⁻¹) := by rw [← Finset.mul_sum]
        _ = 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) *
              ∑ j ∈ G_tail.image jfn, (((j : ℝ) * ((j : ℝ) + 1))⁻¹) := by
            rw [Finset.sum_image (fun a ha b hb h ↦
              hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)]
        _ ≤ 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) *
              ∑ j ∈ Finset.Ico (2 ^ d) M_max, (((j : ℝ) * ((j : ℝ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) (by positivity)
        _ ≤ 3 * L₁ * Real.sqrt ((2 : ℝ) ^ d) * (((2 ^ d : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le Nat.one_le_two_pow) (by positivity)
        _ = 3 * L₁ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
            push_cast
            field_simp [(Real.sqrt_pos.mpr h2d).ne', h2d.ne']
            nlinarith [hsq]
    calc ∑ I ∈ G, ‖haarMatrix φ ε I J‖
        ≤ ∑ I ∈ G_near ∪ G_mid ∪ G_tail, ‖haarMatrix φ ε I J‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ ↦ norm_nonneg _)
      _ ≤ (∑ I ∈ G_near ∪ G_mid, ‖haarMatrix φ ε I J‖) + ∑ I ∈ G_tail, ‖haarMatrix φ ε I J‖ :=
          sum_union_le_add (fun _ ↦ norm_nonneg _)
      _ ≤ (∑ I ∈ G_near, ‖haarMatrix φ ε I J‖) + (∑ I ∈ G_mid, ‖haarMatrix φ ε I J‖) +
            ∑ I ∈ G_tail, ‖haarMatrix φ ε I J‖ :=
          add_le_add (sum_union_le_add (fun _ ↦ norm_nonneg _)) le_rfl
      _ ≤ ((N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1)) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by linarith
      _ ≤ ((N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1)) * (3 / 4 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (inv_sqrt_two_pow_le d) (by positivity)
  have hleft_bd : ∑ I ∈ F_left, ‖haarMatrix φ ε I J‖ ≤
      ((N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1)) * (3 / 4 : ℝ) ^ d := by
    refine hside F_left (fun I ↦ (J.2 * 2 ^ d - (I.2 + 1)).toNat)
      (fun I hI ↦ (Finset.mem_filter.mp hI).1) ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1F := (Finset.mem_filter.mp (Finset.mem_filter.mp hI₁).1).2.1
      have h2F := (Finset.mem_filter.mp (Finset.mem_filter.mp hI₂).1).2.1
      have h1l := (Finset.mem_filter.mp hI₁).2
      have h2l := (Finset.mem_filter.mp hI₂).2
      set P : ℤ := J.2 * 2 ^ d
      dsimp only at heq
      change (P - (I₁.2 + 1)).toNat = (P - (I₂.2 + 1)).toNat at heq
      exact Prod.ext (by omega) (by omega)
    · intro I hI hj
      have hspec := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
      have hd_eq : (J.1 - I.1).toNat = d := by omega
      have h1l := (Finset.mem_filter.mp hI).2
      have hjL : L₁ ≤ ((J.2 * 2 ^ d - (I.2 + 1)).toNat : ℝ) :=
        hN₀_ge.trans (by exact_mod_cast hj)
      have hgap : I.2 + 1 + ((J.2 * 2 ^ d - (I.2 + 1)).toNat : ℤ) ≤
          J.2 * 2 ^ (J.1 - I.1).toNat := by
        rw [hd_eq]; set P : ℤ := J.2 * 2 ^ d; omega
      simpa [hd_eq, L₁] using norm_haarMatrix_le_of_disj_gap hφ hε hspec.2.1 hjL (Or.inl hgap)
  have hright_bd : ∑ I ∈ F_right, ‖haarMatrix φ ε I J‖ ≤
      ((N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1)) * (3 / 4 : ℝ) ^ d := by
    refine hside F_right (fun I ↦ (I.2 - (J.2 + 1) * 2 ^ d).toNat)
      (fun I hI ↦ (Finset.mem_filter.mp hI).1) ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1F := (Finset.mem_filter.mp (Finset.mem_filter.mp hI₁).1).2.1
      have h2F := (Finset.mem_filter.mp (Finset.mem_filter.mp hI₂).1).2.1
      have h1r := (Finset.mem_filter.mp hI₁).2
      have h2r := (Finset.mem_filter.mp hI₂).2
      set P : ℤ := (J.2 + 1) * 2 ^ d
      dsimp only at heq
      change (I₁.2 - P).toNat = (I₂.2 - P).toNat at heq
      exact Prod.ext (by omega) (by omega)
    · intro I hI hj
      have hspec := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
      have hd_eq : (J.1 - I.1).toNat = d := by omega
      have h1r := (Finset.mem_filter.mp hI).2
      have hjL : L₁ ≤ ((I.2 - (J.2 + 1) * 2 ^ d).toNat : ℝ) :=
        hN₀_ge.trans (by exact_mod_cast hj)
      have hgap : (J.2 + 1) * 2 ^ (J.1 - I.1).toNat + ((I.2 - (J.2 + 1) * 2 ^ d).toNat : ℤ) ≤
          I.2 := by
        rw [hd_eq]; set P : ℤ := (J.2 + 1) * 2 ^ d; omega
      simpa [hd_eq, L₁] using norm_haarMatrix_le_of_disj_gap hφ hε hspec.2.1 hjL (Or.inr hgap)
  have hmul_le : (N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1) ≤
      ((N₀ : ℝ) * U + 3 * L₁) * ((d : ℝ) + 1) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith [show (0 : ℝ) ≤ (N₀ : ℝ) * U by positivity]
  calc ∑ I ∈ F, ‖haarMatrix φ ε I J‖
      ≤ ∑ I ∈ F_left ∪ F_right, ‖haarMatrix φ ε I J‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ ↦ norm_nonneg _)
    _ ≤ (∑ I ∈ F_left, ‖haarMatrix φ ε I J‖) + ∑ I ∈ F_right, ‖haarMatrix φ ε I J‖ :=
        sum_union_le_add (fun _ ↦ norm_nonneg _)
    _ ≤ 2 * ((N₀ : ℝ) * U + 3 * L₁ * ((d : ℝ) + 1)) * (3 / 4 : ℝ) ^ d := by linarith
    _ ≤ 2 * ((N₀ : ℝ) * U + 3 * L₁) * ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by
        have := mul_le_mul_of_nonneg_right hmul_le (show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ d by positivity)
        linarith

/-- Uniform scale-independent Schur constant for disjoint Haar pairs. -/
noncomputable def disjointSchurConst (L₀ : ℝ≥0) : ℝ :=
  32 * ((⌈1 + (L₀ : ℝ)⌉₊ + 1 : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) + 3 * (1 + (L₀ : ℝ)))

theorem disjointSchurConst_nonneg (L₀ : ℝ≥0) : 0 ≤ disjointSchurConst L₀ := by
  unfold disjointSchurConst; positivity

/-- Uniform Schur-test bound for any subset of disjoint pairs `(I, J)` with `I.1 ≤ J.1`. -/
theorem sum_disjoint_haarMatrix_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ))
    (P : (ℤ × ℤ) → (ℤ × ℤ) → Prop) [DecidableRel P]
    (hP : ∀ I J, P I J → dyadicDisjLe I J) (a b : ℤ × ℤ → ℂ) :
    ‖∑ I ∈ S, ∑ J ∈ S, if P I J then a I * b J * haarMatrix φ ε I J else 0‖ ≤
      disjointSchurConst L₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
  set K : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun I J ↦ if P I J then ‖haarMatrix φ ε I J‖ else 0
  set C₀ : ℝ := disjointSchurConst L₀
  have hK_nn : ∀ I ∈ S, ∀ J ∈ S, 0 ≤ K I J := fun I _ J _ ↦ by
    dsimp [K]; split_ifs; exacts [norm_nonneg _, le_rfl]
  set D : ℕ := (S ×ˢ S).sup (fun p ↦ (p.2.1 - p.1.1).toNat) + 1
  have hR : ∀ I ∈ S, ∑ J ∈ S, K I J ≤ C₀ := by
    intro I hI
    have hle1 : ∑ J ∈ S, K I J ≤
        ∑ J ∈ S.filter (fun J ↦ dyadicDisjLe I J), ‖haarMatrix φ ε I J‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun J _ ↦ ?_
      dsimp [K]
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hP I J h1)).elim
      · exact norm_nonneg _
      · exact le_rfl
    have hle2 : ∑ J ∈ S.filter (fun J ↦ dyadicDisjLe I J), ‖haarMatrix φ ε I J‖ ≤
        ∑ d ∈ Finset.range D,
          ∑ J ∈ S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ dyadicDisjLe I J),
            ‖haarMatrix φ ε I J‖ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro J hJ
        have hJS := (Finset.mem_filter.mp hJ).1
        have hdisj := (Finset.mem_filter.mp hJ).2
        refine Finset.mem_biUnion.mpr ⟨(J.1 - I.1).toNat, ?_, ?_⟩
        · have hmem : (I, J) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hI, hJS⟩
          have hsup := Finset.le_sup (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ (p.2.1 - p.1.1).toNat) hmem
          exact Finset.mem_range.mpr (by dsimp only at hsup; omega)
        · exact Finset.mem_filter.mpr ⟨hJS, by have := hdisj.1; omega, hdisj⟩
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro J h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1
        have e2 := (Finset.mem_filter.mp h2).2.1
        exact hne (by omega)
    set B : ℝ := 2 * ((⌈1 + (L₀ : ℝ)⌉₊ + 1 : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) +
      3 * (1 + (L₀ : ℝ)))
    calc ∑ J ∈ S, K I J
        ≤ ∑ d ∈ Finset.range D,
            ∑ J ∈ S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ dyadicDisjLe I J),
              ‖haarMatrix φ ε I J‖ := hle1.trans hle2
      _ ≤ ∑ d ∈ Finset.range D, (B * (3 / 4 : ℝ) ^ d) :=
          Finset.sum_le_sum fun d _ ↦ row_sum_disj_fixed_scale hφ hε S I d
      _ ≤ ∑ d ∈ Finset.range D, (B * (((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d)) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
          nlinarith [show (0 : ℝ) ≤ B * (3 / 4 : ℝ) ^ d by positivity]
      _ = B * ∑ d ∈ Finset.range D, ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by rw [← Finset.mul_sum]
      _ ≤ B * 16 := mul_le_mul_of_nonneg_left (sum_succ_mul_three_quarters_le D) (by positivity)
      _ = C₀ := by dsimp [C₀, B, disjointSchurConst]; ring
  have hC : ∀ J ∈ S, ∑ I ∈ S, K I J ≤ C₀ := by
    intro J hJ
    have hle1 : ∑ I ∈ S, K I J ≤
        ∑ I ∈ S.filter (fun I ↦ dyadicDisjLe I J), ‖haarMatrix φ ε I J‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun I _ ↦ ?_
      dsimp [K]
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hP I J h1)).elim
      · exact norm_nonneg _
      · exact le_rfl
    have hle2 : ∑ I ∈ S.filter (fun I ↦ dyadicDisjLe I J), ‖haarMatrix φ ε I J‖ ≤
        ∑ d ∈ Finset.range D,
          ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicDisjLe I J),
            ‖haarMatrix φ ε I J‖ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro I hI
        have hIS := (Finset.mem_filter.mp hI).1
        have hdisj := (Finset.mem_filter.mp hI).2
        refine Finset.mem_biUnion.mpr ⟨(J.1 - I.1).toNat, ?_, ?_⟩
        · have hmem : (I, J) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hIS, hJ⟩
          have hsup := Finset.le_sup (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ (p.2.1 - p.1.1).toNat) hmem
          exact Finset.mem_range.mpr (by dsimp only at hsup; omega)
        · exact Finset.mem_filter.mpr ⟨hIS, by have := hdisj.1; omega, hdisj⟩
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro I h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1
        have e2 := (Finset.mem_filter.mp h2).2.1
        exact hne (by omega)
    set B' : ℝ := 2 * ((⌈1 + (L₀ : ℝ)⌉₊ : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) +
      3 * (1 + (L₀ : ℝ)))
    calc ∑ I ∈ S, K I J
        ≤ ∑ d ∈ Finset.range D,
            ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicDisjLe I J),
              ‖haarMatrix φ ε I J‖ := hle1.trans hle2
      _ ≤ ∑ d ∈ Finset.range D, (B' * (((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d)) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          simpa [B', mul_assoc] using col_sum_disj_fixed_scale hφ hε S J d
      _ = B' * ∑ d ∈ Finset.range D, ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by rw [← Finset.mul_sum]
      _ ≤ B' * 16 := mul_le_mul_of_nonneg_left (sum_succ_mul_three_quarters_le D) (by positivity)
      _ ≤ C₀ := by
          dsimp [C₀, B', disjointSchurConst]
          have : (0 : ℝ) ≤ 2 * Real.sqrt (1 + (L₀ : ℝ)) + 3 := by positivity
          linarith
  have htri : ‖∑ I ∈ S, ∑ J ∈ S, if P I J then a I * b J * haarMatrix φ ε I J else 0‖ ≤
      ∑ I ∈ S, ∑ J ∈ S, K I J * |‖a I‖| * |‖b J‖| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
    dsimp [K]
    split_ifs
    · rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
      linarith
    · simp
  have hschur := schur_test_finset S K hK_nn hR hC (fun I ↦ ‖a I‖) (fun J ↦ ‖b J‖)
  have hsq : (∑ I ∈ S, ∑ J ∈ S, K I J * |‖a I‖| * |‖b J‖|) ≤
      C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
    have hrhs_nn : 0 ≤ C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
      have := disjointSchurConst_nonneg L₀; positivity
    have hsum_nn : 0 ≤ ∑ I ∈ S, ∑ J ∈ S, K I J * |‖a I‖| * |‖b J‖| :=
      Finset.sum_nonneg fun I hI ↦ Finset.sum_nonneg fun J hJ ↦ by
        have := hK_nn I hI J hJ; positivity
    have hsq_rhs : (C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2 =
        (C₀ * ∑ I ∈ S, ‖a I‖ ^ 2) * (C₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by
      have ha_nn : 0 ≤ ∑ I ∈ S, ‖a I‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb_nn : 0 ≤ ∑ J ∈ S, ‖b J‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc (C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2
          = C₀ ^ 2 * (Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2)) ^ 2 *
              (Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2 := by ring
        _ = C₀ ^ 2 * (∑ I ∈ S, ‖a I‖ ^ 2) * (∑ J ∈ S, ‖b J‖ ^ 2) := by
            rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
        _ = (C₀ * ∑ I ∈ S, ‖a I‖ ^ 2) * (C₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by ring
    nlinarith [hschur, hsq_rhs]
  exact htri.trans hsq

/-! ### 2. Nested remainder Schur bound ($k < l$, $I \subsetneq J$) -/

private lemma haarChild_eq_Ico (I J : ℤ × ℤ) :
    let m_c : ℤ := if dyadicSub I (J.1 - 1, 2 * J.2) then 2 * J.2 else 2 * J.2 + 1
    haarChild I J = dyadicIco (J.1 - 1) m_c := by
  dsimp only
  rw [haarChild_def]
  split_ifs <;> rfl

private lemma dyadicSub_child_of_lt {I J : ℤ × ℤ} (hlt : I.1 < J.1) (hsub : dyadicSub I J) :
    let m_c : ℤ := if dyadicSub I (J.1 - 1, 2 * J.2) then 2 * J.2 else 2 * J.2 + 1
    dyadicSub I (J.1 - 1, m_c) := by
  dsimp only
  split_ifs with hleft
  · exact hleft
  · have hsub' := dyadicSub_iff.mp hsub
    rcases dyadicIco_subset_child_of_lt hlt hsub' with hl | hr
    · exact (hleft (dyadicSub_iff.mpr hl)).elim
    · exact dyadicSub_iff.mpr hr

private lemma norm_haarMatrixNestedRem_le_split {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (_hR : 0 < R) {I J : ℤ × ℤ}
    (hlt : I.1 < J.1) (hsub : dyadicSub I J)
    (hJW : dyadicIco J.1 J.2 ⊆ Set.Icc (-R) R) :
    let d : ℕ := (J.1 - I.1).toNat
    let m_c : ℤ := if dyadicSub I (J.1 - 1, 2 * J.2) then 2 * J.2 else 2 * J.2 + 1
    let jL : ℕ := (I.2 - m_c * 2 ^ (d - 1)).toNat
    let jR : ℕ := ((m_c + 1) * 2 ^ (d - 1) - (I.2 + 1)).toNat
    let U : ℝ := 2 * Real.sqrt (1 + (L₀ : ℝ)) + 3
    let N₀ : ℕ := ⌈1 + (L₀ : ℝ)⌉₊
    ‖haarMatrixNestedRem φ ε R I J‖ ≤
      2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
        ((if jL < N₀ then U else 3 * (1 + (L₀ : ℝ)) * ((jL : ℝ)⁻¹)) +
          (if jR < N₀ then U else 3 * (1 + (L₀ : ℝ)) * ((jR : ℝ)⁻¹))) := by
  intro d m_c jL jR U N₀
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set u : ℝ := (m_c : ℝ) * (2 : ℝ) ^ (J.1 - 1)
  set v : ℝ := ((m_c : ℝ) + 1) * (2 : ℝ) ^ (J.1 - 1)
  have hch_eq : haarChild I J = dyadicIco (J.1 - 1) m_c := haarChild_eq_Ico I J
  have hsub_c : dyadicSub I (J.1 - 1, m_c) := dyadicSub_child_of_lt hlt hsub
  have hd1 : (J.1 - 1 - I.1).toNat = d - 1 := by dsimp [d]; omega
  have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
  have h2J : (0 : ℝ) < (2 : ℝ) ^ J.1 := zpow_pos two_pos J.1
  have hN₀_ge : L₁ ≤ (N₀ : ℝ) := Nat.le_ceil L₁
  have hsub_c' : dyadicIco I.1 I.2 ⊆ dyadicIco (J.1 - 1) m_c := dyadicSub_iff.mp hsub_c
  have hlo_int : m_c * 2 ^ (d - 1) ≤ I.2 := by
    have h := hsub_c.2.1; dsimp only at h; rw [hd1] at h; exact h
  have hhi_int : I.2 + 1 ≤ (m_c + 1) * 2 ^ (d - 1) := by
    have h := hsub_c.2.2; dsimp only at h; rw [hd1] at h; omega
  have hu_le : u ≤ (I.2 : ℝ) * (2 : ℝ) ^ I.1 := by
    have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco (J.1 - 1) m_c :=
      hsub_c' (by rw [dyadicIco_def, Set.mem_Ico]; exact ⟨le_rfl, by linarith⟩)
    exact hmem.1
  have hv_ge : ((I.2 : ℝ) + 1) * (2 : ℝ) ^ I.1 ≤ v := by
    have hhi' : (I.2 : ℝ) + 1 ≤ ((m_c : ℝ) + 1) * (2 : ℝ) ^ (d - 1) := by exact_mod_cast hhi_int
    dsimp [v]; rw [zpow_eq_pow_mul_zpow (show I.1 ≤ J.1 - 1 by omega), hd1]; nlinarith
  have hch_W : dyadicIco (J.1 - 1) m_c ⊆ Set.Icc (-R) R := by
    refine Subset.trans ?_ hJW; rw [dyadicIco_split J.1 J.2]
    dsimp [m_c]; split_ifs
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hu_ge_R : -R ≤ u := by
    have h2J1 : (0 : ℝ) < (2 : ℝ) ^ (J.1 - 1) := zpow_pos two_pos (J.1 - 1)
    exact (hch_W (by rw [dyadicIco_def, Set.mem_Ico]; exact ⟨le_rfl, by linarith⟩)).1
  have hv_le_R : v ≤ R := by
    by_contra hgt; push Not at hgt
    have h2J1 : (0 : ℝ) < (2 : ℝ) ^ (J.1 - 1) := zpow_pos two_pos (J.1 - 1)
    set x₀ : ℝ := max u ((R + v) / 2)
    have hx₀ : x₀ ∈ dyadicIco (J.1 - 1) m_c := by
      rw [dyadicIco_def, Set.mem_Ico]
      exact ⟨le_max_left _ _, max_lt (by dsimp [u, v]; linarith) (by linarith)⟩
    linarith [(hch_W hx₀).2, le_max_right u ((R + v) / 2)]
  set ThI : ℝ → ℂ := lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ))
  have hL : ∫⁻ x in Set.Icc (-R) u, ‖ThI x‖ₑ ≤
      ENNReal.ofReal ((if jL < N₀ then U else 3 * L₁ * ((jL : ℝ)⁻¹)) *
        Real.sqrt ((2 : ℝ) ^ I.1)) := by
    split_ifs with hj
    · exact lintegral_lipschitzCauchyOp_haarFun_Icc_univ_left hφ hε I.1 I.2 hu_ge_R hu_le
    · have hjge : N₀ ≤ jL := by omega
      have hjL_ge : L₁ ≤ (jL : ℝ) := hN₀_ge.trans (by exact_mod_cast hjge)
      have hjL_pos : (0 : ℝ) < (jL : ℝ) := lt_of_lt_of_le (by positivity) hjL_ge
      have hu_gap : (I.2 : ℝ) - (m_c : ℝ) * (2 : ℝ) ^ (d - 1) = (jL : ℝ) := by
        dsimp [jL]
        have h1 : I.2 - m_c * 2 ^ (d - 1) = ((I.2 - m_c * 2 ^ (d - 1)).toNat : ℤ) := by
          set P : ℤ := m_c * 2 ^ (d - 1); omega
        exact_mod_cast h1
      have hfar : u ≤ ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 - L₁ * (2 : ℝ) ^ I.1 := by
        dsimp [u]; rw [zpow_eq_pow_mul_zpow (show I.1 ≤ J.1 - 1 by omega), hd1]; nlinarith
      refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_left hφ hε I.1 I.2 hu_ge_R hfar).trans
        (ENNReal.ofReal_le_ofReal ?_)
      set c₀ : ℝ := ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1
      have hcu : (jL : ℝ) * (2 : ℝ) ^ I.1 ≤ c₀ - u := by
        dsimp [c₀, u]; rw [zpow_eq_pow_mul_zpow (show I.1 ≤ J.1 - 1 by omega), hd1]; nlinarith
      have hcu_pos : 0 < c₀ - u := lt_of_lt_of_le (by positivity) hcu
      have hcR_pos : 0 < c₀ - (-R) := lt_of_lt_of_le hcu_pos (by linarith)
      have hfrac : (u - (-R)) / ((c₀ - u) * (c₀ - (-R))) ≤ ((jL : ℝ) * (2 : ℝ) ^ I.1)⁻¹ := by
        calc (u - (-R)) / ((c₀ - u) * (c₀ - (-R)))
            ≤ (c₀ - (-R)) / ((c₀ - u) * (c₀ - (-R))) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (c₀ - u)⁻¹ := by field_simp [hcu_pos.ne', hcR_pos.ne']
          _ ≤ ((jL : ℝ) * (2 : ℝ) ^ I.1)⁻¹ := (inv_le_inv₀ hcu_pos (by positivity)).mpr hcu
      calc 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * (u - (-R)) /
              ((c₀ - u) * (c₀ - (-R)))
          = 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) *
              ((u - (-R)) / ((c₀ - u) * (c₀ - (-R)))) := by ring
        _ ≤ 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * ((jL : ℝ) * (2 : ℝ) ^ I.1)⁻¹ :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 3 * L₁ * (jL : ℝ)⁻¹ * Real.sqrt ((2 : ℝ) ^ I.1) := by
            field_simp [h2I.ne', hjL_pos.ne']
  have hR_int : ∫⁻ x in Set.Icc v R, ‖ThI x‖ₑ ≤
      ENNReal.ofReal ((if jR < N₀ then U else 3 * L₁ * ((jR : ℝ)⁻¹)) *
        Real.sqrt ((2 : ℝ) ^ I.1)) := by
    split_ifs with hj
    · exact lintegral_lipschitzCauchyOp_haarFun_Icc_univ_right hφ hε I.1 I.2 hv_ge hv_le_R
    · have hjge : N₀ ≤ jR := by omega
      have hjR_ge : L₁ ≤ (jR : ℝ) := hN₀_ge.trans (by exact_mod_cast hjge)
      have hjR_pos : (0 : ℝ) < (jR : ℝ) := lt_of_lt_of_le (by positivity) hjR_ge
      have hv_gap : ((m_c : ℝ) + 1) * (2 : ℝ) ^ (d - 1) - ((I.2 : ℝ) + 1) = (jR : ℝ) := by
        dsimp [jR]
        have h1 : (m_c + 1) * 2 ^ (d - 1) - (I.2 + 1) =
            (((m_c + 1) * 2 ^ (d - 1) - (I.2 + 1)).toNat : ℤ) := by
          set P : ℤ := (m_c + 1) * 2 ^ (d - 1); omega
        exact_mod_cast h1
      have hfar : ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1 + L₁ * (2 : ℝ) ^ I.1 ≤ v := by
        dsimp [v]; rw [zpow_eq_pow_mul_zpow (show I.1 ≤ J.1 - 1 by omega), hd1]; nlinarith
      refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_right hφ hε I.1 I.2 hfar hv_le_R).trans
        (ENNReal.ofReal_le_ofReal ?_)
      set c₀ : ℝ := ((I.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ I.1
      have hvc : (jR : ℝ) * (2 : ℝ) ^ I.1 ≤ v - c₀ := by
        dsimp [c₀, v]; rw [zpow_eq_pow_mul_zpow (show I.1 ≤ J.1 - 1 by omega), hd1]; nlinarith
      have hvc_pos : 0 < v - c₀ := lt_of_lt_of_le (by positivity) hvc
      have hRc_pos : 0 < R - c₀ := lt_of_lt_of_le hvc_pos (by linarith)
      have hfrac : (R - v) / ((v - c₀) * (R - c₀)) ≤ ((jR : ℝ) * (2 : ℝ) ^ I.1)⁻¹ := by
        calc (R - v) / ((v - c₀) * (R - c₀))
            ≤ (R - c₀) / ((v - c₀) * (R - c₀)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (v - c₀)⁻¹ := by field_simp [hvc_pos.ne', hRc_pos.ne']
          _ ≤ ((jR : ℝ) * (2 : ℝ) ^ I.1)⁻¹ := (inv_le_inv₀ hvc_pos (by positivity)).mpr hvc
      calc 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * (R - v) /
              ((v - c₀) * (R - c₀))
          = 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) *
              ((R - v) / ((v - c₀) * (R - c₀))) := by ring
        _ ≤ 3 * L₁ * (2 : ℝ) ^ I.1 * Real.sqrt ((2 : ℝ) ^ I.1) * ((jR : ℝ) * (2 : ℝ) ^ I.1)⁻¹ :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 3 * L₁ * (jR : ℝ)⁻¹ * Real.sqrt ((2 : ℝ) ^ I.1) := by
            field_simp [h2I.ne', hjR_pos.ne']
  have hWdiff_sub : Set.Icc (-R) R \ haarChild I J ⊆ Set.Icc (-R) u ∪ Set.Icc v R := by
    intro x hx
    rw [hch_eq, dyadicIco_def, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, not_and_or,
      not_le, not_lt] at hx
    rcases hx.2 with h1 | h2
    · exact Or.inl ⟨hx.1.1, h1.le⟩
    · exact Or.inr ⟨h2, hx.1.2⟩
  have hsib_sub : haarSibling I J ⊆ Set.Icc (-R) R \ haarChild I J := by
    intro x hx
    have hsubW : haarSibling I J ⊆ Set.Icc (-R) R := by
      refine Subset.trans ?_ hJW; rw [haarSibling_def, dyadicIco_split J.1 J.2]
      split_ifs
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    have hdisj : Disjoint (haarChild I J) (haarSibling I J) := by
      rw [haarChild_def, haarSibling_def]
      split_ifs
      · exact disjoint_dyadicIco_children J.1 J.2
      · exact (disjoint_dyadicIco_children J.1 J.2).symm
    exact ⟨hsubW hx, Set.disjoint_right.mp hdisj hx⟩
  set AL : ℝ := if jL < N₀ then U else 3 * L₁ * (jL : ℝ)⁻¹
  set AR : ℝ := if jR < N₀ then U else 3 * L₁ * (jR : ℝ)⁻¹
  have hAL_nn : 0 ≤ AL := by dsimp [AL]; split_ifs <;> positivity
  have hAR_nn : 0 ≤ AR := by dsimp [AR]; split_ifs <;> positivity
  have hdiff_int : ∫⁻ x in Set.Icc (-R) R \ haarChild I J, ‖ThI x‖ₑ ≤
      ENNReal.ofReal ((AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1)) := by
    calc ∫⁻ x in Set.Icc (-R) R \ haarChild I J, ‖ThI x‖ₑ
        ≤ ∫⁻ x in Set.Icc (-R) u ∪ Set.Icc v R, ‖ThI x‖ₑ := lintegral_mono_set hWdiff_sub
      _ ≤ (∫⁻ x in Set.Icc (-R) u, ‖ThI x‖ₑ) + ∫⁻ x in Set.Icc v R, ‖ThI x‖ₑ :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (AL * Real.sqrt ((2 : ℝ) ^ I.1)) +
            ENNReal.ofReal (AR * Real.sqrt ((2 : ℝ) ^ I.1)) := add_le_add hL hR_int
      _ = ENNReal.ofReal ((AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hsib_int : ∫⁻ x in haarSibling I J, ‖ThI x‖ₑ ≤
      ENNReal.ofReal ((AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1)) :=
    (lintegral_mono_set hsib_sub).trans hdiff_int
  have hsign_abs : |haarSign I J| = 1 := abs_haarSign I J
  have hsr : (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ * Real.sqrt ((2 : ℝ) ^ I.1) =
      (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
    rw [zpow_eq_pow_mul_zpow hlt.le, Real.sqrt_mul (by positivity), mul_inv, mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr h2I).ne', mul_one]
  have hen : ‖haarMatrixNestedRem φ ε R I J‖ₑ ≤
      ENNReal.ofReal (2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * (AL + AR)) := by
    rw [haarMatrixNestedRem_def, eNorm_mul]
    have hcoeff : ‖((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign_abs, one_mul,
        abs_of_nonneg (by positivity)]
    rw [hcoeff]
    have hsum_en : ‖-(∫ x in Set.Icc (-R) R \ haarChild I J, ThI x) -
          ∫ x in haarSibling I J, ThI x‖ₑ ≤
        (∫⁻ x in Set.Icc (-R) R \ haarChild I J, ‖ThI x‖ₑ) +
          ∫⁻ x in haarSibling I J, ‖ThI x‖ₑ := by
      calc ‖-(∫ x in Set.Icc (-R) R \ haarChild I J, ThI x) -
              ∫ x in haarSibling I J, ThI x‖ₑ
          ≤ ‖-(∫ x in Set.Icc (-R) R \ haarChild I J, ThI x)‖ₑ +
              ‖∫ x in haarSibling I J, ThI x‖ₑ := eNorm_sub_le
        _ = ‖∫ x in Set.Icc (-R) R \ haarChild I J, ThI x‖ₑ +
              ‖∫ x in haarSibling I J, ThI x‖ₑ := by rw [eNorm_neg]
        _ ≤ (∫⁻ x in Set.Icc (-R) R \ haarChild I J, ‖ThI x‖ₑ) +
              ∫⁻ x in haarSibling I J, ‖ThI x‖ₑ :=
            add_le_add (eNorm_integral_le_lintegral_eNorm _) (eNorm_integral_le_lintegral_eNorm _)
    calc ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
            ‖-(∫ x in Set.Icc (-R) R \ haarChild I J, ThI x) -
              ∫ x in haarSibling I J, ThI x‖ₑ
        ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
            (ENNReal.ofReal ((AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1)) +
              ENNReal.ofReal ((AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1))) :=
          mul_le_mul_right (hsum_en.trans (add_le_add hdiff_int hsib_int)) _
      _ = ENNReal.ofReal (2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * (AL + AR)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ *
                  ((AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1) + (AL + AR) * Real.sqrt ((2 : ℝ) ^ I.1))
              = 2 * ((Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ * Real.sqrt ((2 : ℝ) ^ I.1)) * (AL + AR) := by
                ring
            _ = 2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * (AL + AR) := by rw [hsr]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
  exact hen

private lemma norm_haarMatrixNestedRem_le_univ {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {I J : ℤ × ℤ}
    (hlt : I.1 < J.1) (hsub : dyadicSub I J)
    (hJW : dyadicIco J.1 J.2 ⊆ Set.Icc (-R) R) :
    ‖haarMatrixNestedRem φ ε R I J‖ ≤
      4 * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * (Real.sqrt ((2 : ℝ) ^ (J.1 - I.1).toNat))⁻¹ := by
  have h := norm_haarMatrixNestedRem_le_split hφ hε hR hlt hsub hJW
  dsimp only at h
  set m_c : ℤ := if dyadicSub I (J.1 - 1, 2 * J.2) then 2 * J.2 else 2 * J.2 + 1
  set jL : ℕ := (I.2 - m_c * 2 ^ ((J.1 - I.1).toNat - 1)).toNat
  set jR : ℕ := ((m_c + 1) * 2 ^ ((J.1 - I.1).toNat - 1) - (I.2 + 1)).toNat
  have hbranch : ∀ j : ℕ,
      (if j < ⌈1 + (L₀ : ℝ)⌉₊ then 2 * Real.sqrt (1 + (L₀ : ℝ)) + 3
        else 3 * (1 + (L₀ : ℝ)) * (j : ℝ)⁻¹) ≤ 2 * Real.sqrt (1 + (L₀ : ℝ)) + 3 := by
    intro j
    split_ifs with hj
    · exact le_rfl
    · have hjge : (1 + (L₀ : ℝ)) ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 + (L₀ : ℝ)⌉₊ ≤ j))
      have hjpos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le (by positivity) hjge
      have hdiv : (1 + (L₀ : ℝ)) * (j : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hjpos]; exact hjge
      nlinarith [Real.sqrt_nonneg (1 + (L₀ : ℝ))]
  have hsum := add_le_add (hbranch jL) (hbranch jR)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (show (0 : ℝ) ≤ 2 * (Real.sqrt ((2 : ℝ) ^ (J.1 - I.1).toNat))⁻¹ by positivity)
  linarith

private lemma col_sum_nested_child_fixed_scale {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (S : Finset (ℤ × ℤ)) (J : ℤ × ℤ)
    (hJW : dyadicIco J.1 J.2 ⊆ Set.Icc (-R) R) (d : ℕ) (hd : 1 ≤ d) (m_c : ℤ)
    (hmc : m_c = 2 * J.2 ∨ m_c = 2 * J.2 + 1) :
    ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicSub I (J.1 - 1, m_c)),
        ‖haarMatrixNestedRem φ ε R I J‖ ≤
      4 * ((⌈1 + (L₀ : ℝ)⌉₊ : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) +
        3 * (1 + (L₀ : ℝ))) * ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set N₀ : ℕ := ⌈L₁⌉₊
  set U : ℝ := 2 * Real.sqrt L₁ + 3
  have hN₀_pos : 1 ≤ N₀ := by
    have : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil L₁)
    exact_mod_cast (by linarith : (0 : ℝ) < N₀)
  set G := S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicSub I (J.1 - 1, m_c))
  have hsum_single : ∀ (jfn : ℤ × ℤ → ℕ),
      Set.InjOn jfn (G : Set (ℤ × ℤ)) →
      (∀ I ∈ G, jfn I < 2 ^ (d - 1)) →
      ∑ I ∈ G, (if jfn I < N₀ then U else 3 * L₁ * ((jfn I : ℝ)⁻¹)) ≤
        (N₀ : ℝ) * U + 3 * L₁ * (d : ℝ) := by
    intro jfn hinj hlt_pow
    rw [← Finset.sum_filter_add_sum_filter_not G (fun I ↦ jfn I < N₀)]
    have h1 : ∑ I ∈ G.filter (fun I ↦ jfn I < N₀),
        (if jfn I < N₀ then U else 3 * L₁ * ((jfn I : ℝ)⁻¹)) ≤ (N₀ : ℝ) * U := by
      have himg : (G.filter (fun I ↦ jfn I < N₀)).image jfn ⊆ Finset.range N₀ := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨I, hI, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hI).2
      have hcard : (G.filter (fun I ↦ jfn I < N₀)).card ≤ N₀ := by
        calc (G.filter (fun I ↦ jfn I < N₀)).card
            = ((G.filter (fun I ↦ jfn I < N₀)).image jfn).card :=
              (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
          _ ≤ (Finset.range N₀).card := Finset.card_le_card himg
          _ = N₀ := Finset.card_range N₀
      calc ∑ I ∈ G.filter (fun I ↦ jfn I < N₀),
              (if jfn I < N₀ then U else 3 * L₁ * ((jfn I : ℝ)⁻¹))
          = ∑ _ ∈ G.filter (fun I ↦ jfn I < N₀), U :=
            Finset.sum_congr rfl fun I hI ↦ by simp only [(Finset.mem_filter.mp hI).2, ↓reduceIte]
        _ = ((G.filter (fun I ↦ jfn I < N₀)).card : ℝ) * U := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N₀ : ℝ) * U := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have h2 : ∑ I ∈ G.filter (fun I ↦ ¬ jfn I < N₀),
        (if jfn I < N₀ then U else 3 * L₁ * ((jfn I : ℝ)⁻¹)) ≤ 3 * L₁ * (d : ℝ) := by
      have himg : (G.filter (fun I ↦ ¬ jfn I < N₀)).image jfn ⊆
          Finset.Ico (1 : ℕ) (2 ^ (d - 1)) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨I, hI, rfl⟩
        have hIG := (Finset.mem_filter.mp hI).1
        have hnot := (Finset.mem_filter.mp hI).2
        exact Finset.mem_Ico.mpr ⟨by omega, hlt_pow I hIG⟩
      calc ∑ I ∈ G.filter (fun I ↦ ¬ jfn I < N₀),
              (if jfn I < N₀ then U else 3 * L₁ * ((jfn I : ℝ)⁻¹))
          = ∑ I ∈ G.filter (fun I ↦ ¬ jfn I < N₀), (3 * L₁ * ((jfn I : ℝ)⁻¹)) :=
            Finset.sum_congr rfl fun I hI ↦ by simp only [(Finset.mem_filter.mp hI).2, ↓reduceIte]
        _ = 3 * L₁ * ∑ I ∈ G.filter (fun I ↦ ¬ jfn I < N₀), ((jfn I : ℝ)⁻¹) := by
            rw [← Finset.mul_sum]
        _ = 3 * L₁ * ∑ j ∈ (G.filter (fun I ↦ ¬ jfn I < N₀)).image jfn, ((j : ℝ)⁻¹) := by
            rw [Finset.sum_image (fun a ha b hb h ↦
              hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)]
        _ ≤ 3 * L₁ * ∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ (d - 1)), ((j : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) (by positivity)
        _ ≤ 3 * L₁ * ((d - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_dyadic_sum_le (d - 1)) (by positivity)
        _ ≤ 3 * L₁ * (d : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le d 1) (by positivity)
    linarith
  set jL : ℤ × ℤ → ℕ := fun I ↦ (I.2 - m_c * 2 ^ (d - 1)).toNat
  set jR : ℤ × ℤ → ℕ := fun I ↦ ((m_c + 1) * 2 ^ (d - 1) - (I.2 + 1)).toNat
  have hmc_eq : ∀ I ∈ G,
      (if dyadicSub I (J.1 - 1, 2 * J.2) then 2 * J.2 else 2 * J.2 + 1) = m_c := by
    intro I hI
    have hsub_mc := (Finset.mem_filter.mp hI).2.2
    rcases hmc with rfl | rfl
    · simp only [hsub_mc, ↓reduceIte]
    · have hnot : ¬ dyadicSub I (J.1 - 1, 2 * J.2) := by
        intro hl
        have hdisj := disjoint_dyadicIco_children J.1 J.2
        have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
          rw [dyadicIco_def, Set.mem_Ico]
          exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
        exact Set.disjoint_left.mp hdisj (dyadicSub_iff.mp hl hmem) (dyadicSub_iff.mp hsub_mc hmem)
      simp only [hnot, ↓reduceIte]
  have hpt : ∀ I ∈ G, ‖haarMatrixNestedRem φ ε R I J‖ ≤
      2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
        ((if jL I < N₀ then U else 3 * L₁ * ((jL I : ℝ)⁻¹)) +
          (if jR I < N₀ then U else 3 * L₁ * ((jR I : ℝ)⁻¹))) := by
    intro I hI
    have hspec := (Finset.mem_filter.mp hI).2
    have hlt : I.1 < J.1 := by omega
    have hsub_J : dyadicSub I J := by
      rw [dyadicSub_iff]
      refine (dyadicSub_iff.mp hspec.2).trans ?_
      rw [dyadicIco_split J.1 J.2]
      rcases hmc with rfl | rfl
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    have hd_eq : (J.1 - I.1).toNat = d := by omega
    have hbd := norm_haarMatrixNestedRem_le_split hφ hε hR hlt hsub_J hJW
    dsimp only at hbd
    rw [hd_eq, hmc_eq I hI] at hbd
    exact hbd
  set P : ℤ := m_c * 2 ^ (d - 1)
  set Q : ℤ := (m_c + 1) * 2 ^ (d - 1)
  have hQP : Q - P = (2 ^ (d - 1) : ℕ) := by
    dsimp [P, Q]; ring
  have hL_sum : ∑ I ∈ G, (if jL I < N₀ then U else 3 * L₁ * ((jL I : ℝ)⁻¹)) ≤
      (N₀ : ℝ) * U + 3 * L₁ * (d : ℝ) := by
    refine hsum_single jL ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1 := (Finset.mem_filter.mp hI₁).2
      have h2 := (Finset.mem_filter.mp hI₂).2
      have hd1 : (J.1 - 1 - I₁.1).toNat = d - 1 := by omega
      have hd2 : (J.1 - 1 - I₂.1).toNat = d - 1 := by omega
      have h1lo : P ≤ I₁.2 := by have h := h1.2.2.1; dsimp only at h; rw [hd1] at h; exact h
      have h2lo : P ≤ I₂.2 := by have h := h2.2.2.1; dsimp only at h; rw [hd2] at h; exact h
      dsimp [jL] at heq
      change (I₁.2 - P).toNat = (I₂.2 - P).toNat at heq
      exact Prod.ext (by omega) (by omega)
    · intro I hI
      have h1 := (Finset.mem_filter.mp hI).2
      have hd1 : (J.1 - 1 - I.1).toNat = d - 1 := by omega
      have hlo : P ≤ I.2 := by have h := h1.2.2.1; dsimp only at h; rw [hd1] at h; exact h
      have hhi : I.2 < Q := by have h := h1.2.2.2; dsimp only at h; rw [hd1] at h; exact h
      change (I.2 - P).toNat < 2 ^ (d - 1)
      omega
  have hR_sum : ∑ I ∈ G, (if jR I < N₀ then U else 3 * L₁ * ((jR I : ℝ)⁻¹)) ≤
      (N₀ : ℝ) * U + 3 * L₁ * (d : ℝ) := by
    refine hsum_single jR ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1 := (Finset.mem_filter.mp hI₁).2
      have h2 := (Finset.mem_filter.mp hI₂).2
      have hd1 : (J.1 - 1 - I₁.1).toNat = d - 1 := by omega
      have hd2 : (J.1 - 1 - I₂.1).toNat = d - 1 := by omega
      have h1hi : I₁.2 < Q := by have h := h1.2.2.2; dsimp only at h; rw [hd1] at h; exact h
      have h2hi : I₂.2 < Q := by have h := h2.2.2.2; dsimp only at h; rw [hd2] at h; exact h
      dsimp [jR] at heq
      change (Q - (I₁.2 + 1)).toNat = (Q - (I₂.2 + 1)).toNat at heq
      exact Prod.ext (by omega) (by omega)
    · intro I hI
      have h1 := (Finset.mem_filter.mp hI).2
      have hd1 : (J.1 - 1 - I.1).toNat = d - 1 := by omega
      have hlo : P ≤ I.2 := by have h := h1.2.2.1; dsimp only at h; rw [hd1] at h; exact h
      have hhi : I.2 < Q := by have h := h1.2.2.2; dsimp only at h; rw [hd1] at h; exact h
      change (Q - (I.2 + 1)).toNat < 2 ^ (d - 1)
      omega
  have hmul_le : (N₀ : ℝ) * U + 3 * L₁ * (d : ℝ) ≤ ((N₀ : ℝ) * U + 3 * L₁) * ((d : ℝ) + 1) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [show (0 : ℝ) ≤ (N₀ : ℝ) * U by positivity, show (0 : ℝ) ≤ 3 * L₁ by positivity]
  calc ∑ I ∈ G, ‖haarMatrixNestedRem φ ε R I J‖
      ≤ ∑ I ∈ G, 2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
          ((if jL I < N₀ then U else 3 * L₁ * ((jL I : ℝ)⁻¹)) +
            (if jR I < N₀ then U else 3 * L₁ * ((jR I : ℝ)⁻¹))) :=
        Finset.sum_le_sum hpt
    _ = 2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
          ((∑ I ∈ G, (if jL I < N₀ then U else 3 * L₁ * ((jL I : ℝ)⁻¹))) +
            ∑ I ∈ G, (if jR I < N₀ then U else 3 * L₁ * ((jR I : ℝ)⁻¹))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * (2 * ((N₀ : ℝ) * U + 3 * L₁ * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 4 * (((N₀ : ℝ) * U + 3 * L₁) * ((d : ℝ) + 1)) * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ := by
        have := mul_le_mul_of_nonneg_left hmul_le
          (show (0 : ℝ) ≤ 4 * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ by positivity)
        linarith
    _ ≤ 4 * ((N₀ : ℝ) * U + 3 * L₁) * ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by
        have := mul_le_mul_of_nonneg_left (inv_sqrt_two_pow_le d)
          (show (0 : ℝ) ≤ 4 * ((N₀ : ℝ) * U + 3 * L₁) * ((d : ℝ) + 1) by positivity)
        linarith

/-- Uniform scale-independent Schur constant for nested off-paraproduct remainders. -/
noncomputable def nestedSchurConst (L₀ : ℝ≥0) : ℝ :=
  128 * ((⌈1 + (L₀ : ℝ)⌉₊ : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) + 3 * (1 + (L₀ : ℝ)))

theorem nestedSchurConst_nonneg (L₀ : ℝ≥0) : 0 ≤ nestedSchurConst L₀ := by
  unfold nestedSchurConst; positivity

/-- Uniform Schur-test bound for the nested remainder matrix `haarMatrixNestedRem` over all
strictly nested pairs $I \subsetneq J$ in a finite set $S$ supported inside $[-R, R]$. -/
theorem sum_nested_rem_haarMatrix_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (S : Finset (ℤ × ℤ))
    (hSW : ∀ q ∈ S, dyadicIco q.1 q.2 ⊆ Set.Icc (-R) R) (a b : ℤ × ℤ → ℂ) :
    ‖∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * haarMatrixNestedRem φ ε R I J else 0‖ ≤
      nestedSchurConst L₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
  set K : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun I J ↦
    if I.1 < J.1 ∧ dyadicSub I J then ‖haarMatrixNestedRem φ ε R I J‖ else 0
  set C₀ : ℝ := nestedSchurConst L₀
  have hK_nn : ∀ I ∈ S, ∀ J ∈ S, 0 ≤ K I J := fun I _ J _ ↦ by
    dsimp [K]; split_ifs; exacts [norm_nonneg _, le_rfl]
  set D : ℕ := (S ×ˢ S).sup (fun p ↦ (p.2.1 - p.1.1).toNat) + 1
  have hR_bd : ∀ I ∈ S, ∑ J ∈ S, K I J ≤ C₀ := by
    intro I hI
    have hle : ∑ J ∈ S, K I J ≤
        ∑ d ∈ Finset.range D,
          ∑ J ∈ S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J),
            ‖haarMatrixNestedRem φ ε R I J‖ := by
      rw [← Finset.sum_biUnion]
      · rw [show ∑ J ∈ S, K I J =
            ∑ J ∈ S.filter (fun J ↦ I.1 < J.1 ∧ dyadicSub I J),
              ‖haarMatrixNestedRem φ ε R I J‖ from (Finset.sum_filter _ _).symm]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro J hJ
        have hJS := (Finset.mem_filter.mp hJ).1
        have hspec := (Finset.mem_filter.mp hJ).2
        refine Finset.mem_biUnion.mpr ⟨(J.1 - I.1).toNat, ?_, ?_⟩
        · have hmem : (I, J) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hI, hJS⟩
          have hsup := Finset.le_sup (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ (p.2.1 - p.1.1).toNat) hmem
          exact Finset.mem_range.mpr (by dsimp only at hsup; omega)
        · exact Finset.mem_filter.mpr ⟨hJS, by have := hspec.1; omega, hspec⟩
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro J h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1
        have e2 := (Finset.mem_filter.mp h2).2.1
        exact hne (by omega)
    set U : ℝ := 2 * Real.sqrt (1 + (L₀ : ℝ)) + 3
    have hterm : ∀ d ∈ Finset.range D,
        ∑ J ∈ S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J),
          ‖haarMatrixNestedRem φ ε R I J‖ ≤ 4 * U * (3 / 4 : ℝ) ^ d := by
      intro d _
      set Fd := S.filter (fun J ↦ J.1 = I.1 + (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J)
      have hcard : Fd.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun J₁ hJ₁ J₂ hJ₂ ↦ ?_
        have s1 := (Finset.mem_filter.mp hJ₁).2
        have s2 := (Finset.mem_filter.mp hJ₂).2
        have heq1 : J₁.1 = J₂.1 := by omega
        have heq2 : J₁.2 = J₂.2 := by
          by_contra hne
          have hdisj := disjoint_dyadicIco_of_ne (k := J₁.1) hne
          have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
            rw [dyadicIco_def, Set.mem_Ico]
            exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
          have h1m := dyadicSub_iff.mp s1.2.2 hmem
          have h2m := dyadicSub_iff.mp s2.2.2 hmem
          rw [← heq1] at h2m
          exact Set.disjoint_left.mp hdisj h1m h2m
        exact Prod.ext heq1 heq2
      calc ∑ J ∈ Fd, ‖haarMatrixNestedRem φ ε R I J‖
          ≤ ∑ _ ∈ Fd, (4 * U * (3 / 4 : ℝ) ^ d) := by
            refine Finset.sum_le_sum fun J hJ ↦ ?_
            have hJS := (Finset.mem_filter.mp hJ).1
            have s := (Finset.mem_filter.mp hJ).2
            have hd_eq : (J.1 - I.1).toNat = d := by omega
            refine (norm_haarMatrixNestedRem_le_univ hφ hε hR s.2.1 s.2.2 (hSW J hJS)).trans ?_
            rw [hd_eq]
            exact mul_le_mul_of_nonneg_left (inv_sqrt_two_pow_le d) (by positivity)
        _ = (Fd.card : ℝ) * (4 * U * (3 / 4 : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (4 * U * (3 / 4 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 4 * U * (3 / 4 : ℝ) ^ d := one_mul _
    calc ∑ J ∈ S, K I J
        ≤ ∑ d ∈ Finset.range D, (4 * U * (3 / 4 : ℝ) ^ d) :=
          hle.trans (Finset.sum_le_sum hterm)
      _ ≤ ∑ d ∈ Finset.range D, (4 * U * (((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d)) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
          nlinarith [show (0 : ℝ) ≤ 4 * U * (3 / 4 : ℝ) ^ d by positivity]
      _ = 4 * U * ∑ d ∈ Finset.range D, ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by rw [← Finset.mul_sum]
      _ ≤ 4 * U * 16 := mul_le_mul_of_nonneg_left (sum_succ_mul_three_quarters_le D) (by positivity)
      _ ≤ C₀ := by
          have hN1 : (1 : ℝ) ≤ (⌈1 + (L₀ : ℝ)⌉₊ : ℝ) := by
            have : (1 : ℝ) ≤ 1 + (L₀ : ℝ) := by simp
            exact this.trans (Nat.le_ceil _)
          dsimp [C₀, nestedSchurConst, U]
          nlinarith [show (0 : ℝ) ≤ 2 * Real.sqrt (1 + (L₀ : ℝ)) + 3 by positivity,
            show (0 : ℝ) ≤ 3 * (1 + (L₀ : ℝ)) by positivity]
  have hC_bd : ∀ J ∈ S, ∑ I ∈ S, K I J ≤ C₀ := by
    intro J hJ
    have hle : ∑ I ∈ S, K I J ≤
        ∑ d ∈ Finset.range D,
          ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J),
            ‖haarMatrixNestedRem φ ε R I J‖ := by
      rw [← Finset.sum_biUnion]
      · rw [show ∑ I ∈ S, K I J =
            ∑ I ∈ S.filter (fun I ↦ I.1 < J.1 ∧ dyadicSub I J),
              ‖haarMatrixNestedRem φ ε R I J‖ from (Finset.sum_filter _ _).symm]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro I hI
        have hIS := (Finset.mem_filter.mp hI).1
        have hspec := (Finset.mem_filter.mp hI).2
        refine Finset.mem_biUnion.mpr ⟨(J.1 - I.1).toNat, ?_, ?_⟩
        · have hmem : (I, J) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hIS, hJ⟩
          have hsup := Finset.le_sup (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ (p.2.1 - p.1.1).toNat) hmem
          exact Finset.mem_range.mpr (by dsimp only at hsup; omega)
        · exact Finset.mem_filter.mpr ⟨hIS, by have := hspec.1; omega, hspec⟩
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro I h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1
        have e2 := (Finset.mem_filter.mp h2).2.1
        exact hne (by omega)
    set B : ℝ := 8 * ((⌈1 + (L₀ : ℝ)⌉₊ : ℝ) * (2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) +
      3 * (1 + (L₀ : ℝ)))
    have hterm : ∀ d ∈ Finset.range D,
        ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J),
          ‖haarMatrixNestedRem φ ε R I J‖ ≤ B * (((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d) := by
      intro d _
      by_cases hd0 : d = 0
      · subst hd0
        have hemp : S.filter (fun I ↦ I.1 = J.1 - ((0 : ℕ) : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J) =
            ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro I _; omega
        rw [hemp, Finset.sum_empty]; positivity
      · have hd1 : 1 ≤ d := by omega
        set G_left := S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicSub I (J.1 - 1, 2 * J.2))
        set G_right := S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ dyadicSub I (J.1 - 1, 2 * J.2 + 1))
        have hsubLR : S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J) ⊆
            G_left ∪ G_right := by
          intro I hI
          have hIS := (Finset.mem_filter.mp hI).1
          have s := (Finset.mem_filter.mp hI).2
          rw [Finset.mem_union]
          rcases dyadicIco_subset_child_of_lt s.2.1 (dyadicSub_iff.mp s.2.2) with hl | hr
          · exact Or.inl (Finset.mem_filter.mpr ⟨hIS, s.1, dyadicSub_iff.mpr hl⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hIS, s.1, dyadicSub_iff.mpr hr⟩)
        calc ∑ I ∈ S.filter (fun I ↦ I.1 = J.1 - (d : ℤ) ∧ I.1 < J.1 ∧ dyadicSub I J),
                ‖haarMatrixNestedRem φ ε R I J‖
            ≤ ∑ I ∈ G_left ∪ G_right, ‖haarMatrixNestedRem φ ε R I J‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubLR (fun _ _ _ ↦ norm_nonneg _)
          _ ≤ (∑ I ∈ G_left, ‖haarMatrixNestedRem φ ε R I J‖) +
                ∑ I ∈ G_right, ‖haarMatrixNestedRem φ ε R I J‖ :=
              sum_union_le_add (fun _ ↦ norm_nonneg _)
          _ ≤ B * (((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d) := by
              have hL := col_sum_nested_child_fixed_scale hφ hε hR S J (hSW J hJ) d hd1 (2 * J.2)
                (Or.inl rfl)
              have hR' := col_sum_nested_child_fixed_scale hφ hε hR S J (hSW J hJ) d hd1
                (2 * J.2 + 1) (Or.inr rfl)
              dsimp [B]; linarith
    calc ∑ I ∈ S, K I J
        ≤ ∑ d ∈ Finset.range D, (B * (((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d)) :=
          hle.trans (Finset.sum_le_sum hterm)
      _ = B * ∑ d ∈ Finset.range D, ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d := by rw [← Finset.mul_sum]
      _ ≤ B * 16 := mul_le_mul_of_nonneg_left (sum_succ_mul_three_quarters_le D) (by positivity)
      _ = C₀ := by dsimp [C₀, B, nestedSchurConst]; ring
  have htri : ‖∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * haarMatrixNestedRem φ ε R I J else 0‖ ≤
      ∑ I ∈ S, ∑ J ∈ S, K I J * |‖a I‖| * |‖b J‖| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
    dsimp [K]
    split_ifs
    · rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
      linarith
    · simp
  have hschur := schur_test_finset S K hK_nn hR_bd hC_bd (fun I ↦ ‖a I‖) (fun J ↦ ‖b J‖)
  have hsq : (∑ I ∈ S, ∑ J ∈ S, K I J * |‖a I‖| * |‖b J‖|) ≤
      C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
    have hrhs_nn : 0 ≤ C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
      have := nestedSchurConst_nonneg L₀; positivity
    have hsum_nn : 0 ≤ ∑ I ∈ S, ∑ J ∈ S, K I J * |‖a I‖| * |‖b J‖| :=
      Finset.sum_nonneg fun I hI ↦ Finset.sum_nonneg fun J hJ ↦ by
        have := hK_nn I hI J hJ; positivity
    have hsq_rhs : (C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2 =
        (C₀ * ∑ I ∈ S, ‖a I‖ ^ 2) * (C₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by
      have ha_nn : 0 ≤ ∑ I ∈ S, ‖a I‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb_nn : 0 ≤ ∑ J ∈ S, ‖b J‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc (C₀ * Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2
          = C₀ ^ 2 * (Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2)) ^ 2 *
              (Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2 := by ring
        _ = C₀ ^ 2 * (∑ I ∈ S, ‖a I‖ ^ 2) * (∑ J ∈ S, ‖b J‖ ^ 2) := by
            rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
        _ = (C₀ * ∑ I ∈ S, ‖a I‖ ^ 2) * (C₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by ring
    nlinarith [hschur, hsq_rhs]
  exact htri.trans hsq

end Complex
