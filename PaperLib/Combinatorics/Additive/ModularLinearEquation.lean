module

public import PaperLib.Combinatorics.Additive.BohrSliceLocalization

import PaperLib.Combinatorics.Additive.BohrAlmostPeriodicity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polylogarithmic Counting for Translation-Invariant Linear Equations on Prime `ZMod p`

This module combines multi-scale regular Bohr-set slice localization
(`ZMod.exists_simultaneous_bohr_slices_or_increment`), Croot--Sisask and relative Chang `L^∞`
almost-periodicity of three-set convolutions (`ZMod.exists_regular_bohrSet_threeSetConv_sub_le`),
and the Schoen--Sisask heavy-sumset win--win dichotomy to prove a quasi-polynomial lower bound on
the number of solutions to any translation-invariant linear equation in `s ≥ 5` variables over
prime cyclic groups `ZMod p`:

1. **Single-step Schoen--Sisask dichotomy**: on any regular Bohr set `bohrSet p Γ₀ ρ₀`, either the
   heavy sumset `L` yields `≥ (α ^ s / 2 ^ (s + 4)) * |B_rem| ^ (s - 1)` solutions, or three-set
   convolution almost-periodicity produces a regular refined Bohr set with relative density at
   least `(1 + 1 / (50 * s)) * α`.
2. **Iterative density-increment termination
   (`ZMod.exp_neg_polylog_mul_pow_le_linEqSolCount`)**: terminates in `O(s * log (4 / α₀))` steps,
   yielding `exp (-10 ^ 43 * B_coeff ^ 5 * (log (4 / α₀)) ^ 15) * p ^ (s - 1) ≤ linEqSolCount c A₀`.

## Main declarations

* `ZMod.exp_neg_polylog_mul_pow_le_linEqSolCount`: quasi-polynomial lower bound on solutions to
  translation-invariant linear equations in `s ≥ 5` variables on prime `ZMod p`.
-/

public section

open scoped BigOperators

namespace ZMod

section SchoenSisaskDichotomy

private lemma card_image_mul {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    (S : Finset (ZMod p)) :
    (S.image (u * ·)).card = S.card :=
  Finset.card_image_of_injective S (mul_right_injective₀ hu)

private lemma schoen_sisask_radius_losses {s M_prod d₀ : ℕ} (hs : 5 ≤ s) (hM_pos : 1 ≤ M_prod)
    {ρ₀ α ρ ρ₁ ρ₂ ρ_rem : ℝ}
    (hρ₀ : 0 < ρ₀) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ_lo : α / (200000 * (s : ℝ) * ((d₀ : ℝ) + 1)) * ρ₀ / (M_prod : ℝ) / 2 ≤ ρ)
    (hρ₁_lo : α / (200000 * (s : ℝ) * ((d₀ : ℝ) + 1)) * ρ / 2 ≤ ρ₁)
    (hρ₂_lo : α / (200000 * (s : ℝ) * ((d₀ : ℝ) + 1)) * ρ₁ / 2 ≤ ρ₂)
    (hρ_rem_lo : α / (200000 * (s : ℝ) * ((d₀ : ℝ) + 1)) * ρ / (s : ℝ) / 2 ≤ ρ_rem)
    (hρ_rem_hi : ρ_rem ≤ α / (200000 * (s : ℝ) * ((d₀ : ℝ) + 1)) * ρ / (s : ℝ)) :
    let L := Real.log (4 / α)
    let B_coeff : ℝ := (s : ℝ) + (M_prod : ℝ)
    let κ : ℝ := α / (200000 * (s : ℝ) * ((d₀ : ℝ) + 1))
    let loss := Real.exp (-2 * 10 ^ 11 * B_coeff * ((d₀ : ℝ) + 1) * L ^ 4)
    loss * ρ₀ ≤
      min (min ρ₁ ρ_rem)
        (min (κ * ρ / 2) (Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ / ((d₀ : ℝ) + 1))) := by
  intro L B_coeff κ loss
  have hL_gt1 : 1 < L := by
    have h4 : (4 : ℝ) ≤ 4 / α := (le_div_iff₀ hα0).mpr (by linarith)
    have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) h4]
  have hL4_gt1 : 1 < L ^ 4 := one_lt_pow₀ hL_gt1 (by norm_num)
  have hM_real : (1 : ℝ) ≤ (M_prod : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hBc_ge6 : 6 ≤ B_coeff := by dsimp only [B_coeff]; linarith
  have hκ_pos : 0 < κ := by positivity
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hρ_rem_le_ρ₁ : ρ_rem ≤ ρ₁ := by
    have : κ * ρ / (s : ℝ) ≤ κ * ρ / 2 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_two (by linarith)
    linarith
  set d1 : ℝ := (d₀ : ℝ) + 1
  have hd1_ge1 : 1 ≤ d1 := by dsimp only [d1]; linarith [Nat.cast_nonneg (α := ℝ) d₀]
  have hBd1_ge6 : 6 ≤ B_coeff * d1 := by nlinarith
  have hBdl_ge6 : 6 ≤ B_coeff * d1 * L ^ 4 := by
    calc (6 : ℝ) = 6 * 1 := by ring
      _ ≤ (B_coeff * d1) * L ^ 4 := mul_le_mul hBd1_ge6 hL4_gt1.le zero_le_one (by positivity)
      _ = B_coeff * d1 * L ^ 4 := by ring
  have hL_le4 : L ≤ L ^ 4 := by simpa using pow_le_pow_right₀ hL_gt1.le (by norm_num : 1 ≤ 4)
  have hα_exp : Real.exp (-L ^ 4) ≤ α := by
    have hα_eq : α = 4 * Real.exp (-L) := by
      rw [Real.exp_neg, show L = Real.log (4 / α) from rfl,
        Real.exp_log (by positivity : 0 < 4 / α), inv_div]; field_simp [hα0.ne']
    rw [hα_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -L ^ 4 ≤ -L), Real.exp_pos (-L ^ 4)]
  have hκ_exp : Real.exp (-300000 * B_coeff * d1 * L ^ 4) ≤ κ := by
    have hden : 200000 * (s : ℝ) * d1 ≤ Real.exp (200000 * B_coeff * d1 * L ^ 4) := by
      have h1 : 200000 * (s : ℝ) * d1 ≤ 200000 * B_coeff * d1 * L ^ 4 := by
        have : (s : ℝ) ≤ B_coeff := by dsimp only [B_coeff]; linarith
        calc 200000 * (s : ℝ) * d1 ≤ 200000 * B_coeff * d1 * 1 := by nlinarith
          _ ≤ 200000 * B_coeff * d1 * L ^ 4 :=
              mul_le_mul_of_nonneg_left hL4_gt1.le (by positivity)
      linarith [Real.add_one_le_exp (200000 * B_coeff * d1 * L ^ 4)]
    dsimp only [κ]
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-300000 * B_coeff * d1 * L ^ 4) * (200000 * (s : ℝ) * d1)
        ≤ Real.exp (-300000 * B_coeff * d1 * L ^ 4) *
            Real.exp (200000 * B_coeff * d1 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
      _ = Real.exp (-100000 * B_coeff * d1 * L ^ 4) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-L ^ 4) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [hBd1_ge6, hL4_gt1.le]
      _ ≤ α := hα_exp
  have hρ_exp : Real.exp (-400000 * B_coeff * d1 * L ^ 4) * ρ₀ ≤ ρ := by
    have h2M : 2 * (M_prod : ℝ) ≤ Real.exp (2 * B_coeff * d1 * L ^ 4) := by
      have : 2 * (M_prod : ℝ) ≤ 2 * B_coeff * d1 * L ^ 4 := by
        have hM_le : (M_prod : ℝ) ≤ B_coeff := by dsimp only [B_coeff]; linarith
        calc 2 * (M_prod : ℝ) ≤ 2 * B_coeff * 1 * 1 := by linarith
          _ ≤ 2 * B_coeff * d1 * L ^ 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hd1_ge1 (by positivity)) hL4_gt1.le
                zero_le_one (by positivity)
      linarith [Real.add_one_le_exp (2 * B_coeff * d1 * L ^ 4)]
    have hlo : κ * ρ₀ / (2 * (M_prod : ℝ)) ≤ ρ := by
      have : κ * ρ₀ / (M_prod : ℝ) / 2 = κ * ρ₀ / (2 * (M_prod : ℝ)) := by ring
      linarith
    refine le_trans ?_ hlo
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-400000 * B_coeff * d1 * L ^ 4) * ρ₀ * (2 * (M_prod : ℝ))
        ≤ (Real.exp (-400000 * B_coeff * d1 * L ^ 4) * ρ₀) *
            Real.exp (2 * B_coeff * d1 * L ^ 4) :=
          mul_le_mul_of_nonneg_left h2M (by positivity)
      _ = (Real.exp (-400000 * B_coeff * d1 * L ^ 4) *
            Real.exp (2 * B_coeff * d1 * L ^ 4)) * ρ₀ := by ring
      _ = Real.exp (-399998 * B_coeff * d1 * L ^ 4) * ρ₀ := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-300000 * B_coeff * d1 * L ^ 4) * ρ₀ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hρ₀.le
          have : -399998 * (B_coeff * d1 * L ^ 4) ≤ -300000 * (B_coeff * d1 * L ^ 4) :=
            by linarith [hBdl_ge6]
          linarith [show -399998 * B_coeff * d1 * L ^ 4 =
              -399998 * (B_coeff * d1 * L ^ 4) by ring,
            show -300000 * B_coeff * d1 * L ^ 4 =
              -300000 * (B_coeff * d1 * L ^ 4) by ring]
      _ ≤ κ * ρ₀ := mul_le_mul_of_nonneg_right hκ_exp hρ₀.le
  have hρ_rem_exp : loss * ρ₀ ≤ ρ_rem := by
    have h2s : 2 * (s : ℝ) ≤ Real.exp (2 * B_coeff * d1 * L ^ 4) := by
      have : 2 * (s : ℝ) ≤ 2 * B_coeff * d1 * L ^ 4 := by
        have hs_le : (s : ℝ) ≤ B_coeff := by dsimp only [B_coeff]; linarith
        calc 2 * (s : ℝ) ≤ 2 * B_coeff * 1 * 1 := by linarith
          _ ≤ 2 * B_coeff * d1 * L ^ 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hd1_ge1 (by positivity)) hL4_gt1.le
                zero_le_one (by positivity)
      linarith [Real.add_one_le_exp (2 * B_coeff * d1 * L ^ 4)]
    have hlo : κ * ρ / (2 * (s : ℝ)) ≤ ρ_rem := by
      have : κ * ρ / (s : ℝ) / 2 = κ * ρ / (2 * (s : ℝ)) := by ring
      linarith
    refine le_trans ?_ hlo
    rw [le_div_iff₀ (by positivity)]
    have hkp : Real.exp (-700000 * B_coeff * d1 * L ^ 4) * ρ₀ ≤ κ * ρ := by
      calc Real.exp (-700000 * B_coeff * d1 * L ^ 4) * ρ₀
          = Real.exp (-300000 * B_coeff * d1 * L ^ 4) *
              (Real.exp (-400000 * B_coeff * d1 * L ^ 4) * ρ₀) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ κ * ρ := mul_le_mul hκ_exp hρ_exp (by positivity) hκ_pos.le
    calc loss * ρ₀ * (2 * (s : ℝ))
        ≤ (loss * ρ₀) * Real.exp (2 * B_coeff * d1 * L ^ 4) :=
          mul_le_mul_of_nonneg_left h2s (mul_nonneg (Real.exp_pos _).le hρ₀.le)
      _ = loss * Real.exp (2 * B_coeff * d1 * L ^ 4) * ρ₀ := by ring
      _ = Real.exp ((-2 * 10 ^ 11 + 2) * B_coeff * d1 * L ^ 4) * ρ₀ := by
          dsimp only [loss]; rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-700000 * B_coeff * d1 * L ^ 4) * ρ₀ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hρ₀.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (by positivity))
            (by positivity)
      _ ≤ κ * ρ := hkp
  have hρ₂_exp : Real.exp (-10 ^ 7 * B_coeff * d1 * L ^ 4) * ρ₀ ≤ ρ₂ := by
    have hlo : κ * (κ * ρ / 2) / 2 ≤ ρ₂ := by
      linarith [mul_le_mul_of_nonneg_left hρ₁_lo hκ_pos.le]
    refine le_trans ?_ hlo
    have h4_exp : (4 : ℝ) ≤ Real.exp (4 * B_coeff * d1 * L ^ 4) := by
      have h4_le : (4 : ℝ) ≤ 4 * B_coeff * d1 * L ^ 4 := by
        linarith [hBdl_ge6, show 4 * B_coeff * d1 * L ^ 4 = 4 * (B_coeff * d1 * L ^ 4) by ring]
      linarith [Real.add_one_le_exp (4 * B_coeff * d1 * L ^ 4)]
    have hk2p : Real.exp (-1000000 * B_coeff * d1 * L ^ 4) * ρ₀ ≤ κ * κ * ρ := by
      calc Real.exp (-1000000 * B_coeff * d1 * L ^ 4) * ρ₀
          = Real.exp (-300000 * B_coeff * d1 * L ^ 4) *
              (Real.exp (-300000 * B_coeff * d1 * L ^ 4) *
                (Real.exp (-400000 * B_coeff * d1 * L ^ 4) * ρ₀)) := by
            rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ κ * (κ * ρ) :=
            mul_le_mul hκ_exp (mul_le_mul hκ_exp hρ_exp (by positivity) hκ_pos.le)
              (by positivity) hκ_pos.le
        _ = κ * κ * ρ := (mul_assoc _ _ _).symm
    rw [show κ * (κ * ρ / 2) / 2 = κ * κ * ρ / 4 by ring, le_div_iff₀ (by norm_num)]
    calc Real.exp (-10 ^ 7 * B_coeff * d1 * L ^ 4) * ρ₀ * 4
        ≤ (Real.exp (-10 ^ 7 * B_coeff * d1 * L ^ 4) * ρ₀) *
            Real.exp (4 * B_coeff * d1 * L ^ 4) :=
          mul_le_mul_of_nonneg_left h4_exp (by positivity)
      _ = Real.exp (-10 ^ 7 * B_coeff * d1 * L ^ 4) *
            Real.exp (4 * B_coeff * d1 * L ^ 4) * ρ₀ := by ring
      _ = Real.exp ((-10 ^ 7 + 4) * B_coeff * d1 * L ^ 4) * ρ₀ := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-1000000 * B_coeff * d1 * L ^ 4) * ρ₀ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hρ₀.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (by positivity))
            (by positivity)
      _ ≤ κ * κ * ρ := hk2p
  have hchang_exp : loss * ρ₀ ≤ Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ / d1 := by
    have hd1_exp : d1 ≤ Real.exp (B_coeff * d1 * L ^ 4) := by
      have : d1 ≤ B_coeff * d1 * L ^ 4 := by
        calc d1 = 1 * d1 * 1 := by ring
          _ ≤ B_coeff * d1 * L ^ 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                hL4_gt1.le zero_le_one (by positivity)
      linarith [Real.add_one_le_exp (B_coeff * d1 * L ^ 4)]
    rw [le_div_iff₀ (by positivity)]
    calc loss * ρ₀ * d1
        ≤ (loss * ρ₀) * Real.exp (B_coeff * d1 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hd1_exp (mul_nonneg (Real.exp_pos _).le hρ₀.le)
      _ = loss * Real.exp (B_coeff * d1 * L ^ 4) * ρ₀ := by ring
      _ = Real.exp ((-2 * 10 ^ 11 + 1) * B_coeff * d1 * L ^ 4) * ρ₀ := by
          dsimp only [loss]; rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-10 ^ 11 * L ^ 4) *
            (Real.exp (-10 ^ 7 * B_coeff * d1 * L ^ 4) * ρ₀) := by
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hρ₀.le
          have h1 : (-2 * 10 ^ 11 + 1 : ℝ) * (B_coeff * d1) ≤
              -10 ^ 11 + (-10 ^ 7) * (B_coeff * d1) :=
            by linarith [hBd1_ge6]
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ L ^ 4)
          linarith [show ((-2 * 10 ^ 11 + 1 : ℝ) * (B_coeff * d1)) * L ^ 4 =
              (-2 * 10 ^ 11 + 1) * B_coeff * d1 * L ^ 4 by ring,
            show (-10 ^ 11 + (-10 ^ 7) * (B_coeff * d1)) * L ^ 4 =
              -10 ^ 11 * L ^ 4 + -10 ^ 7 * B_coeff * d1 * L ^ 4 by ring]
      _ ≤ Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ :=
          mul_le_mul_of_nonneg_left hρ₂_exp (Real.exp_pos _).le
  have hmin1 : loss * ρ₀ ≤ min ρ₁ ρ_rem := le_min (hρ_rem_exp.trans hρ_rem_le_ρ₁) hρ_rem_exp
  have hmin2 : loss * ρ₀ ≤
      min (κ * ρ / 2) (Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ / d1) := by
    refine le_min ?_ hchang_exp
    have : ρ_rem ≤ κ * ρ / 2 :=
      hρ_rem_hi.trans (div_le_div_of_nonneg_left (by positivity) zero_lt_two (by linarith))
    exact hρ_rem_exp.trans this
  exact le_min hmin1 hmin2

private lemma schoen_sisask_increment_of_small_popular {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    {c : Fin s → ZMod p} (hc_sum : ∑ i, c i = 0) (hc_ne : ∀ i, c i ≠ 0)
    {Γ : Finset (ZMod p)} {ρ ρ₁ ρ₂ κ α : ℝ}
    (hρ_pos : 0 < ρ) (hρ₁_pos : 0 < ρ₁) (hρ₂_pos : 0 < ρ₂) (hρ₂_le1 : ρ₂ ≤ 1)
    (hκ_pos : 0 < κ) (hκ_lt1 : κ ≤ 1 / 1000) (hρ_le1 : ρ ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ₂_hi : ρ₂ ≤ κ * ρ₁) (hreg_B₂ : IsRegularBohrSet Γ ρ₂)
    {A : Finset (ZMod p)} {t₀ : ZMod p}
    {X : Fin s → Finset (ZMod p)} (hX_sub : ∀ i, X i ⊆ A.image (· - t₀))
    (hW0_sub : (X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ₁))
    (hX0_ge : (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨0, by omega⟩).card : ℝ))
    (hX1_ge : (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨1, by omega⟩).card : ℝ))
    (hX1_le : ((X ⟨1, by omega⟩).card : ℝ) ≤ 2 * α * ((bohrSet p Γ ρ).card : ℝ))
    {L_set : Finset (ZMod p)}
    (hL_sub : L_set ⊆ bohrSet p Γ ρ)
    (hL_small : (L_set.card : ℝ) ≤ (1 / 4) * ((bohrSet p Γ ρ).card : ℝ))
    (hsum_rep_L :
      ((((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·)).card : ℝ) *
        (((X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·)).card : ℝ)) / 2 ≤
      ∑ z ∈ L_set,
        (((((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ×ˢ
          (X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·)).filter
          fun q ↦ q.1 + q.2 = z).card : ℕ) : ℝ)) :
    let L := Real.log (4 / α)
    ∃ (Γ_next : Finset (ZMod p)) (ρ_next : ℝ) (A_next : Finset (ZMod p)),
      0 < ρ_next ∧ ρ_next ≤ 1 ∧
      IsRegularBohrSet Γ_next ρ_next ∧
      (Γ_next.card : ℝ) ≤ (Γ.card : ℝ) + 2 * 10 ^ 12 * L ^ 4 ∧
      min (κ * ρ / 2) (Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)) ≤ ρ_next ∧
      A_next ⊆ bohrSet p Γ_next ρ_next ∧
      linEqSolCount c A_next ≤ linEqSolCount c A ∧
      (1 + 1 / (50 * (s : ℝ))) * α * ((bohrSet p Γ_next ρ_next).card : ℝ) ≤
        (A_next.card : ℝ) := by
  classical
  intro L
  have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  set B := bohrSet p Γ ρ
  set B₁ := bohrSet p Γ ρ₁
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  set W₀ := (X i₀).image (c i₀ * ·)
  set W₁ := (X i₁).image (c i₁ * ·)
  have hW0_card : W₀.card = (X i₀).card := card_image_mul (hc_ne i₀) _
  have hW1_card : W₁.card = (X i₁).card := card_image_mul (hc_ne i₁) _
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ_pos.le).card_pos
  have hW0_ne : W₀.Nonempty := by
    have : (0 : ℝ) < (W₀.card : ℝ) := by
      rw [hW0_card]
      exact lt_of_lt_of_le (mul_pos (by positivity)
        (Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ₁_pos.le).card_pos)) hX0_ge
    exact Finset.card_pos.mp (Nat.cast_pos.mp this)
  have hconv0 : (12 / 25) * α ≤ threeSetConv B W₀ L_set W₁ 0 := by
    have hsum_eq : (∑ w₀ ∈ W₀, ∑ z ∈ L_set, if z - w₀ + 0 ∈ W₁ then (1 : ℝ) else 0) =
        ∑ z ∈ L_set, ((((W₀ ×ˢ W₁).filter fun q ↦ q.1 + q.2 = z).card : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [add_zero, Finset.sum_boole]
      congr 1
      refine Finset.card_bij' (fun w₀ _ ↦ (w₀, z - w₀)) (fun q _ ↦ q.1) ?_ ?_
        (fun _ _ ↦ rfl) (fun q hq ↦ Prod.ext rfl (by
          have := (Finset.mem_filter.mp hq).2; rw [← this]; ring))
      · intro w₀ hw₀
        rw [Finset.mem_filter] at hw₀ ⊢
        exact ⟨Finset.mem_product.mpr ⟨hw₀.1, hw₀.2⟩, by ring⟩
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        exact Finset.mem_filter.mpr ⟨hq.1.1, by rw [← hq.2, add_sub_cancel_left]; exact hq.1.2⟩
    have hW0_pos : (0 : ℝ) < (W₀.card : ℝ) := Nat.cast_pos.mpr hW0_ne.card_pos
    rw [threeSetConv_apply, hsum_eq]
    calc (12 / 25) * α
        = (W₀.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
            (((W₀.card : ℝ) * ((24 / 25) * α * (B.card : ℝ))) / 2) := by
            field_simp [hW0_pos.ne', hB_pos.ne']; ring
      _ ≤ (W₀.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * (((W₀.card : ℝ) * (W₁.card : ℝ)) / 2) := by
            rw [hW1_card]
            gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_rep_L (by positivity)
  have hL_ne : L_set.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, threeSetConv_empty_mid] at hconv0
    linarith
  obtain ⟨Γ', ρ', _, hρ'_pos, hρ'_hi, hreg', hΓ'_card, hρ'_lo, hap⟩ :=
    exists_regular_bohrSet_threeSetConv_sub_le Γ hρ_pos hρ₁_pos hρ₂_pos hρ₂_le1 hα0 hα1
      (by positivity : 0 < κ * ρ) hρ₂_hi hreg_B₂ hW0_sub
      (by rw [hW0_card]; linarith [hX0_ge, Nat.cast_nonneg (α := ℝ) B₁.card])
      (Nat.cast_le.mpr (Finset.card_le_card hL_sub))
      (by rwa [hW1_card])
  set B' := bohrSet p Γ' ρ'
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_nonempty Γ' hρ'_pos.le).card_pos
  have havg_ge : (167 / 400) * α ≤
      (B'.card : ℝ)⁻¹ * ∑ x ∈ B', threeSetConv B W₀ L_set W₁ x := by
    have hpt : ∀ x ∈ B', (167 / 400) * α ≤ threeSetConv B W₀ L_set W₁ x := fun x hx ↦ by
      have := (abs_le.mp (hap x hx)).1
      linarith
    calc (167 / 400) * α
        = (B'.card : ℝ)⁻¹ * ∑ _x ∈ B', ((167 / 400) * α) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hB'_pos.ne',
              one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_pos.mpr hB'_pos).le
  obtain ⟨t, ht_le⟩ := avg_threeSetConv_le_exists_translate hW0_ne hL_ne (B' := B')
  have hdens_t : (1 + 1 / (50 * (s : ℝ))) * α ≤
      (((W₁ ∩ B'.image (t + ·)).card : ℝ) / (B'.card : ℝ)) := by
    have h1 : (L_set.card : ℝ) / (B.card : ℝ) ≤ 1 / 4 := (div_le_iff₀ hB_pos).mpr hL_small
    have h2 := havg_ge.trans (ht_le.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
    have h3 : 1 + 1 / (50 * (s : ℝ)) ≤ 167 / 100 := by
      have : 1 / (50 * (s : ℝ)) ≤ 1 / 250 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    nlinarith
  have hW1_sub_A' : W₁ ⊆ (A.image (· - t₀)).image (c i₁ * ·) :=
    Finset.image_subset_image (hX_sub i₁)
  have hdens_A' : (1 + 1 / (50 * (s : ℝ))) * α ≤
      ((((A.image (· - t₀)).image (c i₁ * ·) ∩ B'.image (t + ·)).card : ℝ) / (B'.card : ℝ)) :=
    hdens_t.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter hW1_sub_A' subset_rfl)))
      (Nat.cast_nonneg _))
  obtain ⟨A_next, hreg_next, hcard_next, hsub_next, hsol_next, hdens_next⟩ :=
    translate_bohrSet_density_increment hc_sum (hc_ne i₁) hreg' hdens_A'
  refine ⟨Γ'.image (c i₁ * ·), ρ', A_next, hρ'_pos,
    hρ'_hi.trans (by nlinarith), hreg_next, ?_, hρ'_lo, hsub_next, hsol_next, hdens_next⟩
  rwa [hcard_next]

private lemma schoen_sisask_increment_of_light_remainder {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    {c : Fin s → ZMod p} (hc_sum : ∑ i, c i = 0) (hc_ne : ∀ i, c i ≠ 0)
    {Γ : Finset (ZMod p)} {ρ ρ₁ ρ₂ ρ_rem κ α : ℝ}
    (hρ_pos : 0 < ρ) (hρ₁_pos : 0 < ρ₁) (hρ₂_pos : 0 < ρ₂) (hρ_rem_pos : 0 < ρ_rem)
    (hρ₂_le1 : ρ₂ ≤ 1) (hκ_pos : 0 < κ) (hκ_lt1 : κ ≤ 1 / 1000) (hρ_le1 : ρ ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ₁_hi : ρ₁ ≤ κ * ρ) (hρ₂_hi : ρ₂ ≤ κ * ρ₁) (hρ_rem_hi : ρ_rem ≤ κ * ρ / (s : ℝ))
    (hreg_B₂ : IsRegularBohrSet Γ ρ₂)
    {A : Finset (ZMod p)} {t₀ : ZMod p}
    {X : Fin s → Finset (ZMod p)} (hX_sub : ∀ i, X i ⊆ A.image (· - t₀))
    (hW2_sub : (X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ₁))
    (hX2_ge : (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨2, by omega⟩).card : ℝ))
    (hW3_sub : (X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·) ⊆ bohrSet p Γ ((1 - 3 * κ) * ρ))
    (hX3_ge : (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨3, by omega⟩).card : ℝ))
    (hX3_le : ((X ⟨3, by omega⟩).card : ℝ) ≤ 2 * α * ((bohrSet p Γ ρ).card : ℝ))
    (hX_rem : ∀ i : Fin s, 4 ≤ i.1 →
      (X i).image (c i * ·) ⊆ bohrSet p Γ ρ_rem ∧
      (24 / 25) * α * ((bohrSet p Γ ρ_rem).card : ℝ) ≤ ((X i).card : ℝ))
    {L_set : Finset (ZMod p)} (hL_sub : L_set ⊆ bohrSet p Γ ρ)
    (hL_large : (1 / 4) * ((bohrSet p Γ ρ).card : ℝ) < (L_set.card : ℝ))
    {x_R : Fin s → ZMod p}
    (hx_R_mem : x_R ∈ Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0})
    (hx_R_lt :
      ((((X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ×ˢ
        (X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·)).filter
        fun q ↦ q.2 - q.1 - ∑ i : Fin s, c i * x_R i ∈ L_set).card : ℝ) <
      (1 / 8 : ℝ) * ((X ⟨2, by omega⟩).card : ℝ) * ((X ⟨3, by omega⟩).card : ℝ)) :
    let L := Real.log (4 / α)
    ∃ (Γ_next : Finset (ZMod p)) (ρ_next : ℝ) (A_next : Finset (ZMod p)),
      0 < ρ_next ∧ ρ_next ≤ 1 ∧
      IsRegularBohrSet Γ_next ρ_next ∧
      (Γ_next.card : ℝ) ≤ (Γ.card : ℝ) + 2 * 10 ^ 12 * L ^ 4 ∧
      min (κ * ρ / 2) (Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)) ≤ ρ_next ∧
      A_next ⊆ bohrSet p Γ_next ρ_next ∧
      linEqSolCount c A_next ≤ linEqSolCount c A ∧
      (1 + 1 / (50 * (s : ℝ))) * α * ((bohrSet p Γ_next ρ_next).card : ℝ) ≤
        (A_next.card : ℝ) := by
  classical
  intro L
  have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  set B := bohrSet p Γ ρ
  set B₁ := bohrSet p Γ ρ₁
  set B_rem := bohrSet p Γ ρ_rem
  let i₂ : Fin s := ⟨2, by omega⟩
  let i₃ : Fin s := ⟨3, by omega⟩
  set W₂ := (X i₂).image (c i₂ * ·)
  set W₃ := (X i₃).image ((-c i₃) * ·)
  have hW2_card : W₂.card = (X i₂).card := card_image_mul (hc_ne i₂) _
  have hW3_card : W₃.card = (X i₃).card := card_image_mul (neg_ne_zero.mpr (hc_ne i₃)) _
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ_pos.le).card_pos
  have hW2_ne : W₂.Nonempty := by
    have : (0 : ℝ) < (W₂.card : ℝ) := by
      rw [hW2_card]
      exact lt_of_lt_of_le (mul_pos (by positivity)
        (Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ₁_pos.le).card_pos)) hX2_ge
    exact Finset.card_pos.mp (Nat.cast_pos.mp this)
  set v : ZMod p := ∑ i : Fin s, c i * x_R i
  have hv_mem : v ∈ bohrSet p Γ (κ * ρ) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s)), c i * x_R i ∈ B_rem := by
      intro i _
      have hm := Fintype.mem_piFinset.mp hx_R_mem i
      by_cases h4 : 4 ≤ i.1
      · simp only [h4, ↓reduceIte] at hm
        exact (hX_rem i h4).1 (Finset.mem_image_of_mem _ hm)
      · simp only [h4, ↓reduceIte, Finset.mem_singleton] at hm
        rw [hm, mul_zero]
        exact zero_mem_bohrSet Γ hρ_rem_pos.le
    have hsum := sum_mem_bohrSet Finset.univ Γ ρ_rem hterm
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hs_rem : (s : ℝ) * ρ_rem ≤ κ * ρ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (s : ℝ))).mp hρ_rem_hi
      linarith
    exact bohrSet_mono subset_rfl hs_rem hsum
  have hw23_in_B : ∀ w₂ ∈ W₂, ∀ w₃ ∈ W₃, w₃ - w₂ - v ∈ B := fun w₂ hw₂ w₃ hw₃ ↦ by
    have hw₂' : -w₂ ∈ bohrSet p Γ (κ * ρ) :=
      neg_mem_bohrSet (bohrSet_mono subset_rfl
        ((mul_le_mul_of_nonneg_left hρ₁_hi (by linarith)).trans (by nlinarith))
        (hW2_sub hw₂))
    have hv' : -v ∈ bohrSet p Γ (κ * ρ) := neg_mem_bohrSet hv_mem
    have h1 := add_mem_bohrSet (add_mem_bohrSet (hW3_sub hw₃) hw₂') hv'
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
    exact bohrSet_mono subset_rfl (by linarith) h1
  set V₁ := W₂.image (- ·)
  set S_comp := (B \ L_set).image (· + v)
  have hV₁_card : V₁.card = (X i₂).card := by
    rw [Finset.card_image_of_injective _ neg_injective, hW2_card]
  have hV₁_ne : V₁.Nonempty := hW2_ne.image _
  have hV₁_sub : V₁ ⊆ bohrSet p Γ ((1 - κ) * ρ₁) := by
    intro y hy
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
    exact neg_mem_bohrSet (hW2_sub hw₂)
  have hS_comp_card : (S_comp.card : ℝ) < (3 / 4) * (B.card : ℝ) := by
    rw [Finset.card_image_of_injective _ (add_left_injective v),
      Finset.card_sdiff_of_subset hL_sub,
      Nat.cast_sub (Finset.card_le_card hL_sub)]
    linarith
  have hconv0 : (21 / 25) * α ≤ threeSetConv B V₁ S_comp W₃ 0 := by
    have hpart23 : ((W₂ ×ˢ W₃).card : ℝ) =
        (((W₂ ×ˢ W₃).filter fun q ↦ q.2 - q.1 - v ∈ L_set).card : ℝ) +
        (((W₂ ×ˢ W₃).filter fun q ↦ q.2 - q.1 - v ∈ B \ L_set).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := W₂ ×ˢ W₃) (p := fun q : ZMod p × ZMod p ↦ q.2 - q.1 - v ∈ L_set)
      have heq_not : ((W₂ ×ˢ W₃).filter fun q ↦ q.2 - q.1 - v ∉ L_set) =
          ((W₂ ×ˢ W₃).filter fun q ↦ q.2 - q.1 - v ∈ B \ L_set) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product]
        exact ⟨fun ⟨hq, hnot⟩ ↦ ⟨hq, hw23_in_B q.1 hq.1 q.2 hq.2, hnot⟩,
          fun ⟨hq, _, hnot⟩ ↦ ⟨hq, hnot⟩⟩
      rw [← heq_not]
      exact_mod_cast h.symm
    have hcomp23 : (7 / 8 : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) ≤
        (((W₂ ×ˢ W₃).filter fun q ↦ q.2 - q.1 - v ∈ B \ L_set).card : ℝ) := by
      have hprod_c : ((W₂ ×ˢ W₃).card : ℝ) = ((X i₂).card : ℝ) * ((X i₃).card : ℝ) := by
        rw [Finset.card_product, hW2_card, hW3_card, Nat.cast_mul]
      linarith
    have hsum_eq :
        (∑ v₁ ∈ V₁, ∑ z ∈ S_comp, if z - v₁ + 0 ∈ W₃ then (1 : ℝ) else 0) =
        (((W₂ ×ˢ W₃).filter fun q ↦ q.2 - q.1 - v ∈ B \ L_set).card : ℝ) := by
      simp only [add_zero, Finset.sum_boole]
      rw [← Nat.cast_sum, ← Finset.card_sigma]
      congr 1
      refine Finset.card_bij' (fun p _ ↦ (-p.1, p.2 - p.1))
        (fun q _ ↦ ⟨-q.1, q.2 - q.1⟩) ?_ ?_
        (fun p _ ↦ Sigma.ext (neg_neg p.1) (heq_of_eq (by ring)))
        (fun q _ ↦ Prod.ext (neg_neg q.1) (by ring))
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, V₁, S_comp, Finset.mem_image] at hp
        obtain ⟨⟨w₂, hw₂, hw₂_eq⟩, ⟨z₀, hz₀, hz₀_eq⟩, hw₃⟩ := hp
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨by rwa [← hw₂_eq, neg_neg], hw₃⟩, ?_⟩
        have hz : (p.2 - p.1) - (-p.1) - v = z₀ := by rw [← hz₀_eq]; ring
        rwa [hz]
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        simp only [Finset.mem_sigma, Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem _ hq.1.1,
          ⟨Finset.mem_image.mpr ⟨q.2 - q.1 - v, hq.2, by ring⟩, ?_⟩⟩
        have hw : (q.2 - q.1) - (-q.1) = q.2 := by ring
        rw [hw]
        exact hq.1.2
    have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁_ne.card_pos
    rw [threeSetConv_apply, hsum_eq, hV₁_card]
    calc (21 / 25) * α
        = ((X i₂).card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
            ((7 / 8) * ((X i₂).card : ℝ) * ((24 / 25) * α * (B.card : ℝ))) := by
            rw [← hV₁_card] at *
            field_simp [hV₁_pos.ne', hB_pos.ne']; ring
      _ ≤ ((X i₂).card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
            ((7 / 8) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomp23 (by positivity)
  have hS_ne : S_comp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, threeSetConv_empty_mid] at hconv0
    linarith
  obtain ⟨Γ', ρ', _, hρ'_pos, hρ'_hi, hreg', hΓ'_card, hρ'_lo, hap⟩ :=
    exists_regular_bohrSet_threeSetConv_sub_le Γ hρ_pos hρ₁_pos hρ₂_pos hρ₂_le1 hα0 hα1
      (by positivity : 0 < κ * ρ) hρ₂_hi hreg_B₂ hV₁_sub
      (by rw [hV₁_card]; linarith [hX2_ge, Nat.cast_nonneg (α := ℝ) B₁.card])
      (hS_comp_card.le.trans (by linarith))
      (by rwa [hW3_card])
  set B' := bohrSet p Γ' ρ'
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_nonempty Γ' hρ'_pos.le).card_pos
  have havg_ge : (311 / 400) * α ≤
      (B'.card : ℝ)⁻¹ * ∑ x ∈ B', threeSetConv B V₁ S_comp W₃ x := by
    have hpt : ∀ x ∈ B', (311 / 400) * α ≤ threeSetConv B V₁ S_comp W₃ x := fun x hx ↦ by
      have := (abs_le.mp (hap x hx)).1
      linarith
    calc (311 / 400) * α
        = (B'.card : ℝ)⁻¹ * ∑ _x ∈ B', ((311 / 400) * α) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hB'_pos.ne',
              one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_pos.mpr hB'_pos).le
  obtain ⟨t, ht_le⟩ := avg_threeSetConv_le_exists_translate hV₁_ne hS_ne (B' := B')
  have hdens_t : (1 + 1 / (50 * (s : ℝ))) * α ≤
      (((W₃ ∩ B'.image (t + ·)).card : ℝ) / (B'.card : ℝ)) := by
    have h1 : (S_comp.card : ℝ) / (B.card : ℝ) ≤ 3 / 4 :=
      (div_le_iff₀ hB_pos).mpr hS_comp_card.le
    have h2 := havg_ge.trans (ht_le.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
    have h3 : 1 + 1 / (50 * (s : ℝ)) ≤ 311 / 300 := by
      have : 1 / (50 * (s : ℝ)) ≤ 1 / 250 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    nlinarith
  have hW3_sub_A' : W₃ ⊆ (A.image (· - t₀)).image ((-c i₃) * ·) :=
    Finset.image_subset_image (hX_sub i₃)
  have hdens_A' : (1 + 1 / (50 * (s : ℝ))) * α ≤
      ((((A.image (· - t₀)).image ((-c i₃) * ·) ∩ B'.image (t + ·)).card : ℝ) /
        (B'.card : ℝ)) :=
    hdens_t.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter hW3_sub_A' subset_rfl)))
      (Nat.cast_nonneg _))
  obtain ⟨A_next, hreg_next, hcard_next, hsub_next, hsol_next, hdens_next⟩ :=
    translate_bohrSet_density_increment hc_sum (neg_ne_zero.mpr (hc_ne i₃)) hreg' hdens_A'
  refine ⟨Γ'.image ((-c i₃) * ·), ρ', A_next, hρ'_pos,
    hρ'_hi.trans (by nlinarith), hreg_next, ?_, hρ'_lo, hsub_next, hsol_next, hdens_next⟩
  rwa [hcard_next]

private lemma popular_sumset_rep_ge {q : ℕ} {B W₀ W₁ : Finset (ZMod q)}
    (hB_ne : B.Nonempty) (hW01 : ∀ w₀ ∈ W₀, ∀ w₁ ∈ W₁, w₀ + w₁ ∈ B) :
    let rep01 : ZMod q → ℕ := fun z ↦ ((W₀ ×ˢ W₁).filter fun r ↦ r.1 + r.2 = z).card
    let L_set := B.filter fun z ↦
      ((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ)) ≤ (rep01 z : ℝ)
    ((W₀.card : ℝ) * (W₁.card : ℝ)) / 2 ≤ ∑ z ∈ L_set, (rep01 z : ℝ) := by
  classical
  intro rep01 L_set
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hsum_rep_B : (∑ z ∈ B, (rep01 z : ℝ)) = (W₀.card : ℝ) * (W₁.card : ℝ) := by
    have hcard_prod : (W₀ ×ˢ W₁).card = ∑ z ∈ B, rep01 z :=
      Finset.card_eq_sum_card_fiberwise fun r hr ↦
        hW01 r.1 (Finset.mem_product.mp hr).1 r.2 (Finset.mem_product.mp hr).2
    exact_mod_cast hcard_prod.symm.trans (Finset.card_product W₀ W₁)
  have hpart := (Finset.sum_filter_add_sum_filter_not B
    (fun z ↦ ((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ)) ≤ (rep01 z : ℝ))
    (fun z ↦ (rep01 z : ℝ))).symm
  have hcomp_le :
      (∑ z ∈ B.filter (fun z ↦
          ¬ (((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ)) ≤ (rep01 z : ℝ))),
        (rep01 z : ℝ)) ≤ ((W₀.card : ℝ) * (W₁.card : ℝ)) / 2 := by
    calc _ ≤ ∑ _z ∈ B.filter (fun z ↦
            ¬ (((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ)) ≤ (rep01 z : ℝ))),
          (((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ))) :=
          Finset.sum_le_sum fun z hz ↦ (not_le.mp (Finset.mem_filter.mp hz).2).le
      _ ≤ ∑ _z ∈ B, (((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      _ = ((W₀.card : ℝ) * (W₁.card : ℝ)) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (B.card : ℝ) * (((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ)))
              = (((W₀.card : ℝ) * (W₁.card : ℝ)) / 2) *
                  ((B.card : ℝ) / (B.card : ℝ)) := by ring
            _ = ((W₀.card : ℝ) * (W₁.card : ℝ)) / 2 := by rw [div_self hB_pos.ne', mul_one]
  linarith [hsum_rep_B, hpart]

private lemma schoen_sisask_solCount_of_heavy {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    {c : Fin s → ZMod p} (hc_sum : ∑ i, c i = 0) (hc_ne : ∀ i, c i ≠ 0)
    {Γ : Finset (ZMod p)} {ρ ρ₁ ρ_rem α : ℝ}
    (hρ_pos : 0 < ρ) (hα0 : 0 < α)
    (hρ₁_le_ρ : ρ₁ ≤ ρ) (hρ_rem_le_ρ₁ : ρ_rem ≤ ρ₁)
    {A : Finset (ZMod p)} {t₀ : ZMod p}
    {X : Fin s → Finset (ZMod p)} (hX_sub : ∀ i, X i ⊆ A.image (· - t₀))
    (hX0_ge : (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨0, by omega⟩).card : ℝ))
    (hX1_ge : (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨1, by omega⟩).card : ℝ))
    (hX2_ge : (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨2, by omega⟩).card : ℝ))
    (hX3_ge : (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨3, by omega⟩).card : ℝ))
    (hX_rem : ∀ i : Fin s, 4 ≤ i.1 →
      (X i).image (c i * ·) ⊆ bohrSet p Γ ρ_rem ∧
      (24 / 25) * α * ((bohrSet p Γ ρ_rem).card : ℝ) ≤ ((X i).card : ℝ))
    {L_set : Finset (ZMod p)}
    (hL_rep : ∀ z ∈ L_set,
      ((((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·)).card : ℝ) *
        (((X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·)).card : ℝ)) /
        (2 * ((bohrSet p Γ ρ).card : ℝ)) ≤
        ((((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ×ˢ
          (X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·)).filter
          fun q ↦ q.1 + q.2 = z).card : ℝ))
    (hrem_all : ∀ x_R ∈ (Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0}),
      (1 / 8 : ℝ) * ((X ⟨2, by omega⟩).card : ℝ) * ((X ⟨3, by omega⟩).card : ℝ) ≤
        ((((X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ×ˢ
          (X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·)).filter
          fun q ↦ q.2 - q.1 - ∑ i : Fin s, c i * x_R i ∈ L_set).card : ℝ)) :
    (α ^ s / 2 ^ (s + 4)) * ((bohrSet p Γ ρ_rem).card : ℝ) ^ (s - 1) ≤
      (linEqSolCount c A : ℝ) := by
  classical
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let i₂ : Fin s := ⟨2, by omega⟩
  let i₃ : Fin s := ⟨3, by omega⟩
  set B := bohrSet p Γ ρ
  set B₁ := bohrSet p Γ ρ₁
  set B_rem := bohrSet p Γ ρ_rem
  have hB_ne : B.Nonempty := bohrSet_nonempty Γ hρ_pos.le
  rw [← linEqSolCount_image_sub hc_sum t₀ A]
  refine linEqSolCount_ge_of_heavy_remainder hs hc_ne hB_ne hX_sub hα0
    (by linarith [hX1_ge, Nat.cast_nonneg (α := ℝ) B.card]) (fun i hi1 ↦ ?_)
    (fun z hz ↦ by
      have h0c := card_image_mul (hc_ne i₀) (X i₀)
      have h1c := card_image_mul (hc_ne i₁) (X i₁)
      have h := hL_rep z hz
      rwa [h0c, h1c] at h)
    hrem_all
  have hsub_rem_B1 : B_rem ⊆ B₁ := bohrSet_mono subset_rfl hρ_rem_le_ρ₁
  have hsub_rem_B : B_rem ⊆ B := bohrSet_mono subset_rfl (hρ_rem_le_ρ₁.trans hρ₁_le_ρ)
  by_cases h0 : i = i₀
  · subst h0
    have hc : (B_rem.card : ℝ) ≤ (B₁.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_rem_B1)
    nlinarith [hX0_ge]
  by_cases h2 : i = i₂
  · subst h2
    have hc : (B_rem.card : ℝ) ≤ (B₁.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_rem_B1)
    nlinarith [hX2_ge]
  by_cases h3 : i = i₃
  · subst h3
    have hc : (B_rem.card : ℝ) ≤ (B.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_rem_B)
    nlinarith [hX3_ge]
  have h4 : 4 ≤ i.1 := by
    have : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have : i.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    have : i.1 ≠ 3 := fun h ↦ h3 (Fin.ext h)
    omega
  linarith [(hX_rem i h4).2, Nat.cast_nonneg (α := ℝ) B_rem.card]

private lemma schoen_sisask_step {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    (a : Fin s → ℤ) (ha_p : ∀ i, (a i : ZMod p) ≠ 0) (ha_sum : ∑ i, a i = 0)
    {Γ₀ : Finset (ZMod p)} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1)
    (hreg₀ : IsRegularBohrSet Γ₀ ρ₀)
    {A : Finset (ZMod p)} (hA_sub : A ⊆ bohrSet p Γ₀ ρ₀) (hA_ne : A.Nonempty) :
    let B₀ := bohrSet p Γ₀ ρ₀
    let α := (A.card : ℝ) / (B₀.card : ℝ)
    let L := Real.log (4 / α)
    let c : Fin s → ZMod p := fun i ↦ (a i : ZMod p)
    let B_coeff : ℝ := (s : ℝ) + (((∏ i : Fin s, a i).natAbs : ℝ))
    let loss := Real.exp (-2 * 10 ^ 11 * B_coeff * ((Γ₀.card : ℝ) + 1) * L ^ 4)
    (∃ ρ_rem : ℝ,
      0 < ρ_rem ∧ loss * ρ₀ ≤ ρ_rem ∧
      (α ^ s / 2 ^ (s + 4)) *
        ((bohrSet p (Γ₀.image ((∏ i : Fin s, c i)⁻¹ * ·)) ρ_rem).card : ℝ) ^ (s - 1) ≤
          (linEqSolCount c A : ℝ)) ∨
    (∃ (Γ_next : Finset (ZMod p)) (ρ_next : ℝ) (A_next : Finset (ZMod p)),
      0 < ρ_next ∧ ρ_next ≤ 1 ∧
      IsRegularBohrSet Γ_next ρ_next ∧
      (Γ_next.card : ℝ) ≤ (Γ₀.card : ℝ) + 2 * 10 ^ 12 * L ^ 4 ∧
      loss * ρ₀ ≤ ρ_next ∧
      A_next ⊆ bohrSet p Γ_next ρ_next ∧
      linEqSolCount c A_next ≤ linEqSolCount c A ∧
      (1 + 1 / (50 * (s : ℝ))) * α * ((bohrSet p Γ_next ρ_next).card : ℝ) ≤
        (A_next.card : ℝ)) := by
  classical
  intro B₀ α L c B_coeff loss
  have hc_sum : ∑ i : Fin s, c i = 0 := by
    dsimp only [c]; rw [← Int.cast_sum, ha_sum, Int.cast_zero]
  have ha_ne : ∀ i, a i ≠ 0 := fun i h0 ↦ ha_p i (by simp [h0])
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_nonempty Γ₀ hρ₀.le).card_pos
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hB₀_pos
  have hα1 : α ≤ 1 := (div_le_one hB₀_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA_sub))
  set M_prod : ℕ := (∏ i : Fin s, a i).natAbs
  have hM_pos : 1 ≤ M_prod :=
    Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i)
  have hM_real : (1 : ℝ) ≤ (M_prod : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  set Γ := Γ₀.image ((∏ i : Fin s, c i)⁻¹ * ·)
  have hc_prod_ne : (∏ i : Fin s, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_p i
  have hΓ_card : Γ.card = Γ₀.card := card_image_mul (inv_ne_zero hc_prod_ne) Γ₀
  set κ : ℝ := α / (200000 * (s : ℝ) * ((Γ₀.card : ℝ) + 1))
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨ρ, hρ_lo, hρ_hi, hreg_B⟩ :=
    exists_regular_bohrSet Γ (by positivity : 0 < κ * ρ₀ / (M_prod : ℝ))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  obtain ⟨ρ₁, hρ₁_lo, hρ₁_hi, hreg_B₁⟩ :=
    exists_regular_bohrSet Γ (by positivity : 0 < κ * ρ)
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) hρ₁_lo
  obtain ⟨ρ₂, hρ₂_lo, hρ₂_hi, hreg_B₂⟩ :=
    exists_regular_bohrSet Γ (by positivity : 0 < κ * ρ₁)
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le (by positivity) hρ₂_lo
  obtain ⟨ρ_rem, hρ_rem_lo, hρ_rem_hi, hreg_rem⟩ :=
    exists_regular_bohrSet Γ (by positivity : 0 < κ * ρ / (s : ℝ))
  have hρ_rem_pos : 0 < ρ_rem := lt_of_lt_of_le (by positivity) hρ_rem_lo
  have hκ_lt1 : κ ≤ 1 / 1000 := by
    dsimp only [κ]
    rw [div_le_iff₀ (by positivity)]
    have hd0_nn : (0 : ℝ) ≤ (Γ₀.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hα1, hs_real, hd0_nn]
  have hρ_le1 : ρ ≤ 1 := by
    have h1 : ρ ≤ κ * ρ₀ := hρ_hi.trans (div_le_self (by positivity) hM_real)
    nlinarith [h1, hκ_lt1, hρ₀_le]
  have hρ₁_le_ρ : ρ₁ ≤ ρ := hρ₁_hi.trans (by nlinarith [hκ_lt1, hρ_pos.le])
  have hρ_rem_le_ρ₁ : ρ_rem ≤ ρ₁ := by
    have h1 : κ * ρ / (s : ℝ) ≤ κ * ρ / 2 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_two (by linarith [hs_real])
    linarith [hρ_rem_hi, h1, hρ₁_lo]
  have hρ₂_le1 : ρ₂ ≤ 1 := hρ₂_hi.trans (by nlinarith [hκ_lt1, hρ₁_le_ρ, hρ_le1])
  have hloss_le : loss * ρ₀ ≤
      min (min ρ₁ ρ_rem)
        (min (κ * ρ / 2) (Real.exp (-10 ^ 11 * L ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1))) := by
    rw [hΓ_card]
    exact schoen_sisask_radius_losses hs hM_pos hρ₀ hα0 hα1 hρ_lo hρ₁_lo hρ₂_lo
      hρ_rem_lo hρ_rem_hi
  have hMρ : (M_prod : ℝ) * ρ ≤ κ * ρ₀ :=
    (mul_comm (M_prod : ℝ) ρ) ▸ ((le_div_iff₀ (by positivity)).mp hρ_hi)
  rcases exists_simultaneous_bohr_slices_or_increment hs a ha_p ha_sum hρ₀ hρ₀_le hreg₀ hA_sub
      hA_ne hρ_pos hρ₁_pos hρ_rem_pos hMρ hρ₁_le_ρ (hρ_rem_le_ρ₁.trans hρ₁_le_ρ)
      hreg_B hreg_B₁ hreg_rem with
    ⟨Γ_next, ρ_next, A_next, hcard_eq, hrad_next, hrad_le1, hreg_next, hsub_next, hsol_next,
      hdens_next⟩ |
    ⟨t₀, X, hX_sub, hW0_sub, hX0_ge, hW1_sub, hX1_ge, hX1_le, hW2_sub, hX2_ge,
      hW3_sub, hX3_ge, hX3_le, hX_rem⟩
  · right
    have hlo_next : loss * ρ₀ ≤ ρ_next := (hloss_le.trans (min_le_left _ _)).trans hrad_next
    refine ⟨Γ_next, ρ_next, A_next, lt_of_lt_of_le (mul_pos (Real.exp_pos _) hρ₀) hlo_next,
      hrad_le1, hreg_next, ?_, hlo_next, hsub_next, hsol_next, hdens_next⟩
    rw [hcard_eq]
    exact le_add_of_nonneg_right (by positivity)
  · let B := bohrSet p Γ ρ
    let i₀ : Fin s := ⟨0, by omega⟩
    let i₁ : Fin s := ⟨1, by omega⟩
    let i₂ : Fin s := ⟨2, by omega⟩
    let i₃ : Fin s := ⟨3, by omega⟩
    let W₀ := (X i₀).image (c i₀ * ·)
    let W₁ := (X i₁).image (c i₁ * ·)
    let W₂ := (X i₂).image (c i₂ * ·)
    let W₃ := (X i₃).image ((-c i₃) * ·)
    have hW01_in_B : ∀ w₀ ∈ W₀, ∀ w₁ ∈ W₁, w₀ + w₁ ∈ B := fun w₀ hw₀ w₁ hw₁ ↦ by
      have h0 : w₀ ∈ bohrSet p Γ (κ * ρ) :=
        bohrSet_mono subset_rfl
          ((mul_le_mul_of_nonneg_left hρ₁_hi (by linarith [hκ_lt1])).trans
            (by nlinarith [hκ_pos.le, hρ_pos.le]))
          (hW0_sub hw₀)
      exact bohrSet_mono subset_rfl (by linarith) (add_mem_bohrSet h0 (hW1_sub hw₁))
    let rep01 : ZMod p → ℕ := fun z ↦ ((W₀ ×ˢ W₁).filter fun r ↦ r.1 + r.2 = z).card
    let L_set : Finset (ZMod p) :=
      B.filter fun z ↦ ((W₀.card : ℝ) * (W₁.card : ℝ)) / (2 * (B.card : ℝ)) ≤ (rep01 z : ℝ)
    have hsum_rep_L :
        ((W₀.card : ℝ) * (W₁.card : ℝ)) / 2 ≤ ∑ z ∈ L_set, (rep01 z : ℝ) :=
      popular_sumset_rep_ge (bohrSet_nonempty Γ hρ_pos.le) hW01_in_B
    by_cases hL_small : (L_set.card : ℝ) ≤ (1 / 4) * (B.card : ℝ)
    · right
      obtain ⟨Γ_next, ρ_next, A_next, hρ_n, hρ1_n, hreg_n, hcard_n, hlo_n, hsub_n,
          hsol_n, hdens_n⟩ :=
        schoen_sisask_increment_of_small_popular hs hc_sum ha_p hρ_pos hρ₁_pos hρ₂_pos hρ₂_le1
          hκ_pos hκ_lt1 hρ_le1 hα0 hα1 hρ₂_hi hreg_B₂ hX_sub hW0_sub hX0_ge hX1_ge hX1_le
          (Finset.filter_subset _ _) hL_small hsum_rep_L
      refine ⟨Γ_next, ρ_next, A_next, hρ_n, hρ1_n, hreg_n, by rwa [hΓ_card] at hcard_n,
        (hloss_le.trans (min_le_right _ _)).trans hlo_n, hsub_n, hsol_n, hdens_n⟩
    · push Not at hL_small
      let R_dom : Finset (Fin s → ZMod p) :=
        Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0}
      by_cases hrem_all : ∀ x_R ∈ R_dom,
          (1 / 8 : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) ≤
            (((W₂ ×ˢ W₃).filter fun q ↦
              q.2 - q.1 - ∑ i : Fin s, c i * x_R i ∈ L_set).card : ℝ)
      · left
        exact ⟨ρ_rem, hρ_rem_pos,
          (hloss_le.trans (min_le_left _ _)).trans (min_le_right _ _),
          schoen_sisask_solCount_of_heavy hs hc_sum ha_p hρ_pos hα0 hρ₁_le_ρ hρ_rem_le_ρ₁
            hX_sub hX0_ge hX1_ge hX2_ge hX3_ge hX_rem
            (fun z hz ↦ (Finset.mem_filter.mp hz).2) hrem_all⟩
      · right
        push Not at hrem_all
        obtain ⟨x_R, hx_R_mem, hx_R_lt⟩ := hrem_all
        obtain ⟨Γ_next, ρ_next, A_next, hρ_n, hρ1_n, hreg_n, hcard_n, hlo_n, hsub_n,
            hsol_n, hdens_n⟩ :=
          schoen_sisask_increment_of_light_remainder hs hc_sum ha_p hρ_pos hρ₁_pos hρ₂_pos
            hρ_rem_pos hρ₂_le1 hκ_pos hκ_lt1 hρ_le1 hα0 hα1 hρ₁_hi hρ₂_hi hρ_rem_hi hreg_B₂
            hX_sub hW2_sub hX2_ge hW3_sub hX3_ge hX3_le hX_rem (Finset.filter_subset _ _)
            hL_small hx_R_mem hx_R_lt
        refine ⟨Γ_next, ρ_next, A_next, hρ_n, hρ1_n, hreg_n, by rwa [hΓ_card] at hcard_n,
          (hloss_le.trans (min_le_right _ _)).trans hlo_n, hsub_n, hsol_n, hdens_n⟩

end SchoenSisaskDichotomy

section IterativeDescent

private lemma descent_loop {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    (a : Fin s → ℤ) (ha_p : ∀ i, (a i : ZMod p) ≠ 0) (ha_sum : ∑ i, a i = 0)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₀_le1 : α₀ ≤ 1)
    {A₀ : Finset (ZMod p)} :
    let L₀ := Real.log (4 / α₀)
    let c : Fin s → ZMod p := fun i ↦ (a i : ZMod p)
    let B_coeff : ℝ := (s : ℝ) + (((∏ i : Fin s, a i).natAbs : ℝ))
    let J_max : ℕ := ⌊100 * (s : ℝ) * L₀⌋₊ + 1
    let step_rad : ℝ := Real.exp (-6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9)
    ∀ (fuel j : ℕ) (Γ : Finset (ZMod p)) (ρ : ℝ) (A : Finset (ZMod p)),
      fuel + j = J_max →
      0 < ρ → ρ ≤ 1 →
      IsRegularBohrSet Γ ρ →
      A ⊆ bohrSet p Γ ρ →
      linEqSolCount c A ≤ linEqSolCount c A₀ →
      (1 + 1 / (50 * (s : ℝ))) ^ j * α₀ * ((bohrSet p Γ ρ).card : ℝ) ≤ (A.card : ℝ) →
      (Γ.card : ℝ) ≤ (j : ℝ) * (2 * 10 ^ 12 * L₀ ^ 4) →
      step_rad ^ j ≤ ρ →
      ∃ (d_fin : ℕ) (ρ_rem : ℝ),
        0 < ρ_rem ∧
        (d_fin : ℝ) ≤ 3 * 10 ^ 14 * B_coeff * L₀ ^ 5 ∧
        Real.exp (-8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) ≤ ρ_rem ∧
        ∃ Γ_rem : Finset (ZMod p), Γ_rem.card = d_fin ∧
          (α₀ ^ s / 2 ^ (s + 4)) * ((bohrSet p Γ_rem ρ_rem).card : ℝ) ^ (s - 1) ≤
            (linEqSolCount c A₀ : ℝ)
  | 0, j, Γ, ρ, A, hj_eq, hρ_pos, _, _, hA_sub, _, hA_dens, _, _ => by
      exfalso
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hB_pos : (0 : ℝ) < ((bohrSet p Γ ρ).card : ℝ) :=
        Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ_pos.le).card_pos
      have hA_le_B : (A.card : ℝ) ≤ ((bohrSet p Γ ρ).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hA_sub)
      have hprod_le1 : (1 + 1 / (50 * (s : ℝ))) ^ j * α₀ ≤ 1 :=
        le_of_mul_le_mul_right (hA_dens.trans (by linarith)) hB_pos
      have hexp_step : Real.exp (1 / (100 * (s : ℝ))) ≤ 1 + 1 / (50 * (s : ℝ)) := by
        have hs5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have h := exp_le_one_add_two_mul (x := 1 / (100 * (s : ℝ))) (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        linarith [show 2 * (1 / (100 * (s : ℝ))) = 1 / (50 * (s : ℝ)) by ring]
      have hj_J : j = ⌊100 * (s : ℝ) * Real.log (4 / α₀)⌋₊ + 1 := by omega
      have hj_gt : 100 * (s : ℝ) * Real.log (4 / α₀) < (j : ℝ) := by
        rw [hj_J]; push_cast; exact Nat.lt_floor_add_one _
      have hexp_j : 4 / α₀ < (1 + 1 / (50 * (s : ℝ))) ^ j := by
        calc 4 / α₀ = Real.exp (Real.log (4 / α₀)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ((j : ℝ) * (1 / (100 * (s : ℝ)))) := by
              refine Real.exp_lt_exp.mpr ?_
              have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < 100 * (s : ℝ))).mpr
                (by linarith : Real.log (4 / α₀) * (100 * (s : ℝ)) < (j : ℝ))
              linarith [show (j : ℝ) / (100 * (s : ℝ)) = (j : ℝ) * (1 / (100 * (s : ℝ))) by ring]
          _ = (Real.exp (1 / (100 * (s : ℝ)))) ^ j := Real.exp_nat_mul _ j
          _ ≤ (1 + 1 / (50 * (s : ℝ))) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step j
      have h4_lt : 4 < (1 + 1 / (50 * (s : ℝ))) ^ j * α₀ := by
        have := mul_lt_mul_of_pos_right hexp_j hα₀
        rwa [div_mul_cancel₀ _ hα₀.ne'] at this
      linarith
  | fuel + 1, j, Γ, ρ, A, hj_eq, hρ_pos, hρ_le1, hreg, hA_sub, hsol_le, hA_dens, hd_le, hρ_ge => by
      set L₀ := Real.log (4 / α₀)
      set c : Fin s → ZMod p := fun i ↦ (a i : ZMod p)
      set B_coeff : ℝ := (s : ℝ) + (((∏ i : Fin s, a i).natAbs : ℝ))
      set step_rad : ℝ := Real.exp (-6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9)
      have ha_ne : ∀ i, a i ≠ 0 := fun i h0 ↦ ha_p i (by simp [h0])
      have hM1 : (1 : ℝ) ≤ ((∏ i : Fin s, a i).natAbs : ℝ) :=
        Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i))
      have hs_ge5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hBc_ge6 : 6 ≤ B_coeff := by dsimp only [B_coeff]; linarith
      have hL₀_gt1 : 1 < L₀ := by
        have h4 : (4 : ℝ) ≤ 4 / α₀ := (le_div_iff₀ hα₀).mpr (by linarith)
        have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_le_log (by norm_num) h4]
      have hB_pos : (0 : ℝ) < ((bohrSet p Γ ρ).card : ℝ) :=
        Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ_pos.le).card_pos
      have h1p_ge1 : (1 : ℝ) ≤ (1 + 1 / (50 * (s : ℝ))) ^ j :=
        one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 1 / (50 * (s : ℝ)) by positivity])
      have hα_ge_α₀ : α₀ ≤ (A.card : ℝ) / ((bohrSet p Γ ρ).card : ℝ) := by
        rw [le_div_iff₀ hB_pos]
        exact (mul_le_mul_of_nonneg_right (by nlinarith) hB_pos.le).trans hA_dens
      have hA_ne : A.Nonempty := by
        have : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA_dens
        exact Finset.card_pos.mp (Nat.cast_pos.mp this)
      set α := (A.card : ℝ) / ((bohrSet p Γ ρ).card : ℝ)
      have hL_le_L₀ : Real.log (4 / α) ≤ L₀ :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hα₀ hα_ge_α₀)
      have hL_nn : 0 ≤ Real.log (4 / α) := by
        have hα_le1 : α ≤ 1 :=
          (div_le_one hB_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA_sub))
        exact Real.log_nonneg ((le_div_iff₀ (hα₀.trans_le hα_ge_α₀)).mpr (by linarith))
      have hj_le : (j : ℝ) ≤ 101 * B_coeff * L₀ := by
        have hj_lt : j < ⌊100 * (s : ℝ) * L₀⌋₊ + 1 := by omega
        have hfl : (⌊100 * (s : ℝ) * L₀⌋₊ : ℝ) ≤ 100 * (s : ℝ) * L₀ :=
          Nat.floor_le (by positivity)
        have hj_le_fl : (j : ℝ) ≤ (⌊100 * (s : ℝ) * L₀⌋₊ : ℝ) := Nat.cast_le.mpr (by omega)
        have hs_le_Bc : (s : ℝ) ≤ B_coeff := by dsimp only [B_coeff]; linarith
        nlinarith
      have hd_bound : (Γ.card : ℝ) + 1 ≤ 3 * 10 ^ 14 * B_coeff * L₀ ^ 5 := by
        have h1 : (j : ℝ) * (2 * 10 ^ 12 * L₀ ^ 4) ≤ 202 * 10 ^ 12 * B_coeff * L₀ ^ 5 := by
          calc (j : ℝ) * (2 * 10 ^ 12 * L₀ ^ 4)
              ≤ (101 * B_coeff * L₀) * (2 * 10 ^ 12 * L₀ ^ 4) :=
                mul_le_mul_of_nonneg_right hj_le (by positivity)
            _ = 202 * 10 ^ 12 * B_coeff * L₀ ^ 5 := by ring
        have hL5_gt1 : 1 < L₀ ^ 5 := one_lt_pow₀ hL₀_gt1 (by norm_num)
        have h1_le : 1 ≤ B_coeff * L₀ ^ 5 := by nlinarith
        linarith [hd_le]
      have hstep_loss :
          step_rad ≤
            Real.exp (-2 * 10 ^ 11 * B_coeff * ((Γ.card : ℝ) + 1) * (Real.log (4 / α)) ^ 4) := by
        dsimp only [step_rad]
        refine Real.exp_le_exp.mpr ?_
        have hL4 : (Real.log (4 / α)) ^ 4 ≤ L₀ ^ 4 := pow_le_pow_left₀ hL_nn hL_le_L₀ 4
        have hprod : 2 * 10 ^ 11 * B_coeff * ((Γ.card : ℝ) + 1) * (Real.log (4 / α)) ^ 4 ≤
            6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9 := by
          calc 2 * 10 ^ 11 * B_coeff * ((Γ.card : ℝ) + 1) * (Real.log (4 / α)) ^ 4
              ≤ 2 * 10 ^ 11 * B_coeff * (3 * 10 ^ 14 * B_coeff * L₀ ^ 5) * L₀ ^ 4 := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left hd_bound (by positivity)) hL4
                  (by positivity) (by positivity)
            _ = 6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9 := by ring
        linarith
      rcases schoen_sisask_step hs a ha_p ha_sum hρ_pos hρ_le1 hreg hA_sub hA_ne with
        ⟨ρ_rem, hρ_rem_pos, hρ_rem_lo, hsol_ge⟩ |
        ⟨Γ_next, ρ_next, A_next, hρ_next_pos, hρ_next_le1, hreg_next, hcard_next, hrad_next,
          hsub_next, hsol_next, hdens_next⟩
      · have hc_prod_ne : (∏ i : Fin s, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_p i
        refine ⟨Γ.card, ρ_rem, hρ_rem_pos, by linarith [hd_bound], ?_,
          Γ.image ((∏ i : Fin s, c i)⁻¹ * ·), card_image_mul (inv_ne_zero hc_prod_ne) Γ, ?_⟩
        · have h1 : step_rad ^ (j + 1) ≤ ρ_rem := by
            rw [pow_succ']
            exact (mul_le_mul hstep_loss hρ_ge (by positivity) (Real.exp_pos _).le).trans hρ_rem_lo
          have h2 : Real.exp (-8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) ≤ step_rad ^ (j + 1) := by
            dsimp only [step_rad]
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 102 * B_coeff * L₀ := by
              push_cast
              have : 1 ≤ B_coeff * L₀ := by nlinarith
              linarith
            have hmul : ((j + 1 : ℕ) : ℝ) * (6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9) ≤
                8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10 := by
              calc ((j + 1 : ℕ) : ℝ) * (6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9)
                  ≤ (102 * B_coeff * L₀) * (6 * 10 ^ 25 * B_coeff ^ 2 * L₀ ^ 9) :=
                    mul_le_mul_of_nonneg_right hj1 (by positivity)
                _ = 612 * 10 ^ 25 * B_coeff ^ 3 * L₀ ^ 10 := by ring
                _ ≤ 8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10 := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            linarith
          exact h2.trans h1
        · have hαs : α₀ ^ s ≤ α ^ s := pow_le_pow_left₀ hα₀.le hα_ge_α₀ s
          calc (α₀ ^ s / 2 ^ (s + 4)) *
                  ((bohrSet p (Γ.image ((∏ i : Fin s, c i)⁻¹ * ·)) ρ_rem).card : ℝ) ^ (s - 1)
              ≤ (α ^ s / 2 ^ (s + 4)) *
                  ((bohrSet p (Γ.image ((∏ i : Fin s, c i)⁻¹ * ·)) ρ_rem).card : ℝ) ^ (s - 1) := by
                gcongr
            _ ≤ (linEqSolCount c A : ℝ) := hsol_ge
            _ ≤ (linEqSolCount c A₀ : ℝ) := Nat.cast_le.mpr hsol_le
      · refine descent_loop hs a ha_p ha_sum hα₀ hα₀_le1 fuel (j + 1) Γ_next ρ_next A_next
          (by dsimp only [L₀] at hj_eq; omega) hρ_next_pos hρ_next_le1 hreg_next hsub_next
          (hsol_next.trans hsol_le) ?_ ?_ ?_
        · rw [pow_succ']
          have h1 : (1 + 1 / (50 * (s : ℝ))) ^ j * α₀ ≤ α :=
            (le_div_iff₀ hB_pos).mpr hA_dens
          calc (1 + 1 / (50 * (s : ℝ))) * (1 + 1 / (50 * (s : ℝ))) ^ j * α₀ *
                  ((bohrSet p Γ_next ρ_next).card : ℝ)
              = (1 + 1 / (50 * (s : ℝ))) * ((1 + 1 / (50 * (s : ℝ))) ^ j * α₀) *
                  ((bohrSet p Γ_next ρ_next).card : ℝ) := by ring
            _ ≤ (1 + 1 / (50 * (s : ℝ))) * α * ((bohrSet p Γ_next ρ_next).card : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by positivity)) (Nat.cast_nonneg _)
            _ ≤ (A_next.card : ℝ) := hdens_next
        · change (Γ_next.card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (2 * 10 ^ 12 * L₀ ^ 4)
          have hc' : (Γ_next.card : ℝ) ≤
              (Γ.card : ℝ) + 2 * 10 ^ 12 * (Real.log (4 / α)) ^ 4 := hcard_next
          have hL4 : (Real.log (4 / α)) ^ 4 ≤ L₀ ^ 4 := pow_le_pow_left₀ hL_nn hL_le_L₀ 4
          push_cast
          linarith [hc', hd_le, hL4]
        · rw [pow_succ']
          exact (mul_le_mul hstep_loss hρ_ge (by positivity) (Real.exp_pos _).le).trans hrad_next

/-- **Polylogarithmic counting for translation-invariant linear equations on prime `ZMod p`**:
given `s ≥ 5`, integer coefficients `a : Fin s → ℤ` summing to `0` that remain nonzero modulo a
prime `p`, and `A₀ ⊆ ZMod p` with `|A₀| ≥ α₀ * p` (`0 < α₀`), letting
`B_coeff = s + |∏ i, a i|`, we have
`exp (-10 ^ 43 * B_coeff ^ 5 * (log (4 / α₀)) ^ 15) * p ^ (s - 1) ≤ linEqSolCount c A₀`. -/
theorem exp_neg_polylog_mul_pow_le_linEqSolCount {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    (a : Fin s → ℤ) (ha_p : ∀ i, (a i : ZMod p) ≠ 0) (ha_sum : ∑ i, a i = 0)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {A₀ : Finset (ZMod p)}
    (hA₀ : α₀ * (p : ℝ) ≤ (A₀.card : ℝ)) :
    let B_coeff : ℝ := (s : ℝ) + (((∏ i : Fin s, a i).natAbs : ℝ))
    Real.exp (-10 ^ 43 * B_coeff ^ 5 * (Real.log (4 / α₀)) ^ 15) * (p : ℝ) ^ (s - 1) ≤
      (linEqSolCount (fun i ↦ (a i : ZMod p)) A₀ : ℝ) := by
  classical
  intro B_coeff
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hA₀_le_p : (A₀.card : ℝ) ≤ (p : ℝ) := by
    have h := Finset.card_le_univ A₀
    rwa [ZMod.card, ← Nat.cast_le (α := ℝ)] at h
  have hα₀_le1 : α₀ ≤ 1 := le_of_mul_le_mul_right (hA₀.trans (by linarith)) hp_pos
  set L₀ := Real.log (4 / α₀)
  have hL₀_gt1 : 1 < L₀ := by
    have h4 : (4 : ℝ) ≤ 4 / α₀ := (le_div_iff₀ hα₀).mpr (by linarith)
    have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) h4]
  have ha_ne : ∀ i, a i ≠ 0 := fun i h0 ↦ ha_p i (by simp [h0])
  have hM1 : (1 : ℝ) ≤ ((∏ i : Fin s, a i).natAbs : ℝ) :=
    Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i))
  have hs_ge5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hBc_ge6 : 6 ≤ B_coeff := by dsimp only [B_coeff]; linarith
  let J_max : ℕ := ⌊100 * (s : ℝ) * L₀⌋₊ + 1
  obtain ⟨d_fin, ρ_rem, hρ_rem_pos, hd_fin_le, hρ_rem_ge, Γ_rem, rfl, hsol_rem⟩ :=
    descent_loop hs a ha_p ha_sum hα₀ hα₀_le1 J_max 0 ∅ 1 A₀ (Nat.add_zero J_max)
      zero_lt_one le_rfl (isRegularBohrSet_empty 1)
      (by rw [bohrSet_empty]; exact Finset.subset_univ _) le_rfl
      (by rw [pow_zero, one_mul, bohrSet_empty, Finset.card_univ, ZMod.card]; exact hA₀)
      (by simp) (by simp)
  set K_grid : ℕ := max 1 ⌈2 * Real.sqrt 2 / ρ_rem⌉₊
  have hgrid : (p : ℝ) ≤ (K_grid : ℝ) ^ (2 * Γ_rem.card) * ((bohrSet p Γ_rem ρ_rem).card : ℝ) := by
    exact_mod_cast card_le_grid_pow_mul_card_bohrSet Γ_rem hρ_rem_pos
  have hK_pos : (0 : ℝ) < (K_grid : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hgrid_pow :
      (p : ℝ) ^ (s - 1) ≤
        (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1)) *
          ((bohrSet p Γ_rem ρ_rem).card : ℝ) ^ (s - 1) := by
    calc (p : ℝ) ^ (s - 1)
        ≤ ((K_grid : ℝ) ^ (2 * Γ_rem.card) * ((bohrSet p Γ_rem ρ_rem).card : ℝ)) ^ (s - 1) :=
          pow_le_pow_left₀ hp_pos.le hgrid (s - 1)
      _ = (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1)) *
            ((bohrSet p Γ_rem ρ_rem).card : ℝ) ^ (s - 1) := by rw [mul_pow, ← pow_mul]
  have hK_exp : (K_grid : ℝ) ≤ Real.exp (9 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) := by
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have hnum_le : 2 * Real.sqrt 2 / ρ_rem ≤ 4 / ρ_rem :=
      div_le_div_of_nonneg_right (by linarith) hρ_rem_pos.le
    have hceil_le : (K_grid : ℝ) ≤ 4 / ρ_rem + 1 := by
      dsimp only [K_grid]; push_cast
      refine max_le (by linarith [show 0 ≤ 4 / ρ_rem by positivity]) ?_
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt 2 / ρ_rem)).le]
    have h4_inv : 4 / ρ_rem + 1 ≤ 5 * Real.exp (8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) := by
      let E := Real.exp (8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10)
      have hge_neg : Real.exp (-8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) ≤ ρ_rem := hρ_rem_ge
      have hinv : ρ_rem⁻¹ ≤ E := by
        have h := inv_anti₀ (Real.exp_pos _) hge_neg
        rwa [← Real.exp_neg, show -(-8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) =
          8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10 by ring] at h
      have h1_le_exp : 1 ≤ E := Real.one_le_exp (by positivity)
      rw [div_eq_mul_inv]
      calc 4 * ρ_rem⁻¹ + 1 ≤ 4 * E + E :=
            add_le_add (mul_le_mul_of_nonneg_left hinv (by norm_num)) h1_le_exp
        _ = 5 * E := by ring
    have h5_exp : (5 : ℝ) ≤ Real.exp (10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) := by
      have : (5 : ℝ) ≤ 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10 := by
        have h1 : (1 : ℝ) ≤ B_coeff ^ 3 := one_le_pow₀ (by linarith)
        have h2 : (1 : ℝ) ≤ L₀ ^ 10 := one_le_pow₀ hL₀_gt1.le
        have : (1 : ℝ) ≤ B_coeff ^ 3 * L₀ ^ 10 := one_le_mul_of_one_le_of_one_le h1 h2
        linarith
      linarith [Real.add_one_le_exp (10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10)]
    calc (K_grid : ℝ)
        ≤ 5 * Real.exp (8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) := hceil_le.trans h4_inv
      _ ≤ Real.exp (10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) *
            Real.exp (8 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) :=
          mul_le_mul_of_nonneg_right h5_exp (Real.exp_pos _).le
      _ = Real.exp (9 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) := by
          rw [← Real.exp_add]; congr 1; ring
  have hgrid_factor_le :
      (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1)) ≤
        Real.exp (6 * 10 ^ 42 * B_coeff ^ 5 * L₀ ^ 15) := by
    calc (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1))
        ≤ (Real.exp (9 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10)) ^ (2 * Γ_rem.card * (s - 1)) :=
          pow_le_pow_left₀ hK_pos.le hK_exp _
      _ = Real.exp (((2 * Γ_rem.card * (s - 1) : ℕ) : ℝ) *
            (9 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (6 * 10 ^ 42 * B_coeff ^ 5 * L₀ ^ 15) := by
          refine Real.exp_le_exp.mpr ?_
          have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ B_coeff := by
            rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
            dsimp only [B_coeff]; linarith
          have hexp_n : ((2 * Γ_rem.card * (s - 1) : ℕ) : ℝ) ≤
              6 * 10 ^ 14 * B_coeff ^ 2 * L₀ ^ 5 := by
            push_cast
            calc 2 * (Γ_rem.card : ℝ) * ((s - 1 : ℕ) : ℝ)
                ≤ 2 * (3 * 10 ^ 14 * B_coeff * L₀ ^ 5) * B_coeff :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hd_fin_le zero_le_two) hs1_le
                    (Nat.cast_nonneg _) (by positivity)
              _ = 6 * 10 ^ 14 * B_coeff ^ 2 * L₀ ^ 5 := by ring
          calc ((2 * Γ_rem.card * (s - 1) : ℕ) : ℝ) * (9 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10)
              ≤ (6 * 10 ^ 14 * B_coeff ^ 2 * L₀ ^ 5) * (9 * 10 ^ 27 * B_coeff ^ 3 * L₀ ^ 10) :=
                mul_le_mul_of_nonneg_right hexp_n (by positivity)
            _ = 54 * 10 ^ 41 * B_coeff ^ 5 * L₀ ^ 15 := by ring
            _ ≤ 6 * 10 ^ 42 * B_coeff ^ 5 * L₀ ^ 15 := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hcoeff_inv_le :
      2 ^ (s + 4) / α₀ ^ s ≤ Real.exp (10 * B_coeff ^ 5 * L₀ ^ 15) := by
    have hα_eq : 1 / α₀ = (1 / 4) * Real.exp L₀ := by
      rw [show L₀ = Real.log (4 / α₀) from rfl, Real.exp_log (by positivity : 0 < 4 / α₀)]
      ring
    have h1α_le : 1 / α₀ ≤ Real.exp L₀ := by rw [hα_eq]; linarith [Real.exp_pos L₀]
    have h2_exp : (2 : ℝ) ^ (s + 4) ≤ Real.exp ((s : ℝ) + 4) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (2 : ℝ) ^ (s + 4) ≤ (Real.exp 1) ^ (s + 4) := pow_le_pow_left₀ zero_le_two h2e _
        _ = Real.exp (((s + 4 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((s : ℝ) + 4) := by congr 1; push_cast; ring
    have hα_pow : (1 / α₀) ^ s ≤ Real.exp ((s : ℝ) * L₀) := by
      calc (1 / α₀) ^ s ≤ (Real.exp L₀) ^ s := pow_le_pow_left₀ (by positivity) h1α_le s
        _ = Real.exp ((s : ℝ) * L₀) := (Real.exp_nat_mul _ _).symm
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    calc (2 : ℝ) ^ (s + 4) * (1 / α₀) ^ s
        ≤ Real.exp ((s : ℝ) + 4) * Real.exp ((s : ℝ) * L₀) :=
          mul_le_mul h2_exp hα_pow (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) + 4 + (s : ℝ) * L₀) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (10 * B_coeff ^ 5 * L₀ ^ 15) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : B_coeff ≤ B_coeff ^ 5 := by
            simpa using pow_le_pow_right₀ (by linarith : 1 ≤ B_coeff) (by norm_num : 1 ≤ 5)
          have h2 : L₀ ≤ L₀ ^ 15 := by
            simpa using pow_le_pow_right₀ hL₀_gt1.le (by norm_num : 1 ≤ 15)
          have hs_le : (s : ℝ) ≤ B_coeff := by dsimp only [B_coeff]; linarith
          have hprod : B_coeff * L₀ ≤ B_coeff ^ 5 * L₀ ^ 15 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have hge1 : 1 ≤ B_coeff ^ 5 * L₀ ^ 15 :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
              (one_le_pow₀ hL₀_gt1.le)
          nlinarith
  have hprod_total :
      Real.exp (-10 ^ 43 * B_coeff ^ 5 * L₀ ^ 15) *
        ((2 ^ (s + 4) / α₀ ^ s) * (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1))) ≤ 1 := by
    calc Real.exp (-10 ^ 43 * B_coeff ^ 5 * L₀ ^ 15) *
            ((2 ^ (s + 4) / α₀ ^ s) * (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1)))
        ≤ Real.exp (-10 ^ 43 * B_coeff ^ 5 * L₀ ^ 15) *
            (Real.exp (10 * B_coeff ^ 5 * L₀ ^ 15) *
              Real.exp (6 * 10 ^ 42 * B_coeff ^ 5 * L₀ ^ 15)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hcoeff_inv_le hgrid_factor_le (by positivity) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp ((-10 ^ 43 + 10 + 6 * 10 ^ 42) * B_coeff ^ 5 * L₀ ^ 15) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := by
          refine Real.exp_le_exp.mpr ?_
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)
      _ = 1 := Real.exp_zero
  calc Real.exp (-10 ^ 43 * B_coeff ^ 5 * L₀ ^ 15) * (p : ℝ) ^ (s - 1)
      ≤ Real.exp (-10 ^ 43 * B_coeff ^ 5 * L₀ ^ 15) *
          ((K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1)) *
            ((bohrSet p Γ_rem ρ_rem).card : ℝ) ^ (s - 1)) :=
        mul_le_mul_of_nonneg_left hgrid_pow (Real.exp_pos _).le
    _ = (Real.exp (-10 ^ 43 * B_coeff ^ 5 * L₀ ^ 15) *
          ((2 ^ (s + 4) / α₀ ^ s) * (K_grid : ℝ) ^ (2 * Γ_rem.card * (s - 1)))) *
          ((α₀ ^ s / 2 ^ (s + 4)) * ((bohrSet p Γ_rem ρ_rem).card : ℝ) ^ (s - 1)) := by
        have hαs_ne : α₀ ^ s ≠ 0 := pow_ne_zero s hα₀.ne'
        field_simp [hαs_ne]
    _ ≤ 1 * ((α₀ ^ s / 2 ^ (s + 4)) * ((bohrSet p Γ_rem ρ_rem).card : ℝ) ^ (s - 1)) :=
        mul_le_mul_of_nonneg_right hprod_total (by positivity)
    _ ≤ (linEqSolCount (fun i ↦ (a i : ZMod p)) A₀ : ℝ) := by rw [one_mul]; exact hsol_rem

end IterativeDescent

end ZMod
