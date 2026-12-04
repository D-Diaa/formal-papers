/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Pretentious.PrimeEnergyCore
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwillBilinear
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-Frequency Minor-Arc Short-Interval $L^2$ Variance Bounds

This module re-exports Pillar 2A from
`PaperLib.NumberTheory.Multiplicative.Pretentious.PrimeEnergyCore` (`shortIntervalTwistedL2`,
`exists_prime_additive_energy_le`, and `primeShift_L2_le_sqrt_sup_shortIntervalTwistedL2`) and
proves **Pillar 2B**:

* `PaperLib.Pretentious.exists_shortIntervalTwistedL2_minorArc_le`: uniform smallness of
  $V_f(X, H, \alpha)$ for every $1$-bounded multiplicative function $f$ at any minor-arc
  frequency $\alpha$, proved via Bessel's inequality, Dirichlet kernel cutoff, Ramaré's
  bilinear decomposition, Turán–Kubilius, and periodic arc overlap counting.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace PaperLib.Pretentious

/-! ### Pillar 2B: Fixed-$\alpha$ minor-arc short-interval $L^2$ variance bound -/

private lemma shortIntervalTwistedL2_le_dirichlet_cutoff {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {X : ℝ} {H K : ℕ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ≤ X / 4)
    (hK1 : 1 ≤ K) (h2KH : 2 * K ≤ H) (α : ℝ) :
    shortIntervalTwistedL2 f X H α ≤
      3 / ((K : ℝ) ^ 2) + (1 / X) * ∫ β in (-(K : ℝ) / (H : ℝ))..((K : ℝ) / (H : ℝ)),
        ‖∑ m ∈ Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H),
          f m * CircleMethod.stdExp (-((α + β) * (m : ℝ)))‖ ^ 2 := by
  set I_M := Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H); set Δ : ℝ := (K : ℝ) / (H : ℝ)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hX_pos : (0 : ℝ) < X := by linarith
  have hΔ_pos : 0 < Δ := div_pos hK_pos hH_pos
  have hΔ_le : Δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hH_pos two_pos]
    have h2K : (2 : ℝ) * (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast h2KH
    linarith
  let F : ℝ → ℂ := fun θ ↦ ∑ m ∈ I_M, f m * CircleMethod.stdExp (-(θ * (m : ℝ)))
  let KH : ℝ → ℂ := fun β ↦ (1 / (H : ℂ)) * ∑ j ∈ Finset.range H, CircleMethod.stdExp (β * (j : ℝ))
  have hcoeff : ∀ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F (α + β) * KH β * CircleMethod.stdExp (β * (y : ℝ)) =
        (1 / (H : ℂ)) * ∑ m ∈ Finset.Ico y (y + H), f m * CircleMethod.stdExp (-(α * (m : ℝ))) := by
    intro y hy
    have hrew : ∀ β : ℝ, F (α + β) * KH β * CircleMethod.stdExp (β * (y : ℝ)) =
        (1 / (H : ℂ)) * ∑ m ∈ I_M, ∑ j ∈ Finset.range H,
          (f m * CircleMethod.stdExp (-(α * (m : ℝ)))) *
            CircleMethod.stdExp ((((y + j : ℕ) : ℤ) - (m : ℤ) : ℤ) * β) := fun β ↦ by
      dsimp only [F, KH]
      calc (∑ m ∈ I_M, f m * CircleMethod.stdExp (-((α + β) * (m : ℝ)))) *
            ((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, CircleMethod.stdExp (β * (j : ℝ))) *
            CircleMethod.stdExp (β * (y : ℝ))
          = (1 / (H : ℂ)) * ((∑ m ∈ I_M, f m * CircleMethod.stdExp (-((α + β) * (m : ℝ)))) *
            (∑ j ∈ Finset.range H, CircleMethod.stdExp (β * (j : ℝ))) *
            CircleMethod.stdExp (β * (y : ℝ))) := by ring
        _ = _ := by
            congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp : CircleMethod.stdExp (-((α + β) * (m : ℝ))) *
                CircleMethod.stdExp (β * (j : ℝ)) * CircleMethod.stdExp (β * (y : ℝ)) =
                CircleMethod.stdExp (-(α * (m : ℝ))) *
                  CircleMethod.stdExp ((((y + j : ℕ) : ℤ) - (m : ℤ) : ℤ) * β) := by
              rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
              congr 1; push_cast; ring
            linear_combination (f m) * hexp
    simp_rw [hrew]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      have hinner : ∀ m ∈ I_M, ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ j ∈ Finset.range H, (f m * CircleMethod.stdExp (-(α * (m : ℝ)))) *
            CircleMethod.stdExp ((((y + j : ℕ) : ℤ) - (m : ℤ) : ℤ) * β) =
          if m ∈ Finset.Ico y (y + H) then f m * CircleMethod.stdExp (-(α * (m : ℝ))) else 0 := by
        intro m _; rw [intervalIntegral.integral_finsetSum]
        · have ht : ∀ j ∈ Finset.range H, ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              (f m * CircleMethod.stdExp (-(α * (m : ℝ)))) *
                CircleMethod.stdExp ((((y + j : ℕ) : ℤ) - (m : ℤ) : ℤ) * β) =
              if y + j = m then f m * CircleMethod.stdExp (-(α * (m : ℝ))) else 0 := fun j _ ↦ by
            rw [intervalIntegral.integral_const_mul]
            have h1 := integral_stdExp_int_mul_interval (((y + j : ℕ) : ℤ) - (m : ℤ)) (-1 / 2)
            rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1; rw [h1]
            by_cases he : y + j = m
            · simp only [he, sub_self, ↓reduceIte, mul_one]
            · have hnz : ((y + j : ℕ) : ℤ) - (m : ℤ) ≠ 0 := by omega
              simp only [he, hnz, ↓reduceIte, mul_zero]
          rw [Finset.sum_congr rfl ht]
          by_cases hm : m ∈ Finset.Ico y (y + H)
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), Finset.sum_eq_single (m - y)]
            · have := Finset.mem_Ico.mp hm; simp [show y + (m - y) = m by omega]
            · intro j _ hne; have := Finset.mem_Ico.mp hm; simp [show y + j ≠ m by omega]
            · intro hnot; have := Finset.mem_Ico.mp hm
              exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have := Finset.mem_range.mp hj
            exact ite_eq_right_iff.mpr fun heq ↦ (hm (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
        · intro j _; exact (by fun_prop : Continuous fun β : ℝ ↦
            (f m * CircleMethod.stdExp (-(α * (m : ℝ)))) *
              CircleMethod.stdExp ((((y + j : ℕ) : ℤ) - (m : ℤ) : ℤ) * β)).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [I_M, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      rcases Finset.mem_Ioc.mp hy with ⟨hy1, hy2⟩
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hm1, hm2⟩ ↦ ⟨⟨by omega, by omega⟩, ⟨hm1, hm2⟩⟩⟩
    · intro m _; exact (by fun_prop : Continuous fun β : ℝ ↦ ∑ j ∈ Finset.range H,
        (f m * CircleMethod.stdExp (-(α * (m : ℝ)))) *
          CircleMethod.stdExp ((((y + j : ℕ) : ℤ) - (m : ℤ) : ℤ) * β)).intervalIntegrable _ _
  have hbessel : shortIntervalTwistedL2 f X H α ≤
      (1 / X) * ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2 * ‖KH β‖ ^ 2 := by
    rw [shortIntervalTwistedL2_def]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs : ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (H : ℂ)) * ∑ m ∈ Finset.Ico y (y + H),
            f m * CircleMethod.stdExp (-(α * (m : ℝ)))‖ ^ 2 =
        ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ‖∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (F (α + β) * KH β) * CircleMethod.stdExp (β * (y : ℝ))‖ ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hcoeff y hy]
    rw [hs]; simpa only [norm_mul, mul_pow] using bessel_stdExp_symm (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊)
      (by dsimp only [F, KH]; fun_prop : Continuous fun β ↦ F (α + β) * KH β)
  have hKH_le1 : ∀ β : ℝ, ‖KH β‖ ^ 2 ≤ 1 := fun β ↦ by
    have h1 : ‖KH β‖ ≤ 1 := by
      dsimp only [KH]; rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      calc (H : ℝ)⁻¹ * ‖∑ j ∈ Finset.range H, CircleMethod.stdExp (β * (j : ℝ))‖
          ≤ (H : ℝ)⁻¹ * ∑ j ∈ Finset.range H, ‖CircleMethod.stdExp (β * (j : ℝ))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 1 := by simp [inv_mul_cancel₀ hH_pos.ne']
    nlinarith [norm_nonneg (KH β)]
  have hKH_tail : ∀ β : ℝ, |β| ≤ 1 / 2 → Δ ≤ |β| → ‖KH β‖ ^ 2 ≤ 1 / ((K : ℝ) ^ 2) := by
    intro β hβ_half hβ_ge
    have hdist : Real.distInt β = |β| := distInt_eq_abs_of_abs_le_half hβ_half
    have hsum_eq : ∑ j ∈ Finset.range H, CircleMethod.stdExp (β * (j : ℝ)) =
        ∑ k ∈ Finset.Ioc (-1 : ℤ) (-1 + (H : ℤ)), CircleMethod.stdExp ((k : ℝ) * β) :=
      Finset.sum_bij (fun j _ ↦ (j : ℤ)) (fun j hj ↦ by
        have := Finset.mem_range.mp hj; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Int.ofNat_inj.mp h) (fun k hk ↦ by
          rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
          exact ⟨k.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩)
        (fun _ _ ↦ by congr 1; push_cast; ring)
    have hcap := (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := -1) (B := -1 + (H : ℤ))
      (by omega) β).trans (Real.expSumCap_le_inv_distInt (hdist.symm ▸ lt_of_lt_of_le hΔ_pos hβ_ge))
    rw [← hsum_eq, hdist] at hcap
    have hKH_le : ‖KH β‖ ≤ 1 / (K : ℝ) := by
      dsimp only [KH]; rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      calc (H : ℝ)⁻¹ * ‖∑ j ∈ Finset.range H, CircleMethod.stdExp (β * (j : ℝ))‖
          ≤ (H : ℝ)⁻¹ * |β|⁻¹ := mul_le_mul_of_nonneg_left hcap (by positivity)
        _ ≤ (H : ℝ)⁻¹ * Δ⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hΔ_pos hβ_ge) (by positivity)
        _ = 1 / (K : ℝ) := by dsimp only [Δ]; field_simp [hH_pos.ne', hK_pos.ne']
    calc ‖KH β‖ ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hKH_le 2
      _ = 1 / ((K : ℝ) ^ 2) := by ring
  have hcp : Continuous fun β ↦ ‖F (α + β)‖ ^ 2 * ‖KH β‖ ^ 2 := by dsimp only [F, KH]; fun_prop
  have hcF : Continuous fun β ↦ ‖F (α + β)‖ ^ 2 := by dsimp only [F]; fun_prop
  have hsplit_int : ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2 * ‖KH β‖ ^ 2 ≤
      (1 / ((K : ℝ) ^ 2)) * (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2) +
        ∫ β in (-Δ)..Δ, ‖F (α + β)‖ ^ 2 := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcp.intervalIntegrable (μ := volume) (-1 / 2) (-Δ))
      (hcp.intervalIntegrable (μ := volume) (-Δ) (1 / 2))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcp.intervalIntegrable (μ := volume) (-Δ) Δ)
      (hcp.intervalIntegrable (μ := volume) Δ (1 / 2))).symm
    have hF1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcF.intervalIntegrable (μ := volume) (-1 / 2) (-Δ))
      (hcF.intervalIntegrable (μ := volume) (-Δ) (1 / 2))).symm
    have hF2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcF.intervalIntegrable (μ := volume) (-Δ) Δ)
      (hcF.intervalIntegrable (μ := volume) Δ (1 / 2))).symm
    have hleft : ∫ β in (-1 / 2 : ℝ)..(-Δ), ‖F (α + β)‖ ^ 2 * ‖KH β‖ ^ 2 ≤
        ∫ β in (-1 / 2 : ℝ)..(-Δ), (1 / ((K : ℝ) ^ 2)) * ‖F (α + β)‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) (hcp.intervalIntegrable _ _)
        ((hcF.const_mul _).intervalIntegrable _ _) fun β hβ ↦ by
          have habs : |β| = -β := abs_of_nonpos (by linarith [hβ.2])
          have := hKH_tail β (by linarith [hβ.1]) (by linarith [hβ.2])
          nlinarith [sq_nonneg ‖F (α + β)‖]
    have hright : ∫ β in Δ..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2 * ‖KH β‖ ^ 2 ≤
        ∫ β in Δ..(1 / 2 : ℝ), (1 / ((K : ℝ) ^ 2)) * ‖F (α + β)‖ ^ 2 :=
      intervalIntegral.integral_mono_on hΔ_le (hcp.intervalIntegrable _ _)
        ((hcF.const_mul _).intervalIntegrable _ _) fun β hβ ↦ by
          have habs : |β| = β := abs_of_nonneg (by linarith [hβ.1])
          have := hKH_tail β (by linarith [hβ.2]) (by linarith [hβ.1])
          nlinarith [sq_nonneg ‖F (α + β)‖]
    have hmid : ∫ β in (-Δ)..Δ, ‖F (α + β)‖ ^ 2 * ‖KH β‖ ^ 2 ≤ ∫ β in (-Δ)..Δ, ‖F (α + β)‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) (hcp.intervalIntegrable _ _)
        (hcF.intervalIntegrable _ _) fun β _ ↦ by nlinarith [hKH_le1 β, sq_nonneg ‖F (α + β)‖]
    have hmid_nn : 0 ≤ ∫ β in (-Δ)..Δ, ‖F (α + β)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    rw [intervalIntegral.integral_const_mul] at hleft hright
    rw [h1, h2, hF1, hF2]; nlinarith [show (0 : ℝ) ≤ 1 / ((K : ℝ) ^ 2) by positivity]
  have hF_full : ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2 ≤ 3 * X := by
    have hrew : ∀ β : ℝ, F (α + β) = ∑ m ∈ I_M,
        (f m * CircleMethod.stdExp (-(α * (m : ℝ)))) * CircleMethod.stdExp (-(β * (m : ℝ))) :=
      fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_assoc, ← CircleMethod.stdExp_add]; congr 2; ring
    simp_rw [hrew]
    have hp := parseval_nat_stdExp_neg I_M
      (fun m ↦ f m * CircleMethod.stdExp (-(α * (m : ℝ)))) (-1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hp; rw [hp]
    have hcard : (I_M.card : ℝ) ≤ 3 * X := by
      dsimp only [I_M]
      have hle_fl : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ + H := by
        have := Nat.floor_mono (show X ≤ 2 * X by linarith); omega
      rw [Nat.card_Ioc, Nat.cast_sub hle_fl, Nat.cast_add]
      linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X), Nat.lt_floor_add_one X]
    calc _ ≤ ∑ _m ∈ I_M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; nlinarith [hf m, norm_nonneg (f m)]
      _ = (I_M.card : ℝ) := by simp
      _ ≤ 3 * X := hcard
  have htail_bd : (1 / X) * ((1 / ((K : ℝ) ^ 2)) *
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2) ≤ 3 / ((K : ℝ) ^ 2) :=
    calc _ ≤ (1 / X) * ((1 / ((K : ℝ) ^ 2)) * (3 * X)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hF_full (by positivity)) (by positivity)
      _ = _ := by field_simp [hX_pos.ne']
  rw [show -(K : ℝ) / (H : ℝ) = -Δ by dsimp only [Δ]; ring]
  calc shortIntervalTwistedL2 f X H α
      ≤ (1 / X) * ((1 / ((K : ℝ) ^ 2)) * (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F (α + β)‖ ^ 2) +
          ∫ β in (-Δ)..Δ, ‖F (α + β)‖ ^ 2) :=
        hbessel.trans (mul_le_mul_of_nonneg_left hsplit_int (by positivity))
    _ ≤ _ := by rw [mul_add]; linarith

private lemma integral_periodic_arc_eq {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) {L : ℝ} (hL0 : 0 < L) (hL : L ≤ 1 / 4) (x : ℝ) :
    ∫ γ in (x - L)..(x + L), g γ =
      ∫ γ in (0 : ℝ)..1, g γ * (if Real.distInt (γ - x) ≤ L then 1 else 0) := by
  let S : Set ℝ := {γ : ℝ | Real.distInt (γ - x) ≤ L}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  let φ : ℝ → ℝ := fun γ ↦ g γ * (if Real.distInt (γ - x) ≤ L then 1 else 0)
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦ by
    have heq : φ = S.indicator g := funext fun γ ↦ by
      by_cases h : Real.distInt (γ - x) ≤ L <;> simp [φ, S, Set.indicator, h]
    rw [heq, intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hg_cont.intervalIntegrable a b)).indicator hS
  have hφ_per : Function.Periodic φ 1 := fun γ ↦ by
    dsimp only [φ]; rw [hg_per γ, show γ + 1 - x = (γ - x) + 1 by ring, Real.distInt_add_one]
  have hshift := hφ_per.intervalIntegral_add_eq (x - 1 / 2) 0
  rw [zero_add, show x - 1 / 2 + 1 = x + 1 / 2 by ring] at hshift
  rw [← hshift, ← intervalIntegral.integral_add_adjacent_intervals (hφ_int (x - 1 / 2) (x - L))
    (hφ_int (x - L) (x + 1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hφ_int (x - L) (x + L))
      (hφ_int (x + L) (x + 1 / 2))]
  have hzl : ∫ γ in (x - 1 / 2)..(x - L), φ γ = 0 := by
    rw [← intervalIntegral.integral_zero (a := x - 1 / 2) (b := x - L)]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ γ ∂volume, γ ≠ x - L := by rw [ae_iff]; simp
    filter_upwards [hne] with γ hγ hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hlt : γ < x - L := lt_of_le_of_ne hmem.2 hγ
    have hd : Real.distInt (γ - x) = |γ - x| := distInt_eq_abs_of_abs_le_half
      (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    have hgt : L < |γ - x| := by rw [abs_of_neg (by linarith)]; linarith
    dsimp only [φ]; rw [hd, ite_eq_right_iff.mpr (fun h ↦ by linarith), mul_zero]
  have hzr : ∫ γ in (x + L)..(x + 1 / 2), φ γ = 0 := by
    rw [← intervalIntegral.integral_zero (a := x + L) (b := x + 1 / 2)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with γ hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hd : Real.distInt (γ - x) = |γ - x| := distInt_eq_abs_of_abs_le_half
      (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    have hgt : L < |γ - x| := by rw [abs_of_pos (by linarith [hmem.1])]; linarith [hmem.1]
    dsimp only [φ]; rw [hd, ite_eq_right_iff.mpr (fun h ↦ by linarith), mul_zero]
  have hmid : ∫ γ in (x - L)..(x + L), φ γ = ∫ γ in (x - L)..(x + L), g γ :=
    intervalIntegral.integral_congr fun γ hmem ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hmem
      have hd : Real.distInt (γ - x) = |γ - x| := distInt_eq_abs_of_abs_le_half
        (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      have hle : |γ - x| ≤ L := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      dsimp only [φ]; rw [hd, ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), mul_one]
  rw [hzl, hzr, hmid, zero_add, add_zero]

private lemma card_arc_overlap_le {R α : ℝ} {K H W q : ℕ} {a : ℤ}
    (hR2 : 2 ≤ R) (hW2 : 2 ≤ W) (hK1 : 1 ≤ K) (hW4H : W ^ 4 ≤ H)
    (hRW2H : R * (W : ℝ) ^ 2 ≤ (H : ℝ)) (hcop : a.natAbs.Coprime q) (hWq : W < q)
    (hqHW : (q : ℝ) ≤ (H : ℝ) / (W : ℝ))
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (H : ℝ)))
    {P : Finset ℕ} (hP : ∀ p ∈ P, R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * R) (γ : ℝ) :
    ((P.filter (fun p : ℕ ↦ Real.distInt (γ - (p : ℝ) * α) ≤
        2 * R * ((K : ℝ) / (H : ℝ)))).card : ℝ) ≤
      R * (23 * (K : ℝ) / (W : ℝ) + 2 / R) := by
  classical
  set F := P.filter (fun p : ℕ ↦ Real.distInt (γ - (p : ℝ) * α) ≤ 2 * R * ((K : ℝ) / (H : ℝ)))
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have h1 : 1 ≤ W ^ 4 := one_le_pow₀ (by omega)
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1.trans hW4H)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hq_pos : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
  have : NeZero q := ⟨hq_pos.ne'⟩
  by_cases hF : F.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hF
    have hp₀_P : p₀ ∈ P := (Finset.mem_filter.mp hp₀).1
    have hp₀_d : Real.distInt (γ - (p₀ : ℝ) * α) ≤ 2 * R * ((K : ℝ) / (H : ℝ)) :=
      (Finset.mem_filter.mp hp₀).2
    set ε : ℝ := 4 * R * (K : ℝ) / (H : ℝ) + R * (W : ℝ) / ((q : ℝ) * (H : ℝ))
    set S_res : Finset (ZMod q) := Finset.univ.filter fun z ↦
      Real.distInt ((z.val : ℝ) / (q : ℝ)) ≤ ε
    let ψ : ℕ → ZMod q := fun p ↦ ((p : ZMod q) - (p₀ : ZMod q)) * (a : ZMod q)
    have hmaps : ∀ p ∈ F, ψ p ∈ S_res := fun p hp ↦ by
      have hpP := (Finset.mem_filter.mp hp).1; have hpd := (Finset.mem_filter.mp hp).2
      have h2R : 2 * R * ((K : ℝ) / (H : ℝ)) = 2 * R * (K : ℝ) / (H : ℝ) := by ring
      rw [h2R] at hpd hp₀_d
      have hd1 : Real.distInt (((p : ℤ) - (p₀ : ℤ) : ℤ) * α) ≤ 4 * R * (K : ℝ) / (H : ℝ) := by
        have htri := Real.distInt_sub_le ((p : ℝ) * α) γ ((p₀ : ℝ) * α)
        rw [Real.distInt_sub_comm ((p : ℝ) * α) γ] at htri
        rw [show (((p : ℤ) - (p₀ : ℤ) : ℤ) : ℝ) * α = (p : ℝ) * α - (p₀ : ℝ) * α by push_cast; ring]
        have h4 : 2 * R * (K : ℝ) / (H : ℝ) + 2 * R * (K : ℝ) / (H : ℝ) =
            4 * R * (K : ℝ) / (H : ℝ) := by ring
        linarith
      have habs_diff : |(((p : ℤ) - (p₀ : ℤ) : ℤ) : ℝ)| ≤ R := by
        have := hP p hpP; have := hP p₀ hp₀_P; push_cast
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hd2 : Real.distInt ((((p : ℤ) - (p₀ : ℤ)) * a : ℤ) / (q : ℝ)) ≤ ε := by
        have htri := Real.distInt_sub_le ((((p : ℤ) - (p₀ : ℤ)) * a : ℤ) / (q : ℝ))
          ((((p : ℤ) - (p₀ : ℤ) : ℤ) : ℝ) * α) 0
        rw [sub_zero, sub_zero] at htri
        have hdiff : Real.distInt ((((p : ℤ) - (p₀ : ℤ)) * a : ℤ) / (q : ℝ) -
            (((p : ℤ) - (p₀ : ℤ) : ℤ) : ℝ) * α) ≤ R * (W : ℝ) / ((q : ℝ) * (H : ℝ)) := by
          refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
          rw [Int.cast_zero, sub_zero, show ((((p : ℤ) - (p₀ : ℤ)) * a : ℤ) : ℝ) / (q : ℝ) -
              (((p : ℤ) - (p₀ : ℤ) : ℤ) : ℝ) * α =
              -((((p : ℤ) - (p₀ : ℤ) : ℤ) : ℝ) * (α - (a : ℝ) / (q : ℝ))) by push_cast; ring,
            abs_neg, abs_mul]
          calc _ ≤ R * ((W : ℝ) / ((q : ℝ) * (H : ℝ))) :=
                mul_le_mul habs_diff happrox (abs_nonneg _) (by linarith)
            _ = _ := by ring
        dsimp only [ε]; linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : (((((p : ℤ) - (p₀ : ℤ)) * a : ℤ)) : ZMod q) = (((ψ p).val : ℤ) : ZMod q) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp only [ψ]; push_cast; ring
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp h1
      have hkR : ((ψ p).val : ℝ) = ((((p : ℤ) - (p₀ : ℤ)) * a : ℤ) : ℝ) + (k : ℝ) * (q : ℝ) := by
        have : ((ψ p).val : ℤ) = ((p : ℤ) - (p₀ : ℤ)) * a + k * (q : ℤ) := by linarith
        exact_mod_cast this
      have hdiv : ((ψ p).val : ℝ) / (q : ℝ) =
          ((((p : ℤ) - (p₀ : ℤ)) * a : ℤ) : ℝ) / (q : ℝ) + (k : ℤ) := by
        rw [hkR]; field_simp [hq_posR.ne']
      rwa [hdiv, Real.distInt_add_intCast]
    have hS_res_card : (S_res.card : ℝ) ≤ 2 * (q : ℝ) * ε + 1 := by
      set B : ℕ := ⌊(q : ℝ) * ε⌋₊
      have hsub : S_res.image ZMod.val ⊆ Finset.range (B + 1) ∪ Finset.Ico (q - B) q := by
        intro n hn; rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
        have hz_lt : z.val < q := z.val_lt; have hd := (Finset.mem_filter.mp hz).2
        obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((z.val : ℝ) / (q : ℝ)); rw [hm] at hd
        have h01 : 0 ≤ (z.val : ℝ) / (q : ℝ) ∧ (z.val : ℝ) / (q : ℝ) < 1 :=
          ⟨by positivity, (div_lt_one hq_posR).mpr (by exact_mod_cast hz_lt)⟩
        by_cases hle : (z.val : ℝ) / (q : ℝ) ≤ ε
        · have h1 : (z.val : ℝ) ≤ (q : ℝ) * ε := by rwa [div_le_iff₀ hq_posR, mul_comm] at hle
          have h2 : z.val ≤ B := (Nat.le_floor_iff (by positivity)).mpr h1
          exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
        · by_cases hge : 1 - (z.val : ℝ) / (q : ℝ) ≤ ε
          · have h1 : ((q - z.val : ℕ) : ℝ) ≤ (q : ℝ) * ε := by
              rw [Nat.cast_sub hz_lt.le]
              have := mul_le_mul_of_nonneg_left hge hq_posR.le
              have hs : (q : ℝ) * (1 - (z.val : ℝ) / (q : ℝ)) = (q : ℝ) - (z.val : ℝ) := by
                field_simp [hq_posR.ne']
              linarith
            have h2 : q - z.val ≤ B := (Nat.le_floor_iff (by positivity)).mpr h1
            exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hz_lt⟩)
          · exfalso; rcases lt_trichotomy m 0 with hlt | rfl | hgt
            · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              rw [abs_of_nonneg (by linarith)] at hd; linarith
            · rw [Int.cast_zero, sub_zero, abs_of_nonneg h01.1] at hd; exact hle hd
            · by_cases hm1 : m = 1
              · subst hm1; rw [Int.cast_one, abs_of_neg (by linarith)] at hd
                exact hge (by linarith)
              · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
                rw [abs_of_nonpos (by linarith)] at hd; linarith
      have hcard_le : S_res.card ≤ 2 * B + 1 := by
        rw [← Finset.card_image_of_injective S_res (ZMod.val_injective q)]
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        simp only [Finset.card_range, Nat.card_Ico] at h2; omega
      have hcast : (S_res.card : ℝ) ≤ 2 * (B : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith [Nat.floor_le (by positivity : 0 ≤ (q : ℝ) * ε)]
    have hfiber : ∀ z ∈ S_res, ((F.filter (fun p ↦ ψ p = z)).card : ℝ) ≤ R / (q : ℝ) + 2 := by
      intro z _; set A := ⌊R⌋₊; set B := ⌊2 * R⌋₊
      have hAB_le : ((B - A : ℕ) : ℝ) ≤ R + 1 := by
        rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
        linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * R), Nat.lt_floor_add_one R]
      have hcard : (F.filter (fun p ↦ ψ p = z)).card ≤ (B - A) / q + 1 := by
        have hinj : Set.InjOn (fun p ↦ (p - (A + 1)) / q)
            ((F.filter (fun p ↦ ψ p = z) : Finset ℕ) : Set ℕ) := by
          intro p₁ hp₁ p₂ hp₂ hdiv; dsimp only at hdiv
          have hP₁ := hP p₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
          have hP₂ := hP p₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
          have hA₁ : A + 1 ≤ p₁ := by have : A < p₁ := (Nat.floor_lt (by linarith)).mpr hP₁.1; omega
          have hA₂ : A + 1 ≤ p₂ := by have : A < p₂ := (Nat.floor_lt (by linarith)).mpr hP₂.1; omega
          have ha_unit : IsUnit (a : ZMod q) := by
            have h1 : IsUnit ((a.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
            rcases Int.natAbs_eq a with hpos | hneg
            · rwa [← Int.cast_natCast, ← hpos] at h1
            · have hnegZ : ((a.natAbs : ℕ) : ZMod q) = -(a : ZMod q) := by
                have : (a.natAbs : ℤ) = -a := by omega
                rw [← Int.cast_natCast, this, Int.cast_neg]
              rw [hnegZ] at h1
              rcases isUnit_iff_exists_inv.mp h1 with ⟨u, hu⟩
              exact isUnit_iff_exists_inv.mpr ⟨-u, by linear_combination hu⟩
          have hZ_eq : (p₁ : ZMod q) = (p₂ : ZMod q) := sub_left_inj.mp
            (ha_unit.mul_right_cancel
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
          have hmod_sub : (p₁ - (A + 1)) % q = (p₂ - (A + 1)) % q :=
            (ZMod.natCast_eq_natCast_iff' _ _ q).mp
              (by rw [Nat.cast_sub hA₁, Nat.cast_sub hA₂, hZ_eq])
          have : p₁ - (A + 1) = p₂ - (A + 1) := by
            rw [← Nat.div_add_mod (p₁ - (A + 1)) q, ← Nat.div_add_mod (p₂ - (A + 1)) q, hdiv,
              hmod_sub]
          omega
        refine (Finset.card_le_card_of_injOn (fun p ↦ (p - (A + 1)) / q) (fun p hp ↦ by
          have hPp := hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hAp : A < p := (Nat.floor_lt (by linarith)).mpr hPp.1
          have hp_le : p ≤ B := (Nat.le_floor_iff (by linarith)).mpr hPp.2
          have hsub_le : p - (A + 1) ≤ B - A := by omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)))
          hinj).trans (by rw [Finset.card_range])
      have hcR : ((F.filter (fun p ↦ ψ p = z)).card : ℝ) ≤ (((B - A) / q : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard
      have hdiv1 : (((B - A) / q : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
      have hdiv2 : ((B - A : ℕ) : ℝ) / (q : ℝ) ≤ (R + 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right hAB_le hq_posR.le
      have h1q : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_posR).mpr (by exact_mod_cast hq_pos)
      rw [add_div] at hdiv2; linarith only [hcR, hdiv1, hdiv2, h1q]
    have hF_le : (F.card : ℝ) ≤ (R / (q : ℝ) + 2) * (2 * (q : ℝ) * ε + 1) := by
      have hfib : (F.card : ℝ) = ∑ z ∈ S_res, ((F.filter (fun p ↦ ψ p = z)).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
      rw [hfib]
      calc _ ≤ ∑ _z ∈ S_res, (R / (q : ℝ) + 2) := Finset.sum_le_sum hfiber
        _ = (S_res.card : ℝ) * (R / (q : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (q : ℝ) * ε + 1) * (R / (q : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right hS_res_card (by positivity)
        _ = _ := by ring
    have hW_lt_q : (W : ℝ) ≤ (q : ℝ) := by exact_mod_cast hWq.le
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hW_ge2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW2
    have hW4_le : (W : ℝ) ^ 4 ≤ (H : ℝ) := by exact_mod_cast hW4H
    have ht1 : 8 * R * (K : ℝ) / (H : ℝ) ≤ 4 * (K : ℝ) / (W : ℝ) := by
      rw [div_le_div_iff₀ hH_pos hW_pos]
      have hW2_le : 2 * (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_ge2]
      have h1 : 2 * R * (W : ℝ) ≤ R * (W : ℝ) ^ 2 := by nlinarith only [hR2, hW2_le]
      have h2 : 2 * R * (W : ℝ) ≤ (H : ℝ) := h1.trans hRW2H
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ))
      have h4 : 8 * R * (K : ℝ) * (W : ℝ) = 4 * (K : ℝ) * (2 * R * (W : ℝ)) := by ring
      linarith only [h3, h4]
    have ht2 : 2 * R * (W : ℝ) / ((q : ℝ) * (H : ℝ)) ≤ (K : ℝ) / (W : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hq_posR hH_pos) hW_pos]
      have h1 : 2 * (H : ℝ) ≤ (q : ℝ) * (H : ℝ) := by nlinarith only [hW_ge2, hW_lt_q, hH_pos]
      have h2 : 2 * R * (W : ℝ) ^ 2 ≤ (q : ℝ) * (H : ℝ) := by linarith only [hRW2H, h1]
      have h3 := mul_le_mul_of_nonneg_left hK_ge1 (by positivity : (0 : ℝ) ≤ (q : ℝ) * (H : ℝ))
      have h4 : 2 * R * (W : ℝ) * (W : ℝ) = 2 * R * (W : ℝ) ^ 2 := by ring
      have h5 : (q : ℝ) * (H : ℝ) * (K : ℝ) = (K : ℝ) * ((q : ℝ) * (H : ℝ)) := by ring
      linarith only [h2, h3, h4, h5]
    have ht3 : 1 / (q : ℝ) ≤ (K : ℝ) / (W : ℝ) := by
      rw [div_le_div_iff₀ hq_posR hW_pos]; nlinarith only [hW_lt_q, hK_ge1, hW_pos]
    have ht4 : 16 * (q : ℝ) * (K : ℝ) / (H : ℝ) ≤ 16 * (K : ℝ) / (W : ℝ) := by
      have hqW : (q : ℝ) * (W : ℝ) ≤ (H : ℝ) := (le_div_iff₀ hW_pos).mp hqHW
      rw [div_le_div_iff₀ hH_pos hW_pos]
      have h3 := mul_le_mul_of_nonneg_left hqW (by positivity : (0 : ℝ) ≤ 16 * (K : ℝ))
      have h4 : 16 * (q : ℝ) * (K : ℝ) * (W : ℝ) = 16 * (K : ℝ) * ((q : ℝ) * (W : ℝ)) := by ring
      linarith only [h3, h4]
    have ht5 : 4 * (W : ℝ) / (H : ℝ) ≤ (K : ℝ) / (W : ℝ) := by
      rw [div_le_div_iff₀ hH_pos hW_pos]
      have h1 : 4 * (W : ℝ) ^ 2 ≤ (W : ℝ) ^ 4 := by
        nlinarith only [hW_ge2, sq_nonneg ((W : ℝ) - 2)]
      have h2 : 4 * (W : ℝ) ^ 2 ≤ (H : ℝ) := h1.trans hW4_le
      have h3 := mul_le_mul_of_nonneg_left hK_ge1 hH_pos.le
      linarith only [h2, h3]
    have hexp : (R / (q : ℝ) + 2) * (2 * (q : ℝ) * ε + 1) =
        R * (8 * R * (K : ℝ) / (H : ℝ) + 2 * R * (W : ℝ) / ((q : ℝ) * (H : ℝ)) + 1 / (q : ℝ) +
          16 * (q : ℝ) * (K : ℝ) / (H : ℝ) + 4 * (W : ℝ) / (H : ℝ) + 2 / R) := by
      dsimp only [ε]; field_simp [hq_posR.ne', hH_pos.ne', (by linarith only [hR2] : R ≠ 0)]; ring
    have hsum23 : 4 * (K : ℝ) / (W : ℝ) + (K : ℝ) / (W : ℝ) + (K : ℝ) / (W : ℝ) +
        16 * (K : ℝ) / (W : ℝ) + (K : ℝ) / (W : ℝ) = 23 * (K : ℝ) / (W : ℝ) := by ring
    rw [hexp] at hF_le
    exact hF_le.trans (mul_le_mul_of_nonneg_left
      (by linarith only [ht1, ht2, ht3, ht4, ht5, hsum23]) (by linarith only [hR2]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]; positivity

private lemma primesInRange_biUnion_blocks (W₁ r : ℝ) (hW₁ : 0 ≤ W₁) (hr : 1 ≤ r) (J : ℕ) :
    (Finset.range J).biUnion
        (fun j ↦ Pretentious.primesInRange (W₁ * r ^ j) (W₁ * r ^ (j + 1))) =
      Pretentious.primesInRange W₁ (W₁ * r ^ J) := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.biUnion_empty, pow_zero, mul_one]
    ext p; simp only [Finset.notMem_empty, Pretentious.mem_primesInRange, false_iff]; intro h
    linarith
  | succ J ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
    exact Pretentious.primesInRange_union_primesInRange
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hr) hW₁)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.le_succ J)) hW₁)

private lemma sum_range_inv_r_pow_le {W₁ η : ℝ} (hW₁ : 0 < W₁) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (J : ℕ) :
    ∑ j ∈ Finset.range J, 1 / (W₁ * (1 + η) ^ j) ≤ 2 / (η * W₁) := by
  set r : ℝ := 1 + η
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2 : r ≤ 2 := by dsimp [r]; linarith
  have hrw : ∑ j ∈ Finset.range J, 1 / (W₁ * r ^ j) =
      (1 / W₁) * ∑ j ∈ Finset.range J, (r⁻¹) ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [one_div_mul_eq_div, inv_pow, one_div, mul_inv, mul_comm]; ring
  rw [hrw]
  have hrinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have h1sub_pos : 0 < 1 - r⁻¹ := by linarith
  have hsl : ∑ j ∈ Finset.range J, (r⁻¹) ^ j ≤ (1 - r⁻¹)⁻¹ := by
    rw [geom_sum_eq hrinv_lt.ne,
      show (r⁻¹ ^ J - 1) / (r⁻¹ - 1) = (1 - r⁻¹ ^ J) * (1 - r⁻¹)⁻¹ by
        rw [div_eq_mul_inv, ← neg_mul_neg, neg_sub, ← inv_neg, neg_sub]]
    have hnn : 0 ≤ (1 - r⁻¹)⁻¹ := inv_nonneg.mpr h1sub_pos.le
    have hpow : 0 ≤ r⁻¹ ^ J := pow_nonneg (inv_nonneg.mpr (by linarith)) J
    nlinarith
  have h1r : (1 - r⁻¹)⁻¹ ≤ 2 / η := by
    have heq : (1 - r⁻¹)⁻¹ = r / η := by
      dsimp only [r]; field_simp [hη0.ne', (by linarith : 1 + η ≠ 0)]; ring
    rw [heq]; exact div_le_div_of_nonneg_right hr2 hη0.le
  calc (1 / W₁) * ∑ j ∈ Finset.range J, (r⁻¹) ^ j
      ≤ (1 / W₁) * (2 / η) := mul_le_mul_of_nonneg_left (hsl.trans h1r) (by positivity)
    _ = 2 / (η * W₁) := by ring

/-- Ramaré error $L^2$ bound on `I_M = (⌊X⌋, ⌊2X⌋ + H]`. -/
private lemma ramare_err_L2_le {f : ArithmeticFunction ℂ} (hf_mul : f.IsMultiplicative)
    (hf_bd : ∀ n, ‖f n‖ ≤ 1) {X η A₀ : ℝ} {W₁ J H : ℕ}
    (hX : 1 ≤ X) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hA₀ : 1 ≤ A₀) (hW₁ : 4 ≤ W₁)
    (hH_pos : 1 ≤ H) (hHX : (H : ℝ) ≤ X / 4) (h1X : 1 / X ≤ η)
    (hA_ge : A₀ ≤ ∑ p ∈ Pretentious.primesInRange (W₁ : ℝ) ((W₁ : ℝ) * (1 + η) ^ J),
      (1 : ℝ) / (p : ℝ)) :
    let r : ℝ := 1 + η
    let W₂ : ℝ := (W₁ : ℝ) * r ^ J
    let I_M := Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H)
    let P_all := Pretentious.primesInRange (W₁ : ℝ) W₂
    let c : ℕ → ℂ := fun k ↦ f k / (((P_all.filter (· ∣ k)).card + 1 : ℕ) : ℂ)
    let b : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range J,
      ∑ p ∈ Pretentious.primesInRange ((W₁ : ℝ) * r ^ j) ((W₁ : ℝ) * r ^ (j + 1)),
        if p ∣ m ∧ m / p ∈ Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / ((W₁ : ℝ) * r ^ j)⌋₊
            ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * ((W₁ : ℝ) * r ^ j))⌋₊
        then f p * c (m / p) else 0
    (1 / X) * ∑ m ∈ I_M, ‖f m - b m‖ ^ 2 ≤
      4 / A₀ + 2 * W₂ ^ 2 / (H : ℝ) + 16 / (W₁ : ℝ) + 20 * η := by
  classical
  dsimp only
  set r : ℝ := 1 + η; set W₂ : ℝ := (W₁ : ℝ) * r ^ J; set I_M := Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H)
  set P_all := Pretentious.primesInRange (W₁ : ℝ) W₂
  let R : ℕ → ℝ := fun j ↦ (W₁ : ℝ) * r ^ j
  let P_blk : ℕ → Finset ℕ := fun j ↦ Pretentious.primesInRange (R j) (R (j + 1))
  let K_blk : ℕ → Finset ℕ := fun j ↦
    Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / R j⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R j)⌋₊
  let c : ℕ → ℂ := fun k ↦ f k / (((P_all.filter (· ∣ k)).card + 1 : ℕ) : ℂ)
  let b : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
    if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0
  have hX_pos : 0 < X := by linarith
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hW₁_pos : (0 : ℝ) < (W₁ : ℝ) := by exact_mod_cast (by omega : 0 < W₁)
  have hr_gt1 : 1 < r := by dsimp [r]; linarith
  have hW₁_le_W₂ : (W₁ : ℝ) ≤ W₂ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hr_gt1.le) hW₁_pos.le
  have hP_union : (Finset.range J).biUnion P_blk = P_all :=
    primesInRange_biUnion_blocks (W₁ : ℝ) r hW₁_pos.le hr_gt1.le J
  have hP_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) P_blk := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun p hi hj ↦ by
      have h1 := Pretentious.mem_primesInRange.mp hi; have h2 := Pretentious.mem_primesInRange.mp hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : R (i + 1) ≤ R j := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr_gt1.le (Nat.succ_le_of_lt hlt)) hW₁_pos.le
        linarith
      · have : R (j + 1) ≤ R i := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr_gt1.le (Nat.succ_le_of_lt hgt)) hW₁_pos.le
        linarith
  have hb_bd : ∀ m, ‖b m‖ ≤ 1 := fun m ↦ by
    have htri : ‖b m‖ ≤ ∑ p ∈ P_all.filter (· ∣ m), ‖f p * c (m / p)‖ := by
      dsimp only [b]
      have h1 : ‖∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
            if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0‖ ≤
          ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
            ‖if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
      have h2 : ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
            ‖if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0‖ ≤
          ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
            if p ∣ m then ‖f p * c (m / p)‖ else 0 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun p _ ↦ by
          split_ifs with ha hb hb
          · exact le_rfl
          · exact absurd ha.1 hb
          · rw [norm_zero (E := ℂ)]; exact norm_nonneg _
          · rw [norm_zero (E := ℂ)]
      refine (h1.trans h2).trans (le_of_eq ?_)
      rw [← Finset.sum_biUnion hP_disj, hP_union, Finset.sum_filter]
    refine htri.trans ?_
    by_cases hω : (P_all.filter (· ∣ m)).card = 0
    · rw [Finset.card_eq_zero.mp hω, Finset.sum_empty]; exact zero_le_one
    · have hω_pos : (0 : ℝ) < ((P_all.filter (· ∣ m)).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hω
      calc ∑ p ∈ P_all.filter (· ∣ m), ‖f p * c (m / p)‖
          ≤ ∑ _p ∈ P_all.filter (· ∣ m), (1 / ((P_all.filter (· ∣ m)).card : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨hpP, hpm⟩
              have hpr := (Pretentious.mem_primesInRange.mp hpP).1
              have hcl : (P_all.filter (· ∣ m)).card ≤ (P_all.filter (· ∣ (m / p))).card + 1 :=
                (Finset.card_le_card fun q hq ↦ by
                  rcases Finset.mem_filter.mp hq with ⟨hqP, hqm⟩
                  have hqpr := (Pretentious.mem_primesInRange.mp hqP).1
                  rw [← Nat.mul_div_cancel' hpm] at hqm
                  rcases hqpr.dvd_mul.mp hqm with hqp | hqd
                  · rw [(Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp]
                    exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqP, hqd⟩)).trans
                  (Finset.card_insert_le _ _)
              dsimp only [c]; rw [norm_mul, norm_div, Complex.norm_natCast]
              calc ‖f p‖ * (‖f (m / p)‖ / (((P_all.filter (· ∣ (m / p))).card + 1 : ℕ) : ℝ))
                  ≤ 1 * (1 / (((P_all.filter (· ∣ (m / p))).card + 1 : ℕ) : ℝ)) :=
                    mul_le_mul (hf_bd p) (div_le_div_of_nonneg_right (hf_bd _) (by positivity))
                      (by positivity) zero_le_one
                _ ≤ 1 / ((P_all.filter (· ∣ m)).card : ℝ) := by
                    rw [one_mul]
                    exact div_le_div_of_nonneg_left zero_le_one hω_pos (by exact_mod_cast hcl)
        _ = 1 := by simp [one_div, mul_inv_cancel₀ hω_pos.ne']
  set I_inner := Finset.Ioc ⌊r * (⌊X⌋₊ : ℝ)⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / r⌋₊
  have hb_eq_f : ∀ m ∈ I_inner, Pretentious.hasPrimeFactorInRange (W₁ : ℝ) W₂ m →
      (∀ p ∈ P_all, ¬ p ^ 2 ∣ m) → b m = f m := fun m hm hhas hsqf ↦ by
    rcases Finset.mem_Ioc.mp hm with ⟨hm_lo, hm_hi⟩
    have hm_loR : r * (⌊X⌋₊ : ℝ) < (m : ℝ) := (Nat.floor_lt (by positivity)).mp hm_lo
    have hm_hiR : (m : ℝ) ≤ ((⌊2 * X⌋₊ + H : ℕ) : ℝ) / r :=
      (Nat.le_floor_iff (by positivity)).mp hm_hi
    have hmem_K : ∀ j ∈ Finset.range J, ∀ p ∈ P_blk j, p ∣ m → m / p ∈ K_blk j :=
      fun j _ p hp hpm ↦ by
        rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hp_lo, hp_hi⟩
        have hRj_pos : 0 < R j := mul_pos hW₁_pos (pow_pos (by linarith) j)
        rw [show R (j + 1) = r * R j by dsimp only [R]; rw [pow_succ]; ring] at hp_hi
        have hmpR : (p : ℝ) * ((m / p : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hpm
        refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr ?_,
          (Nat.le_floor_iff (by positivity)).mpr ?_⟩
        · rw [div_lt_iff₀ hRj_pos]
          have h1 : (m : ℝ) ≤ (r * R j) * ((m / p : ℕ) : ℝ) :=
            hmpR ▸ mul_le_mul_of_nonneg_right hp_hi (Nat.cast_nonneg _)
          have h2 : r * (⌊X⌋₊ : ℝ) < r * (((m / p : ℕ) : ℝ) * R j) := by linarith
          exact lt_of_mul_lt_mul_left h2 (by linarith)
        · rw [le_div_iff₀ (mul_pos (by linarith) hRj_pos)]
          have h1 : R j * ((m / p : ℕ) : ℝ) ≤ (m : ℝ) :=
            hmpR ▸ mul_le_mul_of_nonneg_right hp_lo.le (Nat.cast_nonneg _)
          have h2 : (m : ℝ) * r ≤ ((⌊2 * X⌋₊ + H : ℕ) : ℝ) := (le_div_iff₀ (by linarith)).mp hm_hiR
          have h3 : (R j * ((m / p : ℕ) : ℝ)) * r ≤ (m : ℝ) * r :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
          linarith
    have hb_rew : b m = ∑ p ∈ P_all.filter (· ∣ m), f p * c (m / p) := by
      dsimp only [b]
      have hstep : ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
            (if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0) =
          ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
            (if p ∣ m then f p * c (m / p) else 0) :=
        Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun p hp ↦ by
          by_cases hpm : p ∣ m
          · have hK := hmem_K j hj p hp hpm; simp [hpm, hK]
          · simp [hpm]
      rw [hstep, ← Finset.sum_biUnion hP_disj, hP_union, Finset.sum_filter]
    rw [hb_rew]
    have hω_pos : 0 < (P_all.filter (· ∣ m)).card := by
      rcases (Pretentious.hasPrimeFactorInRange_iff (W₁ : ℝ) W₂ m).mp hhas with ⟨p, hpP, hpm⟩
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hpm⟩⟩
    have hterm : ∀ p ∈ P_all.filter (· ∣ m),
        f p * c (m / p) = f m / ((P_all.filter (· ∣ m)).card : ℂ) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpm⟩
      have hpr := (Pretentious.mem_primesInRange.mp hpP).1
      have hnp : ¬ p ∣ (m / p) := fun hd ↦ hsqf p hpP
        (by rw [sq, ← Nat.mul_div_cancel' hpm]; exact mul_dvd_mul_left p hd)
      have hfe : f p * f (m / p) = f m := by
        rw [← hf_mul.map_mul_of_coprime (hpr.coprime_iff_not_dvd.mpr hnp), Nat.mul_div_cancel' hpm]
      have hset : P_all.filter (· ∣ m) = insert p (P_all.filter (· ∣ (m / p))) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hqP, hqm⟩ ↦ by
          have hqpr := (Pretentious.mem_primesInRange.mp hqP).1
          rw [← Nat.mul_div_cancel' hpm] at hqm
          rcases hqpr.dvd_mul.mp hqm with hqp | hqd
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp)
          · exact Or.inr ⟨hqP, hqd⟩,
          fun h ↦ h.elim (fun h ↦ h ▸ ⟨hpP, hpm⟩)
            fun ⟨hqP, hqd⟩ ↦ ⟨hqP, hqd.trans (Nat.div_dvd_of_dvd hpm)⟩⟩
      have hnotmem : p ∉ P_all.filter (· ∣ (m / p)) := fun h ↦ hnp (Finset.mem_filter.mp h).2
      have hcard_eq : (P_all.filter (· ∣ (m / p))).card + 1 = (P_all.filter (· ∣ m)).card := by
        rw [hset, Finset.card_insert_of_notMem hnotmem]
      dsimp only [c]; rw [hcard_eq, mul_div_assoc', hfe]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hne : ((P_all.filter (· ∣ m)).card : ℂ) ≠ 0 := by exact_mod_cast hω_pos.ne'
    field_simp [hne]
  set E₁ := I_M.filter (fun m ↦ ¬ Pretentious.hasPrimeFactorInRange (W₁ : ℝ) W₂ m)
  set E₂ := I_M.filter (fun m ↦ ∃ p ∈ P_all, p ^ 2 ∣ m)
  set E₃ := I_M.filter (fun m ↦ m ∉ I_inner)
  have hI_sub_Ioc : I_M ⊆ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := fun m hm ↦ by
    rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
    refine Finset.mem_Ioc.mpr ⟨hm1, (Nat.le_floor_iff (by linarith)).mpr ?_⟩
    have : (m : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) + (H : ℝ) := by exact_mod_cast hm2
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X)]
  have hI_sub : I_M ⊆ Finset.Icc 1 ⌊4 * X⌋₊ := fun m hm ↦ by
    rcases Finset.mem_Ioc.mp (hI_sub_Ioc hm) with ⟨hm1, hm2⟩
    have : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
    exact Finset.mem_Icc.mpr ⟨by omega, hm2⟩
  have hE₁_bd : (E₁.card : ℝ) / X ≤ 4 / A₀ + 2 * W₂ ^ 2 / (H : ℝ) := by
    have hTK := Pretentious.card_noPrimeFactorInRange_le (X := X) (P := (W₁ : ℝ)) (Q := W₂)
      (by linarith) (by linarith) (by linarith)
    have hcl : (E₁.card : ℝ) ≤ 4 * X / (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) +
        2 * W₂ ^ 2 / (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ 2 := by
      refine le_trans ?_ hTK
      rw [Nat.cast_le]
      convert Finset.card_le_card (Finset.filter_subset_filter _ hI_sub_Ioc)
    rw [div_le_iff₀ hX_pos]
    have h1 : 4 * X / (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ≤ 4 * X / A₀ :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hA_ge
    have h2 : 2 * W₂ ^ 2 / (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ 2 ≤ 2 * W₂ ^ 2 :=
      div_le_self (by positivity) (by nlinarith)
    have h3 : 2 * W₂ ^ 2 ≤ (2 * W₂ ^ 2 / (H : ℝ)) * X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hHR_pos]; nlinarith [show (0 : ℝ) ≤ W₂ ^ 2 by positivity]
    have h4 : (4 / A₀ + 2 * W₂ ^ 2 / (H : ℝ)) * X = 4 * X / A₀ + (2 * W₂ ^ 2 / (H : ℝ)) * X := by
      ring
    linarith
  have hE₂_bd : 4 * ((E₂.card : ℝ) / X) ≤ 16 / (W₁ : ℝ) := by
    have hsub : E₂ ⊆ P_all.biUnion fun p ↦ (Finset.Icc 1 ⌊4 * X⌋₊).filter (fun m ↦ p ^ 2 ∣ m) :=
      fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hmI, p, hpP, hpm⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hI_sub hmI, hpm⟩⟩
    have hmult : ∀ p ∈ P_all, (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun m ↦ p ^ 2 ∣ m)).card : ℝ) ≤
        4 * X / ((p : ℝ) ^ 2) := fun p hp ↦ by
      have hpr := (Pretentious.mem_primesInRange.mp hp).1
      have hc : ((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun m ↦ p ^ 2 ∣ m)).card ≤ ⌊4 * X⌋₊ / p ^ 2 :=
        (Finset.card_le_card_of_injOn (fun m ↦ m / p ^ 2) (fun m hm ↦ by
          rcases Finset.mem_filter.mp hm with ⟨hmI, hpm⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hpm)
            (pow_pos hpr.pos 2), Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            dsimp only at h; rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, h])).trans (by simp)
      calc _ ≤ ((⌊4 * X⌋₊ / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ (⌊4 * X⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ 4 * X / ((p : ℝ) ^ 2) := by
            rw [Nat.cast_pow]
            exact div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
    have hsum_inv : ∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (W₁ : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc (W₁ + 1) ⌊W₂⌋₊)
        (fun p hp ↦ by
          rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hlo, hhi⟩
          have h1 : W₁ < p := by exact_mod_cast hlo
          exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (by linarith)).mpr hhi⟩)
        (fun _ _ _ ↦ by positivity)).trans (sum_Icc_inv_sq_le (by omega) ⌊W₂⌋₊)
    have hE₂_le : (E₂.card : ℝ) ≤ 4 * X / (W₁ : ℝ) :=
      calc (E₂.card : ℝ) ≤ ∑ p ∈ P_all,
              (((Finset.Icc 1 ⌊4 * X⌋₊).filter (fun m ↦ p ^ 2 ∣ m)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P_all, 4 * X / ((p : ℝ) ^ 2) := Finset.sum_le_sum hmult
        _ = 4 * X * ∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 4 * X * (1 / (W₁ : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = _ := by ring
    have hdiv : (E₂.card : ℝ) / X ≤ 4 / (W₁ : ℝ) := by
      rw [div_le_iff₀ hX_pos]; linarith [show 4 / (W₁ : ℝ) * X = 4 * X / (W₁ : ℝ) by ring]
    have h16 : 4 * (4 / (W₁ : ℝ)) = 16 / (W₁ : ℝ) := by ring
    linarith only [hdiv, h16]
  have hE₃_bd : 4 * ((E₃.card : ℝ) / X) ≤ 20 * η := by
    have hsub : E₃ ⊆ Finset.Ioc ⌊X⌋₊ ⌊r * (⌊X⌋₊ : ℝ)⌋₊ ∪
        Finset.Ioc ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / r⌋₊ (⌊2 * X⌋₊ + H) := fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨hmI, hnot⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨hm1, hm2⟩
      simp only [I_inner, Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      exact hnot.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hm1, h⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨h, hm2⟩))
    have hcl : (E₃.card : ℝ) ≤ ((⌊r * (⌊X⌋₊ : ℝ)⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) +
        (((⌊2 * X⌋₊ + H) - ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / r⌋₊ : ℕ) : ℝ) := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Nat.card_Ioc] at h1; exact_mod_cast h1
    have hp1 : ((⌊r * (⌊X⌋₊ : ℝ)⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) ≤ η * X := by
      rw [Nat.cast_sub ((Nat.le_floor_iff (by positivity)).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌊X⌋₊]))]
      have h1 := Nat.floor_le (by positivity : 0 ≤ r * (⌊X⌋₊ : ℝ))
      have h2 := Nat.floor_le (by linarith : 0 ≤ X)
      have he : r * (⌊X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) = η * (⌊X⌋₊ : ℝ) := by dsimp [r]; ring
      nlinarith
    have hp2 : (((⌊2 * X⌋₊ + H) - ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / r⌋₊ : ℕ) : ℝ) ≤ 4 * η * X := by
      set M_top : ℝ := ((⌊2 * X⌋₊ + H : ℕ) : ℝ)
      have hle_top : ⌊M_top / r⌋₊ ≤ ⌊2 * X⌋₊ + H :=
        Nat.floor_le_of_le (div_le_self (by positivity) hr_gt1.le)
      rw [Nat.cast_sub hle_top]
      have hM_le : M_top ≤ 3 * X := by
        dsimp only [M_top]; rw [Nat.cast_add]
        linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X)]
      have hlt := Nat.lt_floor_add_one (M_top / r)
      have hfr : M_top - M_top / r = M_top * (η / r) := by
        dsimp only [r]; field_simp [(by linarith : (1 + η) ≠ 0)]; ring
      have hηr : η / r ≤ η := div_le_self hη0.le hr_gt1.le
      have h1_le : 1 ≤ η * X := by linarith [(div_le_iff₀ hX_pos).mp h1X]
      have hM_η : M_top * (η / r) ≤ 3 * η * X := by
        have h1 : M_top * (η / r) ≤ M_top * η := mul_le_mul_of_nonneg_left hηr (by positivity)
        have h2 : M_top * η ≤ (3 * X) * η := mul_le_mul_of_nonneg_right hM_le hη0.le
        linarith
      linarith
    have hdiv : (E₃.card : ℝ) / X ≤ 5 * η := by rw [div_le_iff₀ hX_pos]; linarith
    linarith
  have hsum_err : ∑ m ∈ I_M, ‖f m - b m‖ ^ 2 ≤
      (E₁.card : ℝ) + 4 * (E₂.card : ℝ) + 4 * (E₃.card : ℝ) := by
    have hpt : ∀ m ∈ I_M, ‖f m - b m‖ ^ 2 ≤
        (if m ∈ E₁ then (1 : ℝ) else 0) + (if m ∈ E₂ then 4 else 0) +
          (if m ∈ E₃ then 4 else 0) := by
      intro m hm
      have hnn1 : 0 ≤ if m ∈ E₁ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hnn2 : 0 ≤ if m ∈ E₂ then (4 : ℝ) else 0 := by split_ifs <;> norm_num
      have hnn3 : 0 ≤ if m ∈ E₃ then (4 : ℝ) else 0 := by split_ifs <;> norm_num
      by_cases h1 : Pretentious.hasPrimeFactorInRange (W₁ : ℝ) W₂ m
      · by_cases h2 : ∃ p ∈ P_all, p ^ 2 ∣ m
        · have hnorm : ‖f m - b m‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf_bd m, hb_bd m])
          have hm2 : m ∈ E₂ := Finset.mem_filter.mpr ⟨hm, h2⟩
          simp only [hm2, ↓reduceIte]; nlinarith [norm_nonneg (f m - b m)]
        · by_cases h3 : m ∈ I_inner
          · push Not at h2; rw [hb_eq_f m h3 h1 h2, sub_self, norm_zero, sq, mul_zero]; linarith
          · have hnorm : ‖f m - b m‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf_bd m, hb_bd m])
            have hm3 : m ∈ E₃ := Finset.mem_filter.mpr ⟨hm, h3⟩
            simp only [hm3, ↓reduceIte]; nlinarith [norm_nonneg (f m - b m)]
      · have hb0 : b m = 0 := Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun p hp ↦
          ite_eq_right_iff.mpr fun ⟨hpm, _⟩ ↦ by
            have hp_mem : p ∈ P_all := hP_union ▸ Finset.mem_biUnion.mpr ⟨j, hj, hp⟩
            exact (h1 ((Pretentious.hasPrimeFactorInRange_iff (W₁ : ℝ) W₂ m).mpr
              ⟨p, hp_mem, hpm⟩)).elim
        have hm1 : m ∈ E₁ := Finset.mem_filter.mpr ⟨hm, h1⟩
        rw [hb0, sub_zero]; simp only [hm1, ↓reduceIte]; nlinarith [hf_bd m, norm_nonneg (f m)]
    calc _ ≤ ∑ m ∈ I_M, ((if m ∈ E₁ then (1 : ℝ) else 0) + (if m ∈ E₂ then 4 else 0) +
            (if m ∈ E₃ then 4 else 0)) := Finset.sum_le_sum hpt
      _ = (∑ m ∈ I_M, if m ∈ E₁ then (1 : ℝ) else 0) +
            (∑ m ∈ I_M, if m ∈ E₂ then (4 : ℝ) else 0) +
            (∑ m ∈ I_M, if m ∈ E₃ then (4 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by
          have hsum_ind : ∀ (S : Finset ℕ) (v : ℝ), S ⊆ I_M →
              ∑ m ∈ I_M, (if m ∈ S then v else 0) = (S.card : ℝ) * v := fun S v hS ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
              Finset.sum_const, nsmul_eq_mul]
          rw [hsum_ind E₁ 1 (Finset.filter_subset _ _), hsum_ind E₂ 4 (Finset.filter_subset _ _),
            hsum_ind E₃ 4 (Finset.filter_subset _ _)]; ring
  calc (1 / X) * ∑ m ∈ I_M, ‖f m - b m‖ ^ 2
      ≤ (1 / X) * ((E₁.card : ℝ) + 4 * (E₂.card : ℝ) + 4 * (E₃.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_err (by positivity)
    _ = (E₁.card : ℝ) / X + 4 * ((E₂.card : ℝ) / X) + 4 * ((E₃.card : ℝ) / X) := by ring
    _ ≤ _ := by linarith only [hE₁_bd, hE₂_bd, hE₃_bd]

/-- Single-block bilinear $L^2$ bound over `β ∈ [-K/H, K/H]` via periodic arc overlap. -/
private lemma ramare_bilin_block_L2_le {f c : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1)
    {X R r α : ℝ} {K H W q : ℕ} {a : ℤ}
    (hX : 1 ≤ X) (hR2 : 2 ≤ R) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hW2 : 2 ≤ W) (hK1 : 1 ≤ K)
    (hW4H : W ^ 4 ≤ H) (hHX : (H : ℝ) ≤ X / 4) (h16 : 16 * R * (K : ℝ) ≤ (H : ℝ))
    (hRW2H : R * (W : ℝ) ^ 2 ≤ (H : ℝ)) (hcop : a.natAbs.Coprime q) (hWq : W < q)
    (hqHW : (q : ℝ) ≤ (H : ℝ) / (W : ℝ))
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (H : ℝ))) :
    let P := Pretentious.primesInRange R (r * R)
    let K_set := Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / R⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R)⌋₊
    let G : ℝ → ℂ := fun γ ↦ ∑ k ∈ K_set, c k * CircleMethod.stdExp (-(γ * (k : ℝ)))
    (1 / X) * ∫ β in (-(K : ℝ) / (H : ℝ))..((K : ℝ) / (H : ℝ)),
        ‖∑ p ∈ P, f p * G ((p : ℝ) * (α + β))‖ ^ 2 ≤
      6 * (23 * (K : ℝ) / (W : ℝ) + 2 / R) := by
  classical
  dsimp only
  set P := Pretentious.primesInRange R (r * R)
  set K_set := Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / R⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R)⌋₊
  let G : ℝ → ℂ := fun γ ↦ ∑ k ∈ K_set, c k * CircleMethod.stdExp (-(γ * (k : ℝ)))
  set Δ : ℝ := (K : ℝ) / (H : ℝ)
  have hX_pos : 0 < X := by linarith
  have hR_pos : 0 < R := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have h1 : 1 ≤ W ^ 4 := one_le_pow₀ (by omega)
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1.trans hW4H)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hP_range : ∀ p ∈ P, R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * R := fun p hp ↦ by
    rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hlo, hhi⟩
    exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right hr2 hR_pos.le)⟩
  have hP_card_le : (P.card : ℝ) ≤ 2 * R := by
    have hsub : P ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Pretentious.mem_primesInRange.mp hp).1.one_le,
        (Nat.le_floor_iff (by positivity)).mpr (hP_range p hp).2⟩
    calc (P.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * R⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * R⌋₊ : ℝ) := by simp
      _ ≤ 2 * R := Nat.floor_le (by positivity)
  have hCS_p : ∀ β : ℝ, ‖∑ p ∈ P, f p * G ((p : ℝ) * (α + β))‖ ^ 2 ≤
      (P.card : ℝ) * ∑ p ∈ P, ‖G ((p : ℝ) * (α + β))‖ ^ 2 := fun β ↦ by
    have h1 : ‖∑ p ∈ P, f p * G ((p : ℝ) * (α + β))‖ ≤ ∑ p ∈ P, ‖G ((p : ℝ) * (α + β))‖ :=
      (norm_sum_le P fun p ↦ f p * G ((p : ℝ) * (α + β))).trans
        (Finset.sum_le_sum fun p _ ↦ by
          rw [norm_mul]; nlinarith [hf p, norm_nonneg (G ((p : ℝ) * (α + β)))])
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (sq_sum_le_card_mul_sum_sq (s := P) (f := fun p ↦ ‖G ((p : ℝ) * (α + β))‖))
  have hG_per : Function.Periodic (fun γ : ℝ ↦ ‖G γ‖ ^ 2) 1 := fun γ ↦ by
    dsimp only [G]; congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [show -((γ + 1) * (k : ℝ)) = -(γ * (k : ℝ)) + (-(k : ℤ) : ℤ) by push_cast; ring,
      CircleMethod.stdExp_add_intCast]
  have hG_cont : Continuous fun γ : ℝ ↦ ‖G γ‖ ^ 2 := by dsimp only [G]; fun_prop
  set L : ℝ := 2 * R * Δ
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hL_le : L ≤ 1 / 4 := by
    dsimp only [L, Δ]; rw [mul_div_assoc', div_le_div_iff₀ hH_pos (by norm_num)]; linarith
  have hchg : ∀ p ∈ P, ∫ β in (-Δ)..Δ, ‖G ((p : ℝ) * (α + β))‖ ^ 2 ≤
      (1 / R) * ∫ γ in (0 : ℝ)..1,
        ‖G γ‖ ^ 2 * (if Real.distInt (γ - (p : ℝ) * α) ≤ L then 1 else 0) := by
    intro p hp; have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [(hP_range p hp).1]
    have hcov : ∫ β in (-Δ)..Δ, ‖G ((p : ℝ) * (α + β))‖ ^ 2 =
        (p : ℝ)⁻¹ * ∫ γ in ((p : ℝ) * α - (p : ℝ) * Δ)..((p : ℝ) * α + (p : ℝ) * Δ), ‖G γ‖ ^ 2 := by
      have h1 := intervalIntegral.integral_comp_add_left (f := fun t ↦ ‖G ((p : ℝ) * t)‖ ^ 2)
        (a := -Δ) (b := Δ) α
      have h2 := intervalIntegral.integral_comp_mul_left (f := fun γ ↦ ‖G γ‖ ^ 2)
        (a := α + -Δ) (b := α + Δ) hp_pos.ne'
      rw [smul_eq_mul] at h2; rw [h1, h2]; congr 2 <;> ring
    rw [hcov, ← integral_periodic_arc_eq hG_cont hG_per hL_pos hL_le ((p : ℝ) * α)]
    have hpΔ_le : (p : ℝ) * Δ ≤ L := mul_le_mul_of_nonneg_right (hP_range p hp).2 (by positivity)
    have hint_sub : ∫ γ in ((p : ℝ) * α - (p : ℝ) * Δ)..((p : ℝ) * α + (p : ℝ) * Δ), ‖G γ‖ ^ 2 ≤
        ∫ γ in ((p : ℝ) * α - L)..((p : ℝ) * α + L), ‖G γ‖ ^ 2 := by
      have ha := (intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) ((p : ℝ) * α - L) ((p : ℝ) * α - (p : ℝ) * Δ))
        (hG_cont.intervalIntegrable (μ := volume)
          ((p : ℝ) * α - (p : ℝ) * Δ) ((p : ℝ) * α + L))).symm
      have hb := (intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume)
          ((p : ℝ) * α - (p : ℝ) * Δ) ((p : ℝ) * α + (p : ℝ) * Δ))
        (hG_cont.intervalIntegrable (μ := volume)
          ((p : ℝ) * α + (p : ℝ) * Δ) ((p : ℝ) * α + L))).symm
      have hnn1 : 0 ≤ ∫ γ in ((p : ℝ) * α - L)..((p : ℝ) * α - (p : ℝ) * Δ), ‖G γ‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∫ γ in ((p : ℝ) * α + (p : ℝ) * Δ)..((p : ℝ) * α + L), ‖G γ‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      linarith
    exact (mul_le_mul_of_nonneg_left hint_sub (by positivity)).trans (mul_le_mul_of_nonneg_right
      (by rw [one_div]; exact inv_anti₀ hR_pos (hP_range p hp).1.le)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))
  have hG_L2 : ∫ γ in (0 : ℝ)..1, ‖G γ‖ ^ 2 ≤ 3 * X / R := by
    have hp := parseval_nat_stdExp_neg K_set c 0; rw [zero_add] at hp; rw [hp]
    have hK_card : (K_set.card : ℝ) ≤ 3 * X / R := by
      have h1 : K_set.card ≤ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R)⌋₊ := by
        dsimp only [K_set]; rw [Nat.card_Ioc]; omega
      calc (K_set.card : ℝ) ≤ (⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R)⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ ((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R) := Nat.floor_le (by positivity)
        _ ≤ (3 * X) / (1 * R) := div_le_div₀ (by positivity)
            (by rw [Nat.cast_add]; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X)])
            (by positivity) (mul_le_mul_of_nonneg_right hr1 hR_pos.le)
        _ = 3 * X / R := by rw [one_mul]
    calc ∑ k ∈ K_set, ‖c k‖ ^ 2 ≤ ∑ _k ∈ K_set, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          nlinarith [hc k, norm_nonneg (c k)]
      _ = (K_set.card : ℝ) := by simp
      _ ≤ 3 * X / R := hK_card
  have hphi_int : ∀ p ∈ P, IntervalIntegrable
      (fun γ ↦ ‖G γ‖ ^ 2 * (if Real.distInt (γ - (p : ℝ) * α) ≤ L then 1 else 0)) volume 0 1 :=
    fun p _ ↦ by
      have hS : MeasurableSet {γ : ℝ | Real.distInt (γ - (p : ℝ) * α) ≤ L} :=
        (isClosed_le (by fun_prop) continuous_const).measurableSet
      have heq : (fun γ ↦ ‖G γ‖ ^ 2 * (if Real.distInt (γ - (p : ℝ) * α) ≤ L then 1 else 0)) =
          Set.indicator {γ : ℝ | Real.distInt (γ - (p : ℝ) * α) ≤ L} (fun γ ↦ ‖G γ‖ ^ 2) :=
        funext fun γ ↦ by
          by_cases h : Real.distInt (γ - (p : ℝ) * α) ≤ L <;> simp [Set.indicator, h]
      rw [heq, intervalIntegrable_iff]
      exact (intervalIntegrable_iff.mp (hG_cont.intervalIntegrable 0 1)).indicator hS
  have hov_sum : ∑ p ∈ P, ∫ β in (-Δ)..Δ, ‖G ((p : ℝ) * (α + β))‖ ^ 2 ≤
      (23 * (K : ℝ) / (W : ℝ) + 2 / R) * (3 * X / R) := by
    have hs1 : ∑ p ∈ P, ∫ β in (-Δ)..Δ, ‖G ((p : ℝ) * (α + β))‖ ^ 2 ≤
        (1 / R) * ∫ γ in (0 : ℝ)..1,
          ‖G γ‖ ^ 2 * ((P.filter (fun p : ℕ ↦ Real.distInt (γ - (p : ℝ) * α) ≤ L)).card : ℝ) := by
      calc ∑ p ∈ P, ∫ β in (-Δ)..Δ, ‖G ((p : ℝ) * (α + β))‖ ^ 2
          ≤ (1 / R) * ∑ p ∈ P, ∫ γ in (0 : ℝ)..1,
              ‖G γ‖ ^ 2 * (if Real.distInt (γ - (p : ℝ) * α) ≤ L then 1 else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hchg
        _ = (1 / R) * ∫ γ in (0 : ℝ)..1, ∑ p ∈ P,
              ‖G γ‖ ^ 2 * (if Real.distInt (γ - (p : ℝ) * α) ≤ L then 1 else 0) := by
            rw [intervalIntegral.integral_finsetSum hphi_int]
        _ = _ := by
            congr 1; exact intervalIntegral.integral_congr fun γ _ ↦ by
              rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hint_s : IntervalIntegrable (fun γ ↦ ‖G γ‖ ^ 2 *
        ((P.filter (fun p : ℕ ↦ Real.distInt (γ - (p : ℝ) * α) ≤ L)).card : ℝ)) volume 0 1 := by
      have heq : (fun γ ↦ ‖G γ‖ ^ 2 *
          ((P.filter (fun p : ℕ ↦ Real.distInt (γ - (p : ℝ) * α) ≤ L)).card : ℝ)) =
          ∑ p ∈ P, (fun γ ↦ ‖G γ‖ ^ 2 * (if Real.distInt (γ - (p : ℝ) * α) ≤ L then 1 else 0)) :=
        funext fun γ ↦ by
          rw [Finset.sum_apply, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_one]
      rw [heq]; exact IntervalIntegrable.sum P hphi_int
    have hs2 : ∫ γ in (0 : ℝ)..1,
        ‖G γ‖ ^ 2 * ((P.filter (fun p : ℕ ↦ Real.distInt (γ - (p : ℝ) * α) ≤ L)).card : ℝ) ≤
        (R * (23 * (K : ℝ) / (W : ℝ) + 2 / R)) * ∫ γ in (0 : ℝ)..1, ‖G γ‖ ^ 2 :=
      (intervalIntegral.integral_mono_on zero_le_one hint_s
        ((hG_cont.const_mul _).intervalIntegrable 0 1) fun γ _ ↦ by
          rw [mul_comm (R * _)]
          exact mul_le_mul_of_nonneg_left
            (card_arc_overlap_le hR2 hW2 hK1 hW4H hRW2H hcop hWq hqHW happrox hP_range γ)
            (sq_nonneg _)).trans_eq (intervalIntegral.integral_const_mul _ _)
    calc _ ≤ (1 / R) * ((R * (23 * (K : ℝ) / (W : ℝ) + 2 / R)) * ∫ γ in (0 : ℝ)..1, ‖G γ‖ ^ 2) :=
          hs1.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
      _ = (23 * (K : ℝ) / (W : ℝ) + 2 / R) * ∫ γ in (0 : ℝ)..1, ‖G γ‖ ^ 2 := by
          field_simp [hR_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hG_L2 (by positivity)
  rw [show -(K : ℝ) / (H : ℝ) = -Δ by dsimp only [Δ]; ring]
  calc (1 / X) * ∫ β in (-Δ)..Δ, ‖∑ p ∈ P, f p * G ((p : ℝ) * (α + β))‖ ^ 2
      ≤ (1 / X) * ∫ β in (-Δ)..Δ, (P.card : ℝ) * ∑ p ∈ P, ‖G ((p : ℝ) * (α + β))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
          ((by dsimp only [G]; fun_prop : Continuous fun β ↦
            ‖∑ p ∈ P, f p * G ((p : ℝ) * (α + β))‖ ^ 2).intervalIntegrable _ _)
          ((by dsimp only [G]; fun_prop : Continuous fun β ↦
            (P.card : ℝ) * ∑ p ∈ P, ‖G ((p : ℝ) * (α + β))‖ ^ 2).intervalIntegrable _ _)
          fun β _ ↦ hCS_p β) (by positivity)
    _ = (1 / X) * ((P.card : ℝ) * ∑ p ∈ P, ∫ β in (-Δ)..Δ, ‖G ((p : ℝ) * (α + β))‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        intro p _; exact (by dsimp only [G]; fun_prop : Continuous fun β ↦
          ‖G ((p : ℝ) * (α + β))‖ ^ 2).intervalIntegrable _ _
    _ ≤ (1 / X) * ((2 * R) * ((23 * (K : ℝ) / (W : ℝ) + 2 / R) * (3 * X / R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hP_card_le hov_sum
          (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg (by linarith)
            fun _ _ ↦ sq_nonneg _)
          (by positivity)) (by positivity)
    _ = 6 * (23 * (K : ℝ) / (W : ℝ) + 2 / R) := by field_simp [hX_pos.ne', hR_pos.ne']; ring

private lemma ramare_bilin_eq_sum (f c : ℕ → ℂ) {X W₁ r : ℝ} {H J : ℕ}
    (hW₁ : 0 < W₁) (hr : 1 < r) (θ : ℝ) :
    let I_M := Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H)
    let R : ℕ → ℝ := fun j ↦ W₁ * r ^ j
    let P_blk : ℕ → Finset ℕ := fun j ↦ Pretentious.primesInRange (R j) (R (j + 1))
    let K_blk : ℕ → Finset ℕ := fun j ↦
      Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / R j⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R j)⌋₊
    let b : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
      if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0
    ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
        f p * ∑ k ∈ K_blk j, c k * CircleMethod.stdExp (-((p : ℝ) * θ * (k : ℝ))) =
      ∑ m ∈ I_M, b m * CircleMethod.stdExp (-(θ * (m : ℝ))) := by
  classical
  dsimp only
  set I_M := Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H)
  let R : ℕ → ℝ := fun j ↦ W₁ * r ^ j
  let P_blk : ℕ → Finset ℕ := fun j ↦ Pretentious.primesInRange (R j) (R (j + 1))
  let K_blk : ℕ → Finset ℕ := fun j ↦
    Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / R j⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R j)⌋₊
  have hpk : ∀ j ∈ Finset.range J, ∀ p ∈ P_blk j, ∀ k ∈ K_blk j, p * k ∈ I_M :=
    fun j _ p hp k hk ↦ by
      rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hp_lo, hp_hi⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk_lo, hk_hi⟩
      have hRj : 0 < R j := mul_pos hW₁ (pow_pos (by linarith) j)
      rw [show R (j + 1) = r * R j by dsimp only [R]; rw [pow_succ]; ring] at hp_hi
      have hlo := (div_lt_iff₀ hRj).mp ((Nat.floor_lt (by positivity)).mp hk_lo)
      have hhi := (le_div_iff₀ (mul_pos (by linarith) hRj)).mp
        ((Nat.le_floor_iff (by positivity)).mp hk_hi)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : (0 : ℝ) ≤ (⌊X⌋₊ : ℝ) / R j := by positivity
        linarith [(Nat.floor_lt (by positivity)).mp hk_lo]
      exact Finset.mem_Ioc.mpr
        ⟨by exact_mod_cast (show (⌊X⌋₊ : ℝ) < (p : ℝ) * (k : ℝ) by nlinarith),
         by exact_mod_cast (show (p : ℝ) * (k : ℝ) ≤ ((⌊2 * X⌋₊ + H : ℕ) : ℝ) by nlinarith)⟩
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := I_M)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_comm (s := I_M)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpr := (Pretentious.mem_primesInRange.mp hp).1
  rw [Finset.mul_sum]; simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ p * k) (fun k hk ↦ Finset.mem_filter.mpr
    ⟨hpk j hj p hp k hk, ⟨dvd_mul_right p k, by rwa [Nat.mul_div_cancel_left k hpr.pos]⟩⟩)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hpr.pos h)
    (fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨_, hpm, hk⟩
      exact ⟨m / p, hk, Nat.mul_div_cancel' hpm⟩)
    (fun k _ ↦ by
      rw [Nat.mul_div_cancel_left k hpr.pos, ← mul_assoc, Nat.cast_mul]; congr 2; ring)

/-- **Pillar 2B**: Fixed-$\alpha$ minor-arc short-interval $L^2$ variance bound for
$1$-bounded multiplicative functions. -/
theorem exists_shortIntervalTwistedL2_minorArc_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W H₀ : ℕ), 2 ≤ W ∧ 2 ≤ H₀ ∧ W ^ 4 ≤ H₀ ∧
      ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {X : ℝ} {H : ℕ}, 1 ≤ X → H₀ ≤ H → (H : ℝ) ≤ X / 4 →
      ∀ {α : ℝ} {q : ℕ} {a : ℤ},
        a.natAbs.Coprime q → W < q → (q : ℝ) ≤ (H : ℝ) / (W : ℝ) →
        |α - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (H : ℝ)) →
        shortIntervalTwistedL2 f X H α ≤ δ := by
  classical
  set K : ℕ := max 1 ⌈Real.sqrt (12 / δ)⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_bd : 3 / ((K : ℝ) ^ 2) ≤ δ / 4 := by
    have h1 : Real.sqrt (12 / δ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 12 / δ ≤ (K : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hδ).mp h2; linarith
  set A₀ : ℝ := max 1 (64 / δ)
  have hA₀1 : 1 ≤ A₀ := le_max_left _ _
  have hA₀_bd : 8 / A₀ ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have := (div_le_iff₀ hδ).mp (le_max_right 1 (64 / δ)); linarith
  set η : ℝ := min (1 / 4) (δ / 320)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη_bd : 40 * η ≤ δ / 8 := by linarith [min_le_right (1 / 4 : ℝ) (δ / 320)]
  set r : ℝ := 1 + η
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2 : r ≤ 2 := by dsimp [r]; linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  set D : ℝ := Real.exp (A₀ + 1) + 1
  set C_J : ℝ := 144 * (D / Real.log r + 1) / η
  set W₁ : ℕ := max (max 4 ⌈Real.exp 30⌉₊) (max ⌈512 / δ⌉₊ ⌈(16 * C_J / δ) ^ 2⌉₊)
  have hW₁_ge4 : 4 ≤ W₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hW₁_pos : (0 : ℝ) < (W₁ : ℝ) := by exact_mod_cast (by omega : 0 < W₁)
  have hW₁_log30 : 30 ≤ Real.log (W₁ : ℝ) := by
    rw [← Real.log_exp 30]
    exact Real.log_le_log (Real.exp_pos 30)
      ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)))
  have hW₁_inv_bd : 32 / (W₁ : ℝ) ≤ δ / 16 := by
    rw [div_le_div_iff₀ hW₁_pos (by norm_num)]
    have h1 : 512 / δ ≤ (W₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    linarith [(div_le_iff₀ hδ).mp h1]
  set J : ℕ := max 1 ⌈D * Real.log (W₁ : ℝ) / Real.log r⌉₊
  have hJ_W₁_bd : 48 * (J : ℝ) / (η * (W₁ : ℝ)) ≤ δ / 16 := by
    have hJ_le : (J : ℝ) ≤ (D / Real.log r + 1) * (Real.log (W₁ : ℝ) + 1) := by
      have hc : (⌈D * Real.log (W₁ : ℝ) / Real.log r⌉₊ : ℝ) ≤
          D * Real.log (W₁ : ℝ) / Real.log r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : (J : ℝ) ≤ D * Real.log (W₁ : ℝ) / Real.log r + 1 := by
        have hle : (J : ℝ) ≤ max 1 (D * Real.log (W₁ : ℝ) / Real.log r + 1) := by
          dsimp only [J]; rw [Nat.cast_max, Nat.cast_one]; exact max_le_max_left 1 hc
        rwa [max_eq_right
          (by linarith [show 0 ≤ D * Real.log (W₁ : ℝ) / Real.log r by positivity])] at hle
      have hmul : (D / Real.log r + 1) * (Real.log (W₁ : ℝ) + 1) =
          D * Real.log (W₁ : ℝ) / Real.log r + D / Real.log r + Real.log (W₁ : ℝ) + 1 := by ring
      nlinarith [show 0 ≤ D / Real.log r by positivity]
    have hlog_sqrt : Real.log (W₁ : ℝ) + 1 ≤ 3 * Real.sqrt (W₁ : ℝ) := by
      have h2 : Real.log (Real.sqrt (W₁ : ℝ)) ≤ Real.sqrt (W₁ : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hW₁_pos)]
      rw [Real.log_sqrt hW₁_pos.le] at h2
      linarith [Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ W₁) : (1 : ℝ) ^ 2 ≤ W₁)]
    have hsqrt_ge : 16 * C_J / δ ≤ Real.sqrt (W₁ : ℝ) := Real.le_sqrt_of_sq_le <|
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    have hCJ : C_J / Real.sqrt (W₁ : ℝ) ≤ δ / 16 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hW₁_pos) (by norm_num)]
      linarith [(div_le_iff₀ hδ).mp hsqrt_ge]
    calc 48 * (J : ℝ) / (η * (W₁ : ℝ))
        ≤ 48 * ((D / Real.log r + 1) * (3 * Real.sqrt (W₁ : ℝ))) / (η * (W₁ : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hJ_le.trans (mul_le_mul_of_nonneg_left hlog_sqrt (by positivity))) (by norm_num))
            (by positivity)
      _ = C_J / Real.sqrt (W₁ : ℝ) := by
          dsimp only [C_J]
          have hne : Real.sqrt (W₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hW₁_pos).ne'
          have hsq : Real.sqrt (W₁ : ℝ) ^ 2 = (W₁ : ℝ) := Real.sq_sqrt hW₁_pos.le
          field_simp [hη0.ne', hW₁_pos.ne', hne]; rw [hsq]; ring
      _ ≤ δ / 16 := hCJ
  set W₂ : ℝ := (W₁ : ℝ) * r ^ J
  have hW₁_le_W₂ : (W₁ : ℝ) ≤ W₂ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hr1.le) hW₁_pos.le
  set W : ℕ := max 2 ⌈2208 * (J : ℝ) ^ 2 * (K : ℝ) / δ⌉₊
  have hW2 : 2 ≤ W := le_max_left _ _
  have hW_bd : 276 * (J : ℝ) ^ 2 * (K : ℝ) / (W : ℝ) ≤ δ / 8 := by
    have h1 : 2208 * (J : ℝ) ^ 2 * (K : ℝ) / δ ≤ (W : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(div_le_iff₀ hδ).mp h1]
  set H₀ : ℕ := max (max (max 2 (W ^ 4)) (max (2 * K) ⌈16 * W₂ * (K : ℝ)⌉₊))
    (max (max ⌈W₂ * (W : ℝ) ^ 2⌉₊ ⌈32 * W₂ ^ 2 / δ⌉₊) ⌈1 / (4 * η)⌉₊)
  refine ⟨W, H₀, hW2, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun {f} hf_mul hf_bd {X} {H} hX hH hHX {α} {q} {a} hcop hWq hqHW happrox ↦ ?_⟩
  have hH2 : 2 ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW4H : W ^ 4 ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have h2KH : 2 * K ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have h16W₂KH : 16 * W₂ * (K : ℝ) ≤ (H : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))) hH)
  have hW₂W2H : W₂ * (W : ℝ) ^ 2 ≤ (H : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))) hH)
  have hW₂sq_H : 4 * W₂ ^ 2 / (H : ℝ) ≤ δ / 8 := by
    have h1 : 32 * W₂ ^ 2 / δ ≤ (H : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _))) hH)
    rw [div_le_div_iff₀ hH_pos (by norm_num)]; linarith [(div_le_iff₀ hδ).mp h1]
  have h1X_η : 1 / X ≤ η := by
    have h1 : 1 / (4 * η) ≤ (H : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH)
    have h2 : 1 / (4 * (H : ℝ)) ≤ η := by rw [div_le_iff₀ (by positivity)] at h1 ⊢; linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)).trans h2
  have hA_ge : A₀ ≤ ∑ p ∈ Pretentious.primesInRange (W₁ : ℝ) W₂, (1 : ℝ) / (p : ℝ) := by
    have hmert := Pretentious.abs_sum_inv_primesInRange_sub_log_log_le
      (by exact_mod_cast (by omega : 2 ≤ W₁)) hW₁_le_W₂
    have hlogW₁_pos : 0 < Real.log (W₁ : ℝ) := by linarith
    have hlogW₂ : (D + 1) * Real.log (W₁ : ℝ) ≤ Real.log W₂ := by
      dsimp only [W₂]; rw [Real.log_mul hW₁_pos.ne' (pow_pos (by linarith) J).ne', Real.log_pow]
      have hJ_ge : D * Real.log (W₁ : ℝ) / Real.log r ≤ (J : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      linarith [(div_le_iff₀ hlogr_pos).mp hJ_ge]
    have h1 : Real.log (D + 1) + Real.log (Real.log (W₁ : ℝ)) ≤ Real.log (Real.log W₂) := by
      rw [← Real.log_mul (by positivity) hlogW₁_pos.ne']
      exact Real.log_le_log (mul_pos (by positivity) hlogW₁_pos) hlogW₂
    have h2 : A₀ + 1 ≤ Real.log (D + 1) := by
      rw [← Real.log_exp (A₀ + 1)]; exact Real.log_le_log (Real.exp_pos _) (by dsimp [D]; linarith)
    have h30 : 30 / Real.log (W₁ : ℝ) ≤ 1 := (div_le_one hlogW₁_pos).mpr hW₁_log30
    linarith [(abs_le.mp hmert).1]
  set I_M := Finset.Ioc ⌊X⌋₊ (⌊2 * X⌋₊ + H); set Δ : ℝ := (K : ℝ) / (H : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hcut := shortIntervalTwistedL2_le_dirichlet_cutoff hf_bd hX (by omega) hHX hK1 h2KH α
  let R : ℕ → ℝ := fun j ↦ (W₁ : ℝ) * r ^ j
  let P_blk : ℕ → Finset ℕ := fun j ↦ Pretentious.primesInRange (R j) (R (j + 1))
  set P_all := Pretentious.primesInRange (W₁ : ℝ) W₂
  let K_blk : ℕ → Finset ℕ := fun j ↦
    Finset.Ioc ⌊(⌊X⌋₊ : ℝ) / R j⌋₊ ⌊((⌊2 * X⌋₊ + H : ℕ) : ℝ) / (r * R j)⌋₊
  let c : ℕ → ℂ := fun k ↦ f k / (((P_all.filter (· ∣ k)).card + 1 : ℕ) : ℂ)
  have hc_bd : ∀ k, ‖c k‖ ≤ 1 := fun k ↦ by
    dsimp only [c]; rw [norm_div, Complex.norm_natCast]
    exact (div_le_one (by positivity)).mpr ((hf_bd k).trans (by exact_mod_cast Nat.le_add_left 1 _))
  let b : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j,
    if p ∣ m ∧ m / p ∈ K_blk j then f p * c (m / p) else 0
  let F_f : ℝ → ℂ := fun θ ↦ ∑ m ∈ I_M, f m * CircleMethod.stdExp (-(θ * (m : ℝ)))
  let F_err : ℝ → ℂ := fun θ ↦ ∑ m ∈ I_M, (f m - b m) * CircleMethod.stdExp (-(θ * (m : ℝ)))
  let G_blk : ℕ → ℝ → ℂ := fun j γ ↦ ∑ k ∈ K_blk j, c k * CircleMethod.stdExp (-(γ * (k : ℝ)))
  let F_bilin : ℝ → ℂ := fun θ ↦
    ∑ j ∈ Finset.range J, ∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * θ)
  have hF_decomp : ∀ θ : ℝ, F_f θ = F_err θ + F_bilin θ := fun θ ↦ by
    have hbil : F_bilin θ = ∑ m ∈ I_M, b m * CircleMethod.stdExp (-(θ * (m : ℝ))) :=
      ramare_bilin_eq_sum f c hW₁_pos hr1 θ
    rw [hbil]; dsimp only [F_f, F_err]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr_int : (1 / X) * ∫ β in (-Δ)..Δ, ‖F_err (α + β)‖ ^ 2 ≤
      4 / A₀ + 2 * W₂ ^ 2 / (H : ℝ) + 16 / (W₁ : ℝ) + 20 * η := by
    have hΔ_le : Δ ≤ 1 / 2 := by
      dsimp only [Δ]; rw [div_le_div_iff₀ hH_pos two_pos]
      have h2K : (2 : ℝ) * (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast h2KH
      linarith only [h2K]
    have hc : Continuous fun β ↦ ‖F_err (α + β)‖ ^ 2 := by dsimp only [F_err]; fun_prop
    have hle_full : ∫ β in (-Δ)..Δ, ‖F_err (α + β)‖ ^ 2 ≤
        ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F_err (α + β)‖ ^ 2 := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (-1 / 2) (-Δ))
        (hc.intervalIntegrable (μ := volume) (-Δ) (1 / 2))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (-Δ) Δ)
        (hc.intervalIntegrable (μ := volume) Δ (1 / 2))).symm
      have hl : 0 ≤ ∫ β in (-1 / 2 : ℝ)..(-Δ), ‖F_err (α + β)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith only [hΔ_le]) fun _ _ ↦ sq_nonneg _
      have hr' : 0 ≤ ∫ β in Δ..(1 / 2 : ℝ), ‖F_err (α + β)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hΔ_le fun _ _ ↦ sq_nonneg _
      linarith only [h1, h2, hl, hr']
    have hpar : ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖F_err (α + β)‖ ^ 2 =
        ∑ m ∈ I_M, ‖f m - b m‖ ^ 2 := by
      have hrew : ∀ β : ℝ, F_err (α + β) = ∑ m ∈ I_M,
          ((f m - b m) * CircleMethod.stdExp (-(α * (m : ℝ)))) *
            CircleMethod.stdExp (-(β * (m : ℝ))) :=
        fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_assoc, ← CircleMethod.stdExp_add]; congr 2; ring
      simp_rw [hrew]
      have hp := parseval_nat_stdExp_neg I_M
        (fun m ↦ (f m - b m) * CircleMethod.stdExp (-(α * (m : ℝ)))) (-1 / 2)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hp; rw [hp]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    exact (mul_le_mul_of_nonneg_left (hle_full.trans_eq hpar) (by positivity)).trans
      (ramare_err_L2_le hf_mul hf_bd hX hη0 hη1 hA₀1 hW₁_ge4 (by omega) hHX h1X_η hA_ge)
  have hbilin_int : (1 / X) * ∫ β in (-Δ)..Δ, ‖F_bilin (α + β)‖ ^ 2 ≤
      138 * (J : ℝ) ^ 2 * (K : ℝ) / (W : ℝ) + 24 * (J : ℝ) / (η * (W₁ : ℝ)) := by
    have hCS_j : ∀ β : ℝ, ‖F_bilin (α + β)‖ ^ 2 ≤
        (J : ℝ) * ∑ j ∈ Finset.range J,
          ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖ ^ 2 := fun β ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.range J) fun j ↦
        ∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))) 2
      simpa only [Finset.card_range] using h1.trans (sq_sum_le_card_mul_sum_sq (s := Finset.range J)
        (f := fun j ↦ ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖))
    have hgeom : ∑ j ∈ Finset.range J, 1 / R j ≤ 2 / (η * (W₁ : ℝ)) :=
      sum_range_inv_r_pow_le hW₁_pos hη0 (by linarith only [hη1]) J
    have hblk : ∀ j ∈ Finset.range J,
        (1 / X) * ∫ β in (-Δ)..Δ, ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖ ^ 2 ≤
          6 * (23 * (K : ℝ) / (W : ℝ) + 2 / R j) := fun j hj ↦ by
      have hRj_ge : (W₁ : ℝ) ≤ R j := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hr1.le) hW₁_pos.le
      have hRj_le : R j ≤ W₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr1.le (Finset.mem_range.mp hj).le) hW₁_pos.le
      have hW₁_4 : (4 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast hW₁_ge4
      have h16j : 16 * R j * (K : ℝ) ≤ (H : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRj_le (by norm_num))
          (Nat.cast_nonneg K)).trans h16W₂KH
      have hRW2j : R j * (W : ℝ) ^ 2 ≤ (H : ℝ) :=
        (mul_le_mul_of_nonneg_right hRj_le (sq_nonneg _)).trans hW₂W2H
      have h := ramare_bilin_block_L2_le hf_bd hc_bd hX (by linarith only [hRj_ge, hW₁_4])
        hr1.le hr2 hW2 hK1 hW4H hHX h16j hRW2j hcop hWq hqHW happrox
      dsimp only at h
      rw [show -(K : ℝ) / (H : ℝ) = -Δ by dsimp only [Δ]; ring] at h
      have hRs : R (j + 1) = r * R j := by dsimp only [R]; rw [pow_succ]; ring
      simpa only [P_blk, K_blk, G_blk, hRs] using h
    calc (1 / X) * ∫ β in (-Δ)..Δ, ‖F_bilin (α + β)‖ ^ 2
        ≤ (1 / X) * ∫ β in (-Δ)..Δ, (J : ℝ) * ∑ j ∈ Finset.range J,
            ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith only [hΔ_pos])
            ((by dsimp only [F_bilin, G_blk]; fun_prop : Continuous fun β ↦
              ‖F_bilin (α + β)‖ ^ 2).intervalIntegrable _ _)
            ((by dsimp only [G_blk]; fun_prop : Continuous fun β ↦ (J : ℝ) * ∑ j ∈ Finset.range J,
              ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖ ^ 2).intervalIntegrable _ _)
            fun β _ ↦ hCS_j β) (by positivity)
      _ = (J : ℝ) * ∑ j ∈ Finset.range J, ((1 / X) * ∫ β in (-Δ)..Δ,
            ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖ ^ 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
          · rw [← Finset.mul_sum]; ring
          · intro j _; exact (by dsimp only [G_blk]; fun_prop : Continuous fun β ↦
              ‖∑ p ∈ P_blk j, f p * G_blk j ((p : ℝ) * (α + β))‖ ^ 2).intervalIntegrable _ _
      _ ≤ (J : ℝ) * ∑ j ∈ Finset.range J, (6 * (23 * (K : ℝ) / (W : ℝ) + 2 / R j)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblk) (by positivity)
      _ = 138 * (J : ℝ) ^ 2 * (K : ℝ) / (W : ℝ) +
            12 * (J : ℝ) * ∑ j ∈ Finset.range J, 1 / R j := by
          have h2R : ∑ j ∈ Finset.range J, (2 : ℝ) / R j =
              2 * ∑ j ∈ Finset.range J, 1 / R j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum, h2R]; ring
      _ ≤ 138 * (J : ℝ) ^ 2 * (K : ℝ) / (W : ℝ) + 12 * (J : ℝ) * (2 / (η * (W₁ : ℝ))) := by
          have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 12 * (J : ℝ))
          linarith only [hmul]
      _ = _ := by ring
  have hmain_int : (1 / X) * ∫ β in (-Δ)..Δ, ‖F_f (α + β)‖ ^ 2 ≤
      2 * ((1 / X) * ∫ β in (-Δ)..Δ, ‖F_err (α + β)‖ ^ 2) +
        2 * ((1 / X) * ∫ β in (-Δ)..Δ, ‖F_bilin (α + β)‖ ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on (a := -Δ) (b := Δ) (μ := volume)
      (by linarith only [hΔ_pos])
      ((by dsimp only [F_f]; fun_prop :
        Continuous fun β ↦ ‖F_f (α + β)‖ ^ 2).intervalIntegrable (μ := volume) (-Δ) Δ)
      ((by dsimp only [F_err, F_bilin, G_blk]; fun_prop : Continuous fun β ↦
        2 * ‖F_err (α + β)‖ ^ 2 + 2 * ‖F_bilin (α + β)‖ ^ 2).intervalIntegrable
          (μ := volume) (-Δ) Δ)
      fun β _ ↦ by
      rw [hF_decomp (α + β)]
      have hna := norm_add_le (F_err (α + β)) (F_bilin (α + β))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hna 2
      nlinarith only [hsq, sq_nonneg (‖F_err (α + β)‖ - ‖F_bilin (α + β)‖)]
    rw [intervalIntegral.integral_add (f := fun β ↦ 2 * ‖F_err (α + β)‖ ^ 2)
        (g := fun β ↦ 2 * ‖F_bilin (α + β)‖ ^ 2)
        ((by dsimp only [F_err]; fun_prop : Continuous fun β ↦
          2 * ‖F_err (α + β)‖ ^ 2).intervalIntegrable (μ := volume) (-Δ) Δ)
        ((by dsimp only [F_bilin, G_blk]; fun_prop : Continuous fun β ↦
          2 * ‖F_bilin (α + β)‖ ^ 2).intervalIntegrable (μ := volume) (-Δ) Δ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / X)
    linarith only [h2]
  rw [show -(K : ℝ) / (H : ℝ) = -Δ by dsimp only [Δ]; ring] at hcut
  change shortIntervalTwistedL2 f X H α ≤
    3 / ((K : ℝ) ^ 2) + (1 / X) * ∫ β in (-Δ)..Δ, ‖F_f (α + β)‖ ^ 2 at hcut
  change shortIntervalTwistedL2 f X H α ≤ δ
  have h1 : 2 * (4 / A₀ + 2 * W₂ ^ 2 / (H : ℝ) + 16 / (W₁ : ℝ) + 20 * η) =
      8 / A₀ + 4 * W₂ ^ 2 / (H : ℝ) + 32 / (W₁ : ℝ) + 40 * η := by ring
  have h2 : 2 * (138 * (J : ℝ) ^ 2 * (K : ℝ) / (W : ℝ) + 24 * (J : ℝ) / (η * (W₁ : ℝ))) =
      276 * (J : ℝ) ^ 2 * (K : ℝ) / (W : ℝ) + 48 * (J : ℝ) / (η * (W₁ : ℝ)) := by ring
  linarith only [hδ, hcut, hmain_int, herr_int, hbilin_int, h1, h2, hK_bd, hA₀_bd, hη_bd,
    hW₁_inv_bd, hJ_W₁_bd, hW_bd, hW₂sq_H]

end PaperLib.Pretentious
