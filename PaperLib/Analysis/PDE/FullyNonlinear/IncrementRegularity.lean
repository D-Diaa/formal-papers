/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Incremental Difference-Quotient Regularity Bootstrap

Dyadic difference-quotient calculus lemmas on `EuclideanSpace ℝ ι` (Caffarelli–Cabré, Chapter 5,
Lemma 5.6) lifting mixed second-difference bounds
`|g(x + h) - g(x) - (g(y + h) - g(y))| ≤ M ‖h‖^β ‖x - y‖^{α₀}` to:

1. Interior `C^{0, β + α₀}` Hölder regularity when `β + α₀ < 1`.
2. Interior `C^{1, β + α₀ - 1}` regularity with gradient bounds and Hölder gradient estimates
   when `1 < β + α₀`.

## Main declarations

* `FullyNonlinearElliptic.holder_of_increment_holder`: dyadic Hölder bootstrap from subcritical
  mixed increments (`β + α₀ < 1`).
* `FullyNonlinearElliptic.c1alpha_of_increment_holder`: interior `C^{1, γ}` regularity bootstrap
  from supercritical mixed increments (`1 < β + α₀`).
-/

public section

noncomputable section

namespace FullyNonlinearElliptic

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 2: Incremental Difference-Quotient Calculus -/

section IncrementCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma dyadic_increment_telescope {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (x w : E) (k : ℕ) :
    ((2 : ℝ) ^ k)⁻¹ * (g (x + (2 : ℝ) ^ k • w) - g x) - (g (x + w) - g x) =
      ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1))⁻¹ *
        (g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hpow : (2 : ℝ) ^ (k + 1) • w = (2 : ℝ) ^ k • w + (2 : ℝ) ^ k • w := by
      rw [← add_smul, pow_succ, mul_two]
    rw [hpow, pow_succ, mul_inv]; ring

private lemma exists_dyadic_scale_in_band {a r₀ : ℝ} (ha : 0 < a) (har₀ : a < r₀) :
    ∃ N : ℕ, r₀ / 2 ≤ (2 : ℝ) ^ N * a ∧ (2 : ℝ) ^ N * a < r₀ := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (r₀ / a) one_lt_two
  have hex : ∃ n : ℕ, r₀ ≤ (2 : ℝ) ^ n * a := ⟨K, by rwa [div_lt_iff₀ ha] at hK |> le_of_lt⟩
  classical
  set M := Nat.find hex
  have hM : r₀ ≤ (2 : ℝ) ^ M * a := Nat.find_spec hex
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, pow_zero, one_mul] at hM; linarith
  refine ⟨M - 1, ?_, not_le.mp (Nat.find_min hex (Nat.sub_lt hM_pos zero_lt_one))⟩
  have h1 : r₀ ≤ 2 * ((2 : ℝ) ^ (M - 1) * a) := by
    calc r₀ ≤ (2 : ℝ) ^ M * a := hM
      _ = (2 : ℝ) ^ (M - 1 + 1) * a := by rw [Nat.sub_add_cancel hM_pos]
      _ = 2 * ((2 : ℝ) ^ (M - 1) * a) := by rw [pow_succ]; ring
  linarith

private lemma rpow_two_neg_pow_nat (c : ℝ) (m : ℕ) :
    (((2 : ℝ) ^ m)⁻¹) ^ c = ((2 : ℝ) ^ (-c)) ^ m := by
  rw [← Real.rpow_natCast 2 m, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-c)) m, ← Real.rpow_mul zero_le_two]
  congr 1; ring

private lemma two_pow_sum_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ :=
  (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range N)
    (fun _ _ ↦ pow_nonneg hq0 _) |>.trans (tsum_geometric_of_lt_one hq0 hq1).le

omit [DecidableEq ι] in
/-- **Dyadic Hölder bootstrap from mixed increments** (Caffarelli–Cabré, Lemma 5.6(a)):
a bounded function `g` whose second differences are `O(M ‖h‖^β ‖x - y‖^{α₀})` with
`β + α₀ < 1` is `C^{0, β + α₀}` on `B(c, r)` with universal constant depending only on
`β, α₀, r, R`. -/
theorem holder_of_increment_holder
    {β α₀ r R : ℝ} (hβ₀ : 0 < β) (hα₀ : 0 < α₀) (hsum_lt : β + α₀ < 1) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃c : EuclideanSpace ℝ ι⦄ ⦃M : ℝ⦄ ⦃g : EuclideanSpace ℝ ι → ℝ⦄,
        0 ≤ M → (∀ x ∈ Metric.ball c R, |g x| ≤ M) →
        (∀ h : EuclideanSpace ℝ ι, 0 < ‖h‖ → ‖h‖ < (R - r) / 2 →
          ∀ x ∈ Metric.ball c ((R + r) / 2), ∀ y ∈ Metric.ball c ((R + r) / 2),
            |g (x + h) - g x - (g (y + h) - g y)| ≤ M * ‖h‖ ^ β * ‖x - y‖ ^ α₀) →
        ∀ x ∈ Metric.ball c r, ∀ y ∈ Metric.ball c r,
          |g x - g y| ≤ C * M * ‖x - y‖ ^ (β + α₀) := by
  set σ : ℝ := β + α₀
  have hσ_pos : 0 < σ := add_pos hβ₀ hα₀
  set r₀ : ℝ := (R - r) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  set q : ℝ := (2 : ℝ) ^ (σ - 1)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C_far : ℝ := 2 / r₀ ^ σ
  set C_top : ℝ := (4 / r₀) * max 1 r₀ ^ (1 - σ)
  set C_sum : ℝ := 1 / (2 * (1 - q))
  refine ⟨C_far + C_top + C_sum,
    add_pos (add_pos (div_pos zero_lt_two (Real.rpow_pos_of_pos hr₀_pos _))
      (mul_pos (div_pos (by norm_num) hr₀_pos)
        (Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _)))
      (div_pos zero_lt_one (mul_pos zero_lt_two (sub_pos.mpr hq_lt1))),
    fun c M g hM hg_bdd hg_inc x hx y hy ↦ ?_⟩
  set w : EuclideanSpace ℝ ι := y - x
  rw [abs_sub_comm (g x) (g y), norm_sub_rev x y]
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · simp [sub_eq_zero.mp hw0, Real.zero_rpow hσ_pos.ne']
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    by_cases hw_ge : r₀ ≤ ‖w‖
    · have h1 := hg_bdd y (ball_subset_ball hrR.le hy)
      have h2 := hg_bdd x (ball_subset_ball hrR.le hx)
      have hdiff_le : |g y - g x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      have hrpow_le : r₀ ^ σ ≤ ‖w‖ ^ σ := Real.rpow_le_rpow hr₀_pos.le hw_ge hσ_pos.le
      have hfar : 2 * M ≤ C_far * M * ‖w‖ ^ σ := by
        dsimp only [C_far]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hr₀_pos _)]
        nlinarith
      exact hdiff_le.trans (hfar.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity)) (by positivity)) hM)
        (Real.rpow_nonneg hw_pos.le _)))
    · push Not at hw_ge
      obtain ⟨N, hN_lo, hN_hi⟩ := exists_dyadic_scale_in_band hw_pos hw_ge
      have htel := dyadic_increment_telescope g x w N
      rw [show x + w = y from add_sub_cancel x y] at htel
      have htri : |g y - g x| ≤ |((2 : ℝ) ^ N)⁻¹ * (g (x + (2 : ℝ) ^ N • w) - g x)| +
          |∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 1))⁻¹ *
            (g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x)| := by
        rw [show g y - g x = ((2 : ℝ) ^ N)⁻¹ * (g (x + (2 : ℝ) ^ N • w) - g x) -
            (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 1))⁻¹ *
              (g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x)) by linarith]
        exact abs_sub _ _
      have hxNw_R : x + (2 : ℝ) ^ N • w ∈ ball c R := by
        rw [mem_ball, dist_eq_norm,
          show x + (2 : ℝ) ^ N • w - c = (x - c) + (2 : ℝ) ^ N • w by abel]
        have h1 : ‖x - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
        have h2 : ‖(2 : ℝ) ^ N • w‖ < r₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact hN_hi
        have htri_n := norm_add_le (x - c) ((2 : ℝ) ^ N • w)
        dsimp [r₀] at h2; linarith
      have htop_bd : |((2 : ℝ) ^ N)⁻¹ * (g (x + (2 : ℝ) ^ N • w) - g x)| ≤
          C_top * M * ‖w‖ ^ σ := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 := hg_bdd _ hxNw_R; have h2 := hg_bdd _ (ball_subset_ball hrR.le hx)
        have hgd : |g (x + (2 : ℝ) ^ N • w) - g x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
        have hinv_le : ((2 : ℝ) ^ N)⁻¹ ≤ (2 / r₀) * ‖w‖ := by
          rw [inv_le_iff_one_le_mul₀' (by positivity)]
          have h3 : 1 ≤ (2 / r₀) * ((2 : ℝ) ^ N * ‖w‖) := by
            rw [div_mul_eq_mul_div, one_le_div hr₀_pos]; linarith
          linarith
        have hw_split : ‖w‖ = ‖w‖ ^ (1 - σ) * ‖w‖ ^ σ := by
          rw [← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one]
        have hw1σ : ‖w‖ ^ (1 - σ) ≤ max 1 r₀ ^ (1 - σ) :=
          Real.rpow_le_rpow hw_pos.le (hw_ge.le.trans (le_max_right _ _)) (by linarith)
        calc ((2 : ℝ) ^ N)⁻¹ * |g (x + (2 : ℝ) ^ N • w) - g x|
            ≤ ((2 / r₀) * ‖w‖) * (2 * M) :=
              mul_le_mul hinv_le hgd (abs_nonneg _) (by positivity)
          _ = (4 / r₀) * ‖w‖ ^ (1 - σ) * M * ‖w‖ ^ σ := by
              conv_lhs => rw [hw_split]
              ring
          _ ≤ C_top * M * ‖w‖ ^ σ := by dsimp only [C_top]; gcongr
      have hsum_bd : |∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 1))⁻¹ *
          (g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x)| ≤
          C_sum * M * ‖w‖ ^ σ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range N,
            |((2 : ℝ) ^ (j + 1))⁻¹ *
              (g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x)| ≤
            (M * ‖w‖ ^ σ / 2) * q ^ j := fun j hj ↦ by
          set h_j : EuclideanSpace ℝ ι := (2 : ℝ) ^ j • w
          have hhj_norm : ‖h_j‖ = (2 : ℝ) ^ j * ‖w‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hhj_pos : 0 < ‖h_j‖ := by rw [hhj_norm]; positivity
          have hhj_lt : ‖h_j‖ < r₀ := by
            rw [hhj_norm]
            exact (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hj).le) hw_pos.le).trans_lt hN_hi
          have hxj_mid : x + h_j ∈ ball c ((R + r) / 2) := by
            rw [mem_ball, dist_eq_norm, show x + h_j - c = (x - c) + h_j by abel]
            have h1 : ‖x - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
            have htri_j := norm_add_le (x - c) h_j
            dsimp [r₀] at hhj_lt; linarith
          have hinc := hg_inc h_j hhj_pos hhj_lt (x + h_j) hxj_mid x
            (ball_subset_ball (by linarith) hx)
          have hval_eq : g (x + h_j + h_j) - g (x + h_j) - (g (x + h_j) - g x) =
              g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x := by
            rw [show x + h_j + h_j = x + (2 : ℝ) ^ (j + 1) • w by
              dsimp [h_j]; rw [add_assoc, ← add_smul, pow_succ, mul_two]]
            dsimp [h_j]; ring
          rw [hval_eq, add_sub_cancel_left, mul_assoc, ← Real.rpow_add hhj_pos] at hinc
          rw [abs_mul, abs_of_pos (by positivity)]
          calc ((2 : ℝ) ^ (j + 1))⁻¹ *
                |g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x|
              ≤ ((2 : ℝ) ^ (j + 1))⁻¹ * (M * ‖h_j‖ ^ σ) :=
                mul_le_mul_of_nonneg_left hinc (by positivity)
            _ = (M * ‖w‖ ^ σ / 2) * q ^ j := by
                rw [hhj_norm, Real.mul_rpow (by positivity) hw_pos.le, pow_succ, mul_inv]
                have hpow_q : ((2 : ℝ) ^ j) ^ σ * ((2 : ℝ) ^ j)⁻¹ = q ^ j := by
                  rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two,
                    ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
                  dsimp only [q]
                  rw [← Real.rpow_natCast ((2 : ℝ) ^ (σ - 1)) j, ← Real.rpow_mul zero_le_two]
                  congr 1; ring
                calc ((2 : ℝ) ^ j)⁻¹ * 2⁻¹ * (M * (((2 : ℝ) ^ j) ^ σ * ‖w‖ ^ σ))
                    = (M * ‖w‖ ^ σ / 2) * (((2 : ℝ) ^ j) ^ σ * ((2 : ℝ) ^ j)⁻¹) := by ring
                  _ = (M * ‖w‖ ^ σ / 2) * q ^ j := by rw [hpow_q]
        calc ∑ j ∈ Finset.range N, |((2 : ℝ) ^ (j + 1))⁻¹ *
                (g (x + (2 : ℝ) ^ (j + 1) • w) - 2 * g (x + (2 : ℝ) ^ j • w) + g x)|
            ≤ ∑ j ∈ Finset.range N, (M * ‖w‖ ^ σ / 2) * q ^ j := Finset.sum_le_sum hterm
          _ = (M * ‖w‖ ^ σ / 2) * ∑ j ∈ Finset.range N, q ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ (M * ‖w‖ ^ σ / 2) * (1 - q)⁻¹ := by
              gcongr; exact two_pow_sum_geom_le hq_pos.le hq_lt1 N
          _ = C_sum * M * ‖w‖ ^ σ := by
              dsimp [C_sum]; have : 1 - q ≠ 0 := (sub_pos.mpr hq_lt1).ne'; field_simp
      have hC_pos : 0 ≤ C_far * M * ‖w‖ ^ σ := by positivity
      linarith

private lemma midpoint_dyadic_grid_bound
    {f : ℝ → ℝ} {a B γ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hf0 : f 0 = 0) (hfa : f a = 0)
    (hmid : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a, u < v →
      |f ((u + v) / 2) - (f u + f v) / 2| ≤ B * ((v - u) / 2) ^ (1 + γ)) :
    ∀ m j : ℕ, j ≤ 2 ^ m →
      |f ((j : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a)| ≤
        B * a ^ (1 + γ) * ∑ l ∈ Finset.range m, ((2 : ℝ) ^ (-(1 + γ))) ^ (l + 1) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 + γ)); have hq_nn : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  intro m; induction m with
  | zero => intro j hj; simp only [pow_zero, inv_one, Finset.range_zero, Finset.sum_empty,
      mul_zero]; interval_cases j <;> simp [hf0, hfa]
  | succ m ih =>
    intro j hj; rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have hk : k ≤ 2 ^ m := by rw [pow_succ'] at hj; omega
      rw [show ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a =
          (k : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a by push_cast; rw [pow_succ']; field_simp,
        Finset.sum_range_succ, mul_add]
      exact (ih k hk).trans (le_add_of_nonneg_right (by positivity))
    · have hk_lt : k < 2 ^ m := by rw [pow_succ'] at hj; omega
      set u : ℝ := (k : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a
      set v : ℝ := ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a
      have hu_mem : u ∈ Icc (0 : ℝ) a := ⟨by positivity, by
        have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_lt.le
        calc u ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ * a := by dsimp [u]; gcongr
          _ = a := by field_simp⟩
      have hv_mem : v ∈ Icc (0 : ℝ) a := ⟨by positivity, by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_lt
        calc v ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ * a := by dsimp [v]; gcongr
          _ = a := by field_simp⟩
      have huv : u < v := by
        dsimp [u, v]; push_cast
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith : (k : ℝ) < (k : ℝ) + 1)
          (by positivity)) ha
      have hmid_uv := hmid u hu_mem v hv_mem huv
      rw [show (u + v) / 2 = ((2 * k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a by
          dsimp [u, v]; push_cast; rw [pow_succ]; ring,
        show (v - u) / 2 = ((2 : ℝ) ^ (m + 1))⁻¹ * a by
          dsimp [u, v]; push_cast; rw [pow_succ]; ring] at hmid_uv
      have hu_bd := ih k hk_lt.le; have hv_bd := ih (k + 1) hk_lt
      have htri : |f (((2 * k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a)| ≤
          (|f u| + |f v|) / 2 + B * (((2 : ℝ) ^ (m + 1))⁻¹ * a) ^ (1 + γ) := by
        have h1 : |f (((2 * k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a)| ≤ |(f u + f v) / 2| +
            |f (((2 * k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a) - (f u + f v) / 2| := by
          conv_lhs => rw [show f (((2 * k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a) =
            (f u + f v) / 2 +
              (f (((2 * k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ * a) - (f u + f v) / 2) by ring]
          exact abs_add_le _ _
        have h2 : |(f u + f v) / 2| ≤ (|f u| + |f v|) / 2 := by
          rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
        linarith
      have hrpow_eq : B * (((2 : ℝ) ^ (m + 1))⁻¹ * a) ^ (1 + γ) =
          B * a ^ (1 + γ) * q ^ (m + 1) := by
        rw [Real.mul_rpow (by positivity) ha.le, rpow_two_neg_pow_nat]; ring
      rw [Finset.sum_range_succ, mul_add]; linarith

private lemma one_dim_chord_deviation_le
    {f : ℝ → ℝ} {a B γ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) a)) (hf0 : f 0 = 0) (hfa : f a = 0)
    (hmid : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a, u < v →
      |f ((u + v) / 2) - (f u + f v) / 2| ≤ B * ((v - u) / 2) ^ (1 + γ)) :
    ∀ t ∈ Icc (0 : ℝ) a, |f t| ≤ B * ((1 - (2 : ℝ) ^ (-(1 + γ)))⁻¹) * a ^ (1 + γ) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 + γ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgrid : ∀ m j : ℕ, j ≤ 2 ^ m →
      |f ((j : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a)| ≤ B * (1 - q)⁻¹ * a ^ (1 + γ) := fun m j hj ↦ by
    have hsum_le : ∑ l ∈ Finset.range m, q ^ (l + 1) ≤ (1 - q)⁻¹ :=
      (by rw [Finset.sum_range_succ']; linarith :
        ∑ l ∈ Finset.range m, q ^ (l + 1) ≤ ∑ l ∈ Finset.range (m + 1), q ^ l).trans
          (two_pow_sum_geom_le hq_pos.le hq_lt1 _)
    calc |f ((j : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a)|
        ≤ B * a ^ (1 + γ) * ∑ l ∈ Finset.range m, q ^ (l + 1) :=
          midpoint_dyadic_grid_bound ha hB hf0 hfa hmid m j hj
      _ ≤ B * a ^ (1 + γ) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hB (Real.rpow_nonneg ha.le _))
      _ = B * (1 - q)⁻¹ * a ^ (1 + γ) := by ring
  intro t ht; set tSeq : ℕ → ℝ := fun m ↦ (⌊t / a * (2 : ℝ) ^ m⌋₊ : ℝ) * ((2 : ℝ) ^ m)⁻¹ * a
  have hfl_le_pow : ∀ m : ℕ, ⌊t / a * (2 : ℝ) ^ m⌋₊ ≤ 2 ^ m := fun m ↦ by
    have h1 : (⌊t / a * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ (2 : ℝ) ^ m :=
      (Nat.floor_le (by have := ht.1; positivity)).trans (by
        have hta : t / a ≤ 1 := (div_le_one ha).mpr ht.2
        nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m])
    exact_mod_cast h1
  have htSeq_mem : ∀ m : ℕ, tSeq m ∈ Icc (0 : ℝ) a := fun m ↦ ⟨by dsimp [tSeq]; positivity, by
    have hle_r : (⌊t / a * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hfl_le_pow m
    calc tSeq m ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ * a := by dsimp [tSeq]; gcongr
      _ = a := by field_simp⟩
  have htSeq_lim : Tendsto tSeq atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (show Tendsto (fun m : ℕ ↦ a * ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) by
        simpa only [mul_zero] using (tendsto_const_nhds (x := a)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    have hfl_le : (⌊t / a * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ t / a * (2 : ℝ) ^ m :=
      Nat.floor_le (by have := ht.1; positivity)
    have hfl_gt : t / a * (2 : ℝ) ^ m - 1 < (⌊t / a * (2 : ℝ) ^ m⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (t / a * (2 : ℝ) ^ m)]
    have hts_le : tSeq m ≤ t := by
      calc tSeq m ≤ (t / a * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ * a := by dsimp [tSeq]; gcongr
        _ = t := by field_simp
    have hts_gt : t - ((2 : ℝ) ^ m)⁻¹ * a ≤ tSeq m := by
      have hmul := mul_lt_mul_of_pos_right hfl_gt (by positivity : 0 < ((2 : ℝ) ^ m)⁻¹ * a)
      have hlhs : (t / a * (2 : ℝ) ^ m - 1) * (((2 : ℝ) ^ m)⁻¹ * a) =
          t - ((2 : ℝ) ^ m)⁻¹ * a := by field_simp
      dsimp [tSeq]; linarith
    rw [Real.norm_eq_abs, abs_le]
    have heq_pow : ((2 : ℝ) ^ m)⁻¹ * a = a * (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]; ring
    exact ⟨by linarith, by linarith⟩
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp <|
      (hf_cont.continuousWithinAt ht).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_lim
          (Eventually.of_forall htSeq_mem)))
    (Eventually.of_forall fun m ↦ hgrid m _ (hfl_le_pow m))

private lemma one_dim_c1gamma_taylor
    {f : ℝ → ℝ} {s₀ M γ : ℝ} (hs₀ : 0 < s₀) (hM : 0 ≤ M) (hγ₀ : 0 < γ)
    (hf_cont : ContinuousOn f (Icc (-s₀) s₀))
    (hinc : ∀ t ∈ Icc (-s₀) s₀, ∀ h : ℝ, 0 < h → t - h ∈ Icc (-s₀) s₀ → t + h ∈ Icc (-s₀) s₀ →
      |f (t + h) - 2 * f t + f (t - h)| ≤ M * h ^ (1 + γ)) :
    ∃ D : ℝ,
      (∀ t : ℝ, |t| ≤ s₀ → |f t - f 0 - D * t| ≤
        (1 / (2 * (1 - (2 : ℝ) ^ (-γ))) + (2 : ℝ) ^ γ / (1 - (2 : ℝ) ^ (-(1 + γ))) + 1) *
          M * |t| ^ (1 + γ)) ∧
      HasDerivAt f D 0 := by
  set q₁ : ℝ := (2 : ℝ) ^ (-γ); set q₂ : ℝ := (2 : ℝ) ^ (-(1 + γ))
  have hq₁_lt1 : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq₂_lt1 : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set K₀ : ℝ := 1 / ((2 : ℝ) ^ (1 + γ) * (1 - q₁))
  set K₁ : ℝ := 1 / (2 * (1 - q₁))
  set K₂ : ℝ := (2 : ℝ) ^ γ / (1 - q₂)
  set C₁ : ℝ := K₁ + K₂ + 1
  set Q : ℕ → ℝ := fun k ↦ (f (((2 : ℝ) ^ k)⁻¹ * s₀) - f 0) / (((2 : ℝ) ^ k)⁻¹ * s₀)
  have hQ_step : ∀ k : ℕ, dist (Q k) (Q (k + 1)) ≤
      (M * s₀ ^ γ / (2 : ℝ) ^ (1 + γ)) * q₁ ^ k := fun k ↦ by
    set h_k : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹ * s₀
    have hhk_pos : 0 < h_k := by dsimp [h_k]; positivity
    have h2hk : ((2 : ℝ) ^ k)⁻¹ * s₀ = 2 * h_k := by dsimp [h_k]; rw [pow_succ]; ring
    have hhk_le : 2 * h_k ≤ s₀ := by
      rw [← h2hk]; have h1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      nlinarith
    have hmid := hinc h_k ⟨by linarith, by linarith⟩ h_k hhk_pos
      (by simp [hs₀.le]) ⟨by linarith, by linarith⟩
    have hQ_diff : Q k - Q (k + 1) = (f (h_k + h_k) - 2 * f h_k + f (h_k - h_k)) / (2 * h_k) := by
      rw [show Q k = (f (2 * h_k) - f 0) / (2 * h_k) by dsimp [Q]; rw [h2hk],
        show Q (k + 1) = (f h_k - f 0) / h_k from rfl, sub_self, show h_k + h_k = 2 * h_k by ring]
      have hne : h_k ≠ 0 := hhk_pos.ne'; field_simp; ring
    rw [Real.dist_eq, hQ_diff, abs_div, abs_of_pos (mul_pos zero_lt_two hhk_pos)]
    calc |f (h_k + h_k) - 2 * f h_k + f (h_k - h_k)| / (2 * h_k)
        ≤ (M * h_k ^ (1 + γ)) / (2 * h_k) := by gcongr
      _ = (M / 2) * h_k ^ γ := by rw [Real.rpow_add hhk_pos, Real.rpow_one]; field_simp
      _ = (M * s₀ ^ γ / (2 : ℝ) ^ (1 + γ)) * q₁ ^ k := by
          dsimp [h_k, q₁]; rw [Real.mul_rpow (by positivity) hs₀.le, pow_succ, mul_inv,
            Real.mul_rpow (by positivity) (by positivity), rpow_two_neg_pow_nat]
          have hpow2 : (2 : ℝ)⁻¹ ^ γ * 2⁻¹ = 1 / (2 : ℝ) ^ (1 + γ) := by
            rw [Real.inv_rpow zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one]; field_simp
          calc M / 2 * (((2 : ℝ) ^ (-γ)) ^ k * (2 : ℝ)⁻¹ ^ γ * s₀ ^ γ)
              = M * s₀ ^ γ * ((2 : ℝ)⁻¹ ^ γ * 2⁻¹) * ((2 : ℝ) ^ (-γ)) ^ k := by ring
            _ = (M * s₀ ^ γ / (2 : ℝ) ^ (1 + γ)) * ((2 : ℝ) ^ (-γ)) ^ k := by rw [hpow2]; ring
  obtain ⟨D, hQ_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q₁ _ hq₁_lt1 hQ_step)
  have hQ_dist : ∀ m : ℕ, |Q m - D| ≤ K₀ * M * (((2 : ℝ) ^ m)⁻¹ * s₀) ^ γ := fun m ↦ by
    have hd := dist_le_of_le_geometric_of_tendsto q₁ _ hq₁_lt1 hQ_step hQ_lim m
    rw [Real.dist_eq] at hd; refine hd.trans_eq ?_
    dsimp [K₀, q₁]; rw [Real.mul_rpow (by positivity) hs₀.le, rpow_two_neg_pow_nat]; field_simp
  have hpos_taylor : ∀ t : ℝ, 0 < t → t ≤ s₀ →
      |f t - f 0 - D * t| ≤ (K₁ + K₂) * M * t ^ (1 + γ) := fun t ht_pos ht_le ↦ by
    obtain ⟨m, hm_lo, hm_hi⟩ : ∃ m : ℕ,
        (((2 : ℝ) ^ m)⁻¹ * s₀) / 2 ≤ t ∧ t ≤ ((2 : ℝ) ^ m)⁻¹ * s₀ := by
      rcases eq_or_lt_of_le ht_le with rfl | ht_lt
      · exact ⟨0, by simp; linarith, by simp⟩
      · obtain ⟨m, hm1, hm2⟩ := exists_dyadic_scale_in_band ht_pos ht_lt
        exact ⟨m, by rw [div_le_iff₀ zero_lt_two, inv_mul_le_iff₀ (by positivity)]; linarith,
          (le_inv_mul_iff₀ (by positivity)).mpr hm2.le⟩
    set a_m : ℝ := ((2 : ℝ) ^ m)⁻¹ * s₀; have ham_pos : 0 < a_m := by dsimp [a_m]; positivity
    have ham_le : a_m ≤ s₀ := by
      dsimp [a_m]; have h1 : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      nlinarith
    set g_a : ℝ → ℝ := fun u ↦ f u - f 0 - Q m * u
    have hga_cont : ContinuousOn g_a (Icc (0 : ℝ) a_m) :=
      ((hf_cont.mono (Icc_subset_Icc (by linarith) ham_le)).sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id)
    have hga_mid : ∀ u ∈ Icc (0 : ℝ) a_m, ∀ v ∈ Icc (0 : ℝ) a_m, u < v →
        |g_a ((u + v) / 2) - (g_a u + g_a v) / 2| ≤ (M / 2) * ((v - u) / 2) ^ (1 + γ) :=
      fun u hu v hv huv ↦ by
        set h_uv := (v - u) / 2; set t_uv := (u + v) / 2
        have h1 := hinc t_uv ⟨by dsimp [t_uv]; linarith [hu.1, hv.1],
          by dsimp [t_uv]; linarith [hu.2, hv.2]⟩ h_uv (by dsimp [h_uv]; linarith)
          (by rw [show t_uv - h_uv = u by dsimp [t_uv, h_uv]; ring]
              exact ⟨by linarith [hu.1], hu.2.trans ham_le⟩)
          (by rw [show t_uv + h_uv = v by dsimp [t_uv, h_uv]; ring]
              exact ⟨by linarith [hv.1], hv.2.trans ham_le⟩)
        rw [show g_a t_uv - (g_a u + g_a v) / 2 =
            -(f (t_uv + h_uv) - 2 * f t_uv + f (t_uv - h_uv)) / 2 by
            rw [show t_uv - h_uv = u by dsimp [t_uv, h_uv]; ring,
              show t_uv + h_uv = v by dsimp [t_uv, h_uv]; ring]; dsimp [g_a, t_uv]; ring,
          abs_div, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        linarith
    have hchord := one_dim_chord_deviation_le ham_pos (by positivity) hγ₀ hga_cont
      (by simp [g_a]) (by dsimp [g_a, Q, a_m]; rw [div_mul_cancel₀ _ ham_pos.ne']; ring)
      hga_mid t ⟨ht_pos.le, hm_hi⟩
    have ham_le_2t : a_m ≤ 2 * t := by linarith
    have hchord' : |f t - f 0 - Q m * t| ≤ K₂ * M * t ^ (1 + γ) := by
      have ham_rpow : a_m ^ (1 + γ) ≤ (2 : ℝ) ^ (1 + γ) * t ^ (1 + γ) :=
        (Real.rpow_le_rpow ham_pos.le ham_le_2t (by linarith)).trans_eq
          (Real.mul_rpow zero_le_two ht_pos.le)
      calc |f t - f 0 - Q m * t| = |g_a t| := rfl
        _ ≤ (M / 2) * (1 - q₂)⁻¹ * a_m ^ (1 + γ) := hchord
        _ ≤ (M / 2) * (1 - q₂)⁻¹ * ((2 : ℝ) ^ (1 + γ) * t ^ (1 + γ)) :=
            mul_le_mul_of_nonneg_left ham_rpow (by positivity)
        _ = K₂ * M * t ^ (1 + γ) := by
            dsimp [K₂]; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; field_simp
    have hslope' : |(Q m - D) * t| ≤ K₁ * M * t ^ (1 + γ) := by
      rw [abs_mul, abs_of_pos ht_pos]
      have ham_γ : a_m ^ γ ≤ (2 : ℝ) ^ γ * t ^ γ :=
        (Real.rpow_le_rpow ham_pos.le ham_le_2t hγ₀.le).trans_eq
          (Real.mul_rpow zero_le_two ht_pos.le)
      calc |Q m - D| * t ≤ (K₀ * M * a_m ^ γ) * t :=
            mul_le_mul_of_nonneg_right (hQ_dist m) ht_pos.le
        _ ≤ (K₀ * M * ((2 : ℝ) ^ γ * t ^ γ)) * t := by gcongr
        _ = K₁ * M * t ^ (1 + γ) := by
            dsimp [K₀, K₁]
            rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_add ht_pos, Real.rpow_one]
            field_simp
    rw [show f t - f 0 - D * t = (f t - f 0 - Q m * t) + (Q m - D) * t by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hall_taylor : ∀ t : ℝ, |t| ≤ s₀ → |f t - f 0 - D * t| ≤ C₁ * M * |t| ^ (1 + γ) := by
    intro t ht; rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · set u := -t; have hu_pos : 0 < u := neg_pos.mpr ht_neg
      have hu_le : u ≤ s₀ := by simpa [u, abs_of_neg ht_neg] using ht
      have h1 := hpos_taylor u hu_pos hu_le
      have hsym := hinc 0 ⟨by linarith, hs₀.le⟩ u hu_pos
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      simp only [zero_add, zero_sub] at hsym
      rw [abs_of_neg ht_neg, show f t - f 0 - D * t =
          (f u - 2 * f 0 + f (-u)) - (f u - f 0 - D * u) by dsimp [u]; rw [neg_neg]; ring]
      exact (abs_sub _ _).trans (by dsimp [C₁]; linarith)
    · simp [Real.zero_rpow (by linarith : (1 + γ) ≠ 0)]
    · rw [abs_of_pos ht_pos]
      exact (hpos_taylor t ht_pos (by simpa [abs_of_pos ht_pos] using ht)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) hM)
          (Real.rpow_nonneg ht_pos.le _))
  refine ⟨D, hall_taylor, ?_⟩
  rw [hasDerivAt_iff_tendsto]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖t - 0‖⁻¹ * ‖f t - f 0 - (t - 0) • D‖ ≤ C₁ * M * |t - 0| ^ γ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs₀] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [Real.zero_rpow hγ₀.ne']
    · have htd : 0 < |t| := abs_pos.mpr ht0; have hb := hall_taylor t ht.le
      simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul]; rw [mul_comm t D]
      calc |t|⁻¹ * |f t - f 0 - D * t|
          ≤ |t|⁻¹ * (C₁ * M * |t| ^ (1 + γ)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = C₁ * M * |t| ^ γ := by rw [Real.rpow_add htd, Real.rpow_one]; field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hev ?_
  have hcont : Continuous (fun t : ℝ ↦ C₁ * M * |t - 0| ^ γ) :=
    continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hγ₀.le)
  simpa only [sub_self, abs_zero, Real.zero_rpow hγ₀.ne', mul_zero] using hcont.tendsto 0

omit [DecidableEq ι] in
private lemma norm_toLp_le_sqrt_mul {v : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : ι, |v i| ≤ B) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖v i‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h1 : ‖v i‖ ≤ B := by simpa [Real.norm_eq_abs] using hv i
          nlinarith [norm_nonneg (v i)]
      _ = (Real.sqrt (Fintype.card ι) * B) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [norm_nonneg (WithLp.toLp 2 v), mul_nonneg (Real.sqrt_nonneg (Fintype.card ι)) hB]

omit [DecidableEq ι] in
/-- **Interior `C^{1,γ}` regularity from supercritical mixed increments** (Caffarelli–Cabré,
Lemma 5.6(b)): a continuous bounded function `g` whose second differences are
`O(M ‖h‖^β ‖x - y‖^{α₀})` with `1 < β + α₀` belongs to `C^1(B(c, r))` with
`‖∇g(x)‖ ≤ C M` and `‖∇g(x) - ∇g(y)‖ ≤ C M ‖x - y‖^{β + α₀ - 1}` for universal `C > 0`
depending only on `|ι|, β, α₀, r, R`. -/
theorem c1alpha_of_increment_holder
    {β α₀ r R : ℝ} (hsum_gt : 1 < β + α₀) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃c : EuclideanSpace ℝ ι⦄ ⦃M : ℝ⦄ ⦃g : EuclideanSpace ℝ ι → ℝ⦄,
        0 ≤ M → ContinuousOn g (Metric.ball c R) →
        (∀ x ∈ Metric.ball c R, |g x| ≤ M) →
        (∀ h : EuclideanSpace ℝ ι, 0 < ‖h‖ → ‖h‖ < (R - r) / 2 →
          ∀ x ∈ Metric.ball c ((R + r) / 2), ∀ y ∈ Metric.ball c ((R + r) / 2),
            |g (x + h) - g x - (g (y + h) - g y)| ≤ M * ‖h‖ ^ β * ‖x - y‖ ^ α₀) →
        ContDiffOn ℝ 1 g (Metric.ball c r) ∧
        (∀ x ∈ Metric.ball c r, DifferentiableAt ℝ g x) ∧
        (∀ x ∈ Metric.ball c r, ‖gradient g x‖ ≤ C * M) ∧
        (∀ x ∈ Metric.ball c r, ∀ y ∈ Metric.ball c r,
          ‖gradient g x - gradient g y‖ ≤ C * M * ‖x - y‖ ^ (β + α₀ - 1)) := by
  classical
  set γ : ℝ := β + α₀ - 1; have hγ₀ : 0 < γ := by dsimp [γ]; linarith
  set s₀ : ℝ := (R - r) / 4; have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith
  set C₁ : ℝ := 1 / (2 * (1 - (2 : ℝ) ^ (-γ))) +
    (2 : ℝ) ^ γ / (1 - (2 : ℝ) ^ (-(1 + γ))) + 1
  have hC₁_pos : 0 < C₁ := by
    have hq₁ : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hq₂ : (2 : ℝ) ^ (-(1 + γ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h1 : 0 < 1 / (2 * (1 - (2 : ℝ) ^ (-γ))) :=
      div_pos zero_lt_one (mul_pos zero_lt_two (sub_pos.mpr hq₁))
    have h2 : 0 < (2 : ℝ) ^ γ / (1 - (2 : ℝ) ^ (-(1 + γ))) :=
      div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sub_pos.mpr hq₂)
    linarith
  set K_grad : ℝ := 2 / s₀ + C₁ * s₀ ^ γ; set K_hold : ℝ := max (2 * K_grad / s₀ ^ γ) (2 * C₁ + 1)
  set C : ℝ := Real.sqrt (Fintype.card ι) * max K_grad K_hold + 1
  refine ⟨C, by positivity, fun c M g hM hg_cont hg_bdd hg_inc ↦ ?_⟩
  have he_norm : ∀ i : ι, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hline_prop : ∀ z ∈ ball c (r + s₀), ∀ i : ι,
      ∃ D_i : ℝ,
        (∀ t : ℝ, |t| ≤ s₀ → |g (z + t • EuclideanSpace.single i 1) - g z - D_i * t| ≤
          C₁ * M * |t| ^ (1 + γ)) ∧
        HasDerivAt (fun t : ℝ ↦ g (z + t • EuclideanSpace.single i 1)) D_i 0 := fun z hz i ↦ by
    set e_i := EuclideanSpace.single i (1 : ℝ)
    have hz_norm : ‖z - c‖ < r + s₀ := by simpa [mem_ball, dist_eq_norm] using hz
    have hseg_mid : ∀ t : ℝ, |t| ≤ s₀ → z + t • e_i ∈ ball c ((R + r) / 2) := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm, show z + t • e_i - c = (z - c) + t • e_i by abel]
      have h1 : ‖t • e_i‖ ≤ s₀ := by rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]; exact ht
      have htri := norm_add_le (z - c) (t • e_i); dsimp [s₀] at hz_norm h1 ⊢; linarith
    have hf_cont : ContinuousOn (fun t : ℝ ↦ g (z + t • e_i)) (Icc (-s₀) s₀) :=
      (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
        fun t ht ↦ ball_subset_ball (by linarith) (hseg_mid t (abs_le.mpr ht))
    have hf_inc : ∀ t ∈ Icc (-s₀) s₀, ∀ h : ℝ, 0 < h → t - h ∈ Icc (-s₀) s₀ →
        t + h ∈ Icc (-s₀) s₀ →
        |g (z + (t + h) • e_i) - 2 * g (z + t • e_i) + g (z + (t - h) • e_i)| ≤
          M * h ^ (1 + γ) := fun t ht h hh htm htp ↦ by
      have hh_norm : ‖h • e_i‖ = h := by
        rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg hh.le]
      have h1 := hg_inc (h • e_i) (by rw [hh_norm]; exact hh)
        (by rw [hh_norm]; dsimp [s₀] at htm htp ⊢; linarith [htm.1, htp.2])
        (z + t • e_i) (hseg_mid t (abs_le.mpr ht))
        (z + (t - h) • e_i) (hseg_mid (t - h) (abs_le.mpr htm))
      rw [show z + t • e_i + h • e_i = z + (t + h) • e_i by rw [add_assoc, ← add_smul],
        show z + (t - h) • e_i + h • e_i = z + t • e_i by
          rw [add_assoc, ← add_smul, sub_add_cancel],
        show ‖(z + t • e_i) - (z + (t - h) • e_i)‖ = h by
          rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_cancel, hh_norm],
        hh_norm, mul_assoc, ← Real.rpow_add hh,
        show β + α₀ = 1 + γ from by dsimp only [γ]; ring] at h1
      convert h1 using 2; ring
    obtain ⟨D_i, htay, hderiv⟩ := one_dim_c1gamma_taylor hs₀ hM hγ₀ hf_cont hf_inc
    exact ⟨D_i, fun t ht ↦ by simpa only [zero_smul, add_zero] using htay t ht, hderiv⟩
  choose D_fn hD_tay hD_deriv using fun z : {z // z ∈ ball c (r + s₀)} ↦ fun i : ι ↦
    hline_prop z.1 z.2 i
  set D_ext : EuclideanSpace ℝ ι → ι → ℝ := fun z i ↦
    if hz : z ∈ ball c (r + s₀) then D_fn ⟨z, hz⟩ i else 0
  have hD_bdd : ∀ z ∈ ball c (r + s₀), ∀ i : ι, |D_ext z i| ≤ K_grad * M := fun z hz i ↦ by
    simp only [D_ext, hz, ↓reduceDIte]
    have htay := hD_tay ⟨z, hz⟩ i s₀ (abs_of_pos hs₀).le; rw [abs_of_pos hs₀] at htay
    have hz_norm : ‖z - c‖ < r + s₀ := by simpa [mem_ball, dist_eq_norm] using hz
    have hzs : z + s₀ • EuclideanSpace.single i 1 ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, show z + s₀ • EuclideanSpace.single i 1 - c =
          (z - c) + s₀ • EuclideanSpace.single i 1 by abel]
      have h1 : ‖s₀ • EuclideanSpace.single i (1 : ℝ)‖ = s₀ := by
        rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg hs₀.le]
      have htri := norm_add_le (z - c) (s₀ • EuclideanSpace.single i 1)
      dsimp [s₀] at hz_norm h1 ⊢; linarith
    have h1 := hg_bdd _ hzs; have h2 := hg_bdd _ (ball_subset_ball (by dsimp [s₀]; linarith) hz)
    have hdiff_2M : |g (z + s₀ • EuclideanSpace.single i 1) - g z| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith)
    have hDs : |D_fn ⟨z, hz⟩ i| * s₀ ≤ (2 + C₁ * s₀ ^ (1 + γ)) * M := by
      have h3 := abs_sub (g (z + s₀ • EuclideanSpace.single i 1) - g z)
        (g (z + s₀ • EuclideanSpace.single i 1) - g z - D_fn ⟨z, hz⟩ i * s₀)
      rw [sub_sub_cancel, abs_mul, abs_of_pos hs₀] at h3; linarith
    rw [← le_div_iff₀ hs₀] at hDs
    refine hDs.trans_eq ?_; dsimp [K_grad]; rw [Real.rpow_add hs₀, Real.rpow_one]; field_simp
  have hD_hold : ∀ x ∈ ball c (r + s₀), ∀ y ∈ ball c (r + s₀), ∀ i : ι,
      |D_ext x i - D_ext y i| ≤ K_hold * M * ‖x - y‖ ^ γ := fun x hx y hy i ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp [Real.zero_rpow hγ₀.ne']
    · set d := ‖x - y‖; have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      by_cases hd_ge : s₀ ≤ d
      · have hdiff : |D_ext x i - D_ext y i| ≤ 2 * K_grad * M :=
          (abs_sub _ _).trans (by linarith [hD_bdd x hx i, hD_bdd y hy i])
        have hdγ : s₀ ^ γ ≤ d ^ γ := Real.rpow_le_rpow hs₀.le hd_ge hγ₀.le
        have hKgrad_nonneg : 0 ≤ K_grad := by dsimp [K_grad]; positivity
        calc |D_ext x i - D_ext y i| ≤ 2 * K_grad * M := hdiff
          _ ≤ (2 * K_grad / s₀ ^ γ) * M * d ^ γ := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
                le_div_iff₀ (Real.rpow_pos_of_pos hs₀ _)]
              exact mul_le_mul_of_nonneg_left hdγ (by positivity)
          _ ≤ K_hold * M * d ^ γ := by gcongr; exact le_max_left _ _
      · push Not at hd_ge; simp only [D_ext, hx, hy, ↓reduceDIte]
        set e_i := EuclideanSpace.single i (1 : ℝ)
        have htx := hD_tay ⟨x, hx⟩ i d (by rw [abs_of_pos hd_pos]; exact hd_ge.le)
        have hty := hD_tay ⟨y, hy⟩ i d (by rw [abs_of_pos hd_pos]; exact hd_ge.le)
        rw [abs_of_pos hd_pos] at htx hty
        have hd_norm : ‖d • e_i‖ = d := by
          rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg hd_pos.le]
        have hinc := hg_inc (d • e_i) (by rw [hd_norm]; exact hd_pos)
          (by rw [hd_norm]; dsimp [s₀] at hd_ge; linarith)
          x (ball_subset_ball (by dsimp [s₀]; linarith) hx)
          y (ball_subset_ball (by dsimp [s₀]; linarith) hy)
        rw [hd_norm, mul_assoc, ← Real.rpow_add hd_pos,
          show β + α₀ = 1 + γ from by dsimp only [γ]; ring] at hinc
        have hD_diff_d :
            |(D_fn ⟨x, hx⟩ i - D_fn ⟨y, hy⟩ i) * d| ≤ (2 * C₁ + 1) * M * d ^ (1 + γ) := by
          rw [show (D_fn ⟨x, hx⟩ i - D_fn ⟨y, hy⟩ i) * d =
              ((g (x + d • e_i) - g x - (g (y + d • e_i) - g y)) -
                (g (x + d • e_i) - g x - D_fn ⟨x, hx⟩ i * d)) +
              (g (y + d • e_i) - g y - D_fn ⟨y, hy⟩ i * d) by ring]
          exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add hinc htx)) hty)).trans_eq (by ring)
        rw [abs_mul, abs_of_pos hd_pos, Real.rpow_add hd_pos, Real.rpow_one] at hD_diff_d
        exact (le_of_mul_le_mul_right (by linarith) hd_pos).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (Real.rpow_nonneg hd_pos.le _))
  let gradMap : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 (D_ext x)
  have hgradMap_bdd : ∀ x ∈ ball c (r + s₀),
      ‖gradMap x‖ ≤ Real.sqrt (Fintype.card ι) * K_grad * M := fun x hx ↦
    (norm_toLp_le_sqrt_mul (by positivity : 0 ≤ K_grad * M) (hD_bdd x hx)).trans_eq (by ring)
  have hgradMap_hold : ∀ x ∈ ball c (r + s₀), ∀ y ∈ ball c (r + s₀),
      ‖gradMap x - gradMap y‖ ≤ Real.sqrt (Fintype.card ι) * K_hold * M * ‖x - y‖ ^ γ :=
    fun x hx y hy ↦ by
    have hK_nn : 0 ≤ K_hold := le_trans (by positivity : 0 ≤ 2 * C₁ + 1) (le_max_right _ _)
    exact (norm_toLp_le_sqrt_mul (by positivity) (hD_hold x hx y hy)).trans_eq (by ring)
  have hgrad_cont : ContinuousOn gradMap (ball c (r + s₀)) := by
    rw [Metric.continuousOn_iff]; intro x hx ε hε
    set A := Real.sqrt (Fintype.card ι) * K_hold * M + 1
    refine ⟨(ε / A) ^ (1 / γ), Real.rpow_pos_of_pos (by positivity) _, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    have h2 : ‖y - x‖ ^ γ < ε / A :=
      (Real.rpow_lt_rpow (norm_nonneg _) hxy hγ₀).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ₀.ne', Real.rpow_one])
    calc ‖gradMap y - gradMap x‖ ≤ Real.sqrt (Fintype.card ι) * K_hold * M * ‖y - x‖ ^ γ :=
          hgradMap_hold y hy x hx
      _ ≤ A * ‖y - x‖ ^ γ := by dsimp [A]; gcongr; linarith
      _ < A * (ε / A) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hg_fderiv : ∀ x ∈ ball c (r + s₀),
      HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradMap x)) x := by
    intro x hx; rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    set K_lin := Real.sqrt (Fintype.card ι) * (Real.sqrt (Fintype.card ι) * K_hold * M) + 1
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
      (lt_min hδ₁ (lt_min hs₀ (Real.rpow_pos_of_pos (by positivity) _ :
        0 < (ε / K_lin) ^ (1 / γ))))] with h hh
    rw [mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
    set n := Fintype.card ι; let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let p : Fin (n + 1) → EuclideanSpace ℝ ι := fun k ↦
      x + WithLp.toLp 2 (fun i : ι ↦ if (Fintype.equivFin ι i).1 < k.1 then h i else 0)
    have hshift_norm : ∀ (k : Fin n) (t : ℝ), |t| ≤ |h (e k)| →
        ‖p k.castSucc + t • EuclideanSpace.single (e k) 1 - x‖ ≤ ‖h‖ := fun k t ht_le ↦ by
      have hdiff : p k.castSucc + t • EuclideanSpace.single (e k) 1 - x =
          WithLp.toLp 2 (fun i : ι ↦
            if i = e k then t
            else if (Fintype.equivFin ι i).1 < k.1 then h i else 0) := by
        ext i; dsimp [p]; rw [add_assoc, add_sub_cancel_left]
        change (if (Fintype.equivFin ι i).1 < k.1 then h i else 0) +
          (t • EuclideanSpace.single (e k) (1 : ℝ)).ofLp i = _
        by_cases hik : i = e k
        · subst hik
          have hlt : ¬ (Fintype.equivFin ι (e k)).1 < k.1 := by simp [e]
          simp [hlt, EuclideanSpace.single]
        · simp [hik, EuclideanSpace.single]
      rw [hdiff]; refine PiLp.norm_mono fun i ↦ ?_
      change ‖(if i = e k then t else if (Fintype.equivFin ι i).1 < k.1 then h i else 0 : ℝ)‖ ≤
        ‖h i‖
      by_cases hik : i = e k
      · subst hik; simp [Real.norm_eq_abs, ht_le]
      · simp only [hik, ↓reduceIte]; split_ifs <;> simp
    have hseg_mem : ∀ k : Fin n, ∀ t : ℝ, |t| ≤ |h (e k)| →
        p k.castSucc + t • EuclideanSpace.single (e k) 1 ∈ ball c (r + s₀) := fun k t ht_le ↦
      hball_sub (by
        rw [mem_ball, dist_eq_norm]
        exact (hshift_norm k t ht_le).trans_lt (hh.trans_le (min_le_left _ _)))
    have hp_step : ∀ k : Fin n,
        p k.succ = p k.castSucc + (h (e k)) • EuclideanSpace.single (e k) 1 := fun k ↦ by
      ext i; dsimp [p]; rw [add_assoc]; congr 1
      change (if (Fintype.equivFin ι i).1 < k.1 + 1 then h i else 0) =
        (if (Fintype.equivFin ι i).1 < k.1 then h i else 0) +
          h (e k) * (EuclideanSpace.single (e k) (1 : ℝ)).ofLp i
      by_cases hik : i = e k
      · subst hik; simp [e, EuclideanSpace.single]
      · have hne_idx : (Fintype.equivFin ι i).1 ≠ k.1 := fun hq ↦ hik <| by
          have : Fintype.equivFin ι i = k := Fin.ext hq; simpa [e] using congrArg e this
        have hlt_iff : (Fintype.equivFin ι i).1 < k.1 + 1 ↔ (Fintype.equivFin ι i).1 < k.1 := by
          omega
        simp [hlt_iff, EuclideanSpace.single, Ne.symm hik]
    have hp0 : p 0 = x := by ext i; simp [p]
    have hpn : p (Fin.last n) = x + h := by
      ext i; dsimp [p]; congr 1
      have hlt : (Fintype.equivFin ι i).1 < n := (Fintype.equivFin ι i).isLt
      change (if (Fintype.equivFin ι i).1 < n then h i else 0) = h i
      simp only [hlt, ↓reduceIte]
    have htel : g (x + h) - g x - ⟪gradMap x, h⟫_ℝ =
        ∑ k : Fin n, (g (p k.succ) - g (p k.castSucc) - D_ext x (e k) * h (e k)) := by
      have hinner_eq : ⟪gradMap x, h⟫_ℝ = ∑ k : Fin n, D_ext x (e k) * h (e k) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [gradMap, mul_comm]
      have hsum_gp : ∑ k : Fin n, (g (p k.succ) - g (p k.castSucc)) =
          g (p (Fin.last n)) - g (p 0) := by
        have h1 := Fin.sum_univ_castSucc_sub_succ (fun k : Fin (n + 1) ↦ g (p k))
        have h2 : ∑ k : Fin n, (g (p k.succ) - g (p k.castSucc)) =
            -(∑ k : Fin n, (g (p k.castSucc) - g (p k.succ))) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h2, h1]; ring
      rw [hinner_eq, Finset.sum_sub_distrib, hsum_gp, hp0, hpn]
    have hstep_bd : ∀ k : Fin n,
        |g (p k.succ) - g (p k.castSucc) - D_ext x (e k) * h (e k)| ≤
          (Real.sqrt n * K_hold * M * ‖h‖ ^ γ) * |h (e k)| := fun k ↦ by
      set s_k := h (e k); set e_k := EuclideanSpace.single (e k) (1 : ℝ); set q_k := p k.castSucc
      have ht_abs : ∀ t ∈ Icc (min (0 : ℝ) s_k) (max (0 : ℝ) s_k), |t| ≤ |s_k| := fun t ht ↦ by
        rcases le_total 0 s_k with hs0 | hs0
        · rw [min_eq_left hs0, max_eq_right hs0] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg hs0]; exact ht.2
        · rw [min_eq_right hs0, max_eq_left hs0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
      have h1d_deriv : ∀ t ∈ Icc (min (0 : ℝ) s_k) (max (0 : ℝ) s_k),
          HasDerivWithinAt (fun u : ℝ ↦ g (q_k + u • e_k))
            (D_ext (q_k + t • e_k) (e k)) (Icc (min (0 : ℝ) s_k) (max (0 : ℝ) s_k)) t :=
        fun t ht ↦ by
        have hmem_t := hseg_mem k t (ht_abs t ht)
        have hsub_t : HasDerivAt (fun x : ℝ ↦ x - t) 1 t := (hasDerivAt_id t).sub_const t
        have hd := hD_deriv ⟨q_k + t • e_k, hmem_t⟩ (e k)
        have hcomp : HasDerivAt (fun x : ℝ ↦ g (q_k + t • e_k + (x - t) • e_k))
            (D_fn ⟨q_k + t • e_k, hmem_t⟩ (e k) * 1) t :=
          HasDerivAt.comp_of_eq (x := t) (h₂ := fun u : ℝ ↦ g (q_k + t • e_k + u • e_k))
            (h := fun x : ℝ ↦ x - t) hd hsub_t (sub_self t).symm
        rw [show (fun x : ℝ ↦ g (q_k + t • e_k + (x - t) • e_k)) =
            fun u : ℝ ↦ g (q_k + u • e_k) from funext fun u ↦ by
              rw [add_assoc, ← add_smul, add_sub_cancel],
          mul_one] at hcomp
        change HasDerivWithinAt (fun u ↦ g (q_k + u • e_k))
          (if hz : q_k + t • e_k ∈ ball c (r + s₀) then D_fn ⟨q_k + t • e_k, hz⟩ (e k) else 0)
          (Icc (min 0 s_k) (max 0 s_k)) t
        rw [dite_eq_left hmem_t]
        exact hcomp.hasDerivWithinAt
      have h1d_bd : ∀ t ∈ Icc (min (0 : ℝ) s_k) (max (0 : ℝ) s_k),
          ‖D_ext (q_k + t • e_k) (e k) - D_ext x (e k)‖ ≤ Real.sqrt n * K_hold * M * ‖h‖ ^ γ :=
        fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have hpow_le := Real.rpow_le_rpow (norm_nonneg _) (hshift_norm k t (ht_abs t ht)) hγ₀.le
        have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨e k⟩))
        have hKM_nonneg : 0 ≤ K_hold * M :=
          mul_nonneg (le_trans (by positivity : (0 : ℝ) ≤ 2 * C₁ + 1) (le_max_right _ _)) hM
        calc |D_ext (q_k + t • e_k) (e k) - D_ext x (e k)|
            ≤ K_hold * M * ‖(q_k + t • e_k) - x‖ ^ γ :=
              hD_hold _ (hseg_mem k t (ht_abs t ht)) x hx (e k)
          _ ≤ K_hold * M * ‖h‖ ^ γ := mul_le_mul_of_nonneg_left hpow_le hKM_nonneg
          _ = 1 * (K_hold * M * ‖h‖ ^ γ) := (one_mul _).symm
          _ ≤ Real.sqrt n * (K_hold * M * ‖h‖ ^ γ) :=
              mul_le_mul_of_nonneg_right hsqrt_ge1
                (mul_nonneg hKM_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
          _ = Real.sqrt n * K_hold * M * ‖h‖ ^ γ := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le'
        h1d_deriv h1d_bd (convex_Icc _ _)
        (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
        (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
      rw [hp_step k]
      simpa only [q_k, e_k, s_k, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, smul_eq_mul,
        mul_comm s_k] using hmvt
    rw [htel]
    calc |∑ k : Fin n, (g (p k.succ) - g (p k.castSucc) - D_ext x (e k) * h (e k))|
        ≤ ∑ k : Fin n, |g (p k.succ) - g (p k.castSucc) - D_ext x (e k) * h (e k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (Real.sqrt n * K_hold * M * ‖h‖ ^ γ) * |h (e k)| :=
          Finset.sum_le_sum fun k _ ↦ hstep_bd k
      _ = (Real.sqrt n * K_hold * M * ‖h‖ ^ γ) * ∑ k : Fin n, |h (e k)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.sqrt n * K_hold * M * ‖h‖ ^ γ) * (Real.sqrt n * ‖h‖) := by
          gcongr; rw [e.sum_comp (fun i ↦ |h i|)]
          simpa only [Real.norm_eq_abs] using PiLp.sum_norm_le_sqrt_card_mul_norm h
      _ = (Real.sqrt n * (Real.sqrt n * K_hold * M)) * ‖h‖ ^ γ * ‖h‖ := by ring
      _ ≤ K_lin * ‖h‖ ^ γ * ‖h‖ := by dsimp [K_lin, n]; gcongr; linarith
      _ ≤ (K_lin * (ε / K_lin)) * ‖h‖ := by
          gcongr
          exact ((Real.rpow_lt_rpow (norm_nonneg _)
            (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hγ₀).trans_eq
            (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ₀.ne',
              Real.rpow_one])).le
      _ = ε * ‖h‖ := by rw [mul_div_cancel₀ _ (by positivity)]
  have hbr : ball c r ⊆ ball c (r + s₀) := ball_subset_ball (by linarith)
  have hcontDiff : ContDiffOn ℝ 1 g (ball c r) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hg_fderiv x (hbr hx)).differentiableAt.differentiableWithinAt,
      fun h0 ↦ absurd h0 (by simp),
      contDiffOn_zero.mpr (((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ ι)).continuous.comp_continuousOn (hgrad_cont.mono hbr)).congr
        fun x hx ↦ (hg_fderiv x (hbr hx)).fderiv)⟩
  refine ⟨hcontDiff, fun x hx ↦ (hg_fderiv x (hbr hx)).differentiableAt,
    fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [show gradient g x = gradMap x from by
      rw [gradient, (hg_fderiv x (hbr hx)).fderiv, LinearIsometryEquiv.symm_apply_apply]]
    have hC_le : Real.sqrt (Fintype.card ι) * K_grad ≤ C := by
      dsimp [C]; nlinarith [Real.sqrt_nonneg (Fintype.card ι), le_max_left K_grad K_hold]
    exact (hgradMap_bdd x (hbr hx)).trans (mul_le_mul_of_nonneg_right hC_le hM)
  · rw [show gradient g x = gradMap x from by
        rw [gradient, (hg_fderiv x (hbr hx)).fderiv, LinearIsometryEquiv.symm_apply_apply],
      show gradient g y = gradMap y from by
        rw [gradient, (hg_fderiv y (hbr hy)).fderiv, LinearIsometryEquiv.symm_apply_apply]]
    have hC_le : Real.sqrt (Fintype.card ι) * K_hold ≤ C := by
      dsimp [C]; nlinarith [Real.sqrt_nonneg (Fintype.card ι), le_max_right K_grad K_hold]
    dsimp [γ] at hgradMap_hold
    exact (hgradMap_hold x (hbr hx) y (hbr hy)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hM)
        (Real.rpow_nonneg (norm_nonneg _) _))

end IncrementCalculus

end FullyNonlinearElliptic
