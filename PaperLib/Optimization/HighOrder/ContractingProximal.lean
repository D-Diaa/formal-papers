/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.CubicPotential

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Contracting Proximal Subproblems, Logarithmic Inner Bounds, and O(1/K³) Acceleration

Reusable Hilbert-space convergence theory for the third-order / cubic-Bregman contracting
proximal framework (`Doikov–Nesterov 2020`, accelerated second-order trust-region methods),
built on `PaperLib.Optimization.HighOrder.CubicPotential`:

- **Logarithmic inner iteration bounds (`Optimization.inner_linear_log_bound`,
  `Optimization.inner_linear_log_bound_of_uniformlyConvexCubic`)**: explicit complexity of any
  two-regime subroutine (`F`-steps reducing function gap geometrically in `q` while allowing
  gradient blowup `≤ rF`, alternating with `G`-steps contracting gradients by `rG < 1`).
- **Contracting weights (`Optimization.contractingStep`, `Optimization.contractingA`)**: exact
  closed form `A_k = k (k + 1) (2 k + 1) / (54 M)`, lower bound `k³ / (27 M) ≤ A_k`, and key
  contraction ratio `(a_{k+1}³ / A_{k+1}²) * M ≤ 1`.
- **Contracted proximal subproblems (`Optimization.contractingProxObj`,
  `Optimization.contractingProxGrad`)**: unconditional `HasLipschitzHessian 3` (without assuming
  third-order differentiability), unconditional `IsUniformlyConvexCubic (1 / 2)` for convex
  objectives, one-step Bregman Lyapunov bound, full `O(1 / K³)` outer convergence rate under
  inexact inner gradient stopping `‖∇ h_{k+1}(v_{k+1})‖ ≤ δ`, and uniform outer iterate distance
  bounds.
- **Witness**: concrete quadratic check `Optimization.contractingProx_quadratic_witness`.

## Main declarations

- `Optimization.inner_linear_log_bound`,
  `Optimization.inner_linear_log_bound_of_uniformlyConvexCubic`.
- `Optimization.contractingStep`, `Optimization.contractingStep_def`,
  `Optimization.contractingStep_pos`, `Optimization.contractingA`,
  `Optimization.contractingA_zero`, `Optimization.contractingA_succ`,
  `Optimization.contractingA_eq`, `Optimization.contractingA_pos`,
  `Optimization.contractingA_nonneg`,
  `Optimization.contractingStep_le_contractingA_succ`,
  `Optimization.contractingA_ge_cube_div`,
  `Optimization.contractingStep_cube_div_contractingA_sq_le`.
- `Optimization.contractingProxObj`, `Optimization.contractingProxObj_def`,
  `Optimization.contractingProxGrad`, `Optimization.contractingProxGrad_def`,
  `Optimization.hasGradientAt_contractingProxObj`, `Optimization.gradient_contractingProxObj`,
  `Optimization.hessianOperator_contractingProxObj`,
  `Optimization.hasLipschitzHessian_contractingProxObj`,
  `Optimization.isUniformlyConvexCubic_contractingProxObj`,
  `Optimization.contractingProx_lyapunov_step`,
  `Optimization.bregmanDivergence_cubicNormPot_center`,
  `Optimization.contractingProx_convergence`,
  `Optimization.contractingProx_iterate_bound`.
- Witness: `Optimization.contractingProx_quadratic_witness`.
-/

@[expose] public section

open Filter Set PaperLib.Optimization TauCeti
open PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Optimization

private lemma young_dual_three_halves {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    3 * r ^ 2 * t ≤ 2 * r ^ 3 + t ^ 3 := by
  have hprod : 0 ≤ (r - t) ^ 2 * (2 * r + t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-! ### Abstract and Uniformly-Convex Logarithmic Inner Iteration Bounds -/

section InnerRate

/-- Abstract logarithmic iteration-count bound for any sequence with two alternating step regimes:
`F`-steps shrink a gap `Δ` by `1 - q` (`0 < q ≤ 1`) while growing `‖g‖` by at most `rF`
(`1 ≤ rF`), and `G`-steps keep `Δ` nonincreasing while shrinking `‖g‖` by `rG ∈ (0, 1)`. Any prefix
`m` with `δ ≤ ‖g k‖` for all `k ≤ m` and `Δ k ≥ Δmin > 0` whenever `δ ≤ ‖g k‖` satisfies the
explicit logarithmic upper bound on `m = |F| + |G|`. -/
theorem inner_linear_log_bound {q rF rG Δmin : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hrF : 1 ≤ rF) (hrG0 : 0 < rG) (hrG1 : rG < 1) (hΔmin : 0 < Δmin)
    {Δ gnorm : ℕ → ℝ} {isF : ℕ → Bool}
    (hF_Δ : ∀ k : ℕ, isF k = true → Δ (k + 1) ≤ (1 - q) * Δ k)
    (hG_Δ : ∀ k : ℕ, isF k = false → Δ (k + 1) ≤ Δ k)
    (hF_g : ∀ k : ℕ, isF k = true → gnorm (k + 1) ≤ rF * gnorm k)
    (hG_g : ∀ k : ℕ, isF k = false → gnorm (k + 1) ≤ rG * gnorm k)
    {δ : ℝ} (hδ : 0 < δ) (hΔ_gap : ∀ k : ℕ, δ ≤ gnorm k → Δmin ≤ Δ k)
    {m : ℕ} (hm : ∀ k ≤ m, δ ≤ gnorm k) :
    (m : ℝ) ≤ (1 + Real.log rF / Real.log rG⁻¹) *
        (max 0 (Real.log (Δ 0 / Δmin)) / q + 1) +
      max 0 (Real.log (gnorm 0 / δ)) / Real.log rG⁻¹ := by
  let countF : ℕ → ℕ := fun n ↦ ((Finset.range n).filter fun k ↦ isF k = true).card
  let countG : ℕ → ℕ := fun n ↦ ((Finset.range n).filter fun k ↦ isF k = false).card
  have hsum_fg : ∀ n : ℕ, countF n + countG n = n := fun n ↦ by
    have heq : {k ∈ Finset.range n | isF k = false} =
        {k ∈ Finset.range n | ¬ isF k = true} := by
      ext k
      simp only [Finset.mem_filter, Bool.not_eq_true]
    rw [show countF n = {k ∈ Finset.range n | isF k = true}.card from rfl,
      show countG n = {k ∈ Finset.range n | isF k = false}.card from rfl, heq]
    rw [(Finset.range n).card_filter_add_card_filter_not (fun k ↦ isF k = true),
      Finset.card_range]
  have hΔ_pow : ∀ n : ℕ, Δ n ≤ (1 - q) ^ countF n * Δ 0 := by
    intro n
    induction n with
    | zero => simp [countF]
    | succ n ih =>
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      cases hbool : isF n
      · have hcF : countF (n + 1) = countF n := by
          dsimp [countF]
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hbool]
        rw [hcF]
        exact (hG_Δ n hbool).trans ih
      · have hcF : countF (n + 1) = countF n + 1 := by
          dsimp [countF]
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hbool]
        rw [hcF, pow_succ', mul_assoc]
        exact (hF_Δ n hbool).trans (mul_le_mul_of_nonneg_left ih h1q)
  have hg_pow : ∀ n : ℕ, gnorm n ≤ rF ^ countF n * rG ^ countG n * gnorm 0 := by
    intro n
    induction n with
    | zero => simp [countF, countG]
    | succ n ih =>
      cases hbool : isF n
      · have hcF : countF (n + 1) = countF n := by
          dsimp [countF]
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hbool]
        have hcG : countG (n + 1) = countG n + 1 := by
          dsimp [countG]
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hbool]
        rw [hcF, hcG]
        calc gnorm (n + 1) ≤ rG * gnorm n := hG_g n hbool
          _ ≤ rG * (rF ^ countF n * rG ^ countG n * gnorm 0) :=
              mul_le_mul_of_nonneg_left ih hrG0.le
          _ = rF ^ countF n * rG ^ (countG n + 1) * gnorm 0 := by rw [pow_succ']; ring
      · have hcF : countF (n + 1) = countF n + 1 := by
          dsimp [countF]
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hbool]
        have hcG : countG (n + 1) = countG n := by
          dsimp [countG]
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hbool]
        rw [hcF, hcG]
        calc gnorm (n + 1) ≤ rF * gnorm n := hF_g n hbool
          _ ≤ rF * (rF ^ countF n * rG ^ countG n * gnorm 0) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = rF ^ (countF n + 1) * rG ^ countG n * gnorm 0 := by rw [pow_succ']; ring
  have hlogG_pos : 0 < Real.log rG⁻¹ := Real.log_pos ((one_lt_inv₀ hrG0).mpr hrG1)
  have hF_bound : (countF m : ℝ) ≤ max 0 (Real.log (Δ 0 / Δmin)) / q + 1 := by
    by_cases h1q : q = 1
    · by_cases hF0 : countF m = 0
      · rw [hF0, Nat.cast_zero]; positivity
      · have hΔm0 : Δ m ≤ 0 := by
          have := hΔ_pow m
          rw [h1q, sub_self, zero_pow hF0, zero_mul] at this
          exact this
        have hcontr := hΔ_gap m (hm m le_rfl)
        linarith
    · have hq_lt : q < 1 := lt_of_le_of_ne hq1 h1q
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
      have hΔm_ge : Δmin ≤ Δ m := hΔ_gap m (hm m le_rfl)
      have hΔ0_pos : 0 < Δ 0 := by
        have := hΔm_ge.trans (hΔ_pow m)
        by_contra h0
        push Not at h0
        have hnp : (1 - q) ^ countF m * Δ 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1q_pos.le _) h0
        linarith
      have hpow_le : Δmin / Δ 0 ≤ (1 - q) ^ countF m := by
        rw [div_le_iff₀ hΔ0_pos]
        exact hΔm_ge.trans (hΔ_pow m)
      have hlog := Real.log_le_log (div_pos hΔmin hΔ0_pos) hpow_le
      rw [Real.log_pow, Real.log_div hΔmin.ne' hΔ0_pos.ne'] at hlog
      have hlog_div : Real.log (Δ 0 / Δmin) = Real.log (Δ 0) - Real.log Δmin :=
        Real.log_div hΔ0_pos.ne' hΔmin.ne'
      have hlog_1q : Real.log (1 - q) ≤ -q := by
        have hle := Real.log_le_sub_one_of_pos h1q_pos
        linarith
      have hmul_neg : (countF m : ℝ) * q ≤ Real.log (Δ 0 / Δmin) := by
        have h1 : (countF m : ℝ) * Real.log (1 - q) ≤ (countF m : ℝ) * (-q) :=
          mul_le_mul_of_nonneg_left hlog_1q (Nat.cast_nonneg _)
        linarith
      have hdiv : (countF m : ℝ) ≤ Real.log (Δ 0 / Δmin) / q := (le_div_iff₀ hq0).mpr hmul_neg
      exact hdiv.trans (le_add_of_le_of_nonneg
        (div_le_div_of_nonneg_right (le_max_right _ _) hq0.le) zero_le_one)
  have hg0_pos : 0 < gnorm 0 := hδ.trans_le (hm 0 (Nat.zero_le m))
  have hrF_pos : 0 < rF := lt_of_lt_of_le zero_lt_one hrF
  have hG_bound : (countG m : ℝ) ≤
      (max 0 (Real.log (gnorm 0 / δ)) + (countF m : ℝ) * Real.log rF) / Real.log rG⁻¹ := by
    have hgm : δ ≤ gnorm m := hm m le_rfl
    have hpow := hg_pow m
    have hden_pos : 0 < rF ^ countF m * gnorm 0 := by positivity
    have hrat : δ / (rF ^ countF m * gnorm 0) ≤ rG ^ countG m := by
      rw [div_le_iff₀ hden_pos]
      calc δ ≤ gnorm m := hgm
        _ ≤ rF ^ countF m * rG ^ countG m * gnorm 0 := hpow
        _ = rG ^ countG m * (rF ^ countF m * gnorm 0) := by ring
    have hlog := Real.log_le_log (div_pos hδ hden_pos) hrat
    have hrG_neg : Real.log rG = -Real.log rG⁻¹ := by rw [Real.log_inv, neg_neg]
    rw [Real.log_pow, hrG_neg, Real.log_div hδ.ne' hden_pos.ne',
      Real.log_mul (pow_pos hrF_pos _).ne' hg0_pos.ne', Real.log_pow] at hlog
    have hlog_div : Real.log (gnorm 0 / δ) = Real.log (gnorm 0) - Real.log δ :=
      Real.log_div hg0_pos.ne' hδ.ne'
    have hlog_mul : (countG m : ℝ) * Real.log rG⁻¹ ≤
        Real.log (gnorm 0 / δ) + (countF m : ℝ) * Real.log rF := by linarith
    have hlog_max : Real.log (gnorm 0 / δ) + (countF m : ℝ) * Real.log rF ≤
        max 0 (Real.log (gnorm 0 / δ)) + (countF m : ℝ) * Real.log rF :=
      add_le_add (le_max_right (0 : ℝ) (Real.log (gnorm 0 / δ))) le_rfl
    exact (le_div_iff₀ hlogG_pos).mpr (hlog_mul.trans hlog_max)
  have hm_eq : (m : ℝ) = (countF m : ℝ) + (countG m : ℝ) := by exact_mod_cast (hsum_fg m).symm
  have hrF_log_nn : 0 ≤ Real.log rF / Real.log rG⁻¹ :=
    div_nonneg (Real.log_nonneg hrF) hlogG_pos.le
  calc (m : ℝ) = (countF m : ℝ) + (countG m : ℝ) := hm_eq
    _ ≤ (countF m : ℝ) +
        (max 0 (Real.log (gnorm 0 / δ)) + (countF m : ℝ) * Real.log rF) / Real.log rG⁻¹ :=
      add_le_add le_rfl hG_bound
    _ = (1 + Real.log rF / Real.log rG⁻¹) * (countF m : ℝ) +
        max 0 (Real.log (gnorm 0 / δ)) / Real.log rG⁻¹ := by ring
    _ ≤ (1 + Real.log rF / Real.log rG⁻¹) * (max 0 (Real.log (Δ 0 / Δmin)) / q + 1) +
        max 0 (Real.log (gnorm 0 / δ)) / Real.log rG⁻¹ := by
      gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Logarithmic inner iteration-count bound specialized to any monotone sequence optimizing
an objective `h : E → ℝ` with `PaperLib.Optimization.HasLipschitzHessian L h` (`0 < L`) and
`IsUniformlyConvexCubic σ h` (`0 < σ`), alternating `F`-steps (`Δ` decrease by
`-c * ‖∇ h (z k)‖^{3/2}` and `‖∇ h‖` growth by `≤ rF`) and `G`-steps (`‖∇ h‖` contraction
by `≤ rG < 1`). Expresses the initial gap bound cleanly without exposing `sInf`. -/
theorem inner_linear_log_bound_of_uniformlyConvexCubic {L σ c rF rG : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hc : 0 < c) (hrF : 1 ≤ rF) (hrG0 : 0 < rG) (hrG1 : rG < 1)
    {h : E → ℝ} (hLip : PaperLib.Optimization.HasLipschitzHessian L h)
    (huc : IsUniformlyConvexCubic σ h)
    {z : ℕ → E} {isF : ℕ → Bool}
    (hmono : ∀ k : ℕ, h (z (k + 1)) ≤ h (z k))
    (hF_dec : ∀ k : ℕ, isF k = true →
      h (z (k + 1)) ≤ h (z k) - c * (‖∇ h (z k)‖ * Real.sqrt ‖∇ h (z k)‖))
    (hF_g : ∀ k : ℕ, isF k = true → ‖∇ h (z (k + 1))‖ ≤ rF * ‖∇ h (z k)‖)
    (hG_g : ∀ k : ℕ, isF k = false → ‖∇ h (z (k + 1))‖ ≤ rG * ‖∇ h (z k)‖)
    {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : ∀ k ≤ m, δ ≤ ‖∇ h (z k)‖) :
    let R₀ : ℝ := Real.sqrt (3 * ‖∇ h (z 0)‖ / σ)
    let L₁ : ℝ := ‖TauCeti.hessianOperator h (z 0)‖ + L * R₀
    let G₀ : ℝ := ‖∇ h (z 0)‖ + ‖TauCeti.hessianOperator h (z 0)‖ * R₀ + (L / 2) * R₀ ^ 2
    let Δmin : ℝ := (7 / 12 : ℝ) * δ ^ 2 / (2 * L₁ + Real.sqrt (L * G₀))
    let q : ℝ := min 1 (3 * c * Real.sqrt σ / 2)
    (m : ℝ) ≤ (1 + Real.log rF / Real.log rG⁻¹) *
        (max 0 (Real.log ((2 / (3 * Real.sqrt σ)) *
          (‖∇ h (z 0)‖ * Real.sqrt ‖∇ h (z 0)‖) / Δmin)) / q + 1) +
      max 0 (Real.log (‖∇ h (z 0)‖ / δ)) / Real.log rG⁻¹ := by
  intro R₀ L₁ G₀ Δmin q
  set hLow : ℝ := sInf (Set.range h)
  have hbdd : BddBelow (Set.range h) := huc.bddBelow hσ
  have hLow_le : ∀ y : E, hLow ≤ h y := fun y ↦ csInf_le hbdd ⟨y, rfl⟩
  let Δ : ℕ → ℝ := fun k ↦ h (z k) - hLow
  have hq0 : 0 < q := lt_min zero_lt_one (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hR₀ : 0 ≤ R₀ := Real.sqrt_nonneg _
  have hL₁ : 0 ≤ L₁ := by positivity
  have hg0_pos : 0 < ‖∇ h (z 0)‖ := hδ.trans_le (hm 0 (Nat.zero_le m))
  have hG₀_pos : 0 < G₀ := by
    dsimp [G₀]
    have h1 : 0 ≤ ‖TauCeti.hessianOperator h (z 0)‖ * R₀ :=
      mul_nonneg (norm_nonneg _) hR₀
    have h2 : 0 ≤ (L / 2) * R₀ ^ 2 := by positivity
    linarith
  have hden_pos : 0 < 2 * L₁ + Real.sqrt (L * G₀) := by
    have hsq_pos : 0 < Real.sqrt (L * G₀) := Real.sqrt_pos.mpr (mul_pos hL hG₀_pos)
    linarith
  have hΔmin_pos : 0 < Δmin := by positivity
  have hF_Δ : ∀ k : ℕ, isF k = true → Δ (k + 1) ≤ (1 - q) * Δ k := by
    intro k hk
    have hdec := hF_dec k hk
    have hdom := huc.sub_inf_le_cubic_grad hσ (z k)
    change Δ k ≤ (2 / (3 * Real.sqrt σ)) * (‖∇ h (z k)‖ * Real.sqrt ‖∇ h (z k)‖) at hdom
    have hΔk_nn : 0 ≤ Δ k := sub_nonneg.mpr (hLow_le (z k))
    have hpow : (3 * c * Real.sqrt σ / 2) * Δ k ≤
        c * (‖∇ h (z k)‖ * Real.sqrt ‖∇ h (z k)‖) := by
      have hsr : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
      calc (3 * c * Real.sqrt σ / 2) * Δ k
          ≤ (3 * c * Real.sqrt σ / 2) *
              ((2 / (3 * Real.sqrt σ)) * (‖∇ h (z k)‖ * Real.sqrt ‖∇ h (z k)‖)) :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = c * (‖∇ h (z k)‖ * Real.sqrt ‖∇ h (z k)‖) := by field_simp [hsr]
    have hq_le : q ≤ 3 * c * Real.sqrt σ / 2 := min_le_right _ _
    have hqΔ : q * Δ k ≤ c * (‖∇ h (z k)‖ * Real.sqrt ‖∇ h (z k)‖) :=
      (mul_le_mul_of_nonneg_right hq_le hΔk_nn).trans hpow
    dsimp [Δ] at *
    linarith
  have hG_Δ : ∀ k : ℕ, isF k = false → Δ (k + 1) ≤ Δ k := fun k _ ↦ by
    dsimp [Δ]; linarith [hmono k]
  have hmono_k : ∀ k : ℕ, h (z k) ≤ h (z 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hmono k).trans ih
  have hΔ_gap : ∀ k : ℕ, δ ≤ ‖∇ h (z k)‖ → Δmin ≤ Δ k := fun k hk ↦
    sublevel_grad_lower_gap hLip hL huc hσ hLow_le (hmono_k k) hδ hk
  have hbase := inner_linear_log_bound hq0 hq1 hrF hrG0 hrG1 hΔmin_pos hF_Δ hG_Δ hF_g hG_g hδ
    hΔ_gap hm
  have hΔ0_pos : 0 < Δ 0 := hΔmin_pos.trans_le (hΔ_gap 0 (hm 0 (Nat.zero_le m)))
  have hΔ0_le : Δ 0 ≤ (2 / (3 * Real.sqrt σ)) * (‖∇ h (z 0)‖ * Real.sqrt ‖∇ h (z 0)‖) :=
    huc.sub_inf_le_cubic_grad hσ (z 0)
  have hlog_le : Real.log (Δ 0 / Δmin) ≤
      Real.log ((2 / (3 * Real.sqrt σ)) * (‖∇ h (z 0)‖ * Real.sqrt ‖∇ h (z 0)‖) / Δmin) :=
    Real.log_le_log (div_pos hΔ0_pos hΔmin_pos) (div_le_div_of_nonneg_right hΔ0_le hΔmin_pos.le)
  have hmax_le : max 0 (Real.log (Δ 0 / Δmin)) ≤
      max 0 (Real.log ((2 / (3 * Real.sqrt σ)) *
        (‖∇ h (z 0)‖ * Real.sqrt ‖∇ h (z 0)‖) / Δmin)) :=
    max_le_max_left 0 hlog_le
  have hpre_nn : 0 ≤ 1 + Real.log rF / Real.log rG⁻¹ := by
    have hlogG : 0 < Real.log rG⁻¹ := Real.log_pos ((one_lt_inv₀ hrG0).mpr hrG1)
    exact add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hrF) hlogG.le)
  exact hbase.trans (by gcongr)

end InnerRate

/-! ### Contracting-Proximal Weights, Subproblem Smoothness/Convexity, and O(1/K³) Rate -/

section ContractingProximal

/-- Step weight `a_{k+1} = (k + 1)² / (9 M)` for the third-order contracting proximal method. -/
noncomputable def contractingStep (M : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 / (9 * M)

lemma contractingStep_def (M : ℝ) (k : ℕ) :
    contractingStep M k = ((k : ℝ) + 1) ^ 2 / (9 * M) := rfl

lemma contractingStep_pos {M : ℝ} (hM : 0 < M) (k : ℕ) : 0 < contractingStep M k := by
  rw [contractingStep_def]; positivity

/-- Cumulative contracting proximal weight `A_k = ∑_{i=0}^{k-1} (i + 1)² / (9 M)`. -/
noncomputable def contractingA (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => contractingA M k + contractingStep M k

@[simp, grind =]
lemma contractingA_zero (M : ℝ) : contractingA M 0 = 0 := rfl

lemma contractingA_succ (M : ℝ) (k : ℕ) :
    contractingA M (k + 1) = contractingA M k + contractingStep M k := rfl

/-- Exact closed form `contractingA M k = k (k + 1) (2 k + 1) / (54 M)`. -/
theorem contractingA_eq (M : ℝ) (k : ℕ) :
    contractingA M k = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (54 * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [contractingA_succ, ih, contractingStep_def]
    push_cast
    ring

lemma contractingA_nonneg {M : ℝ} (hM : 0 ≤ M) (k : ℕ) : 0 ≤ contractingA M k := by
  rw [contractingA_eq]; positivity

lemma contractingA_pos {M : ℝ} (hM : 0 < M) (k : ℕ) : 0 < contractingA M (k + 1) := by
  rw [contractingA_eq]; positivity

lemma contractingStep_le_contractingA_succ {M : ℝ} (hM : 0 < M) (k : ℕ) :
    contractingStep M k ≤ contractingA M (k + 1) := by
  rw [contractingA_succ]
  linarith [contractingA_nonneg hM.le k]

/-- Cubic lower bound `k³ / (27 M) ≤ contractingA M k` for `0 < M`. -/
theorem contractingA_ge_cube_div {M : ℝ} (hM : 0 < M) (k : ℕ) :
    (k : ℝ) ^ 3 / (27 * M) ≤ contractingA M k := by
  rw [contractingA_eq]
  have hpoly : 2 * (k : ℝ) ^ 3 ≤ (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  calc (k : ℝ) ^ 3 / (27 * M) = (2 * (k : ℝ) ^ 3) / (54 * M) := by ring
    _ ≤ (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (54 * M) :=
        div_le_div_of_nonneg_right hpoly (by positivity)

/-- Key contraction inequality `(a_{k+1}³ / A_{k+1}²) * M ≤ 1` (`0 < M`), yielding a constant
Hessian Lipschitz bound `3` for all contracting proximal subproblems. -/
theorem contractingStep_cube_div_contractingA_sq_le {M : ℝ} (hM : 0 < M) (k : ℕ) :
    contractingStep M k ^ 3 / contractingA M (k + 1) ^ 2 * M ≤ 1 := by
  rw [contractingStep_def, contractingA_eq]
  set r : ℝ := (k : ℝ) + 1
  have hr : 0 < r := by positivity
  have hA_eq : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1) /
      (54 * M) = r * (r + 1) * (2 * r + 1) / (54 * M) := by
    push_cast; ring
  rw [hA_eq]
  have hden_pos : 0 < (r * (r + 1) * (2 * r + 1) / (54 * M)) ^ 2 := by positivity
  have hquad : 2 * r ^ 2 ≤ (r + 1) * (2 * r + 1) := by nlinarith
  have hsq : 4 * r ^ 4 ≤ (r + 1) ^ 2 * (2 * r + 1) ^ 2 := by
    have hrhs : 0 ≤ (r + 1) * (2 * r + 1) := by positivity
    calc 4 * r ^ 4 = (2 * r ^ 2) ^ 2 := by ring
      _ ≤ ((r + 1) * (2 * r + 1)) ^ 2 := (sq_le_sq₀ (by positivity) hrhs).mpr hquad
      _ = (r + 1) ^ 2 * (2 * r + 1) ^ 2 := by ring
  have hmul : 4 * r ^ 6 ≤ r ^ 2 * (r + 1) ^ 2 * (2 * r + 1) ^ 2 := by
    calc 4 * r ^ 6 = r ^ 2 * (4 * r ^ 4) := by ring
      _ ≤ r ^ 2 * ((r + 1) ^ 2 * (2 * r + 1) ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
      _ = r ^ 2 * (r + 1) ^ 2 * (2 * r + 1) ^ 2 := by ring
  have hratio : (r ^ 2 / (9 * M)) ^ 3 * M = (4 * r ^ 6) / (2916 * M ^ 2) := by
    field_simp [hM.ne']; ring
  have hden_eq : (r * (r + 1) * (2 * r + 1) / (54 * M)) ^ 2 =
      (r ^ 2 * (r + 1) ^ 2 * (2 * r + 1) ^ 2) / (2916 * M ^ 2) := by
    field_simp [hM.ne']; ring
  rw [div_mul_eq_mul_div, div_le_one hden_pos, hratio, hden_eq]
  exact div_le_div_of_nonneg_right hmul (by positivity)

section ProxSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Contracted proximal objective at outer iteration `k`:
`h_{k+1}(y) = A_{k+1} f((a_{k+1} y + A_k x_k) / A_{k+1}) + D_d(y, v_k)` with
`d = cubicNormPot x₀`. -/
noncomputable def contractingProxObj (M : ℝ) (f : E → ℝ) (x₀ xk vk : E) (k : ℕ) (y : E) : ℝ :=
  contractingA M (k + 1) *
      f ((contractingStep M k / contractingA M (k + 1)) • y +
        (contractingA M k / contractingA M (k + 1)) • xk) +
    bregmanDivergence (cubicNormPot x₀) y vk

omit [CompleteSpace E] in
lemma contractingProxObj_def (M : ℝ) (f : E → ℝ) (x₀ xk vk : E) (k : ℕ) (y : E) :
    contractingProxObj M f x₀ xk vk k y =
      contractingA M (k + 1) *
          f ((contractingStep M k / contractingA M (k + 1)) • y +
            (contractingA M k / contractingA M (k + 1)) • xk) +
        bregmanDivergence (cubicNormPot x₀) y vk := rfl

/-- Explicit gradient field of `contractingProxObj M f x₀ xk vk k`. -/
noncomputable def contractingProxGrad (M : ℝ) (f : E → ℝ) (x₀ xk vk : E) (k : ℕ) (y : E) : E :=
  contractingStep M k •
      ∇ f ((contractingStep M k / contractingA M (k + 1)) • y +
        (contractingA M k / contractingA M (k + 1)) • xk) +
    (∇ (cubicNormPot x₀) y - ∇ (cubicNormPot x₀) vk)

lemma contractingProxGrad_def (M : ℝ) (f : E → ℝ) (x₀ xk vk : E) (k : ℕ) (y : E) :
    contractingProxGrad M f x₀ xk vk k y =
      contractingStep M k •
          ∇ f ((contractingStep M k / contractingA M (k + 1)) • y +
            (contractingA M k / contractingA M (k + 1)) • xk) +
        (∇ (cubicNormPot x₀) y - ∇ (cubicNormPot x₀) vk) := rfl

private noncomputable def contractingAffineMap (M : ℝ) (xk : E) (k : ℕ) (y : E) : E :=
  (contractingStep M k / contractingA M (k + 1)) • y +
    (contractingA M k / contractingA M (k + 1)) • xk

omit [CompleteSpace E] in
private lemma hasFDerivAt_contractingAffineMap (M : ℝ) (xk : E) (k : ℕ) (y : E) :
    HasFDerivAt (contractingAffineMap M xk k)
      ((contractingStep M k / contractingA M (k + 1)) • ContinuousLinearMap.id ℝ E) y :=
  ((hasFDerivAt_id y).const_smul _).add_const _

/-- Global gradient relation for `contractingProxObj`. -/
theorem hasGradientAt_contractingProxObj {M : ℝ} (hM : 0 < M) {f : E → ℝ}
    (hf : Differentiable ℝ f) (x₀ xk vk : E) (k : ℕ) (y : E) :
    HasGradientAt (contractingProxObj M f x₀ xk vk k)
      (contractingProxGrad M f x₀ xk vk k y) y := by
  have hA : contractingA M (k + 1) ≠ 0 := (contractingA_pos hM k).ne'
  set u : E → E := contractingAffineMap M xk k
  have hf_grad : HasFDerivAt f (innerSL ℝ (∇ f (u y))) (u y) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf (u y)).hasGradientAt
  have hcomp_der : contractingA M (k + 1) •
      (innerSL ℝ (∇ f (u y))).comp
        ((contractingStep M k / contractingA M (k + 1)) • ContinuousLinearMap.id ℝ E) =
      innerSL ℝ (contractingStep M k • ∇ f (u y)) := by
    ext v
    change contractingA M (k + 1) *
        ⟪∇ f (u y), (contractingStep M k / contractingA M (k + 1)) • v⟫_ℝ =
      ⟪contractingStep M k • ∇ f (u y), v⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left]
    field_simp [hA]
  have hcomp : HasFDerivAt (fun z ↦ contractingA M (k + 1) * f (u z))
      (innerSL ℝ (contractingStep M k • ∇ f (u y))) y := by
    rw [← hcomp_der]
    exact (hf_grad.comp y (hasFDerivAt_contractingAffineMap M xk k y)).const_mul
      (contractingA M (k + 1))
  have hgv : HasGradientAt (cubicNormPot x₀) (∇ (cubicNormPot x₀) vk) vk := by
    rw [gradient_cubicNormPot]; exact hasGradientAt_cubicNormPot x₀ vk
  have hdv : HasFDerivAt (cubicNormPot x₀) (innerSL ℝ (∇ (cubicNormPot x₀) vk)) vk :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hgv
  have hbreg_eq : (fun z ↦ bregmanDivergence (cubicNormPot x₀) z vk) =
      fun z ↦ cubicNormPot x₀ z - cubicNormPot x₀ vk -
        innerSL ℝ (∇ (cubicNormPot x₀) vk) (z - vk) :=
    funext fun z ↦ hdv.bregmanDivergence_eq z
  have hgy : HasGradientAt (cubicNormPot x₀) (∇ (cubicNormPot x₀) y) y := by
    rw [gradient_cubicNormPot]; exact hasGradientAt_cubicNormPot x₀ y
  have hdy : HasFDerivAt (cubicNormPot x₀) (innerSL ℝ (∇ (cubicNormPot x₀) y)) y :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hgy
  have hbreg_fd : HasFDerivAt (fun z ↦ bregmanDivergence (cubicNormPot x₀) z vk)
      (innerSL ℝ (∇ (cubicNormPot x₀) y - ∇ (cubicNormPot x₀) vk)) y := by
    rw [hbreg_eq]
    have hsub : HasFDerivAt (fun z : E ↦ innerSL ℝ (∇ (cubicNormPot x₀) vk) (z - vk))
        (innerSL ℝ (∇ (cubicNormPot x₀) vk)) y := by
      have h1 : HasFDerivAt (fun z : E ↦ z - vk) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const vk
      have h2 := (innerSL ℝ (∇ (cubicNormPot x₀) vk)).hasFDerivAt.comp y h1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h2
    have hcomb := (hdy.sub_const (cubicNormPot x₀ vk)).sub hsub
    have hder : innerSL ℝ (∇ (cubicNormPot x₀) y) - innerSL ℝ (∇ (cubicNormPot x₀) vk) =
        innerSL ℝ (∇ (cubicNormPot x₀) y - ∇ (cubicNormPot x₀) vk) := by
      ext v
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    rwa [hder] at hcomb
  have hfun_eq : contractingProxObj M f x₀ xk vk k =
      fun z ↦ contractingA M (k + 1) * f (u z) + bregmanDivergence (cubicNormPot x₀) z vk := rfl
  have hgrad_eq : innerSL ℝ (contractingProxGrad M f x₀ xk vk k y) =
      innerSL ℝ (contractingStep M k • ∇ f (u y)) +
        innerSL ℝ (∇ (cubicNormPot x₀) y - ∇ (cubicNormPot x₀) vk) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, contractingProxGrad_def, u, contractingAffineMap,
      inner_add_left]
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  rw [hfun_eq, hgrad_eq]
  exact hcomp.add hbreg_fd

/-- Exact gradient formula `∇ (contractingProxObj ...) y = contractingProxGrad ... y`. -/
theorem gradient_contractingProxObj {M : ℝ} (hM : 0 < M) {f : E → ℝ}
    (hf : Differentiable ℝ f) (x₀ xk vk : E) (k : ℕ) (y : E) :
    ∇ (contractingProxObj M f x₀ xk vk k) y = contractingProxGrad M f x₀ xk vk k y :=
  (hasGradientAt_contractingProxObj hM hf x₀ xk vk k y).gradient

/-- Hessian operator of `contractingProxObj`. -/
theorem hessianOperator_contractingProxObj {M : ℝ} (hM : 0 < M) {f : E → ℝ}
    (hLip : PaperLib.Optimization.HasLipschitzHessian M f) (x₀ xk vk : E) (k : ℕ) (y : E) :
    TauCeti.hessianOperator (contractingProxObj M f x₀ xk vk k) y =
      (contractingStep M k ^ 2 / contractingA M (k + 1)) •
          TauCeti.hessianOperator f
            ((contractingStep M k / contractingA M (k + 1)) • y +
              (contractingA M k / contractingA M (k + 1)) • xk) +
        TauCeti.hessianOperator (cubicNormPot x₀) y := by
  have hfun : gradient (contractingProxObj M f x₀ xk vk k) =
      contractingProxGrad M f x₀ xk vk k :=
    funext (gradient_contractingProxObj hM hLip.differentiable x₀ xk vk k)
  have hder : contractingStep M k •
      (TauCeti.hessianOperator f (contractingAffineMap M xk k y)).comp
        ((contractingStep M k / contractingA M (k + 1)) • ContinuousLinearMap.id ℝ E) =
      (contractingStep M k ^ 2 / contractingA M (k + 1)) •
        TauCeti.hessianOperator f (contractingAffineMap M xk k y) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul]
    congr 1
    ring
  have hfgrad : HasFDerivAt (fun z ↦ contractingStep M k • ∇ f (contractingAffineMap M xk k z))
      ((contractingStep M k ^ 2 / contractingA M (k + 1)) •
        TauCeti.hessianOperator f (contractingAffineMap M xk k y)) y := by
    rw [← hder]
    have hgf := (hLip.differentiable_gradient (contractingAffineMap M xk k y)).hasFDerivAt
    rw [TauCeti.fderiv_gradient] at hgf
    exact (hgf.comp y (hasFDerivAt_contractingAffineMap M xk k y)).const_smul (contractingStep M k)
  have hdgrad : HasFDerivAt (fun z ↦ ∇ (cubicNormPot x₀) z - ∇ (cubicNormPot x₀) vk)
      (TauCeti.hessianOperator (cubicNormPot x₀) y) y := by
    simpa [TauCeti.fderiv_gradient] using
      (differentiable_gradient_cubicNormPot x₀ y).hasFDerivAt.sub_const
        (∇ (cubicNormPot x₀) vk)
  rw [← TauCeti.fderiv_gradient, hfun]
  exact (hfgrad.add hdgrad).fderiv

/-- Every contracted proximal subproblem unconditionally has `3`-Lipschitz Hessian (without any
third-order differentiability assumption), because `(a_{k+1}³ / A_{k+1}²) M ≤ 1` and
`cubicNormPot x₀` has `2`-Lipschitz Hessian. -/
theorem hasLipschitzHessian_contractingProxObj {M : ℝ} (hM : 0 < M) {f : E → ℝ}
    (hLip : PaperLib.Optimization.HasLipschitzHessian M f) (x₀ xk vk : E) (k : ℕ) :
    PaperLib.Optimization.HasLipschitzHessian 3 (contractingProxObj M f x₀ xk vk k) := by
  have hdiff : Differentiable ℝ (contractingProxObj M f x₀ xk vk k) := fun y ↦
    (hasGradientAt_contractingProxObj hM hLip.differentiable x₀ xk vk k y).differentiableAt
  have hgdiff : Differentiable ℝ (gradient (contractingProxObj M f x₀ xk vk k)) := fun y ↦ by
    rw [show gradient (contractingProxObj M f x₀ xk vk k) =
        contractingProxGrad M f x₀ xk vk k from
      funext (gradient_contractingProxObj hM hLip.differentiable x₀ xk vk k)]
    have h1 : DifferentiableAt ℝ
        (fun z ↦ contractingStep M k • ∇ f (contractingAffineMap M xk k z)) y :=
      (((hLip.differentiable_gradient _).hasFDerivAt.comp y
        (hasFDerivAt_contractingAffineMap M xk k y)).const_smul _).differentiableAt
    have h2 : DifferentiableAt ℝ (fun z ↦ ∇ (cubicNormPot x₀) z - ∇ (cubicNormPot x₀) vk) y :=
      (differentiable_gradient_cubicNormPot x₀ y).sub_const _
    exact h1.add h2
  refine ⟨by norm_num, hdiff, hgdiff, fun y z ↦ ?_⟩
  rw [hessianOperator_contractingProxObj hM hLip x₀ xk vk k y,
    hessianOperator_contractingProxObj hM hLip x₀ xk vk k z]
  set uy : E := contractingAffineMap M xk k y
  set uz : E := contractingAffineMap M xk k z
  change ‖((contractingStep M k ^ 2 / contractingA M (k + 1)) • TauCeti.hessianOperator f uy +
        TauCeti.hessianOperator (cubicNormPot x₀) y) -
      ((contractingStep M k ^ 2 / contractingA M (k + 1)) • TauCeti.hessianOperator f uz +
        TauCeti.hessianOperator (cubicNormPot x₀) z)‖ ≤ 3 * ‖y - z‖
  have hsplit : ((contractingStep M k ^ 2 / contractingA M (k + 1)) •
        TauCeti.hessianOperator f uy +
      TauCeti.hessianOperator (cubicNormPot x₀) y) -
    ((contractingStep M k ^ 2 / contractingA M (k + 1)) •
        TauCeti.hessianOperator f uz +
      TauCeti.hessianOperator (cubicNormPot x₀) z) =
    (contractingStep M k ^ 2 / contractingA M (k + 1)) •
      (TauCeti.hessianOperator f uy - TauCeti.hessianOperator f uz) +
      (TauCeti.hessianOperator (cubicNormPot x₀) y -
        TauCeti.hessianOperator (cubicNormPot x₀) z) := by
    ext v; simp [sub_eq_add_neg]; abel
  rw [hsplit]
  have hA_pos : 0 < contractingA M (k + 1) := contractingA_pos hM k
  have ha_pos : 0 < contractingStep M k := contractingStep_pos hM k
  have hcoef_nn : 0 ≤ contractingStep M k ^ 2 / contractingA M (k + 1) := by positivity
  have haff_diff : uy - uz = (contractingStep M k / contractingA M (k + 1)) • (y - z) := by
    simp only [uy, uz, contractingAffineMap, add_sub_add_right_eq_sub, ← smul_sub]
  have hf_term : ‖(contractingStep M k ^ 2 / contractingA M (k + 1)) •
      (TauCeti.hessianOperator f uy - TauCeti.hessianOperator f uz)‖ ≤ 1 * ‖y - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hcoef_nn]
    calc (contractingStep M k ^ 2 / contractingA M (k + 1)) *
          ‖TauCeti.hessianOperator f uy - TauCeti.hessianOperator f uz‖
        ≤ (contractingStep M k ^ 2 / contractingA M (k + 1)) * (M * ‖uy - uz‖) :=
          mul_le_mul_of_nonneg_left (hLip.lipschitz_hessian _ _) hcoef_nn
      _ = (contractingStep M k ^ 2 / contractingA M (k + 1)) *
            (M * ((contractingStep M k / contractingA M (k + 1)) * ‖y - z‖)) := by
          rw [haff_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = (contractingStep M k ^ 3 / contractingA M (k + 1) ^ 2 * M) * ‖y - z‖ := by ring
      _ ≤ 1 * ‖y - z‖ := mul_le_mul_of_nonneg_right
          (contractingStep_cube_div_contractingA_sq_le hM k) (norm_nonneg _)
  have hd_term : ‖TauCeti.hessianOperator (cubicNormPot x₀) y -
      TauCeti.hessianOperator (cubicNormPot x₀) z‖ ≤ 2 * ‖y - z‖ :=
    (hasLipschitzHessian_cubicNormPot x₀).lipschitz_hessian y z
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 1 * ‖y - z‖ + 2 * ‖y - z‖ := add_le_add hf_term hd_term
    _ = 3 * ‖y - z‖ := by ring

/-- Every contracted proximal subproblem for a convex objective `f` is uniformly convex of
degree `3` with modulus `σ = 1 / 2`. -/
theorem isUniformlyConvexCubic_contractingProxObj {M : ℝ} (hM : 0 < M) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hfc : ConvexOn ℝ univ f) (x₀ xk vk : E) (k : ℕ) :
    IsUniformlyConvexCubic (1 / 2 : ℝ) (contractingProxObj M f x₀ xk vk k) := by
  have hdiff_sub : Differentiable ℝ (contractingProxObj M f x₀ xk vk k) := fun y ↦
    (hasGradientAt_contractingProxObj hM hf x₀ xk vk k y).differentiableAt
  refine ⟨by norm_num, hdiff_sub, fun x y ↦ ?_⟩
  set φ : E → ℝ := fun z ↦ contractingA M (k + 1) * f (contractingAffineMap M xk k z)
  set ψ : E → ℝ := fun z ↦ bregmanDivergence (cubicNormPot x₀) z vk
  have hφ_diff : Differentiable ℝ φ := fun z ↦
    (((hf (contractingAffineMap M xk k z)).hasFDerivAt.comp z
      (hasFDerivAt_contractingAffineMap M xk k z)).const_mul _).differentiableAt
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
    have haff : contractingAffineMap M xk k (t₁ • z₁ + t₂ • z₂) =
        t₁ • contractingAffineMap M xk k z₁ + t₂ • contractingAffineMap M xk k z₂ := by
      simp only [contractingAffineMap]
      have hconst : (contractingA M k / contractingA M (k + 1)) • xk =
          t₁ • ((contractingA M k / contractingA M (k + 1)) • xk) +
            t₂ • ((contractingA M k / contractingA M (k + 1)) • xk) := by
        rw [← add_smul, ht₁₂, one_smul]
      rw [smul_add, smul_add, smul_add, add_assoc]
      nth_rw 1 [hconst]
      module
    have hcv := hfc.2 (mem_univ (contractingAffineMap M xk k z₁))
      (mem_univ (contractingAffineMap M xk k z₂)) ht₁ ht₂ ht₁₂
    have hmul := mul_le_mul_of_nonneg_left hcv (contractingA_pos hM k).le
    simpa [φ, haff, smul_eq_mul, mul_add, mul_left_comm] using hmul
  have hφ_breg : 0 ≤ bregmanDivergence φ y x :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hφ_diff).mp hφ_conv y x
  have hgv : HasGradientAt (cubicNormPot x₀) (∇ (cubicNormPot x₀) vk) vk := by
    rw [gradient_cubicNormPot]; exact hasGradientAt_cubicNormPot x₀ vk
  have hdv : HasFDerivAt (cubicNormPot x₀) (innerSL ℝ (∇ (cubicNormPot x₀) vk)) vk :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hgv
  have hψ_eq : ψ = fun z ↦ cubicNormPot x₀ z + (-innerSL ℝ (∇ (cubicNormPot x₀) vk)) z +
      (innerSL ℝ (∇ (cubicNormPot x₀) vk) vk - cubicNormPot x₀ vk) := by
    ext z
    change bregmanDivergence (cubicNormPot x₀) z vk = _
    rw [hdv.bregmanDivergence_eq]
    simp only [neg_apply, map_sub]
    ring
  have hψ_diff : DifferentiableAt ℝ ψ x := by
    rw [hψ_eq]
    exact (((hasFDerivAt_cubicNormPot x₀ x).differentiableAt.add
      (-innerSL ℝ (∇ (cubicNormPot x₀) vk)).differentiableAt).add_const _)
  have hψ_breg : bregmanDivergence ψ y x = bregmanDivergence (cubicNormPot x₀) y x := by
    rw [hψ_eq]
    exact bregmanDivergence_add_clm_add_const
      (hasFDerivAt_cubicNormPot x₀ x).differentiableAt _ _ y
  have hadd : bregmanDivergence (contractingProxObj M f x₀ xk vk k) y x =
      bregmanDivergence φ y x + bregmanDivergence ψ y x :=
    bregmanDivergence_add (hφ_diff x) hψ_diff y
  rw [hadd, hψ_breg]
  have hd_ge := bregmanDivergence_cubicNormPot_ge x₀ y x
  linarith

/-- One-step contracting proximal Lyapunov inequality for an arbitrary point `xStar : E`. -/
theorem contractingProx_lyapunov_step {M : ℝ} (hM : 0 < M) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hfc : ConvexOn ℝ univ f) {x₀ xk xnext vk vnext : E} {k : ℕ}
    (hxnext : xnext =
      (contractingStep M k / contractingA M (k + 1)) • vnext +
        (contractingA M k / contractingA M (k + 1)) • xk)
    (xStar : E) :
    contractingA M (k + 1) * (f xnext - f xStar) +
        bregmanDivergence (cubicNormPot x₀) xStar vnext +
        bregmanDivergence (cubicNormPot x₀) vnext vk ≤
      contractingA M k * (f xk - f xStar) +
        bregmanDivergence (cubicNormPot x₀) xStar vk +
        ‖∇ (contractingProxObj M f x₀ xk vk k) vnext‖ * ‖vnext - xStar‖ := by
  have hgrad_eq : ∇ (contractingProxObj M f x₀ xk vk k) vnext =
      contractingStep M k • ∇ f xnext + (∇ (cubicNormPot x₀) vnext - ∇ (cubicNormPot x₀) vk) := by
    rw [gradient_contractingProxObj hM hf, contractingProxGrad_def, ← hxnext]
  have hf_breg : ∀ y : E, f xnext + ⟪∇ f xnext, y - xnext⟫ ≤ f y := by
    intro y
    have hb := (convexOn_univ_iff_bregmanDivergence_nonneg hf).mp hfc y xnext
    have hfd : HasFDerivAt f (innerSL ℝ (∇ f xnext)) xnext :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf xnext).hasGradientAt
    rw [hfd.bregmanDivergence_eq, innerSL_apply_apply] at hb
    linarith
  have hf_star : f xnext + ⟪∇ f xnext, xStar - xnext⟫ ≤ f xStar := hf_breg xStar
  have hf_k : f xnext + ⟪∇ f xnext, xk - xnext⟫ ≤ f xk := hf_breg xk
  have ha_nn : 0 ≤ contractingStep M k := (contractingStep_pos hM k).le
  have hA_nn : 0 ≤ contractingA M k := contractingA_nonneg hM.le k
  have hA1 : contractingA M (k + 1) ≠ 0 := (contractingA_pos hM k).ne'
  have hcomb : contractingStep M k • (xStar - vnext) =
      contractingStep M k • (xStar - xnext) + contractingA M k • (xk - xnext) := by
    rw [hxnext]
    have hsm : contractingA M (k + 1) •
        ((contractingStep M k / contractingA M (k + 1)) • vnext +
          (contractingA M k / contractingA M (k + 1)) • xk) =
        contractingStep M k • vnext + contractingA M k • xk := by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hA1]
    have hA_succ := contractingA_succ M k
    calc contractingStep M k • (xStar - vnext)
        = contractingStep M k • xStar - contractingStep M k • vnext := smul_sub _ _ _
      _ = contractingStep M k • xStar + contractingA M k • xk -
            (contractingStep M k • vnext + contractingA M k • xk) := by abel
      _ = contractingStep M k • xStar + contractingA M k • xk -
            contractingA M (k + 1) •
              ((contractingStep M k / contractingA M (k + 1)) • vnext +
                (contractingA M k / contractingA M (k + 1)) • xk) := by rw [← hsm]
      _ = contractingStep M k • (xStar -
              ((contractingStep M k / contractingA M (k + 1)) • vnext +
                (contractingA M k / contractingA M (k + 1)) • xk)) +
            contractingA M k • (xk -
              ((contractingStep M k / contractingA M (k + 1)) • vnext +
                (contractingA M k / contractingA M (k + 1)) • xk)) := by
          simp only [smul_sub, hA_succ, add_smul]; abel
  have hinner_f : ⟪contractingStep M k • ∇ f xnext, xStar - vnext⟫ ≤
      contractingA M k * (f xk - f xStar) - contractingA M (k + 1) * (f xnext - f xStar) := by
    rw [real_inner_smul_left, ← real_inner_smul_right, hcomb, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hf_star ha_nn
    have h2 := mul_le_mul_of_nonneg_left hf_k hA_nn
    rw [contractingA_succ]
    linarith
  have h3pt := (hasFDerivAt_cubicNormPot x₀ vnext).bregmanDivergence_three_point
    (hasFDerivAt_cubicNormPot x₀ vk) xStar
  have hfd_v : ∀ z : E, (‖vnext - x₀‖ • innerSL ℝ (vnext - x₀)) z =
      ⟪∇ (cubicNormPot x₀) vnext, z⟫ := fun z ↦ by
    rw [gradient_cubicNormPot, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hfd_k : ∀ z : E, (‖vk - x₀‖ • innerSL ℝ (vk - x₀)) z = ⟪∇ (cubicNormPot x₀) vk, z⟫ :=
    fun z ↦ by
      rw [gradient_cubicNormPot, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hinner_d : ⟪∇ (cubicNormPot x₀) vnext - ∇ (cubicNormPot x₀) vk, xStar - vnext⟫ =
      bregmanDivergence (cubicNormPot x₀) xStar vk -
        bregmanDivergence (cubicNormPot x₀) xStar vnext -
        bregmanDivergence (cubicNormPot x₀) vnext vk := by
    rw [sub_apply, hfd_v, hfd_k] at h3pt
    rw [inner_sub_left]
    linarith
  have hcs : -(‖∇ (contractingProxObj M f x₀ xk vk k) vnext‖ * ‖vnext - xStar‖) ≤
      ⟪∇ (contractingProxObj M f x₀ xk vk k) vnext, xStar - vnext⟫ := by
    have h := abs_real_inner_le_norm (∇ (contractingProxObj M f x₀ xk vk k) vnext) (xStar - vnext)
    rw [norm_sub_rev xStar vnext] at h
    linarith [(abs_le.mp h).1]
  have hsplit : ⟪∇ (contractingProxObj M f x₀ xk vk k) vnext, xStar - vnext⟫ =
      ⟪contractingStep M k • ∇ f xnext, xStar - vnext⟫ +
        ⟪∇ (cubicNormPot x₀) vnext - ∇ (cubicNormPot x₀) vk, xStar - vnext⟫ := by
    rw [hgrad_eq, inner_add_left]
  linarith

omit [CompleteSpace E] in
/-- Explicit value of `bregmanDivergence (cubicNormPot x₀) y x₀` centered at `x₀`. -/
@[simp, grind =]
theorem bregmanDivergence_cubicNormPot_center (x₀ y : E) :
    bregmanDivergence (cubicNormPot x₀) y x₀ = (1 / 3 : ℝ) * ‖y - x₀‖ ^ 3 := by
  rw [(hasFDerivAt_cubicNormPot x₀ x₀).bregmanDivergence_eq]
  simp [cubicNormPot_def]

private lemma contraction_lyapunov_recurrence {c η : ℝ} {K : ℕ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hη : 0 ≤ η) {W : ℕ → ℝ} (hstep : ∀ k : ℕ, k < K → (1 - c) * W (k + 1) ≤ W k + η) :
    ∀ k ≤ K, (1 - c) ^ k * W k ≤ W 0 + (k : ℝ) * η := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < K := hk
    have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    have hpow_le : (1 - c) ^ k ≤ 1 := pow_le_one₀ h1c_nn (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hstep k hk_lt) (pow_nonneg h1c_nn k)
    have hih := ih hk_lt.le
    calc (1 - c) ^ (k + 1) * W (k + 1)
        = (1 - c) ^ k * ((1 - c) * W (k + 1)) := by rw [pow_succ, mul_assoc]
      _ ≤ (1 - c) ^ k * (W k + η) := hmul
      _ = (1 - c) ^ k * W k + (1 - c) ^ k * η := by ring
      _ ≤ (W 0 + (k : ℝ) * η) + 1 * η :=
          add_le_add hih (mul_le_mul_of_nonneg_right hpow_le hη)
      _ = W 0 + ((k + 1 : ℕ) : ℝ) * η := by push_cast; ring

private lemma contractingProx_lyapunov_prefix {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hfc : ConvexOn ℝ univ f) {xStar : E} (hmin : ∀ y : E, f xStar ≤ f y)
    {x v : ℕ → E} {K : ℕ} (hK : 1 ≤ K)
    (hx_upd : ∀ k : ℕ, k < K →
      x (k + 1) = (contractingStep M k / contractingA M (k + 1)) • v (k + 1) +
        (contractingA M k / contractingA M (k + 1)) • x k)
    (hgrad : ∀ k : ℕ, k < K →
      ‖∇ (contractingProxObj M f (x 0) (x k) (v k) k) (v (k + 1))‖ ≤ δ) :
    ∀ k ≤ K,
      contractingA M k * (f (x k) - f xStar) +
          bregmanDivergence (cubicNormPot (x 0)) xStar (v k) ≤
        2 * bregmanDivergence (cubicNormPot (x 0)) xStar (v 0) +
          (8 / 3 : ℝ) * (k : ℝ) * Real.sqrt (K : ℝ) * (δ * Real.sqrt δ) := by
  let D : ℕ → ℝ := fun k ↦ bregmanDivergence (cubicNormPot (x 0)) xStar (v k)
  let W : ℕ → ℝ := fun k ↦ contractingA M k * (f (x k) - f xStar) + D k
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set c : ℝ := 1 / (2 * (K : ℝ))
  set s : ℝ := (1 / (12 * (K : ℝ))) ^ (1 / 3 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs_cube : s ^ 3 = 1 / (12 * (K : ℝ)) := by
    have h3 : s ^ 3 = s ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast s 3).symm
    rw [h3]
    dsimp [s]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hcs_eq : 6 * s ^ 3 = c := by rw [hs_cube]; dsimp [c]; ring
  have h_inv_scale : (1 / (3 * s)) * Real.sqrt (1 / (3 * s)) = (2 / 3 : ℝ) * Real.sqrt (K : ℝ) := by
    have hlhs_nn : 0 ≤ (1 / (3 * s)) * Real.sqrt (1 / (3 * s)) := by positivity
    have hrhs_nn : 0 ≤ (2 / 3 : ℝ) * Real.sqrt (K : ℝ) := by positivity
    rw [← sq_eq_sq₀ hlhs_nn hrhs_nn, mul_pow, Real.sq_sqrt (by positivity),
      show ((1 / (3 * s)) ^ 2 * (1 / (3 * s))) = 1 / (27 * s ^ 3) by ring,
      hs_cube, mul_pow, Real.sq_sqrt hK_pos.le]
    field_simp [hK_pos.ne']
    ring
  let η : ℝ := (4 / 3 : ℝ) * Real.sqrt (K : ℝ) * (δ * Real.sqrt δ)
  have hη : 0 ≤ η := by positivity
  have hW_step : ∀ k : ℕ, k < K → (1 - c) * W (k + 1) ≤ W k + η := by
    intro k hk
    have hlyap := contractingProx_lyapunov_step hM hf hfc (x₀ := x 0) (vk := v k)
      (hx_upd k hk) xStar
    have hd_nn : 0 ≤ bregmanDivergence (cubicNormPot (x 0)) (v (k + 1)) (v k) :=
      bregmanDivergence_cubicNormPot_nonneg _ _ _
    have hg_term : ‖∇ (contractingProxObj M f (x 0) (x k) (v k) k) (v (k + 1))‖ *
          ‖v (k + 1) - xStar‖ ≤
        δ * ‖v (k + 1) - xStar‖ :=
      mul_le_mul_of_nonneg_right (hgrad k hk) (norm_nonneg _)
    set u : ℝ := ‖v (k + 1) - xStar‖
    set r : ℝ := Real.sqrt (δ / (3 * s))
    set t : ℝ := s * u
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have ht : 0 ≤ t := mul_nonneg hs_pos.le (norm_nonneg _)
    have hyoung := young_dual_three_halves hr ht
    have hlhs_y : 3 * r ^ 2 * t = δ * u := by
      dsimp [r, t]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hs_pos.ne']
    have hr_cube : 2 * r ^ 3 = η := by
      have hr2 : r ^ 2 = δ / (3 * s) := Real.sq_sqrt (by positivity)
      have hdiv_eq : δ / (3 * s) = δ * (1 / (3 * s)) := by ring
      calc 2 * r ^ 3 = 2 * (r ^ 2 * r) := by ring
        _ = 2 * ((δ * (1 / (3 * s))) * Real.sqrt (δ * (1 / (3 * s)))) := by
            rw [hr2, hdiv_eq]; dsimp [r]; rw [hdiv_eq]
        _ = 2 * ((δ * Real.sqrt δ) * ((1 / (3 * s)) * Real.sqrt (1 / (3 * s)))) := by
            rw [Real.sqrt_mul hδ]; ring
        _ = 2 * ((δ * Real.sqrt δ) * ((2 / 3 : ℝ) * Real.sqrt (K : ℝ))) := by
            rw [h_inv_scale]
        _ = η := by dsimp [η]; ring
    have ht_cube : t ^ 3 ≤ c * D (k + 1) := by
      have hd_ge := bregmanDivergence_cubicNormPot_ge (x 0) xStar (v (k + 1))
      rw [norm_sub_rev xStar (v (k + 1))] at hd_ge
      calc t ^ 3 = s ^ 3 * u ^ 3 := by dsimp [t]; ring
        _ = c * ((1 / 6 : ℝ) * u ^ 3) := by rw [← hcs_eq]; ring
        _ ≤ c * D (k + 1) := mul_le_mul_of_nonneg_left hd_ge hc0
    have hDW : D (k + 1) ≤ W (k + 1) := by
      have hf_nn : 0 ≤ contractingA M (k + 1) * (f (x (k + 1)) - f xStar) :=
        mul_nonneg (contractingA_nonneg hM.le _) (sub_nonneg.mpr (hmin _))
      dsimp [W]
      linarith
    have hcW : c * D (k + 1) ≤ c * W (k + 1) := mul_le_mul_of_nonneg_left hDW hc0
    change W (k + 1) + bregmanDivergence (cubicNormPot (x 0)) (v (k + 1)) (v k) ≤
        W k + ‖∇ (contractingProxObj M f (x 0) (x k) (v k) k) (v (k + 1))‖ * u at hlyap
    linarith
  have hrec := contraction_lyapunov_recurrence hc0 hc1 hη hW_step
  intro k hk
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - c) ^ k := by
    have hbern := one_add_mul_le_pow (a := -c) (by linarith) k
    have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
    have hkc : (k : ℝ) * c ≤ (K : ℝ) * c := mul_le_mul_of_nonneg_right hk_le hc0
    have hKc : (K : ℝ) * c = 1 / 2 := by dsimp [c]; field_simp [hK_pos.ne']
    have h1 : (1 / 2 : ℝ) ≤ 1 + (k : ℝ) * (-c) := by linarith
    have h2 : (1 + -c) = 1 - c := by ring
    rw [← h2]
    exact h1.trans hbern
  have hW_nn : 0 ≤ W k := by
    have hf_nn : 0 ≤ contractingA M k * (f (x k) - f xStar) :=
      mul_nonneg (contractingA_nonneg hM.le k) (sub_nonneg.mpr (hmin _))
    exact add_nonneg hf_nn (bregmanDivergence_cubicNormPot_nonneg _ _ _)
  have hhalf : (1 / 2 : ℝ) * W k ≤ (1 - c) ^ k * W k :=
    mul_le_mul_of_nonneg_right hpow_ge hW_nn
  have htot := hhalf.trans (hrec k hk)
  have hW0 : W 0 = D 0 := by simp [W, contractingA_zero]
  rw [hW0] at htot
  dsimp [W, D, η] at htot ⊢
  linarith

/-- Outer `O(1 / K³)` convergence rate of the contracting proximal method (`K ≥ 1`) with inner
gradient accuracy `‖∇ h_{k+1}(v_{k+1})‖ ≤ δ` (`δ ≥ 0`) for any global minimizer `xStar`:
`f (x K) - f xStar ≤ 54 M D_d(xStar, v 0) / K³ + 72 M δ^{3/2} / K^{3/2}`. -/
theorem contractingProx_convergence {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hfc : ConvexOn ℝ univ f) {xStar : E} (hmin : ∀ y : E, f xStar ≤ f y)
    {x v : ℕ → E} {K : ℕ} (hK : 1 ≤ K)
    (hx_upd : ∀ k : ℕ, k < K →
      x (k + 1) = (contractingStep M k / contractingA M (k + 1)) • v (k + 1) +
        (contractingA M k / contractingA M (k + 1)) • x k)
    (hgrad : ∀ k : ℕ, k < K →
      ‖∇ (contractingProxObj M f (x 0) (x k) (v k) k) (v (k + 1))‖ ≤ δ) :
    f (x K) - f xStar ≤
      54 * M * bregmanDivergence (cubicNormPot (x 0)) xStar (v 0) / (K : ℝ) ^ 3 +
        72 * M * (δ * Real.sqrt δ) / ((K : ℝ) * Real.sqrt (K : ℝ)) := by
  have hpref := contractingProx_lyapunov_prefix hM hδ hf hfc hmin hK hx_upd hgrad K le_rfl
  have hd_nn : 0 ≤ bregmanDivergence (cubicNormPot (x 0)) xStar (v K) :=
    bregmanDivergence_cubicNormPot_nonneg _ _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hA_lb : (K : ℝ) ^ 3 / (27 * M) ≤ contractingA M K := contractingA_ge_cube_div hM K
  have hf_nn : 0 ≤ f (x K) - f xStar := sub_nonneg.mpr (hmin _)
  have hAK_mul : ((K : ℝ) ^ 3 / (27 * M)) * (f (x K) - f xStar) ≤
      2 * bregmanDivergence (cubicNormPot (x 0)) xStar (v 0) +
        (8 / 3 : ℝ) * (K : ℝ) * Real.sqrt (K : ℝ) * (δ * Real.sqrt δ) := by
    have h1 := mul_le_mul_of_nonneg_right hA_lb hf_nn
    linarith
  have hinv_pos : 0 < 27 * M / (K : ℝ) ^ 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hAK_mul hinv_pos.le
  have hlhs : (27 * M / (K : ℝ) ^ 3) * (((K : ℝ) ^ 3 / (27 * M)) * (f (x K) - f xStar)) =
      f (x K) - f xStar := by
    field_simp [hM.ne', hK_pos.ne']
  have hksr : (27 * M / (K : ℝ) ^ 3) *
      (2 * bregmanDivergence (cubicNormPot (x 0)) xStar (v 0) +
        (8 / 3 : ℝ) * (K : ℝ) * Real.sqrt (K : ℝ) * (δ * Real.sqrt δ)) =
      54 * M * bregmanDivergence (cubicNormPot (x 0)) xStar (v 0) / (K : ℝ) ^ 3 +
        72 * M * (δ * Real.sqrt δ) / ((K : ℝ) * Real.sqrt (K : ℝ)) := by
    have hsr_ne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    have hk_cube : (K : ℝ) ^ 3 = ((K : ℝ) * Real.sqrt (K : ℝ)) * ((K : ℝ) * Real.sqrt (K : ℝ)) := by
      calc (K : ℝ) ^ 3 = (K : ℝ) ^ 2 * (K : ℝ) := by ring
        _ = (K : ℝ) ^ 2 * (Real.sqrt (K : ℝ)) ^ 2 := by rw [Real.sq_sqrt hK_pos.le]
        _ = ((K : ℝ) * Real.sqrt (K : ℝ)) * ((K : ℝ) * Real.sqrt (K : ℝ)) := by ring
    rw [hk_cube]
    field_simp [hM.ne', hK_pos.ne', hsr_ne]
    ring
  linarith

/-- Uniform iterate displacement bound along all `k ≤ K` under the contracting proximal method:
`‖v k - xStar‖ ^ 3 ≤ 12 D_d(xStar, v 0) + 16 k √K δ^{3/2}`. -/
theorem contractingProx_iterate_bound {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hfc : ConvexOn ℝ univ f) {xStar : E} (hmin : ∀ y : E, f xStar ≤ f y)
    {x v : ℕ → E} {K : ℕ} (hK : 1 ≤ K)
    (hx_upd : ∀ k : ℕ, k < K →
      x (k + 1) = (contractingStep M k / contractingA M (k + 1)) • v (k + 1) +
        (contractingA M k / contractingA M (k + 1)) • x k)
    (hgrad : ∀ k : ℕ, k < K →
      ‖∇ (contractingProxObj M f (x 0) (x k) (v k) k) (v (k + 1))‖ ≤ δ) :
    ∀ k ≤ K, ‖v k - xStar‖ ^ 3 ≤
      12 * bregmanDivergence (cubicNormPot (x 0)) xStar (v 0) +
        16 * (k : ℝ) * Real.sqrt (K : ℝ) * (δ * Real.sqrt δ) := by
  intro k hk
  have hpref := contractingProx_lyapunov_prefix hM hδ hf hfc hmin hK hx_upd hgrad k hk
  have hf_nn : 0 ≤ contractingA M k * (f (x k) - f xStar) :=
    mul_nonneg (contractingA_nonneg hM.le k) (sub_nonneg.mpr (hmin _))
  have hd_ge := bregmanDivergence_cubicNormPot_ge (x 0) xStar (v k)
  rw [norm_sub_rev xStar (v k)] at hd_ge
  linarith

end ProxSubproblem

end ContractingProximal

/-! ### Concrete Quadratic Witness for Contracting Proximal Subproblems -/

section Witness

/-- Concrete quadratic check on `ℝ` (`f x = x ^ 2 / 2`, `M = 1`, `x₀ = v₀ = 4 / 3`, `v₁ = 1`,
`xStar = 0`): verifies global `HasLipschitzHessian 3` and `IsUniformlyConvexCubic (1 / 2)` on the
subproblem `contractingProxObj`, exact stationarity `∇ h₁ (1) = 0`, and instantiation of
`contractingProx_convergence`. -/
theorem contractingProx_quadratic_witness :
    let f : ℝ → ℝ := fun y ↦ y ^ 2 / 2
    let x : ℕ → ℝ := fun k ↦ if k = 0 then (4 / 3 : ℝ) else 1
    let v : ℕ → ℝ := fun k ↦ if k = 0 then (4 / 3 : ℝ) else 1
    PaperLib.Optimization.HasLipschitzHessian 3
        (contractingProxObj 1 f (4 / 3) (4 / 3) (4 / 3) 0) ∧
      IsUniformlyConvexCubic (1 / 2 : ℝ) (contractingProxObj 1 f (4 / 3) (4 / 3) (4 / 3) 0) ∧
      ∇ (contractingProxObj 1 f (4 / 3) (4 / 3) (4 / 3) 0) 1 = 0 ∧
      f (x 1) - f 0 ≤
        54 * 1 * bregmanDivergence (cubicNormPot (x 0)) 0 (v 0) / (1 : ℝ) ^ 3 := by
  intro f x v
  have hf_diff : Differentiable ℝ f := by
    simpa [f, Real.norm_eq_abs, sq_abs] using
      PaperLib.Optimization.HasLipschitzGrad.differentiable
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  have hf_lip : PaperLib.Optimization.HasLipschitzHessian 1 f := by
    have h0 : PaperLib.Optimization.HasLipschitzHessian 0 f := by
      simpa [f, Real.norm_eq_abs, sq_abs] using
        PaperLib.Optimization.hasLipschitzHessian_half_norm_sq (E := ℝ)
    exact ⟨by norm_num, h0.differentiable, h0.differentiable_gradient, fun y z ↦ by
      calc ‖TauCeti.hessianOperator f y - TauCeti.hessianOperator f z‖
          ≤ 0 * ‖y - z‖ := h0.lipschitz_hessian y z
        _ ≤ 1 * ‖y - z‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)⟩
  have hf_conv : ConvexOn ℝ univ f := by
    have hgrad : ∀ y : ℝ, HasFDerivAt f (innerSL ℝ y) y := fun y ↦ by
      have hg := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt y
      simpa [f, Real.norm_eq_abs, sq_abs] using hg
    refine (convexOn_univ_iff_bregmanDivergence_nonneg hf_diff).mpr fun a b ↦ ?_
    rw [(hgrad b).bregmanDivergence_eq, innerSL_apply_apply]
    simp only [f, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (a - b)]
  have h1 : PaperLib.Optimization.HasLipschitzHessian 3
      (contractingProxObj 1 f (4 / 3) (4 / 3) (4 / 3) 0) :=
    hasLipschitzHessian_contractingProxObj one_pos hf_lip (4 / 3) (4 / 3) (4 / 3) 0
  have h2 : IsUniformlyConvexCubic (1 / 2 : ℝ)
      (contractingProxObj 1 f (4 / 3) (4 / 3) (4 / 3) 0) :=
    isUniformlyConvexCubic_contractingProxObj one_pos hf_diff hf_conv (4 / 3) (4 / 3) (4 / 3) 0
  have h3 : ∇ (contractingProxObj 1 f (4 / 3) (4 / 3) (4 / 3) 0) 1 = 0 := by
    have hg : ∇ f 1 = (1 : ℝ) := by
      simpa [f, Real.norm_eq_abs, sq_abs] using
        PaperLib.Optimization.gradient_half_norm_sq (1 : ℝ)
    rw [gradient_contractingProxObj one_pos hf_diff, contractingProxGrad_def, gradient_cubicNormPot]
    have haff : (contractingStep 1 0 / contractingA 1 1) • (1 : ℝ) +
        (contractingA 1 0 / contractingA 1 1) • (4 / 3 : ℝ) = 1 := by
      simp only [contractingA_succ, contractingA_zero, contractingStep_def, smul_eq_mul]
      norm_num
    rw [haff, hg, contractingStep_def]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    norm_num
  have h4 : f (x 1) - f 0 ≤
      54 * 1 * bregmanDivergence (cubicNormPot (x 0)) 0 (v 0) / (1 : ℝ) ^ 3 := by
    have hconv := contractingProx_convergence (M := 1) (δ := 0) one_pos le_rfl hf_diff hf_conv
      (xStar := 0) (fun y ↦ by dsimp [f]; rw [zero_pow (by norm_num), zero_div]; positivity)
      (x := x) (v := v) (K := 1) le_rfl
      (fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        simp [x, v, contractingA_succ, contractingA_zero, contractingStep_def])
      (fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        simp [x, v, h3])
    simpa using hconv
  exact ⟨h1, h2, h3, h4⟩

end Witness

end Optimization
