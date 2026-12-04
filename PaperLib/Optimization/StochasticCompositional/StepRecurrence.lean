/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial-Step Contraction Recurrences and Extrapolation-Smoothing Weights

Reusable optimization infrastructure for polynomial-step contraction recurrences, exponentially
weighted moving-average (EWMA) weights and extrapolation-smoothing identities, and dyadic-tail
polynomial sum bounds:

1. **Polynomial-step contraction recurrences**:
   - `Optimization.polyRecurrenceBound` and `Optimization.polyRecurrenceBound_def`: explicit
     asymptotic constant combining the supremum of `s k * k ^ c` over the initial transient window
     `1 ≤ k ≤ ⌊max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)⌋₊ + 1` with the steady-state ratio
     `(C₂ + C₃) / (C₄ - 2)`.
   - `Optimization.polyRecurrenceBound_eq_of_one_le_mul` and
     `Optimization.polyRecurrenceBound_nonneg`: reduction of the transient cutoff when
     `1 ≤ C₁ * C₄` and nonnegativity of the bound.
   - `Optimization.polyRecurrence_le`: if `s t ≥ 0` and
     `s (t + 1) ≤ (1 - C₄ * t ^ (-b) + C₁ * (C₄ * t ^ (-b)) ^ 2) * s t`
     `+ C₂ * t ^ (-a) + C₃ * t ^ (-c)` for all `t ≥ 1`, where `0 ≤ C₁, C₂, C₃`, `2 < C₄`,
     `0 ≤ a`, `0 < b ≤ 1`, `0 ≤ c`, and `d = min (a - b) (c - b) ≤ 1`, then
     `s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * t ^ (-d)` for all `t ≥ 1`.
   - `Optimization.exists_not_unmaxedPolyRecurrence` and
     `Optimization.exists_not_polyRecurrence_of_gt_one`: sharpness counterexamples showing both why
     the transient window must cover `C₄ ^ (1 / b)` when `C₁ * C₄ < 1` and why the rate exponent
     saturates at `d ≤ 1` (`d = 4` fails at `t = 6`).

2. **Exponentially weighted moving-average (EWMA) weights and extrapolation identities**:
   - `Optimization.ewmaWeight`, `Optimization.ewmaWeight_def`, `Optimization.ewmaWeight_self`,
     `Optimization.ewmaWeight_succ_of_le`, `Optimization.ewmaWeight_of_gt`,
     `Optimization.ewmaWeight_nonneg`, `Optimization.sum_Icc_one_ewmaWeight`,
     `Optimization.sum_Icc_zero_ewmaWeight`.
   - `Optimization.extrapolate_convex_comb` and `Optimization.ewma_recurrence_eq_sum`: algebraic
     inversion between extrapolated points `w = (1 - 1 / β) • x₀ + (1 / β) • x₁` and convex
     combinations `x₁ = (1 - β) • x₀ + β • w`, together with closed-form EWMA sum expansion of
     first-order smoothing recurrences in any real vector space.

3. **Dyadic-tail polynomial sum bounds**:
   - `Optimization.card_Icc_half_ge` and `Optimization.card_Icc_half_le`: cardinality bounds
     `(T : ℝ) / 2 ≤ #(Icc (T / 2) T) ≤ (T : ℝ)` for `2 ≤ T`.
   - `Optimization.sum_Icc_half_rpow_le`, `Optimization.sum_Icc_ceil_half_rpow_le`,
     `Optimization.sum_Icc_half_rpow_le_of_even`, `Optimization.sum_Icc_half_rpow_le_of_nonneg`, and
     `Optimization.exists_not_sum_Icc_half_rpow_le_two`: upper bounds on dyadic tail sums
     `∑ t ∈ Icc (T / 2) T, (t : ℝ) ^ p` and `∑ t ∈ Icc ((T + 1) / 2) T, (t : ℝ) ^ p` for all real
     exponents `p : ℝ`, together with the odd-`T` negative-exponent witness `T = 3, p = -2`
     explaining the `3 ^ (-p)` vs. `2 ^ (-p)` factor on `Icc (T / 2) T`.

## Main declarations

- `Optimization.polyRecurrenceBound`, `Optimization.polyRecurrenceBound_def`,
  `Optimization.polyRecurrenceBound_eq_of_one_le_mul`, `Optimization.polyRecurrenceBound_nonneg`,
  `Optimization.polyRecurrence_le`, `Optimization.exists_not_unmaxedPolyRecurrence`,
  `Optimization.exists_not_polyRecurrence_of_gt_one`.
- `Optimization.ewmaWeight`, `Optimization.ewmaWeight_def`, `Optimization.ewmaWeight_self`,
  `Optimization.ewmaWeight_succ_of_le`, `Optimization.ewmaWeight_of_gt`,
  `Optimization.ewmaWeight_nonneg`, `Optimization.sum_Icc_one_ewmaWeight`,
  `Optimization.sum_Icc_zero_ewmaWeight`, `Optimization.sum_Icc_zero_ewmaWeight_eq_one`,
  `Optimization.extrapolate_convex_comb`, `Optimization.ewma_recurrence_eq_sum`.
- `Optimization.card_Icc_half_ge`, `Optimization.card_Icc_half_le`,
  `Optimization.sum_Icc_half_rpow_le`, `Optimization.sum_Icc_ceil_half_rpow_le`,
  `Optimization.sum_Icc_half_rpow_le_of_even`, `Optimization.sum_Icc_half_rpow_le_of_nonneg`,
  `Optimization.exists_not_sum_Icc_half_rpow_le_two`.
-/

@[expose] public section

open Finset Set

namespace Optimization

/-! ### Polynomial-step contraction recurrences -/

section PolyRecurrence

/-- Asymptotic envelope constant for a polynomial-step contraction recurrence
`s (t + 1) ≤ (1 - C₄ * t ^ (-b) + C₁ * (C₄ * t ^ (-b)) ^ 2) * s t + C₂ * t ^ (-a) + C₃ * t ^ (-c)`.
The transient supremum runs up to `Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1` so that beyond
this threshold both `C₄ * t ^ (-b) < 1` (ensuring a nonnegative contraction factor) and
`C₁ * (C₄ * t ^ (-b)) ^ 2 ≤ t ^ (-b)`. -/
noncomputable def polyRecurrenceBound (s : ℕ → ℝ) (C₁ C₂ C₃ C₄ b c : ℝ) : ℝ :=
  (Finset.Icc 1 (Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1)).sup'
      (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ c) +
    (C₂ + C₃) / (C₄ - 2)

/-- Defining formula for `Optimization.polyRecurrenceBound`. -/
theorem polyRecurrenceBound_def (s : ℕ → ℝ) (C₁ C₂ C₃ C₄ b c : ℝ) :
    polyRecurrenceBound s C₁ C₂ C₃ C₄ b c =
      (Finset.Icc 1 (Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1)).sup'
          (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ c) +
        (C₂ + C₃) / (C₄ - 2) :=
  rfl

/-- When `0 ≤ C₄` and `1 ≤ C₁ * C₄`, `max C₄ (C₁ * C₄ ^ 2) = C₁ * C₄ ^ 2`, so the transient cutoff
in `Optimization.polyRecurrenceBound` simplifies to `Nat.floor ((C₁ * C₄ ^ 2) ^ (1 / b)) + 1`. -/
theorem polyRecurrenceBound_eq_of_one_le_mul (s : ℕ → ℝ) {C₁ C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hmul : 1 ≤ C₁ * C₄) (C₂ C₃ b c : ℝ) :
    polyRecurrenceBound s C₁ C₂ C₃ C₄ b c =
      (Finset.Icc 1 (Nat.floor ((C₁ * C₄ ^ 2) ^ (1 / b)) + 1)).sup'
          (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ c) +
        (C₂ + C₃) / (C₄ - 2) := by
  have hle : C₄ ≤ C₁ * C₄ ^ 2 := by
    calc
      C₄ = 1 * C₄ := (one_mul C₄).symm
      _ ≤ (C₁ * C₄) * C₄ := mul_le_mul_of_nonneg_right hmul hC₄
      _ = C₁ * C₄ ^ 2 := by ring
  rw [polyRecurrenceBound_def, max_eq_right hle]

private lemma sup'_polyRecurrence_nonneg (s : ℕ → ℝ) (C₁ C₄ b c : ℝ) (hs₁ : 0 ≤ s 1) :
    0 ≤ (Finset.Icc 1 (Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1)).sup'
      (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ c) := by
  have hmem : 1 ∈ Finset.Icc 1 (Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1) :=
    Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_left 1 _⟩
  have hle := Finset.le_sup' (fun k ↦ s k * (k : ℝ) ^ c) hmem
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  exact le_trans hs₁ hle

/-- Nonnegativity of `Optimization.polyRecurrenceBound` whenever `0 ≤ C₂`, `0 ≤ C₃`, `2 < C₄`, and
`0 ≤ s 1`. -/
theorem polyRecurrenceBound_nonneg {s : ℕ → ℝ} {C₁ C₂ C₃ C₄ b c : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 2 < C₄) (hs₁ : 0 ≤ s 1) :
    0 ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c := by
  rw [polyRecurrenceBound_def]
  exact add_nonneg (sup'_polyRecurrence_nonneg s C₁ C₄ b c hs₁)
    (div_nonneg (add_nonneg hC₂ hC₃) (sub_pos.2 hC₄).le)

/-- Mean-value / monotonicity lower bound
`(t + 1 : ℝ) ^ (-d) - (t : ℝ) ^ (-d) ≥ -(t : ℝ) ^ (-b - d)` for all `1 ≤ t` and `b, d ≤ 1`. -/
private lemma rpow_neg_sub_le_succ {t : ℕ} (ht : 1 ≤ t) {b d : ℝ} (hb : b ≤ 1) (hd : d ≤ 1) :
    (t : ℝ) ^ (-d) - (t : ℝ) ^ (-b - d) ≤ (t + 1 : ℝ) ^ (-d) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  have ht_ge : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
  by_cases hd0 : d ≤ 0
  · have hrpow : (t : ℝ) ^ (-d) ≤ (t + 1 : ℝ) ^ (-d) :=
      Real.rpow_le_rpow ht_pos.le (by linarith) (neg_nonneg.2 hd0)
    have hnonneg : 0 ≤ (t : ℝ) ^ (-b - d) := Real.rpow_nonneg ht_pos.le _
    linarith
  · have hd_pos : 0 < d := lt_of_not_ge hd0
    let f : ℝ → ℝ := fun x ↦ x ^ (-d)
    have hab : (t : ℝ) < (t : ℝ) + 1 := by linarith
    have hcont : ContinuousOn f (Set.Icc (t : ℝ) ((t : ℝ) + 1)) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt (lt_of_lt_of_le ht_pos hx.1))
    have hderiv : ∀ x ∈ Set.Ioo (t : ℝ) ((t : ℝ) + 1), HasDerivAt f (-d * x ^ (-d - 1)) x :=
      fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ht_pos hx.1)))
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope f (fun x ↦ -d * x ^ (-d - 1)) hab hcont hderiv
    have hξ_eq' : -d * ξ ^ (-d - 1) = (t + 1 : ℝ) ^ (-d) - (t : ℝ) ^ (-d) := by
      simpa [f] using hξ_eq
    have hξ_pow : ξ ^ (-d - 1) ≤ (t : ℝ) ^ (-d - 1) :=
      Real.rpow_le_rpow_of_nonpos ht_pos hξ_mem.1.le (by linarith)
    have hd_mul : d * ξ ^ (-d - 1) ≤ d * (t : ℝ) ^ (-d - 1) :=
      mul_le_mul_of_nonneg_left hξ_pow hd_pos.le
    have hd_one : d * (t : ℝ) ^ (-d - 1) ≤ (t : ℝ) ^ (-d - 1) := by
      simpa using mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg ht_pos.le _)
    have hexp : (t : ℝ) ^ (-d - 1) ≤ (t : ℝ) ^ (-b - d) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge (by linarith)
    linarith

private lemma polyRecurrence_base_le {s : ℕ → ℝ} {C₁ C₂ C₃ C₄ a b c : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 2 < C₄) (hb₀ : 0 < b)
    (hs_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ s t) {t : ℕ} (ht : 1 ≤ t)
    (htN : t ≤ Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1) :
    s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * (t : ℝ) ^ (-min (a - b) (c - b)) := by
  set d := min (a - b) (c - b)
  set D := polyRecurrenceBound s C₁ C₂ C₃ C₄ b c
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  have ht_ge : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
  have hmem : t ∈ Finset.Icc 1 (Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1) :=
    Finset.mem_Icc.2 ⟨ht, htN⟩
  have hsup : s t * (t : ℝ) ^ c ≤ D := by
    dsimp only [D]
    rw [polyRecurrenceBound_def]
    exact le_add_of_le_of_nonneg (Finset.le_sup' (fun k ↦ s k * (k : ℝ) ^ c) hmem)
      (div_nonneg (add_nonneg hC₂ hC₃) (sub_pos.2 hC₄).le)
  have hdc : d ≤ c := le_trans (min_le_right _ _) (by linarith)
  have hpow : (t : ℝ) ^ d ≤ (t : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le ht_ge hdc
  have hmul_D : s t * (t : ℝ) ^ d ≤ D :=
    le_trans (mul_le_mul_of_nonneg_left hpow (hs_nonneg t ht)) hsup
  have hmul_neg := mul_le_mul_of_nonneg_right hmul_D (Real.rpow_nonneg ht_pos.le (-d))
  have hcancel : s t * (t : ℝ) ^ d * (t : ℝ) ^ (-d) = s t := by
    rw [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  rwa [hcancel] at hmul_neg

private lemma polyRecurrence_step_le {s : ℕ → ℝ} {C₁ C₂ C₃ C₄ a b c : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 2 < C₄) (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    (hd_le : min (a - b) (c - b) ≤ 1) (hs_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ s t)
    (hs_step : ∀ t : ℕ, Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1 ≤ t →
      s (t + 1) ≤
        (1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2) * s t +
          C₂ * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c))
    {t : ℕ} (htN : Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1 ≤ t)
    (ih : s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * (t : ℝ) ^ (-min (a - b) (c - b))) :
    s (t + 1) ≤
      polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * ((t + 1 : ℕ) : ℝ) ^ (-min (a - b) (c - b)) := by
  set d := min (a - b) (c - b)
  set D := polyRecurrenceBound s C₁ C₂ C₃ C₄ b c
  set M := max C₄ (C₁ * C₄ ^ 2)
  have ht1 : 1 ≤ t := le_trans (Nat.le_add_left 1 _) htN
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht1
  have ht_ge : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht1
  have hD_nonneg : 0 ≤ D := polyRecurrenceBound_nonneg hC₂ hC₃ hC₄ (hs_nonneg 1 le_rfl)
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_lt_t : M < (t : ℝ) ^ b := by
    have hlt1 : M ^ (1 / b) < (Nat.floor (M ^ (1 / b)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt2 : M ^ (1 / b) < (t : ℝ) := by
      have htN' : (Nat.floor (M ^ (1 / b)) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast htN
      exact lt_of_lt_of_le hlt1 htN'
    have hlt3 := Real.rpow_lt_rpow (Real.rpow_nonneg hM_pos.le _) hlt2 hb₀
    have hcancel : (M ^ (1 / b)) ^ b = M := by
      rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hb₀.ne', Real.rpow_one]
    rwa [hcancel] at hlt3
  have hC₄_lt : C₄ < (t : ℝ) ^ b := lt_of_le_of_lt (le_max_left _ _) hM_lt_t
  have hC₁C₄_lt : C₁ * C₄ ^ 2 < (t : ℝ) ^ b := lt_of_le_of_lt (le_max_right _ _) hM_lt_t
  have hC₄_tb : C₄ * (t : ℝ) ^ (-b) < 1 := by
    have h1 := mul_lt_mul_of_pos_right hC₄_lt (Real.rpow_pos_of_pos ht_pos (-b))
    have h2 : (t : ℝ) ^ b * (t : ℝ) ^ (-b) = 1 := by
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
    rwa [h2] at h1
  have hquad_le : C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2 ≤ (t : ℝ) ^ (-b) := by
    have h1 := mul_le_mul_of_nonneg_right hC₁C₄_lt.le (Real.rpow_nonneg ht_pos.le (-2 * b))
    have h2 : (t : ℝ) ^ b * (t : ℝ) ^ (-2 * b) = (t : ℝ) ^ (-b) := by
      rw [← Real.rpow_add ht_pos]
      ring_nf
    have h3 : C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2 = C₁ * C₄ ^ 2 * (t : ℝ) ^ (-2 * b) := by
      have hsq : ((t : ℝ) ^ (-b)) ^ 2 = (t : ℝ) ^ (-2 * b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        ring_nf
      calc
        C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2 = C₁ * C₄ ^ 2 * ((t : ℝ) ^ (-b)) ^ 2 := by ring
        _ = C₁ * C₄ ^ 2 * (t : ℝ) ^ (-2 * b) := by rw [hsq]
    linarith
  have hα_nonneg : 0 ≤ 1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2 := by
    have hq_nonneg : 0 ≤ C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2 := mul_nonneg hC₁ (sq_nonneg _)
    linarith
  have hα_le :
      1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2 ≤ 1 - (C₄ - 1) * (t : ℝ) ^ (-b) := by
    linarith
  have hmul_ih :
      (1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2) * s t ≤
        (1 - (C₄ - 1) * (t : ℝ) ^ (-b)) * (D * (t : ℝ) ^ (-d)) := by
    have h1 := mul_le_mul_of_nonneg_left ih hα_nonneg
    have h2 := mul_le_mul_of_nonneg_right hα_le
      (mul_nonneg hD_nonneg (Real.rpow_nonneg ht_pos.le (-d)))
    exact le_trans h1 h2
  have hprod_pow : (t : ℝ) ^ (-b) * (t : ℝ) ^ (-d) = (t : ℝ) ^ (-b - d) := by
    rw [← Real.rpow_add ht_pos]
    ring_nf
  have hmul_expand :
      (1 - (C₄ - 1) * (t : ℝ) ^ (-b)) * (D * (t : ℝ) ^ (-d)) =
        D * (t : ℝ) ^ (-d) - D * (C₄ - 1) * (t : ℝ) ^ (-b - d) := by
    calc
      (1 - (C₄ - 1) * (t : ℝ) ^ (-b)) * (D * (t : ℝ) ^ (-d))
          = D * (t : ℝ) ^ (-d) - D * (C₄ - 1) * ((t : ℝ) ^ (-b) * (t : ℝ) ^ (-d)) := by ring
      _ = D * (t : ℝ) ^ (-d) - D * (C₄ - 1) * (t : ℝ) ^ (-b - d) := by rw [hprod_pow]
  have ha_exp : (t : ℝ) ^ (-a) ≤ (t : ℝ) ^ (-b - d) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge (by have := min_le_left (a - b) (c - b); linarith)
  have hc_exp : (t : ℝ) ^ (-c) ≤ (t : ℝ) ^ (-b - d) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge (by have := min_le_right (a - b) (c - b); linarith)
  have hC₂C₃_le : C₂ + C₃ ≤ D * (C₄ - 2) := by
    have hdiv : (C₂ + C₃) / (C₄ - 2) ≤ D := by
      dsimp only [D]
      rw [polyRecurrenceBound_def]
      exact le_add_of_nonneg_left (sup'_polyRecurrence_nonneg s C₁ C₄ b c (hs_nonneg 1 le_rfl))
    exact (div_le_iff₀ (sub_pos.2 hC₄)).1 hdiv
  have hnoise_le :
      C₂ * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c) ≤ D * (C₄ - 2) * (t : ℝ) ^ (-b - d) := by
    have h2 : C₂ * (t : ℝ) ^ (-a) ≤ C₂ * (t : ℝ) ^ (-b - d) := mul_le_mul_of_nonneg_left ha_exp hC₂
    have h3 : C₃ * (t : ℝ) ^ (-c) ≤ C₃ * (t : ℝ) ^ (-b - d) := mul_le_mul_of_nonneg_left hc_exp hC₃
    have hsum : C₂ * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c) ≤ (C₂ + C₃) * (t : ℝ) ^ (-b - d) := by
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right hC₂C₃_le (Real.rpow_nonneg ht_pos.le (-b - d)))
  have hstep_comb :
      s (t + 1) ≤ D * ((t : ℝ) ^ (-d) - (t : ℝ) ^ (-b - d)) := by
    have hrec := hs_step t htN
    linarith
  have hmvt := mul_le_mul_of_nonneg_left (rpow_neg_sub_le_succ ht1 hb₁ hd_le) hD_nonneg
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  exact le_trans hstep_comb hmvt

/-- Tail-recurrence polynomial contraction bound: if `s t ≥ 0` for all `t ≥ 1` and the contraction
inequality holds for all tail indices `t ≥ Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1` (with
arbitrary real exponents `a, c : ℝ` satisfying `d = min (a - b) (c - b) ≤ 1`), then
`s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * t ^ (-d)` for all `t ≥ 1`. -/
theorem polyRecurrence_tail_le {s : ℕ → ℝ} {C₁ C₂ C₃ C₄ : ℝ} (a : ℝ) {b : ℝ} (c : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 2 < C₄)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) (hd_le : min (a - b) (c - b) ≤ 1)
    (hs_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ s t)
    (hs_step : ∀ t : ℕ, Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1 ≤ t →
      s (t + 1) ≤
        (1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2) * s t +
          C₂ * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c)) :
    ∀ t : ℕ, 1 ≤ t →
      s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * (t : ℝ) ^ (-min (a - b) (c - b)) := by
  set N₀ := Nat.floor (max C₄ (C₁ * C₄ ^ 2) ^ (1 / b)) + 1
  have h_from_N₀ : ∀ t : ℕ, N₀ ≤ t →
      s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * (t : ℝ) ^ (-min (a - b) (c - b)) := by
    intro t htN
    induction t, htN using Nat.le_induction with
    | base =>
      exact polyRecurrence_base_le hC₂ hC₃ hC₄ hb₀ hs_nonneg (Nat.le_add_left 1 _) le_rfl
    | succ k hk ih =>
      exact polyRecurrence_step_le hC₁ hC₂ hC₃ hC₄ hb₀ hb₁ hd_le hs_nonneg hs_step hk ih
  intro t ht
  rcases le_or_gt t N₀ with ht_le | ht_gt
  · exact polyRecurrence_base_le hC₂ hC₃ hC₄ hb₀ hs_nonneg ht ht_le
  · exact h_from_N₀ t ht_gt.le

/-- Polynomial-step contraction recurrence bound: if `s t ≥ 0` and
`s (t + 1) ≤ (1 - C₄ * t ^ (-b) + C₁ * (C₄ * t ^ (-b)) ^ 2) * s t + C₂ * t ^ (-a) + C₃ * t ^ (-c)`
for all `t ≥ 1`, where `0 ≤ C₁, C₂, C₃`, `2 < C₄`, `0 ≤ a`, `0 < b ≤ 1`, `0 ≤ c`, and
`d = min (a - b) (c - b) ≤ 1`, then `s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * t ^ (-d)`
for all `t ≥ 1`. -/
theorem polyRecurrence_le {s : ℕ → ℝ} {C₁ C₂ C₃ C₄ a b c : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 2 < C₄)
    (_ha : 0 ≤ a) (hb₀ : 0 < b) (hb₁ : b ≤ 1) (_hc : 0 ≤ c)
    (hd_le : min (a - b) (c - b) ≤ 1)
    (hs_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ s t)
    (hs_step : ∀ t : ℕ, 1 ≤ t →
      s (t + 1) ≤
        (1 - C₄ * (t : ℝ) ^ (-b) + C₁ * (C₄ * (t : ℝ) ^ (-b)) ^ 2) * s t +
          C₂ * (t : ℝ) ^ (-a) + C₃ * (t : ℝ) ^ (-c)) :
    ∀ t : ℕ, 1 ≤ t →
      s t ≤ polyRecurrenceBound s C₁ C₂ C₃ C₄ b c * (t : ℝ) ^ (-min (a - b) (c - b)) :=
  polyRecurrence_tail_le a c hC₁ hC₂ hC₃ hC₄ hb₀ hb₁ hd_le hs_nonneg
    fun t ht ↦ hs_step t (le_trans (Nat.le_add_left 1 _) ht)

/-- Counterexample showing why the transient cutoff in `Optimization.polyRecurrenceBound` must
include `C₄`: without `C₄` in the `Nat.floor` cutoff, the parameters
`C₁ = 0, C₂ = 1, C₃ = 0, C₄ = 1000, a = 2, b = 1, c = 2` (`d = 1 ≤ 1`) and
`s = [0, 0, 0, 1 / 2991, 0, ...]` satisfy all recurrence hypotheses for `t ≥ 1`, while
`s 3 = 1 / 2991 > 1 / 2994 = (1 / 998) * 3 ^ (-1)`. -/
theorem exists_not_unmaxedPolyRecurrence :
    ∃ s : ℕ → ℝ,
      (∀ t : ℕ, 1 ≤ t → 0 ≤ s t) ∧
      (∀ t : ℕ, 1 ≤ t →
        s (t + 1) ≤
          (1 - 1000 * (t : ℝ) ^ (-(1 : ℝ)) + 0 * (1000 * (t : ℝ) ^ (-(1 : ℝ))) ^ 2) * s t +
            1 * (t : ℝ) ^ (-(2 : ℝ)) + 0 * (t : ℝ) ^ (-(2 : ℝ))) ∧
      ((Finset.Icc 1 (Nat.floor ((0 * (1000 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1)).sup'
          (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ (2 : ℝ)) +
        ((1 : ℝ) + 0) / (1000 - 2)) * (3 : ℝ) ^ (-min ((2 : ℝ) - 1) ((2 : ℝ) - 1)) < s 3 := by
  let s : ℕ → ℝ := fun t ↦ if t = 3 then 1 / 2991 else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro t _
    dsimp only [s]
    split_ifs <;> norm_num
  · intro t ht
    have hpow1 : (t : ℝ) ^ (-(1 : ℝ)) = (t : ℝ)⁻¹ := Real.rpow_neg_one (t : ℝ)
    have hpow2 : (t : ℝ) ^ (-(2 : ℝ)) = ((t : ℝ) ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg t),
        Real.rpow_natCast]
    rw [hpow1, hpow2]
    rcases eq_or_ne t 1 with rfl | ht1
    · norm_num [s]
    rcases eq_or_ne t 2 with rfl | ht2
    · norm_num [s]
    rcases eq_or_ne t 3 with rfl | ht3
    · norm_num [s]
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
    have hne1 : t + 1 ≠ 3 := by omega
    simp only [s, ht3, hne1, ↓reduceIte, mul_zero, zero_add]
    positivity
  · have hfloor_le : Nat.floor ((0 * (1000 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1 ≤ 1 := by
      have h0 : (0 * (1000 : ℝ) ^ 2) ^ (1 / (1 : ℝ)) = 0 := by norm_num
      rw [h0, Nat.floor_zero]
    have hsup : (Finset.Icc 1 (Nat.floor ((0 * (1000 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1)).sup'
        (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ (2 : ℝ)) = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hsk : s k = 0 := ite_eq_right_iff.2 (by omega)
        rw [hsk, zero_mul]
      · have hmem : 1 ∈ Finset.Icc 1 (Nat.floor ((0 * (1000 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1) :=
          Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_left 1 _⟩
        have hle := Finset.le_sup' (fun k ↦ s k * (k : ℝ) ^ (2 : ℝ)) hmem
        exact le_trans (by simp [s]) hle
    rw [hsup]
    have h3 : (3 : ℝ) ^ (-min ((2 : ℝ) - 1) ((2 : ℝ) - 1)) = 1 / 3 := by
      rw [show (-min ((2 : ℝ) - 1) ((2 : ℝ) - 1)) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
      norm_num
    rw [h3]
    norm_num [s]

/-- Sharpness counterexample for `Optimization.polyRecurrence_le` when `min (a - b) (c - b) > 1`:
with `C₁ = 0, C₂ = 1, C₃ = 0, C₄ = 5 / 2, a = 5, b = 1, c = 5` (`d = 4 > 1`), there exists a
nonnegative sequence `s` satisfying the step recurrence for all `t ≥ 1` while violating the
`O(t ^ (-4))` bound at `t = 6`. -/
theorem exists_not_polyRecurrence_of_gt_one :
    ∃ s : ℕ → ℝ,
      (∀ t : ℕ, 1 ≤ t → 0 ≤ s t) ∧
      (∀ t : ℕ, 1 ≤ t →
        s (t + 1) ≤
          (1 - (5 / 2 : ℝ) * (t : ℝ) ^ (-(1 : ℝ)) +
            0 * ((5 / 2 : ℝ) * (t : ℝ) ^ (-(1 : ℝ))) ^ 2) * s t +
            1 * (t : ℝ) ^ (-(5 : ℝ)) + 0 * (t : ℝ) ^ (-(5 : ℝ))) ∧
      polyRecurrenceBound s 0 1 0 (5 / 2) 1 5 * (6 : ℝ) ^ (-(4 : ℝ)) < s 6 := by
  let s : ℕ → ℝ := fun t ↦
    if t = 4 then 1 / 243
    else if t = 5 then 1 / 648 + 1 / 1024
    else if t = 6 then 1 / 1296 + 1 / 2048 + 1 / 3125
    else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro t _
    dsimp only [s]
    split_ifs <;> norm_num
  · intro t ht
    have hpow1 : (t : ℝ) ^ (-(1 : ℝ)) = (t : ℝ)⁻¹ := Real.rpow_neg_one (t : ℝ)
    have hpow5 : (t : ℝ) ^ (-(5 : ℝ)) = ((t : ℝ) ^ 5)⁻¹ := by
      rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg t),
        Real.rpow_natCast]
    rw [hpow1, hpow5]
    rcases eq_or_ne t 1 with rfl | ht1
    · norm_num [s]
    rcases eq_or_ne t 2 with rfl | ht2
    · norm_num [s]
    rcases eq_or_ne t 3 with rfl | ht3
    · norm_num [s]
    rcases eq_or_ne t 4 with rfl | ht4
    · norm_num [s]
    rcases eq_or_ne t 5 with rfl | ht5
    · norm_num [s]
    rcases eq_or_ne t 6 with rfl | ht6
    · norm_num [s]
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
    have h4a : t ≠ 4 := ht4
    have h5a : t ≠ 5 := ht5
    have h6a : t ≠ 6 := ht6
    have h4b : t + 1 ≠ 4 := by omega
    have h5b : t + 1 ≠ 5 := by omega
    have h6b : t + 1 ≠ 6 := by omega
    have hs_t : s t = 0 := by simp only [s, h4a, h5a, h6a, ↓reduceIte]
    have hs_t1 : s (t + 1) = 0 := by simp only [s, h4b, h5b, h6b, ↓reduceIte]
    rw [hs_t, hs_t1]
    simp only [mul_zero, zero_add]
    positivity
  · rw [polyRecurrenceBound_def]
    have hfloor_le :
        Nat.floor (max (5 / 2 : ℝ) (0 * (5 / 2 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1 ≤ 3 := by
      have hmax : max (5 / 2 : ℝ) (0 * (5 / 2 : ℝ) ^ 2) ^ (1 / (1 : ℝ)) = 5 / 2 := by norm_num
      rw [hmax]
      have hf : Nat.floor (5 / 2 : ℝ) = 2 := by
        rw [Nat.floor_eq_iff (by norm_num)]
        norm_num
      omega
    have hsup :
        (Finset.Icc 1 (Nat.floor (max (5 / 2 : ℝ) (0 * (5 / 2 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1)).sup'
          (Finset.nonempty_Icc.2 (Nat.succ_pos _)) (fun k ↦ s k * (k : ℝ) ^ (5 : ℝ)) = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk4 : k ≠ 4 := by omega
        have hk5 : k ≠ 5 := by omega
        have hk6 : k ≠ 6 := by omega
        have hsk : s k = 0 := by simp only [s, hk4, hk5, hk6, ↓reduceIte]
        rw [hsk, zero_mul]
      · have hmem :
            1 ∈ Finset.Icc 1
              (Nat.floor (max (5 / 2 : ℝ) (0 * (5 / 2 : ℝ) ^ 2) ^ (1 / (1 : ℝ))) + 1) :=
          Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_left 1 _⟩
        have hle := Finset.le_sup' (fun k ↦ s k * (k : ℝ) ^ (5 : ℝ)) hmem
        exact le_trans (by simp [s]) hle
    rw [hsup]
    have h6 : (6 : ℝ) ^ (-(4 : ℝ)) = 1 / 1296 := by
      rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [h6]
    norm_num [s]

end PolyRecurrence

/-! ### Exponentially weighted moving-average weights and extrapolation identities -/

section EwmaWeights

/-- Exponentially weighted moving-average (EWMA) weight assigned to index `k` at horizon `t` for
step-size sequence `β : ℕ → ℝ`, given by `β k * ∏ i ∈ Finset.Icc (k + 1) t, (1 - β i)` for
`k ≤ t` and `0` otherwise. -/
noncomputable def ewmaWeight (β : ℕ → ℝ) (k t : ℕ) : ℝ :=
  if k ≤ t then β k * ∏ i ∈ Finset.Icc (k + 1) t, (1 - β i) else 0

/-- Defining formula for `Optimization.ewmaWeight`. -/
theorem ewmaWeight_def (β : ℕ → ℝ) (k t : ℕ) :
    ewmaWeight β k t =
      if k ≤ t then β k * ∏ i ∈ Finset.Icc (k + 1) t, (1 - β i) else 0 :=
  rfl

/-- Diagonal evaluation `Optimization.ewmaWeight β t t = β t`. -/
@[simp, grind =]
theorem ewmaWeight_self (β : ℕ → ℝ) (t : ℕ) : ewmaWeight β t t = β t := by
  rw [ewmaWeight_def]
  split_ifs with h
  · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
  · exact absurd le_rfl h

/-- Step-advance multiplicative update for `Optimization.ewmaWeight` when `k ≤ t`. -/
theorem ewmaWeight_succ_of_le (β : ℕ → ℝ) {k t : ℕ} (hkt : k ≤ t) :
    ewmaWeight β k (t + 1) = (1 - β (t + 1)) * ewmaWeight β k t := by
  rw [ewmaWeight_def, ewmaWeight_def,
    ite_eq_left_iff.2 (fun h ↦ absurd (Nat.le_succ_of_le hkt) h),
    ite_eq_left_iff.2 (fun h ↦ absurd hkt h)]
  have hIcc : Finset.Icc (k + 1) (t + 1) = insert (t + 1) (Finset.Icc (k + 1) t) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : t + 1 ∉ Finset.Icc (k + 1) t := by simp
  rw [hIcc, Finset.prod_insert hnot]
  ring

/-- Vanishing of `Optimization.ewmaWeight β k t` when `t < k`. -/
@[simp, grind =]
theorem ewmaWeight_of_gt (β : ℕ → ℝ) {k t : ℕ} (hkt : t < k) : ewmaWeight β k t = 0 := by
  rw [ewmaWeight_def]
  split_ifs with h
  · omega
  · rfl

/-- Nonnegativity of `Optimization.ewmaWeight β k t` when `0 ≤ β i ≤ 1` for all `i`. -/
theorem ewmaWeight_nonneg {β : ℕ → ℝ} (hβ₀ : ∀ i, 0 ≤ β i) (hβ₁ : ∀ i, β i ≤ 1) (k t : ℕ) :
    0 ≤ ewmaWeight β k t := by
  rw [ewmaWeight_def]
  split_ifs
  · exact mul_nonneg (hβ₀ k) (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hβ₁ i))
  · exact le_rfl

private lemma sum_Icc_ewmaWeight (β : ℕ → ℝ) (m t : ℕ) :
    ∑ k ∈ Finset.Icc m t, ewmaWeight β k t = 1 - ∏ i ∈ Finset.Icc m t, (1 - β i) := by
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [ewmaWeight_self]
    · have hemp : Finset.Icc m 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
  | succ t ih =>
    rcases le_or_gt m (t + 1) with hm | hm
    · have hIcc : Finset.Icc m (t + 1) = insert (t + 1) (Finset.Icc m t) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : t + 1 ∉ Finset.Icc m t := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.prod_insert hnot, ewmaWeight_self]
      have hsum :
          ∑ k ∈ Finset.Icc m t, ewmaWeight β k (t + 1) =
            ∑ k ∈ Finset.Icc m t, (1 - β (t + 1)) * ewmaWeight β k t := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact ewmaWeight_succ_of_le β (Finset.mem_Icc.1 hk).2
      rw [hsum, ← Finset.mul_sum, ih]
      ring
    · have hemp : Finset.Icc m (t + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]

/-- Sum of `Optimization.ewmaWeight β k t` over `k ∈ Finset.Icc 1 t`. -/
theorem sum_Icc_one_ewmaWeight (β : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, ewmaWeight β k t = 1 - ∏ i ∈ Finset.Icc 1 t, (1 - β i) :=
  sum_Icc_ewmaWeight β 1 t

/-- Sum of `Optimization.ewmaWeight β k t` over `k ∈ Finset.Icc 0 t`. -/
theorem sum_Icc_zero_ewmaWeight (β : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 0 t, ewmaWeight β k t = 1 - ∏ i ∈ Finset.Icc 0 t, (1 - β i) :=
  sum_Icc_ewmaWeight β 0 t

/-- When `β 0 = 1`, the EWMA weights over `Finset.Icc 0 t` sum to `1`. -/
theorem sum_Icc_zero_ewmaWeight_eq_one {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (t : ℕ) :
    ∑ k ∈ Finset.Icc 0 t, ewmaWeight β k t = 1 := by
  rw [sum_Icc_zero_ewmaWeight]
  have hprod : ∏ i ∈ Finset.Icc 0 t, (1 - β i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le t⟩) (by simp [hβ₀])
  rw [hprod, sub_zero]

/-- Algebraic equivalence between an extrapolated point `w = (1 - 1 / β) • x₀ + (1 / β) • x₁`
(`β ≠ 0`) and the convex/affine combination `x₁ = (1 - β) • x₀ + β • w`, together with the
extrapolation offset identity `w - x₁ = (1 / β - 1) • (x₁ - x₀)`. -/
theorem extrapolate_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E] {β : ℝ} (hβ : β ≠ 0)
    (x₀ x₁ w : E) (hw : w = (1 - 1 / β) • x₀ + (1 / β) • x₁) :
    x₁ = (1 - β) • x₀ + β • w ∧ w - x₁ = (1 / β - 1) • (x₁ - x₀) := by
  refine ⟨?_, ?_⟩
  · rw [hw, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have ha : 1 - β + β * (1 - 1 / β) = 0 := by
      field_simp
      ring
    have hb : β * (1 / β) = 1 := mul_one_div_cancel hβ
    rw [ha, hb, zero_smul, one_smul, zero_add]
  · simp only [hw, sub_smul, one_smul, smul_sub]
    abel

/-- Closed-form EWMA sum representation for a first-order smoothing recurrence: if `y 1 = 0` and
`y (t + 1) = (1 - β t) • y t + β t • u (t + 1)` for all `t ≥ 1`, then
`y (t + 1) = ∑ k ∈ Finset.Icc 1 t, ewmaWeight β k t • u (k + 1)` for all `t ≥ 1`. -/
theorem ewma_recurrence_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (y u : ℕ → E) (hy₁ : y 1 = 0)
    (hrec : ∀ t : ℕ, 1 ≤ t → y (t + 1) = (1 - β t) • y t + β t • u (t + 1)) :
    ∀ t : ℕ, 1 ≤ t → y (t + 1) = ∑ k ∈ Finset.Icc 1 t, ewmaWeight β k t • u (k + 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [hrec 1 le_rfl, hy₁, smul_zero, zero_add]
    simp [ewmaWeight_self]
  | succ k hk ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [hrec (k + 1) hk1, ih, Finset.smul_sum]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ewmaWeight_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_smul, ewmaWeight_succ_of_le β (Finset.mem_Icc.1 hj).2]

end EwmaWeights

/-! ### Dyadic-tail polynomial sum bounds -/

section DyadicSum

/-- Lower bound `(T : ℝ) / 2 ≤ ((Finset.Icc (T / 2) T).card : ℝ)` for `2 ≤ T`. -/
theorem card_Icc_half_ge {T : ℕ} (hT : 2 ≤ T) :
    (T : ℝ) / 2 ≤ ((Finset.Icc (T / 2) T).card : ℝ) := by
  rw [Nat.card_Icc]
  have hpos : 0 < T / 2 := Nat.div_pos hT (by norm_num)
  have hnat : T ≤ 2 * (T + 1 - T / 2) := by omega
  have hreal : (T : ℝ) ≤ 2 * ((T + 1 - T / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- Upper bound `((Finset.Icc (T / 2) T).card : ℝ) ≤ (T : ℝ)` for `2 ≤ T`. -/
theorem card_Icc_half_le {T : ℕ} (hT : 2 ≤ T) :
    ((Finset.Icc (T / 2) T).card : ℝ) ≤ (T : ℝ) := by
  rw [Nat.card_Icc]
  have hnat : T + 1 - T / 2 ≤ T := by omega
  exact_mod_cast hnat

private lemma sum_Icc_rpow_le_of_lower {a T : ℕ} (ha : 1 ≤ a) (hT : 1 ≤ T)
    {c : ℝ} (hc_pos : 0 < c) (hlower : ∀ t ∈ Finset.Icc a T, (T : ℝ) / c ≤ (t : ℝ)) (p : ℝ) :
    ∑ t ∈ Finset.Icc a T, (t : ℝ) ^ p ≤ max 1 (c ^ (-p)) * (T : ℝ) ^ (p + 1) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hterm : ∀ t ∈ Finset.Icc a T, (t : ℝ) ^ p ≤ max 1 (c ^ (-p)) * (T : ℝ) ^ p := by
    intro t ht
    have ht_mem := Finset.mem_Icc.1 ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (le_trans ha ht_mem.1)
    have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 ht_mem.2
    rcases le_or_gt 0 p with hp | hp
    · have hp1 : (t : ℝ) ^ p ≤ (T : ℝ) ^ p := Real.rpow_le_rpow ht_pos.le ht_le hp
      have hp2 : (T : ℝ) ^ p ≤ max 1 (c ^ (-p)) * (T : ℝ) ^ p := by
        simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (c ^ (-p)))
          (Real.rpow_nonneg hT_pos.le p)
      exact le_trans hp1 hp2
    · have hdiv_pos : 0 < (T : ℝ) / c := div_pos hT_pos hc_pos
      have hp1 : (t : ℝ) ^ p ≤ ((T : ℝ) / c) ^ p :=
        Real.rpow_le_rpow_of_nonpos hdiv_pos (hlower t ht) hp.le
      have hdiv_eq : ((T : ℝ) / c) ^ p = c ^ (-p) * (T : ℝ) ^ p := by
        rw [Real.div_rpow hT_pos.le hc_pos.le, Real.rpow_neg hc_pos.le, div_eq_mul_inv, mul_comm]
      have hp2 : c ^ (-p) * (T : ℝ) ^ p ≤ max 1 (c ^ (-p)) * (T : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (le_max_right 1 (c ^ (-p))) (Real.rpow_nonneg hT_pos.le p)
      exact le_trans (by rwa [hdiv_eq] at hp1) hp2
  have hsum :
      ∑ t ∈ Finset.Icc a T, (t : ℝ) ^ p ≤
        ((Finset.Icc a T).card : ℝ) * (max 1 (c ^ (-p)) * (T : ℝ) ^ p) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.Icc a T) _ _ hterm
  have hcard : ((Finset.Icc a T).card : ℝ) ≤ (T : ℝ) := by
    rw [Nat.card_Icc]
    have hnat : T + 1 - a ≤ T := by omega
    exact_mod_cast hnat
  have hrhs_nonneg : 0 ≤ max 1 (c ^ (-p)) * (T : ℝ) ^ p :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hT_pos.le p)
  have hmul :
      ((Finset.Icc a T).card : ℝ) * (max 1 (c ^ (-p)) * (T : ℝ) ^ p) ≤
        (T : ℝ) * (max 1 (c ^ (-p)) * (T : ℝ) ^ p) :=
    mul_le_mul_of_nonneg_right hcard hrhs_nonneg
  have hpow : (T : ℝ) * (max 1 (c ^ (-p)) * (T : ℝ) ^ p) =
      max 1 (c ^ (-p)) * (T : ℝ) ^ (p + 1) := by
    have hT1 : (T : ℝ) * (T : ℝ) ^ p = (T : ℝ) ^ (p + 1) := by
      nth_rw 1 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, add_comm]
    calc
      (T : ℝ) * (max 1 (c ^ (-p)) * (T : ℝ) ^ p)
          = max 1 (c ^ (-p)) * ((T : ℝ) * (T : ℝ) ^ p) := by ring
      _ = max 1 (c ^ (-p)) * (T : ℝ) ^ (p + 1) := by rw [hT1]
  exact le_trans hsum (by rwa [hpow] at hmul)

/-- Dyadic-tail polynomial sum bound over `Finset.Icc (T / 2) T` for all `2 ≤ T` and `p : ℝ`:
`∑ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤ max 1 (3 ^ (-p)) * (T : ℝ) ^ (p + 1)`.
For odd `T` (such as `T = 3`), `T / 2 = (T - 1) / 2 ≥ T / 3`, making `3 ^ (-p)` the tight
base for negative exponents `p < 0`. -/
theorem sum_Icc_half_rpow_le (p : ℝ) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤ max 1 (3 ^ (-p)) * (T : ℝ) ^ (p + 1) := by
  refine sum_Icc_rpow_le_of_lower (by omega) (by omega) (by norm_num) ?_ p
  intro t ht
  have ht_mem := Finset.mem_Icc.1 ht
  have hnat : T ≤ 3 * t := by omega
  have hreal : (T : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hnat
  linarith

/-- Dyadic-tail polynomial sum bound over the ceiling-half interval `Finset.Icc ((T + 1) / 2) T`
for all `1 ≤ T` and `p : ℝ`, achieving the sharp `max 1 (2 ^ (-p))` constant. -/
theorem sum_Icc_ceil_half_rpow_le (p : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc ((T + 1) / 2) T, (t : ℝ) ^ p ≤ max 1 (2 ^ (-p)) * (T : ℝ) ^ (p + 1) := by
  refine sum_Icc_rpow_le_of_lower (by omega) hT (by norm_num) ?_ p
  intro t ht
  have ht_mem := Finset.mem_Icc.1 ht
  have hnat : T ≤ 2 * t := by omega
  have hreal : (T : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hnat
  linarith

/-- Dyadic-tail polynomial sum bound over `Finset.Icc (T / 2) T` with the `max 1 (2 ^ (-p))`
constant when `T` is even and `2 ≤ T`. -/
theorem sum_Icc_half_rpow_le_of_even (p : ℝ) {T : ℕ} (hT : 2 ≤ T) (hTeven : Even T) :
    ∑ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤ max 1 (2 ^ (-p)) * (T : ℝ) ^ (p + 1) := by
  obtain ⟨k, rfl⟩ := hTeven
  refine sum_Icc_rpow_le_of_lower (by omega) (by omega) (by norm_num) ?_ p
  intro t ht
  have ht_mem := Finset.mem_Icc.1 ht
  have hnat : k + k ≤ 2 * t := by omega
  have hreal : ((k + k : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hnat
  linarith

/-- Dyadic-tail polynomial sum bound over `Finset.Icc (T / 2) T` with `max 1 (2 ^ (-p))` when
`0 ≤ p` and `2 ≤ T`. -/
theorem sum_Icc_half_rpow_le_of_nonneg {p : ℝ} (hp : 0 ≤ p) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤ max 1 (2 ^ (-p)) * (T : ℝ) ^ (p + 1) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum : ∑ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤ (T : ℝ) ^ (p + 1) := by
    have hterm : ∀ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤ (T : ℝ) ^ p := fun t ht ↦
      Real.rpow_le_rpow (Nat.cast_nonneg t) (Nat.cast_le.2 (Finset.mem_Icc.1 ht).2) hp
    have h1 : ∑ t ∈ Finset.Icc (T / 2) T, (t : ℝ) ^ p ≤
        ((Finset.Icc (T / 2) T).card : ℝ) * (T : ℝ) ^ p := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.Icc (T / 2) T) _ _ hterm
    have h2 : ((Finset.Icc (T / 2) T).card : ℝ) * (T : ℝ) ^ p ≤ (T : ℝ) * (T : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right (card_Icc_half_le hT) (Real.rpow_nonneg hT_pos.le p)
    have h3 : (T : ℝ) * (T : ℝ) ^ p = (T : ℝ) ^ (p + 1) := by
      nth_rw 1 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, add_comm]
    exact le_trans h1 (by rwa [h3] at h2)
  have hmax : (T : ℝ) ^ (p + 1) ≤ max 1 (2 ^ (-p)) * (T : ℝ) ^ (p + 1) := by
    simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 ^ (-p)))
      (Real.rpow_nonneg hT_pos.le (p + 1))
  exact le_trans hsum hmax

/-- Witness showing that for odd `T = 3` and `p = -2`, the floor-half dyadic sum
`∑ t ∈ Finset.Icc (3 / 2) 3, (t : ℝ) ^ (-2 : ℝ) = 49 / 36` strictly exceeds
`max 1 (2 ^ (-(-2 : ℝ))) * (3 : ℝ) ^ (-2 + 1) = 4 / 3`, demonstrating why
`Optimization.sum_Icc_half_rpow_le` requires `3 ^ (-p)` rather than `2 ^ (-p)` on
`Finset.Icc (T / 2) T`. -/
theorem exists_not_sum_Icc_half_rpow_le_two :
    max 1 ((2 : ℝ) ^ (-(-(2 : ℝ)))) * (3 : ℝ) ^ (-(2 : ℝ) + 1) <
      ∑ t ∈ Finset.Icc (3 / 2 : ℕ) 3, (t : ℝ) ^ (-(2 : ℝ)) := by
  have hIcc : Finset.Icc (3 / 2 : ℕ) (3 : ℕ) = {1, 2, 3} := by decide
  rw [hIcc]
  have hpow : ∀ n : ℕ, ((n : ℝ) ^ (-(2 : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
      Real.rpow_natCast]
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, hpow]
  have h2 : (2 : ℝ) ^ (-(-(2 : ℝ))) = 4 := by norm_num
  have h3 : (3 : ℝ) ^ (-(2 : ℝ) + 1) = 1 / 3 := by
    rw [show (-(2 : ℝ) + 1) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  rw [h2, h3]
  norm_num

end DyadicSum

end Optimization
