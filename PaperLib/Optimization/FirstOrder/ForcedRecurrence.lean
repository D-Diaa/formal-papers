/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# Forced Scalar Linear Recurrences and Coupled Invariant Boxes

Discrete-time forced (non-autonomous) scalar linear recurrence inequalities and coupled two-sequence
invariant-box bounds over `ℝ`:

1. **Duhamel / variation-of-constants inequality bounds**: unrolling
   `Y (k + 1) ≤ r * Y k + f k` (`0 ≤ r`) from time `0` and from an arbitrary entry time `t₀ ≤ t`,
   in both forward (`r ^ (t - 1 - k) * f k`) and reflected (`r ^ k * f (t - 1 - k)`) convolution
   forms.
2. **Constant-forcing affine recurrences (`Y (k + 1) ≤ r * Y k + c`)**: finite geometric-sum
   bound (`0 ≤ r`), subcritical steady-state bound `r ^ t * Y 0 + c / (1 - r)` (`0 ≤ r < 1`,
   `0 ≤ c`) from time `0` and from `t₀`, and the step-size specialization `r = 1 - α` (`0 < α ≤ 1`).
3. **Exponentially-decaying forcing recurrences (`Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k`)**:
   bilinear power-convolution bound, unified `max r₁ r₂` bound
   `r₁ ^ t * Y 0 + c * t * (max r₁ r₂) ^ (t - 1)` valid for all `t : ℕ` (including `t = 0`),
   shifted version from `t₀`, and convergence `Y t → 0` when `0 ≤ Y t`, `0 ≤ r₁ < 1`, `0 ≤ r₂ < 1`,
   and `0 ≤ c`.
4. **Multi-forcing recurrences**: simultaneous constant and two exponential forcing terms
   `Y (t + 1) ≤ r₀ * Y t + c₀ + c₁ * r₁ ^ t + c₂ * r₂ ^ t` (`0 ≤ r₀ < 1`).
5. **Coupled 2-sequence invariant boxes**: inductive invariance `A t ≤ R` and `B t ≤ b * R` for
   `t ≥ t₀` under time-varying coefficients bounded in `[0, a]` and `[0, qStar]`, finite-prefix plus
   tail boundedness (`bddAbove_of_forall_ge_le`), and global `BddAbove (Set.range ·)` guarantees.
6. **Sharpness counterexamples and private witnesses**: unboundedness counterexample at `r = 1` and
   non-convergence counterexamples at `r₁ = 1` and `r₂ = 1`, together with private non-vacuity
   witnesses (an exact equality witness for the exponential forcing bound at `r₁ = r₂ = 1 / 2` and
   a concrete time-varying coupled invariant-box witness with nonzero forcing).

## Main declarations

- **Duhamel / inhomogeneous linear recurrences**:
  `PaperLib.Optimization.linear_inhomog_recurrence_le`,
  `PaperLib.Optimization.linear_inhomog_recurrence_le_rev`,
  `PaperLib.Optimization.linear_inhomog_recurrence_le_from`.
- **Constant-forcing affine recurrences**: `PaperLib.Optimization.affine_recurrence_le_sum`,
  `PaperLib.Optimization.affine_recurrence_le_div`,
  `PaperLib.Optimization.affine_recurrence_le_div_from`,
  `PaperLib.Optimization.linear_forced_const_le_div`.
- **Exponentially-decaying forcing recurrences**:
  `PaperLib.Optimization.exp_forced_recurrence_le_sum`,
  `PaperLib.Optimization.exp_forced_recurrence_le`,
  `PaperLib.Optimization.exp_forced_recurrence_le_from`,
  `PaperLib.Optimization.exp_forced_recurrence_tendsto_zero`.
- **Multi-forcing recurrences**: `PaperLib.Optimization.multi_exp_forced_recurrence_le`.
- **Coupled invariant boxes and global boundedness**:
  `PaperLib.Optimization.coupled_linear_invariant_box`,
  `PaperLib.Optimization.bddAbove_of_forall_ge_le`,
  `PaperLib.Optimization.coupled_linear_invariant_box_bddAbove`.
- **Sharpness counterexamples**:
  `PaperLib.Optimization.exists_affine_recurrence_unbounded_of_rate_one`,
  `PaperLib.Optimization.exists_exp_forced_recurrence_not_tendsto_zero_of_rate_one`.

## References

- S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005,
  `doi:10.1007/0-387-27602-5`.
- S. Sastry, *Nonlinear Systems: Analysis, Stability, and Control*, Springer, 1999,
  `doi:10.1007/978-1-4757-3108-8`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
-/

public section

namespace PaperLib.Optimization

open Filter

/-! ### 1. Duhamel / inhomogeneous linear recurrence bounds -/

private lemma sum_range_reflect_pair (g : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range t, g (t - 1 - k) k = ∑ k ∈ Finset.range t, g k (t - 1 - k) := by
  rw [← Finset.sum_range_reflect (fun k ↦ g k (t - 1 - k)) t]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  rw [show t - 1 - (t - 1 - k) = k by omega]

/-- Forward Duhamel (variation-of-constants) inequality for a scalar inhomogeneous linear
recurrence: if `0 ≤ r` and `Y (k + 1) ≤ r * Y k + f k` for all `k`, then for every `t : ℕ`,
`Y t ≤ r ^ t * Y 0 + ∑ k ∈ Finset.range t, r ^ (t - 1 - k) * f k`. -/
theorem linear_inhomog_recurrence_le {Y f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hrec : ∀ k, Y (k + 1) ≤ r * Y k + f k) (t : ℕ) :
    Y t ≤ r ^ t * Y 0 + ∑ k ∈ Finset.range t, r ^ (t - 1 - k) * f k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : r * Y t ≤ r * (r ^ t * Y 0 + ∑ k ∈ Finset.range t, r ^ (t - 1 - k) * f k) :=
      mul_le_mul_of_nonneg_left ih hr
    have hstep := hrec t
    have hsum : r * (∑ k ∈ Finset.range t, r ^ (t - 1 - k) * f k) + f t =
        ∑ k ∈ Finset.range (t + 1), r ^ (t + 1 - 1 - k) * f k := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      refine congrArg (· + f t) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hkt : k < t := Finset.mem_range.mp hk
      rw [← mul_assoc, ← pow_succ', show t - 1 - k + 1 = t - k by omega]
    calc Y (t + 1) ≤ r * Y t + f t := hstep
      _ ≤ r * (r ^ t * Y 0 + ∑ k ∈ Finset.range t, r ^ (t - 1 - k) * f k) + f t := by linarith
      _ = r ^ (t + 1) * Y 0 + (r * (∑ k ∈ Finset.range t, r ^ (t - 1 - k) * f k) + f t) := by
          ring
      _ = r ^ (t + 1) * Y 0 + ∑ k ∈ Finset.range (t + 1), r ^ (t + 1 - 1 - k) * f k := by
          rw [hsum]

/-- Reflected Duhamel (variation-of-constants) inequality for a scalar inhomogeneous linear
recurrence: if `0 ≤ r` and `Y (k + 1) ≤ r * Y k + f k` for all `k`, then for every `t : ℕ`,
`Y t ≤ r ^ t * Y 0 + ∑ k ∈ Finset.range t, r ^ k * f (t - 1 - k)`. -/
theorem linear_inhomog_recurrence_le_rev {Y f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hrec : ∀ k, Y (k + 1) ≤ r * Y k + f k) (t : ℕ) :
    Y t ≤ r ^ t * Y 0 + ∑ k ∈ Finset.range t, r ^ k * f (t - 1 - k) := by
  have hbase := linear_inhomog_recurrence_le hr hrec t
  rwa [sum_range_reflect_pair (fun a b ↦ r ^ a * f b) t] at hbase

/-- Shifted Duhamel (variation-of-constants) inequality starting at `t₀`: if `0 ≤ r` and
`Y (k + 1) ≤ r * Y k + f k` for all `k ≥ t₀`, then for every `t ≥ t₀`,
`Y t ≤ r ^ (t - t₀) * Y t₀ + ∑ k ∈ Finset.range (t - t₀), r ^ ((t - t₀) - 1 - k) * f (t₀ + k)`. -/
theorem linear_inhomog_recurrence_le_from {Y f : ℕ → ℝ} {r : ℝ} {t₀ t : ℕ} (hr : 0 ≤ r)
    (hrec : ∀ k ≥ t₀, Y (k + 1) ≤ r * Y k + f k) (ht : t₀ ≤ t) :
    Y t ≤ r ^ (t - t₀) * Y t₀ +
      ∑ k ∈ Finset.range (t - t₀), r ^ ((t - t₀) - 1 - k) * f (t₀ + k) := by
  have hshift := linear_inhomog_recurrence_le (Y := fun n ↦ Y (t₀ + n))
    (f := fun n ↦ f (t₀ + n)) hr (fun n ↦ by
      simpa only [add_assoc] using hrec (t₀ + n) (Nat.le_add_right t₀ n)) (t - t₀)
  simpa only [add_zero, Nat.add_sub_of_le ht] using hshift

/-! ### 2. Constant-forcing affine recurrences -/

private lemma sum_range_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, r ^ k ≤ 1 / (1 - r) := by
  have hne : r ≠ 1 := ne_of_lt hr1
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hne]
  have hpow : 0 ≤ r ^ t := pow_nonneg hr0 t
  have hrewrite : (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) := by
    have hrsub : r - 1 = -(1 - r) := by ring
    rw [hrsub, div_neg, neg_div', neg_sub]
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- Finite geometric-sum bound for a constant-forcing affine recurrence: if `0 ≤ r` and
`Y (k + 1) ≤ r * Y k + c` for all `k`, then for every `t : ℕ`,
`Y t ≤ r ^ t * Y 0 + c * ∑ k ∈ Finset.range t, r ^ k`. -/
theorem affine_recurrence_le_sum {Y : ℕ → ℝ} {r c : ℝ} (hr : 0 ≤ r)
    (hrec : ∀ k, Y (k + 1) ≤ r * Y k + c) (t : ℕ) :
    Y t ≤ r ^ t * Y 0 + c * ∑ k ∈ Finset.range t, r ^ k := by
  have hbase := linear_inhomog_recurrence_le_rev hr hrec t
  refine hbase.trans_eq ?_
  rw [Finset.mul_sum]
  exact congrArg (r ^ t * Y 0 + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Subcritical steady-state bound for a constant-forcing affine recurrence: if `0 ≤ r`, `r < 1`,
`0 ≤ c`, and `Y (k + 1) ≤ r * Y k + c` for all `k`, then for every `t : ℕ`,
`Y t ≤ r ^ t * Y 0 + c / (1 - r)`. -/
theorem affine_recurrence_le_div {Y : ℕ → ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hrec : ∀ k, Y (k + 1) ≤ r * Y k + c) (t : ℕ) :
    Y t ≤ r ^ t * Y 0 + c / (1 - r) := by
  have hsum := affine_recurrence_le_sum hr0 hrec t
  have hgeom := mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hr0 hr1 t) hc
  rw [mul_one_div] at hgeom
  linarith

/-- Shifted subcritical steady-state bound for a constant-forcing affine recurrence starting at
`t₀`: if `0 ≤ r`, `r < 1`, `0 ≤ c`, and `Y (k + 1) ≤ r * Y k + c` for all `k ≥ t₀`, then for every
`t ≥ t₀`, `Y t ≤ r ^ (t - t₀) * Y t₀ + c / (1 - r)`. -/
theorem affine_recurrence_le_div_from {Y : ℕ → ℝ} {r c : ℝ} {t₀ t : ℕ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hc : 0 ≤ c) (hrec : ∀ k ≥ t₀, Y (k + 1) ≤ r * Y k + c) (ht : t₀ ≤ t) :
    Y t ≤ r ^ (t - t₀) * Y t₀ + c / (1 - r) := by
  have hshift := affine_recurrence_le_div (Y := fun n ↦ Y (t₀ + n)) hr0 hr1 hc
    (fun n ↦ by simpa only [add_assoc] using hrec (t₀ + n) (Nat.le_add_right t₀ n)) (t - t₀)
  simpa only [add_zero, Nat.add_sub_of_le ht] using hshift

/-- Step-size specialization of `PaperLib.Optimization.affine_recurrence_le_div` with `r = 1 - α`:
if `0 < α`, `α ≤ 1`, `0 ≤ c`, and `Y (k + 1) ≤ (1 - α) * Y k + c` for all `k`, then for every
`t : ℕ`, `Y t ≤ (1 - α) ^ t * Y 0 + c / α`. -/
theorem linear_forced_const_le_div {Y : ℕ → ℝ} {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 ≤ c) (hrec : ∀ k, Y (k + 1) ≤ (1 - α) * Y k + c) (t : ℕ) :
    Y t ≤ (1 - α) ^ t * Y 0 + c / α := by
  have hdiv := affine_recurrence_le_div (sub_nonneg.mpr hα1) (sub_lt_self 1 hα0) hc hrec t
  simpa only [sub_sub_cancel] using hdiv

/-! ### 3. Exponentially-decaying forcing linear recurrences -/

private lemma sum_range_pow_mul_pow_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (t : ℕ) :
    ∑ k ∈ Finset.range t, r₁ ^ k * r₂ ^ (t - 1 - k) ≤ (t : ℝ) * (max r₁ r₂) ^ (t - 1) := by
  have hterm : ∀ k ∈ Finset.range t, r₁ ^ k * r₂ ^ (t - 1 - k) ≤ (max r₁ r₂) ^ (t - 1) := by
    intro k hk
    have hkt : k < t := Finset.mem_range.mp hk
    have h1 : r₁ ^ k ≤ (max r₁ r₂) ^ k := pow_le_pow_left₀ hr₁ (le_max_left r₁ r₂) k
    have h2 : r₂ ^ (t - 1 - k) ≤ (max r₁ r₂) ^ (t - 1 - k) :=
      pow_le_pow_left₀ hr₂ (le_max_right r₁ r₂) (t - 1 - k)
    have hm_pow : 0 ≤ (max r₁ r₂) ^ k := pow_nonneg (hr₁.trans (le_max_left r₁ r₂)) k
    have hr2_pow : 0 ≤ r₂ ^ (t - 1 - k) := pow_nonneg hr₂ (t - 1 - k)
    calc r₁ ^ k * r₂ ^ (t - 1 - k)
        ≤ (max r₁ r₂) ^ k * r₂ ^ (t - 1 - k) := mul_le_mul_of_nonneg_right h1 hr2_pow
      _ ≤ (max r₁ r₂) ^ k * (max r₁ r₂) ^ (t - 1 - k) := mul_le_mul_of_nonneg_left h2 hm_pow
      _ = (max r₁ r₂) ^ (k + (t - 1 - k)) := (pow_add (max r₁ r₂) k (t - 1 - k)).symm
      _ = (max r₁ r₂) ^ (t - 1) := by rw [show k + (t - 1 - k) = t - 1 by omega]
  calc ∑ k ∈ Finset.range t, r₁ ^ k * r₂ ^ (t - 1 - k)
      ≤ ∑ _k ∈ Finset.range t, (max r₁ r₂) ^ (t - 1) := Finset.sum_le_sum hterm
    _ = (t : ℝ) * (max r₁ r₂) ^ (t - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Convolution-sum bound for an exponentially forced scalar recurrence: if `0 ≤ r₁` and
`Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k` for all `k`, then for every `t : ℕ`,
`Y t ≤ r₁ ^ t * Y 0 + c * ∑ k ∈ Finset.range t, r₁ ^ k * r₂ ^ (t - 1 - k)`. -/
theorem exp_forced_recurrence_le_sum {Y : ℕ → ℝ} {r₁ r₂ c : ℝ} (hr₁ : 0 ≤ r₁)
    (hrec : ∀ k, Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k) (t : ℕ) :
    Y t ≤ r₁ ^ t * Y 0 + c * ∑ k ∈ Finset.range t, r₁ ^ k * r₂ ^ (t - 1 - k) := by
  have hbase := linear_inhomog_recurrence_le_rev hr₁ hrec t
  refine hbase.trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unified `max`-rate bound for an exponentially forced scalar recurrence: if `0 ≤ r₁`, `0 ≤ r₂`,
`0 ≤ c`, and `Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k` for all `k`, then for every `t : ℕ`
(including `t = 0`), `Y t ≤ r₁ ^ t * Y 0 + c * (t : ℝ) * (max r₁ r₂) ^ (t - 1)`. -/
theorem exp_forced_recurrence_le {Y : ℕ → ℝ} {r₁ r₂ c : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hc : 0 ≤ c) (hrec : ∀ k, Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k) (t : ℕ) :
    Y t ≤ r₁ ^ t * Y 0 + c * (t : ℝ) * (max r₁ r₂) ^ (t - 1) := by
  have hsum := exp_forced_recurrence_le_sum hr₁ hrec t
  have hconv := mul_le_mul_of_nonneg_left (sum_range_pow_mul_pow_le hr₁ hr₂ t) hc
  linarith

/-- Shifted unified `max`-rate bound for an exponentially forced scalar recurrence starting at
`t₀`: if `0 ≤ r₁`, `0 ≤ r₂`, `0 ≤ c`, and `Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k` for all `k ≥ t₀`,
then for every `t ≥ t₀`,
`Y t ≤ r₁ ^ (t - t₀) * Y t₀ + c * r₂ ^ t₀ * ((t - t₀ : ℕ) : ℝ) * (max r₁ r₂) ^ (t - t₀ - 1)`. -/
theorem exp_forced_recurrence_le_from {Y : ℕ → ℝ} {r₁ r₂ c : ℝ} {t₀ t : ℕ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hc : 0 ≤ c) (hrec : ∀ k ≥ t₀, Y (k + 1) ≤ r₁ * Y k + c * r₂ ^ k)
    (ht : t₀ ≤ t) :
    Y t ≤ r₁ ^ (t - t₀) * Y t₀ +
      c * r₂ ^ t₀ * ((t - t₀ : ℕ) : ℝ) * (max r₁ r₂) ^ (t - t₀ - 1) := by
  have hshift := exp_forced_recurrence_le (Y := fun n ↦ Y (t₀ + n)) (r₁ := r₁) (r₂ := r₂)
    (c := c * r₂ ^ t₀) hr₁ hr₂ (mul_nonneg hc (pow_nonneg hr₂ t₀)) (fun n ↦ by
      have hn := hrec (t₀ + n) (Nat.le_add_right t₀ n)
      rw [← add_assoc]
      calc Y (t₀ + n + 1) ≤ r₁ * Y (t₀ + n) + c * r₂ ^ (t₀ + n) := hn
        _ = r₁ * Y (t₀ + n) + c * r₂ ^ t₀ * r₂ ^ n := by rw [pow_add, mul_assoc]) (t - t₀)
  simpa only [add_zero, Nat.add_sub_of_le ht] using hshift

/-- Convergence to zero under subcritical contraction and exponentially decaying forcing: if
`∀ t, 0 ≤ Y t`, `0 ≤ r₁ < 1`, `0 ≤ r₂ < 1`, `0 ≤ c`, and `Y (t + 1) ≤ r₁ * Y t + c * r₂ ^ t` for
all `t`, then `Y t → 0` as `t → ∞`. -/
theorem exp_forced_recurrence_tendsto_zero {Y : ℕ → ℝ} {r₁ r₂ c : ℝ}
    (hY : ∀ t, 0 ≤ Y t) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (hc : 0 ≤ c) (hrec : ∀ t, Y (t + 1) ≤ r₁ * Y t + c * r₂ ^ t) :
    Tendsto Y atTop (nhds 0) := by
  set m : ℝ := max r₁ r₂
  have hm0 : 0 ≤ m := hr₁0.trans (le_max_left r₁ r₂)
  have hm1 : m < 1 := max_lt hr₁1 hr₂1
  have hr₁_lim : Tendsto (fun t : ℕ ↦ r₁ ^ t * Y 0) atTop (nhds 0) := by
    have hpow : Tendsto (fun t : ℕ ↦ r₁ ^ t) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₁0 hr₁1
    simpa only [zero_mul] using hpow.mul_const (Y 0)
  have hm_shift_lim : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * m ^ t) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1
    have hlin : Tendsto (fun t : ℕ ↦ (t : ℝ) * m ^ t) atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one hm0 hm1
    have hsum : Tendsto (fun t : ℕ ↦ (t : ℝ) * m ^ t + m ^ t) atTop (nhds 0) := by
      simpa only [add_zero] using hlin.add hpow
    refine hsum.congr fun t ↦ ?_
    push_cast
    ring
  have hm_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) * m ^ (t - 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.add_sub_cancel] using hm_shift_lim)
  have hbound_lim : Tendsto (fun t : ℕ ↦ r₁ ^ t * Y 0 + c * (t : ℝ) * m ^ (t - 1)) atTop
      (nhds 0) := by
    have hclim : Tendsto (fun t : ℕ ↦ c * ((t : ℝ) * m ^ (t - 1))) atTop (nhds 0) := by
      simpa only [mul_zero] using hm_lim.const_mul c
    have hadd := hr₁_lim.add (hclim.congr fun t ↦ (mul_assoc c (t : ℝ) (m ^ (t - 1))).symm)
    simpa only [add_zero] using hadd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim hY
    (fun t ↦ exp_forced_recurrence_le hr₁0 hr₂0 hc hrec t)

/-! ### 4. Multi-forcing linear recurrence bounds -/

/-- Multi-forcing bound combining constant and two exponential forcing terms: if `0 ≤ r₀ < 1`,
`0 ≤ r₁`, `0 ≤ r₂`, `0 ≤ c₀`, `0 ≤ c₁`, `0 ≤ c₂`, and
`Y (t + 1) ≤ r₀ * Y t + c₀ + c₁ * r₁ ^ t + c₂ * r₂ ^ t` for all `t`, then for every `t : ℕ`,
`Y t ≤ r₀ ^ t * Y 0 + c₀ / (1 - r₀) + c₁ * t * (max r₀ r₁) ^ (t - 1) +`
`c₂ * t * (max r₀ r₂) ^ (t - 1)`. -/
theorem multi_exp_forced_recurrence_le {Y : ℕ → ℝ} {r₀ r₁ r₂ c₀ c₁ c₂ : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hrec : ∀ t, Y (t + 1) ≤ r₀ * Y t + c₀ + c₁ * r₁ ^ t + c₂ * r₂ ^ t) (t : ℕ) :
    Y t ≤ r₀ ^ t * Y 0 + c₀ / (1 - r₀) +
      c₁ * (t : ℝ) * (max r₀ r₁) ^ (t - 1) + c₂ * (t : ℝ) * (max r₀ r₂) ^ (t - 1) := by
  have hbase := linear_inhomog_recurrence_le (f := fun k ↦ c₀ + c₁ * r₁ ^ k + c₂ * r₂ ^ k)
    hr₀0 (fun k ↦ by simpa only [add_assoc] using hrec k) t
  have hsum_split :
      ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * (c₀ + c₁ * r₁ ^ k + c₂ * r₂ ^ k) =
        c₀ * ∑ k ∈ Finset.range t, r₀ ^ k +
        c₁ * ∑ k ∈ Finset.range t, r₀ ^ k * r₁ ^ (t - 1 - k) +
        c₂ * ∑ k ∈ Finset.range t, r₀ ^ k * r₂ ^ (t - 1 - k) := by
    have h0 : ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * c₀ =
        c₀ * ∑ k ∈ Finset.range t, r₀ ^ k := by
      rw [sum_range_reflect_pair (fun a _ ↦ r₀ ^ a * c₀) t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * (c₁ * r₁ ^ k) =
        c₁ * ∑ k ∈ Finset.range t, r₀ ^ k * r₁ ^ (t - 1 - k) := by
      rw [sum_range_reflect_pair (fun a b ↦ r₀ ^ a * (c₁ * r₁ ^ b)) t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * (c₂ * r₂ ^ k) =
        c₂ * ∑ k ∈ Finset.range t, r₀ ^ k * r₂ ^ (t - 1 - k) := by
      rw [sum_range_reflect_pair (fun a b ↦ r₀ ^ a * (c₂ * r₂ ^ b)) t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * (c₀ + c₁ * r₁ ^ k + c₂ * r₂ ^ k)
        = ∑ k ∈ Finset.range t,
            (r₀ ^ (t - 1 - k) * c₀ + r₀ ^ (t - 1 - k) * (c₁ * r₁ ^ k) +
              r₀ ^ (t - 1 - k) * (c₂ * r₂ ^ k)) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * c₀ +
            ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * (c₁ * r₁ ^ k) +
            ∑ k ∈ Finset.range t, r₀ ^ (t - 1 - k) * (c₂ * r₂ ^ k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = c₀ * ∑ k ∈ Finset.range t, r₀ ^ k +
            c₁ * ∑ k ∈ Finset.range t, r₀ ^ k * r₁ ^ (t - 1 - k) +
            c₂ * ∑ k ∈ Finset.range t, r₀ ^ k * r₂ ^ (t - 1 - k) := by
          rw [h0, h1, h2]
  have hb0 : c₀ * ∑ k ∈ Finset.range t, r₀ ^ k ≤ c₀ / (1 - r₀) := by
    have := mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hr₀0 hr₀1 t) hc₀
    simpa only [mul_one_div] using this
  have hb1 : c₁ * ∑ k ∈ Finset.range t, r₀ ^ k * r₁ ^ (t - 1 - k) ≤
      c₁ * (t : ℝ) * (max r₀ r₁) ^ (t - 1) := by
    have := mul_le_mul_of_nonneg_left (sum_range_pow_mul_pow_le hr₀0 hr₁ t) hc₁
    linarith
  have hb2 : c₂ * ∑ k ∈ Finset.range t, r₀ ^ k * r₂ ^ (t - 1 - k) ≤
      c₂ * (t : ℝ) * (max r₀ r₂) ^ (t - 1) := by
    have := mul_le_mul_of_nonneg_left (sum_range_pow_mul_pow_le hr₀0 hr₂ t) hc₂
    linarith
  linarith

/-! ### 5. Coupled two-sequence invariant boxes and uniform boundedness -/

/-- Coupled two-sequence invariant box: if `A` and `B` satisfy
`A (t + 1) ≤ a_seq t * A t + p * B t + q_seq t` and `B (t + 1) ≤ r * B t + s * A t + u` for
`t ≥ t₀` with `0 ≤ a_seq t ≤ a`, `q_seq t ≤ qStar`, `0 ≤ p`, `0 ≤ r`, `0 ≤ s`, `0 ≤ R`,
invariant-box closure `a * R + p * (b * R) + qStar ≤ R` and `r * (b * R) + s * R + u ≤ b * R`,
and initial bounds `A t₀ ≤ R`, `B t₀ ≤ b * R`, then `A t ≤ R` and `B t ≤ b * R` for all
`t ≥ t₀`. -/
theorem coupled_linear_invariant_box {A B a_seq q_seq : ℕ → ℝ} {t₀ : ℕ}
    {a b p r s u qStar R : ℝ}
    (ha_nonneg : ∀ t ≥ t₀, 0 ≤ a_seq t) (ha_le : ∀ t ≥ t₀, a_seq t ≤ a)
    (hp : 0 ≤ p) (hq_le : ∀ t ≥ t₀, q_seq t ≤ qStar)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (hA_step : ∀ t ≥ t₀, A (t + 1) ≤ a_seq t * A t + p * B t + q_seq t)
    (hB_step : ∀ t ≥ t₀, B (t + 1) ≤ r * B t + s * A t + u)
    (hA_box : a * R + p * (b * R) + qStar ≤ R)
    (hB_box : r * (b * R) + s * R + u ≤ b * R)
    (hA0 : A t₀ ≤ R) (hB0 : B t₀ ≤ b * R) :
    ∀ t ≥ t₀, A t ≤ R ∧ B t ≤ b * R := by
  intro t ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction n with
  | zero => simpa only [add_zero] using And.intro hA0 hB0
  | succ n ih =>
    have hge : t₀ ≤ t₀ + n := Nat.le_add_right t₀ n
    obtain ⟨ihA, ihB⟩ := ih hge
    have ha_t : a_seq (t₀ + n) * A (t₀ + n) ≤ a * R :=
      calc a_seq (t₀ + n) * A (t₀ + n)
          ≤ a_seq (t₀ + n) * R := mul_le_mul_of_nonneg_left ihA (ha_nonneg _ hge)
        _ ≤ a * R := mul_le_mul_of_nonneg_right (ha_le _ hge) hR
    have hp_t : p * B (t₀ + n) ≤ p * (b * R) := mul_le_mul_of_nonneg_left ihB hp
    have hr_t : r * B (t₀ + n) ≤ r * (b * R) := mul_le_mul_of_nonneg_left ihB hr
    have hs_t : s * A (t₀ + n) ≤ s * R := mul_le_mul_of_nonneg_left ihA hs
    rw [← add_assoc]
    refine ⟨?_, ?_⟩
    · have hA := hA_step (t₀ + n) hge
      have hq := hq_le (t₀ + n) hge
      linarith
    · have hB := hB_step (t₀ + n) hge
      linarith

/-- Finite-prefix plus tail boundedness: any real sequence bounded above by `R` for all `t ≥ t₀`
has `BddAbove (Set.range Y)` and admits a global upper bound `M` across all `t : ℕ`. -/
theorem bddAbove_of_forall_ge_le {Y : ℕ → ℝ} {t₀ : ℕ} {R : ℝ} (hY : ∀ t ≥ t₀, Y t ≤ R) :
    BddAbove (Set.range Y) ∧ ∃ M, ∀ t, Y t ≤ M := by
  let S : Finset ℕ := Finset.range (t₀ + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t₀)⟩
  let M : ℝ := max R (S.sup' hS Y)
  have hM : ∀ t, Y t ≤ M := by
    intro t
    by_cases ht : t₀ ≤ t
    · exact (hY t ht).trans (le_max_left R _)
    · have hmem : t ∈ S := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' Y hmem).trans (le_max_right R _)
  refine ⟨⟨M, ?_⟩, M, hM⟩
  rintro _ ⟨t, rfl⟩
  exact hM t

/-- Global `BddAbove` and uniform upper bounds for both trajectories of a coupled two-sequence
invariant box. -/
theorem coupled_linear_invariant_box_bddAbove {A B a_seq q_seq : ℕ → ℝ} {t₀ : ℕ}
    {a b p r s u qStar R : ℝ}
    (ha_nonneg : ∀ t ≥ t₀, 0 ≤ a_seq t) (ha_le : ∀ t ≥ t₀, a_seq t ≤ a)
    (hp : 0 ≤ p) (hq_le : ∀ t ≥ t₀, q_seq t ≤ qStar)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (hA_step : ∀ t ≥ t₀, A (t + 1) ≤ a_seq t * A t + p * B t + q_seq t)
    (hB_step : ∀ t ≥ t₀, B (t + 1) ≤ r * B t + s * A t + u)
    (hA_box : a * R + p * (b * R) + qStar ≤ R)
    (hB_box : r * (b * R) + s * R + u ≤ b * R)
    (hA0 : A t₀ ≤ R) (hB0 : B t₀ ≤ b * R) :
    (BddAbove (Set.range A) ∧ ∃ M_A, ∀ t, A t ≤ M_A) ∧
      (BddAbove (Set.range B) ∧ ∃ M_B, ∀ t, B t ≤ M_B) := by
  have hbox := coupled_linear_invariant_box ha_nonneg ha_le hp hq_le hr hs hR
    hA_step hB_step hA_box hB_box hA0 hB0
  exact ⟨bddAbove_of_forall_ge_le fun t ht ↦ (hbox t ht).1,
    bddAbove_of_forall_ge_le fun t ht ↦ (hbox t ht).2⟩

/-! ### 6. Nontrivial witnesses and sharpness counterexamples -/

/-- Exact equality witness for `PaperLib.Optimization.exp_forced_recurrence_le` at
`r₁ = r₂ = 1 / 2`, `c = 1`: the sequence `Y t = (1 / 2) ^ t + t * (1 / 2) ^ (t - 1)` achieves exact
equality in the recurrence `Y (t + 1) = (1 / 2) * Y t + (1 / 2) ^ t` and in the closed-form upper
bound for every `t : ℕ`, satisfies `Y 1 ≠ Y 0`, and converges to `0`. -/
private theorem exists_exp_forced_recurrence_eq_witness :
    ∃ Y : ℕ → ℝ, (∀ t, 0 ≤ Y t) ∧ Y 0 = 1 ∧ Y 1 ≠ Y 0 ∧
      (∀ t, Y (t + 1) = (1 / 2 : ℝ) * Y t + 1 * (1 / 2 : ℝ) ^ t) ∧
      (∀ t, Y t = (1 / 2 : ℝ) ^ t * Y 0 +
        1 * (t : ℝ) * (max (1 / 2 : ℝ) (1 / 2 : ℝ)) ^ (t - 1)) ∧
      Tendsto Y atTop (nhds 0) := by
  let Y : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) ^ t + (t : ℝ) * (1 / 2 : ℝ) ^ (t - 1)
  have hnonneg : ∀ t, 0 ≤ Y t := fun t ↦ by dsimp [Y]; positivity
  have h0 : Y 0 = 1 := by norm_num [Y]
  have h1 : Y 1 ≠ Y 0 := by norm_num [Y]
  have hrec : ∀ t, Y (t + 1) = (1 / 2 : ℝ) * Y t + 1 * (1 / 2 : ℝ) ^ t := by
    intro t
    rcases t with _ | k
    · norm_num [Y]
    · dsimp [Y]
      rw [show (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) by rw [pow_succ'],
        show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k by rw [pow_succ']]
      push_cast
      ring
  have hformula : ∀ t, Y t = (1 / 2 : ℝ) ^ t * Y 0 +
      1 * (t : ℝ) * (max (1 / 2 : ℝ) (1 / 2 : ℝ)) ^ (t - 1) := by
    intro t
    rw [h0, max_self]
    dsimp [Y]
    ring
  have hlim : Tendsto Y atTop (nhds 0) :=
    exp_forced_recurrence_tendsto_zero hnonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) zero_le_one fun t ↦ (hrec t).le
  exact ⟨Y, hnonneg, h0, h1, hrec, hformula, hlim⟩

/-- Sharpness counterexample at `r = 1`: `Y t = (t : ℝ)` satisfies `0 ≤ Y t` and
`Y (t + 1) ≤ 1 * Y t + 1` for all `t`, yet `¬ BddAbove (Set.range Y)` and `Y` does not converge to
`0`. -/
theorem exists_affine_recurrence_unbounded_of_rate_one :
    ∃ Y : ℕ → ℝ, (∀ t, 0 ≤ Y t) ∧ (∀ t, Y (t + 1) ≤ 1 * Y t + 1) ∧
      ¬ BddAbove (Set.range Y) ∧ ¬ Tendsto Y atTop (nhds 0) := by
  refine ⟨fun t ↦ (t : ℝ), fun t ↦ Nat.cast_nonneg t, fun t ↦ by push_cast; linarith, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : (n : ℝ) ≤ M := hM ⟨n, rfl⟩
    linarith
  · intro hlim
    exact not_tendsto_atTop_of_tendsto_nhds hlim tendsto_natCast_atTop_atTop

/-- Sharpness counterexamples showing that both `r₁ < 1` and `r₂ < 1` are necessary in
`PaperLib.Optimization.exp_forced_recurrence_tendsto_zero`: constant sequences `Y ≡ 1` (for
`r₁ = 1`, `r₂ = 1 / 2`) and `Y ≡ 2` (for `r₁ = 1 / 2`, `r₂ = 1`) satisfy the nonnegative forced
recurrence yet fail to converge to `0`. -/
theorem exists_exp_forced_recurrence_not_tendsto_zero_of_rate_one :
    (∃ Y : ℕ → ℝ, (∀ t, 0 ≤ Y t) ∧ (∀ t, Y (t + 1) ≤ 1 * Y t + 1 * (1 / 2 : ℝ) ^ t) ∧
      ¬ Tendsto Y atTop (nhds 0)) ∧
    (∃ Y : ℕ → ℝ, (∀ t, 0 ≤ Y t) ∧ (∀ t, Y (t + 1) ≤ (1 / 2 : ℝ) * Y t + 1 * (1 : ℝ) ^ t) ∧
      ¬ Tendsto Y atTop (nhds 0)) := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ zero_le_one,
      fun t ↦ by linarith [show (0 : ℝ) ≤ 1 * (1 / 2 : ℝ) ^ t by positivity], fun hlim ↦ ?_⟩,
    ⟨fun _ ↦ 2, fun _ ↦ by norm_num, fun t ↦ by norm_num, fun hlim ↦ ?_⟩⟩
  · exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  · exact (by norm_num : (2 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hlim)

private noncomputable def coupledWitnessPair : ℕ → ℝ × ℝ
  | 0 => (1, 2)
  | t + 1 =>
    let cur := coupledWitnessPair t
    let a_t : ℝ := (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (t + 1))
    let q_t : ℝ := 1 - (1 / 2 : ℝ) ^ (t + 1)
    (a_t * cur.1 + (1 / 4 : ℝ) * cur.2 + q_t, (1 / 3 : ℝ) * cur.2 + (1 / 4 : ℝ) * cur.1 + 1)

/-- Nontrivial witness for `PaperLib.Optimization.coupled_linear_invariant_box` and
`PaperLib.Optimization.coupled_linear_invariant_box_bddAbove` with `a = 1 / 2`, `p = 1 / 4`,
`r = 1 / 3`, `s = 1 / 4`, `u = 1`, `qStar = 1`, `b = 1`, `R = 4`, and time-varying `a_seq`,
`q_seq`: produces non-constant nonnegative coupled trajectories bounded uniformly by `4`. -/
private theorem exists_coupled_linear_invariant_box_witness :
    ∃ A B a_seq q_seq : ℕ → ℝ,
      (∀ t, 0 ≤ A t ∧ 0 ≤ B t) ∧
      (∀ t, 0 ≤ a_seq t ∧ a_seq t ≤ 1 / 2) ∧
      (∀ t, 0 < q_seq t ∧ q_seq t ≤ 1) ∧
      A 0 ≠ A 1 ∧ B 0 ≠ B 1 ∧ a_seq 0 ≠ a_seq 1 ∧ q_seq 0 ≠ q_seq 1 ∧
      (∀ t, A (t + 1) ≤ a_seq t * A t + (1 / 4 : ℝ) * B t + q_seq t) ∧
      (∀ t, B (t + 1) ≤ (1 / 3 : ℝ) * B t + (1 / 4 : ℝ) * A t + 1) ∧
      (∀ t, A t ≤ 4 ∧ B t ≤ 1 * 4) ∧
      BddAbove (Set.range A) ∧ BddAbove (Set.range B) := by
  let A : ℕ → ℝ := fun t ↦ (coupledWitnessPair t).1
  let B : ℕ → ℝ := fun t ↦ (coupledWitnessPair t).2
  let a_seq : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (t + 1))
  let q_seq : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ (t + 1)
  have hpow_lt : ∀ t : ℕ, (1 / 2 : ℝ) ^ (t + 1) ≤ 1 / 2 := fun t ↦ by
    have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ]
    linarith
  have hpow_nonneg : ∀ t : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (t + 1) := fun t ↦ by positivity
  have ha_bounds : ∀ t, 0 ≤ a_seq t ∧ a_seq t ≤ 1 / 2 := fun t ↦ by
    dsimp [a_seq]
    have h1 := hpow_lt t
    have h2 := hpow_nonneg t
    constructor <;> linarith
  have hq_bounds : ∀ t, 0 < q_seq t ∧ q_seq t ≤ 1 := fun t ↦ by
    dsimp [q_seq]
    have h1 := hpow_lt t
    have h2 := hpow_nonneg t
    constructor <;> linarith
  have hnonneg : ∀ t, 0 ≤ A t ∧ 0 ≤ B t := by
    intro t
    induction t with
    | zero => norm_num [A, B, coupledWitnessPair]
    | succ t ih =>
      rcases ih with ⟨ihA, ihB⟩
      have ha0 := (ha_bounds t).1
      have hq0 := (hq_bounds t).1
      dsimp [A, B, coupledWitnessPair]
      constructor <;> positivity
  have hA_step : ∀ t, A (t + 1) ≤ a_seq t * A t + (1 / 4 : ℝ) * B t + q_seq t :=
    fun t ↦ le_rfl
  have hB_step : ∀ t, B (t + 1) ≤ (1 / 3 : ℝ) * B t + (1 / 4 : ℝ) * A t + 1 :=
    fun t ↦ le_rfl
  have hbox := coupled_linear_invariant_box (A := A) (B := B) (a_seq := a_seq) (q_seq := q_seq)
    (t₀ := 0) (a := 1 / 2) (b := 1) (p := 1 / 4) (r := 1 / 3) (s := 1 / 4) (u := 1)
    (qStar := 1) (R := 4)
    (fun t _ ↦ (ha_bounds t).1) (fun t _ ↦ (ha_bounds t).2) (by norm_num)
    (fun t _ ↦ (hq_bounds t).2) (by norm_num) (by norm_num) (by norm_num)
    (fun t _ ↦ hA_step t) (fun t _ ↦ hB_step t) (by norm_num) (by norm_num)
    (by norm_num [A, coupledWitnessPair]) (by norm_num [B, coupledWitnessPair])
  have hbdd := coupled_linear_invariant_box_bddAbove (A := A) (B := B) (a_seq := a_seq)
    (q_seq := q_seq) (t₀ := 0) (a := 1 / 2) (b := 1) (p := 1 / 4) (r := 1 / 3) (s := 1 / 4)
    (u := 1) (qStar := 1) (R := 4)
    (fun t _ ↦ (ha_bounds t).1) (fun t _ ↦ (ha_bounds t).2) (by norm_num)
    (fun t _ ↦ (hq_bounds t).2) (by norm_num) (by norm_num) (by norm_num)
    (fun t _ ↦ hA_step t) (fun t _ ↦ hB_step t) (by norm_num) (by norm_num)
    (by norm_num [A, coupledWitnessPair]) (by norm_num [B, coupledWitnessPair])
  refine ⟨A, B, a_seq, q_seq, hnonneg, ha_bounds, hq_bounds, ?_, ?_, ?_, ?_,
    hA_step, hB_step, fun t ↦ hbox t (Nat.zero_le t), hbdd.1.1, hbdd.2.1⟩
  · norm_num [A, coupledWitnessPair]
  · norm_num [B, coupledWitnessPair]
  · norm_num [a_seq]
  · norm_num [q_seq]

end PaperLib.Optimization
