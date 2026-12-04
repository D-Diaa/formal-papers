/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.UniversalWeights
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Integral

/-!
# Coupled Stochastic Averaging Weights and Running Averages

Reusable 1-based averaging weights, coupled scalar recurrences, and Bochner-expectation
averaging inequalities for first-order and stochastic optimization:

1. **1-based averaging weights (`Optimization.avgGammaProd`)**: `Γ_0 = 1`,
   `Γ_t = ∏_{i = 1}^t (1 - δ_i)`, positivity, nonnegativity, unit upper bound, antitonicity,
   bridge `Optimization.avgGammaProd_eq_mul_cumProdWeight` to `Optimization.cumProdWeight`, exact
   reciprocal telescoping `∑_{i = 1}^t δ_i / Γ_i + 1 = Γ_t⁻¹`, and closed forms for
   constant, harmonic, quadratic, and capped schedules.
2. **Augmented weights and running averages**: `Optimization.augAvgWeight`,
   `Optimization.invAugAvgWeight`, `Optimization.weightedRunningAvg`, convex-set invariance, and
   one-step convexity inequality.
3. **Coupled averaging theorems**: deterministic coupled recurrences
   `Optimization.averaging_coupled_rec_le` and `Optimization.averaging_coupled_const_rec_le`,
   Bochner-expectation versions `Optimization.integral_convexOn_weightedRunningAvg_le` and
   `Optimization.integral_convexOn_weightedRunningAvg_const_le` (both with explicit integrability
   and via a nonnegative convex objective helper), and the probability-space Jensen corollary
   `Optimization.convexOn_integral_weightedRunningAvg_le`.
4. **Hypothesis sharpness**: counterexamples showing the necessity of `1 - c₁ * δ > 0` and
   `c₁ + c₂ > 0`.

## Main declarations

- `Optimization.avgGammaProd`, `Optimization.avgGammaProd_def`, `Optimization.avgGammaProd_zero`,
  `Optimization.avgGammaProd_succ`, `Optimization.avgGammaProd_one`,
  `Optimization.avgGammaProd_pos`, `Optimization.avgGammaProd_nonneg`,
  `Optimization.avgGammaProd_le_one`,
  `Optimization.avgGammaProd_antitone`, `Optimization.avgGammaProd_eq_mul_cumProdWeight`,
  `Optimization.div_avgGammaProd_eq_inv_sub_inv`, `Optimization.sum_Icc_div_avgGammaProd_add_one`,
  `Optimization.avgGammaProd_mul_sum_Icc_div_avgGammaProd`, `Optimization.avgGammaProd_const`,
  `Optimization.avgGammaProd_harmonic`, `Optimization.avgGammaProd_quad`,
  `Optimization.avgGammaProd_min_harmonic`, `Optimization.avgGammaProd_min_quad`.
- `Optimization.augAvgWeight`, `Optimization.augAvgWeight_def`, `Optimization.invAugAvgWeight`,
  `Optimization.invAugAvgWeight_def`, `Optimization.augAvgWeight_nonneg`,
  `Optimization.augAvgWeight_pos`, `Optimization.augAvgWeight_lt_one`,
  `Optimization.augAvgWeight_le_one`, `Optimization.one_sub_augAvgWeight_eq`,
  `Optimization.augAvgWeight_invAugAvgWeight`, `Optimization.invAugAvgWeight_augAvgWeight`.
- `Optimization.weightedRunningAvg`, `Optimization.weightedRunningAvg_def`,
  `Optimization.weightedRunningAvg_zero`, `Optimization.weightedRunningAvg_succ`,
  `Optimization.weightedRunningAvg_apply`, `Optimization.weightedRunningAvg_mem`,
  `Optimization.weightedRunningAvg_mem_of_convexOn`,
  `Optimization.convexOn_weightedRunningAvg_succ_le`.
- `Optimization.averaging_coupled_rec_le`, `Optimization.averaging_coupled_const_rec_le`,
  `Optimization.integrable_convexOn_weightedRunningAvg_of_nonneg`,
  `Optimization.integral_convexOn_weightedRunningAvg_le`,
  `Optimization.integral_convexOn_weightedRunningAvg_le_of_nonneg`,
  `Optimization.integral_convexOn_weightedRunningAvg_const_le`,
  `Optimization.integral_convexOn_weightedRunningAvg_const_le_of_nonneg`,
  `Optimization.convexOn_integral_weightedRunningAvg_le`.
- `Optimization.exists_not_averaging_coupled_rec_of_neg_sub`,
  `Optimization.exists_not_averaging_coupled_const_rec_of_neg_sum`.
-/

noncomputable section

open Set BigOperators MeasureTheory Filter

namespace Optimization

/-! ### 1. Cumulative-product averaging weights -/

section AvgGammaProd

/-- 1-based cumulative-product averaging weight `Γ_t = ∏_{i = 1}^t (1 - δ_i)` with `Γ_0 = 1`. -/
@[expose] public def avgGammaProd (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 t, (1 - δ i)

/-- Defining formula for `avgGammaProd`. -/
public theorem avgGammaProd_def (δ : ℕ → ℝ) (t : ℕ) :
    avgGammaProd δ t = ∏ i ∈ Finset.Icc 1 t, (1 - δ i) := rfl

@[simp, grind =]
public theorem avgGammaProd_zero (δ : ℕ → ℝ) : avgGammaProd δ 0 = 1 := by simp [avgGammaProd_def]

@[simp, grind =]
public theorem avgGammaProd_succ (δ : ℕ → ℝ) (t : ℕ) :
    avgGammaProd δ (t + 1) = avgGammaProd δ t * (1 - δ (t + 1)) := by
  rw [avgGammaProd_def, avgGammaProd_def, Finset.prod_Icc_succ_top (by omega)]

/-- Value of `avgGammaProd δ 1`. -/
public theorem avgGammaProd_one (δ : ℕ → ℝ) : avgGammaProd δ 1 = 1 - δ 1 := by simp

/-- Strict positivity of `avgGammaProd δ t` when `δ i < 1` for all `i ∈ Finset.Icc 1 t`. -/
public theorem avgGammaProd_pos {δ : ℕ → ℝ} {t : ℕ} (hδ : ∀ i ∈ Finset.Icc 1 t, δ i < 1) :
    0 < avgGammaProd δ t := Finset.prod_pos fun i hi ↦ sub_pos.2 (hδ i hi)

/-- Nonnegativity of `avgGammaProd δ t` when `δ i ≤ 1` for all `i ∈ Finset.Icc 1 t`. -/
public theorem avgGammaProd_nonneg {δ : ℕ → ℝ} {t : ℕ} (hδ : ∀ i ∈ Finset.Icc 1 t, δ i ≤ 1) :
    0 ≤ avgGammaProd δ t := Finset.prod_nonneg fun i hi ↦ sub_nonneg.2 (hδ i hi)

/-- Upper bound `avgGammaProd δ t ≤ 1` when `0 ≤ δ i ≤ 1` for all `i ∈ Finset.Icc 1 t`. -/
public theorem avgGammaProd_le_one {δ : ℕ → ℝ} {t : ℕ}
    (hδ : ∀ i ∈ Finset.Icc 1 t, 0 ≤ δ i ∧ δ i ≤ 1) :
    avgGammaProd δ t ≤ 1 := by
  induction t with
  | zero => simp
  | succ n ihn =>
    have hprev := ihn fun i hi ↦ hδ i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1,
      Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)
    have hnn : 0 ≤ avgGammaProd δ n := avgGammaProd_nonneg fun i hi ↦
      (hδ i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1,
        Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)).2
    have hstep := hδ (n + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [avgGammaProd_succ]
    nlinarith

/-- `avgGammaProd δ` is antitone on `ℕ` whenever `0 ≤ δ i ≤ 1` for all `i ≥ 1`. -/
public theorem avgGammaProd_antitone {δ : ℕ → ℝ} (hδ : ∀ i ≥ 1, 0 ≤ δ i ∧ δ i ≤ 1) :
    Antitone (avgGammaProd δ) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [avgGammaProd_succ]
  have hnn : 0 ≤ avgGammaProd δ t :=
    avgGammaProd_nonneg fun i hi ↦ (hδ i (Finset.mem_Icc.1 hi).1).2
  have hstep := hδ (t + 1) (by omega)
  nlinarith

/-- Bridge connecting `avgGammaProd δ t` to `Optimization.cumProdWeight δ t` for all `t ≥ 1`. -/
public theorem avgGammaProd_eq_mul_cumProdWeight {δ : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    avgGammaProd δ t = (1 - δ 1) * cumProdWeight δ t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => simp [cumProdWeight_one]
  | succ n ihn =>
    have ih := ihn (by omega)
    change avgGammaProd δ (n + 1 + 1) = (1 - δ 1) * cumProdWeight δ (n + 1 + 1)
    rw [avgGammaProd_succ, ih, cumProdWeight_succ_succ]
    ring

/-- One-step reciprocal identity `δ_i / Γ_i = Γ_i⁻¹ - Γ_{i - 1}⁻¹` for `i ≥ 1`. -/
public theorem div_avgGammaProd_eq_inv_sub_inv {δ : ℕ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hδ : ∀ j ∈ Finset.Icc 1 i, δ j < 1) :
    δ i / avgGammaProd δ i = (avgGammaProd δ i)⁻¹ - (avgGammaProd δ (i - 1))⁻¹ := by
  have hpos_i : 0 < avgGammaProd δ i := avgGammaProd_pos hδ
  have hpos_prev : 0 < avgGammaProd δ (i - 1) :=
    avgGammaProd_pos fun j hj ↦ hδ j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
      (Finset.mem_Icc.1 hj).2.trans (Nat.sub_le i 1)⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hrec := avgGammaProd_succ δ m
  rw [Nat.add_sub_cancel] at hpos_prev ⊢
  field_simp [hpos_i.ne', hpos_prev.ne']
  linarith

/-- **Reciprocal averaging-weight sum identity:**
`∑ i ∈ Finset.Icc 1 t, δ i / avgGammaProd δ i + 1 = (avgGammaProd δ t)⁻¹`. -/
public theorem sum_Icc_div_avgGammaProd_add_one {δ : ℕ → ℝ} {t : ℕ}
    (hδ : ∀ i ∈ Finset.Icc 1 t, δ i < 1) :
    ∑ i ∈ Finset.Icc 1 t, δ i / avgGammaProd δ i + 1 = (avgGammaProd δ t)⁻¹ := by
  induction t with
  | zero => simp
  | succ n ihn =>
    have hδ_prev : ∀ i ∈ Finset.Icc 1 n, δ i < 1 := fun i hi ↦
      hδ i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1,
        Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)
    rw [Finset.sum_Icc_succ_top (by omega),
      div_avgGammaProd_eq_inv_sub_inv (by omega) hδ, Nat.add_sub_cancel]
    linarith [ihn hδ_prev]

/-- Normalized remainder weight identity
`avgGammaProd δ t * ∑ i ∈ Finset.Icc 1 t, δ i / avgGammaProd δ i = 1 - avgGammaProd δ t`. -/
public theorem avgGammaProd_mul_sum_Icc_div_avgGammaProd {δ : ℕ → ℝ} {t : ℕ}
    (hδ : ∀ i ∈ Finset.Icc 1 t, δ i < 1) :
    avgGammaProd δ t * ∑ i ∈ Finset.Icc 1 t, δ i / avgGammaProd δ i = 1 - avgGammaProd δ t := by
  have hpos : 0 < avgGammaProd δ t := avgGammaProd_pos hδ
  have hsum : ∑ i ∈ Finset.Icc 1 t, δ i / avgGammaProd δ i = (avgGammaProd δ t)⁻¹ - 1 := by
    linarith [sum_Icc_div_avgGammaProd_add_one hδ]
  rw [hsum, mul_sub, mul_one, mul_inv_cancel₀ hpos.ne']

/-- Closed form of `avgGammaProd` for constant weights `δ_i = δ`: `Γ_t = (1 - δ) ^ t`. -/
theorem avgGammaProd_const (δ : ℝ) (t : ℕ) :
    avgGammaProd (fun _ ↦ δ) t = (1 - δ) ^ t := by
  rw [avgGammaProd_def, Finset.prod_const, Nat.card_Icc]
  simp

/-- Closed form of `avgGammaProd` for harmonic weights `δ_i = 1 / (i + 1)`. -/
theorem avgGammaProd_harmonic (t : ℕ) :
    avgGammaProd (fun i ↦ 1 / ((i : ℝ) + 1)) t = 1 / ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ n ihn => rw [avgGammaProd_succ, ihn]; push_cast; field_simp; ring

/-- Closed form of `avgGammaProd` for quadratic weights `δ_i = 2 / (i + 2)`. -/
theorem avgGammaProd_quad (t : ℕ) :
    avgGammaProd (fun i ↦ 2 / ((i : ℝ) + 2)) t = 2 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  induction t with
  | zero => simp
  | succ n ihn => rw [avgGammaProd_succ, ihn]; push_cast; field_simp; ring

private lemma min_div_add_eq_pieces {d : ℝ} (hd : 0 < d) {δhat : ℝ}
    (hδ : δhat ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ Int.toNat ⌈d / δhat - d⌉ ∧
      (∀ n : ℕ, n + 1 < Int.toNat ⌈d / δhat - d⌉ → min (d / ((n : ℝ) + 1 + d)) δhat = δhat) ∧
      (∀ n : ℕ, Int.toNat ⌈d / δhat - d⌉ ≤ n + 1 →
        min (d / ((n : ℝ) + 1 + d)) δhat = d / ((n : ℝ) + 1 + d)) := by
  set t₀ : ℕ := Int.toNat ⌈d / δhat - d⌉
  have hsub_pos : 0 < d / δhat - d :=
    sub_pos.2 ((lt_div_iff₀ hδ.1).2 (by nlinarith [hδ.2]))
  have hceil_pos : 0 < ⌈d / δhat - d⌉ := Int.ceil_pos.2 hsub_pos
  have hcast : (t₀ : ℝ) = (⌈d / δhat - d⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hceil_pos.le
  have ht₀_ge : d / δhat - d ≤ (t₀ : ℝ) := by rw [hcast]; exact Int.le_ceil _
  have ht₀_lt : (t₀ : ℝ) < d / δhat - d + 1 := by
    rw [hcast]; exact Int.ceil_lt_add_one _
  have ht₀_pos : 1 ≤ t₀ := by omega
  refine ⟨ht₀_pos, fun n hn ↦ min_eq_right ?_, fun n hn ↦ min_eq_left ?_⟩
  · have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (t₀ : ℝ) - 1 := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub ht₀_pos]
      exact Nat.cast_le.2 (by omega)
    have hlt : (n : ℝ) + 1 + d < d / δhat := by push_cast at hn_le; linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul := ((lt_div_iff₀ hδ.1).1 hlt).le
    rwa [mul_comm] at hmul
  · have hn_ge : (t₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have hge : d / δhat ≤ (n : ℝ) + 1 + d := by push_cast at hn_ge; linarith
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hδ.1).1 hge
    rwa [mul_comm] at hmul

/-- Closed form of `avgGammaProd` for capped harmonic weights `min (1 / (i + 1)) δhat` with
`δhat ∈ (0, 1)` and threshold `t₀ = Int.toNat ⌈1 / δhat - 1⌉`. -/
theorem avgGammaProd_min_harmonic {δhat : ℝ} (hδ : δhat ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    avgGammaProd (fun i ↦ min (1 / ((i : ℝ) + 1)) δhat) t =
      if t < Int.toNat ⌈1 / δhat - 1⌉ then (1 - δhat) ^ t
      else avgGammaProd (fun i ↦ min (1 / ((i : ℝ) + 1)) δhat) (Int.toNat ⌈1 / δhat - 1⌉ - 1) *
        (Int.toNat ⌈1 / δhat - 1⌉ : ℝ) / ((t : ℝ) + 1) := by
  have ⟨ht₀_pos, hlt_eq, hge_eq⟩ := min_div_add_eq_pieces (d := 1) one_pos hδ
  have hlt_pow : ∀ k ≤ Int.toNat ⌈1 / δhat - 1⌉ - 1,
      avgGammaProd (fun i ↦ min (1 / ((i : ℝ) + 1)) δhat) k = (1 - δhat) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [avgGammaProd_succ, ihm (Nat.le_of_succ_le hk),
        show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 1 by push_cast; ring,
        hlt_eq m (by omega), pow_succ]
  by_cases hlt : t < Int.toNat ⌈1 / δhat - 1⌉
  · simp only [hlt, ↓reduceIte]
    exact hlt_pow t (by omega)
  · simp only [hlt, ↓reduceIte]
    have ht_ge : Int.toNat ⌈1 / δhat - 1⌉ ≤ t := by omega
    clear hlt
    induction t, ht_ge using Nat.le_induction with
    | base =>
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ht₀_pos
      have hm_eq : Int.toNat ⌈1 / δhat - 1⌉ - 1 = m := by omega
      have hmin := hge_eq m (by omega)
      rw [hm, avgGammaProd_succ,
        show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 1 by push_cast; ring, hmin]
      simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring
    | succ k hk ihk =>
      rw [avgGammaProd_succ, ihk,
        show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + 1 by push_cast; ring, hge_eq k (by omega)]
      field_simp; ring

/-- Closed form of `avgGammaProd` for capped quadratic weights `min (2 / (i + 2)) δhat` with
`δhat ∈ (0, 1)` and threshold `t₀' = Int.toNat ⌈2 / δhat - 2⌉`. -/
theorem avgGammaProd_min_quad {δhat : ℝ} (hδ : δhat ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    avgGammaProd (fun i ↦ min (2 / ((i : ℝ) + 2)) δhat) t =
      if t < Int.toNat ⌈2 / δhat - 2⌉ then (1 - δhat) ^ t
      else avgGammaProd (fun i ↦ min (2 / ((i : ℝ) + 2)) δhat) (Int.toNat ⌈2 / δhat - 2⌉ - 1) *
        ((Int.toNat ⌈2 / δhat - 2⌉ : ℝ) * ((Int.toNat ⌈2 / δhat - 2⌉ : ℝ) + 1)) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  have ⟨ht₀_pos, hlt_eq, hge_eq⟩ := min_div_add_eq_pieces (d := 2) two_pos hδ
  have hlt_pow : ∀ k ≤ Int.toNat ⌈2 / δhat - 2⌉ - 1,
      avgGammaProd (fun i ↦ min (2 / ((i : ℝ) + 2)) δhat) k = (1 - δhat) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [avgGammaProd_succ, ihm (Nat.le_of_succ_le hk),
        show ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 + 2 by push_cast; ring,
        hlt_eq m (by omega), pow_succ]
  by_cases hlt : t < Int.toNat ⌈2 / δhat - 2⌉
  · simp only [hlt, ↓reduceIte]
    exact hlt_pow t (by omega)
  · simp only [hlt, ↓reduceIte]
    have ht_ge : Int.toNat ⌈2 / δhat - 2⌉ ≤ t := by omega
    clear hlt
    induction t, ht_ge using Nat.le_induction with
    | base =>
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ht₀_pos
      have hm_eq : Int.toNat ⌈2 / δhat - 2⌉ - 1 = m := by omega
      have hmin := hge_eq m (by omega)
      rw [hm, avgGammaProd_succ,
        show ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 + 2 by push_cast; ring, hmin]
      simp only [Nat.add_sub_cancel]
      push_cast; field_simp; ring
    | succ k hk ihk =>
      rw [avgGammaProd_succ, ihk,
        show ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 + 2 by push_cast; ring, hge_eq k (by omega)]
      push_cast; field_simp; ring

end AvgGammaProd

/-! ### 2. Augmented weights and weighted running average -/

section AugAvgWeight

/-- Augmented convex combination weight `δ_hat_t = δ_t (c₁ + c₂) / (1 + c₂ δ_t)`. -/
def augAvgWeight (c₁ c₂ : ℝ) (δ : ℕ → ℝ) (t : ℕ) : ℝ := δ t * (c₁ + c₂) / (1 + c₂ * δ t)

/-- Defining formula for `augAvgWeight`. -/
theorem augAvgWeight_def (c₁ c₂ : ℝ) (δ : ℕ → ℝ) (t : ℕ) :
    augAvgWeight c₁ c₂ δ t = δ t * (c₁ + c₂) / (1 + c₂ * δ t) := rfl

/-- Inverse weight transformation `δ = δhat / (c₁ + c₂ - c₂ * δhat)`. -/
def invAugAvgWeight (c₁ c₂ δhat : ℝ) : ℝ := δhat / (c₁ + c₂ - c₂ * δhat)

/-- Defining formula for `invAugAvgWeight`. -/
theorem invAugAvgWeight_def (c₁ c₂ δhat : ℝ) :
    invAugAvgWeight c₁ c₂ δhat = δhat / (c₁ + c₂ - c₂ * δhat) := rfl

/-- Nonnegativity of `augAvgWeight c₁ c₂ δ t`. -/
theorem augAvgWeight_nonneg {c₁ c₂ : ℝ} {δ : ℕ → ℝ} {t : ℕ}
    (hc : 0 ≤ c₁ + c₂) (hδ : 0 ≤ δ t) (hden : 0 ≤ 1 + c₂ * δ t) :
    0 ≤ augAvgWeight c₁ c₂ δ t := div_nonneg (mul_nonneg hδ hc) hden

/-- Strict positivity of `augAvgWeight c₁ c₂ δ t`. -/
theorem augAvgWeight_pos {c₁ c₂ : ℝ} {δ : ℕ → ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂) (hδ : 0 < δ t) (hden : 0 < 1 + c₂ * δ t) :
    0 < augAvgWeight c₁ c₂ δ t := div_pos (mul_pos hδ hc) hden

/-- Complement identity `1 - augAvgWeight c₁ c₂ δ t = (1 - c₁ * δ t) / (1 + c₂ * δ t)`. -/
theorem one_sub_augAvgWeight_eq {c₁ c₂ : ℝ} {δ : ℕ → ℝ} {t : ℕ} (hden : 1 + c₂ * δ t ≠ 0) :
    1 - augAvgWeight c₁ c₂ δ t = (1 - c₁ * δ t) / (1 + c₂ * δ t) := by
  rw [augAvgWeight_def, one_sub_div hden]; ring_nf

/-- Strict upper bound `augAvgWeight c₁ c₂ δ t < 1`. -/
theorem augAvgWeight_lt_one {c₁ c₂ : ℝ} {δ : ℕ → ℝ} {t : ℕ}
    (hnum : 0 < 1 - c₁ * δ t) (hden : 0 < 1 + c₂ * δ t) : augAvgWeight c₁ c₂ δ t < 1 := by
  rw [← sub_pos, one_sub_augAvgWeight_eq hden.ne']; exact div_pos hnum hden

/-- Upper bound `augAvgWeight c₁ c₂ δ t ≤ 1`. -/
theorem augAvgWeight_le_one {c₁ c₂ : ℝ} {δ : ℕ → ℝ} {t : ℕ}
    (hnum : 0 ≤ 1 - c₁ * δ t) (hden : 0 < 1 + c₂ * δ t) : augAvgWeight c₁ c₂ δ t ≤ 1 := by
  rw [← sub_nonneg, one_sub_augAvgWeight_eq hden.ne']; exact div_nonneg hnum hden.le

/-- Right-inverse identity `augAvgWeight c₁ c₂ (fun _ ↦ invAugAvgWeight c₁ c₂ δhat) t = δhat`. -/
theorem augAvgWeight_invAugAvgWeight {c₁ c₂ δhat : ℝ}
    (hc : c₁ + c₂ ≠ 0) (hden : c₁ + c₂ - c₂ * δhat ≠ 0) (t : ℕ) :
    augAvgWeight c₁ c₂ (fun _ ↦ invAugAvgWeight c₁ c₂ δhat) t = δhat := by
  rw [augAvgWeight_def, invAugAvgWeight_def]
  have hden2 : 1 + c₂ * (δhat / (c₁ + c₂ - c₂ * δhat)) = (c₁ + c₂) / (c₁ + c₂ - c₂ * δhat) := by
    rw [← mul_div_assoc, one_add_div hden]
    congr 1; ring
  rw [hden2, div_mul_eq_mul_div, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ hc]

/-- Left-inverse identity `invAugAvgWeight c₁ c₂ (augAvgWeight c₁ c₂ δ t) = δ t`. -/
theorem invAugAvgWeight_augAvgWeight {c₁ c₂ : ℝ} {δ : ℕ → ℝ} {t : ℕ}
    (hc : c₁ + c₂ ≠ 0) (hden : 1 + c₂ * δ t ≠ 0) :
    invAugAvgWeight c₁ c₂ (augAvgWeight c₁ c₂ δ t) = δ t := by
  rw [invAugAvgWeight_def, augAvgWeight_def]
  have hden2 : c₁ + c₂ - c₂ * (δ t * (c₁ + c₂) / (1 + c₂ * δ t)) =
      (c₁ + c₂) / (1 + c₂ * δ t) := by
    rw [← mul_div_assoc, sub_div' hden]
    congr 1; ring
  rw [hden2, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ hc]

end AugAvgWeight

section WeightedRunningAvg

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Recursively defined weighted running average `x̂_0 = x_0`,
`x̂_{t + 1} = (1 - w_{t + 1}) • x̂_t + w_{t + 1} • x_{t + 1}`. -/
def weightedRunningAvg (w : ℕ → ℝ) (x : ℕ → E) : ℕ → E
  | 0 => x 0
  | t + 1 => (1 - w (t + 1)) • weightedRunningAvg w x t + w (t + 1) • x (t + 1)

/-- Case-split characterization of `weightedRunningAvg`. -/
theorem weightedRunningAvg_def (w : ℕ → ℝ) (x : ℕ → E) (t : ℕ) :
    weightedRunningAvg w x t =
      if t = 0 then x 0 else (1 - w t) • weightedRunningAvg w x (t - 1) + w t • x t := by
  cases t <;> simp [weightedRunningAvg]

@[simp, grind =]
theorem weightedRunningAvg_zero (w : ℕ → ℝ) (x : ℕ → E) :
    weightedRunningAvg w x 0 = x 0 := rfl

@[simp, grind =]
theorem weightedRunningAvg_succ (w : ℕ → ℝ) (x : ℕ → E) (t : ℕ) :
    weightedRunningAvg w x (t + 1) =
      (1 - w (t + 1)) • weightedRunningAvg w x t + w (t + 1) • x (t + 1) := rfl

@[simp, grind =]
theorem weightedRunningAvg_apply {ι : Type*} (w : ℕ → ℝ) (x : ℕ → ι → E) (t : ℕ) (a : ι) :
    weightedRunningAvg w x t a = weightedRunningAvg w (fun i ↦ x i a) t := by
  induction t with
  | zero => rfl
  | succ n ihn => simp [ihn]

/-- Convex-set invariance of `weightedRunningAvg`. -/
theorem weightedRunningAvg_mem {S : Set E} (hS : Convex ℝ S) {w : ℕ → ℝ} {x : ℕ → E} {t : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 t, w i ∈ Set.Icc (0 : ℝ) 1) (hx : ∀ i ≤ t, x i ∈ S) :
    weightedRunningAvg w x t ∈ S := by
  induction t with
  | zero => simpa using hx 0 le_rfl
  | succ n ihn =>
    have hw_prev : ∀ i ∈ Finset.Icc 1 n, w i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      hw i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)
    have hwn := hw (n + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    exact (convex_iff_add_mem.1 hS) (ihn hw_prev fun i hi ↦ hx i (Nat.le_succ_of_le hi))
      (hx (n + 1) le_rfl) (sub_nonneg.2 hwn.2) hwn.1 (by ring)

/-- Convex-set invariance of `weightedRunningAvg` along the domain of a convex function. -/
theorem weightedRunningAvg_mem_of_convexOn {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h)
    {w : ℕ → ℝ} {x : ℕ → E} {t : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 t, w i ∈ Set.Icc (0 : ℝ) 1) (hx : ∀ i ≤ t, x i ∈ S) :
    weightedRunningAvg w x t ∈ S :=
  weightedRunningAvg_mem hconv.1 hw hx

/-- One-step convexity inequality for `weightedRunningAvg` under `ConvexOn ℝ S h`. -/
theorem convexOn_weightedRunningAvg_succ_le {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h)
    {w : ℕ → ℝ} {x : ℕ → E} {t : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 (t + 1), w i ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ i ≤ t + 1, x i ∈ S) :
    h (weightedRunningAvg w x (t + 1)) ≤
      (1 - w (t + 1)) * h (weightedRunningAvg w x t) + w (t + 1) * h (x (t + 1)) := by
  have hw_prev : ∀ i ∈ Finset.Icc 1 t, w i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    hw i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)
  have hprev := weightedRunningAvg_mem hconv.1 hw_prev fun i hi ↦ hx i (Nat.le_succ_of_le hi)
  have hwt := hw (t + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  simpa [smul_eq_mul] using hconv.2 hprev (hx (t + 1) le_rfl) (sub_nonneg.2 hwt.2) hwt.1 (by ring)

end WeightedRunningAvg

/-! ### 3. Coupled scalar and Bochner-expectation averaging theorems -/

section CoupledAveraging

/-- **Deterministic coupled averaging inequality.** Proven directly by induction on `t` from the
coupled scalar Lyapunov and convexity recurrences. -/
theorem averaging_coupled_rec_le {havg hx D ω δ : ℕ → ℝ} {c₁ c₂ : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂)
    (hδ : ∀ i ∈ Finset.Icc 1 t, 0 ≤ δ i ∧ 0 < 1 - c₁ * δ i ∧ 0 < 1 + c₂ * δ i)
    (h0 : havg 0 = hx 0)
    (havg_step : ∀ i ∈ Finset.Icc 1 t,
      havg i ≤ (1 - augAvgWeight c₁ c₂ δ i) * havg (i - 1) + augAvgWeight c₁ c₂ δ i * hx i)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ i * hx i ≤ (1 - c₁ * δ i) * D (i - 1) - (1 + c₂ * δ i) * D i + ω i) :
    havg t / (c₁ + c₂) + D t ≤
      avgGammaProd (augAvgWeight c₁ c₂ δ) t *
        (hx 0 / (c₁ + c₂) + D 0 +
          ∑ i ∈ Finset.Icc 1 t,
            ω i / (avgGammaProd (augAvgWeight c₁ c₂ δ) i * (1 + c₂ * δ i))) := by
  set w : ℕ → ℝ := augAvgWeight c₁ c₂ δ
  have hw_lt : ∀ i ∈ Finset.Icc 1 t, w i < 1 := fun i hi ↦
    augAvgWeight_lt_one (hδ i hi).2.1 (hδ i hi).2.2
  induction t with
  | zero => simp [h0]
  | succ n ihn =>
    have hsub : ∀ {P : ℕ → Prop}, (∀ i ∈ Finset.Icc 1 (n + 1), P i) →
        ∀ i ∈ Finset.Icc 1 n, P i := fun hP i hi ↦
      hP i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)
    have ih := ihn (hsub hδ) (hsub hrec) (hsub havg_step) (hsub hw_lt)
    have hn_mem : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hδn := hδ (n + 1) hn_mem
    have h1mw_pos : 0 < 1 - w (n + 1) := sub_pos.2 (hw_lt (n + 1) hn_mem)
    have hΓn1_pos : 0 < avgGammaProd w (n + 1) := avgGammaProd_pos hw_lt
    have hstep_avg : havg (n + 1) ≤ (1 - w (n + 1)) * havg n + w (n + 1) * hx (n + 1) := by
      simpa [w] using havg_step (n + 1) hn_mem
    have hstep_rec : δ (n + 1) * hx (n + 1) ≤
        (1 - c₁ * δ (n + 1)) * D n - (1 + c₂ * δ (n + 1)) * D (n + 1) + ω (n + 1) := by
      simpa using hrec (n + 1) hn_mem
    have havg_div : havg (n + 1) / (c₁ + c₂) ≤
        (1 - w (n + 1)) * (havg n / (c₁ + c₂)) + w (n + 1) * (hx (n + 1) / (c₁ + c₂)) := by
      have h1 := div_le_div_of_nonneg_right hstep_avg hc.le
      have h2 : ((1 - w (n + 1)) * havg n + w (n + 1) * hx (n + 1)) / (c₁ + c₂) =
          (1 - w (n + 1)) * (havg n / (c₁ + c₂)) + w (n + 1) * (hx (n + 1) / (c₁ + c₂)) := by ring
      linarith
    have hrec_div : w (n + 1) * (hx (n + 1) / (c₁ + c₂)) + D (n + 1) ≤
        (1 - w (n + 1)) * D n + ω (n + 1) / (1 + c₂ * δ (n + 1)) := by
      have h1 := div_le_div_of_nonneg_right hstep_rec hδn.2.2.le
      have h1mw := (one_sub_augAvgWeight_eq (c₁ := c₁) hδn.2.2.ne').symm
      have hw_div : w (n + 1) * (hx (n + 1) / (c₁ + c₂)) =
          (δ (n + 1) * hx (n + 1)) / (1 + c₂ * δ (n + 1)) := by
        simp only [w, augAvgWeight_def]; field_simp [hc.ne', hδn.2.2.ne']
      have hcancel : (1 + c₂ * δ (n + 1)) * D (n + 1) / (1 + c₂ * δ (n + 1)) = D (n + 1) :=
        mul_div_cancel_left₀ _ hδn.2.2.ne'
      have hsplit : ((1 - c₁ * δ (n + 1)) * D n - (1 + c₂ * δ (n + 1)) * D (n + 1) + ω (n + 1)) /
          (1 + c₂ * δ (n + 1)) + D (n + 1) =
          (1 - w (n + 1)) * D n + ω (n + 1) / (1 + c₂ * δ (n + 1)) := by
        rw [← h1mw, add_div, sub_div, mul_div_right_comm, hcancel]
        ring
      linarith [hw_div, h1, hsplit]
    have hcomb : havg (n + 1) / (c₁ + c₂) + D (n + 1) ≤
        (1 - w (n + 1)) * (havg n / (c₁ + c₂) + D n) + ω (n + 1) / (1 + c₂ * δ (n + 1)) := by
      linarith
    have hmul_ih := mul_le_mul_of_nonneg_left ih h1mw_pos.le
    have hmul_ih' : (1 - w (n + 1)) * (havg n / (c₁ + c₂) + D n) ≤
        avgGammaProd w (n + 1) *
          (hx 0 / (c₁ + c₂) + D 0 +
            ∑ i ∈ Finset.Icc 1 n, ω i / (avgGammaProd w i * (1 + c₂ * δ i))) := by
      calc (1 - w (n + 1)) * (havg n / (c₁ + c₂) + D n)
          ≤ (1 - w (n + 1)) * (avgGammaProd w n *
              (hx 0 / (c₁ + c₂) + D 0 +
                ∑ i ∈ Finset.Icc 1 n, ω i / (avgGammaProd w i * (1 + c₂ * δ i)))) := hmul_ih
        _ = ((1 - w (n + 1)) * avgGammaProd w n) *
              (hx 0 / (c₁ + c₂) + D 0 +
                ∑ i ∈ Finset.Icc 1 n, ω i / (avgGammaProd w i * (1 + c₂ * δ i))) := by ring
        _ = _ := by rw [avgGammaProd_succ, mul_comm (1 - w (n + 1))]
    have hlast : ω (n + 1) / (1 + c₂ * δ (n + 1)) =
        avgGammaProd w (n + 1) *
          (ω (n + 1) / (avgGammaProd w (n + 1) * (1 + c₂ * δ (n + 1)))) := by
      field_simp [hΓn1_pos.ne', hδn.2.2.ne']
    rw [Finset.sum_Icc_succ_top (by omega)]
    have halg : avgGammaProd w (n + 1) *
          (hx 0 / (c₁ + c₂) + D 0 +
            ∑ i ∈ Finset.Icc 1 n, ω i / (avgGammaProd w i * (1 + c₂ * δ i))) +
          avgGammaProd w (n + 1) *
            (ω (n + 1) / (avgGammaProd w (n + 1) * (1 + c₂ * δ (n + 1)))) =
        avgGammaProd w (n + 1) *
          (hx 0 / (c₁ + c₂) + D 0 +
            (∑ i ∈ Finset.Icc 1 n, ω i / (avgGammaProd w i * (1 + c₂ * δ i)) +
              ω (n + 1) / (avgGammaProd w (n + 1) * (1 + c₂ * δ (n + 1))))) := by ring
    linarith [hcomb, hmul_ih', hlast, halg]

/-- **Constant-parameter specialization of `averaging_coupled_rec_le`.** -/
theorem averaging_coupled_const_rec_le {havg hx D : ℕ → ℝ} {c₁ c₂ δ ω : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂) (hδ_pos : 0 < δ)
    (h1mc₁ : 0 < 1 - c₁ * δ) (h1pc₂ : 0 < 1 + c₂ * δ) (hω : 0 ≤ ω)
    (h0 : havg 0 = hx 0)
    (havg_step : ∀ i ∈ Finset.Icc 1 t,
      havg i ≤
        (1 - augAvgWeight c₁ c₂ (fun _ ↦ δ) i) * havg (i - 1) +
          augAvgWeight c₁ c₂ (fun _ ↦ δ) i * hx i)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ * hx i ≤ (1 - c₁ * δ) * D (i - 1) - (1 + c₂ * δ) * D i + ω) :
    havg t + (c₁ + c₂) * D t ≤
      ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t * (hx 0 + (c₁ + c₂) * D 0) + ω / δ := by
  set w : ℕ → ℝ := augAvgWeight c₁ c₂ (fun _ ↦ δ)
  have hbase := averaging_coupled_rec_le hc
    (fun _ _ ↦ ⟨hδ_pos.le, h1mc₁, h1pc₂⟩) h0 havg_step hrec
  have h1mw_eq : 1 - w 0 = (1 - c₁ * δ) / (1 + c₂ * δ) :=
    one_sub_augAvgWeight_eq (δ := fun _ ↦ δ) (t := 0) h1pc₂.ne'
  have hΓ_eq : ∀ n : ℕ, avgGammaProd w n = ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ n := fun n ↦ by
    change avgGammaProd (fun _ ↦ w 0) n = _
    rw [avgGammaProd_const, h1mw_eq]
  have hw_lt : ∀ i ∈ Finset.Icc 1 t, w i < 1 := fun _ _ ↦ augAvgWeight_lt_one h1mc₁ h1pc₂
  have hsum_id : (c₁ + c₂) * (avgGammaProd w t *
      ∑ i ∈ Finset.Icc 1 t, ω / (avgGammaProd w i * (1 + c₂ * δ))) =
      (ω / δ) * (1 - ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t) := by
    have hfactor : ∀ i ∈ Finset.Icc 1 t,
        (c₁ + c₂) * (ω / (avgGammaProd w i * (1 + c₂ * δ))) =
          (ω / δ) * (w i / avgGammaProd w i) := fun i _ ↦ by
      rw [show w i = δ * (c₁ + c₂) / (1 + c₂ * δ) from rfl]
      field_simp [hδ_pos.ne', h1pc₂.ne']
    calc (c₁ + c₂) * (avgGammaProd w t *
          ∑ i ∈ Finset.Icc 1 t, ω / (avgGammaProd w i * (1 + c₂ * δ)))
        = avgGammaProd w t *
            ∑ i ∈ Finset.Icc 1 t, (c₁ + c₂) * (ω / (avgGammaProd w i * (1 + c₂ * δ))) := by
            rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      _ = (ω / δ) * (avgGammaProd w t * ∑ i ∈ Finset.Icc 1 t, w i / avgGammaProd w i) := by
            rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]; ring
      _ = (ω / δ) * (1 - ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t) := by
            rw [avgGammaProd_mul_sum_Icc_div_avgGammaProd hw_lt, hΓ_eq t]
  have hscaled := mul_le_mul_of_nonneg_left hbase hc.le
  have hlhs : (c₁ + c₂) * (havg t / (c₁ + c₂) + D t) = havg t + (c₁ + c₂) * D t := by
    field_simp [hc.ne']
  have h0_eq : (c₁ + c₂) * (hx 0 / (c₁ + c₂) + D 0) = hx 0 + (c₁ + c₂) * D 0 := by
    field_simp [hc.ne']
  have hpow_nn : 0 ≤ ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t :=
    pow_nonneg (div_nonneg h1mc₁.le h1pc₂.le) t
  have hnoise_le : (ω / δ) * (1 - ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t) ≤ ω / δ := by
    linarith [mul_nonneg (div_nonneg hω hδ_pos.le) hpow_nn]
  calc havg t + (c₁ + c₂) * D t
      = (c₁ + c₂) * (havg t / (c₁ + c₂) + D t) := hlhs.symm
    _ ≤ avgGammaProd w t * ((c₁ + c₂) * (hx 0 / (c₁ + c₂) + D 0)) +
          (c₁ + c₂) * (avgGammaProd w t *
            ∑ i ∈ Finset.Icc 1 t, ω / (avgGammaProd w i * (1 + c₂ * δ))) := by linarith
    _ = ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t * (hx 0 + (c₁ + c₂) * D 0) +
          (ω / δ) * (1 - ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t) := by
        rw [hsum_id, hΓ_eq t, h0_eq]
    _ ≤ _ := by linarith

private lemma ae_mem_weightedRunningAvg_of_le {E Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {S : Set E} (hS : Convex ℝ S)
    {w : ℕ → ℝ} {x : ℕ → Ω → E} {t : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 t, w i ∈ Set.Icc (0 : ℝ) 1)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S) :
    ∀ i ≤ t, ∀ᵐ a ∂μ, weightedRunningAvg w x i a ∈ S := by
  intro i hit
  induction i with
  | zero => simpa using hxS 0 (Nat.zero_le t)
  | succ m ihm =>
    have hwm := hw (m + 1) (Finset.mem_Icc.2 ⟨by omega, hit⟩)
    filter_upwards [ihm (Nat.le_of_succ_le hit), hxS (m + 1) hit] with a ham hxa
    exact (convex_iff_add_mem.1 hS) ham hxa (sub_nonneg.2 hwm.2) hwm.1 (by ring)

private lemma integral_convexOn_weightedRunningAvg_step {E Ω : Type*} [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} {S : Set E} {h : E → ℝ}
    (hconv : ConvexOn ℝ S h) {w : ℕ → ℝ} {x : ℕ → Ω → E} {t : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 t, w i ∈ Set.Icc (0 : ℝ) 1)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hint_avg : ∀ i ≤ t, Integrable (fun a ↦ h (weightedRunningAvg w x i a)) μ) :
    ∀ i ∈ Finset.Icc 1 t,
      (∫ a, h (weightedRunningAvg w x i a) ∂μ) ≤
        (1 - w i) * (∫ a, h (weightedRunningAvg w x (i - 1) a) ∂μ) +
          w i * (∫ a, h (x i a) ∂μ) := by
  have hmem := ae_mem_weightedRunningAvg_of_le hconv.1 hw hxS
  intro i hi
  have hi_pos : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have hi_le : i ≤ t := (Finset.mem_Icc.1 hi).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi_pos
  have hm_le : m ≤ t := by omega
  have hwm := hw (m + 1) hi
  have hae : (fun a ↦ h (weightedRunningAvg w x (m + 1) a)) ≤ᵐ[μ] fun a ↦
      (1 - w (m + 1)) * h (weightedRunningAvg w x m a) + w (m + 1) * h (x (m + 1) a) := by
    filter_upwards [hmem m hm_le, hxS (m + 1) hi_le] with a ham hxa
    simpa [smul_eq_mul] using hconv.2 ham hxa (sub_nonneg.2 hwm.2) hwm.1 (by ring)
  have hint_rhs : Integrable (fun a ↦
      (1 - w (m + 1)) * h (weightedRunningAvg w x m a) + w (m + 1) * h (x (m + 1) a)) μ :=
    ((hint_avg m hm_le).const_mul (1 - w (m + 1))).add
      ((hint_x (m + 1) hi_le).const_mul (w (m + 1)))
  have hmono := integral_mono_ae (hint_avg (m + 1) hi_le) hint_rhs hae
  rw [integral_add ((hint_avg m hm_le).const_mul _) ((hint_x (m + 1) hi_le).const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  simpa [Nat.add_sub_cancel] using hmono

/-- Automatic integrability helper for nonnegative convex objectives along `weightedRunningAvg`:
if `0 ≤ h` on `S`, `h ∘ x i` is integrable, and `h ∘ weightedRunningAvg w x i` is a.e. strongly
measurable, then `h ∘ weightedRunningAvg w x i` is integrable for all `i ≤ t`. -/
theorem integrable_convexOn_weightedRunningAvg_of_nonneg
    {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h) (hnn : ∀ u ∈ S, 0 ≤ h u)
    {w : ℕ → ℝ} {x : ℕ → Ω → E} {t : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 t, w i ∈ Set.Icc (0 : ℝ) 1)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hmeas_avg : ∀ i ≤ t, AEStronglyMeasurable (fun a ↦ h (weightedRunningAvg w x i a)) μ) :
    ∀ i ≤ t, Integrable (fun a ↦ h (weightedRunningAvg w x i a)) μ := by
  have hmem := ae_mem_weightedRunningAvg_of_le hconv.1 hw hxS
  intro i hit
  induction i with
  | zero => simpa using hint_x 0 (Nat.zero_le t)
  | succ m ihm =>
    have hm_le : m ≤ t := Nat.le_of_succ_le hit
    have hwm := hw (m + 1) (Finset.mem_Icc.2 ⟨by omega, hit⟩)
    have hdom := ((ihm hm_le).const_mul (1 - w (m + 1))).add
      ((hint_x (m + 1) hit).const_mul (w (m + 1)))
    have hae_nn : ∀ᵐ a ∂μ, 0 ≤ h (weightedRunningAvg w x (m + 1) a) := by
      filter_upwards [hmem (m + 1) hit] with a ha using hnn _ ha
    have hae_le : ∀ᵐ a ∂μ, h (weightedRunningAvg w x (m + 1) a) ≤
        (1 - w (m + 1)) * h (weightedRunningAvg w x m a) + w (m + 1) * h (x (m + 1) a) := by
      filter_upwards [hmem m hm_le, hxS (m + 1) hit] with a ham hxa
      simpa [smul_eq_mul] using hconv.2 ham hxa (sub_nonneg.2 hwm.2) hwm.1 (by ring)
    exact hdom.mono_nonneg (hmeas_avg (m + 1) hit) hae_nn hae_le

/-- **Bochner-expectation coupled averaging inequality.** Applies `averaging_coupled_rec_le` to the
expected objective values `∫ a, h (weightedRunningAvg w x i a) ∂μ` and `∫ a, h (x i a) ∂μ`. -/
theorem integral_convexOn_weightedRunningAvg_le
    {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h)
    {x : ℕ → Ω → E} {δ D ω : ℕ → ℝ} {c₁ c₂ : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂)
    (hδ : ∀ i ∈ Finset.Icc 1 t, 0 ≤ δ i ∧ 0 < 1 - c₁ * δ i ∧ 0 < 1 + c₂ * δ i)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hint_avg : ∀ i ≤ t,
      Integrable (fun a ↦ h (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x i a)) μ)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ i * ∫ a, h (x i a) ∂μ ≤ (1 - c₁ * δ i) * D (i - 1) - (1 + c₂ * δ i) * D i + ω i) :
    (∫ a, h (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x t a) ∂μ) / (c₁ + c₂) + D t ≤
      avgGammaProd (augAvgWeight c₁ c₂ δ) t *
        ((∫ a, h (x 0 a) ∂μ) / (c₁ + c₂) + D 0 +
          ∑ i ∈ Finset.Icc 1 t,
            ω i / (avgGammaProd (augAvgWeight c₁ c₂ δ) i * (1 + c₂ * δ i))) := by
  have hw_mem : ∀ i ∈ Finset.Icc 1 t, augAvgWeight c₁ c₂ δ i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨augAvgWeight_nonneg hc.le (hδ i hi).1 (hδ i hi).2.2.le,
      augAvgWeight_le_one (hδ i hi).2.1.le (hδ i hi).2.2⟩
  exact averaging_coupled_rec_le
    (havg := fun i ↦ ∫ a, h (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x i a) ∂μ)
    (hx := fun i ↦ ∫ a, h (x i a) ∂μ) hc hδ rfl
    (integral_convexOn_weightedRunningAvg_step hconv hw_mem hxS hint_x hint_avg) hrec

/-- Nonnegative-objective variant of `integral_convexOn_weightedRunningAvg_le`. -/
theorem integral_convexOn_weightedRunningAvg_le_of_nonneg
    {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h) (hnn : ∀ u ∈ S, 0 ≤ h u)
    {x : ℕ → Ω → E} {δ D ω : ℕ → ℝ} {c₁ c₂ : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂)
    (hδ : ∀ i ∈ Finset.Icc 1 t, 0 ≤ δ i ∧ 0 < 1 - c₁ * δ i ∧ 0 < 1 + c₂ * δ i)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hmeas_avg : ∀ i ≤ t,
      AEStronglyMeasurable (fun a ↦ h (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x i a)) μ)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ i * ∫ a, h (x i a) ∂μ ≤ (1 - c₁ * δ i) * D (i - 1) - (1 + c₂ * δ i) * D i + ω i) :
    (∫ a, h (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x t a) ∂μ) / (c₁ + c₂) + D t ≤
      avgGammaProd (augAvgWeight c₁ c₂ δ) t *
        ((∫ a, h (x 0 a) ∂μ) / (c₁ + c₂) + D 0 +
          ∑ i ∈ Finset.Icc 1 t,
            ω i / (avgGammaProd (augAvgWeight c₁ c₂ δ) i * (1 + c₂ * δ i))) := by
  have hw_mem : ∀ i ∈ Finset.Icc 1 t, augAvgWeight c₁ c₂ δ i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨augAvgWeight_nonneg hc.le (hδ i hi).1 (hδ i hi).2.2.le,
      augAvgWeight_le_one (hδ i hi).2.1.le (hδ i hi).2.2⟩
  exact integral_convexOn_weightedRunningAvg_le hconv hc hδ hxS hint_x
    (integrable_convexOn_weightedRunningAvg_of_nonneg hconv hnn hw_mem hxS hint_x hmeas_avg) hrec

/-- **Constant-parameter Bochner-expectation coupled averaging inequality.** -/
theorem integral_convexOn_weightedRunningAvg_const_le
    {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h)
    {x : ℕ → Ω → E} {D : ℕ → ℝ} {c₁ c₂ δ ω : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂) (hδ_pos : 0 < δ)
    (h1mc₁ : 0 < 1 - c₁ * δ) (h1pc₂ : 0 < 1 + c₂ * δ) (hω : 0 ≤ ω)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hint_avg : ∀ i ≤ t,
      Integrable
        (fun a ↦ h (weightedRunningAvg (augAvgWeight c₁ c₂ (fun _ ↦ δ)) x i a)) μ)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ * ∫ a, h (x i a) ∂μ ≤ (1 - c₁ * δ) * D (i - 1) - (1 + c₂ * δ) * D i + ω) :
    (∫ a, h (weightedRunningAvg (augAvgWeight c₁ c₂ (fun _ ↦ δ)) x t a) ∂μ) + (c₁ + c₂) * D t ≤
      ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t * ((∫ a, h (x 0 a) ∂μ) + (c₁ + c₂) * D 0) + ω / δ := by
  have hw_mem : ∀ i ∈ Finset.Icc 1 t, augAvgWeight c₁ c₂ (fun _ ↦ δ) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ ↦ ⟨augAvgWeight_nonneg hc.le hδ_pos.le h1pc₂.le, augAvgWeight_le_one h1mc₁.le h1pc₂⟩
  exact averaging_coupled_const_rec_le
    (havg := fun i ↦ ∫ a, h (weightedRunningAvg (augAvgWeight c₁ c₂ (fun _ ↦ δ)) x i a) ∂μ)
    (hx := fun i ↦ ∫ a, h (x i a) ∂μ) hc hδ_pos h1mc₁ h1pc₂ hω rfl
    (integral_convexOn_weightedRunningAvg_step hconv hw_mem hxS hint_x hint_avg) hrec

/-- Nonnegative-objective variant of `integral_convexOn_weightedRunningAvg_const_le`. -/
theorem integral_convexOn_weightedRunningAvg_const_le_of_nonneg
    {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h) (hnn : ∀ u ∈ S, 0 ≤ h u)
    {x : ℕ → Ω → E} {D : ℕ → ℝ} {c₁ c₂ δ ω : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂) (hδ_pos : 0 < δ)
    (h1mc₁ : 0 < 1 - c₁ * δ) (h1pc₂ : 0 < 1 + c₂ * δ) (hω : 0 ≤ ω)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hmeas_avg : ∀ i ≤ t,
      AEStronglyMeasurable
        (fun a ↦ h (weightedRunningAvg (augAvgWeight c₁ c₂ (fun _ ↦ δ)) x i a)) μ)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ * ∫ a, h (x i a) ∂μ ≤ (1 - c₁ * δ) * D (i - 1) - (1 + c₂ * δ) * D i + ω) :
    (∫ a, h (weightedRunningAvg (augAvgWeight c₁ c₂ (fun _ ↦ δ)) x t a) ∂μ) + (c₁ + c₂) * D t ≤
      ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ t * ((∫ a, h (x 0 a) ∂μ) + (c₁ + c₂) * D 0) + ω / δ := by
  have hw_mem : ∀ i ∈ Finset.Icc 1 t, augAvgWeight c₁ c₂ (fun _ ↦ δ) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ ↦ ⟨augAvgWeight_nonneg hc.le hδ_pos.le h1pc₂.le, augAvgWeight_le_one h1mc₁.le h1pc₂⟩
  exact integral_convexOn_weightedRunningAvg_const_le hconv hc hδ_pos h1mc₁ h1pc₂ hω hxS hint_x
    (integrable_convexOn_weightedRunningAvg_of_nonneg hconv hnn hw_mem hxS hint_x hmeas_avg) hrec

/-- **Jensen-inequality corollary for the expected running average** over a probability space
`(Ω, μ)` (`[IsProbabilityMeasure μ]`). -/
theorem convexOn_integral_weightedRunningAvg_le
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ S h) (hcont : ContinuousOn h S)
    (hclosed : IsClosed S)
    {x : ℕ → Ω → E} {δ D ω : ℕ → ℝ} {c₁ c₂ : ℝ} {t : ℕ}
    (hc : 0 < c₁ + c₂)
    (hδ : ∀ i ∈ Finset.Icc 1 t, 0 ≤ δ i ∧ 0 < 1 - c₁ * δ i ∧ 0 < 1 + c₂ * δ i)
    (hxS : ∀ i ≤ t, ∀ᵐ a ∂μ, x i a ∈ S)
    (hint_avg_E : Integrable (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x t) μ)
    (hint_x : ∀ i ≤ t, Integrable (fun a ↦ h (x i a)) μ)
    (hint_avg : ∀ i ≤ t,
      Integrable (fun a ↦ h (weightedRunningAvg (augAvgWeight c₁ c₂ δ) x i a)) μ)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      δ i * ∫ a, h (x i a) ∂μ ≤ (1 - c₁ * δ i) * D (i - 1) - (1 + c₂ * δ i) * D i + ω i) :
    h (∫ a, weightedRunningAvg (augAvgWeight c₁ c₂ δ) x t a ∂μ) / (c₁ + c₂) + D t ≤
      avgGammaProd (augAvgWeight c₁ c₂ δ) t *
        ((∫ a, h (x 0 a) ∂μ) / (c₁ + c₂) + D 0 +
          ∑ i ∈ Finset.Icc 1 t,
            ω i / (avgGammaProd (augAvgWeight c₁ c₂ δ) i * (1 + c₂ * δ i))) := by
  have hw_mem : ∀ i ∈ Finset.Icc 1 t, augAvgWeight c₁ c₂ δ i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨augAvgWeight_nonneg hc.le (hδ i hi).1 (hδ i hi).2.2.le,
      augAvgWeight_le_one (hδ i hi).2.1.le (hδ i hi).2.2⟩
  have hmem_t := ae_mem_weightedRunningAvg_of_le hconv.1 hw_mem hxS t le_rfl
  have hjensen := hconv.map_integral_le hcont hclosed hmem_t hint_avg_E (hint_avg t le_rfl)
  have hmain := integral_convexOn_weightedRunningAvg_le hconv hc hδ hxS hint_x hint_avg hrec
  linarith [div_le_div_of_nonneg_right hjensen hc.le]

end CoupledAveraging

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete evaluation of `avgGammaProd_harmonic` and `sum_Icc_div_avgGammaProd_add_one` on the
nontrivial carrier `ℝ` at `t = 3`. -/
theorem avgGammaProd_harmonic_three_witness :
    avgGammaProd (fun i ↦ 1 / ((i : ℝ) + 1)) 3 = 1 / 4 ∧
      (∑ i ∈ Finset.Icc (1 : ℕ) 3,
        (1 / ((i : ℝ) + 1)) / avgGammaProd (fun i ↦ 1 / ((i : ℝ) + 1)) i) + 1 = 4 := by
  refine ⟨by rw [avgGammaProd_harmonic]; norm_num, ?_⟩
  rw [sum_Icc_div_avgGammaProd_add_one (fun i hi ↦ by
    have : (1 : ℝ) ≤ i := Nat.one_le_cast.2 (Finset.mem_Icc.1 hi).1
    rw [div_lt_one (by linarith)]; linarith), avgGammaProd_harmonic]
  norm_num

/-- Concrete non-vacuity witness evaluating `integral_convexOn_weightedRunningAvg_const_le` on the
nontrivial `Bool` probability space `(1 / 2) • dirac true + (1 / 2) • dirac false` with
`h(x) = x ^ 2`, `c₁ = 1`, `c₂ = 0`, `δ = 1 / 2`, and `t = 2`. -/
theorem averaging_coupled_const_rec_witness :
    let μ : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let x : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then 2 else if b then 1 else -1
    let w : ℕ → ℝ := augAvgWeight 1 0 (fun _ ↦ 1 / 2)
    IsProbabilityMeasure μ ∧
      (∫ a, (weightedRunningAvg w x 2 a) ^ 2 ∂μ) + (1 + 0) * ((1 : ℝ) / 2) ≤
        ((1 - 1 * (1 / 2 : ℝ)) / (1 + 0 * (1 / 2 : ℝ))) ^ 2 *
          ((∫ a, (x 0 a) ^ 2 ∂μ) + (1 + 0) * (2 : ℝ)) + (1 / 2 : ℝ) / (1 / 2 : ℝ) ∧
      (∫ a, (weightedRunningAvg w x 2 a) ^ 2 ∂μ) + (1 / 2 : ℝ) = 21 / 16 := by
  let μ : Measure Bool :=
    (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  let x : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then 2 else if b then 1 else -1
  let w : ℕ → ℝ := augAvgWeight 1 0 (fun _ ↦ 1 / 2)
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have hw_val : ∀ i : ℕ, w i = 1 / 2 := fun _ ↦ by norm_num [w, augAvgWeight_def]
  have hint_bool : ∀ f : Bool → ℝ, Integrable f μ ∧
      ∫ a, f a ∂μ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    have ht : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    have hf : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    refine ⟨ht.add_measure hf, ?_⟩
    rw [integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  let D : ℕ → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 1 / 2
  have hrec : ∀ i ∈ Finset.Icc 1 2,
      (1 / 2 : ℝ) * ∫ a, (x i a) ^ 2 ∂μ ≤
        (1 - 1 * (1 / 2 : ℝ)) * D (i - 1) - (1 + 0 * (1 / 2 : ℝ)) * D i + (1 / 2 : ℝ) := by
    intro i hi
    have hi_ne : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
    rw [(hint_bool fun a ↦ (x i a) ^ 2).2]
    have hx_eval : (1 / 2 : ℝ) * (x i true) ^ 2 + (1 / 2 : ℝ) * (x i false) ^ 2 = 1 := by
      simp [x, hi_ne]; norm_num
    rw [hx_eval]
    rcases (by have := Finset.mem_Icc.1 hi; omega : i = 1 ∨ i = 2) with rfl | rfl <;>
      norm_num [D]
  have hmain := integral_convexOn_weightedRunningAvg_const_le
    (Even.convexOn_pow (by decide : Even 2))
    (by norm_num : (0 : ℝ) < 1 + 0) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 - 1 * (1 / 2)) (by norm_num : (0 : ℝ) < 1 + 0 * (1 / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun _ _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (fun i _ ↦ (hint_bool fun a ↦ (x i a) ^ 2).1)
    (fun i _ ↦ (hint_bool fun a ↦ (weightedRunningAvg w x i a) ^ 2).1) hrec
  dsimp [D] at hmain
  have heval_avg : (∫ a, (weightedRunningAvg w x 2 a) ^ 2 ∂μ) + (1 / 2 : ℝ) = 21 / 16 := by
    have hpt : weightedRunningAvg w x 2 true = 5 / 4 ∧
        weightedRunningAvg w x 2 false = -1 / 4 := by
      constructor <;> · rw [weightedRunningAvg_apply]; simp [hw_val, x]; norm_num
    rw [(hint_bool fun a ↦ (weightedRunningAvg w x 2 a) ^ 2).2, hpt.1, hpt.2]
    norm_num
  exact ⟨⟨hμ_univ⟩, hmain, heval_avg⟩

/-- **Sharpness of `0 < 1 - c₁ * δ i` in `averaging_coupled_rec_le`.** Allowing `1 - c₁ * δ i < 0`
(`c₁ = 2`, `c₂ = 0`, `δ ≡ 1`) refutes the bound at `t = 2` (`1 > 0`). -/
theorem exists_not_averaging_coupled_rec_of_neg_sub :
    ∃ (havg hx D ω δ : ℕ → ℝ) (c₁ c₂ : ℝ),
      0 < c₁ + c₂ ∧
      (∀ i ∈ Finset.Icc 1 2, 0 ≤ δ i ∧ 0 < 1 + c₂ * δ i) ∧
      havg 0 = hx 0 ∧
      (∀ i ∈ Finset.Icc 1 2,
        havg i ≤ (1 - augAvgWeight c₁ c₂ δ i) * havg (i - 1) + augAvgWeight c₁ c₂ δ i * hx i) ∧
      (∀ i ∈ Finset.Icc 1 2,
        δ i * hx i ≤ (1 - c₁ * δ i) * D (i - 1) - (1 + c₂ * δ i) * D i + ω i) ∧
      ¬ (havg 2 / (c₁ + c₂) + D 2 ≤
          avgGammaProd (augAvgWeight c₁ c₂ δ) 2 *
            (hx 0 / (c₁ + c₂) + D 0 +
              ∑ i ∈ Finset.Icc 1 2,
                ω i / (avgGammaProd (augAvgWeight c₁ c₂ δ) i * (1 + c₂ * δ i)))) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun i ↦ if i = 2 then 1 else 0, fun _ ↦ 1, fun _ ↦ 1,
    2, 0, by norm_num, fun _ _ ↦ by norm_num, rfl, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · intro i hi
    rcases (by have := Finset.mem_Icc.1 hi; omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num
  · have hw : ∀ i : ℕ, augAvgWeight 2 0 (fun _ ↦ 1) i = 2 := fun _ ↦ by
      norm_num [augAvgWeight_def]
    have hpair : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
    rw [hpair, Finset.sum_pair (by norm_num)]
    simp [hw]
    norm_num

/-- **Sharpness of `0 < c₁ + c₂` in `averaging_coupled_const_rec_le`.** Allowing `c₁ + c₂ < 0`
(`c₁ = -1`, `c₂ = 0`, `δ = 1`, `ω = 0`) refutes `averaging_coupled_const_rec_le` at `t = 1`. -/
theorem exists_not_averaging_coupled_const_rec_of_neg_sum :
    ∃ (havg hx D : ℕ → ℝ) (c₁ c₂ δ ω : ℝ),
      c₁ + c₂ < 0 ∧
      0 < δ ∧ 0 < 1 - c₁ * δ ∧ 0 < 1 + c₂ * δ ∧ 0 ≤ ω ∧
      havg 0 = hx 0 ∧
      (∀ i ∈ Finset.Icc 1 1,
        havg i ≤
          (1 - augAvgWeight c₁ c₂ (fun _ ↦ δ) i) * havg (i - 1) +
            augAvgWeight c₁ c₂ (fun _ ↦ δ) i * hx i) ∧
      (∀ i ∈ Finset.Icc 1 1,
        δ * hx i ≤ (1 - c₁ * δ) * D (i - 1) - (1 + c₂ * δ) * D i + ω) ∧
      ¬ (havg 1 + (c₁ + c₂) * D 1 ≤
          ((1 - c₁ * δ) / (1 + c₂ * δ)) ^ 1 * (hx 0 + (c₁ + c₂) * D 0) + ω / δ) := by
  refine ⟨fun i ↦ if i = 0 then 0 else -1, fun i ↦ if i = 0 then 0 else 1,
    fun i ↦ if i = 0 then 1 else 0, -1, 0, 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, rfl, ?_, ?_, by norm_num⟩
  · intro i hi
    obtain rfl : i = 1 := by have := Finset.mem_Icc.1 hi; omega
    norm_num [augAvgWeight_def]
  · intro i hi
    obtain rfl : i = 1 := by have := Finset.mem_Icc.1 hi; omega
    norm_num

end Witnesses

end Optimization

end
