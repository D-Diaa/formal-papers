/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Stagewise Minibatch and Geometric-Decay Restart Schedulers

Non-asymptotic stagewise restart accuracy guarantees and total sample/iteration complexity bounds:
1. **Stagewise minibatch doubling (`Optimization.minibatchRestartK`,
   `Optimization.minibatchRestartInitSteps`, `Optimization.minibatchRestartStageSteps`,
   `Optimization.minibatchRestartSampleBudget`)**: exponentially increasing minibatch sizes
   `m_k = 2^k` (`k ≥ 1`), accuracy guarantee `Optimization.minibatchRestart_error_le`, and
   sample-budget bounds `Optimization.minibatchRestartSampleBudget_le` and
   `Optimization.minibatchRestartSampleBudget_le_of_le`.
2. **Stagewise geometric step-size decay (`Optimization.geomRestartK`,
   `Optimization.geomRestartInitSteps`, `Optimization.geomRestartStageSteps`,
   `Optimization.geomRestartTotalSteps`)**: halving step sizes `δ_k = δ₀ / 2^k` under an
   arbitrary contraction rate map `ψ : ℝ → ℝ`, accuracy theorem
   `Optimization.geomRestart_error_le`, and linear-rate iteration complexity bounds
   `Optimization.geomRestartTotalSteps_le_of_linear` and
   `Optimization.geomRestartTotalSteps_le_of_linear_of_le`.
3. **Non-vacuity and sharpness witnesses**: concrete multi-stage witnesses and counterexamples.

## Main declarations

- `Optimization.minibatchRestartK`, `Optimization.minibatchRestartK_def`,
  `Optimization.minibatchRestartInitSteps`, `Optimization.minibatchRestartInitSteps_def`,
  `Optimization.minibatchRestartInitSteps_zero_delta`,
  `Optimization.minibatchRestartInitSteps_zero_tau`,
  `Optimization.minibatchRestartStageSteps`, `Optimization.minibatchRestartStageSteps_def`,
  `Optimization.minibatchRestartStageSteps_zero_tau`,
  `Optimization.minibatchRestartSampleBudget`, `Optimization.minibatchRestartSampleBudget_def`,
  `Optimization.minibatchRestartSampleBudget_zero_tau`,
  `Optimization.minibatchRestart_error_le`, `Optimization.minibatchRestartSampleBudget_le`,
  `Optimization.minibatchRestartSampleBudget_le_of_le`.
- `Optimization.geomRestartK`, `Optimization.geomRestartK_def`,
  `Optimization.geomRestartInitSteps`, `Optimization.geomRestartInitSteps_def`,
  `Optimization.geomRestartInitSteps_zero_delta`,
  `Optimization.geomRestartStageSteps`, `Optimization.geomRestartStageSteps_def`,
  `Optimization.geomRestartTotalSteps`, `Optimization.geomRestartTotalSteps_def`,
  `Optimization.geomRestart_error_le`, `Optimization.geomRestartTotalSteps_le_of_linear`,
  `Optimization.geomRestartTotalSteps_le_of_linear_of_le`.
- `Optimization.minibatchRestart_error_witness`, `Optimization.geomRestart_linear_witness`,
  `Optimization.exists_not_minibatchRestart_error_of_zero_tau`,
  `Optimization.exists_not_minibatchRestart_error_before_K`.
-/

@[expose] public section

noncomputable section

open Set BigOperators

namespace Optimization

private lemma le_cast_intToNat_ceil (x : ℝ) : x ≤ ((Int.toNat ⌈x⌉ : ℕ) : ℝ) := by
  have h2 : ((⌈x⌉ : ℤ) : ℝ) ≤ ((Int.toNat ⌈x⌉ : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat ⌈x⌉
  exact (Int.le_ceil x).trans h2

private lemma cast_intToNat_ceil_le (x : ℝ) : ((Int.toNat ⌈x⌉ : ℕ) : ℝ) ≤ max 0 (x + 1) := by
  by_cases h : 0 ≤ ⌈x⌉
  · have hcast : ((Int.toNat ⌈x⌉ : ℕ) : ℝ) = (⌈x⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hcast]
    exact (Int.ceil_lt_add_one x).le.trans (le_max_right _ _)
  · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]; exact le_max_left _ _

private lemma one_sub_pow_intToNat_ceil_le {τ α C : ℝ}
    (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hC : 0 < C) :
    C * (1 - τ) ^ Int.toNat ⌈τ⁻¹ * Real.log (C / α)⌉ ≤ α := by
  set T : ℕ := Int.toNat ⌈τ⁻¹ * Real.log (C / α)⌉
  have hT := le_cast_intToNat_ceil (τ⁻¹ * Real.log (C / α))
  have hlog_le : Real.log (C / α) ≤ τ * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT hτ.1.le
    rwa [← mul_assoc, mul_inv_cancel₀ hτ.1.ne', one_mul] at hmul
  have hexp_le : Real.exp (-τ * (T : ℝ)) ≤ α / C := by
    have hneg : -τ * (T : ℝ) ≤ Real.log (α / C) := by
      have hinv : Real.log (α / C) = -Real.log (C / α) := by rw [← inv_div C α, Real.log_inv]
      linarith
    calc Real.exp (-τ * (T : ℝ))
        ≤ Real.exp (Real.log (α / C)) := Real.exp_le_exp.mpr hneg
      _ = α / C := Real.exp_log (div_pos hα hC)
  have hpow_le : (1 - τ) ^ T ≤ Real.exp (-τ * (T : ℝ)) := by
    calc (1 - τ) ^ T
        ≤ (Real.exp (-τ)) ^ T := pow_le_pow_left₀ (sub_nonneg.2 hτ.2)
            (by linarith [Real.add_one_le_exp (-τ)]) T
      _ = Real.exp (-τ * (T : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc C * (1 - τ) ^ T
      ≤ C * Real.exp (-τ * (T : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC.le
    _ ≤ C * (α / C) := mul_le_mul_of_nonneg_left hexp_le hC.le
    _ = α := mul_div_cancel₀ α hC.ne'

private lemma one_sub_pow_init_mul_le {C τ Δ ε : ℝ} (hC : 0 < C)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    C * (1 - τ) ^ Int.toNat ⌈τ⁻¹ * Real.log (2 * C * Δ / ε)⌉ * Δ ≤ ε / 2 := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simpa using (by positivity : 0 ≤ ε / 2)
  · have hbound := one_sub_pow_intToNat_ceil_le hτ (div_pos hε (mul_pos two_pos hΔ_pos)) hC
    rw [show C / (ε / (2 * Δ)) = 2 * C * Δ / ε by field_simp [hΔ_pos.ne', hε.ne']] at hbound
    calc C * (1 - τ) ^ Int.toNat ⌈τ⁻¹ * Real.log (2 * C * Δ / ε)⌉ * Δ
        ≤ (ε / (2 * Δ)) * Δ := mul_le_mul_of_nonneg_right hbound hΔ_pos.le
      _ = ε / 2 := by field_simp [hΔ_pos.ne']

private lemma one_sub_pow_stage_le {C τ : ℝ} (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    C * (1 - τ) ^ Int.toNat ⌈τ⁻¹ * Real.log (4 * C)⌉ ≤ 1 / 4 := by
  have hbound := one_sub_pow_intToNat_ceil_le hτ (by norm_num : (0 : ℝ) < 1 / 4) hC
  rwa [show C / (1 / 4 : ℝ) = 4 * C by ring] at hbound

private lemma one_le_log_four_mul {C : ℝ} (hC : 1 ≤ C) : 1 ≤ Real.log (4 * C) := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 / Real.exp (1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, ← one_div] at h
    linarith
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    linarith [(le_div_iff₀ (Real.exp_pos (1 / 2))).1 hhalf]
  have hexp_le : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 2 * (1 / 2 : ℝ) by ring, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul]
    nlinarith [Real.exp_pos (1 / 2)]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (4 * C) := Real.log_le_log (Real.exp_pos 1) (by linarith)

private lemma stagewise_geometric_error_le {a r : ℕ → ℝ} {r₀ B Δ ε : ℝ} {K : ℕ}
    (hB : 0 < B) (hε : 0 < ε) (hr₀_bound : r₀ * Δ ≤ ε / 2)
    (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k ∧ r k ≤ 1 / 4)
    (hK : 1 + Real.logb 2 (B / ε) ≤ (K : ℝ))
    (ha0 : a 0 ≤ r₀ * Δ + B)
    (hak : ∀ k ∈ Finset.Icc 1 K, a k ≤ r k * a (k - 1) + B / 2 ^ k) :
    a K ≤ ε := by
  have hinv : ∀ k ≤ K, a k ≤ (1 / 4 : ℝ) ^ k * (ε / 2) + (2 - (1 / 2 : ℝ) ^ k) * (B / 2 ^ k) := by
    intro k hk
    induction k with
    | zero => simpa using ha0.trans (by linarith)
    | succ m ihm =>
      have hm1_mem : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, hk⟩
      have hrm := hr (m + 1) hm1_mem
      have hstep : a (m + 1) ≤ r (m + 1) * a m + B / 2 ^ (m + 1) := by
        simpa [Nat.add_sub_cancel] using hak (m + 1) hm1_mem
      have hrhs_pos : 0 ≤ (1 / 4 : ℝ) ^ m * (ε / 2) + (2 - (1 / 2 : ℝ) ^ m) * (B / 2 ^ m) := by
        have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (2 - (1 / 2 : ℝ) ^ m) * (B / 2 ^ m) :=
          mul_nonneg (by linarith) (by positivity)
        have h3 : 0 ≤ (1 / 4 : ℝ) ^ m * (ε / 2) := by positivity
        linarith
      have hmul := (mul_le_mul_of_nonneg_left (ihm (Nat.le_of_succ_le hk)) hrm.1).trans
        (mul_le_mul_of_nonneg_right hrm.2 hrhs_pos)
      have halg : (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ m * (ε / 2) + (2 - (1 / 2 : ℝ) ^ m) * (B / 2 ^ m)) +
          B / 2 ^ (m + 1) =
          (1 / 4 : ℝ) ^ (m + 1) * (ε / 2) + (2 - (1 / 2 : ℝ) ^ (m + 1)) * (B / 2 ^ (m + 1)) := by
        rw [pow_succ', pow_succ', pow_succ']; ring
      linarith
  have hB2_le : B / 2 ^ K ≤ ε / 2 := by
    have hlog_eq : Real.logb 2 (2 * B / ε) = 1 + Real.logb 2 (B / ε) := by
      rw [show 2 * B / ε = 2 * (B / ε) by ring,
        Real.logb_mul (by norm_num) (div_pos hB hε).ne', Real.logb_self_eq_one (by norm_num)]
    have hpow := (Real.logb_le_iff_le_rpow (by norm_num) (div_pos (mul_pos two_pos hB) hε)).1
      (by linarith : Real.logb 2 (2 * B / ε) ≤ (K : ℝ))
    rw [Real.rpow_natCast, div_le_iff₀ hε] at hpow
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu_le : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hstep2 := mul_le_mul_of_nonneg_left hB2_le (show 0 ≤ 2 - (1 / 2 : ℝ) ^ K by linarith)
  have hquad : 2 - (1 / 2 : ℝ) ^ K + (1 / 4 : ℝ) ^ K ≤ 2 := by
    have hsq : (1 / 4 : ℝ) ^ K = ((1 / 2 : ℝ) ^ K) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ K by positivity]
  have hlast := mul_le_mul_of_nonneg_right hquad (show 0 ≤ ε / 2 by linarith)
  linarith [hinv K le_rfl]

private lemma sum_Icc_two_pow_le {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∑ k ∈ Finset.Icc 1 (Int.toNat ⌈1 + Real.logb 2 (B / ε)⌉), (2 : ℝ) ^ k ≤ 8 * (B / ε) := by
  set K : ℕ := Int.toNat ⌈1 + Real.logb 2 (B / ε)⌉
  by_cases hK0 : K = 0
  · simp only [hK0]
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty]
    positivity
  · have hceil_pos : 0 < ⌈1 + Real.logb 2 (B / ε)⌉ := by
      by_contra hle
      exact hK0 (Int.toNat_of_nonpos (le_of_not_gt hle))
    have hK_lt : (K : ℝ) < 2 + Real.logb 2 (B / ε) := by
      have hcast : (K : ℝ) = (⌈1 + Real.logb 2 (B / ε)⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hceil_pos.le
      rw [hcast]
      linarith [Int.ceil_lt_add_one (1 + Real.logb 2 (B / ε))]
    have hpow_le : (2 : ℝ) ^ K ≤ 4 * (B / ε) := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ (K : ℝ)
          ≤ (2 : ℝ) ^ (2 + Real.logb 2 (B / ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_lt.le
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ Real.logb 2 (B / ε) := Real.rpow_add (by norm_num) _ _
        _ = 4 * (B / ε) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hB hε)]; norm_num
    have hgeom : ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k + 2 = (2 : ℝ) ^ (K + 1) := by
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_Icc_succ_top (by omega), pow_succ (2 : ℝ) (m + 1)]; linarith
    rw [pow_succ'] at hgeom; linarith

/-! ### 1. Stagewise minibatch restart scheduler -/

section MinibatchRestart

/-- Number of doubling minibatch stages `K = Int.toNat ⌈1 + log₂(B / ε)⌉`. -/
def minibatchRestartK (B ε : ℝ) : ℕ := Int.toNat ⌈1 + Real.logb 2 (B / ε)⌉

/-- Defining formula for `minibatchRestartK`. -/
theorem minibatchRestartK_def (B ε : ℝ) :
    minibatchRestartK B ε = Int.toNat ⌈1 + Real.logb 2 (B / ε)⌉ := rfl

/-- Initial stage iteration count `T₀ = Int.toNat ⌈τ⁻¹ * log(2 C Δ / ε)⌉`. -/
def minibatchRestartInitSteps (C Δ τ ε : ℝ) : ℕ := Int.toNat ⌈τ⁻¹ * Real.log (2 * C * Δ / ε)⌉

/-- Defining formula for `minibatchRestartInitSteps`. -/
theorem minibatchRestartInitSteps_def (C Δ τ ε : ℝ) :
    minibatchRestartInitSteps C Δ τ ε = Int.toNat ⌈τ⁻¹ * Real.log (2 * C * Δ / ε)⌉ := rfl

@[simp, grind =]
theorem minibatchRestartInitSteps_zero_delta (C τ ε : ℝ) :
    minibatchRestartInitSteps C 0 τ ε = 0 := by simp [minibatchRestartInitSteps_def]

@[simp, grind =]
theorem minibatchRestartInitSteps_zero_tau (C Δ ε : ℝ) :
    minibatchRestartInitSteps C Δ 0 ε = 0 := by simp [minibatchRestartInitSteps_def]

/-- Warm-started stage iteration count `T₁ = Int.toNat ⌈τ⁻¹ * log(4 C)⌉`. -/
def minibatchRestartStageSteps (C τ : ℝ) : ℕ := Int.toNat ⌈τ⁻¹ * Real.log (4 * C)⌉

/-- Defining formula for `minibatchRestartStageSteps`. -/
theorem minibatchRestartStageSteps_def (C τ : ℝ) :
    minibatchRestartStageSteps C τ = Int.toNat ⌈τ⁻¹ * Real.log (4 * C)⌉ := rfl

@[simp, grind =]
theorem minibatchRestartStageSteps_zero_tau (C : ℝ) :
    minibatchRestartStageSteps C 0 = 0 := by simp [minibatchRestartStageSteps_def]

/-- Total stochastic gradient sample budget `T₀ + ∑_{k = 1}^K 2^k T₁`. -/
def minibatchRestartSampleBudget (C B τ Δ ε : ℝ) : ℕ :=
  minibatchRestartInitSteps C Δ τ ε +
    ∑ k ∈ Finset.Icc 1 (minibatchRestartK B ε), 2 ^ k * minibatchRestartStageSteps C τ

/-- Defining formula for `minibatchRestartSampleBudget`. -/
theorem minibatchRestartSampleBudget_def (C B τ Δ ε : ℝ) :
    minibatchRestartSampleBudget C B τ Δ ε =
      minibatchRestartInitSteps C Δ τ ε +
        ∑ k ∈ Finset.Icc 1 (minibatchRestartK B ε), 2 ^ k * minibatchRestartStageSteps C τ := rfl

@[simp, grind =]
theorem minibatchRestartSampleBudget_zero_tau (C B Δ ε : ℝ) :
    minibatchRestartSampleBudget C B 0 Δ ε = 0 := by simp [minibatchRestartSampleBudget_def]

/-- **Stagewise minibatch restart accuracy theorem:** `a K ≤ ε`. -/
theorem minibatchRestart_error_le {a : ℕ → ℝ} {C B τ Δ ε : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (ha0 : a 0 ≤ C * (1 - τ) ^ (minibatchRestartInitSteps C Δ τ ε) * Δ + B)
    (hak : ∀ k ∈ Finset.Icc 1 (minibatchRestartK B ε),
      a k ≤ C * (1 - τ) ^ (minibatchRestartStageSteps C τ) * a (k - 1) + B / 2 ^ k) :
    a (minibatchRestartK B ε) ≤ ε :=
  stagewise_geometric_error_le hB hε (one_sub_pow_init_mul_le hC ⟨hτ_pos, hτ_le⟩ hΔ hε)
    (fun _ _ ↦ ⟨mul_nonneg hC.le (pow_nonneg (sub_nonneg.2 hτ_le) _),
      one_sub_pow_stage_le hC ⟨hτ_pos, hτ_le⟩⟩)
    (le_cast_intToNat_ceil _) ha0 hak

/-- **Non-asymptotic sample-budget bound for minibatch restarts.** -/
theorem minibatchRestartSampleBudget_le {C B τ Δ ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    (minibatchRestartSampleBudget C B τ Δ ε : ℝ) ≤
      max 0 (τ⁻¹ * Real.log (2 * C * Δ / ε) + 1) +
        (8 * B / ε) * max 0 (τ⁻¹ * Real.log (4 * C) + 1) := by
  rw [minibatchRestartSampleBudget_def]
  push_cast
  have hT0 := cast_intToNat_ceil_le (τ⁻¹ * Real.log (2 * C * Δ / ε))
  have hT1 := cast_intToNat_ceil_le (τ⁻¹ * Real.log (4 * C))
  have hsum2 := sum_Icc_two_pow_le hB hε
  have hprod : (∑ k ∈ Finset.Icc 1 (minibatchRestartK B ε), (2 : ℝ) ^ k) *
      (minibatchRestartStageSteps C τ : ℝ) ≤
      (8 * B / ε) * max 0 (τ⁻¹ * Real.log (4 * C) + 1) := by
    have hmul := mul_le_mul hsum2 hT1 (Nat.cast_nonneg _) (by positivity)
    rwa [show 8 * (B / ε) = 8 * B / ε by ring] at hmul
  rw [← Finset.sum_mul]
  exact add_le_add hT0 hprod

/-- Explicit `max`-free minibatch sample-budget bound when `1 ≤ C`, `τ ∈ (0, 1]`, and
`ε ≤ 2 * C * Δ`, matching `O(τ⁻¹ log(2 C Δ / ε) + B log(4 C) / (τ ε))`. -/
theorem minibatchRestartSampleBudget_le_of_le {C B τ Δ ε : ℝ}
    (hC : 1 ≤ C) (hB : 0 < B) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hε : 0 < ε)
    (hΔε : ε ≤ 2 * C * Δ) :
    (minibatchRestartSampleBudget C B τ Δ ε : ℝ) ≤
      τ⁻¹ * Real.log (2 * C * Δ / ε) + 1 + 16 * B * Real.log (4 * C) / (τ * ε) := by
  have hbase := minibatchRestartSampleBudget_le (C := C) (Δ := Δ) (τ := τ) hB hε
  have hlog1_nn : 0 ≤ τ⁻¹ * Real.log (2 * C * Δ / ε) + 1 := by
    have : 0 ≤ Real.log (2 * C * Δ / ε) := Real.log_nonneg ((one_le_div hε).2 hΔε)
    positivity
  have h1_le_term : 1 ≤ τ⁻¹ * Real.log (4 * C) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ τ⁻¹ * Real.log (4 * C) := mul_le_mul ((one_le_inv₀ hτ_pos).2 hτ_le)
          (one_le_log_four_mul hC) zero_le_one (by positivity)
  rw [max_eq_right hlog1_nn, max_eq_right (by linarith)] at hbase
  have hterm2 := mul_le_mul_of_nonneg_left
    (show τ⁻¹ * Real.log (4 * C) + 1 ≤ 2 * (τ⁻¹ * Real.log (4 * C)) by linarith)
    (show 0 ≤ 8 * B / ε by positivity)
  rw [show (8 * B / ε) * (2 * (τ⁻¹ * Real.log (4 * C))) =
    16 * B * Real.log (4 * C) / (τ * ε) by field_simp [hτ_pos.ne', hε.ne']; ring] at hterm2
  linarith

end MinibatchRestart

/-! ### 2. Stagewise geometric step-decay restart scheduler -/

section GeomRestart

/-- Number of geometric step-size halving stages `K = Int.toNat ⌈1 + log₂(D * δ₀ / ε)⌉`. -/
def geomRestartK (D δ₀ ε : ℝ) : ℕ := Int.toNat ⌈1 + Real.logb 2 (D * δ₀ / ε)⌉

/-- Defining formula for `geomRestartK`. -/
theorem geomRestartK_def (D δ₀ ε : ℝ) :
    geomRestartK D δ₀ ε = Int.toNat ⌈1 + Real.logb 2 (D * δ₀ / ε)⌉ := rfl

/-- Initial stage iteration count `T₀ = Int.toNat ⌈(ψ δ₀)⁻¹ * log(2 C Δ / ε)⌉`. -/
def geomRestartInitSteps (ψ : ℝ → ℝ) (C δ₀ Δ ε : ℝ) : ℕ :=
  Int.toNat ⌈(ψ δ₀)⁻¹ * Real.log (2 * C * Δ / ε)⌉

/-- Defining formula for `geomRestartInitSteps`. -/
theorem geomRestartInitSteps_def (ψ : ℝ → ℝ) (C δ₀ Δ ε : ℝ) :
    geomRestartInitSteps ψ C δ₀ Δ ε = Int.toNat ⌈(ψ δ₀)⁻¹ * Real.log (2 * C * Δ / ε)⌉ := rfl

@[simp, grind =]
theorem geomRestartInitSteps_zero_delta (ψ : ℝ → ℝ) (C δ₀ ε : ℝ) :
    geomRestartInitSteps ψ C δ₀ 0 ε = 0 := by simp [geomRestartInitSteps_def]

/-- Stage `k` iteration count `T_k = Int.toNat ⌈(ψ (δ₀ / 2^k))⁻¹ * log(4 C)⌉`. -/
def geomRestartStageSteps (ψ : ℝ → ℝ) (C δ₀ : ℝ) (k : ℕ) : ℕ :=
  Int.toNat ⌈(ψ (δ₀ / (2 : ℝ) ^ k))⁻¹ * Real.log (4 * C)⌉

/-- Defining formula for `geomRestartStageSteps`. -/
theorem geomRestartStageSteps_def (ψ : ℝ → ℝ) (C δ₀ : ℝ) (k : ℕ) :
    geomRestartStageSteps ψ C δ₀ k =
      Int.toNat ⌈(ψ (δ₀ / (2 : ℝ) ^ k))⁻¹ * Real.log (4 * C)⌉ := rfl

/-- Total iteration count `T₀ + ∑_{k = 1}^K T_k` of the geometric step-decay restart scheduler. -/
def geomRestartTotalSteps (ψ : ℝ → ℝ) (C D δ₀ Δ ε : ℝ) : ℕ :=
  geomRestartInitSteps ψ C δ₀ Δ ε +
    ∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε), geomRestartStageSteps ψ C δ₀ k

/-- Defining formula for `geomRestartTotalSteps`. -/
theorem geomRestartTotalSteps_def (ψ : ℝ → ℝ) (C D δ₀ Δ ε : ℝ) :
    geomRestartTotalSteps ψ C D δ₀ Δ ε =
      geomRestartInitSteps ψ C δ₀ Δ ε +
        ∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε), geomRestartStageSteps ψ C δ₀ k := rfl

/-- **Geometric step-decay restart accuracy theorem** for an arbitrary rate map `ψ : ℝ → ℝ`
satisfying `ψ (δ₀ / 2 ^ k) ∈ (0, 1]` for all `k ≤ K`. -/
theorem geomRestart_error_le {a : ℕ → ℝ} {ψ : ℝ → ℝ} {C D δ₀ Δ ε : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hδ₀ : 0 < δ₀) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hψ : ∀ k ≤ geomRestartK D δ₀ ε, ψ (δ₀ / (2 : ℝ) ^ k) ∈ Set.Ioc (0 : ℝ) 1)
    (ha0 : a 0 ≤ C * (1 - ψ δ₀) ^ (geomRestartInitSteps ψ C δ₀ Δ ε) * Δ + D * δ₀)
    (hak : ∀ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε),
      a k ≤ C * (1 - ψ (δ₀ / (2 : ℝ) ^ k)) ^ (geomRestartStageSteps ψ C δ₀ k) * a (k - 1) +
        D * (δ₀ / (2 : ℝ) ^ k)) :
    a (geomRestartK D δ₀ ε) ≤ ε := by
  have hψ0 := hψ 0 (Nat.zero_le _)
  simp only [pow_zero, div_one] at hψ0
  have hak' : ∀ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε),
      a k ≤ C * (1 - ψ (δ₀ / (2 : ℝ) ^ k)) ^ (geomRestartStageSteps ψ C δ₀ k) * a (k - 1) +
        (D * δ₀) / 2 ^ k := fun k hk ↦ by simpa [mul_div_assoc] using hak k hk
  exact stagewise_geometric_error_le (mul_pos hD hδ₀) hε
    (one_sub_pow_init_mul_le hC hψ0 hΔ hε)
    (fun k hk ↦ ⟨mul_nonneg hC.le (pow_nonneg (sub_nonneg.2 (hψ k (Finset.mem_Icc.1 hk).2).2) _),
      one_sub_pow_stage_le hC (hψ k (Finset.mem_Icc.1 hk).2)⟩)
    (le_cast_intToNat_ceil _) ha0 hak'

/-- **Non-asymptotic total iteration bound for geometric step-decay restarts under a linear
contraction rate `ψ (δ₀ / 2^k) = c * (δ₀ / 2^k)`.** -/
theorem geomRestartTotalSteps_le_of_linear {ψ : ℝ → ℝ} {c C D δ₀ Δ ε : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    (hψ : ∀ k ≤ geomRestartK D δ₀ ε, ψ (δ₀ / (2 : ℝ) ^ k) = c * (δ₀ / (2 : ℝ) ^ k)) :
    (geomRestartTotalSteps ψ C D δ₀ Δ ε : ℝ) ≤
      max 0 ((c * δ₀)⁻¹ * Real.log (2 * C * Δ / ε) + 1) +
        8 * D * max 0 (Real.log (4 * C)) / (c * ε) + 8 * D * δ₀ / ε := by
  rw [geomRestartTotalSteps_def]
  push_cast
  have hψ0 : ψ δ₀ = c * δ₀ := by simpa using hψ 0 (Nat.zero_le _)
  have hT0 : (geomRestartInitSteps ψ C δ₀ Δ ε : ℝ) ≤
      max 0 ((c * δ₀)⁻¹ * Real.log (2 * C * Δ / ε) + 1) := by
    rw [geomRestartInitSteps_def, hψ0]
    exact cast_intToNat_ceil_le _
  have hstage : ∀ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε),
      (geomRestartStageSteps ψ C δ₀ k : ℝ) ≤
        (2 : ℝ) ^ k * ((c * δ₀)⁻¹ * max 0 (Real.log (4 * C))) + (2 : ℝ) ^ k := by
    intro k hk
    rw [geomRestartStageSteps_def, hψ k (Finset.mem_Icc.1 hk).2]
    have hle := cast_intToNat_ceil_le ((c * (δ₀ / (2 : ℝ) ^ k))⁻¹ * Real.log (4 * C))
    rw [show (c * (δ₀ / (2 : ℝ) ^ k))⁻¹ * Real.log (4 * C) + 1 =
      (2 : ℝ) ^ k * ((c * δ₀)⁻¹ * Real.log (4 * C)) + 1 by field_simp [hc.ne', hδ₀.ne']] at hle
    have h1 : (2 : ℝ) ^ k * ((c * δ₀)⁻¹ * Real.log (4 * C)) ≤
        (2 : ℝ) ^ k * ((c * δ₀)⁻¹ * max 0 (Real.log (4 * C))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (inv_nonneg.2 (mul_pos hc hδ₀).le)) (by positivity)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact hle.trans (max_le (by positivity) (by linarith))
  have hsum2 := sum_Icc_two_pow_le (mul_pos hD hδ₀) hε
  have hsum_le : ∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε), (geomRestartStageSteps ψ C δ₀ k : ℝ) ≤
      (8 * (D * δ₀ / ε)) * ((c * δ₀)⁻¹ * max 0 (Real.log (4 * C))) + 8 * (D * δ₀ / ε) := by
    calc ∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε), (geomRestartStageSteps ψ C δ₀ k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε),
            ((2 : ℝ) ^ k * ((c * δ₀)⁻¹ * max 0 (Real.log (4 * C))) + (2 : ℝ) ^ k) :=
          Finset.sum_le_sum hstage
      _ = (∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε), (2 : ℝ) ^ k) *
            ((c * δ₀)⁻¹ * max 0 (Real.log (4 * C))) +
            ∑ k ∈ Finset.Icc 1 (geomRestartK D δ₀ ε), (2 : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsum2 (by positivity)) hsum2
  have hcancel : (8 * (D * δ₀ / ε)) * ((c * δ₀)⁻¹ * max 0 (Real.log (4 * C))) =
      8 * D * max 0 (Real.log (4 * C)) / (c * ε) := by field_simp [hc.ne', hδ₀.ne', hε.ne']
  linarith [hT0, hsum_le, hcancel, show 8 * (D * δ₀ / ε) = 8 * D * δ₀ / ε by ring]

/-- Explicit `max`-free specialization of `geomRestartTotalSteps_le_of_linear` when `1 ≤ C`,
`c * δ₀ ≤ 1`, and `ε ≤ 2 * C * Δ`. -/
theorem geomRestartTotalSteps_le_of_linear_of_le {ψ : ℝ → ℝ} {c C D δ₀ Δ ε : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hD : 0 < D) (hδ₀ : 0 < δ₀) (hcδ₀ : c * δ₀ ≤ 1)
    (hε : 0 < ε) (hΔε : ε ≤ 2 * C * Δ)
    (hψ : ∀ k ≤ geomRestartK D δ₀ ε, ψ (δ₀ / (2 : ℝ) ^ k) = c * (δ₀ / (2 : ℝ) ^ k)) :
    (geomRestartTotalSteps ψ C D δ₀ Δ ε : ℝ) ≤
      (c * δ₀)⁻¹ * Real.log (2 * C * Δ / ε) + 1 + 16 * D * Real.log (4 * C) / (c * ε) := by
  have hbase := geomRestartTotalSteps_le_of_linear (C := C) (Δ := Δ) hc hD hδ₀ hε hψ
  have hlog1_nn : 0 ≤ (c * δ₀)⁻¹ * Real.log (2 * C * Δ / ε) + 1 := by
    have : 0 ≤ Real.log (2 * C * Δ / ε) := Real.log_nonneg ((one_le_div hε).2 hΔε)
    positivity
  have hlog4 := one_le_log_four_mul hC
  rw [max_eq_right hlog1_nn, max_eq_right (by linarith)] at hbase
  have hδ₀_le : δ₀ ≤ 1 / c := (le_div_iff₀ hc).2 (by linarith)
  have htail_le : 8 * D * δ₀ / ε ≤ 8 * D * Real.log (4 * C) / (c * ε) := by
    calc 8 * D * δ₀ / ε
        ≤ 8 * D * (1 / c) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₀_le (by positivity)) hε.le
      _ = 8 * D * 1 / (c * ε) := by field_simp [hc.ne', hε.ne']
      _ ≤ 8 * D * Real.log (4 * C) / (c * ε) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 (by positivity))
            (mul_pos hc hε).le
  linarith [hbase, htail_le, show 8 * D * Real.log (4 * C) / (c * ε) +
    8 * D * Real.log (4 * C) / (c * ε) = 16 * D * Real.log (4 * C) / (c * ε) by ring]

end GeomRestart

/-! ### 3. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `minibatchRestart_error_le` with `K = 1` stage
(`C = 1`, `B = 1`, `τ = 1 / 2`, `Δ = 1 / 2`, `ε = 1`). -/
theorem minibatchRestart_error_witness :
    minibatchRestartK 1 1 = 1 ∧
      ∀ a : ℕ → ℝ,
        a 0 ≤ 1 * (1 - 1 / 2 : ℝ) ^ minibatchRestartInitSteps 1 (1 / 2) (1 / 2) 1 * (1 / 2) + 1 →
        (∀ k ∈ Finset.Icc 1 (minibatchRestartK 1 1),
          a k ≤ 1 * (1 - 1 / 2 : ℝ) ^ minibatchRestartStageSteps 1 (1 / 2) * a (k - 1) +
            1 / 2 ^ k) →
        a (minibatchRestartK 1 1) ≤ 1 := by
  refine ⟨by rw [minibatchRestartK_def]; norm_num, fun a ha0 hak ↦ ?_⟩
  exact minibatchRestart_error_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha0 hak

/-- Concrete non-vacuity witness for `geomRestart_error_le` and
`geomRestartTotalSteps_le_of_linear` with linear contraction map `ψ δ = δ / 2`, `D = 1`, `δ₀ = 1`,
`C = 1`, `Δ = 1 / 2`, and `ε = 1`. -/
theorem geomRestart_linear_witness :
    geomRestartK 1 1 1 = 1 ∧
      (geomRestartTotalSteps (fun d ↦ d / 2) 1 1 1 (1 / 2) 1 : ℝ) ≤
        max 0 ((1 / 2 * 1 : ℝ)⁻¹ * Real.log (2 * 1 * (1 / 2) / 1) + 1) +
          8 * 1 * max 0 (Real.log (4 * 1)) / ((1 / 2) * 1) + 8 * 1 * 1 / 1 ∧
      ∀ a : ℕ → ℝ,
        a 0 ≤ 1 * (1 - 1 / 2 : ℝ) ^ geomRestartInitSteps (fun d ↦ d / 2) 1 1 (1 / 2) 1 * (1 / 2) +
          1 * 1 →
        (∀ k ∈ Finset.Icc 1 (geomRestartK 1 1 1),
          a k ≤ 1 * (1 - (1 / (2 : ℝ) ^ k) / 2) ^
              geomRestartStageSteps (fun d ↦ d / 2) 1 1 k * a (k - 1) +
            1 * (1 / (2 : ℝ) ^ k)) →
        a (geomRestartK 1 1 1) ≤ 1 := by
  have hK : geomRestartK 1 1 1 = 1 := by rw [geomRestartK_def]; norm_num
  refine ⟨hK, ?_, fun a ha0 hak ↦ ?_⟩
  · exact geomRestartTotalSteps_le_of_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      fun _ _ ↦ by ring
  · refine geomRestart_error_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun k _ ↦ ?_) ha0 hak
    refine ⟨div_pos (div_pos one_pos (by positivity)) two_pos, ?_⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [div_div]
    exact (div_le_one (by positivity)).2 (by linarith)

/-- **Sharpness of `0 < τ` in `minibatchRestart_error_le`.** Setting `τ = 0` (`C = 1`, `B = 1`,
`Δ = 1`, `ε = 1`) collapses `T₀ = T₁ = 0` and gives `a 1 = 5 / 2 > 1`. -/
theorem exists_not_minibatchRestart_error_of_zero_tau :
    ∃ a : ℕ → ℝ,
      a 0 ≤ 1 * (1 - 0 : ℝ) ^ minibatchRestartInitSteps 1 1 0 1 * 1 + 1 ∧
      (∀ k ∈ Finset.Icc 1 (minibatchRestartK 1 1),
        a k ≤ 1 * (1 - 0 : ℝ) ^ minibatchRestartStageSteps 1 0 * a (k - 1) + 1 / 2 ^ k) ∧
      ¬ a (minibatchRestartK 1 1) ≤ 1 := by
  have hK : minibatchRestartK 1 1 = 1 := by rw [minibatchRestartK_def]; norm_num
  refine ⟨fun k ↦ if k = 0 then 2 else 5 / 2, ?_, ?_, ?_⟩
  · norm_num
  · intro k hk
    rw [hK] at hk
    obtain rfl : k = 1 := by have := Finset.mem_Icc.1 hk; omega
    norm_num
  · rw [hK]; norm_num

/-- **Sharpness of the stage count `K = minibatchRestartK B ε`.** With `C = 1`, `B = 2`,
`τ = 1 / 2`, `Δ = 1`, and `ε = 1` (`K = 2`), truncating at `0 < K` fails `a 0 ≤ ε` (`2 > 1`). -/
theorem exists_not_minibatchRestart_error_before_K :
    minibatchRestartK 2 1 = 2 ∧
      ∃ a : ℕ → ℝ,
        a 0 ≤ 1 * (1 - 1 / 2 : ℝ) ^ minibatchRestartInitSteps 1 1 (1 / 2) 1 * 1 + 2 ∧
        (∀ k ∈ Finset.Icc 1 (minibatchRestartK 2 1),
          a k ≤ 1 * (1 - 1 / 2 : ℝ) ^ minibatchRestartStageSteps 1 (1 / 2) * a (k - 1) +
            2 / 2 ^ k) ∧
        ¬ a 0 ≤ 1 := by
  have hK : minibatchRestartK 2 1 = 2 := by
    rw [minibatchRestartK_def, show (2 : ℝ) / 1 = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 2 else if k = 1 then 1 else 1 / 2
  have ha0_nn : 0 ≤ 1 * (1 - 1 / 2 : ℝ) ^ minibatchRestartInitSteps 1 1 (1 / 2) 1 * 1 := by
    positivity
  refine ⟨hK, a, by dsimp [a]; linarith, fun k hk ↦ ?_, by simp [a]⟩
  have h0 : 0 ≤ 1 * (1 - 1 / 2 : ℝ) ^ minibatchRestartStageSteps 1 (1 / 2) * a (k - 1) :=
    mul_nonneg (mul_nonneg one_pos.le (pow_nonneg (by norm_num) _)) (by
      dsimp [a]; split_ifs <;> norm_num)
  rw [hK] at hk
  rcases (by have := Finset.mem_Icc.1 hk; omega : k = 1 ∨ k = 2) with rfl | rfl <;>
    · dsimp [a]; norm_num at h0 ⊢

end Witnesses

end Optimization

end
