/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Mean Absolute Deviation: De Moivre's Identity and Berend–Kontorovich Lower Bound

This module establishes De Moivre's exact closed-form identity for the mean absolute deviation (MAD)
of a binomial law `Bin(n, p)` and the sharp Berend–Kontorovich (2013, Theorem 1) lower bound:

1. **De Moivre's identity for the binomial MAD**:
   - `ProbabilityTheory.integral_abs_sub_binomial_eq_of_lt_one`: for `1 ≤ n` and `(p : ℝ) < 1`,
     letting `m = ⌊(n : ℝ) * (p : ℝ)⌋₊`,
     `∫ k : ℕ, |(k : ℝ) - n * p| ∂Bin(n, p) =`
     `2 * n * p * (1 - p) * (n - 1).choose m * p ^ m * (1 - p) ^ (n - 1 - m)`.
   - `ProbabilityTheory.integral_abs_sub_binomial_eq`: unconditional `ite` version covering `n = 0`
     and `(p : ℝ) = 1`.
   - `ProbabilityTheory.integral_abs_sub_binomial_le_two_mul` and
     `ProbabilityTheory.integral_abs_div_sub_le_two_mul_of_hasLaw_binomial`: uniform upper bounds
     `2 * n * p` and `2 * p`.
2. **Berend–Kontorovich (2013, Theorem 1) sharp Binomial MAD lower bound**:
   - `ProbabilityTheory.sqrt_half_mul_le_integral_abs_sub_binomial`: for `2 ≤ n` and
     `1 / n ≤ p ≤ 1 - 1 / n`,
     `√((1 / 2) * n * p * (1 - p)) ≤ ∫ k : ℕ, |(k : ℝ) - n * p| ∂Bin(n, p)`.
   - `ProbabilityTheory.sqrt_half_variance_le_integral_abs_sub_binomial`: variance-form corollary.
   - `ProbabilityTheory.half_mul_sqrt_le_integral_abs_sub_binomial`: half-interval corollary
     `(1 / 2) * √(n * p) ≤ ∫ k : ℕ, |(k : ℝ) - n * p| ∂Bin(n, p)` for `1 / n ≤ p ≤ 1 / 2`.
   - `HasLaw X Bin(n, p) P` transfers (`sqrt_half_mul_le_integral_abs_sub_of_hasLaw_binomial`,
     `half_mul_sqrt_le_integral_abs_sub_of_hasLaw_binomial`, and the empirical-mean bound
     `one_div_two_sqrt_mul_le_integral_abs_div_sub_of_hasLaw_binomial`).
3. **Non-vacuity and sharpness witnesses**:
   - `ProbabilityTheory.binomial_mad_eq_half_witness`: exact equality `1 / 2 = 1 / 2` at `n = 2`,
     `p = 1 / 2`.
   - `ProbabilityTheory.binomial_mad_sharpness_one_trial_witness`: `2 ≤ n` fails at `n = 1`,
     `p = 1 / 10` (`9 / 50 = 0.18 < √0.045`).
   - `ProbabilityTheory.binomial_mad_sharpness_small_prob_witness`: `1 / n ≤ p` fails at `n = 2`,
     `p = 1 / 100` (`9801 / 250000 = 0.039204 < √0.0099`).

## Main declarations

* `ProbabilityTheory.integral_abs_sub_binomial_eq_of_lt_one`,
  `ProbabilityTheory.integral_abs_sub_binomial_eq`: De Moivre's binomial MAD identity.
* `ProbabilityTheory.integral_abs_sub_binomial_le_two_mul`,
  `ProbabilityTheory.integral_abs_div_sub_le_two_mul_of_hasLaw_binomial`: upper bounds on binomial
  mean absolute deviation.
* `ProbabilityTheory.sqrt_half_mul_le_integral_abs_sub_binomial`,
  `ProbabilityTheory.sqrt_half_variance_le_integral_abs_sub_binomial`,
  `ProbabilityTheory.half_mul_sqrt_le_integral_abs_sub_binomial`: Berend–Kontorovich (2013) sharp
  lower bounds on the binomial mean absolute deviation.
* `ProbabilityTheory.sqrt_half_mul_le_integral_abs_sub_of_hasLaw_binomial`,
  `ProbabilityTheory.half_mul_sqrt_le_integral_abs_sub_of_hasLaw_binomial`,
  `ProbabilityTheory.one_div_two_sqrt_mul_le_integral_abs_div_sub_of_hasLaw_binomial`: `HasLaw`
  and empirical-mean transfers.
* `ProbabilityTheory.binomial_mad_eq_half_witness`,
  `ProbabilityTheory.binomial_mad_sharpness_one_trial_witness`,
  `ProbabilityTheory.binomial_mad_sharpness_small_prob_witness`: equality and hypothesis-sharpness
  witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Nat Topology unitInterval

namespace ProbabilityTheory

/-! ### Moment helpers and De Moivre's identity -/

private lemma integral_natCast_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(n, p) = (n : ℝ) * (p : ℝ) := by
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  simpa [mul_comm] using integral_of_hasLaw_binomial hlaw

private lemma integral_sq_sub_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(n, p) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) := by
    simpa [mul_comm] using integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
  have hvar := TauCeti.Probability.variance_id_map_cast_binomial n p
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, hmean] at hvar
  rw [integral_map .of_discrete (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ ↦ (x - (n : ℝ) * (p : ℝ)) ^ 2) Bin(ℝ, n, p))] at hvar
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hvar

private lemma deMoivre_term_telescope {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) (q : ℝ) :
    let T : ℕ → ℝ := fun j ↦
      if j = 0 then 0
      else ((n - 1).choose (j - 1) : ℝ) * q ^ (j - 1) * (1 - q) ^ (n - 1 - (j - 1))
    (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * ((n : ℝ) * q - k) =
      (n : ℝ) * q * (1 - q) * (T (k + 1) - T k) := by
  intro T
  have hkn : k ≤ n := by omega
  have hsplit : (n : ℝ) * q - k = ((n - k : ℕ) : ℝ) * q - (k : ℝ) * (1 - q) := by
    rw [Nat.cast_sub hkn]
    ring
  have hright : ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) =
      (n : ℝ) * ((n - 1).choose k : ℝ) := by
    exact_mod_cast by
      simpa [show n - 1 + 1 = n by omega, mul_comm] using
        (Nat.choose_mul_succ_eq (n - 1) k).symm
  have hnk_eq : n - k = (n - 1 - k) + 1 := by omega
  have hpow1 : (1 - q) ^ (n - k) = (1 - q) ^ (n - 1 - k) * (1 - q) := by
    rw [hnk_eq, pow_succ]
  have hterm1 : (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (((n - k : ℕ) : ℝ) * q) =
      (n : ℝ) * q * (1 - q) * (((n - 1).choose k : ℝ) * q ^ k * (1 - q) ^ (n - 1 - k)) := by
    rw [hpow1]
    calc
      (n.choose k : ℝ) * q ^ k * ((1 - q) ^ (n - 1 - k) * (1 - q)) * (((n - k : ℕ) : ℝ) * q)
          = (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) * q * (1 - q) *
              (q ^ k * (1 - q) ^ (n - 1 - k)) := by ring
      _ = _ := by rw [hright]; ring
  have hterm2 : (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * ((k : ℝ) * (1 - q)) =
      (n : ℝ) * q * (1 - q) * T k := by
    cases k with
    | zero => simp [T]
    | succ k' =>
      have hleft : (n.choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) =
          (n : ℝ) * ((n - 1).choose k' : ℝ) := by
        exact_mod_cast by
          simpa [show n - 1 + 1 = n by omega] using
            (Nat.add_one_mul_choose_eq (n - 1) k').symm
      simp only [T, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, pow_succ, show n - (k' + 1) = n - 1 - k' by omega]
      calc
        (n.choose (k' + 1) : ℝ) * (q ^ k' * q) * (1 - q) ^ (n - 1 - k') *
            (((k' + 1 : ℕ) : ℝ) * (1 - q))
            = ((n.choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ)) * q * (1 - q) *
                (q ^ k' * (1 - q) ^ (n - 1 - k')) := by ring
        _ = _ := by rw [hleft]; ring
  have hTsucc : T (k + 1) = ((n - 1).choose k : ℝ) * q ^ k * (1 - q) ^ (n - 1 - k) := by
    simp [T]
  rw [hsplit, mul_sub, hterm1, hterm2, ← hTsucc, ← mul_sub]

/-- **De Moivre's identity for the binomial mean absolute deviation** (`1 ≤ n`, `(p : ℝ) < 1`):
with `m := ⌊(n : ℝ) * (p : ℝ)⌋₊`,
`∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) =`
`2 * n * p * (1 - p) * ((n - 1).choose m) * p ^ m * (1 - p) ^ (n - 1 - m)`. -/
theorem integral_abs_sub_binomial_eq_of_lt_one (n : ℕ) (p : unitInterval)
    (hn : 1 ≤ n) (hp1 : (p : ℝ) < 1) :
    ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) =
      2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
        ((n - 1).choose ⌊(n : ℝ) * (p : ℝ)⌋₊ : ℝ) *
        (p : ℝ) ^ ⌊(n : ℝ) * (p : ℝ)⌋₊ *
        (1 - (p : ℝ)) ^ (n - 1 - ⌊(n : ℝ) * (p : ℝ)⌋₊) := by
  let q : ℝ := (p : ℝ)
  let m : ℕ := ⌊(n : ℝ) * q⌋₊
  let w : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)
  have hnp_nn : 0 ≤ (n : ℝ) * q := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnp_lt : (n : ℝ) * q < (n : ℝ) := by nlinarith
  have hm_lt : m < n := (Nat.floor_lt hnp_nn).mpr hnp_lt
  have hm_le : m ≤ n - 1 := Nat.le_pred_of_lt hm_lt
  have hIic_split : Finset.Iic n = Finset.Iic m ∪ Finset.Ioc m n := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Iic m) (Finset.Ioc m n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Iic] at hk1; simp only [Finset.mem_Ioc] at hk2; omega
  have hmean_zero : ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * q) ∂Bin(n, p) = 0 := by
    rw [integral_sub (integrable_binomial _) (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_natCast_binomial, sub_self]
  rw [integral_binomial] at hmean_zero
  simp only [smul_eq_mul] at hmean_zero
  have hsum_zero : ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) - (n : ℝ) * q) = 0 := hmean_zero
  rw [hIic_split, Finset.sum_union hdisj] at hsum_zero
  have hle_m : ∀ k ∈ Finset.Iic m, |(k : ℝ) - (n : ℝ) * q| = (n : ℝ) * q - k := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.mem_Iic.mp hk
    rw [abs_of_nonpos (by linarith [Nat.floor_le hnp_nn]), neg_sub]
  have hgt_m : ∀ k ∈ Finset.Ioc m n, |(k : ℝ) - (n : ℝ) * q| = (k : ℝ) - (n : ℝ) * q :=
    fun k hk ↦ by
      have hk_ge : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
      push_cast at hk_ge
      rw [abs_of_nonneg (by linarith [Nat.lt_floor_add_one ((n : ℝ) * q)])]
  have hS_eq : ∑ k ∈ Finset.Iic m, w k * ((n : ℝ) * q - k) =
      ∑ k ∈ Finset.Ioc m n, w k * ((k : ℝ) - (n : ℝ) * q) := by
    have hneg : ∑ k ∈ Finset.Iic m, w k * ((k : ℝ) - (n : ℝ) * q) =
        -∑ k ∈ Finset.Iic m, w k * ((n : ℝ) * q - k) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hmad_eq : ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * q| ∂Bin(n, p) =
      2 * ∑ k ∈ Finset.Iic m, w k * ((n : ℝ) * q - k) := by
    have hs1 : ∑ k ∈ Finset.Iic m, w k * |(k : ℝ) - (n : ℝ) * q| =
        ∑ k ∈ Finset.Iic m, w k * ((n : ℝ) * q - k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hle_m k hk]
    have hs2 : ∑ k ∈ Finset.Ioc m n, w k * |(k : ℝ) - (n : ℝ) * q| =
        ∑ k ∈ Finset.Ioc m n, w k * ((k : ℝ) - (n : ℝ) * q) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hgt_m k hk]
    rw [integral_binomial]; simp only [smul_eq_mul]
    change ∑ k ∈ Finset.Iic n, w k * |(k : ℝ) - (n : ℝ) * q| = _
    rw [hIic_split, Finset.sum_union hdisj, hs1, hs2, ← hS_eq]; ring
  let T : ℕ → ℝ := fun j ↦
    if j = 0 then 0
    else ((n - 1).choose (j - 1) : ℝ) * q ^ (j - 1) * (1 - q) ^ (n - 1 - (j - 1))
  have htelesc : ∑ k ∈ Finset.Iic m, w k * ((n : ℝ) * q - k) =
      (n : ℝ) * q * (1 - q) * T (m + 1) := by
    rw [← Nat.range_succ_eq_Iic]
    have hcongr : ∑ k ∈ Finset.range (m + 1), w k * ((n : ℝ) * q - k) =
        (n : ℝ) * q * (1 - q) * ∑ k ∈ Finset.range (m + 1), (T (k + 1) - T k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦
        deMoivre_term_telescope hn ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hm_le) q
    rw [hcongr, Finset.sum_range_sub T (m + 1), show T 0 = 0 by simp [T], sub_zero]
  rw [hmad_eq, htelesc]
  simp only [T, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  ring

/-- **Unconditional De Moivre identity for binomial mean absolute deviation**: holds for all `n : ℕ`
and `p : unitInterval`, returning `0` when `n = 0` or `(p : ℝ) = 1`. -/
theorem integral_abs_sub_binomial_eq (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) =
      if n = 0 ∨ (p : ℝ) = 1 then 0 else
        2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
          ((n - 1).choose ⌊(n : ℝ) * (p : ℝ)⌋₊ : ℝ) *
          (p : ℝ) ^ ⌊(n : ℝ) * (p : ℝ)⌋₊ *
          (1 - (p : ℝ)) ^ (n - 1 - ⌊(n : ℝ) * (p : ℝ)⌋₊) := by
  by_cases hzero : n = 0 ∨ (p : ℝ) = 1
  · simp only [hzero, ↓reduceIte, integral_binomial, smul_eq_mul]
    rcases hzero with rfl | hp1
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk)
      subst hk0; simp
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ n := Finset.mem_Iic.mp hk
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · simp [hp1]
      · have hne : n - k ≠ 0 := by omega
        simp [hp1, zero_pow hne]
  · simp only [hzero, ↓reduceIte]
    push Not at hzero
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hzero.1
    have hp1 : (p : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one p) hzero.2
    exact integral_abs_sub_binomial_eq_of_lt_one n p hn hp1

/-- **Uniform upper bound on binomial mean absolute deviation**: for all `n : ℕ` and
`p : unitInterval`, `∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) ≤ 2 * (n : ℝ) * (p : ℝ)`. -/
theorem integral_abs_sub_binomial_le_two_mul (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) ≤ 2 * (n : ℝ) * (p : ℝ) := by
  have hint_rhs : Integrable (fun k : ℕ ↦ (k : ℝ) + (n : ℝ) * (p : ℝ)) Bin(n, p) :=
    (integrable_binomial _).add (integrable_const _)
  have hmono : ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) ≤
      ∫ k : ℕ, ((k : ℝ) + (n : ℝ) * (p : ℝ)) ∂Bin(n, p) := by
    refine integral_mono (integrable_binomial _) hint_rhs fun k ↦ ?_
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnp_nn : (0 : ℝ) ≤ (n : ℝ) * (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hk_nn, abs_of_nonneg hnp_nn])
  have hrhs : ∫ k : ℕ, ((k : ℝ) + (n : ℝ) * (p : ℝ)) ∂Bin(n, p) = 2 * (n : ℝ) * (p : ℝ) := by
    rw [integral_add (integrable_binomial _) (integrable_const _), integral_natCast_binomial,
      integral_const, probReal_univ, one_smul]; ring
  exact hmono.trans_eq hrhs

/-- **Empirical-mean absolute deviation upper bound for `HasLaw X Bin(n, p) P`** (`1 ≤ n`):
`∫ ω, |(X ω : ℝ) / (n : ℝ) - (p : ℝ)| ∂P ≤ 2 * (p : ℝ)`. -/
theorem integral_abs_div_sub_le_two_mul_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) (hn : 1 ≤ n) :
    ∫ ω, |(X ω : ℝ) / (n : ℝ) - (p : ℝ)| ∂P ≤ 2 * (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcomp := hX.integral_comp (f := fun k : ℕ ↦ |(k : ℝ) / (n : ℝ) - (p : ℝ)|)
    Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, |(X ω : ℝ) / (n : ℝ) - (p : ℝ)| ∂P =
    ∫ k : ℕ, |(k : ℝ) / (n : ℝ) - (p : ℝ)| ∂Bin(n, p) at hcomp
  have hscale : ∫ k : ℕ, |(k : ℝ) / (n : ℝ) - (p : ℝ)| ∂Bin(n, p) =
      (1 / (n : ℝ)) * ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    have heq : (k : ℝ) / (n : ℝ) - (p : ℝ) = (1 / (n : ℝ)) * ((k : ℝ) - (n : ℝ) * (p : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  rw [hcomp, hscale]
  have hbd := mul_le_mul_of_nonneg_left (integral_abs_sub_binomial_le_two_mul n p)
    (one_div_nonneg.mpr hn_pos.le)
  have hrhs : (1 / (n : ℝ)) * (2 * (n : ℝ) * (p : ℝ)) = 2 * (p : ℝ) := by
    field_simp [hn_pos.ne']
  exact hbd.trans_eq hrhs

/-! ### Berend–Kontorovich sharp binomial MAD lower bound -/

private def bkFactor (n m : ℕ) (q : ℝ) : ℝ :=
  4 * (n : ℝ) * ((n - 1).choose m : ℝ) ^ 2 *
    q ^ (2 * m + 1) * (1 - q) ^ (2 * (n - 1 - m) + 1)

private def bkGrid (n k : ℕ) : ℝ :=
  4 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) *
    ((n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k *
      (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) ^ 2

private lemma bkFactor_eq_bkGrid_left {n k : ℕ} (hn : 2 ≤ n) (hk2 : k ≤ n - 1) :
    bkFactor n k ((k : ℝ) / (n : ℝ)) = bkGrid n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch : ((n - 1).choose k : ℝ) = (n.choose k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
    have hnat : ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
      exact_mod_cast by
        simpa [show n - 1 + 1 = n by omega, mul_comm] using
          (Nat.choose_mul_succ_eq (n - 1) k).symm
    rw [Nat.cast_sub (by omega : k ≤ n)] at hnat
    field_simp [hn_pos.ne']; linarith
  have h1 : (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k) + 1) =
      (1 - (k : ℝ) / (n : ℝ)) ^ 2 * (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - 1 - k) + 1) := by
    rw [← pow_add, show 2 + (2 * (n - 1 - k) + 1) = 2 * (n - k) + 1 by omega]
  have h2 : (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k)) * (1 - (k : ℝ) / (n : ℝ)) =
      (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k) + 1) := by rw [← pow_succ]
  have h3 : ((k : ℝ) / (n : ℝ)) ^ (2 * k + 1) =
      ((k : ℝ) / (n : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) := pow_succ' _ _
  dsimp only [bkFactor, bkGrid]
  rw [hch, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, h3,
    show k * 2 = 2 * k by ring, show (n - k) * 2 = 2 * (n - k) by ring]
  calc
    4 * (n : ℝ) * ((n.choose k : ℝ) ^ 2 * (1 - (k : ℝ) / (n : ℝ)) ^ 2) *
        (((k : ℝ) / (n : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ (2 * k)) *
        (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - 1 - k) + 1)
        = 4 * ((n : ℝ) * ((k : ℝ) / (n : ℝ))) *
            ((1 - (k : ℝ) / (n : ℝ)) ^ 2 * (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - 1 - k) + 1)) *
            ((n.choose k : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) ^ (2 * k)) := by ring
    _ = 4 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) *
            ((n.choose k : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) ^ (2 * k) *
              (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k))) := by
          rw [mul_div_cancel₀ _ hn_pos.ne', ← h1, ← h2]; ring

private lemma bkFactor_eq_bkGrid_right {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) :
    bkFactor n (k - 1) ((k : ℝ) / (n : ℝ)) = bkGrid n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch : ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) := by
    have hnat : (n.choose k : ℝ) * (k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast by
        simpa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] using
          (Nat.add_one_mul_choose_eq (n - 1) (k - 1)).symm
    field_simp [hn_pos.ne']; linarith
  have hk_pow : ((k : ℝ) / (n : ℝ)) ^ 2 * ((k : ℝ) / (n : ℝ)) ^ (2 * (k - 1) + 1) =
      ((k : ℝ) / (n : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) := by
    rw [← pow_add, show 2 + (2 * (k - 1) + 1) = 2 * k + 1 by omega, pow_succ']
  have h1k_pow : (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k) + 1) =
      (1 - (k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k)) := pow_succ' _ _
  dsimp only [bkFactor, bkGrid]
  rw [hch, show n - 1 - (k - 1) = n - k by omega, mul_pow, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, show k * 2 = 2 * k by ring, show (n - k) * 2 = 2 * (n - k) by ring]
  calc
    4 * (n : ℝ) * ((n.choose k : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) ^ 2) *
        ((k : ℝ) / (n : ℝ)) ^ (2 * (k - 1) + 1) *
        (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k) + 1)
        = 4 * (n : ℝ) * (((k : ℝ) / (n : ℝ)) ^ 2 * ((k : ℝ) / (n : ℝ)) ^ (2 * (k - 1) + 1)) *
            (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k) + 1) * (n.choose k : ℝ) ^ 2 := by ring
    _ = 4 * ((n : ℝ) * ((k : ℝ) / (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) *
            ((1 - (k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k))) *
            (n.choose k : ℝ) ^ 2 := by rw [hk_pow, h1k_pow]; ring
    _ = 4 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) *
            ((n.choose k : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) ^ (2 * k) *
              (1 - (k : ℝ) / (n : ℝ)) ^ (2 * (n - k))) := by
          rw [mul_div_cancel₀ _ hn_pos.ne']; ring

private lemma bkGrid_symm {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    bkGrid n (n - k) = bkGrid n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hk]; field_simp [hn_pos.ne']
  have h1sub : 1 - (1 - (k : ℝ) / (n : ℝ)) = (k : ℝ) / (n : ℝ) := by ring
  have hcoef : 4 * ((n - k : ℕ) : ℝ) * (1 - ((n - k : ℕ) : ℝ) / (n : ℝ)) =
      4 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
    rw [hsub, h1sub, Nat.cast_sub hk]; field_simp [hn_pos.ne']
  dsimp only [bkGrid]
  rw [hcoef, hsub, h1sub, Nat.choose_symm hk, Nat.sub_sub_self hk]
  ring

private lemma bkFactor_min_endpoints_le {n m : ℕ} {a b p : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) (hp : p ∈ Set.Icc a b) :
    min (bkFactor n m a) (bkFactor n m b) ≤ bkFactor n m p := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [le_antisymm hp.2 hp.1]; simp
  · let L : ℝ → ℝ := fun q ↦
      ((2 * m + 1 : ℕ) : ℝ) * Real.log q +
        ((2 * (n - 1 - m) + 1 : ℕ) : ℝ) * Real.log (1 - q)
    have hL_eq : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        bkFactor n m q = 4 * (n : ℝ) * ((n - 1).choose m : ℝ) ^ 2 * Real.exp (L q) := by
      intro q hq
      dsimp only [bkFactor, L]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hq.1,
        Real.exp_log (sub_pos.mpr hq.2)]; ring
    let θ : ℝ := (p - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hab_lt).le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab_lt)).mpr
      (sub_le_sub_right hp.2 a))
    have hθ_sum : (1 - θ) + θ = 1 := by ring
    have hp_comb : (1 - θ) * a + θ * b = p := by
      dsimp only [θ]; field_simp [(sub_pos.mpr hab_lt).ne']; ring
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0, hab_lt.trans hb1⟩
    have hb_mem : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hab_lt, hb1⟩
    have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_le hp.1, hp.2.trans_lt hb1⟩
    have hlog1 : (1 - θ) * Real.log a + θ * Real.log b ≤ Real.log p := by
      simpa only [smul_eq_mul, hp_comb] using
        strictConcaveOn_log_Ioi.concaveOn.2 ha_mem.1 hb_mem.1 hθ1 hθ0 hθ_sum
    have hlog2 : (1 - θ) * Real.log (1 - a) + θ * Real.log (1 - b) ≤ Real.log (1 - p) := by
      have hcomb1 : (1 - θ) * (1 - a) + θ * (1 - b) = 1 - p := by linarith
      simpa only [smul_eq_mul, hcomb1] using strictConcaveOn_log_Ioi.concaveOn.2
        (sub_pos.mpr ha_mem.2) (sub_pos.mpr hb_mem.2) hθ1 hθ0 hθ_sum
    have hL_comb : (1 - θ) * L a + θ * L b ≤ L p := by
      have hid : (1 - θ) * L a + θ * L b =
          ((2 * m + 1 : ℕ) : ℝ) * ((1 - θ) * Real.log a + θ * Real.log b) +
            ((2 * (n - 1 - m) + 1 : ℕ) : ℝ) *
              ((1 - θ) * Real.log (1 - a) + θ * Real.log (1 - b)) := by dsimp only [L]; ring
      rw [hid]
      exact add_le_add (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _))
    have hL_min : min (L a) (L b) ≤ L p := by
      have hmin_le : min (L a) (L b) ≤ (1 - θ) * L a + θ * L b := by
        nlinarith [min_le_left (L a) (L b), min_le_right (L a) (L b)]
      exact hmin_le.trans hL_comb
    have hpref_nn : 0 ≤ 4 * (n : ℝ) * ((n - 1).choose m : ℝ) ^ 2 := by positivity
    have hmin_exp : min (Real.exp (L a)) (Real.exp (L b)) ≤ Real.exp (L p) := by
      rw [← Real.exp_le_exp] at hL_min
      rcases le_total (L a) (L b) with h | h
      · simpa [min_eq_left h, min_eq_left (Real.exp_le_exp.mpr h)] using hL_min
      · simpa [min_eq_right h, min_eq_right (Real.exp_le_exp.mpr h)] using hL_min
    rw [hL_eq a ha_mem, hL_eq b hb_mem, hL_eq p hp_mem, ← mul_min_of_nonneg _ _ hpref_nn]
    exact mul_le_mul_of_nonneg_left hmin_exp hpref_nn

private lemma eight_mul_one_sub_inv_pow_ge_one {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ 8 * (1 - 1 / (n : ℝ)) ^ (2 * n - 1) := by
  let h : ℝ → ℝ := fun x ↦ (2 * x - 1) * (Real.log x - Real.log (x - 1))
  let h' : ℝ → ℝ := fun x ↦
    2 * (Real.log x - Real.log (x - 1)) - (2 * x - 1) / (x * (x - 1))
  let h'' : ℝ → ℝ := fun x ↦ 1 / (x ^ 2 * (x - 1) ^ 2)
  have hlog_deriv : ∀ x : ℝ, 1 < x →
      HasDerivAt (fun y ↦ Real.log y - Real.log (y - 1)) (1 / x - 1 / (x - 1)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log y) (1 / x) x := by
      simpa [one_div] using Real.hasDerivAt_log (by linarith : x ≠ 0)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) (1 / (x - 1)) x := by
      simpa [one_div] using ((hasDerivAt_id' x).sub_const 1).log (by linarith : x - 1 ≠ 0)
    exact h1.fun_sub h2
  have hh'_deriv : ∀ x ∈ interior (Set.Ici (2 : ℝ)),
      HasDerivWithinAt h' (h'' x) (interior (Set.Ici (2 : ℝ))) x := fun x hx ↦ by
    simp only [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := by linarith
    have hd1 := (hlog_deriv x (by linarith)).const_mul (2 : ℝ)
    have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1
    have hden : HasDerivAt (fun y : ℝ ↦ y * (y - 1)) (2 * x - 1) x := by
      refine ((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)).congr_deriv ?_
      simp only [id_eq]; ring
    have hd : HasDerivAt h' (h'' x) x := by
      refine (hd1.sub (hnum.div hden (mul_pos hx0 hx1).ne')).congr_deriv ?_
      dsimp only [h'']; field_simp [hx0.ne', hx1.ne']; ring
    exact hd.hasDerivWithinAt
  have hh'_cont : ContinuousOn h' (Set.Ici (2 : ℝ)) := fun x hx ↦ by
    have hx2 : 2 ≤ x := Set.mem_Ici.mp hx
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := by linarith
    have h1 := Real.continuousAt_log hx0.ne'
    have h2 : ContinuousAt (fun y ↦ Real.log (y - 1)) x :=
      (continuousAt_id.sub continuousAt_const).log hx1.ne'
    have h3 : ContinuousAt (fun y ↦ (2 * y - 1) / (y * (y - 1))) x :=
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
        (continuousAt_id.mul (continuousAt_id.sub continuousAt_const)) (mul_pos hx0 hx1).ne'
    exact (((h1.sub h2).const_mul 2).sub h3).continuousWithinAt
  have hh'_mono : MonotoneOn h' (Set.Ici (2 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2) hh'_cont hh'_deriv fun _ _ ↦ by
      dsimp only [h'']; positivity
  have hh'_tendsto : Tendsto h' atTop (𝓝 0) := by
    have hinv1 : Tendsto (fun x : ℝ ↦ 1 / (x - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun x : ℝ ↦ x / (x - 1)) atTop (𝓝 1) := by
      have heq : (fun x : ℝ ↦ x / (x - 1)) =ᶠ[atTop] fun x : ℝ ↦ 1 + 1 / (x - 1) := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        field_simp [(by linarith : x - 1 ≠ 0)]; ring
      exact (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv1 :
        Tendsto (fun x : ℝ ↦ 1 + 1 / (x - 1)) atTop (𝓝 1)).congr' heq.symm
    have hlog_tend : Tendsto (fun x : ℝ ↦ 2 * (Real.log x - Real.log (x - 1))) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ 2 * (Real.log x - Real.log (x - 1))) =ᶠ[atTop]
          fun x : ℝ ↦ 2 * Real.log (x / (x - 1)) := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        rw [Real.log_div (by linarith) (by linarith)]
      have hlog0 : Tendsto (fun x : ℝ ↦ 2 * Real.log (x / (x - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio)
      exact hlog0.congr' heq.symm
    have hrat2 : Tendsto (fun x : ℝ ↦ (2 * x - 1) / (x * (x - 1))) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ (2 * x - 1) / (x * (x - 1))) =ᶠ[atTop]
          fun x : ℝ ↦ (2 - x⁻¹) * (1 / (x - 1)) := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        field_simp [(by linarith : x ≠ 0), (by linarith : x - 1 ≠ 0)]
      have h2x : Tendsto (fun x : ℝ ↦ 2 - x⁻¹) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_inv_atTop_zero
      exact (by simpa using h2x.mul hinv1 :
        Tendsto (fun x : ℝ ↦ (2 - x⁻¹) * (1 / (x - 1))) atTop (𝓝 0)).congr' heq.symm
    simpa only [sub_zero] using hlog_tend.sub hrat2
  have hh'_np : ∀ x ∈ interior (Set.Ici (2 : ℝ)), h' x ≤ 0 := fun x hx ↦ by
    simp only [interior_Ici, Set.mem_Ioi] at hx
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hh'_tendsto
      (eventually_ge_atTop x |>.mono fun y hy ↦ hh'_mono hx.le (by linarith : 2 ≤ y) hy)
  have hh_cont : ContinuousOn h (Set.Ici (2 : ℝ)) := fun x hx ↦ by
    have hx2 : 2 ≤ x := Set.mem_Ici.mp hx
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := by linarith
    exact (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul
      ((Real.continuousAt_log hx0.ne').sub
        ((continuousAt_id.sub continuousAt_const).log hx1.ne'))).continuousWithinAt
  have hh_deriv : ∀ x ∈ interior (Set.Ici (2 : ℝ)),
      HasDerivWithinAt h (h' x) (interior (Set.Ici (2 : ℝ))) x := fun x hx ↦ by
    simp only [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1
    refine ((hd1.mul (hlog_deriv x (by linarith))).congr_deriv ?_).hasDerivWithinAt
    dsimp only [h']; field_simp [hx0.ne', hx1.ne']; ring
  have hh_anti : AntitoneOn h (Set.Ici (2 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2) hh_cont hh_deriv hh'_np
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : h (n : ℝ) ≤ h 2 := hh_anti (le_refl 2) hn_ge2 hn_ge2
  have hh2 : h 2 = Real.log 8 := by
    dsimp only [h]; norm_num
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1n_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
  have hhn : h (n : ℝ) = -(((2 * n - 1 : ℕ) : ℝ) * Real.log (1 - 1 / (n : ℝ))) := by
    have h1n_eq : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
    dsimp only [h]
    rw [hcast, h1n_eq, Real.log_div (by linarith) hn_pos.ne']; ring
  rw [hh2, hhn] at hle
  have hlog_nn : 0 ≤ Real.log (8 * (1 - 1 / (n : ℝ)) ^ (2 * n - 1)) := by
    rw [Real.log_mul (by norm_num) (pow_pos h1n_pos _).ne', Real.log_pow]; linarith
  exact (Real.log_nonneg_iff (by positivity)).mp hlog_nn

private lemma bkGrid_one_ge_half {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 ≤ bkGrid n 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : (1 - 1 / (n : ℝ)) ^ (2 * n - 1) =
      (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (2 * (n - 1)) := by
    rw [← pow_succ', show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have hn_cancel : (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 = 1 := by field_simp [hn_pos.ne']
  have hgrid : bkGrid n 1 = 4 * (1 - 1 / (n : ℝ)) ^ (2 * n - 1) := by
    dsimp only [bkGrid]
    simp only [Nat.cast_one, Nat.choose_one_right, pow_one, mul_pow, ← pow_mul]
    rw [show (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 * (1 - 1 / (n : ℝ)) ^ ((n - 1) * 2) =
        ((n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * (1 - 1 / (n : ℝ)) ^ (2 * (n - 1)) by ring,
      hn_cancel, one_mul, hpow]
    ring
  rw [hgrid]
  linarith [eight_mul_one_sub_inv_pow_ge_one hn]

private lemma stirling_robbins_central_lb {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 2) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 12 : ℝ)) <
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) *
        Real.sqrt ((k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ))) := by
  have hk1 : 1 ≤ k := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk1
  have hchoose_eq : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hnat_nat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hnat_nat
  have hden_lt : (k.factorial : ℝ) * ((n - k).factorial : ℝ) <
      (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
        Real.exp (1 / (12 * (k : ℝ)))) *
      (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
        (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
        Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) :=
    mul_lt_mul'' (Real.factorial_lt_stirling_robbins hk1)
      (Real.factorial_lt_stirling_robbins hnk1) (by positivity) (by positivity)
  have hfac_lt : (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ) + 1))) /
      ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
          Real.exp (1 / (12 * (k : ℝ)))) *
        (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
          (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
          Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) < (n.choose k : ℝ) := by
    rw [hchoose_eq]
    exact (div_lt_div_of_pos_right (Real.stirling_robbins_lt_factorial hn1) (by positivity)).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt)
  have hpow_cancel : (((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
      ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) = 1 := by
    have hexp_n : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : k ≤ n)]
    rw [hexp_n, div_pow, div_pow, div_pow, div_pow, div_pow, div_pow]
    field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne', (Real.exp_pos 1).ne']
  have hsqrt_cancel : (Real.sqrt (2 * Real.pi * (n : ℝ)) /
        (Real.sqrt (2 * Real.pi * (k : ℝ)) *
          Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)))) *
      Real.sqrt ((k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ))) = 1 / Real.sqrt (2 * Real.pi) := by
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_mul hpi_pos.le (n : ℝ), Real.sqrt_mul hpi_pos.le (k : ℝ),
      Real.sqrt_mul hpi_pos.le ((n - k : ℕ) : ℝ),
      Real.sqrt_mul hk_pos.le _, Real.sqrt_div hnk_pos.le (n : ℝ)]
    field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne',
      (Real.sqrt_pos.mpr hk_pos).ne', (Real.sqrt_pos.mpr hnk_pos).ne']
  have hexp_rem : -(1 / 12 : ℝ) <
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * (k : ℝ)) - 1 / (12 * ((n - k : ℕ) : ℝ)) := by
    have h1 : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) := by positivity
    have h2 : 1 / (12 * (k : ℝ)) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    have h3 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [show (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ n - k)])
    linarith
  have hexp_comb : Real.exp (1 / (12 * (n : ℝ) + 1)) /
      (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) =
      Real.exp (1 / (12 * (n : ℝ) + 1) - 1 / (12 * (k : ℝ)) -
        1 / (12 * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
  have hmul_lt := mul_lt_mul_of_pos_right hfac_lt (by positivity :
    0 < ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) *
      Real.sqrt ((k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ))))
  have hlhs_eq : ((Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ) + 1))) /
        ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
            Real.exp (1 / (12 * (k : ℝ)))) *
          (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
            Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))))) *
      (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) *
        Real.sqrt ((k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)))) =
      (1 / Real.sqrt (2 * Real.pi)) *
        Real.exp (1 / (12 * (n : ℝ) + 1) - 1 / (12 * (k : ℝ)) -
          1 / (12 * ((n - k : ℕ) : ℝ))) := by
    calc
      _ = (Real.sqrt (2 * Real.pi * (n : ℝ)) /
            (Real.sqrt (2 * Real.pi * (k : ℝ)) *
              Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ))) *
            Real.sqrt ((k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)))) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
            ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) *
          (Real.exp (1 / (12 * (n : ℝ) + 1)) /
            (Real.exp (1 / (12 * (k : ℝ))) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) := by ring
      _ = _ := by rw [hsqrt_cancel, hpow_cancel, hexp_comb, mul_one]
  calc
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 12 : ℝ))
        < (1 / Real.sqrt (2 * Real.pi)) *
            Real.exp (1 / (12 * (n : ℝ) + 1) - 1 / (12 * (k : ℝ)) -
              1 / (12 * ((n - k : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_rem) (by positivity)
    _ < (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) *
          Real.sqrt ((k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ))) := by
          rw [← hlhs_eq]; exact hmul_lt.trans_eq (by ring)

private lemma bkGrid_interior_ge_half {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 2) :
    1 / 2 ≤ bkGrid n k := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1k_eq : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp [hn_pos.ne']
  let C : ℝ := (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k *
      (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))
  have hgrid_eq : bkGrid n k = 4 * C ^ 2 := by
    have hsq : Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) ^ 2 =
        (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := Real.sq_sqrt (by rw [h1k_eq]; positivity)
    dsimp only [bkGrid, C]; rw [mul_pow, mul_pow, mul_pow, hsq]; ring
  have hrob_lt : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 12 : ℝ)) < C := by
    simpa [C, h1k_eq] using stirling_robbins_central_lb hk hkn
  have hexp_11 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
  have hC_low : (11 / 12 : ℝ) / Real.sqrt (2 * Real.pi) < C := by
    have hle : (11 / 12 : ℝ) / Real.sqrt (2 * Real.pi) ≤
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 12 : ℝ)) := by
      rw [div_eq_mul_inv, one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hexp_11 (by positivity)
    exact hle.trans_lt hrob_lt
  have hsq : ((11 / 12 : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2 < C ^ 2 :=
    pow_lt_pow_left₀ hC_low (by positivity) (by norm_num)
  have hpi : Real.pi < (2 * (11 / 12 : ℝ)) ^ 2 := by linarith [Real.pi_lt_d4]
  have hnum : 1 / 2 ≤ 4 * ((11 / 12 : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2 := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [div_pow, Real.sq_sqrt h2pi_pos.le, ← mul_div_assoc, le_div_iff₀ h2pi_pos]
    nlinarith
  rw [hgrid_eq]; linarith

private lemma bkGrid_ge_half {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    1 / 2 ≤ bkGrid n k := by
  rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
  · exact bkGrid_one_ge_half hn
  · rcases eq_or_lt_of_le hk2 with rfl | hk_lt
    · rw [bkGrid_symm (n := n) (k := 1) (by omega) (by omega)]
      exact bkGrid_one_ge_half hn
    · exact bkGrid_interior_ge_half hk_gt1 (by omega)

/-- **Berend–Kontorovich (2013, Theorem 1) sharp binomial MAD lower bound**: for `2 ≤ n` and
`1 / (n : ℝ) ≤ (p : ℝ) ≤ 1 - 1 / (n : ℝ)`,
`Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤`
`∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p)`. -/
theorem sqrt_half_mul_le_integral_abs_sub_binomial (n : ℕ) (p : unitInterval)
    (hn : 2 ≤ n) (hp_low : 1 / (n : ℝ) ≤ (p : ℝ))
    (hp_high : (p : ℝ) ≤ 1 - 1 / (n : ℝ)) :
    Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
      ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp1 : (p : ℝ) < 1 := by linarith [one_div_pos.mpr hn_pos]
  let m : ℕ := ⌊(n : ℝ) * (p : ℝ)⌋₊
  have hm1 : 1 ≤ m := by
    rw [Nat.one_le_floor_iff]
    calc
      (1 : ℝ) = (n : ℝ) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hp_low hn_pos.le
  have hnp_le : (n : ℝ) * (p : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_left hp_high hn_pos.le
    have h2 : (n : ℝ) * (1 - 1 / (n : ℝ)) = (n : ℝ) - 1 := by field_simp [hn_pos.ne']
    linarith
  have hm_le : m ≤ n - 1 := by
    exact_mod_cast (Nat.floor_le (mul_nonneg hn_pos.le (unitInterval.nonneg p))).trans hnp_le
  let k : ℕ := min (m + 1) (n - 1)
  have hk1 : 1 ≤ k := le_min (by omega) (by omega)
  have hk2 : k ≤ n - 1 := min_le_right _ _
  let a : ℝ := (m : ℝ) / (n : ℝ)
  let b : ℝ := (k : ℝ) / (n : ℝ)
  have ha0 : 0 < a := div_pos (by exact_mod_cast hm1) hn_pos
  have hb1 : b < 1 :=
    (div_lt_one hn_pos).mpr (by exact_mod_cast hk2.trans_lt (Nat.sub_lt hn1 zero_lt_one))
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_min (Nat.le_succ m) hm_le) hn_pos.le
  have hp_mem : (p : ℝ) ∈ Set.Icc a b := by
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hn_pos]
      linarith [Nat.floor_le (mul_nonneg hn_pos.le (unitInterval.nonneg p))]
    · have h1n : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
      have hb_min : b = min (((m + 1 : ℕ) : ℝ) / (n : ℝ)) (1 - 1 / (n : ℝ)) := by
        dsimp only [b, k]
        rcases le_total (m + 1) (n - 1) with h | h
        · rw [min_eq_left h, min_eq_left]
          rw [← h1n]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h) hn_pos.le
        · rw [min_eq_right h, min_eq_right, h1n]
          rw [← h1n]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h) hn_pos.le
      rw [hb_min]
      refine le_min ?_ hp_high
      rw [le_div_iff₀ hn_pos]
      have hfl := (Nat.lt_floor_add_one ((n : ℝ) * (p : ℝ))).le
      push_cast; linarith
  have hFa : 1 / 2 ≤ bkFactor n m a := by
    dsimp only [a]; rw [bkFactor_eq_bkGrid_left hn hm_le]; exact bkGrid_ge_half hn hm1 hm_le
  have hFb : 1 / 2 ≤ bkFactor n m b := by
    dsimp only [b]
    rcases le_or_gt (m + 1) (n - 1) with h | h
    · rw [show m = k - 1 by omega, bkFactor_eq_bkGrid_right hn hk1]
      exact bkGrid_ge_half hn hk1 hk2
    · have hkm : k = m := by omega
      rw [hkm, bkFactor_eq_bkGrid_left hn hm_le]
      exact bkGrid_ge_half hn hm1 hm_le
  have hFp : 1 / 2 ≤ bkFactor n m (p : ℝ) :=
    (le_min hFa hFb).trans (bkFactor_min_endpoints_le ha0 hab hb1 hp_mem)
  have hM_nn : 0 ≤ ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hM_sq : (∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p)) ^ 2 =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * bkFactor n m (p : ℝ) := by
    rw [integral_abs_sub_binomial_eq_of_lt_one n p hn1 hp1]
    dsimp only [bkFactor, m]
    calc
      (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
          ((n - 1).choose ⌊(n : ℝ) * (p : ℝ)⌋₊ : ℝ) * (p : ℝ) ^ ⌊(n : ℝ) * (p : ℝ)⌋₊ *
          (1 - (p : ℝ)) ^ (n - 1 - ⌊(n : ℝ) * (p : ℝ)⌋₊)) ^ 2
          = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
              (4 * (n : ℝ) * ((n - 1).choose ⌊(n : ℝ) * (p : ℝ)⌋₊ : ℝ) ^ 2 *
                (((p : ℝ) ^ ⌊(n : ℝ) * (p : ℝ)⌋₊) ^ 2 * (p : ℝ)) *
                (((1 - (p : ℝ)) ^ (n - 1 - ⌊(n : ℝ) * (p : ℝ)⌋₊)) ^ 2 * (1 - (p : ℝ)))) := by ring
      _ = _ := by
            rw [← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ,
              mul_comm ⌊(n : ℝ) * (p : ℝ)⌋₊ 2, mul_comm (n - 1 - ⌊(n : ℝ) * (p : ℝ)⌋₊) 2]
  have hvar_nn : 0 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) :=
    mul_nonneg (mul_nonneg hn_pos.le (unitInterval.nonneg p)) (sub_nonneg.mpr hp1.le)
  have hsq_le : (1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤
      (∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p)) ^ 2 := by
    rw [hM_sq]; linarith [mul_le_mul_of_nonneg_left hFp hvar_nn]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hM_nn)

/-- **Variance-form Berend–Kontorovich binomial MAD lower bound**: for `2 ≤ n` and
`1 / (n : ℝ) ≤ (p : ℝ) ≤ 1 - 1 / (n : ℝ)`,
`Real.sqrt ((1 / 2 : ℝ) * ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(n, p)) ≤`
`∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p)`. -/
theorem sqrt_half_variance_le_integral_abs_sub_binomial (n : ℕ) (p : unitInterval)
    (hn : 2 ≤ n) (hp_low : 1 / (n : ℝ) ≤ (p : ℝ))
    (hp_high : (p : ℝ) ≤ 1 - 1 / (n : ℝ)) :
    Real.sqrt ((1 / 2 : ℝ) * ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(n, p)) ≤
      ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) := by
  rw [integral_sq_sub_binomial, ← mul_assoc, ← mul_assoc]
  exact sqrt_half_mul_le_integral_abs_sub_binomial n p hn hp_low hp_high

/-- **Half-interval Berend–Kontorovich binomial MAD lower bound**: for `2 ≤ n` and
`1 / (n : ℝ) ≤ (p : ℝ) ≤ 1 / 2`,
`(1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ)) ≤`
`∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p)`. -/
theorem half_mul_sqrt_le_integral_abs_sub_binomial (n : ℕ) (p : unitInterval)
    (hn : 2 ≤ n) (hp_low : 1 / (n : ℝ) ≤ (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ)) ≤
      ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n_le : 1 / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hp_high : (p : ℝ) ≤ 1 - 1 / (n : ℝ) := by linarith
  have h1p : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hnp_nn : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg hn_pos.le (unitInterval.nonneg p)
  have hsq : (1 / 4 : ℝ) * ((n : ℝ) * (p : ℝ)) ≤
      (1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [show (1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
      (1 / 2 : ℝ) * ((n : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) by ring]
    nlinarith
  have hsqrt_lhs : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ)) =
      Real.sqrt ((1 / 4 : ℝ) * ((n : ℝ) * (p : ℝ))) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num) ((n : ℝ) * (p : ℝ))]
  rw [hsqrt_lhs]
  exact (Real.sqrt_le_sqrt hsq).trans
    (sqrt_half_mul_le_integral_abs_sub_binomial n p hn hp_low hp_high)

/-- **Berend–Kontorovich binomial MAD lower bound for `HasLaw X Bin(n, p) P`**. -/
theorem sqrt_half_mul_le_integral_abs_sub_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    (hn : 2 ≤ n) (hp_low : 1 / (n : ℝ) ≤ (p : ℝ))
    (hp_high : (p : ℝ) ≤ 1 - 1 / (n : ℝ)) :
    Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
      ∫ ω, |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ∂P := by
  have hcomp := hX.integral_comp (f := fun k : ℕ ↦ |(k : ℝ) - (n : ℝ) * (p : ℝ)|)
    Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ∂P =
    ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) at hcomp
  rw [hcomp]
  exact sqrt_half_mul_le_integral_abs_sub_binomial n p hn hp_low hp_high

/-- **Half-interval Berend–Kontorovich binomial MAD lower bound for `HasLaw X Bin(n, p) P`**. -/
theorem half_mul_sqrt_le_integral_abs_sub_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    (hn : 2 ≤ n) (hp_low : 1 / (n : ℝ) ≤ (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ)) ≤
      ∫ ω, |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ∂P := by
  have hcomp := hX.integral_comp (f := fun k : ℕ ↦ |(k : ℝ) - (n : ℝ) * (p : ℝ)|)
    Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ∂P =
    ∫ k : ℕ, |(k : ℝ) - (n : ℝ) * (p : ℝ)| ∂Bin(n, p) at hcomp
  rw [hcomp]
  exact half_mul_sqrt_le_integral_abs_sub_binomial n p hn hp_low hp_half

/-- **Empirical-mean Berend–Kontorovich lower bound for `HasLaw X Bin(n, p) P`**: for `2 ≤ n`
and `1 / (n : ℝ) ≤ (p : ℝ) ≤ 1 / 2`,
`1 / (2 * Real.sqrt (n : ℝ)) * Real.sqrt (p : ℝ) ≤ ∫ ω, |(X ω : ℝ) / (n : ℝ) - (p : ℝ)| ∂P`. -/
theorem one_div_two_sqrt_mul_le_integral_abs_div_sub_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    (hn : 2 ≤ n) (hp_low : 1 / (n : ℝ) ≤ (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2) :
    1 / (2 * Real.sqrt (n : ℝ)) * Real.sqrt (p : ℝ) ≤
      ∫ ω, |(X ω : ℝ) / (n : ℝ) - (p : ℝ)| ∂P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hbd := div_le_div_of_nonneg_right
    (half_mul_sqrt_le_integral_abs_sub_of_hasLaw_binomial hX hn hp_low hp_half) hn_pos.le
  have hlhs : ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ))) / (n : ℝ) =
      1 / (2 * Real.sqrt (n : ℝ)) * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_mul hn_pos.le]
    conv_lhs => rhs; rw [← Real.mul_self_sqrt hn_pos.le]
    field_simp [hsn_pos.ne']
  have hrhs : (∫ ω, |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ∂P) / (n : ℝ) =
      ∫ ω, |(X ω : ℝ) / (n : ℝ) - (p : ℝ)| ∂P := by
    rw [div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have heq : (X ω : ℝ) / (n : ℝ) - (p : ℝ) = (n : ℝ)⁻¹ * ((X ω : ℝ) - (n : ℝ) * (p : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  rw [← hlhs, ← hrhs]
  exact hbd

/-! ### Non-vacuity and sharpness witnesses -/

/-- **Positive equality witness at `n = 2`, `p = 1 / 2`**: both the Berend–Kontorovich bound
`√((1 / 2) * n * p * (1 - p))` and the half-interval bound `(1 / 2) * √(n * p)` match the exact
binomial MAD `1 / 2`. -/
theorem binomial_mad_eq_half_witness :
    ∃ p : unitInterval, (p : ℝ) = 1 / 2 ∧
      (1 / (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 - 1 / (2 : ℝ)) ∧
      ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) = 1 / 2 ∧
      Real.sqrt ((1 / 2 : ℝ) * (2 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) = 1 / 2 ∧
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * (p : ℝ)) = 1 / 2 := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hmad : ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) = 1 / 2 := by
    have h := integral_abs_sub_binomial_eq_of_lt_one 2 p (by decide) (by rw [hp]; norm_num)
    have hfl : ⌊((2 : ℕ) : ℝ) * (p : ℝ)⌋₊ = 1 := by
      rw [hp]; exact (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    rw [hfl] at h; push_cast at h; rw [h, hp]; norm_num
  have h1 : Real.sqrt ((1 / 2 : ℝ) * (2 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) = 1 / 2 := by
    rw [hp, show (1 / 2 : ℝ) * 2 * (1 / 2) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * (p : ℝ)) = 1 / 2 := by rw [hp]; norm_num
  exact ⟨p, hp, ⟨by rw [hp], by rw [hp]; norm_num⟩, hmad, h1, h2⟩

/-- **Sharpness witness for `2 ≤ n`**: at `n = 1` and `p = 1 / 10`, the binomial MAD equals
`9 / 50 = 0.18 < √0.045 = √((1 / 2) * 1 * (1 / 10) * (9 / 10))`. -/
theorem binomial_mad_sharpness_one_trial_witness :
    ∃ p : unitInterval, (p : ℝ) = 1 / 10 ∧
      ∫ k : ℕ, |(k : ℝ) - (1 : ℝ) * (p : ℝ)| ∂Bin(1, p) = 9 / 50 ∧
      ∫ k : ℕ, |(k : ℝ) - (1 : ℝ) * (p : ℝ)| ∂Bin(1, p) <
        Real.sqrt ((1 / 2 : ℝ) * (1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 10 := rfl
  have hmad : ∫ k : ℕ, |(k : ℝ) - (1 : ℝ) * (p : ℝ)| ∂Bin(1, p) = 9 / 50 := by
    have h := integral_abs_sub_binomial_eq_of_lt_one 1 p le_rfl (by rw [hp]; norm_num)
    have hfl : ⌊((1 : ℕ) : ℝ) * (p : ℝ)⌋₊ = 0 := by
      rw [hp]; exact Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl] at h; push_cast at h; rw [h, hp]; norm_num
  have hlt : ∫ k : ℕ, |(k : ℝ) - (1 : ℝ) * (p : ℝ)| ∂Bin(1, p) <
      Real.sqrt ((1 / 2 : ℝ) * (1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
    rw [hmad, hp]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨p, hp, hmad, hlt⟩

/-- **Sharpness witness for `1 / n ≤ p`**: at `n = 2` and `p = 1 / 100` (where `p < 1 / 2` and
`p ≤ 1 - 1 / 2`), the binomial MAD equals `9801 / 250000 = 0.039204`, strictly below both
`√0.0099` and `(1 / 2) * √0.02`. -/
theorem binomial_mad_sharpness_small_prob_witness :
    ∃ p : unitInterval, (p : ℝ) = 1 / 100 ∧
      (p : ℝ) < 1 / (2 : ℝ) ∧ (p : ℝ) ≤ 1 - 1 / (2 : ℝ) ∧
      ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) = 9801 / 250000 ∧
      ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) <
        Real.sqrt ((1 / 2 : ℝ) * (2 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ∧
      ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) <
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * (p : ℝ)) := by
  let p : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 100 := rfl
  have hmad : ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) = 9801 / 250000 := by
    have h := integral_abs_sub_binomial_eq_of_lt_one 2 p (by decide) (by rw [hp]; norm_num)
    have hfl : ⌊((2 : ℕ) : ℝ) * (p : ℝ)⌋₊ = 0 := by
      rw [hp]; exact Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl] at h; push_cast at h; rw [h, hp]; norm_num
  have hlt1 : ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) <
      Real.sqrt ((1 / 2 : ℝ) * (2 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
    rw [hmad, hp]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt2 : ∫ k : ℕ, |(k : ℝ) - (2 : ℝ) * (p : ℝ)| ∂Bin(2, p) <
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * (p : ℝ)) := by
    rw [hmad, hp]
    have hsq : (9801 / 250000 : ℝ) < Real.sqrt ((1 / 4 : ℝ) * ((2 : ℝ) * (1 / 100 : ℝ))) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    refine hsq.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num) ((2 : ℝ) * (1 / 100 : ℝ)),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact ⟨p, hp, by rw [hp]; norm_num, by rw [hp]; norm_num, hmad, hlt1, hlt2⟩

end ProbabilityTheory
