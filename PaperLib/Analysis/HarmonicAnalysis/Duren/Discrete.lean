/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.BigOperators.ByParts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete Duren-Type Lemmas in One and Several Dimensions

This module establishes the classical one-dimensional discrete Duren lemma with sharp explicit
constants via anchored summation by parts (`Finset.sum_Ico_by_parts_Ico`), its sharpness
counterexample when the tail threshold satisfies $N_0' \ge 2$, and multidimensional multiplicative
discrete Duren lemmas on $\mathbb{N}^d$ (in unconditional forward form, in full $2^d$ equivalence
form with $(N_j + 1)$ scaling, and at positive threshold $N_0 \ge 1$ under a coordinate-slab
support condition).

## Main declarations

- `PaperLib.Duren.discrete_duren_forward_explicit`: forward 1D discrete Duren lemma with sharp
  constant $b / (b - a)$ and automatic summability of $c$.
- `PaperLib.Duren.discrete_duren_converse_explicit`: converse 1D discrete Duren lemma for arbitrary
  threshold $N_0' \in \mathbb{N}$ with explicit constant
  $\max(1, N_0')^b \sum_{n} c_n + (b / a) \max(1, 2^{b - 1}) C'$.
- `PaperLib.Duren.discrete_duren_converse_of_le_one`: unit-coefficient specialization for
  $N_0' \le 1$.
- `PaperLib.Duren.discrete_duren_converse_of_slab`: uniform-constant converse when $c_n = 0$ for
  all $n \le N_0'$.
- `PaperLib.Duren.discrete_duren_iff`: asymptotic equivalence for nonnegative sequences on
  $\mathbb{N}$.
- `PaperLib.Duren.discrete_duren_converse_counterexample`: counterexample showing that for every
  $a < b$, $N_0' \ge 2$, and $K \in \mathbb{R}$, the unit-coefficient $N_0' \le 1$ bound fails.
- `PaperLib.Duren.durenNatRegion`, `PaperLib.Duren.durenNatWeight`,
  `PaperLib.Duren.durenNatBound`, `PaperLib.Duren.durenNatSuccBound`: orthant-split regions,
  weights, and monomial bounds on $\mathrm{Fin}\,d \to \mathbb{N}$.
- `PaperLib.Duren.discrete_duren_mult_step_forward`,
  `PaperLib.Duren.discrete_duren_mult_forward`: unconditional forward transfer on $\mathbb{N}^d$ at
  any threshold $N_0 \in \mathbb{N}$.
- `PaperLib.Duren.discrete_duren_mult_step`, `PaperLib.Duren.discrete_duren_mult_iff`: full $2^d$
  equivalence on $\mathbb{N}^d$ with $(N_j + 1)$ scaling.
- `PaperLib.Duren.discrete_duren_mult_iff_of_slab`: full $2^d$ equivalence at threshold
  $N_0 \ge 1$ under the coordinate-slab support condition
  $\forall n,\, c(n) \neq 0 \to \forall j,\, N_0 < n_j$.
-/

public section

open Filter Topology
open scoped ENNReal

namespace PaperLib.Duren

/-! ### Elementary power-difference and integral-comparison helpers -/

section Helpers

private lemma rpow_neg_sub_succ_le {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-b) - ((n + 1 : ℕ) : ℝ) ^ (-b) ≤ b * (n : ℝ) ^ (-b - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ n)
  have hcont : ContinuousOn (fun x : ℝ ↦ b * x ^ (-b - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hn_pos.trans_le hx.1).ne')
  have hval : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), b * x ^ (-b - 1) =
      (n : ℝ) ^ (-b) - ((n + 1 : ℕ) : ℝ) ^ (-b) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
        rw [Set.uIcc_of_le hle] at hmem; linarith [hmem.1]⟩),
      show -b - 1 + 1 = -b by ring]
    field_simp [hb.ne']
    ring
  rw [← hval]
  calc ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), b * x ^ (-b - 1)
      ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), b * (n : ℝ) ^ (-b - 1) :=
        intervalIntegral.integral_mono_on hle hcont.intervalIntegrable
          intervalIntegrable_const fun x hx ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)) hb.le
    _ = b * (n : ℝ) ^ (-b - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring

private lemma succ_rpow_sub_le {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b ≤
      b * max 1 ((2 : ℝ) ^ (b - 1)) * (n : ℝ) ^ (b - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ n)
  have hcont : ContinuousOn (fun x : ℝ ↦ b * x ^ (b - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hn_pos.trans_le hx.1).ne')
  have hval : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), b * x ^ (b - 1) =
      ((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show b - 1 + 1 = b by ring]
    field_simp [hb.ne']
  rw [← hval]
  calc ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), b * x ^ (b - 1)
      ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          b * max 1 ((2 : ℝ) ^ (b - 1)) * (n : ℝ) ^ (b - 1) := by
        refine intervalIntegral.integral_mono_on hle hcont.intervalIntegrable
          intervalIntegrable_const fun x hx ↦ ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hb.le
        rcases le_or_gt 0 (b - 1) with hbm | hbm
        · have hx_le : x ≤ 2 * (n : ℝ) := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
            exact hx.2.trans h1
          calc x ^ (b - 1) ≤ (2 * (n : ℝ)) ^ (b - 1) :=
                Real.rpow_le_rpow (hn_pos.le.trans hx.1) hx_le hbm
            _ = (2 : ℝ) ^ (b - 1) * (n : ℝ) ^ (b - 1) := Real.mul_rpow zero_le_two hn_pos.le
            _ ≤ max 1 ((2 : ℝ) ^ (b - 1)) * (n : ℝ) ^ (b - 1) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
        · calc x ^ (b - 1) ≤ (n : ℝ) ^ (b - 1) :=
                Real.rpow_le_rpow_of_nonpos hn_pos hx.1 hbm.le
            _ = 1 * (n : ℝ) ^ (b - 1) := (one_mul _).symm
            _ ≤ max 1 ((2 : ℝ) ^ (b - 1)) * (n : ℝ) ^ (b - 1) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)
    _ = b * max 1 ((2 : ℝ) ^ (b - 1)) * (n : ℝ) ^ (b - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring

private lemma sum_Ico_rpow_sub_one_le_tail {a b : ℝ} (hab : a < b) {N M : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Ico (N + 1) M, (i : ℝ) ^ (a - b - 1) ≤ (N : ℝ) ^ (a - b) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hNM : N + 1 ≤ M
  · have hterm : ∀ i ∈ Finset.Ico (N + 1) M,
        (i : ℝ) ^ (a - b - 1) ≤
          (((i - 1 : ℕ) : ℝ) ^ (a - b) - (i : ℝ) ^ (a - b)) / (b - a) := by
      intro i hi
      have hi1 : 1 ≤ i - 1 := by have := (Finset.mem_Ico.mp hi).1; omega
      have hi_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast hi1
      have hsucc : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
        have := (Finset.mem_Ico.mp hi).1
        exact_mod_cast show i - 1 + 1 = i by omega
      have hle : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by linarith
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (a - b - 1))
          (Set.uIcc ((i - 1 : ℕ) : ℝ) (i : ℝ)) := by
        rw [Set.uIcc_of_le hle]
        exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦
          Or.inl (hi_pos.trans_le hx.1).ne'
      have hval : ∫ x in ((i - 1 : ℕ) : ℝ)..(i : ℝ), x ^ (a - b - 1) =
          (((i - 1 : ℕ) : ℝ) ^ (a - b) - (i : ℝ) ^ (a - b)) / (b - a) := by
        rw [integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
          rw [Set.uIcc_of_le hle] at hmem; linarith [hmem.1]⟩),
          show a - b - 1 + 1 = a - b by ring]
        have hne : a - b ≠ 0 := by linarith
        field_simp [hne, hba.ne']
        ring
      rw [← hval]
      calc (i : ℝ) ^ (a - b - 1)
          = ∫ _ in ((i - 1 : ℕ) : ℝ)..(i : ℝ), (i : ℝ) ^ (a - b - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, ← hsucc]; ring
        _ ≤ ∫ x in ((i - 1 : ℕ) : ℝ)..(i : ℝ), x ^ (a - b - 1) :=
              intervalIntegral.integral_mono_on hle intervalIntegrable_const
                hcont.intervalIntegrable fun x hx ↦
                  Real.rpow_le_rpow_of_nonpos (hi_pos.trans_le hx.1) hx.2 (by linarith)
    calc ∑ i ∈ Finset.Ico (N + 1) M, (i : ℝ) ^ (a - b - 1)
        ≤ ∑ i ∈ Finset.Ico (N + 1) M,
            (((i - 1 : ℕ) : ℝ) ^ (a - b) - (i : ℝ) ^ (a - b)) / (b - a) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.Ico (N + 1) M,
            (((i - 1 : ℕ) : ℝ) ^ (a - b) - (i : ℝ) ^ (a - b))) / (b - a) := by
          rw [Finset.sum_div]
      _ = ((N : ℝ) ^ (a - b) - ((M - 1 : ℕ) : ℝ) ^ (a - b)) / (b - a) := by
          congr 1
          have hshift :
              ∑ i ∈ Finset.Ico (N + 1) M,
                (((i - 1 : ℕ) : ℝ) ^ (a - b) - (i : ℝ) ^ (a - b)) =
              -(∑ k ∈ Finset.Ico N (M - 1),
                (((k + 1 : ℕ) : ℝ) ^ (a - b) - (k : ℝ) ^ (a - b))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ h
              simp only [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂; dsimp only at h; omega
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
              dsimp only; omega
            · intro i hi
              have hi' := Finset.mem_Ico.mp hi
              have h1 : i - 1 + 1 = i := by omega
              rw [h1]
              ring
          rw [hshift, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (a - b)) (by omega)]
          ring
      _ ≤ (N : ℝ) ^ (a - b) / (b - a) :=
          div_le_div_of_nonneg_right
            (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (M - 1)) (a - b)]) hba.le
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hN_pos.le _) hba.le

private lemma sum_Ico_rpow_sub_one_le_head {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (a - 1) ≤ (N : ℝ) ^ a / a := by
  rcases le_or_gt 1 a with ha1 | ha1
  · have hterm : ∀ n ∈ Finset.Ico 1 N,
        (n : ℝ) ^ (a - 1) ≤ (((n + 1 : ℕ) : ℝ) ^ a - (n : ℝ) ^ a) / a := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hle : (n : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ n)
      have hval : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (a - 1) =
          (((n + 1 : ℕ) : ℝ) ^ a - (n : ℝ) ^ a) / a := by
        rw [integral_rpow (Or.inl (by linarith)), show a - 1 + 1 = a by ring]
      rw [← hval]
      calc (n : ℝ) ^ (a - 1)
          = ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (a - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (a - 1) :=
              intervalIntegral.integral_mono_on hle intervalIntegrable_const
                (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun x hx ↦
                  Real.rpow_le_rpow hn_pos.le hx.1 (by linarith)
    calc ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (a - 1)
        ≤ ∑ n ∈ Finset.Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ a - (n : ℝ) ^ a) / a :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ a - (n : ℝ) ^ a)) / a := by
          rw [Finset.sum_div]
      _ = ((N : ℝ) ^ a - (1 : ℝ) ^ a) / a := by
          rw [Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ a) hN]; simp
      _ ≤ (N : ℝ) ^ a / a := div_le_div_of_nonneg_right (by linarith [Real.one_rpow a]) ha.le
  · have hterm : ∀ n ∈ Finset.Ico 1 N,
        (n : ℝ) ^ (a - 1) ≤ ((n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a) / a := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
          Real.zero_rpow ha.ne', sub_zero]
        rw [le_div_iff₀ ha]; linarith
      · have hi1 : 1 ≤ n - 1 := by omega
        have hi_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hi1
        have hsucc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast show n - 1 + 1 = n by omega
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
        have hval : ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (a - 1) =
            ((n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a) / a := by
          rw [integral_rpow (Or.inl (by linarith)), show a - 1 + 1 = a by ring]
        rw [← hval]
        calc (n : ℝ) ^ (a - 1)
            = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (a - 1) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, ← hsucc]; ring
          _ ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (a - 1) :=
                intervalIntegral.integral_mono_on hle intervalIntegrable_const
                  (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun x hx ↦
                    Real.rpow_le_rpow_of_nonpos (hi_pos.trans_le hx.1) hx.2 (by linarith)
    calc ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (a - 1)
        ≤ ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a) / a :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a)) / a := by
          rw [Finset.sum_div]
      _ = (((N - 1 : ℕ) : ℝ) ^ a - (0 : ℝ) ^ a) / a := by
          congr 1
          have hshift :
              ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ a - ((n - 1 : ℕ) : ℝ) ^ a) =
              ∑ k ∈ Finset.Ico 0 (N - 1), (((k + 1 : ℕ) : ℝ) ^ a - (k : ℝ) ^ a) := by
            refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
            · intro n₁ hn₁ n₂ hn₂ h
              simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂; dsimp only at h; omega
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
              dsimp only; omega
            · intro n hn
              have hn' := Finset.mem_Ico.mp hn
              have h1 : n - 1 + 1 = n := by omega
              rw [h1]
          rw [hshift, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ a) (Nat.zero_le _)]
          simp
      _ ≤ (N : ℝ) ^ a / a := by
          rw [Real.zero_rpow ha.ne', sub_zero]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le N 1)) ha.le) ha.le

private lemma tsum_tail_eq_sub {c : ℕ → ℝ} (hc : Summable c) (m : ℕ) :
    ∑' k : {k : ℕ // m < k}, c k.1 = (∑' k, c k) - ∑ k ∈ Finset.range (m + 1), c k := by
  have hsum := hc.sum_add_tsum_compl (s := Finset.range (m + 1))
  let e : {k : ℕ // k ∈ (↑(Finset.range (m + 1)) : Set ℕ)ᶜ} ≃ {k : ℕ // m < k} :=
    Equiv.subtypeEquivRight fun k ↦ by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]; omega
  have hcompl : (∑' k : {k : ℕ // k ∈ (↑(Finset.range (m + 1)) : Set ℕ)ᶜ}, c k.1) =
      ∑' k : {k : ℕ // m < k}, c k.1 :=
    Equiv.tsum_eq e (fun k : {k : ℕ // m < k} ↦ c k.1)
  rw [hcompl] at hsum
  linarith

private lemma tendsto_sum_Ico_tail {c : ℕ → ℝ} (hc : Summable c) (N : ℕ) :
    Tendsto (fun M ↦ ∑ n ∈ Finset.Ico (N + 1) (M + 1), c n) atTop
      (𝓝 (∑' n : {n : ℕ // N < n}, c n.1)) := by
  have h1 : Tendsto (fun M ↦ ∑ n ∈ Finset.range (M + 1), c n) atTop (𝓝 (∑' n, c n)) :=
    hc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsplit : ∀ᶠ M in atTop,
      ∑ n ∈ Finset.Ico (N + 1) (M + 1), c n =
        (∑ n ∈ Finset.range (M + 1), c n) - ∑ n ∈ Finset.range (N + 1), c n := by
    filter_upwards [eventually_ge_atTop N] with M hM
    linarith [Finset.sum_range_add_sum_Ico c (show N + 1 ≤ M + 1 by omega)]
  rw [tsum_tail_eq_sub hc N]
  exact (h1.sub_const _).congr' (hsplit.mono fun _ h ↦ h.symm)

private lemma tail_sub_succ {c : ℕ → ℝ} (hc : Summable c) (n : ℕ) :
    (∑' k : {k : ℕ // n < k}, c k.1) - (∑' k : {k : ℕ // n + 1 < k}, c k.1) = c (n + 1) := by
  rw [tsum_tail_eq_sub hc n, tsum_tail_eq_sub hc (n + 1), Finset.sum_range_succ c (n + 1)]
  ring

private lemma sum_Icc_by_parts_tail (R : ℕ → ℝ) (b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * (R (n - 1) - R n) =
      R 0 - (N : ℝ) ^ b * R N +
        ∑ n ∈ Finset.Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    ring

end Helpers

/-! ### One-Dimensional Discrete Duren Lemma -/

section OneDimDiscrete

/-- Forward one-dimensional discrete Duren lemma with sharp constant $b / (b - a)$: a weighted
partial-sum bound $\sum_{n = 1}^N n^b c_n \le C N^a$ for all $N \ge \max(N_0, 1)$ implies
summability of $c$ and $\sum_{n > N} c_n \le (b / (b - a)) C N^{a - b}$ for all
$N \ge \max(N_0, 1)$. -/
theorem discrete_duren_forward_explicit {c : ℕ → ℝ} {a b C : ℝ} {N₀ : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ n, 0 ≤ c n) (hC : 0 ≤ C)
    (hbound : ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n ≤ C * (N : ℝ) ^ a) :
    Summable c ∧ ∀ N : ℕ, max N₀ 1 ≤ N →
      ∑' n : {n : ℕ // N < n}, c n.1 ≤ (b / (b - a)) * C * (N : ℝ) ^ (a - b) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfin : ∀ N M : ℕ, max N₀ 1 ≤ N → N < M →
      ∑ n ∈ Finset.Ico (N + 1) (M + 1), c n ≤
        C * (M : ℝ) ^ (a - b) + (b / (b - a)) * C * (N : ℝ) ^ (a - b) := by
    intro N M hN hNM
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hrew : ∑ n ∈ Finset.Ico (N + 1) (M + 1), c n =
        ∑ n ∈ Finset.Ico (N + 1) (M + 1), (n : ℝ) ^ (-b) • ((n : ℝ) ^ b * c n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_Ico.mp hn).1; exact_mod_cast (show 1 ≤ n by omega)
      rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hrew, Finset.sum_Ico_by_parts_Ico _ _ (show N + 1 < M + 1 by omega)]
    simp only [Nat.add_sub_cancel, smul_eq_mul]
    have hsub_bound : ∀ k : ℕ, N + 1 ≤ k →
        ∑ j ∈ Finset.Ico (N + 1) (k + 1), (j : ℝ) ^ b * c j ≤ C * (k : ℝ) ^ a := by
      intro k hk
      have hsub : Finset.Ico (N + 1) (k + 1) ⊆ Finset.Icc 1 k := fun j hj ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
      calc ∑ j ∈ Finset.Ico (N + 1) (k + 1), (j : ℝ) ^ b * c j
          ≤ ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ b * c j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
              mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) b) (hc j)
        _ ≤ C * (k : ℝ) ^ a :=
            hbound k ((le_max_left N₀ 1).trans (hN.trans (by omega))) (by omega)
    have hterm1 : (M : ℝ) ^ (-b) * (∑ j ∈ Finset.Ico (N + 1) (M + 1), (j : ℝ) ^ b * c j) ≤
        C * (M : ℝ) ^ (a - b) := by
      calc (M : ℝ) ^ (-b) * (∑ j ∈ Finset.Ico (N + 1) (M + 1), (j : ℝ) ^ b * c j)
          ≤ (M : ℝ) ^ (-b) * (C * (M : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left (hsub_bound M (by omega)) (Real.rpow_nonneg hM_pos.le _)
        _ = C * ((M : ℝ) ^ (-b) * (M : ℝ) ^ a) := by ring
        _ = C * (M : ℝ) ^ (a - b) := by rw [← Real.rpow_add hM_pos, show -b + a = a - b by ring]
    have hterm2 : -(∑ i ∈ Finset.Ico (N + 1) M,
        (((i + 1 : ℕ) : ℝ) ^ (-b) - (i : ℝ) ^ (-b)) *
          (∑ j ∈ Finset.Ico (N + 1) (i + 1), (j : ℝ) ^ b * c j)) ≤
        (b / (b - a)) * C * (N : ℝ) ^ (a - b) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ i ∈ Finset.Ico (N + 1) M,
            -((((i + 1 : ℕ) : ℝ) ^ (-b) - (i : ℝ) ^ (-b)) *
              (∑ j ∈ Finset.Ico (N + 1) (i + 1), (j : ℝ) ^ b * c j))
          = ∑ i ∈ Finset.Ico (N + 1) M,
              ((i : ℝ) ^ (-b) - ((i + 1 : ℕ) : ℝ) ^ (-b)) *
                (∑ j ∈ Finset.Ico (N + 1) (i + 1), (j : ℝ) ^ b * c j) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i ∈ Finset.Ico (N + 1) M, (b * C) * (i : ℝ) ^ (a - b - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi1 : 1 ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
            have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
            calc ((i : ℝ) ^ (-b) - ((i + 1 : ℕ) : ℝ) ^ (-b)) *
                  (∑ j ∈ Finset.Ico (N + 1) (i + 1), (j : ℝ) ^ b * c j)
                ≤ (b * (i : ℝ) ^ (-b - 1)) * (C * (i : ℝ) ^ a) :=
                  mul_le_mul (rpow_neg_sub_succ_le hb hi1)
                    (hsub_bound i (Finset.mem_Ico.mp hi).1)
                    (Finset.sum_nonneg fun j _ ↦
                      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) b) (hc j))
                    (mul_nonneg hb.le (Real.rpow_nonneg hi_pos.le _))
              _ = (b * C) * ((i : ℝ) ^ (-b - 1) * (i : ℝ) ^ a) := by ring
              _ = (b * C) * (i : ℝ) ^ (a - b - 1) := by
                  rw [← Real.rpow_add hi_pos, show -b - 1 + a = a - b - 1 by ring]
        _ = (b * C) * ∑ i ∈ Finset.Ico (N + 1) M, (i : ℝ) ^ (a - b - 1) := by rw [← Finset.mul_sum]
        _ ≤ (b * C) * ((N : ℝ) ^ (a - b) / (b - a)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_rpow_sub_one_le_tail hab hN1) (by positivity)
        _ = (b / (b - a)) * C * (N : ℝ) ^ (a - b) := by ring
    linarith
  have hsum : Summable c := by
    set N₁ := max N₀ 1
    refine summable_of_sum_range_le hc
      (c := (∑ n ∈ Finset.range (N₁ + 1), c n) + C + (b / (b - a)) * C * (N₁ : ℝ) ^ (a - b))
      fun M ↦ ?_
    by_cases hM : M ≤ N₁ + 1
    · calc ∑ n ∈ Finset.range M, c n
          ≤ ∑ n ∈ Finset.range (N₁ + 1), c n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun n _ _ ↦ hc n
        _ ≤ (∑ n ∈ Finset.range (N₁ + 1), c n) + C + (b / (b - a)) * C * (N₁ : ℝ) ^ (a - b) := by
            have h1 : 0 ≤ (b / (b - a)) * C * (N₁ : ℝ) ^ (a - b) := by positivity
            linarith
    · have hNM : N₁ < M := by omega
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hMpow : (M : ℝ) ^ (a - b) ≤ 1 := by
        simpa [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos zero_lt_one hM_ge1 (sub_nonpos.mpr hab.le)
      rw [← Finset.sum_range_add_sum_Ico c (show N₁ + 1 ≤ M by omega)]
      have h2 : ∑ n ∈ Finset.Ico (N₁ + 1) M, c n ≤
          C * (M : ℝ) ^ (a - b) + (b / (b - a)) * C * (N₁ : ℝ) ^ (a - b) :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (Nat.le_succ M)) fun n _ _ ↦ hc n).trans
          (hfin N₁ M le_rfl hNM)
      have h3 : C * (M : ℝ) ^ (a - b) ≤ C := by simpa using mul_le_mul_of_nonneg_left hMpow hC
      linarith
  refine ⟨hsum, fun N hN ↦ ?_⟩
  have htend_rhs : Tendsto (fun M : ℕ ↦
      C * (M : ℝ) ^ (a - b) + (b / (b - a)) * C * (N : ℝ) ^ (a - b)) atTop
      (𝓝 ((b / (b - a)) * C * (N : ℝ) ^ (a - b))) := by
    have h0 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (a - b)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, show -(b - a) = a - b by ring] using
        (tendsto_rpow_neg_atTop hba).comp tendsto_natCast_atTop_atTop
    simpa using (h0.const_mul C).add_const ((b / (b - a)) * C * (N : ℝ) ^ (a - b))
  refine le_of_tendsto_of_tendsto (tendsto_sum_Ico_tail hsum N) htend_rhs ?_
  filter_upwards [eventually_gt_atTop N] with M hM
  exact hfin N M hN hM

private lemma discrete_duren_converse_split {c : ℕ → ℝ} {a b C' : ℝ} {M₀ N : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ n, 0 ≤ c n) (hsum : Summable c) (hC' : 0 ≤ C')
    (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N)
    (hbound : ∀ n : ℕ, M₀ ≤ n → ∑' k : {k : ℕ // n < k}, c k.1 ≤ C' * (n : ℝ) ^ (a - b)) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n ≤
      (M₀ : ℝ) ^ b * (∑' n, c n) +
        (b / a) * max 1 ((2 : ℝ) ^ (b - 1)) * C' * (N : ℝ) ^ a := by
  have hb : 0 < b := ha.trans hab
  set R : ℕ → ℝ := fun k ↦ ∑' n : {n : ℕ // k < n}, c n.1
  have hR_nn : ∀ k, 0 ≤ R k := fun k ↦ tsum_nonneg fun n ↦ hc n.1
  have hR_le_tot : ∀ k, R k ≤ ∑' n, c n := fun k ↦ by
    rw [show R k = (∑' n, c n) - ∑ n ∈ Finset.range (k + 1), c n from tsum_tail_eq_sub hsum k]
    linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun n _ ↦ hc n]
  have hrew : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n =
      R 0 - (N : ℝ) ^ b * R N +
        ∑ n ∈ Finset.Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n := by
    have hc_eq : ∀ n ∈ Finset.Icc 1 N, c n = R (n - 1) - R n := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h := tail_sub_succ hsum (n - 1)
      rw [show n - 1 + 1 = n by omega] at h
      exact h.symm
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [hc_eq n hn]]
    exact sum_Icc_by_parts_tail R b hN
  rw [hrew]
  set K := min N M₀
  have hK1 : 1 ≤ K := le_min hN hM₀
  have hKN : K ≤ N := min_le_left N M₀
  have hKM₀ : K ≤ M₀ := min_le_right N M₀
  rw [← Finset.sum_Ico_consecutive _ hK1 hKN]
  have hpart1 : R 0 + ∑ n ∈ Finset.Ico 1 K, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n ≤
      (M₀ : ℝ) ^ b * (∑' n, c n) := by
    calc R 0 + ∑ n ∈ Finset.Ico 1 K, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n
        ≤ (∑' n, c n) +
            ∑ n ∈ Finset.Ico 1 K, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * (∑' n, c n) := by
          refine add_le_add (hR_le_tot 0) (Finset.sum_le_sum fun n _ ↦ ?_)
          have hdiff : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b := by
            linarith [Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr (Nat.le_succ n)) hb.le]
          exact mul_le_mul_of_nonneg_left (hR_le_tot n) hdiff
      _ = (1 + ∑ n ∈ Finset.Ico 1 K, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b)) * (∑' n, c n) := by
          rw [← Finset.sum_mul]; ring
      _ = (K : ℝ) ^ b * (∑' n, c n) := by
          rw [Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ b) hK1]; simp [Real.one_rpow]
      _ ≤ (M₀ : ℝ) ^ b * (∑' n, c n) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg K) (Nat.cast_le.mpr hKM₀) hb.le) (tsum_nonneg hc)
  have hpart2 : ∑ n ∈ Finset.Ico K N, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n ≤
      (b / a) * max 1 ((2 : ℝ) ^ (b - 1)) * C' * (N : ℝ) ^ a := by
    calc ∑ n ∈ Finset.Ico K N, (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n
        ≤ ∑ n ∈ Finset.Ico K N, (b * max 1 ((2 : ℝ) ^ (b - 1)) * C') * (n : ℝ) ^ (a - 1) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnK : K ≤ n := (Finset.mem_Ico.mp hn).1
          have hnN : n < N := (Finset.mem_Ico.mp hn).2
          have hnM₀ : M₀ ≤ n := by
            have : K = M₀ := by simp only [K, min_eq_right_iff]; omega
            omega
          have hn1 : 1 ≤ n := hM₀.trans hnM₀
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          calc (((n + 1 : ℕ) : ℝ) ^ b - (n : ℝ) ^ b) * R n
              ≤ (b * max 1 ((2 : ℝ) ^ (b - 1)) * (n : ℝ) ^ (b - 1)) * (C' * (n : ℝ) ^ (a - b)) :=
                mul_le_mul (succ_rpow_sub_le hb hn1) (hbound n hnM₀) (hR_nn n)
                  (mul_nonneg (mul_nonneg hb.le (le_trans zero_le_one (le_max_left _ _)))
                    (Real.rpow_nonneg hn_pos.le _))
            _ = (b * max 1 ((2 : ℝ) ^ (b - 1)) * C') *
                  ((n : ℝ) ^ (b - 1) * (n : ℝ) ^ (a - b)) := by ring
            _ = (b * max 1 ((2 : ℝ) ^ (b - 1)) * C') * (n : ℝ) ^ (a - 1) := by
                rw [← Real.rpow_add hn_pos, show b - 1 + (a - b) = a - 1 by ring]
      _ ≤ ∑ n ∈ Finset.Ico 1 N, (b * max 1 ((2 : ℝ) ^ (b - 1)) * C') * (n : ℝ) ^ (a - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hK1) fun n _ _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg hb.le (le_trans zero_le_one (le_max_left _ _))) hC')
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (b * max 1 ((2 : ℝ) ^ (b - 1)) * C') * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (a - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ (b * max 1 ((2 : ℝ) ^ (b - 1)) * C') * ((N : ℝ) ^ a / a) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_sub_one_le_head ha hN)
            (mul_nonneg (mul_nonneg hb.le (le_trans zero_le_one (le_max_left _ _))) hC')
      _ = (b / a) * max 1 ((2 : ℝ) ^ (b - 1)) * C' * (N : ℝ) ^ a := by ring
  have hdrop : 0 ≤ (N : ℝ) ^ b * R N :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) b) (hR_nn N)
  linarith

/-- Converse one-dimensional discrete Duren lemma for an arbitrary tail threshold
$N_0' \in \mathbb{N}$ with explicit constant
$\max(1, N_0')^b \sum_n c_n + (b / a) \max(1, 2^{b - 1}) C'$. -/
theorem discrete_duren_converse_explicit {c : ℕ → ℝ} {a b C' : ℝ} {N₀' : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ n, 0 ≤ c n) (hsum : Summable c) (hC' : 0 ≤ C')
    (hbound : ∀ N : ℕ, max 1 N₀' ≤ N →
      ∑' n : {n : ℕ // N < n}, c n.1 ≤ C' * (N : ℝ) ^ (a - b)) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n ≤
        ((max 1 N₀' : ℝ) ^ b * (∑' n, c n) +
          (b / a) * max 1 ((2 : ℝ) ^ (b - 1)) * C') * (N : ℝ) ^ a := by
  intro N hN
  have h1 := discrete_duren_converse_split (M₀ := max 1 N₀') ha hab hc hsum hC'
    (le_max_left 1 N₀') hN hbound
  have hcast : ((max 1 N₀' : ℕ) : ℝ) = max (1 : ℝ) (N₀' : ℝ) := by simp
  rw [hcast] at h1
  have hNa : 1 ≤ (N : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hN) ha.le
  have hmul : (max 1 (N₀' : ℝ)) ^ b * (∑' n, c n) ≤
      (max 1 (N₀' : ℝ)) ^ b * (∑' n, c n) * (N : ℝ) ^ a :=
    le_mul_of_one_le_right
      (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) b) (tsum_nonneg hc))
      hNa
  linarith

/-- Unit-coefficient specialization of `discrete_duren_converse_explicit` when $N_0' \le 1$. -/
theorem discrete_duren_converse_of_le_one {c : ℕ → ℝ} {a b C' : ℝ} {N₀' : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ n, 0 ≤ c n) (hsum : Summable c) (hC' : 0 ≤ C')
    (hN₀' : N₀' ≤ 1)
    (hbound : ∀ N : ℕ, max 1 N₀' ≤ N →
      ∑' n : {n : ℕ // N < n}, c n.1 ≤ C' * (N : ℝ) ^ (a - b)) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n ≤
        (∑' n, c n + (b / a) * max 1 ((2 : ℝ) ^ (b - 1)) * C') * (N : ℝ) ^ a := by
  have hmax : max (1 : ℝ) (N₀' : ℝ) = 1 := max_eq_left (by exact_mod_cast hN₀')
  intro N hN
  simpa [hmax, Real.one_rpow] using
    discrete_duren_converse_explicit ha hab hc hsum hC' hbound N hN

/-- Uniform-constant converse discrete Duren lemma when $c$ vanishes on $\{0, \dots, N_0'\}$
($N_0' \ge 1$): the constant $1 + (b / a) \max(1, 2^{b - 1})$ is independent of both $N_0'$ and
$\sum c_n$. -/
theorem discrete_duren_converse_of_slab {c : ℕ → ℝ} {a b C' : ℝ} {N₀' : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ n, 0 ≤ c n) (hsum : Summable c) (hC' : 0 ≤ C')
    (hN₀' : 1 ≤ N₀') (hslab : ∀ n ≤ N₀', c n = 0)
    (hbound : ∀ N : ℕ, N₀' ≤ N →
      ∑' n : {n : ℕ // N < n}, c n.1 ≤ C' * (N : ℝ) ^ (a - b)) :
    ∀ N : ℕ, N₀' ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n ≤
        (1 + (b / a) * max 1 ((2 : ℝ) ^ (b - 1))) * C' * (N : ℝ) ^ a := by
  intro N hN
  have h1 := discrete_duren_converse_split (M₀ := N₀') ha hab hc hsum hC' hN₀' (hN₀'.trans hN)
    hbound
  have htot : ∑' n, c n = ∑' n : {n : ℕ // N₀' < n}, c n.1 := by
    rw [tsum_tail_eq_sub hsum N₀']
    have hzero : ∑ n ∈ Finset.range (N₀' + 1), c n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ hslab n (by have := Finset.mem_range.mp hn; omega)
    rw [hzero, sub_zero]
  have hN₀'_pos : (0 : ℝ) < (N₀' : ℝ) := by exact_mod_cast hN₀'
  have hR_le : (N₀' : ℝ) ^ b * (∑' n, c n) ≤ C' * (N : ℝ) ^ a := by
    calc (N₀' : ℝ) ^ b * (∑' n, c n)
        = (N₀' : ℝ) ^ b * (∑' n : {n : ℕ // N₀' < n}, c n.1) := by rw [htot]
      _ ≤ (N₀' : ℝ) ^ b * (C' * (N₀' : ℝ) ^ (a - b)) :=
          mul_le_mul_of_nonneg_left (hbound N₀' le_rfl) (Real.rpow_nonneg hN₀'_pos.le b)
      _ = C' * ((N₀' : ℝ) ^ b * (N₀' : ℝ) ^ (a - b)) := by ring
      _ = C' * (N₀' : ℝ) ^ a := by rw [← Real.rpow_add hN₀'_pos, show b + (a - b) = a by ring]
      _ ≤ C' * (N : ℝ) ^ a :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hN₀'_pos.le (Nat.cast_le.mpr hN) ha.le) hC'
  linarith

/-- Asymptotic equivalence form of the one-dimensional discrete Duren lemma for any nonnegative
sequence $c : \mathbb{N} \to \mathbb{R}$ and $0 < a < b$. -/
theorem discrete_duren_iff {c : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : ∀ n, 0 ≤ c n) :
    (∃ C ≥ 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n ≤ C * (N : ℝ) ^ a) ↔
    (Summable c ∧ ∃ C' ≥ 0, ∃ N₀' : ℕ, ∀ N : ℕ, N₀' ≤ N → 1 ≤ N →
      ∑' n : {n : ℕ // N < n}, c n.1 ≤ C' * (N : ℝ) ^ (a - b)) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨C, hC, N₀, hbound⟩
    obtain ⟨hsum, htail⟩ := discrete_duren_forward_explicit ha hab hc hC hbound
    exact ⟨hsum, (b / (b - a)) * C, by positivity, max N₀ 1, fun N hN _ ↦ htail N hN⟩
  · rintro ⟨hsum, C', hC', N₀', hbound⟩
    refine ⟨(max 1 N₀' : ℝ) ^ b * (∑' n, c n) + (b / a) * max 1 ((2 : ℝ) ^ (b - 1)) * C',
      add_nonneg (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) b)
        (tsum_nonneg hc)) (mul_nonneg (mul_nonneg (by positivity)
          (le_trans zero_le_one (le_max_left _ _))) hC'),
      1, fun N _ hN ↦ discrete_duren_converse_explicit ha hab hc hsum hC'
        (fun M hM ↦ hbound M ((le_max_right 1 N₀').trans hM) ((le_max_left 1 N₀').trans hM)) N hN⟩

/-- Sharpness counterexample for the converse discrete Duren lemma: for any $a < b$, any
threshold $N_0' \ge 2$, and any constant $K \in \mathbb{R}$, the unit-coefficient bound
$(\sum c_n + K C') N^a$ fails for $c_k = M \mathbf{1}_{k = N_0'}$ with $C' = 1$ and large $M$. -/
theorem discrete_duren_converse_counterexample {a b : ℝ} (hab : a < b)
    {N₀' : ℕ} (hN₀' : 2 ≤ N₀') (K : ℝ) :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ Summable c ∧
      (∀ N : ℕ, N₀' ≤ N → ∑' n : {n : ℕ // N < n}, c n.1 ≤ 1 * (N : ℝ) ^ (a - b)) ∧
      ∃ N : ℕ, 1 ≤ N ∧
        ((∑' n, c n) + K * 1) * (N : ℝ) ^ a < ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ b * c n := by
  have hN_gt1 : (1 : ℝ) < (N₀' : ℝ) := by exact_mod_cast (show 1 < N₀' by omega)
  have hpow_lt : (N₀' : ℝ) ^ a < (N₀' : ℝ) ^ b := Real.rpow_lt_rpow_of_exponent_lt hN_gt1 hab
  have hgap : 0 < (N₀' : ℝ) ^ b - (N₀' : ℝ) ^ a := sub_pos.mpr hpow_lt
  set M : ℝ := max 1 ((|K| * (N₀' : ℝ) ^ a + 1) / ((N₀' : ℝ) ^ b - (N₀' : ℝ) ^ a))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℕ → ℝ := fun n ↦ if n = N₀' then M else 0
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ by by_cases h : n = N₀' <;> simp [c, h, hM_pos.le]
  have hsum : Summable c := summable_of_ne_finset_zero (s := {N₀'}) fun n hn ↦ by
    simp [c, Finset.mem_singleton.not.mp hn]
  have htot : ∑' n, c n = M := by
    rw [tsum_eq_single N₀' fun n hn ↦ by simp [c, hn]]; simp [c]
  refine ⟨c, hc_nn, hsum, ?_, N₀', by omega, ?_⟩
  · intro N hN
    have hzero : ∀ n : {n : ℕ // N < n}, c n.1 = 0 := fun n ↦ by
      simp [c, (show n.1 ≠ N₀' by have := n.2; omega)]
    rw [tsum_congr hzero, tsum_zero, one_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · rw [htot, mul_one]
    have hmem : N₀' ∈ Finset.Icc 1 N₀' := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hlhs : ∑ n ∈ Finset.Icc 1 N₀', (n : ℝ) ^ b * c n = (N₀' : ℝ) ^ b * M := by
      rw [Finset.sum_eq_single N₀' (fun n _ hne ↦ by simp [c, hne]) (fun h ↦ absurd hmem h)]
      simp [c]
    rw [hlhs]
    have h1 : |K| * (N₀' : ℝ) ^ a + 1 ≤ M * ((N₀' : ℝ) ^ b - (N₀' : ℝ) ^ a) :=
      (div_le_iff₀ hgap).mp (le_max_right _ _)
    have hK : K * (N₀' : ℝ) ^ a ≤ |K| * (N₀' : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (Nat.cast_nonneg N₀') a)
    linarith

end OneDimDiscrete

/-! ### Multidimensional Multiplicative Discrete Duren Lemma -/

section MultidimensionalDiscrete

/-- Orthant-split discrete coordinate region on `Fin d → ℕ`: coordinate `j` is outer (`N j < n j`)
when `ε j = true` and inner (`1 ≤ n j ∧ n j ≤ N j`) when `ε j = false`. -/
def durenNatRegion {d : ℕ} (ε : Fin d → Bool) (N : Fin d → ℕ) : Set (Fin d → ℕ) :=
  {n | ∀ j, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j}

/-- Discrete coordinate weight for signature `ε`: product of `(n j : ℝ) ^ b j` over inner
coordinates (`ε j = false`). -/
noncomputable def durenNatWeight {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool)
    (n : Fin d → ℕ) : ℝ :=
  ∏ j, if ε j then 1 else (n j : ℝ) ^ b j

/-- Target monomial bound `∏ j, (N j : ℝ) ^ (if ε j then a j - b j else a j)`. -/
noncomputable def durenNatBound {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool)
    (N : Fin d → ℕ) : ℝ :=
  ∏ j, (N j : ℝ) ^ (if ε j then a j - b j else a j)

/-- Shifted target monomial bound `∏ j, ((N j : ℝ) + 1) ^ (if ε j then a j - b j else a j)` valid
uniformly down to $N_j = 0$. -/
noncomputable def durenNatSuccBound {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool)
    (N : Fin d → ℕ) : ℝ :=
  ∏ j, ((N j : ℝ) + 1) ^ (if ε j then a j - b j else a j)

@[simp]
theorem mem_durenNatRegion {d : ℕ} {ε : Fin d → Bool} {N n : Fin d → ℕ} :
    n ∈ durenNatRegion ε N ↔ ∀ j, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j := Iff.rfl

theorem durenNatWeight_def {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (n : Fin d → ℕ) :
    durenNatWeight b ε n = ∏ j, if ε j then 1 else (n j : ℝ) ^ b j := by
  unfold durenNatWeight; rfl

theorem durenNatBound_def {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (N : Fin d → ℕ) :
    durenNatBound a b ε N = ∏ j, (N j : ℝ) ^ (if ε j then a j - b j else a j) := by
  unfold durenNatBound; rfl

theorem durenNatSuccBound_def {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (N : Fin d → ℕ) :
    durenNatSuccBound a b ε N = ∏ j, ((N j : ℝ) + 1) ^ (if ε j then a j - b j else a j) := by
  unfold durenNatSuccBound; rfl

theorem durenNatWeight_nonneg {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (n : Fin d → ℕ) :
    0 ≤ durenNatWeight b ε n :=
  Finset.prod_nonneg fun j _ ↦ by cases ε j <;> [exact Real.rpow_nonneg (Nat.cast_nonneg _) _;
    exact zero_le_one]

theorem durenNatBound_nonneg {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (N : Fin d → ℕ) :
    0 ≤ durenNatBound a b ε N :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem durenNatSuccBound_nonneg {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (N : Fin d → ℕ) :
    0 ≤ durenNatSuccBound a b ε N :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

private lemma durenNatWeight_update_false {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (n : Fin d → ℕ) :
    durenNatWeight b (Function.update ε k false) n =
      (n k : ℝ) ^ b k * durenNatWeight b (Function.update ε k true) n := by
  simp only [durenNatWeight]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma durenNatBound_update {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (v : Bool) (N : Fin d → ℕ) (m : ℕ) :
    durenNatBound a b (Function.update ε k v) (Function.update N k m) =
      (m : ℝ) ^ (if v then a k - b k else a k) *
        ∏ j ∈ Finset.univ.erase k, (N j : ℝ) ^ (if ε j then a j - b j else a j) := by
  rw [durenNatBound, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma durenNatSuccBound_update {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (v : Bool) (N : Fin d → ℕ) (m : ℕ) :
    durenNatSuccBound a b (Function.update ε k v) (Function.update N k m) =
      ((m : ℝ) + 1) ^ (if v then a k - b k else a k) *
        ∏ j ∈ Finset.univ.erase k, ((N j : ℝ) + 1) ^ (if ε j then a j - b j else a j) := by
  rw [durenNatSuccBound, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma summable_and_tsum_le_iff_ennreal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {B : ℝ} (hB : 0 ≤ B) :
    (Summable f ∧ ∑' i, f i ≤ B) ↔ ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B := by
  constructor
  · rintro ⟨hsum, hle⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum]
    exact ENNReal.ofReal_le_ofReal hle
  · intro hle
    have hne : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hsum : Summable f := by
      simpa [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal hne
    refine ⟨hsum, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg hf hsum]
    exact hle

private lemma indicator_nonneg {α : Type*} (s : Set α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (x : α) :
    0 ≤ s.indicator f x := by
  by_cases hx : x ∈ s <;> simp [hx, hf]

private lemma slice_indicator_ennreal {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (c : (Fin d → ℕ) → ℝ) (N : Fin d → ℕ) (m : ℕ) :
    (∑' n : Fin d → ℕ, ENNReal.ofReal
      ((durenNatRegion (Function.update ε k false) (Function.update N k m)).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n) n) =
      ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal ((i : ℝ) ^ b k) *
        ∑' n : Fin d → ℕ, ENNReal.ofReal
          (({n : Fin d → ℕ | (∀ j ≠ k, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j) ∧
              n k = i}).indicator (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n))
    ∧
    (∑' n : Fin d → ℕ, ENNReal.ofReal
      ((durenNatRegion (Function.update ε k true) (Function.update N k m)).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n) =
      ∑' i : {i : ℕ // m < i},
        ∑' n : Fin d → ℕ, ENNReal.ofReal
          (({n : Fin d → ℕ | (∀ j ≠ k, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j) ∧
              n k = i.1}).indicator
                (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n)) := by
  let fib (i : ℕ) : Set (Fin d → ℕ) :=
    {n | (∀ j ≠ k, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j) ∧ n k = i}
  let g (n : Fin d → ℕ) : ℝ := durenNatWeight b (Function.update ε k true) n * c n
  have hfib_eq (v : Bool) (n : Fin d → ℕ) :
      n ∈ durenNatRegion (Function.update ε k v) (Function.update N k m) ↔
        (if v then m < n k else 1 ≤ n k ∧ n k ≤ m) ∧ n ∈ fib (n k) := by
    simp only [durenNatRegion, fib, Set.mem_ofPred_eq, and_true]
    constructor
    · intro h
      exact ⟨by simpa using h k, fun j hjk ↦ by simpa [Function.update_of_ne hjk] using h j⟩
    · rintro ⟨hk, hother⟩ j
      by_cases hjk : j = k
      · subst hjk; simpa using hk
      · simpa [Function.update_of_ne hjk] using hother j hjk
  constructor
  · have hswap :
        ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal ((i : ℝ) ^ b k) *
          ∑' n : Fin d → ℕ, ENNReal.ofReal ((fib i).indicator g n) =
        ∑' n : Fin d → ℕ, ∑ i ∈ Finset.Icc 1 m,
          ENNReal.ofReal ((i : ℝ) ^ b k) * ENNReal.ofReal ((fib i).indicator g n) := by
      rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.tsum_mul_left).symm
    rw [hswap]
    refine tsum_congr fun n ↦ ?_
    by_cases hmem : n ∈ durenNatRegion (Function.update ε k false) (Function.update N k m)
    · have h1 := (hfib_eq false n).mp hmem
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hnk_mem : n k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr h1.1
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single (n k)
        (fun i _ hne ↦ by
          have hnot : n ∉ fib i := fun h ↦ hne h.2.symm
          rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero, mul_zero])
        (fun h ↦ absurd hnk_mem h),
        Set.indicator_of_mem h1.2, durenNatWeight_update_false, mul_assoc,
        ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : n ∉ fib i := by
        intro h
        apply hmem
        rw [hfib_eq false]
        simp only [Bool.false_eq_true, ↓reduceIte, h.2]
        exact ⟨Finset.mem_Icc.mp hi, h⟩
      rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero, mul_zero]
  · rw [tsum_comm]
    refine tsum_congr fun n ↦ ?_
    by_cases hmem : n ∈ durenNatRegion (Function.update ε k true) (Function.update N k m)
    · have h1 := (hfib_eq true n).mp hmem
      simp only [↓reduceIte] at h1
      rw [Set.indicator_of_mem hmem, tsum_eq_single (⟨n k, h1.1⟩ : {i : ℕ // m < i})
        fun ⟨i, _⟩ hne ↦ by
          have hne' : i ≠ n k := fun h ↦ hne (Subtype.ext h)
          have hnot : n ∉ fib i := fun h ↦ hne' h.2.symm
          rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero],
        Set.indicator_of_mem h1.2]
    · rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
      symm
      refine tsum_eq_zero_iff.mpr fun ⟨i, hi⟩ ↦ ?_
      have hnot : n ∉ fib i := by
        intro h
        apply hmem
        rw [hfib_eq true]
        simp only [↓reduceIte, h.2]
        exact ⟨hi, h⟩
      rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]

private lemma nat_update_decide_false {d : ℕ} {S : Finset (Fin d)} {k : Fin d} (hk : k ∉ S) :
    Function.update (fun j ↦ decide (j ∈ S)) k false = fun j ↦ decide (j ∈ S) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp [hk]
  · simp [Function.update_of_ne hjk]

private lemma nat_update_decide_true {d : ℕ} {S : Finset (Fin d)} {k : Fin d} :
    Function.update (fun j ↦ decide (j ∈ S)) k true = fun j ↦ decide (j ∈ insert k S) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma nat_filter_decide_eq {d : ℕ} (ε : Fin d → Bool) :
    (fun j ↦ decide (j ∈ Finset.univ.filter (fun j ↦ ε j = true))) = ε := by
  ext j; simp

private lemma ennreal_seq_toReal_spec (sl : ℕ → ℝ≥0∞) (hsl : ∀ i, 1 ≤ i → sl i ≠ ⊤) :
    let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (sl i).toReal
    (∀ i, 0 ≤ s i) ∧ (∀ i, 1 ≤ i → ENNReal.ofReal (s i) = sl i) ∧
      (∀ (β : ℝ) (m : ℕ), ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal ((i : ℝ) ^ β) * sl i =
        ENNReal.ofReal (∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ β * s i)) := by
  intro s
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ by by_cases h : i = 0 <;> simp [s, h]
  have hs_ofReal : ∀ i, 1 ≤ i → ENNReal.ofReal (s i) = sl i := fun i hi ↦ by
    simp only [s, (show i ≠ 0 by omega), ↓reduceIte]
    exact ENNReal.ofReal_toReal (hsl i hi)
  refine ⟨hs_nn, hs_ofReal, fun β m ↦ ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _) (hs_nn i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← hs_ofReal i (Finset.mem_Icc.mp hi).1,
    ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg i) _)]

/-- Unconditional single-coordinate forward step for the multidimensional discrete Duren lemma at
any threshold $N_0 \in \mathbb{N}$: flipping coordinate `k` from inner (`false`) to outer (`true`)
yields both summability on the outer region and the sharp constant $b_k / (b_k - a_k)$. -/
theorem discrete_duren_mult_step_forward {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} {C : ℝ} {N₀ : ℕ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n) (hC : 0 ≤ C)
    (hbound : ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n) n ≤
          C * durenNatBound a b (Function.update ε k false) N) :
    ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n ≤
          (b k / (b k - a k)) * C * durenNatBound a b (Function.update ε k true) N := by
  intro N hN
  have hb : 0 < b k := (ha k).trans (hab k)
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  set P_other : ℝ := ∏ j ∈ Finset.univ.erase k, (N j : ℝ) ^ (if ε j then a j - b j else a j)
  have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let sl : ℕ → ℝ≥0∞ := fun i ↦
    ∑' n : Fin d → ℕ, ENNReal.ofReal
      (({n : Fin d → ℕ | (∀ j ≠ k, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j) ∧
          n k = i}).indicator (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n)
  have hsl_bound : ∀ m : ℕ, max 1 N₀ ≤ m →
      ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal ((i : ℝ) ^ b k) * sl i ≤
        ENNReal.ofReal ((C * P_other) * (m : ℝ) ^ a k) := by
    intro m hm
    have hNm : ∀ j, max 1 N₀ ≤ Function.update N k m j := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa using hm
      · simpa [Function.update_of_ne hjk] using hN j
    have h1 := (summable_and_tsum_le_iff_ennreal
      (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
      (mul_nonneg hC (durenNatBound_nonneg _ _ _ _))).mp (hbound _ hNm)
    rw [(slice_indicator_ennreal b ε k c N m).1, durenNatBound_update] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rwa [show C * ((m : ℝ) ^ a k * P_other) = (C * P_other) * (m : ℝ) ^ a k by ring] at h1
  have hsl_ne_top : ∀ i : ℕ, 1 ≤ i → sl i ≠ ⊤ := fun i hi ↦ by
    have hle := hsl_bound (max i (max 1 N₀)) (le_max_right _ _)
    have hterm : ENNReal.ofReal ((i : ℝ) ^ b k) * sl i < ⊤ :=
      (Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_Icc.mpr ⟨hi, le_max_left _ _⟩)).trans_lt (hle.trans_lt ENNReal.ofReal_lt_top)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((i : ℝ) ^ b k) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hi) _)
    intro htop; rw [htop, ENNReal.mul_top hpos.ne'] at hterm; exact lt_irrefl _ hterm
  let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (sl i).toReal
  obtain ⟨hs_nn, hs_ofReal, hs_sum_eq⟩ := ennreal_seq_toReal_spec sl hsl_ne_top
  have hs_bound : ∀ m : ℕ, max 1 N₀ ≤ m → 1 ≤ m →
      ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ b k * s i ≤ (C * P_other) * (m : ℝ) ^ a k := by
    intro m hm _
    have h1 := hsl_bound m hm
    rw [hs_sum_eq (b k) m, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC hP_nn)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _))] at h1
    exact h1
  obtain ⟨hs_sum, hs_tail⟩ := discrete_duren_forward_explicit (ha k) (hab k) hs_nn
    (mul_nonneg hC hP_nn) hs_bound
  have htail := hs_tail (N k) (by rw [max_eq_left (le_max_left 1 N₀)]; exact hN k)
  rw [summable_and_tsum_le_iff_ennreal
    (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
    (mul_nonneg (mul_nonneg (by positivity) hC) (durenNatBound_nonneg _ _ _ _))]
  have hupd_self : Function.update N k (N k) = N := Function.update_eq_self k N
  have hlhs : ∑' n, ENNReal.ofReal ((durenNatRegion (Function.update ε k true) N).indicator
      (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n) =
      ENNReal.ofReal (∑' i : {i : ℕ // N k < i}, s i.1) := by
    have h1 := (slice_indicator_ennreal b ε k c N (N k)).2
    rw [hupd_self] at h1
    rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun i : {i : ℕ // N k < i} ↦ hs_nn i.1)
      (hs_sum.subtype (fun i : ℕ ↦ N k < i))]
    exact tsum_congr fun i ↦ (hs_ofReal i.1 (by have := i.2; omega)).symm
  rw [hlhs]
  refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
  have hb_eq := durenNatBound_update a b ε k true N (N k)
  rw [hupd_self] at hb_eq
  rw [hb_eq]; simp only [↓reduceIte]; ring

/-- Unconditional multidimensional discrete forward transfer from the all-inner signature
`fun _ ↦ false` to every signature `ε : Fin d → Bool` at any threshold $N_0 \in \mathbb{N}$. -/
theorem discrete_duren_mult_forward {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} {C : ℝ} {N₀ : ℕ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n) (hC : 0 ≤ C)
    (hbound : ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((durenNatRegion (fun _ ↦ false) N).indicator
        (fun n ↦ durenNatWeight b (fun _ ↦ false) n * c n)) ∧
      ∑' n, (durenNatRegion (fun _ ↦ false) N).indicator
        (fun n ↦ durenNatWeight b (fun _ ↦ false) n * c n) n ≤
          C * durenNatBound a b (fun _ ↦ false) N)
    (ε : Fin d → Bool) :
    ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n)) ∧
      ∑' n, (durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n) n ≤
        (∏ j, if ε j then b j / (b j - a j) else 1) * C * durenNatBound a b ε N := by
  have haux : ∀ S : Finset (Fin d), ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((durenNatRegion (fun j ↦ decide (j ∈ S)) N).indicator
        (fun n ↦ durenNatWeight b (fun j ↦ decide (j ∈ S)) n * c n)) ∧
      ∑' n, (durenNatRegion (fun j ↦ decide (j ∈ S)) N).indicator
        (fun n ↦ durenNatWeight b (fun j ↦ decide (j ∈ S)) n * c n) n ≤
          (∏ j ∈ S, b j / (b j - a j)) * C * durenNatBound a b (fun j ↦ decide (j ∈ S)) N := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hbound
    | @insert k S hk ih =>
      have hC_ih : 0 ≤ (∏ j ∈ S, b j / (b j - a j)) * C :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦
          div_nonneg ((ha j).trans (hab j)).le (sub_pos.mpr (hab j)).le) hC
      have hstep := discrete_duren_mult_step_forward (ε := fun j ↦ decide (j ∈ S)) k ha hab hc
        hC_ih (by simpa only [nat_update_decide_false hk] using ih)
      intro N hN
      have h := hstep N hN
      rw [nat_update_decide_true] at h
      rw [Finset.prod_insert hk]
      simpa only [mul_assoc] using h
  have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j ↦ ε j = true), b j / (b j - a j)) =
      ∏ j, if ε j then b j / (b j - a j) else 1 := by
    rw [Finset.prod_filter]
  simpa only [nat_filter_decide_eq ε, hprod_eq] using haux (Finset.univ.filter (fun j ↦ ε j = true))

private lemma discrete_duren_mult_step_succ_forward {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n)
    (h : ∃ C ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n) n ≤
          C * durenNatSuccBound a b (Function.update ε k false) N) :
    ∃ C' ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n ≤
          C' * durenNatSuccBound a b (Function.update ε k true) N := by
  have hb : 0 < b k := (ha k).trans (hab k)
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  rcases h with ⟨C, hC, hbound⟩
  set K := (1 + b k / (b k - a k)) * (2 : ℝ) ^ b k
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K * C, mul_nonneg hK_nn hC, fun N ↦ ?_⟩
  set P_other : ℝ :=
    ∏ j ∈ Finset.univ.erase k, ((N j : ℝ) + 1) ^ (if ε j then a j - b j else a j)
  have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  let sl : ℕ → ℝ≥0∞ := fun i ↦
    ∑' n : Fin d → ℕ, ENNReal.ofReal
      (({n : Fin d → ℕ | (∀ j ≠ k, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j) ∧
          n k = i}).indicator (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n)
  have hsl_bound : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal ((i : ℝ) ^ b k) * sl i ≤
        ENNReal.ofReal ((C * P_other) * ((m : ℝ) + 1) ^ a k) := by
    intro m
    have h1 := (summable_and_tsum_le_iff_ennreal
      (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
      (mul_nonneg hC (durenNatSuccBound_nonneg _ _ _ _))).mp (hbound (Function.update N k m))
    rw [(slice_indicator_ennreal b ε k c N m).1, durenNatSuccBound_update] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rwa [show C * (((m : ℝ) + 1) ^ a k * P_other) =
      (C * P_other) * ((m : ℝ) + 1) ^ a k by ring] at h1
  have hsl_ne_top : ∀ i : ℕ, 1 ≤ i → sl i ≠ ⊤ := fun i hi ↦ by
    have hterm : ENNReal.ofReal ((i : ℝ) ^ b k) * sl i < ⊤ :=
      (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩)).trans_lt
        ((hsl_bound i).trans_lt ENNReal.ofReal_lt_top)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((i : ℝ) ^ b k) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hi) _)
    intro htop; rw [htop, ENNReal.mul_top hpos.ne'] at hterm; exact lt_irrefl _ hterm
  let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (sl i).toReal
  obtain ⟨hs_nn, hs_ofReal, hs_sum_eq⟩ := ennreal_seq_toReal_spec sl hsl_ne_top
  have hs_bound_succ : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ b k * s i ≤ (C * P_other) * ((m : ℝ) + 1) ^ a k := by
    intro m
    have h1 := hsl_bound m
    rw [hs_sum_eq (b k) m, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC hP_nn)
      (Real.rpow_nonneg (by positivity) _))] at h1
    exact h1
  have hs_bound_1 : ∀ m : ℕ, 1 ≤ m → 1 ≤ m →
      ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ b k * s i ≤
        ((2 : ℝ) ^ a k * (C * P_other)) * (m : ℝ) ^ a k := by
    intro m hm _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ b k * s i
        ≤ (C * P_other) * ((m : ℝ) + 1) ^ a k := hs_bound_succ m
      _ ≤ (C * P_other) * (2 * (m : ℝ)) ^ a k :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) (ha k).le) (mul_nonneg hC hP_nn)
      _ = ((2 : ℝ) ^ a k * (C * P_other)) * (m : ℝ) ^ a k := by
          rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg m)]; ring
  obtain ⟨hs_sum, hs_tail⟩ := discrete_duren_forward_explicit (ha k) (hab k) hs_nn
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (mul_nonneg hC hP_nn)) hs_bound_1
  have hs_tail_all : ∑' i : {i : ℕ // N k < i}, s i.1 ≤
      K * (C * P_other) * ((N k : ℝ) + 1) ^ (a k - b k) := by
    rcases eq_or_ne (N k) 0 with hN0 | hN0
    · rw [hN0]
      have hs1 : s 1 ≤ (C * P_other) * (2 : ℝ) ^ a k := by
        simpa [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num] using hs_bound_succ 1
      have htail1 : ∑' i : {i : ℕ // 1 < i}, s i.1 ≤
          (b k / (b k - a k)) * ((2 : ℝ) ^ a k * (C * P_other)) := by
        simpa [Real.one_rpow] using hs_tail 1 le_rfl
      rw [show ∑' i : {i : ℕ // 0 < i}, s i.1 = s 1 + ∑' i : {i : ℕ // 1 < i}, s i.1 by
        linarith [tail_sub_succ hs_sum 0]]
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      have h2le : (2 : ℝ) ^ a k ≤ (2 : ℝ) ^ b k :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (hab k).le
      calc s 1 + ∑' i : {i : ℕ // 1 < i}, s i.1
          ≤ (2 : ℝ) ^ a k * ((1 + b k / (b k - a k)) * (C * P_other)) := by linarith
        _ ≤ (2 : ℝ) ^ b k * ((1 + b k / (b k - a k)) * (C * P_other)) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = K * (C * P_other) := by simp only [K]; ring
    · have hNk1 : 1 ≤ N k := Nat.pos_of_ne_zero hN0
      have hNk_pos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast hNk1
      have hNk_ge1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hNk1
      have hpow : (N k : ℝ) ^ (a k - b k) ≤
          (2 : ℝ) ^ (b k - a k) * ((N k : ℝ) + 1) ^ (a k - b k) := by
        have h1 : (2 * (N k : ℝ)) ^ (a k - b k) ≤ ((N k : ℝ) + 1) ^ (a k - b k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr (hab k).le)
        rw [Real.mul_rpow zero_le_two hNk_pos.le] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two (b k - a k))
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, show b k - a k + (a k - b k) = 0 by ring,
          Real.rpow_zero, one_mul] at hmul
        exact hmul
      have h2mul : (2 : ℝ) ^ a k * (2 : ℝ) ^ (b k - a k) = (2 : ℝ) ^ b k := by
        rw [← Real.rpow_add zero_lt_two, show a k + (b k - a k) = b k by ring]
      calc ∑' i : {i : ℕ // N k < i}, s i.1
          ≤ (b k / (b k - a k)) * ((2 : ℝ) ^ a k * (C * P_other)) * (N k : ℝ) ^ (a k - b k) :=
            hs_tail (N k) (by simpa using hNk1)
        _ ≤ (b k / (b k - a k)) * ((2 : ℝ) ^ a k * (C * P_other)) *
              ((2 : ℝ) ^ (b k - a k) * ((N k : ℝ) + 1) ^ (a k - b k)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (b k / (b k - a k)) * ((2 : ℝ) ^ a k * (2 : ℝ) ^ (b k - a k)) * (C * P_other) *
              ((N k : ℝ) + 1) ^ (a k - b k) := by ring
        _ = (b k / (b k - a k)) * (2 : ℝ) ^ b k * (C * P_other) *
              ((N k : ℝ) + 1) ^ (a k - b k) := by rw [h2mul]
        _ ≤ K * (C * P_other) * ((N k : ℝ) + 1) ^ (a k - b k) := by
            have hleK : (b k / (b k - a k)) * (2 : ℝ) ^ b k ≤ K := by
              simp only [K]; nlinarith [Real.rpow_nonneg zero_le_two (b k)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hleK (mul_nonneg hC hP_nn))
              (Real.rpow_nonneg (by positivity) _)
  rw [summable_and_tsum_le_iff_ennreal
    (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
    (mul_nonneg (mul_nonneg hK_nn hC) (durenNatSuccBound_nonneg _ _ _ _))]
  have hupd_self : Function.update N k (N k) = N := Function.update_eq_self k N
  have hlhs : ∑' n, ENNReal.ofReal ((durenNatRegion (Function.update ε k true) N).indicator
      (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n) =
      ENNReal.ofReal (∑' i : {i : ℕ // N k < i}, s i.1) := by
    have h1 := (slice_indicator_ennreal b ε k c N (N k)).2
    rw [hupd_self] at h1
    rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun i : {i : ℕ // N k < i} ↦ hs_nn i.1)
      (hs_sum.subtype (fun i : ℕ ↦ N k < i))]
    exact tsum_congr fun i ↦ (hs_ofReal i.1 (by have := i.2; omega)).symm
  rw [hlhs]
  refine ENNReal.ofReal_le_ofReal (hs_tail_all.trans_eq ?_)
  have hb_eq := durenNatSuccBound_update a b ε k true N (N k)
  rw [hupd_self] at hb_eq
  rw [hb_eq]; simp only [↓reduceIte]; ring

private lemma discrete_duren_mult_step_succ_converse {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n)
    (h : ∃ C' ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n ≤
          C' * durenNatSuccBound a b (Function.update ε k true) N) :
    ∃ C ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n) n ≤
          C * durenNatSuccBound a b (Function.update ε k false) N := by
  have hb : 0 < b k := (ha k).trans (hab k)
  rcases h with ⟨C', hC', hbound⟩
  set K' := 1 + (b k / a k) * max 1 ((2 : ℝ) ^ (b k - 1))
  have hK'_nn : 0 ≤ K' :=
    add_nonneg zero_le_one
      (mul_nonneg (div_nonneg hb.le (ha k).le) (le_trans zero_le_one (le_max_left _ _)))
  refine ⟨K' * C', mul_nonneg hK'_nn hC', fun N ↦ ?_⟩
  set P_other : ℝ :=
    ∏ j ∈ Finset.univ.erase k, ((N j : ℝ) + 1) ^ (if ε j then a j - b j else a j)
  have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  let sl : ℕ → ℝ≥0∞ := fun i ↦
    ∑' n : Fin d → ℕ, ENNReal.ofReal
      (({n : Fin d → ℕ | (∀ j ≠ k, if ε j then N j < n j else 1 ≤ n j ∧ n j ≤ N j) ∧
          n k = i}).indicator (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n)
  have hsl_tail : ∀ m : ℕ,
      ∑' i : {i : ℕ // m < i}, sl i.1 ≤
        ENNReal.ofReal ((C' * P_other) * ((m : ℝ) + 1) ^ (a k - b k)) := by
    intro m
    have h1 := (summable_and_tsum_le_iff_ennreal
      (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
      (mul_nonneg hC' (durenNatSuccBound_nonneg _ _ _ _))).mp (hbound (Function.update N k m))
    rw [(slice_indicator_ennreal b ε k c N m).2, durenNatSuccBound_update] at h1
    simp only [↓reduceIte] at h1
    rwa [show C' * (((m : ℝ) + 1) ^ (a k - b k) * P_other) =
      (C' * P_other) * ((m : ℝ) + 1) ^ (a k - b k) by ring] at h1
  have hsl_tot_le : ∑' i : {i : ℕ // 0 < i}, sl i.1 ≤ ENNReal.ofReal (C' * P_other) := by
    simpa [Real.one_rpow] using hsl_tail 0
  have hsl_ne_top : ∀ i : ℕ, 1 ≤ i → sl i ≠ ⊤ := fun i hi ↦ by
    have hle : sl i ≤ ∑' j : {j : ℕ // 0 < j}, sl j.1 :=
      le_tsum (fun j : {j : ℕ // 0 < j} ↦ sl j.1) ⟨i, by omega⟩
    exact ((hle.trans hsl_tot_le).trans_lt ENNReal.ofReal_lt_top).ne
  let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (sl i).toReal
  obtain ⟨hs_nn, hs_ofReal, hs_sum_eq⟩ := ennreal_seq_toReal_spec sl hsl_ne_top
  have hs_sum_and_tot : Summable s ∧ ∑' i, s i ≤ C' * P_other := by
    rw [summable_and_tsum_le_iff_ennreal hs_nn (mul_nonneg hC' hP_nn)]
    have h0 : ∑' i : ℕ, ENNReal.ofReal (s i) = ∑' i : {i : ℕ // 0 < i}, sl i.1 := by
      have hsub : ∑' i : {i : ℕ // 0 < i}, ENNReal.ofReal (s i.1) =
          ∑' i : ℕ, ({i : ℕ | 0 < i}).indicator (fun i ↦ ENNReal.ofReal (s i)) i :=
        tsum_subtype {i : ℕ | 0 < i} (fun i ↦ ENNReal.ofReal (s i))
      rw [← tsum_congr fun i : {i : ℕ // 0 < i} ↦ hs_ofReal i.1 (by have := i.2; omega), hsub]
      refine tsum_congr fun i ↦ ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [s]
      · rw [Set.indicator_of_mem hi]
    exact h0 ▸ hsl_tot_le
  have hs_tail : ∀ m : ℕ, max 1 1 ≤ m →
      ∑' i : {i : ℕ // m < i}, s i.1 ≤ (C' * P_other) * (m : ℝ) ^ (a k - b k) := by
    intro m hm
    have hm1 : 1 ≤ m := by simpa using hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hle : ∑' i : {i : ℕ // m < i}, ENNReal.ofReal (s i.1) ≤
        ENNReal.ofReal ((C' * P_other) * ((m : ℝ) + 1) ^ (a k - b k)) := by
      convert hsl_tail m using 1
      exact tsum_congr fun i ↦ hs_ofReal i.1 (by have := i.2; omega)
    have hreal := ((summable_and_tsum_le_iff_ennreal (fun i : {i : ℕ // m < i} ↦ hs_nn i.1)
      (mul_nonneg (mul_nonneg hC' hP_nn) (Real.rpow_nonneg (by positivity) _))).mpr hle).2
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm_pos (by linarith) (sub_nonpos.mpr (hab k).le))
      (mul_nonneg hC' hP_nn))
  have hinner : ∑ i ∈ Finset.Icc 1 (N k), (i : ℝ) ^ b k * s i ≤
      K' * (C' * P_other) * ((N k : ℝ) + 1) ^ a k := by
    rcases eq_or_ne (N k) 0 with hN0 | hN0
    · rw [hN0]
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, Nat.cast_zero,
        zero_add, Real.one_rpow, mul_one]
      positivity
    · have hNk1 : 1 ≤ N k := Nat.pos_of_ne_zero hN0
      have hconv := discrete_duren_converse_of_le_one (ha k) (hab k) hs_nn hs_sum_and_tot.1
        (mul_nonneg hC' hP_nn) le_rfl hs_tail (N k) hNk1
      have hpow : (N k : ℝ) ^ a k ≤ ((N k : ℝ) + 1) ^ a k :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (ha k).le
      calc ∑ i ∈ Finset.Icc 1 (N k), (i : ℝ) ^ b k * s i
          ≤ (∑' i, s i + (b k / a k) * max 1 ((2 : ℝ) ^ (b k - 1)) * (C' * P_other)) *
              (N k : ℝ) ^ a k := hconv
        _ ≤ (K' * (C' * P_other)) * (N k : ℝ) ^ a k := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            simp only [K']; linarith [hs_sum_and_tot.2]
        _ ≤ K' * (C' * P_other) * ((N k : ℝ) + 1) ^ a k :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hK'_nn (mul_nonneg hC' hP_nn))
  rw [summable_and_tsum_le_iff_ennreal
    (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
    (mul_nonneg (mul_nonneg hK'_nn hC') (durenNatSuccBound_nonneg _ _ _ _))]
  have hupd_self : Function.update N k (N k) = N := Function.update_eq_self k N
  have hlhs : ∑' n, ENNReal.ofReal ((durenNatRegion (Function.update ε k false) N).indicator
      (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n) n) =
      ENNReal.ofReal (∑ i ∈ Finset.Icc 1 (N k), (i : ℝ) ^ b k * s i) := by
    have h1 := (slice_indicator_ennreal b ε k c N (N k)).1
    rw [hupd_self] at h1
    exact h1.trans (hs_sum_eq (b k) (N k))
  rw [hlhs]
  refine ENNReal.ofReal_le_ofReal (hinner.trans_eq ?_)
  have hb_eq := durenNatSuccBound_update a b ε k false N (N k)
  rw [hupd_self] at hb_eq
  rw [hb_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Two-way single-coordinate equivalence step for the multidimensional discrete Duren lemma on
$\mathbb{N}^d$ with $(N_j + 1)$ scaling over all $N : \mathrm{Fin}\,d \to \mathbb{N}$. -/
theorem discrete_duren_mult_step {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n) :
    (∃ C ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k false) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k false) n * c n) n ≤
          C * durenNatSuccBound a b (Function.update ε k false) N) ↔
    (∃ C' ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n)) ∧
      ∑' n, (durenNatRegion (Function.update ε k true) N).indicator
        (fun n ↦ durenNatWeight b (Function.update ε k true) n * c n) n ≤
          C' * durenNatSuccBound a b (Function.update ε k true) N) :=
  ⟨discrete_duren_mult_step_succ_forward k ha hab hc,
    discrete_duren_mult_step_succ_converse k ha hab hc⟩

/-- Full $2^d$ equivalence of all orthant-split multidimensional discrete Duren estimates on
$\mathbb{N}^d$ with $(N_j + 1)$ scaling. -/
theorem discrete_duren_mult_iff {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion ε₁ N).indicator (fun n ↦ durenNatWeight b ε₁ n * c n)) ∧
      ∑' n, (durenNatRegion ε₁ N).indicator (fun n ↦ durenNatWeight b ε₁ n * c n) n ≤
        C * durenNatSuccBound a b ε₁ N) ↔
    (∃ C' ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((durenNatRegion ε₂ N).indicator (fun n ↦ durenNatWeight b ε₂ n * c n)) ∧
      ∑' n, (durenNatRegion ε₂ N).indicator (fun n ↦ durenNatWeight b ε₂ n * c n) n ≤
        C' * durenNatSuccBound a b ε₂ N) := by
  have hto_false : ∀ ε : Fin d → Bool,
      (∃ C ≥ 0, ∀ N : Fin d → ℕ,
        Summable ((durenNatRegion (fun _ ↦ false) N).indicator
          (fun n ↦ durenNatWeight b (fun _ ↦ false) n * c n)) ∧
        ∑' n, (durenNatRegion (fun _ ↦ false) N).indicator
          (fun n ↦ durenNatWeight b (fun _ ↦ false) n * c n) n ≤
            C * durenNatSuccBound a b (fun _ ↦ false) N) ↔
      (∃ C' ≥ 0, ∀ N : Fin d → ℕ,
        Summable ((durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n)) ∧
        ∑' n, (durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n) n ≤
          C' * durenNatSuccBound a b ε N) := by
    intro ε
    have haux : ∀ S : Finset (Fin d),
        (∃ C ≥ 0, ∀ N : Fin d → ℕ,
          Summable ((durenNatRegion (fun _ ↦ false) N).indicator
            (fun n ↦ durenNatWeight b (fun _ ↦ false) n * c n)) ∧
          ∑' n, (durenNatRegion (fun _ ↦ false) N).indicator
            (fun n ↦ durenNatWeight b (fun _ ↦ false) n * c n) n ≤
              C * durenNatSuccBound a b (fun _ ↦ false) N) ↔
        (∃ C' ≥ 0, ∀ N : Fin d → ℕ,
          Summable ((durenNatRegion (fun j ↦ decide (j ∈ S)) N).indicator
            (fun n ↦ durenNatWeight b (fun j ↦ decide (j ∈ S)) n * c n)) ∧
          ∑' n, (durenNatRegion (fun j ↦ decide (j ∈ S)) N).indicator
            (fun n ↦ durenNatWeight b (fun j ↦ decide (j ∈ S)) n * c n) n ≤
              C' * durenNatSuccBound a b (fun j ↦ decide (j ∈ S)) N) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hk ih =>
        have hstep := discrete_duren_mult_step (c := c) (a := a) (b := b)
          (ε := fun j ↦ decide (j ∈ S)) k ha hab hc
        rw [nat_update_decide_false hk, nat_update_decide_true] at hstep
        exact ih.trans hstep
    simpa only [nat_filter_decide_eq ε] using haux (Finset.univ.filter (fun j ↦ ε j = true))
  exact (hto_false ε₁).symm.trans (hto_false ε₂)

/-- Full $2^d$ equivalence of all orthant-split multidimensional discrete Duren estimates at
threshold $N_0 \ge 1$ under the coordinate-slab support hypothesis
`∀ n, c n ≠ 0 → ∀ j, N₀ < n j`. -/
theorem discrete_duren_mult_iff_of_slab {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    {a b : Fin d → ℝ} {N₀ : ℕ} (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ n, 0 ≤ c n)
    (hN₀ : 1 ≤ N₀) (hslab : ∀ n, c n ≠ 0 → ∀ j, N₀ < n j) (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ N : Fin d → ℕ, (∀ j, N₀ ≤ N j) →
      Summable ((durenNatRegion ε₁ N).indicator (fun n ↦ durenNatWeight b ε₁ n * c n)) ∧
      ∑' n, (durenNatRegion ε₁ N).indicator (fun n ↦ durenNatWeight b ε₁ n * c n) n ≤
        C * durenNatBound a b ε₁ N) ↔
    (∃ C' ≥ 0, ∀ N : Fin d → ℕ, (∀ j, N₀ ≤ N j) →
      Summable ((durenNatRegion ε₂ N).indicator (fun n ↦ durenNatWeight b ε₂ n * c n)) ∧
      ∑' n, (durenNatRegion ε₂ N).indicator (fun n ↦ durenNatWeight b ε₂ n * c n) n ≤
        C' * durenNatBound a b ε₂ N) := by
  have hext : ∀ ε : Fin d → Bool,
      (∃ C ≥ 0, ∀ N : Fin d → ℕ, (∀ j, N₀ ≤ N j) →
        Summable ((durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n)) ∧
        ∑' n, (durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n) n ≤
          C * durenNatBound a b ε N) ↔
      (∃ C ≥ 0, ∀ N : Fin d → ℕ,
        Summable ((durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n)) ∧
        ∑' n, (durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n) n ≤
          C * durenNatSuccBound a b ε N) := by
    intro ε
    constructor
    · rintro ⟨C, hC, hbound⟩
      set K := ∏ j : Fin d, if ε j then (2 : ℝ) ^ (b j - a j) else 1
      have hK_nn : 0 ≤ K := Finset.prod_nonneg fun j _ ↦ by
        cases ε j <;> [exact zero_le_one; exact Real.rpow_nonneg zero_le_two _]
      refine ⟨K * C, mul_nonneg hK_nn hC, fun N ↦ ?_⟩
      by_cases hex : ∃ j, ε j = false ∧ N j ≤ N₀
      · rcases hex with ⟨j₀, hj₀, hle⟩
        have hzero : ∀ n, (durenNatRegion ε N).indicator (fun n ↦ durenNatWeight b ε n * c n) n =
            0 := fun n ↦ by
          by_cases hmem : n ∈ durenNatRegion ε N
          · by_cases hcn : c n = 0
            · simp [Set.indicator_of_mem hmem, hcn]
            · exfalso
              have h1 : 1 ≤ n j₀ ∧ n j₀ ≤ N j₀ := by simpa [durenNatRegion, hj₀] using hmem j₀
              exact absurd (hslab n hcn j₀) (by omega)
          · simp [Set.indicator_of_notMem hmem]
        refine ⟨summable_zero.congr fun n ↦ (hzero n).symm, ?_⟩
        rw [tsum_congr hzero, tsum_zero]
        exact mul_nonneg (mul_nonneg hK_nn hC) (durenNatSuccBound_nonneg _ _ _ _)
      · push Not at hex
        set M : Fin d → ℕ := fun j ↦ max N₀ (N j)
        have hM : ∀ j, N₀ ≤ M j := fun j ↦ le_max_left _ _
        have h1 := (summable_and_tsum_le_iff_ennreal
          (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
          (mul_nonneg hC (durenNatBound_nonneg _ _ _ _))).mp (hbound M hM)
        rw [summable_and_tsum_le_iff_ennreal
          (indicator_nonneg _ fun n ↦ mul_nonneg (durenNatWeight_nonneg _ _ n) (hc n))
          (mul_nonneg (mul_nonneg hK_nn hC) (durenNatSuccBound_nonneg _ _ _ _))]
        have heq_enn :
            ∑' n, ENNReal.ofReal ((durenNatRegion ε N).indicator
              (fun n ↦ durenNatWeight b ε n * c n) n) =
            ∑' n, ENNReal.ofReal ((durenNatRegion ε M).indicator
              (fun n ↦ durenNatWeight b ε n * c n) n) := by
          refine tsum_congr fun n ↦ ?_
          by_cases hcn : c n = 0
          · by_cases h1 : n ∈ durenNatRegion ε N <;> by_cases h2 : n ∈ durenNatRegion ε M <;>
              simp [h1, h2, hcn]
          · have hiff_mem : n ∈ durenNatRegion ε N ↔ n ∈ durenNatRegion ε M := by
              simp only [durenNatRegion, Set.mem_ofPred_eq]
              refine forall_congr' fun j ↦ ?_
              cases hεj : ε j
              · have hgt : N₀ < N j := hex j hεj
                simp only [Bool.false_eq_true, ↓reduceIte, M, max_eq_right hgt.le]
              · simp only [↓reduceIte, M, max_lt_iff]
                exact ⟨fun h ↦ ⟨hslab n hcn j, h⟩, fun h ↦ h.2⟩
            by_cases hmem : n ∈ durenNatRegion ε N
            · simp [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff_mem.mp hmem)]
            · simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff_mem.mpr hmem)]
        rw [heq_enn]
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hcomp : durenNatBound a b ε M ≤ K * durenNatSuccBound a b ε N := by
          dsimp only [K]
          rw [durenNatBound, durenNatSuccBound, ← Finset.prod_mul_distrib]
          apply Finset.prod_le_prod₀
          · exact fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
          · intro j _
            cases hεj : ε j
            · have hgt : N₀ < N j := hex j hεj
              simp only [Bool.false_eq_true, ↓reduceIte, one_mul, M, max_eq_right hgt.le]
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (ha j).le
            · simp only [↓reduceIte, M]
              have hM1 : (1 : ℝ) ≤ ((max N₀ (N j) : ℕ) : ℝ) := by
                exact_mod_cast (hN₀.trans (le_max_left N₀ (N j)))
              have hM_ge_N : ((N j : ℝ) + 1) ≤ 2 * ((max N₀ (N j) : ℕ) : ℝ) := by
                have hle : (N j : ℝ) ≤ ((max N₀ (N j) : ℕ) : ℝ) := by
                  exact_mod_cast le_max_right N₀ (N j)
                linarith
              have hstep : (2 * ((max N₀ (N j) : ℕ) : ℝ)) ^ (a j - b j) ≤
                  ((N j : ℝ) + 1) ^ (a j - b j) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_N (sub_nonpos.mpr (hab j).le)
              rw [Real.mul_rpow zero_le_two (by positivity)] at hstep
              have hmul := mul_le_mul_of_nonneg_left hstep
                (Real.rpow_nonneg zero_le_two (b j - a j))
              have hcancel : (2 : ℝ) ^ (b j - a j) * (2 : ℝ) ^ (a j - b j) = 1 := by
                rw [← Real.rpow_add zero_lt_two, show b j - a j + (a j - b j) = 0 by ring,
                  Real.rpow_zero]
              calc ((max N₀ (N j) : ℕ) : ℝ) ^ (a j - b j)
                  = (2 : ℝ) ^ (b j - a j) *
                      ((2 : ℝ) ^ (a j - b j) * ((max N₀ (N j) : ℕ) : ℝ) ^ (a j - b j)) := by
                    rw [← mul_assoc, hcancel, one_mul]
                _ ≤ (2 : ℝ) ^ (b j - a j) * ((N j : ℝ) + 1) ^ (a j - b j) := hmul
        calc C * durenNatBound a b ε M ≤ C * (K * durenNatSuccBound a b ε N) :=
              mul_le_mul_of_nonneg_left hcomp hC
          _ = K * C * durenNatSuccBound a b ε N := by ring
    · rintro ⟨C, hC, hbound⟩
      set K := ∏ j : Fin d, if ε j then 1 else (2 : ℝ) ^ a j
      have hK_nn : 0 ≤ K := Finset.prod_nonneg fun j _ ↦ by
        cases ε j <;> [exact Real.rpow_nonneg zero_le_two _; exact zero_le_one]
      refine ⟨K * C, mul_nonneg hK_nn hC, fun N hN ↦ ?_⟩
      refine ⟨(hbound N).1, (hbound N).2.trans ?_⟩
      have hcomp : durenNatSuccBound a b ε N ≤ K * durenNatBound a b ε N := by
        dsimp only [K]
        rw [durenNatSuccBound, durenNatBound, ← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod₀
        · exact fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        · intro j _
          have hNj1 : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (hN₀.trans (hN j))
          cases hεj : ε j
          · simp only [Bool.false_eq_true, ↓reduceIte]
            calc ((N j : ℝ) + 1) ^ a j ≤ (2 * (N j : ℝ)) ^ a j :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (ha j).le
              _ = (2 : ℝ) ^ a j * (N j : ℝ) ^ a j :=
                  Real.mul_rpow zero_le_two (Nat.cast_nonneg _)
          · simp only [↓reduceIte, one_mul]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
              (sub_nonpos.mpr (hab j).le)
      calc C * durenNatSuccBound a b ε N ≤ C * (K * durenNatBound a b ε N) :=
            mul_le_mul_of_nonneg_left hcomp hC
        _ = K * C * durenNatBound a b ε N := by ring
  exact (hext ε₁).trans ((discrete_duren_mult_iff ha hab hc ε₁ ε₂).trans (hext ε₂).symm)

end MultidimensionalDiscrete

end PaperLib.Duren
