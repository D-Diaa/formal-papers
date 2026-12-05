/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.OrderedWeightedNorm

import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Data.Nat.Choose.Sum

/-!
# Hypergeometric Selection Probabilities and Block-Structured Selection Norms

Hypergeometric rank-selection probabilities `randomThenGreedyWeight` and Euclidean coordinate and
block-selection norms (`randomUniformNorm`, `randomThenGreedyNorm`, `blockGreedyNorm`,
`blockRandomNorm`, `randomBlocksGreedyNorm`, `partitionGreedyNorm`, and
`partitionRandomBlocksGreedyNorm`) on `EuclideanSpace ℝ ι` and
`PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))`.

## Main declarations

- Hypergeometric probabilities: `Optimization.randomThenGreedyCount`,
  `Optimization.randomThenGreedyWeight`, `Optimization.randomThenGreedyWeight_nonneg`,
  `Optimization.randomThenGreedyWeight_le_one`, `Optimization.randomThenGreedyWeight_eq_div_of_lt`,
  `Optimization.randomThenGreedyWeight_eq_div_of_le`,
  `Optimization.randomThenGreedyWeight_eq_zero_of_tail`,
  `Optimization.randomThenGreedyCount_succ_add`, `Optimization.randomThenGreedyWeight_antitone`,
  `Optimization.sum_range_randomThenGreedyCount`, `Optimization.sum_range_randomThenGreedyWeight`,
  `Optimization.card_filter_powersetCard_rank_lt`.
- Randomized and block-structured selection norms: `Optimization.restrictEuclideanLM`,
  `Optimization.topKSqNormSqOn`, `Optimization.topKNormOn`, `Optimization.topKSeminormOn`,
  `Optimization.div_card_mul_sum_sq_le_topKSqNormSqOn`, `Optimization.expect_powersetCard_sum`,
  `Optimization.randomUniformNormSq`, `Optimization.randomUniformNorm`,
  `Optimization.randomUniformSeminorm`, `Optimization.randomUniformNormSq_eq`,
  `Optimization.randomThenGreedyNormSq`, `Optimization.randomThenGreedyNorm`,
  `Optimization.randomThenGreedySeminorm`,
  `Optimization.randomThenGreedyNormSq_eq_orderedWeightedNormSq`,
  `Optimization.randomThenGreedyNormSq_equiv`, `Optimization.randomThenGreedyNorm_eq_zero_iff`,
  `Optimization.blockProjLM`, `Optimization.blockGreedyNormSq`, `Optimization.blockGreedyNorm`,
  `Optimization.blockGreedySeminorm`, `Optimization.blockGreedyNormSq_equiv`,
  `Optimization.blockRandomNormSq`, `Optimization.blockRandomNorm`,
  `Optimization.blockRandomSeminorm`, `Optimization.blockRandomNormSq_eq`,
  `Optimization.randomBlocksGreedyNormSq`, `Optimization.randomBlocksGreedyNorm`,
  `Optimization.randomBlocksGreedySeminorm`, `Optimization.randomBlocksGreedyNormSq_eq`,
  `Optimization.randomBlocksGreedyNormSq_equiv`, `Optimization.partitionGreedyNormSq`,
  `Optimization.partitionGreedyNorm`, `Optimization.partitionGreedySeminorm`,
  `Optimization.partitionGreedyNormSq_equiv`, `Optimization.partitionRandomBlocksGreedyNormSq`,
  `Optimization.partitionRandomBlocksGreedyNorm`,
  `Optimization.partitionRandomBlocksGreedySeminorm`,
  `Optimization.partitionRandomBlocksGreedyNormSq_eq`,
  `Optimization.partitionRandomBlocksGreedyNormSq_equiv`.
- Non-vacuity witnesses: `Optimization.randomThenGreedyWeight_fin3_2_1`,
  `Optimization.randomThenGreedyNormSq_fin3_witness`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace Optimization

private lemma euclideanSpace_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma filter_lt_card_eq_nat {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) = k := by
  rw [show (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩,
    Finset.card_map, Finset.card_fin]

private lemma min_div_le_div {n P B : ℕ} (hn : 0 < n) (hnB : n ≤ B) (hPB : P ≤ B) :
    (P : ℝ) / B ≤ (min P n : ℝ) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt P n with hPn | hnP
  · rw [← Nat.cast_min, min_eq_left hPn]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg P) hn' (Nat.cast_le.mpr hnB)
  · rw [← Nat.cast_min, min_eq_right hnP.le, div_self hn'.ne']
    exact (div_le_one (Nat.cast_pos.mpr (hn.trans_le hnB))).mpr (Nat.cast_le.mpr hPB)

/-! ### 3. Hypergeometric Selection Probabilities -/
section RandomThenGreedyWeights
/-- Combinatorial count of `M`-element subsets of `Fin N` containing rank `r` (0-based) within
their top `K` elements. -/
def randomThenGreedyCount (N M K r : ℕ) : ℕ :=
  if r < N then ∑ j ∈ Finset.range (min K M), r.choose j * (N - 1 - r).choose (M - 1 - j) else 0

/-- Selection probability `π_{N, M, K}(r)` for rank `r` under uniform-`M`-then-greedy-`K`. -/
def randomThenGreedyWeight (N M K r : ℕ) : ℝ :=
  if M ≤ N then (randomThenGreedyCount N M K r : ℝ) / (N.choose M : ℝ) else 0

theorem randomThenGreedyCount_def (N M K r : ℕ) :
    randomThenGreedyCount N M K r = if r < N then
      ∑ j ∈ Finset.range (min K M), r.choose j * (N - 1 - r).choose (M - 1 - j) else 0 := rfl

theorem randomThenGreedyWeight_def (N M K r : ℕ) :
    randomThenGreedyWeight N M K r =
      if M ≤ N then (randomThenGreedyCount N M K r : ℝ) / (N.choose M : ℝ) else 0 := rfl

@[simp, grind =] theorem randomThenGreedyCount_of_not_lt {N M K r : ℕ} (hr : ¬ r < N) :
    randomThenGreedyCount N M K r = 0 := by simp [randomThenGreedyCount_def, hr]

@[simp, grind =] theorem randomThenGreedyWeight_of_not_lt {N M K r : ℕ} (hr : ¬ r < N) :
    randomThenGreedyWeight N M K r = 0 := by simp [randomThenGreedyWeight_def, hr]

@[simp, grind =] theorem randomThenGreedyCount_zero_sub (N K r : ℕ) :
    randomThenGreedyCount N 0 K r = 0 := by simp [randomThenGreedyCount_def]

@[simp, grind =] theorem randomThenGreedyCount_zero_top (N M r : ℕ) :
    randomThenGreedyCount N M 0 r = 0 := by simp [randomThenGreedyCount_def]

@[simp, grind =] theorem randomThenGreedyWeight_of_lt_sub {N M K r : ℕ} (hNM : N < M) :
    randomThenGreedyWeight N M K r = 0 := by simp [randomThenGreedyWeight_def, not_le.mpr hNM]

theorem randomThenGreedyWeight_nonneg (N M K r : ℕ) : 0 ≤ randomThenGreedyWeight N M K r := by
  rw [randomThenGreedyWeight_def]; split_ifs <;> positivity

private lemma vandermonde_split_choose {N M r : ℕ} (hM : 1 ≤ M) (hr : r < N) :
    ∑ j ∈ Finset.range M, r.choose j * (N - 1 - r).choose (M - 1 - j) =
      (N - 1).choose (M - 1) := by
  have hvan := Nat.add_choose_eq r (N - 1 - r) (M - 1)
  rw [show r + (N - 1 - r) = N - 1 by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ r.choose i * (N - 1 - r).choose j) (M - 1),
    show (M - 1).succ = M from Nat.sub_add_cancel hM] at hvan
  exact hvan.symm

theorem randomThenGreedyCount_eq_choose_of_le {N M K r : ℕ} (hMK : M ≤ K) (hM : 1 ≤ M)
    (hr : r < N) : randomThenGreedyCount N M K r = (N - 1).choose (M - 1) := by
  simp only [randomThenGreedyCount_def, hr, ↓reduceIte, min_eq_right hMK]
  exact vandermonde_split_choose hM hr

theorem randomThenGreedyCount_eq_choose_of_lt {N M K r : ℕ} (hrK : r < K) (hrN : r < N)
    (hM : 1 ≤ M) : randomThenGreedyCount N M K r = (N - 1).choose (M - 1) := by
  rcases le_or_gt M K with hMK | hKM
  · exact randomThenGreedyCount_eq_choose_of_le hMK hM hrN
  · simp only [randomThenGreedyCount_def, hrN, ↓reduceIte, min_eq_left hKM.le]
    have hsub : ∑ j ∈ Finset.range K, r.choose j * (N - 1 - r).choose (M - 1 - j) =
        ∑ j ∈ Finset.range M, r.choose j * (N - 1 - r).choose (M - 1 - j) :=
      Finset.sum_subset (Finset.range_mono hKM.le) fun j _ hj ↦ by
        simp only [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [hsub, vandermonde_split_choose hM hrN]

private lemma choose_pred_div_choose {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ((N - 1).choose (M - 1) : ℝ) / (N.choose M : ℝ) = (M : ℝ) / N := by
  have hmul : (N - 1).choose (M - 1) * N = M * N.choose M := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (M - 1)
    rwa [Nat.sub_add_cancel (hM.trans hMN), Nat.sub_add_cancel hM, mul_comm N _,
      mul_comm (N.choose M) M] at h
  rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hMN)).ne'
    (Nat.cast_pos.mpr (hM.trans hMN)).ne']
  exact_mod_cast hmul

/-- Top-rank saturation: for `r < K`, `r < N`, and `1 ≤ M ≤ N`,
`randomThenGreedyWeight N M K r = (M : ℝ) / N`. -/
theorem randomThenGreedyWeight_eq_div_of_lt {N M K r : ℕ} (hrK : r < K) (hrN : r < N)
    (hM : 1 ≤ M) (hMN : M ≤ N) : randomThenGreedyWeight N M K r = (M : ℝ) / N := by
  simp only [randomThenGreedyWeight_def, hMN, ↓reduceIte,
    randomThenGreedyCount_eq_choose_of_lt hrK hrN hM]; exact choose_pred_div_choose hM hMN

theorem randomThenGreedyWeight_eq_div_of_le {N M K r : ℕ} (hMK : M ≤ K) (hM : 1 ≤ M)
    (hMN : M ≤ N) (hrN : r < N) : randomThenGreedyWeight N M K r = (M : ℝ) / N := by
  simp only [randomThenGreedyWeight_def, hMN, ↓reduceIte,
    randomThenGreedyCount_eq_choose_of_le hMK hM hrN]; exact choose_pred_div_choose hM hMN

/-- Tail vanishing: when `K ≤ M` and `N + K ≤ r + M`, `randomThenGreedyCount N M K r = 0`. -/
theorem randomThenGreedyCount_eq_zero_of_tail {N M K r : ℕ} (hKM : K ≤ M)
    (htail : N + K ≤ r + M) : randomThenGreedyCount N M K r = 0 := by
  rw [randomThenGreedyCount_def]; split_ifs with hrN
  · rw [min_eq_left hKM]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjK : j < K := Finset.mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by omega : N - 1 - r < M - 1 - j), mul_zero]
  · rfl

theorem randomThenGreedyWeight_eq_zero_of_tail {N M K r : ℕ} (hKM : K ≤ M)
    (htail : N + K ≤ r + M) : randomThenGreedyWeight N M K r = 0 := by
  simp [randomThenGreedyWeight_def, randomThenGreedyCount_eq_zero_of_tail hKM htail]

/-- **Exact rank-step recurrence** for `1 ≤ K < M` and `r + 1 < N`. -/
theorem randomThenGreedyCount_succ_add {N M K r : ℕ} (hK : 1 ≤ K) (hKM : K < M)
    (hr : r + 1 < N) :
    randomThenGreedyCount N M K (r + 1) + r.choose (K - 1) * (N - 2 - r).choose (M - K - 1) =
      randomThenGreedyCount N M K r := by
  simp only [randomThenGreedyCount_def, hr, show r < N by omega, ↓reduceIte, min_eq_left hKM.le]
  let B := N - 2 - r; have hK1 : K = (K - 1) + 1 := by omega
  rw [show N - 1 - r = B + 1 by omega, show N - 1 - (r + 1) = B by omega]
  have h1 : (∑ j ∈ Finset.range K, (r + 1).choose j * B.choose (M - 1 - j)) = B.choose (M - 1) +
      ∑ j ∈ Finset.range (K - 1),
        (r.choose (j + 1) * B.choose (M - 2 - j) + r.choose j * B.choose (M - 2 - j)) := by
    conv_lhs => rw [hK1, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, add_comm]
    exact congrArg (B.choose (M - 1) + ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [Nat.choose_succ_succ r j, Nat.add_mul, show M - 1 - (j + 1) = M - 2 - j by omega,
        add_comm (r.choose j * _)])
  have ha : (∑ j ∈ Finset.range K, r.choose j * B.choose (M - 1 - j)) = B.choose (M - 1) +
      ∑ j ∈ Finset.range (K - 1), r.choose (j + 1) * B.choose (M - 2 - j) := by
    conv_lhs => rw [hK1, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, add_comm]
    exact congrArg (B.choose (M - 1) + ·)
      (Finset.sum_congr rfl fun j _ ↦ by rw [show M - 1 - (j + 1) = M - 2 - j by omega])
  have hb : (∑ j ∈ Finset.range K, r.choose j * B.choose (M - 1 - j)) = (∑ j ∈ Finset.range (K - 1),
      r.choose j * B.choose (M - 1 - j)) + r.choose (K - 1) * B.choose (M - K) := by
    conv_lhs => rw [hK1, Finset.sum_range_succ]; simp [show M - 1 - (K - 1) = M - K by omega]
  have h3 : (∑ j ∈ Finset.range (K - 1), r.choose j * B.choose (M - 2 - j)) +
      (∑ j ∈ Finset.range (K - 1), r.choose j * B.choose (M - 1 - j)) =
      ∑ j ∈ Finset.range (K - 1), r.choose j * (B + 1).choose (M - 1 - j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < K - 1 := Finset.mem_range.mp hj
    rw [← Nat.mul_add, show M - 1 - j = (M - 2 - j) + 1 by omega,
      Nat.choose_succ_succ' B (M - 2 - j), add_comm]
  have h4 : (∑ j ∈ Finset.range K, r.choose j * (B + 1).choose (M - 1 - j)) =
      (∑ j ∈ Finset.range (K - 1), r.choose j * (B + 1).choose (M - 1 - j)) +
        r.choose (K - 1) * (B + 1).choose (M - K) := by
    conv_lhs => rw [hK1, Finset.sum_range_succ]; simp [show M - 1 - (K - 1) = M - K by omega]
  have h5 : r.choose (K - 1) * B.choose (M - K) + r.choose (K - 1) * B.choose (M - K - 1) =
      r.choose (K - 1) * (B + 1).choose (M - K) := by
    rw [← Nat.mul_add, show M - K = (M - K - 1) + 1 by omega,
      Nat.choose_succ_succ' B (M - K - 1), add_comm]; simp
  rw [h1, Finset.sum_add_distrib, h4]; linarith

theorem randomThenGreedyCount_antitone_lt {N M K r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ < N) :
    randomThenGreedyCount N M K r₂ ≤ randomThenGreedyCount N M K r₁ := by
  have hstep : ∀ r, r + 1 < N →
      randomThenGreedyCount N M K (r + 1) ≤ randomThenGreedyCount N M K r := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rcases le_or_gt M K with hMK | hKM
      · rcases Nat.eq_zero_or_pos M with rfl | hM
        · simp
        · rw [randomThenGreedyCount_eq_choose_of_le hMK hM hr,
            randomThenGreedyCount_eq_choose_of_le hMK hM (by omega)]
      · exact Nat.le.intro (randomThenGreedyCount_succ_add hK hKM hr)
  have hdec : ∀ d, r₁ + d < N →
      randomThenGreedyCount N M K (r₁ + d) ≤ randomThenGreedyCount N M K r₁ := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih => intro hr; exact (hstep (r₁ + d) hr).trans (ih (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; exact hdec d hr₂

/-- Rank antitonicity of `randomThenGreedyWeight` on all of `ℕ`. -/
theorem randomThenGreedyWeight_antitone (N M K : ℕ) : Antitone (randomThenGreedyWeight N M K) := by
  intro r₁ r₂ h12; by_cases hr₂ : r₂ < N
  · rw [randomThenGreedyWeight_def, randomThenGreedyWeight_def]; split_ifs
    · exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (randomThenGreedyCount_antitone_lt h12 hr₂)) (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [randomThenGreedyWeight_of_not_lt hr₂]; exact randomThenGreedyWeight_nonneg N M K r₁

/-- Upper probability bound `randomThenGreedyWeight N M K r ≤ 1`. -/
theorem randomThenGreedyWeight_le_one (N M K r : ℕ) : randomThenGreedyWeight N M K r ≤ 1 := by
  rcases lt_or_ge r N with hrN | hNr
  · rcases le_or_gt M N with hMN | hNM
    · simp only [randomThenGreedyWeight_def, hMN, ↓reduceIte]
      rw [div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hMN))]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · have hle : randomThenGreedyCount N M K r ≤ randomThenGreedyCount N M M r := by
          simp only [randomThenGreedyCount_def, hrN, ↓reduceIte, min_self M]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_right K M))
        have hbound : (N - 1).choose (M - 1) ≤ N.choose M := by
          have h := Nat.add_one_mul_choose_eq (N - 1) (M - 1)
          rw [Nat.sub_add_cancel (Nat.lt_of_lt_of_le hM hMN), Nat.sub_add_cancel hM] at h
          nlinarith [Nat.choose_pos hMN]
        exact_mod_cast hle.trans ((randomThenGreedyCount_eq_choose_of_le le_rfl hM hrN) ▸ hbound)
    · simp [randomThenGreedyWeight_of_lt_sub hNM]
  · simp [randomThenGreedyWeight_of_not_lt (not_lt.mpr hNr)]

/-- **Exact normalization identity**:
`∑ r ∈ Finset.range N, randomThenGreedyCount N M K r = min K M * N.choose M`. -/
theorem sum_range_randomThenGreedyCount (N M K : ℕ) :
    ∑ r ∈ Finset.range N, randomThenGreedyCount N M K r = min K M * N.choose M := by
  have hcnt : ∑ r ∈ Finset.range N, randomThenGreedyCount N M K r =
      ∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (min K M),
        r.choose j * (N - 1 - r).choose (M - 1 - j) := Finset.sum_congr rfl fun r hr ↦ by
    simp only [randomThenGreedyCount_def, Finset.mem_range.mp hr, ↓reduceIte]
  rw [hcnt, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (min K M),
      ∑ r ∈ Finset.range N, r.choose j * (N - 1 - r).choose (M - 1 - j) = N.choose M := by
    intro j hj; have hjM : j < M := (Finset.mem_range.mp hj).trans_le (min_le_right K M)
    rcases lt_or_ge N M with hNM | hMN
    · rw [Nat.choose_eq_zero_of_lt hNM]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrN : r < N := Finset.mem_range.mp hr
      rcases lt_or_ge r j with hrj | hjr
      · simp [Nat.choose_eq_zero_of_lt hrj]
      · simp [Nat.choose_eq_zero_of_lt (by omega : N - 1 - r < M - 1 - j)]
    · have hconv := Nat.sum_antidiagonal_choose_add_mul_choose_add j (M - 1 - j) (N - M)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i₁ i₂ ↦ (j + i₁).choose j * ((M - 1 - j) + i₂).choose (M - 1 - j)),
        show j + (M - 1 - j) + 1 + (N - M) = N by omega,
        show j + (M - 1 - j) + 1 = M by omega] at hconv
      rw [← hconv, ← Finset.sum_subset (show Finset.Ico j (j + (N - M) + 1) ⊆ Finset.range N from
          fun r hr ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega)
        (fun r hr hnot ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico, not_and, not_lt] at hr hnot
          rcases lt_or_ge r j with hrj | hjr
          · simp [Nat.choose_eq_zero_of_lt hrj]
          · simp [Nat.choose_eq_zero_of_lt (by omega : N - 1 - r < M - 1 - j)]),
        Finset.sum_Ico_eq_sum_range, show j + (N - M) + 1 - j = N - M + 1 by omega]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hi' : i ≤ N - M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show N - 1 - (j + i) = M - 1 - j + (N - M - i) by omega]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Normalization identity for `randomThenGreedyWeight`**: for `M ≤ N`,
`∑ r ∈ Finset.range N, randomThenGreedyWeight N M K r = (min K M : ℝ)`. -/
theorem sum_range_randomThenGreedyWeight {N M K : ℕ} (hMN : M ≤ N) :
    ∑ r ∈ Finset.range N, randomThenGreedyWeight N M K r = (min K M : ℝ) := by
  have hrew : ∑ r ∈ Finset.range N, randomThenGreedyWeight N M K r =
      (∑ r ∈ Finset.range N, (randomThenGreedyCount N M K r : ℝ)) / (N.choose M : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [randomThenGreedyWeight_def, hMN, ↓reduceIte]
  rw [hrew, show (∑ r ∈ Finset.range N, (randomThenGreedyCount N M K r : ℝ)) =
      (min K M : ℝ) * (N.choose M : ℝ) from by exact_mod_cast sum_range_randomThenGreedyCount N M K,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (Nat.choose_pos hMN)).ne']

/-- **Combinatorial subset-rank bijection**. -/
theorem card_filter_powersetCard_rank_lt (N M K : ℕ) (r : Fin N) :
    ((Finset.univ : Finset (Fin N)).powersetCard M |>.filter
      fun U : Finset (Fin N) ↦ r ∈ U ∧ (U.filter (· < r)).card < K).card =
      randomThenGreedyCount N M K r.val := by
  classical
  let P := (Finset.range (min K M)).sigma fun j ↦
    (Finset.Iio r).powersetCard j ×ˢ (Finset.Ioi r).powersetCard (M - 1 - j)
  have hfilt_lt : ∀ {A B : Finset (Fin N)}, A ⊆ Finset.Iio r → B ⊆ Finset.Ioi r →
      (insert r (A ∪ B)).filter (· < r) = A := fun hA hB ↦ by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    exact ⟨by rintro ⟨rfl | hs | hs, h⟩ <;> [exact absurd h (lt_irrefl _); exact hs;
        exact absurd (h.trans (Finset.mem_Ioi.mp (hB hs))) (lt_irrefl _)],
      fun hs ↦ ⟨Or.inr (Or.inl hs), Finset.mem_Iio.mp (hA hs)⟩⟩
  have hfilt_gt : ∀ {A B : Finset (Fin N)}, A ⊆ Finset.Iio r → B ⊆ Finset.Ioi r →
      (insert r (A ∪ B)).filter (r < ·) = B := fun hA hB ↦ by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    exact ⟨by rintro ⟨rfl | hs | hs, h⟩ <;> [exact absurd h (lt_irrefl _);
        exact absurd ((Finset.mem_Iio.mp (hA hs)).trans h) (lt_irrefl _); exact hs],
      fun hs ↦ ⟨Or.inr (Or.inr hs), Finset.mem_Ioi.mp (hB hs)⟩⟩
  have hbij : ((Finset.univ : Finset (Fin N)).powersetCard M |>.filter
      fun U : Finset (Fin N) ↦ r ∈ U ∧ (U.filter (· < r)).card < K).card = P.card := by
    symm; refine Finset.card_bij (fun p _ ↦ insert r (p.2.1 ∪ p.2.2)) ?_ ?_ ?_
    · rintro ⟨j, A, B⟩ hp
      simp only [P, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard] at hp; rcases hp with ⟨hj, ⟨hA, hcA⟩, ⟨hB, hcB⟩⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦
        absurd ((Finset.mem_Iio.mp (hA hsA)).trans (Finset.mem_Ioi.mp (hB hsB))) (lt_irrefl _)
      have hrn : r ∉ A ∪ B := by simp only [Finset.mem_union, not_or]; exact
        ⟨fun h ↦ absurd (Finset.mem_Iio.mp (hA h)) (lt_irrefl _),
         fun h ↦ absurd (Finset.mem_Ioi.mp (hB h)) (lt_irrefl _)⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.mem_insert_self r _, ?_⟩
      · rw [Finset.card_insert_of_notMem hrn, Finset.card_union_of_disjoint hdisj, hcA, hcB]
        have := hj.trans_le (min_le_right K M); omega
      · rw [hfilt_lt hA hB, hcA]; exact hj.trans_le (min_le_left K M)
    · rintro ⟨j₁, A₁, B₁⟩ hp₁ ⟨j₂, A₂, B₂⟩ hp₂ heq
      simp only [P, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard] at hp₁ hp₂
      have heqA := congrArg (fun S : Finset (Fin N) ↦ S.filter (· < r)) heq
      have heqB := congrArg (fun S : Finset (Fin N) ↦ S.filter (r < ·)) heq
      dsimp only at heqA heqB
      rw [hfilt_lt hp₁.2.1.1 hp₁.2.2.1, hfilt_lt hp₂.2.1.1 hp₂.2.2.1] at heqA
      rw [hfilt_gt hp₁.2.1.1 hp₁.2.2.1, hfilt_gt hp₂.2.1.1 hp₂.2.2.1] at heqB
      exact Sigma.ext (by rw [← hp₁.2.1.2, heqA, hp₂.2.1.2]) (heq_of_eq (Prod.ext heqA heqB))
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
      rcases hU with ⟨hUM, hrU, hjK⟩; let A := U.filter (· < r); let B := U.filter (r < ·)
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦ by
        simp only [A, B, Finset.mem_filter] at hsA hsB
        exact absurd (hsA.2.trans hsB.2) (lt_irrefl _)
      have hU_eq : insert r (A ∪ B) = U := by
        ext s; simp only [Finset.mem_insert, Finset.mem_union, A, B, Finset.mem_filter]
        refine ⟨by rintro (rfl | ⟨hs, _⟩ | ⟨hs, _⟩) <;> first | exact hrU | exact hs, fun hs ↦ ?_⟩
        rcases lt_trichotomy s r with h | rfl | h
        · exact Or.inr (Or.inl ⟨hs, h⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hs, h⟩)
      have hcard_sum : U.card = 1 + (A.card + B.card) := by
        rw [show U.card = (A ∪ B).card + 1 by
          rw [← hU_eq, Finset.card_insert_of_notMem (by simp [A, B])],
          Finset.card_union_of_disjoint hdisj]; omega
      have hAM : A.card < M := by omega
      have hBm : B.card = M - 1 - A.card := by omega
      refine ⟨⟨A.card, (A, B)⟩, ?_, hU_eq⟩
      simp only [P, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard,
        A, B]
      exact ⟨lt_min hjK hAM, ⟨fun _ hs ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hs).2, trivial⟩,
        ⟨fun _ hs ↦ Finset.mem_Ioi.mpr (Finset.mem_filter.mp hs).2, hBm⟩⟩
  rw [hbij, Finset.card_sigma]
  simp only [randomThenGreedyCount_def, r.isLt, ↓reduceIte, Finset.card_product,
    Finset.card_powersetCard, Fin.card_Iio, Fin.card_Ioi]
end RandomThenGreedyWeights

/-! ### 4. Uniform Subsampling, Random-then-Greedy, and Block Selection Norms -/
section SubsetAndRandomizedNorms
section SubsetTopK
variable {ι : Type*}
/-- Coordinate restriction linear map from `EuclideanSpace ℝ ι` onto `EuclideanSpace ℝ U`. -/
def restrictEuclideanLM (U : Finset ι) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ U where
  toFun x := WithLp.toLp 2 (fun i : U ↦ x i.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem restrictEuclideanLM_apply (U : Finset ι) (x : EuclideanSpace ℝ ι)
    (i : U) : restrictEuclideanLM U x i = x i.1 := rfl

@[simp, grind =] theorem norm_sq_restrictEuclideanLM (U : Finset ι) (x : EuclideanSpace ℝ ι) :
    ‖restrictEuclideanLM U x‖ ^ 2 = ∑ i ∈ U, (x i) ^ 2 := by
  rw [euclideanSpace_norm_sq_eq]; exact Finset.sum_coe_sort U (fun i ↦ (x i) ^ 2)

/-- Squared top-`K` $L^2$ norm of `x` restricted to `U : Finset ι`. -/
def topKSqNormSqOn (U : Finset ι) (K : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  topKSqNormSq K (restrictEuclideanLM U x)

/-- Top-`K` $L^2$ norm of `x` restricted to `U : Finset ι`. -/
def topKNormOn (U : Finset ι) (K : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  topKNorm K (restrictEuclideanLM U x)

theorem topKSqNormSqOn_def (U : Finset ι) (K : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSqOn U K x = topKSqNormSq K (restrictEuclideanLM U x) := rfl

theorem topKNormOn_def (U : Finset ι) (K : ℕ) (x : EuclideanSpace ℝ ι) :
    topKNormOn U K x = topKNorm K (restrictEuclideanLM U x) := rfl

/-- `topKNormOn U K` packaged as a `Seminorm ℝ (EuclideanSpace ℝ ι)`. -/
def topKSeminormOn (U : Finset ι) (K : ℕ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  (topKSeminorm K).comp (restrictEuclideanLM U)

@[simp, grind =] theorem topKSeminormOn_apply (U : Finset ι) (K : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSeminormOn U K x = topKNormOn U K x := rfl

theorem topKSqNormSqOn_le_sum_sq (U : Finset ι) (K : ℕ) (x : EuclideanSpace ℝ ι) :
    topKSqNormSqOn U K x ≤ ∑ i ∈ U, (x i) ^ 2 := by
  rw [topKSqNormSqOn_def, ← norm_sq_restrictEuclideanLM U x]; exact topKSqNormSq_le_norm_sq K _

/-- Uniform lower bound for `topKSqNormSqOn U K x` when `U.card ≤ B` and `K ≤ B`. -/
theorem div_card_mul_sum_sq_le_topKSqNormSqOn {U : Finset ι} {K B : ℕ} (hUB : U.card ≤ B)
    (hKB : K ≤ B) (x : EuclideanSpace ℝ ι) :
    (K : ℝ) / B * ∑ i ∈ U, (x i) ^ 2 ≤ topKSqNormSqOn U K x := by
  rw [topKSqNormSqOn_def, ← norm_sq_restrictEuclideanLM U x]
  have hdiv := div_card_mul_norm_sq_le_topKSqNormSq K (restrictEuclideanLM U x)
  rw [Fintype.card_coe] at hdiv
  rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
  · rw [norm_sq_restrictEuclideanLM, Finset.card_eq_zero.mp hU0, Finset.sum_empty, mul_zero]
    exact topKSqNormSq_nonneg K _
  · exact (mul_le_mul_of_nonneg_right (min_div_le_div hUpos hUB hKB) (sq_nonneg _)).trans hdiv
end SubsetTopK
section SingleSpaceRules
variable {ι : Type*} [Fintype ι]
/-- **Universal uniform subset-averaging identity**. -/
theorem expect_powersetCard_sum {κ : Type*} [Fintype κ] {M : ℕ} (hM : M ≤ Fintype.card κ)
    (f : κ → ℝ) : 𝔼 U ∈ (Finset.univ : Finset κ).powersetCard M, ∑ i ∈ U, f i =
      (M : ℝ) / Fintype.card κ * ∑ i : κ, f i := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp [Finset.powersetCard_zero]
  · rw [Finset.expect_eq_sum_div_card, Finset.card_powersetCard, Finset.card_univ]
    have hswap : (∑ U ∈ (Finset.univ : Finset κ).powersetCard M, ∑ i ∈ U, f i) =
        ∑ i : κ, (((Finset.univ : Finset κ).powersetCard M |>.filter (i ∈ ·)).card : ℝ) *
          f i := by
      simp_rw [fun U : Finset κ ↦ show ∑ i ∈ U, f i = ∑ i : κ, if i ∈ U then f i else 0 by
        simp [Finset.sum_ite_mem]]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite]
    have hcnt : ∀ i : κ, ((Finset.univ : Finset κ).powersetCard M |>.filter (i ∈ ·)).card =
        (Fintype.card κ - 1).choose (M - 1) := fun i ↦ by
      rw [show ((Finset.univ : Finset κ).powersetCard M |>.filter (i ∈ ·)) =
        ((Finset.univ : Finset κ).powersetCard M |>.filter ({i} ⊆ ·)) from by ext U; simp,
        Finset.card_filter_powersetCard_subset {i} Finset.univ M (by simp) (by simpa)]; simp
    simp_rw [hswap, hcnt, ← Finset.mul_sum]
    rw [mul_div_right_comm, choose_pred_div_choose hMpos hM]

/-- Rule 2: expected squared coordinate norm under uniform random-$K$ sampling. -/
def randomUniformNormSq (K : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  𝔼 U ∈ (Finset.univ : Finset ι).powersetCard K, ∑ i ∈ U, (x i) ^ 2

/-- Rule 2: uniform random-$K$ selection norm `√(randomUniformNormSq K x)`. -/
def randomUniformNorm (K : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := Real.sqrt (randomUniformNormSq K x)

theorem randomUniformNormSq_def (K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomUniformNormSq K x =
      𝔼 U ∈ (Finset.univ : Finset ι).powersetCard K, ∑ i ∈ U, (x i) ^ 2 := rfl

theorem randomUniformNorm_def (K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomUniformNorm K x = Real.sqrt (randomUniformNormSq K x) := rfl

/-- Rule 2 expectation identity: `randomUniformNormSq K x = (K / Fintype.card ι) * ‖x‖ ^ 2`. -/
theorem randomUniformNormSq_eq {K : ℕ} (hK : K ≤ Fintype.card ι) (x : EuclideanSpace ℝ ι) :
    randomUniformNormSq K x = (K : ℝ) / Fintype.card ι * ‖x‖ ^ 2 := by
  rw [randomUniformNormSq_def, expect_powersetCard_sum hK, euclideanSpace_norm_sq_eq]

/-- Rule 2 packaged as a `Seminorm ℝ (EuclideanSpace ℝ ι)`. -/
def randomUniformSeminorm (K : ℕ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  l2ExpectSeminorm ((Finset.univ : Finset ι).powersetCard K)
    (fun U ↦ (topKSeminorm U.card).comp (restrictEuclideanLM U))

@[simp, grind =] theorem randomUniformSeminorm_apply (K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomUniformSeminorm K x = randomUniformNorm K x := by
  rw [randomUniformSeminorm, l2ExpectSeminorm_apply, randomUniformNorm, randomUniformNormSq]
  have hterm : ∀ U : Finset ι,
      ((topKSeminorm U.card).comp (restrictEuclideanLM U) x) ^ 2 = ∑ i ∈ U, (x i) ^ 2 := fun U ↦ by
    simp only [Seminorm.coe_comp, Function.comp_apply, topKSeminorm_apply, topKNorm_sq]
    rw [topKSqNormSq_of_card_le (Fintype.card_coe U).le, norm_sq_restrictEuclideanLM]
  simp only [hterm]

/-- Rule 4: squared random-`M`-then-greedy-`K` selection norm. -/
def randomThenGreedyNormSq (M K : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  𝔼 U ∈ (Finset.univ : Finset ι).powersetCard M, topKSqNormSqOn U K x

/-- Rule 4: random-`M`-then-greedy-`K` selection norm `√(randomThenGreedyNormSq M K x)`. -/
def randomThenGreedyNorm (M K : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (randomThenGreedyNormSq M K x)

theorem randomThenGreedyNormSq_def (M K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomThenGreedyNormSq M K x =
      𝔼 U ∈ (Finset.univ : Finset ι).powersetCard M, topKSqNormSqOn U K x := rfl

theorem randomThenGreedyNorm_def (M K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomThenGreedyNorm M K x = Real.sqrt (randomThenGreedyNormSq M K x) := rfl

/-- **Exact ordered-weighted representation of random-then-greedy (Rule 4)**. -/
theorem randomThenGreedyNormSq_eq_orderedWeightedNormSq (M K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomThenGreedyNormSq M K x =
      orderedWeightedNormSq (randomThenGreedyWeight (Fintype.card ι) M K) x := by
  classical
  let N := Fintype.card ι
  rcases lt_or_ge N M with hNM | hMN
  · rw [randomThenGreedyNormSq_def,
      Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; exact hNM),
      Finset.expect_empty, orderedWeightedNormSq_def]
    exact (Finset.sum_eq_zero fun r _ ↦ by rw [randomThenGreedyWeight_of_lt_sub hNM, zero_mul]).symm
  · let e := Fintype.equivFin ι
    let orderEquiv : Fin N ≃ ι := (Tuple.sortDesc (fun j ↦ |x (e.symm j)|)).trans e.symm
    have horder_abs : ∀ r : Fin N, |x (orderEquiv r)| = sortedAbs x r := fun r ↦ by
      simp only [orderEquiv, Equiv.trans_apply, sortedAbs_def]
      rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    have hU_eq : ∀ U ∈ (Finset.univ : Finset ι).powersetCard M,
        topKSqNormSqOn U K x = ∑ r ∈ U.map orderEquiv.symm.toEmbedding,
          if ((U.map orderEquiv.symm.toEmbedding).filter (· < r)).card < K
            then (sortedAbs x r) ^ 2 else 0 := fun U _ ↦ by
      let T : Finset (Fin N) := U.map orderEquiv.symm.toEmbedding
      have hcard_eq : T.card = Fintype.card U := by rw [Finset.card_map, Fintype.card_coe]
      let inc : Fin T.card ≃o T := T.orderIsoOfFin rfl
      let eU : U ≃ Fin (Fintype.card U) :=
        { toFun := fun u ↦ Fin.cast hcard_eq
            (inc.symm ⟨orderEquiv.symm u.1, Finset.mem_map_of_mem _ u.2⟩)
          invFun := fun m ↦ ⟨orderEquiv (inc (Fin.cast hcard_eq.symm m)).1, by
            have hm := (inc (Fin.cast hcard_eq.symm m)).2
            simp only [T, Finset.mem_map, Equiv.toEmbedding_apply] at hm
            rcases hm with ⟨i, hi, hi_eq⟩; simpa [← hi_eq] using hi⟩
          left_inv := fun _ ↦ by ext; simp
          right_inv := fun _ ↦ by ext; simp }
      let v : Fin (Fintype.card U) → ℝ := fun m ↦ sortedAbs x (inc (Fin.cast hcard_eq.symm m)).1
      have hv_anti : Antitone v := fun _ _ hm ↦
        sortedAbs_antitone x (inc.monotone (Fin.le_def.mpr (Fin.le_def.mp hm)))
      have hsortedU : sortedAbs (restrictEuclideanLM U x) = v := by
        rw [sortedAbs_eq_decSort_of_equiv eU, show (fun m ↦ |restrictEuclideanLM U x (eU.symm m)|)
          = v from funext fun m ↦ horder_abs _, TauCeti.decSort_eq_self_of_antitone hv_anti]
      rw [topKSqNormSqOn_def, topKSqNormSq_def, hsortedU, TauCeti.prefixSum_def, Finset.sum_filter,
        Fintype.sum_equiv (Fin.castOrderIso hcard_eq.symm).toEquiv _
          (fun m : Fin T.card ↦ if (m : ℕ) < K then (sortedAbs x (inc m).1) ^ 2 else 0)
          (fun m ↦ by simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, v]),
        ← Finset.sum_coe_sort T]
      refine Fintype.sum_equiv inc.toEquiv _ _ fun m ↦ ?_
      rw [show (inc.toEquiv m).1 = (inc m).1 from rfl, show (T.filter (· < (inc m).1)).card =
        (m : ℕ) from by
        rw [show T.filter (· < (inc m).1) = (Finset.univ.filter fun a : Fin T.card ↦ a < m).map
              ⟨fun a ↦ (inc a).1, fun _ _ h ↦ inc.injective (Subtype.ext h)⟩ from by
          ext r; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hrT, hrlt⟩ ↦ ⟨inc.symm ⟨r, hrT⟩, inc.lt_iff_lt.mp (by
              simpa using Subtype.mk_lt_mk.mpr hrlt),
              congrArg Subtype.val (inc.apply_symm_apply ⟨r, hrT⟩)⟩,
            fun ⟨a, ham, h⟩ ↦ h ▸ ⟨(inc a).2, inc.lt_iff_lt.mpr ham⟩⟩,
          Finset.card_map]; exact filter_lt_card_eq_nat m.isLt.le]
    have hpow_bij : (∑ U ∈ (Finset.univ : Finset ι).powersetCard M, topKSqNormSqOn U K x) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard M,
          ∑ r ∈ T, if (T.filter (· < r)).card < K then (sortedAbs x r) ^ 2 else 0 := by
      rw [show (Finset.univ : Finset (Fin N)).powersetCard M =
          ((Finset.univ : Finset ι).powersetCard M).map
            (Finset.mapEmbedding orderEquiv.symm.toEmbedding).toEmbedding from by
          rw [← Finset.powersetCard_map]; congr 1; ext r; simp,
        Finset.sum_map]; exact Finset.sum_congr rfl fun U hU ↦ hU_eq U hU
    rw [randomThenGreedyNormSq_def, Finset.expect_eq_sum_div_card, Finset.card_powersetCard,
      Finset.card_univ, hpow_bij, show (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard M,
        ∑ r ∈ T, if (T.filter (· < r)).card < K then (sortedAbs x r) ^ 2 else 0) =
        ∑ r : Fin N, (randomThenGreedyCount N M K r.val : ℝ) * (sortedAbs x r) ^ 2 from by
      simp_rw [fun T : Finset (Fin N) ↦ show (∑ r ∈ T, if (T.filter (· < r)).card < K
          then (sortedAbs x r) ^ 2 else 0) = ∑ r : Fin N, if r ∈ T ∧ (T.filter (· < r)).card < K
          then (sortedAbs x r) ^ 2 else 0 by
        rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [← card_filter_powersetCard_rank_lt N M K r], orderedWeightedNormSq_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [N] at hMN ⊢; simp only [randomThenGreedyWeight_def, hMN, ↓reduceIte]; ring

/-- Rule 4 packaged as a `Seminorm ℝ (EuclideanSpace ℝ ι)`. -/
def randomThenGreedySeminorm (M K : ℕ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  orderedWeightedSeminorm (randomThenGreedyWeight (Fintype.card ι) M K)
    ((randomThenGreedyWeight_antitone (Fintype.card ι) M K).antitoneOn _)
    (fun _ _ ↦ randomThenGreedyWeight_nonneg _ _ _ _)

@[simp, grind =] theorem randomThenGreedySeminorm_apply (M K : ℕ) (x : EuclideanSpace ℝ ι) :
    randomThenGreedySeminorm M K x = randomThenGreedyNorm M K x := by
  rw [randomThenGreedySeminorm, orderedWeightedSeminorm_apply, orderedWeightedNorm_def,
    ← randomThenGreedyNormSq_eq_orderedWeightedNormSq, randomThenGreedyNorm_def]

/-- **Norm equivalence for random-then-greedy (Rule 4)**. -/
theorem randomThenGreedyNormSq_equiv {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    (hMN : M ≤ Fintype.card ι) (x : EuclideanSpace ℝ ι) :
    (K : ℝ) / Fintype.card ι * ‖x‖ ^ 2 ≤ randomThenGreedyNormSq M K x ∧
      randomThenGreedyNormSq M K x ≤ (M : ℝ) / Fintype.card ι * ‖x‖ ^ 2 := by
  have hN : 0 < Fintype.card ι := hK.trans (hKM.trans hMN)
  rw [randomThenGreedyNormSq_eq_orderedWeightedNormSq]
  refine ⟨?_, ?_⟩
  · have hlow := sum_div_card_mul_norm_sq_le_orderedWeightedNormSq
      ((randomThenGreedyWeight_antitone (Fintype.card ι) M K).antitoneOn _) x
    rwa [sum_range_randomThenGreedyWeight hMN, ← Nat.cast_min, min_eq_left hKM] at hlow
  · have htop := orderedWeightedNormSq_le_top_mul_norm_sq
      ((randomThenGreedyWeight_antitone (Fintype.card ι) M K).antitoneOn _) hN x
    rwa [randomThenGreedyWeight_eq_div_of_lt hK hN (hK.trans hKM) hMN] at htop

/-- Definiteness of `randomThenGreedyNorm M K` under `1 ≤ K`, `1 ≤ M`, and `M ≤ Fintype.card ι`. -/
theorem randomThenGreedyNorm_eq_zero_iff {M K : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hMN : M ≤ Fintype.card ι) (x : EuclideanSpace ℝ ι) :
    randomThenGreedyNorm M K x = 0 ↔ x = 0 := by
  rw [randomThenGreedyNorm_def, randomThenGreedyNormSq_eq_orderedWeightedNormSq,
    ← orderedWeightedNorm_def]
  exact orderedWeightedNorm_eq_zero_iff (fun _ _ ↦ randomThenGreedyWeight_nonneg _ _ _ _)
    (fun hN ↦ by
      rw [randomThenGreedyWeight_eq_div_of_lt hK hN hM hMN]
      exact div_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hN)) x
end SingleSpaceRules

/-! ### Block Selection Rules on `PiLp 2` and Disjoint Partitions (Rules 1, 3, 5) -/
private lemma scaled_block_equiv {G P B C : ℕ} {a b : ℝ} (hlow : (P : ℝ) / B * a ≤ b)
    (hup : b ≤ a) :
    ((G : ℝ) * P) / (C * B) * a ≤ (G : ℝ) / C * b ∧ (G : ℝ) / C * b ≤ (G : ℝ) / C * a := by
  have hGc : (0 : ℝ) ≤ (G : ℝ) / C := by positivity
  refine ⟨?_, mul_le_mul_of_nonneg_left hup hGc⟩
  have heq : (G : ℝ) / C * ((P : ℝ) / B * a) = ((G : ℝ) * P) / (C * B) * a := by ring
  exact heq ▸ mul_le_mul_of_nonneg_left hlow hGc
section BlockRules
/-- Coordinate projection linear map onto block `g` in `PiLp 2`. -/
def blockProjLM {γ : Type*} {β : γ → Type*} (g : γ) :
    PiLp 2 (fun h : γ ↦ EuclideanSpace ℝ (β h)) →ₗ[ℝ] EuclideanSpace ℝ (β g) where
  toFun x := x g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem blockProjLM_apply {γ : Type*} {β : γ → Type*} (g : γ)
    (x : PiLp 2 (fun h : γ ↦ EuclideanSpace ℝ (β h))) : blockProjLM g x = x g := rfl
variable {γ : Type*} [Fintype γ] {β : γ → Type*} [∀ g, Fintype (β g)]
/-- Rule 1: squared blockwise greedy top-`P` norm on `PiLp 2`. -/
def blockGreedyNormSq (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : ℝ :=
  ∑ g : γ, topKSqNormSq P (x g)

/-- Rule 1: blockwise greedy top-`P` norm `√(blockGreedyNormSq P x)`. -/
def blockGreedyNorm (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : ℝ :=
  Real.sqrt (blockGreedyNormSq P x)

theorem blockGreedyNormSq_def (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockGreedyNormSq P x = ∑ g : γ, topKSqNormSq P (x g) := rfl

theorem blockGreedyNorm_def (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockGreedyNorm P x = Real.sqrt (blockGreedyNormSq P x) := rfl

/-- Rule 1 packaged as a `Seminorm` on `PiLp 2`. -/
def blockGreedySeminorm (P : ℕ) : Seminorm ℝ (PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :=
  l2SumSeminorm Finset.univ (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun g ↦ (topKSeminorm P).comp (blockProjLM g))

@[simp, grind =] theorem blockGreedySeminorm_apply (P : ℕ)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockGreedySeminorm P x = blockGreedyNorm P x := by
  simp [blockGreedySeminorm, blockGreedyNorm_def, blockGreedyNormSq_def]

/-- **Norm equivalence for Rule 1 (blockwise greedy)**. -/
theorem blockGreedyNormSq_equiv {P B : ℕ} (hcard : ∀ g : γ, Fintype.card (β g) ≤ B) (hPB : P ≤ B)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    (P : ℝ) / B * ‖x‖ ^ 2 ≤ blockGreedyNormSq P x ∧ blockGreedyNormSq P x ≤ ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, blockGreedyNormSq_def, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun g _ ↦ ?_,
    Finset.sum_le_sum fun g _ ↦ topKSqNormSq_le_norm_sq P (x g)⟩
  rcases Nat.eq_zero_or_pos (Fintype.card (β g)) with hg0 | hgpos
  · have hxg : x g = 0 := by ext i; exact ((Fintype.card_eq_zero_iff.mp hg0).false i).elim
    simp [hxg]
  · exact (mul_le_mul_of_nonneg_right (min_div_le_div hgpos (hcard g) hPB) (sq_nonneg _)).trans
      (div_card_mul_norm_sq_le_topKSqNormSq P (x g))

/-- Rule 3: squared blockwise uniform random-`P` norm on `PiLp 2`. -/
def blockRandomNormSq (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : ℝ :=
  ∑ g : γ, randomUniformNormSq P (x g)

/-- Rule 3: blockwise uniform random-`P` norm `√(blockRandomNormSq P x)`. -/
def blockRandomNorm (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : ℝ :=
  Real.sqrt (blockRandomNormSq P x)

theorem blockRandomNormSq_def (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockRandomNormSq P x = ∑ g : γ, randomUniformNormSq P (x g) := rfl

theorem blockRandomNorm_def (P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockRandomNorm P x = Real.sqrt (blockRandomNormSq P x) := rfl

/-- Rule 3 packaged as a `Seminorm` on `PiLp 2`. -/
def blockRandomSeminorm (P : ℕ) : Seminorm ℝ (PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :=
  l2SumSeminorm Finset.univ (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun g ↦ (randomUniformSeminorm P).comp (blockProjLM g))

@[simp, grind =] theorem blockRandomSeminorm_apply (P : ℕ)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockRandomSeminorm P x = blockRandomNorm P x := by
  rw [blockRandomSeminorm, l2SumSeminorm_apply, blockRandomNorm_def, blockRandomNormSq_def]
  simp only [one_mul, Seminorm.coe_comp, Function.comp_apply, randomUniformSeminorm_apply,
    blockProjLM_apply, randomUniformNorm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt
    (Finset.expect_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rule 3 blockwise identity for uniform block size `B` and `P ≤ B`: `(P / B) * ‖x‖ ^ 2`. -/
theorem blockRandomNormSq_eq {P B : ℕ} (hcard : ∀ g : γ, Fintype.card (β g) = B) (hPB : P ≤ B)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    blockRandomNormSq P x = (P : ℝ) / B * ‖x‖ ^ 2 := by
  rw [blockRandomNormSq_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [randomUniformNormSq_eq (hcard g ▸ hPB), hcard g]

/-- Rule 5: squared random-`G`-blocks-then-greedy-`P` norm on `PiLp 2`. -/
def randomBlocksGreedyNormSq (G P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : ℝ :=
  𝔼 Bset ∈ (Finset.univ : Finset γ).powersetCard G, ∑ g ∈ Bset, topKSqNormSq P (x g)

/-- Rule 5: random-`G`-blocks-then-greedy-`P` norm `√(randomBlocksGreedyNormSq G P x)`. -/
def randomBlocksGreedyNorm (G P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : ℝ :=
  Real.sqrt (randomBlocksGreedyNormSq G P x)

theorem randomBlocksGreedyNormSq_def (G P : ℕ)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) : randomBlocksGreedyNormSq G P x =
    𝔼 Bset ∈ (Finset.univ : Finset γ).powersetCard G, ∑ g ∈ Bset, topKSqNormSq P (x g) := rfl

theorem randomBlocksGreedyNorm_def (G P : ℕ) (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    randomBlocksGreedyNorm G P x = Real.sqrt (randomBlocksGreedyNormSq G P x) := rfl

/-- For `G ≤ Fintype.card γ`, `randomBlocksGreedyNormSq G P` scales `blockGreedyNormSq P`. -/
theorem randomBlocksGreedyNormSq_eq {G P : ℕ} (hG : G ≤ Fintype.card γ)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    randomBlocksGreedyNormSq G P x = (G : ℝ) / Fintype.card γ * blockGreedyNormSq P x := by
  rw [randomBlocksGreedyNormSq_def, expect_powersetCard_sum hG, blockGreedyNormSq_def]

/-- Rule 5 packaged as a `Seminorm` on `PiLp 2`. -/
def randomBlocksGreedySeminorm (G P : ℕ) :
    Seminorm ℝ (PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :=
  l2ExpectSeminorm ((Finset.univ : Finset γ).powersetCard G)
    (fun Bset ↦ l2SumSeminorm Bset (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun g ↦ (topKSeminorm P).comp (blockProjLM g)))

@[simp, grind =] theorem randomBlocksGreedySeminorm_apply (G P : ℕ)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    randomBlocksGreedySeminorm G P x = randomBlocksGreedyNorm G P x := by
  rw [randomBlocksGreedySeminorm, l2ExpectSeminorm_apply, randomBlocksGreedyNorm_def,
    randomBlocksGreedyNormSq_def]
  congr 1; refine Finset.expect_congr rfl fun Bset _ ↦ ?_
  rw [l2SumSeminorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp

/-- **Norm equivalence for Rule 5 (random blocks then greedy)** on `PiLp 2`. -/
theorem randomBlocksGreedyNormSq_equiv {G P B : ℕ} (hG : G ≤ Fintype.card γ)
    (hcard : ∀ g : γ, Fintype.card (β g) ≤ B) (hPB : P ≤ B)
    (x : PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (β g))) :
    ((G : ℝ) * P) / (Fintype.card γ * B) * ‖x‖ ^ 2 ≤ randomBlocksGreedyNormSq G P x ∧
      randomBlocksGreedyNormSq G P x ≤ (G : ℝ) / Fintype.card γ * ‖x‖ ^ 2 := by
  rw [randomBlocksGreedyNormSq_eq hG]
  exact scaled_block_equiv (blockGreedyNormSq_equiv hcard hPB x).1
    (blockGreedyNormSq_equiv hcard hPB x).2
end BlockRules
section PartitionRules
variable {ι γ : Type*} [Fintype γ]
/-- Squared block-greedy norm on `EuclideanSpace ℝ ι` across `S : γ → Finset ι`. -/
def partitionGreedyNormSq (S : γ → Finset ι) (P : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ g : γ, topKSqNormSqOn (S g) P x

/-- Block-greedy norm on `EuclideanSpace ℝ ι` across `S : γ → Finset ι`. -/
def partitionGreedyNorm (S : γ → Finset ι) (P : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (partitionGreedyNormSq S P x)

theorem partitionGreedyNormSq_def (S : γ → Finset ι) (P : ℕ) (x : EuclideanSpace ℝ ι) :
    partitionGreedyNormSq S P x = ∑ g : γ, topKSqNormSqOn (S g) P x := rfl

theorem partitionGreedyNorm_def (S : γ → Finset ι) (P : ℕ) (x : EuclideanSpace ℝ ι) :
    partitionGreedyNorm S P x = Real.sqrt (partitionGreedyNormSq S P x) := rfl

/-- Block-greedy seminorm on `EuclideanSpace ℝ ι` across `S : γ → Finset ι`. -/
def partitionGreedySeminorm (S : γ → Finset ι) (P : ℕ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  l2SumSeminorm Finset.univ (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun g ↦ topKSeminormOn (S g) P)

@[simp, grind =] theorem partitionGreedySeminorm_apply (S : γ → Finset ι) (P : ℕ)
    (x : EuclideanSpace ℝ ι) : partitionGreedySeminorm S P x = partitionGreedyNorm S P x := by
  simp [partitionGreedySeminorm, partitionGreedyNorm_def, partitionGreedyNormSq_def,
    topKNormOn_def, topKSqNormSqOn_def]

/-- Norm equivalence for `partitionGreedyNormSq` on a pairwise disjoint cover `S`. -/
theorem partitionGreedyNormSq_equiv [Fintype ι] [DecidableEq ι] {S : γ → Finset ι}
    (hdisj : Pairwise (fun g₁ g₂ ↦ Disjoint (S g₁) (S g₂)))
    (hcov : Finset.univ.biUnion S = Finset.univ) {P B : ℕ}
    (hcard : ∀ g : γ, (S g).card ≤ B) (hPB : P ≤ B) (x : EuclideanSpace ℝ ι) :
    (P : ℝ) / B * ‖x‖ ^ 2 ≤ partitionGreedyNormSq S P x ∧
      partitionGreedyNormSq S P x ≤ ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = ∑ g : γ, ∑ i ∈ S g, (x i) ^ 2 := by
    rw [euclideanSpace_norm_sq_eq, ← hcov, Finset.sum_biUnion (fun _ _ _ _ h ↦ hdisj h)]
  rw [hnorm, partitionGreedyNormSq_def, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun g _ ↦ div_card_mul_sum_sq_le_topKSqNormSqOn (hcard g) hPB x,
    Finset.sum_le_sum fun g _ ↦ topKSqNormSqOn_le_sum_sq (S g) P x⟩

/-- Squared random-`G`-blocks-then-greedy-`P` norm on `EuclideanSpace ℝ ι` across `S`. -/
def partitionRandomBlocksGreedyNormSq (S : γ → Finset ι) (G P : ℕ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  𝔼 Bset ∈ (Finset.univ : Finset γ).powersetCard G, ∑ g ∈ Bset, topKSqNormSqOn (S g) P x

/-- Random-`G`-blocks-then-greedy-`P` norm on `EuclideanSpace ℝ ι` across `S`. -/
def partitionRandomBlocksGreedyNorm (S : γ → Finset ι) (G P : ℕ)
    (x : EuclideanSpace ℝ ι) : ℝ := Real.sqrt (partitionRandomBlocksGreedyNormSq S G P x)

theorem partitionRandomBlocksGreedyNormSq_def (S : γ → Finset ι) (G P : ℕ)
    (x : EuclideanSpace ℝ ι) : partitionRandomBlocksGreedyNormSq S G P x =
    𝔼 Bset ∈ (Finset.univ : Finset γ).powersetCard G, ∑ g ∈ Bset, topKSqNormSqOn (S g) P x := rfl

theorem partitionRandomBlocksGreedyNorm_def (S : γ → Finset ι) (G P : ℕ)
    (x : EuclideanSpace ℝ ι) : partitionRandomBlocksGreedyNorm S G P x =
    Real.sqrt (partitionRandomBlocksGreedyNormSq S G P x) := rfl

/-- Random-`G`-blocks-then-greedy-`P` seminorm on `EuclideanSpace ℝ ι` across `S`. -/
def partitionRandomBlocksGreedySeminorm (S : γ → Finset ι) (G P : ℕ) :
    Seminorm ℝ (EuclideanSpace ℝ ι) :=
  l2ExpectSeminorm ((Finset.univ : Finset γ).powersetCard G)
    (fun Bset ↦ l2SumSeminorm Bset (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun g ↦ topKSeminormOn (S g) P))

@[simp, grind =] theorem partitionRandomBlocksGreedySeminorm_apply (S : γ → Finset ι)
    (G P : ℕ) (x : EuclideanSpace ℝ ι) :
    partitionRandomBlocksGreedySeminorm S G P x = partitionRandomBlocksGreedyNorm S G P x := by
  rw [partitionRandomBlocksGreedySeminorm, l2ExpectSeminorm_apply,
    partitionRandomBlocksGreedyNorm_def, partitionRandomBlocksGreedyNormSq_def]
  congr 1; refine Finset.expect_congr rfl fun Bset _ ↦ ?_
  rw [l2SumSeminorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [topKNormOn_def, topKSqNormSqOn_def]

/-- For `G ≤ Fintype.card γ`, `partitionRandomBlocksGreedyNormSq S G P x` equals
`(G : ℝ) / Fintype.card γ * partitionGreedyNormSq S P x`. -/
theorem partitionRandomBlocksGreedyNormSq_eq (S : γ → Finset ι) {G P : ℕ}
    (hG : G ≤ Fintype.card γ) (x : EuclideanSpace ℝ ι) :
    partitionRandomBlocksGreedyNormSq S G P x =
      (G : ℝ) / Fintype.card γ * partitionGreedyNormSq S P x := by
  rw [partitionRandomBlocksGreedyNormSq_def, expect_powersetCard_sum hG, partitionGreedyNormSq_def]

/-- Norm equivalence for `partitionRandomBlocksGreedyNormSq` on a pairwise disjoint cover `S`. -/
theorem partitionRandomBlocksGreedyNormSq_equiv [Fintype ι] [DecidableEq ι] {S : γ → Finset ι}
    (hdisj : Pairwise (fun g₁ g₂ ↦ Disjoint (S g₁) (S g₂)))
    (hcov : Finset.univ.biUnion S = Finset.univ) {G P B : ℕ}
    (hG : G ≤ Fintype.card γ) (hcard : ∀ g : γ, (S g).card ≤ B) (hPB : P ≤ B)
    (x : EuclideanSpace ℝ ι) :
    ((G : ℝ) * P) / (Fintype.card γ * B) * ‖x‖ ^ 2 ≤
        partitionRandomBlocksGreedyNormSq S G P x ∧
      partitionRandomBlocksGreedyNormSq S G P x ≤ (G : ℝ) / Fintype.card γ * ‖x‖ ^ 2 := by
  rw [partitionRandomBlocksGreedyNormSq_eq S hG]
  exact scaled_block_equiv (partitionGreedyNormSq_equiv hdisj hcov hcard hPB x).1
    (partitionGreedyNormSq_equiv hdisj hcov hcard hPB x).2
end PartitionRules
end SubsetAndRandomizedNorms


/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/
section Witnesses
private lemma orderedWeightedNormSq_fin_of_antitone {N : ℕ} (w : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hanti : Antitone (fun j : Fin N ↦ |x j|)) :
    orderedWeightedNormSq w x = ∑ j : Fin N, w j.val * (x j) ^ 2 := by
  rw [orderedWeightedNormSq_def]
  refine Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin N)).toEquiv _ _ fun j ↦ ?_
  rw [sortedAbs_fin_apply, TauCeti.decSort_eq_self_of_antitone hanti]; simp

/-- Explicit evaluation of `randomThenGreedyWeight 3 2 1` across ranks `0, 1, 2`. -/
theorem randomThenGreedyWeight_fin3_2_1 :
    randomThenGreedyWeight 3 2 1 0 = 2 / 3 ∧
      randomThenGreedyWeight 3 2 1 1 = 1 / 3 ∧ randomThenGreedyWeight 3 2 1 2 = 0 := by
  simp [randomThenGreedyWeight_def, randomThenGreedyCount_def]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `M = 2, K = 1`. -/
theorem randomThenGreedyNormSq_fin3_witness :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 0];
    ‖x‖ ^ 2 = 5 ∧ randomThenGreedyNormSq 2 1 x = 3 ∧
      (1 : ℝ) / 3 * ‖x‖ ^ 2 < randomThenGreedyNormSq 2 1 x ∧
      randomThenGreedyNormSq 2 1 x < (2 : ℝ) / 3 * ‖x‖ ^ 2 := by
  intro x
  have hnorm : ‖x‖ ^ 2 = 5 := by rw [euclideanSpace_norm_sq_eq, Fin.sum_univ_three]; norm_num [x]
  have hrtg : randomThenGreedyNormSq 2 1 x = 3 := by
    rw [randomThenGreedyNormSq_eq_orderedWeightedNormSq, orderedWeightedNormSq_fin_of_antitone _ x
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]), Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fintype.card_fin,
      randomThenGreedyWeight_fin3_2_1.1, randomThenGreedyWeight_fin3_2_1.2.1,
      randomThenGreedyWeight_fin3_2_1.2.2]; norm_num [x]
  exact ⟨hnorm, hrtg, by linarith, by linarith⟩
end Witnesses
end Optimization

end
