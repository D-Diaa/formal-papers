module

public import PaperLib.InformationTheory.FeedbackCoding.NoisySearch

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration

/-!
# Burnashev--Zigangirov Posterior Core and Fixed-Length Noisy Interval Search

This module formalizes the shared Burnashev--Zigangirov (BZ) Bayesian posterior and median core
together with the fixed-length BZ adaptive noisy interval search algorithm:

1. **Shared BZ posterior/median core**: uniform prior `bzUniformPrior`, canonical median
   `bzMedian` (`bzMedian_sum_lt_le`, `bzMedian_sum_le_gt`, `bzMedian_pos`), signed bias
   functionals (`bzLeftTau`, `bzTau₁`, `bzTau₂`), single-step and iterated BZ updates
   (`bzPosteriorUpdate`, `bzPosterior`), and canonical MAP decoder `bzArgmax`.
2. **Fixed-length BZ noisy interval search**: mismatch parameter `bzFixedAlpha`, randomized
   split probability `bzFixedSplitProb`, deterministic/randomized protocols
   `fixedBZDetNoisySearchCode` and `fixedBZNoisySearchCode`, exact stopping time and expected
   query count `m`, one-step odds-ratio drift and exponential error probability bounds
   `fixedBZNoisySearchCode_condErrorProb_le` / `fixedBZNoisySearchCode_avgErrorProb_le`, and a
   concrete nontrivial witness `fixedBZNoisySearchTwo_witness` (`n = 2`, `p = p' = 1 / 8`, `m = 2`).

## Main declarations

* `InformationTheory.bzUniformPrior`, `InformationTheory.bzUniformPrior_apply`,
  `InformationTheory.bzUniformPrior_sum_eq_one`, `InformationTheory.bzUniformPrior_pos`.
* `InformationTheory.bzMedian`, `InformationTheory.bzMedian_sum_lt_le`,
  `InformationTheory.bzMedian_sum_le_gt`, `InformationTheory.bzMedian_pos`,
  `InformationTheory.bzMedian_sum_le_pos`.
* `InformationTheory.bzLeftTau`, `InformationTheory.bzTau₁`, `InformationTheory.bzTau₂`,
  `InformationTheory.bzLeftTau_mem_Icc`, `InformationTheory.bzTau₁_nonneg`,
  `InformationTheory.bzTau₁_le_one`, `InformationTheory.bzTau₂_pos`,
  `InformationTheory.bzTau₂_le_one`, `InformationTheory.bzTau₁_add_bzTau₂`.
* `InformationTheory.bzPosteriorUpdate`, `InformationTheory.bzPosteriorUpdate_denom_pos`,
  `InformationTheory.bzPosteriorUpdate_pos`, `InformationTheory.bzPosteriorUpdate_sum_eq_one`,
  `InformationTheory.one_sub_bzPosteriorUpdate_eq`.
* `InformationTheory.bzPosterior`, `InformationTheory.bzPosterior_zero`,
  `InformationTheory.bzPosterior_succ`, `InformationTheory.bzPosterior_pos`,
  `InformationTheory.bzPosterior_sum_eq_one`, `InformationTheory.bzPosterior_history_prefix`.
* `InformationTheory.bzArgmax`, `InformationTheory.le_bzArgmax`,
  `InformationTheory.bzArgmax_ne_implies_le_half`.
* `InformationTheory.bzFixedAlpha`, `InformationTheory.bzFixedAlpha_pos`,
  `InformationTheory.bzFixedAlpha_lt_half`, `InformationTheory.one_sub_bzFixedAlpha_div`,
  `InformationTheory.bzFixedAlpha_div_one_sub`.
* `InformationTheory.bzFixedSplitProb`, `InformationTheory.bzFixedSplitProb_nonneg`,
  `InformationTheory.bzFixedSplitProb_le_one`, `InformationTheory.one_sub_bzFixedSplitProb`.
* `InformationTheory.fixedBZDetNoisySearchCode`, `InformationTheory.fixedBZNoisySearchCode`,
  `InformationTheory.fixedBZDetNoisySearchCode_stoppingTime`,
  `InformationTheory.fixedBZDetNoisySearchCode_estimate`,
  `InformationTheory.fixedBZNoisySearchCode_isFixedLength`,
  `InformationTheory.fixedBZNoisySearchCode_isFiniteCondExpectedQueries`,
  `InformationTheory.fixedBZNoisySearchCode_condExpectedQueries`,
  `InformationTheory.fixedBZNoisySearchCode_isFiniteExpectedQueries`,
  `InformationTheory.fixedBZNoisySearchCode_expectedQueries`,
  `InformationTheory.fixedBZNoisySearchCode_condErrorProb_le`,
  `InformationTheory.fixedBZNoisySearchCode_avgErrorProb_le`,
  `InformationTheory.fixedBZNoisySearchTwo_witness`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Shared Burnashev--Zigangirov Posterior and Median Core -/

section BZCore

/-- Uniform initial prior `fun _ ↦ (n : ℝ)⁻¹` over `n` sub-intervals `Fin n`. -/
noncomputable def bzUniformPrior (n : ℕ) : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹

/-- Evaluation of `bzUniformPrior n` at any index `i : Fin n`. -/
@[simp] theorem bzUniformPrior_apply (n : ℕ) (i : Fin n) :
    bzUniformPrior n i = (n : ℝ)⁻¹ := rfl

/-- Total mass of `bzUniformPrior n` equals `1`. -/
theorem bzUniformPrior_sum_eq_one (n : ℕ) [NeZero n] :
    ∑ i : Fin n, bzUniformPrior n i = 1 := by
  simp only [bzUniformPrior_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))

/-- Strict positivity of every entry of `bzUniformPrior n`. -/
theorem bzUniformPrior_pos (n : ℕ) [NeZero n] (i : Fin n) : 0 < bzUniformPrior n i := by
  rw [bzUniformPrior_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))

/-- Canonical posterior median `j₀ : Fin n`: the smallest index with cumulative mass strictly
greater than `1 / 2`, falling back to `n - 1` when no such index exists. -/
noncomputable def bzMedian {n : ℕ} [NeZero n] (q : Fin n → ℝ) : Fin n := by
  classical
  exact if h : ∃ j : Fin n, (1 / 2 : ℝ) < ∑ i : Fin n with i ≤ j, q i then
    (Finset.univ.filter (fun j : Fin n ↦ (1 / 2 : ℝ) < ∑ i : Fin n with i ≤ j, q i)).min'
      (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  else ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩

private lemma exists_sum_le_gt_half {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_sum : ∑ i : Fin n, q i = 1) :
    ∃ j : Fin n, (1 / 2 : ℝ) < ∑ i : Fin n with i ≤ j, q i := by
  refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩, ?_⟩
  rw [show Finset.univ.filter (fun i : Fin n ↦
        i ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩) = Finset.univ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.le_sub_one_of_lt i.2, hq_sum]
  norm_num

/-- Cumulative mass strictly to the left of `bzMedian q` is at most `1 / 2`. -/
theorem bzMedian_sum_lt_le {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    ∑ i : Fin n with i < bzMedian q, q i ≤ 1 / 2 := by
  classical
  by_cases h0 : (bzMedian q).val = 0
  · rw [show Finset.univ.filter (fun i : Fin n ↦ i < bzMedian q) = ∅ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]; exact Fin.le_def.mpr (by omega), Finset.sum_empty]
    norm_num
  · have hj_pos : 0 < (bzMedian q).val := Nat.pos_of_ne_zero h0
    let jPrev : Fin n := ⟨(bzMedian q).val - 1, by omega⟩
    have hjPrev_lt : jPrev < bzMedian q := Fin.lt_def.mpr (by dsimp [jPrev]; omega)
    rw [show Finset.univ.filter (fun i : Fin n ↦ i < bzMedian q) =
        Finset.univ.filter (fun i : Fin n ↦ i ≤ jPrev) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_def, Fin.le_def]; dsimp [jPrev]; omega]
    by_cases hex : ∃ j : Fin n, (1 / 2 : ℝ) < ∑ i : Fin n with i ≤ j, q i
    · by_contra hgt; rw [not_le] at hgt
      have hmin : bzMedian q ≤ jPrev := by
        rw [bzMedian]; simp only [hex, ↓reduceDIte]
        exact Finset.min'_le _ jPrev (Finset.mem_filter.mpr ⟨Finset.mem_univ jPrev, hgt⟩)
      exact (not_le_of_gt hjPrev_lt) hmin
    · push Not at hex; exact hex jPrev

/-- Cumulative mass up to and including `bzMedian q` is strictly greater than `1 / 2`. -/
theorem bzMedian_sum_le_gt {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q i = 1) :
    1 / 2 < ∑ i : Fin n with i ≤ bzMedian q, q i := by
  classical
  have hex := exists_sum_le_gt_half hq_sum
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun j : Fin n ↦ (1 / 2 : ℝ) < ∑ i : Fin n with i ≤ j, q i))
    (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  rw [show bzMedian q =
      (Finset.univ.filter (fun j : Fin n ↦ (1 / 2 : ℝ) < ∑ i : Fin n with i ≤ j, q i)).min'
        (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) by
    rw [bzMedian]; simp only [hex, ↓reduceDIte]]
  exact (Finset.mem_filter.mp hmem).2

private lemma sum_le_eq_add_sum_lt {n : ℕ} (q : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n with i ≤ j, q i) = q j + ∑ i : Fin n with i < j, q i := by
  rw [show Finset.univ.filter (fun i : Fin n ↦ i ≤ j) =
      insert j (Finset.univ.filter (fun i : Fin n ↦ i < j)) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_eq_or_lt], Finset.sum_insert (by simp)]

/-- The posterior mass `q (bzMedian q)` at the median index is strictly positive. -/
theorem bzMedian_pos {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q i = 1) :
    0 < q (bzMedian q) := by
  have hgt := bzMedian_sum_le_gt hq_sum; rw [sum_le_eq_add_sum_lt] at hgt
  linarith [bzMedian_sum_lt_le q]

/-- Cumulative mass up to `bzMedian q` is strictly positive. -/
theorem bzMedian_sum_le_pos {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q i = 1) :
    0 < ∑ i : Fin n with i ≤ bzMedian q, q i :=
  lt_trans (by norm_num) (bzMedian_sum_le_gt hq_sum)

/-- Cumulative mass up to any `j ≥ bzMedian q` is strictly positive when `q ≥ 0`. -/
theorem bzMedian_sum_le_pos_of_le {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1) {j : Fin n}
    (hj : bzMedian q ≤ j) : 0 < ∑ i : Fin n with i ≤ j, q i :=
  lt_of_lt_of_le (bzMedian_sum_le_pos hq_sum) <| Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, le_trans (Finset.mem_filter.mp hi).2 hj⟩) (fun i _ _ ↦ hq_nonneg i)

/-- Signed cumulative-mass bias `2 * ∑_{i < j} q i - 1` at query endpoint `j : Fin (n + 1)`. -/
noncomputable def bzLeftTau {n : ℕ} (q : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  2 * (∑ i : Fin n with i.val < j.val, q i) - 1

/-- Definitional unfolding of `bzLeftTau`. -/
lemma bzLeftTau_def {n : ℕ} (q : Fin n → ℝ) (j : Fin (n + 1)) :
    bzLeftTau q j = 2 * (∑ i : Fin n with i.val < j.val, q i) - 1 := rfl

/-- Right-tail signed bias `-bzLeftTau q (bzMedian q).castSucc = 2 * ∑_{i ≥ j₀} q i - 1`. -/
noncomputable def bzTau₁ {n : ℕ} [NeZero n] (q : Fin n → ℝ) : ℝ :=
  -bzLeftTau q (bzMedian q).castSucc

/-- Left-prefix signed bias `bzLeftTau q (bzMedian q).succ = 2 * ∑_{i ≤ j₀} q i - 1`. -/
noncomputable def bzTau₂ {n : ℕ} [NeZero n] (q : Fin n → ℝ) : ℝ :=
  bzLeftTau q (bzMedian q).succ

/-- Definitional unfolding of `bzTau₁`. -/
lemma bzTau₁_def {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    bzTau₁ q = -bzLeftTau q (bzMedian q).castSucc := rfl

/-- Definitional unfolding of `bzTau₂`. -/
lemma bzTau₂_def {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    bzTau₂ q = bzLeftTau q (bzMedian q).succ := rfl

private lemma sum_lt_castSucc_eq {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    (∑ i : Fin n with i.val < (bzMedian q).castSucc.val, q i) =
      ∑ i : Fin n with i < bzMedian q, q i := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]; rw [Fin.lt_def]

/-- `bzLeftTau q j` lies in `[-1, 1]` whenever `q` is a probability distribution. -/
theorem bzLeftTau_mem_Icc {n : ℕ} {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_sum : ∑ i : Fin n, q i = 1) (j : Fin (n + 1)) :
    bzLeftTau q j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnn : 0 ≤ ∑ i : Fin n with i.val < j.val, q i := Finset.sum_nonneg fun i _ ↦ hq_nonneg i
  have hle : ∑ i : Fin n with i.val < j.val, q i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ hq_nonneg i).trans_eq hq_sum
  rw [bzLeftTau_def, Set.mem_Icc]; constructor <;> linarith

/-- Explicit sum formula for `bzTau₁ q` when `∑ i, q i = 1`. -/
theorem bzTau₁_eq {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q i = 1) :
    bzTau₁ q = 2 * (∑ i : Fin n with bzMedian q ≤ i, q i) - 1 := by
  have hpart : (∑ i : Fin n with i < bzMedian q, q i) +
      (∑ i : Fin n with bzMedian q ≤ i, q i) = 1 := by
    simpa [not_lt, hq_sum] using Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ i < bzMedian q) q
  rw [bzTau₁_def, bzLeftTau_def, sum_lt_castSucc_eq]; linarith

/-- Explicit sum formula for `bzTau₂ q`. -/
theorem bzTau₂_eq {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    bzTau₂ q = 2 * (∑ i : Fin n with i ≤ bzMedian q, q i) - 1 := by
  rw [bzTau₂_def, bzLeftTau_def]
  rw [show (∑ i : Fin n with i.val < (bzMedian q).succ.val, q i) =
      ∑ i : Fin n with i ≤ bzMedian q, q i by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    rw [Fin.le_def]; omega]

/-- `0 ≤ bzTau₁ q` unconditionally. -/
theorem bzTau₁_nonneg {n : ℕ} [NeZero n] (q : Fin n → ℝ) : 0 ≤ bzTau₁ q := by
  rw [bzTau₁_def, bzLeftTau_def, sum_lt_castSucc_eq]; linarith [bzMedian_sum_lt_le q]

/-- `bzTau₁ q ≤ 1` when `q` is nonnegative. -/
theorem bzTau₁_le_one {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i) :
    bzTau₁ q ≤ 1 := by
  have hnn : 0 ≤ ∑ i : Fin n with i.val < (bzMedian q).castSucc.val, q i :=
    Finset.sum_nonneg fun i _ ↦ hq_nonneg i
  rw [bzTau₁_def, bzLeftTau_def]; linarith

/-- `0 < bzTau₂ q` when `∑ i, q i = 1`. -/
theorem bzTau₂_pos {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q i = 1) :
    0 < bzTau₂ q := by rw [bzTau₂_eq]; linarith [bzMedian_sum_le_gt hq_sum]

/-- `bzTau₂ q ≤ 1` when `q` is a probability distribution. -/
theorem bzTau₂_le_one {n : ℕ} [NeZero n] {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_sum : ∑ i : Fin n, q i = 1) : bzTau₂ q ≤ 1 := by
  rw [bzTau₂_def]; exact (bzLeftTau_mem_Icc hq_nonneg hq_sum (bzMedian q).succ).2

/-- Exact identity `bzTau₁ q + bzTau₂ q = 2 * q (bzMedian q)`. -/
theorem bzTau₁_add_bzTau₂ {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    bzTau₁ q + bzTau₂ q = 2 * q (bzMedian q) := by
  rw [bzTau₁_def, bzLeftTau_def, sum_lt_castSucc_eq, bzTau₂_eq, sum_le_eq_add_sum_lt]; ring

/-- Single-step Burnashev--Zigangirov Bayesian posterior update with parameter `α`, prior `q`,
query endpoint `j : Fin (n + 1)`, and received bit `y : Bool`. -/
noncomputable def bzPosteriorUpdate {n : ℕ} (α : ℝ) (q : Fin n → ℝ) (j : Fin (n + 1)) (y : Bool)
    (i : Fin n) : ℝ :=
  let τ := bzLeftTau q j
  let denom := 1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * τ
  let factor := if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α
  factor * q i / denom

/-- Definitional unfolding of `bzPosteriorUpdate`. -/
lemma bzPosteriorUpdate_def {n : ℕ} (α : ℝ) (q : Fin n → ℝ) (j : Fin (n + 1)) (y : Bool)
    (i : Fin n) :
    bzPosteriorUpdate α q j y i =
      (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i /
        (1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j) := rfl

/-- Bounds `2 * α ≤ denom ≤ 2 * (1 - α)` for the normalization denominator of
`bzPosteriorUpdate`. -/
theorem bzPosteriorUpdate_denom_mem_Icc {n : ℕ} {α : ℝ} {q : Fin n → ℝ}
    (hα₁ : α ≤ 1 / 2) (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) :
    1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j ∈
      Set.Icc (2 * α) (2 * (1 - α)) := by
  obtain ⟨hτ_ge, hτ_le⟩ := bzLeftTau_mem_Icc hq_nonneg hq_sum j
  have h12 : 0 ≤ 1 - 2 * α := by linarith
  rw [Set.mem_Icc]; cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; constructor <;> nlinarith
  · simp only [↓reduceIte]; constructor <;> nlinarith

/-- Strict positivity of the normalization denominator of `bzPosteriorUpdate` for
`0 < α ≤ 1 / 2`. -/
theorem bzPosteriorUpdate_denom_pos {n : ℕ} {α : ℝ} {q : Fin n → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) :
    0 < 1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j :=
  lt_of_lt_of_le (by linarith) (bzPosteriorUpdate_denom_mem_Icc hα₁ hq_nonneg hq_sum j y).1

/-- Strict positivity of every entry of `bzPosteriorUpdate` when `0 < α < 1 / 2` and `q > 0`. -/
theorem bzPosteriorUpdate_pos {n : ℕ} {α : ℝ} {q : Fin n → ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) (i : Fin n) : 0 < bzPosteriorUpdate α q j y i := by
  rw [bzPosteriorUpdate_def]
  have hdenom := bzPosteriorUpdate_denom_pos hα₀ hα₁.le (fun k ↦ (hq_pos k).le) hq_sum j y
  have hfac : 0 < if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α := by
    split_ifs <;> linarith
  exact div_pos (mul_pos hfac (hq_pos i)) hdenom

private lemma bzPosteriorUpdate_denom_eq_sum {n : ℕ} (α : ℝ) {q : Fin n → ℝ}
    (hq_sum : ∑ i : Fin n, q i = 1) (j : Fin (n + 1)) (y : Bool) :
    1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j =
      ∑ i : Fin n, (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i := by
  have hpart :
      (∑ i : Fin n with i.val < j.val, q i) + (∑ i : Fin n with j.val ≤ i.val, q i) = 1 := by
    simpa [not_lt, hq_sum] using Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ i.val < j.val) q
  have hR : (∑ i : Fin n with j.val ≤ i.val, q i) = 1 - ∑ i : Fin n with i.val < j.val, q i := by
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ i.val < j.val)
    (fun i ↦ (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i)
  have hsum_split :
      (∑ i : Fin n, (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i) =
      (if y == false then 2 * (1 - α) else 2 * α) * (∑ i : Fin n with i.val < j.val, q i) +
      (if y == true then 2 * (1 - α) else 2 * α) * (∑ i : Fin n with j.val ≤ i.val, q i) := by
    rw [← hsplit, Finset.mul_sum, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [decide_eq_false (not_le_of_gt (Finset.mem_filter.mp hi).2)]
    · refine Finset.sum_congr ?_ fun i hi ↦ ?_
      · ext i; simp [not_lt]
      · rw [decide_eq_true (by simpa [not_lt] using (Finset.mem_filter.mp hi).2)]
  rw [hsum_split, hR, bzLeftTau_def]; cases y <;> simp <;> ring

/-- Probability normalization: the updated posterior `bzPosteriorUpdate α q j y` sums to `1`. -/
theorem bzPosteriorUpdate_sum_eq_one {n : ℕ} {α : ℝ} {q : Fin n → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) : ∑ i : Fin n, bzPosteriorUpdate α q j y i = 1 := by
  simp_rw [bzPosteriorUpdate_def, ← Finset.sum_div]
  rw [← bzPosteriorUpdate_denom_eq_sum α hq_sum j y]
  exact div_self (bzPosteriorUpdate_denom_pos hα₀ hα₁ hq_nonneg hq_sum j y).ne'

/-- Closed-form expression for `1 - bzPosteriorUpdate α q j y l`. -/
theorem one_sub_bzPosteriorUpdate_eq {n : ℕ} {α : ℝ} {q : Fin n → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) (l : Fin n) :
    1 - bzPosteriorUpdate α q j y l =
      (1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j -
        (if y == decide (j.val ≤ l.val) then 2 * (1 - α) else 2 * α) * q l) /
      (1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j) := by
  rw [bzPosteriorUpdate_def,
    one_sub_div (bzPosteriorUpdate_denom_pos hα₀ hα₁ hq_nonneg hq_sum j y).ne']

private lemma one_sub_bzPosteriorUpdate_eq_sum {n : ℕ} {α : ℝ} {q : Fin n → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) (l : Fin n) :
    1 - bzPosteriorUpdate α q j y l =
      (∑ i : Fin n with i ≠ l,
        (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i) /
      (1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * α) * bzLeftTau q j) := by
  rw [one_sub_bzPosteriorUpdate_eq hα₀ hα₁ hq_nonneg hq_sum j y l,
    bzPosteriorUpdate_denom_eq_sum α hq_sum j y]
  congr 1
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i)
    (Finset.mem_univ l)
  rw [show ∑ i ∈ Finset.univ.erase l,
      (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i =
      ∑ i : Fin n with i ≠ l,
        (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp [ne_comm]] at h
  linarith

/-- Iterated Burnashev--Zigangirov Bayesian posterior after `k` query-response pairs
`h : Fin k → Fin (n + 1) × Bool`, starting from `bzUniformPrior n`. -/
noncomputable def bzPosterior {n : ℕ} [NeZero n] (α : ℝ) :
    (k : ℕ) → (Fin k → Fin (n + 1) × Bool) → (Fin n → ℝ)
  | 0, _ => bzUniformPrior n
  | k + 1, h =>
    bzPosteriorUpdate α (bzPosterior α k (Fin.init h)) (h (Fin.last k)).1 (h (Fin.last k)).2

/-- Base case of `bzPosterior` at step `0`. -/
@[simp] theorem bzPosterior_zero {n : ℕ} [NeZero n] (α : ℝ) (h : Fin 0 → Fin (n + 1) × Bool) :
    bzPosterior α 0 h = bzUniformPrior n := rfl

/-- Step recursion of `bzPosterior` at step `k + 1`. -/
@[simp] theorem bzPosterior_succ {n : ℕ} [NeZero n] (α : ℝ) (k : ℕ)
    (h : Fin (k + 1) → Fin (n + 1) × Bool) :
    bzPosterior α (k + 1) h =
      bzPosteriorUpdate α (bzPosterior α k (Fin.init h))
        (h (Fin.last k)).1 (h (Fin.last k)).2 := rfl

private lemma bzPosterior_pos_and_sum_eq_one {n : ℕ} [NeZero n] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    ∀ (k : ℕ) (h : Fin k → Fin (n + 1) × Bool),
      (∀ i : Fin n, 0 < bzPosterior α k h i) ∧ ∑ i : Fin n, bzPosterior α k h i = 1 := by
  intro k; induction k with
  | zero => intro _; exact ⟨bzUniformPrior_pos n, bzUniformPrior_sum_eq_one n⟩
  | succ k ih =>
    intro h; obtain ⟨hpos, hsum⟩ := ih (Fin.init h); rw [bzPosterior_succ]
    exact ⟨fun i ↦ bzPosteriorUpdate_pos hα₀ hα₁ hpos hsum _ _ i,
      bzPosteriorUpdate_sum_eq_one hα₀ hα₁.le (fun i ↦ (hpos i).le) hsum _ _⟩

/-- Strict positivity of every entry of `bzPosterior α k h` for `0 < α < 1 / 2`. -/
theorem bzPosterior_pos {n : ℕ} [NeZero n] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) (i : Fin n) : 0 < bzPosterior α k h i :=
  (bzPosterior_pos_and_sum_eq_one hα₀ hα₁ k h).1 i

/-- Total mass of `bzPosterior α k h` equals `1` for `0 < α < 1 / 2`. -/
theorem bzPosterior_sum_eq_one {n : ℕ} [NeZero n] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) : ∑ i : Fin n, bzPosterior α k h i = 1 :=
  (bzPosterior_pos_and_sum_eq_one hα₀ hα₁ k h).2

private lemma detNoisySearchCode_history_castLE {n : ℕ} (S : DetNoisySearchCode n)
    (l : Fin n) (z : ℕ → Bool) {k m : ℕ} (hkm : k ≤ m) :
    (fun i : Fin k ↦ S.history l z m ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩) = S.history l z k := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkm; funext i; exact Fin.elim0 i
  | succ m ih =>
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hkm)
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt; funext i
      rw [show (⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm'⟩ from rfl,
        DetNoisySearchCode.history_succ, Fin.snoc_castSucc]
      exact congrFun (ih hkm') i
    · rfl

/-- Truncating a deterministic search history `S.history l z m` (`k ≤ m`) recovers the `k`-step
posterior `bzPosterior α k (S.history l z k)`. -/
theorem bzPosterior_history_prefix {n : ℕ} [NeZero n] (α : ℝ)
    (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) {k m : ℕ} (hkm : k ≤ m) :
    bzPosterior α k (fun i : Fin k ↦ S.history l z m ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩) =
      bzPosterior α k (S.history l z k) := by rw [detNoisySearchCode_history_castLE S l z hkm]

/-- Restricting an arbitrary length-`m` history `h` (`k < m`) advances `bzPosterior` by one
`bzPosteriorUpdate` step at index `k`. -/
theorem bzPosterior_truncate_succ {n : ℕ} [NeZero n] (α : ℝ) {k m : ℕ} (hk : k < m)
    (h : Fin m → Fin (n + 1) × Bool) :
    bzPosterior α (k + 1) (fun i : Fin (k + 1) ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) =
      bzPosteriorUpdate α
        (bzPosterior α k (fun i : Fin k ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 hk.le⟩))
        (h ⟨k, hk⟩).1 (h ⟨k, hk⟩).2 := rfl

/-- Canonical MAP estimate: the least index in `Fin n` attaining the maximum of `q`. -/
noncomputable def bzArgmax {n : ℕ} [NeZero n] (q : Fin n → ℝ) : Fin n := by
  classical
  exact (Finset.univ.filter (fun i : Fin n ↦
    q i = Finset.univ.sup' Finset.univ_nonempty q)).min' (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin n)))
        Finset.univ_nonempty q
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)

private lemma bzArgmax_eq_sup' {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    q (bzArgmax q) = Finset.univ.sup' Finset.univ_nonempty q := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin n)))
      Finset.univ_nonempty q
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩))).2

/-- Every entry `q l` is bounded above by `q (bzArgmax q)`. -/
theorem le_bzArgmax {n : ℕ} [NeZero n] (q : Fin n → ℝ) (l : Fin n) : q l ≤ q (bzArgmax q) := by
  rw [bzArgmax_eq_sup' q]; exact Finset.le_sup' q (Finset.mem_univ l)

/-- If `bzArgmax q ≠ l` for a probability distribution `q`, then `q l ≤ 1 / 2`. -/
theorem bzArgmax_ne_implies_le_half {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1) {l : Fin n}
    (hne : bzArgmax q ≠ l) : q l ≤ 1 / 2 := by
  have hsum2 : q (bzArgmax q) + q l ≤ ∑ i : Fin n, q i :=
    (Finset.sum_pair hne).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hq_nonneg i)
  linarith [le_bzArgmax q l]

end BZCore

/-! ### Fixed-Length Burnashev--Zigangirov Search Code -/

section FixedLengthBZ

/-- Fixed-length BZ mismatch parameter `√p' / (√p' + √(1 - p'))`. -/
noncomputable def bzFixedAlpha (p' : ℝ) : ℝ :=
  Real.sqrt p' / (Real.sqrt p' + Real.sqrt (1 - p'))

/-- Definitional unfolding of `bzFixedAlpha`. -/
lemma bzFixedAlpha_def (p' : ℝ) :
    bzFixedAlpha p' = Real.sqrt p' / (Real.sqrt p' + Real.sqrt (1 - p')) := rfl

/-- Strict positivity of `bzFixedAlpha p'` for `0 < p'`. -/
theorem bzFixedAlpha_pos {p' : ℝ} (hp'₀ : 0 < p') : 0 < bzFixedAlpha p' :=
  div_pos (Real.sqrt_pos.mpr hp'₀)
    (by linarith [Real.sqrt_pos.mpr hp'₀, Real.sqrt_nonneg (1 - p')])

/-- `bzFixedAlpha p' < 1 / 2` for `0 ≤ p' < 1 / 2`. -/
theorem bzFixedAlpha_lt_half {p' : ℝ} (hp'₀ : 0 ≤ p') (hp'₁ : p' < 1 / 2) :
    bzFixedAlpha p' < 1 / 2 := by
  rw [bzFixedAlpha_def]
  have hlt := Real.sqrt_lt_sqrt hp'₀ (by linarith : p' < 1 - p')
  rw [div_lt_div_iff₀ (by linarith [Real.sqrt_nonneg p']) (by norm_num)]; linarith

private lemma one_sub_bzFixedAlpha {p' : ℝ} (hp'₀ : 0 < p') :
    1 - bzFixedAlpha p' = Real.sqrt (1 - p') / (Real.sqrt p' + Real.sqrt (1 - p')) := by
  rw [bzFixedAlpha_def]
  have hden : Real.sqrt p' + Real.sqrt (1 - p') ≠ 0 := by
    linarith [Real.sqrt_pos.mpr hp'₀, Real.sqrt_nonneg (1 - p')]
  field_simp [hden]; ring

/-- Odds ratio `(1 - α) / α = √((1 - p') / p')` for `α = bzFixedAlpha p'`. -/
theorem one_sub_bzFixedAlpha_div {p' : ℝ} (hp'₀ : 0 < p') (hp'₁ : p' ≤ 1) :
    (1 - bzFixedAlpha p') / bzFixedAlpha p' = Real.sqrt ((1 - p') / p') := by
  rw [one_sub_bzFixedAlpha hp'₀, bzFixedAlpha_def, div_div_div_cancel_right₀
    (by linarith [Real.sqrt_pos.mpr hp'₀, Real.sqrt_nonneg (1 - p')]), Real.sqrt_div (by linarith)]

/-- Inverse odds ratio `α / (1 - α) = √(p' / (1 - p'))` for `α = bzFixedAlpha p'`. -/
theorem bzFixedAlpha_div_one_sub {p' : ℝ} (hp'₀ : 0 < p') :
    bzFixedAlpha p' / (1 - bzFixedAlpha p') = Real.sqrt (p' / (1 - p')) := by
  rw [one_sub_bzFixedAlpha hp'₀, bzFixedAlpha_def, div_div_div_cancel_right₀
    (by linarith [Real.sqrt_pos.mpr hp'₀, Real.sqrt_nonneg (1 - p')]), Real.sqrt_div hp'₀.le]

/-- Randomized query-splitting probability `bzTau₂ q / (2 * q (bzMedian q))` between
`(bzMedian q).castSucc` and `(bzMedian q).succ`. -/
noncomputable def bzFixedSplitProb {n : ℕ} [NeZero n] (q : Fin n → ℝ) : ℝ :=
  bzTau₂ q / (2 * q (bzMedian q))

/-- Definitional unfolding of `bzFixedSplitProb`. -/
lemma bzFixedSplitProb_def {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    bzFixedSplitProb q = bzTau₂ q / (2 * q (bzMedian q)) := rfl

/-- Nonnegativity of `bzFixedSplitProb q` when `∑ i, q i = 1`. -/
theorem bzFixedSplitProb_nonneg {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_sum : ∑ i : Fin n, q i = 1) : 0 ≤ bzFixedSplitProb q :=
  div_nonneg (bzTau₂_pos hq_sum).le (by linarith [bzMedian_pos hq_sum])

/-- Upper bound `bzFixedSplitProb q ≤ 1` when `∑ i, q i = 1`. -/
theorem bzFixedSplitProb_le_one {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_sum : ∑ i : Fin n, q i = 1) : bzFixedSplitProb q ≤ 1 := by
  rw [bzFixedSplitProb_def, div_le_one (by linarith [bzMedian_pos hq_sum])]
  linarith [bzTau₁_nonneg q, bzTau₁_add_bzTau₂ q]

/-- Complementary splitting probability `1 - bzFixedSplitProb q = bzTau₁ q / (2 * q (bzMedian q))`.
-/
theorem one_sub_bzFixedSplitProb {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_sum : ∑ i : Fin n, q i = 1) :
    1 - bzFixedSplitProb q = bzTau₁ q / (2 * q (bzMedian q)) := by
  rw [bzFixedSplitProb_def, one_sub_div (by linarith [bzMedian_pos hq_sum])]
  congr 1; linarith [bzTau₁_add_bzTau₂ q]

/-- Deterministic Burnashev--Zigangirov fixed-length `m`-query search code driven by random seed
sequence `ω₀ : ℕ → unitInterval`. -/
noncomputable def fixedBZDetNoisySearchCode (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ)
    (ω₀ : ℕ → unitInterval) : DetNoisySearchCode n where
  step k h :=
    if hk : k < m then
      let q := bzPosterior (bzFixedAlpha p') k h
      let j₀ := bzMedian q
      Sum.inr (if (ω₀ k : ℝ) < bzFixedSplitProb q then j₀.castSucc else j₀.succ)
    else
      let hPrefix : Fin m → Fin (n + 1) × Bool :=
        fun i ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_not_gt hk)⟩
      Sum.inl (bzArgmax (bzPosterior (bzFixedAlpha p') m hPrefix))

/-- Randomized fixed-length `m`-query Burnashev--Zigangirov search code over `Fin n` using
i.i.d. uniform random seeds `unitSeedMeasure` on `ℕ → unitInterval`. -/
noncomputable def fixedBZNoisySearchCode (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ) :
    NoisySearchCode n where
  Ω₀ := ℕ → unitInterval
  μ₀ := unitSeedMeasure
  search := fixedBZDetNoisySearchCode n p' m
  measurable_step k h := by
    by_cases hk : k < m
    · rw [show (fun ω₀ : ℕ → unitInterval ↦ (fixedBZDetNoisySearchCode n p' m ω₀).step k h) =
          fun ω₀ ↦
            if (ω₀ k : ℝ) < bzFixedSplitProb (bzPosterior (bzFixedAlpha p') k h) then
              Sum.inr (bzMedian (bzPosterior (bzFixedAlpha p') k h)).castSucc
            else Sum.inr (bzMedian (bzPosterior (bzFixedAlpha p') k h)).succ by
        funext ω₀; simp only [fixedBZDetNoisySearchCode, hk, ↓reduceDIte]; split_ifs <;> rfl]
      exact Measurable.ite (measurableSet_lt
        (measurable_subtype_coe.comp (measurable_pi_apply k)) measurable_const)
        measurable_const measurable_const
    · rw [show (fun ω₀ : ℕ → unitInterval ↦ (fixedBZDetNoisySearchCode n p' m ω₀).step k h) =
          fun _ ↦ Sum.inl (bzArgmax (bzPosterior (bzFixedAlpha p') m
            (fun i ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_not_gt hk)⟩))) by
        funext ω₀; simp only [fixedBZDetNoisySearchCode, hk, ↓reduceDIte]]
      exact measurable_const

private lemma det_decisionAt_zero {n : ℕ} (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) :
    S.decisionAt l z 0 = (S.step 0 ![]).elim some (fun _ ↦ none) := rfl

private lemma det_decisionAt_succ {n : ℕ} (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool)
    (k : ℕ) : S.decisionAt l z (k + 1) = match S.decisionAt l z k with
      | some d => some d
      | none => (S.step (k + 1) (S.history l z (k + 1))).elim some (fun _ ↦ none) := rfl

private lemma det_estimate_eq {n : ℕ} [NeZero n] (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) : S.estimate l z = (S.decisionAt l z (S.stoppingTime l z).toNat).getD 0 := rfl

private lemma fixedBZDetNoisySearchCode_decisionAt_lt {n : ℕ} [NeZero n] (p' : ℝ) (m : ℕ)
    (ω₀ : ℕ → unitInterval) (l : Fin n) (z : ℕ → Bool) :
    ∀ {k : ℕ}, k < m → (fixedBZDetNoisySearchCode n p' m ω₀).decisionAt l z k = none := by
  intro k hk; induction k with
  | zero => rw [det_decisionAt_zero]; simp [fixedBZDetNoisySearchCode, hk]
  | succ k ih =>
    rw [det_decisionAt_succ, ih (Nat.lt_of_succ_lt hk)]; simp [fixedBZDetNoisySearchCode, hk]

private lemma fixedBZDetNoisySearchCode_decisionAt_at_m {n : ℕ} [NeZero n] (p' : ℝ) (m : ℕ)
    (ω₀ : ℕ → unitInterval) (l : Fin n) (z : ℕ → Bool) :
    (fixedBZDetNoisySearchCode n p' m ω₀).decisionAt l z m =
      some (bzArgmax (bzPosterior (bzFixedAlpha p') m
        ((fixedBZDetNoisySearchCode n p' m ω₀).history l z m))) := by
  cases m with
  | zero =>
    rw [det_decisionAt_zero]
    simp only [fixedBZDetNoisySearchCode, lt_self_iff_false, ↓reduceDIte, Sum.elim_inl,
      bzPosterior_zero]
  | succ m =>
    rw [det_decisionAt_succ,
      fixedBZDetNoisySearchCode_decisionAt_lt p' (m + 1) ω₀ l z (Nat.lt_succ_self m)]
    simp only [fixedBZDetNoisySearchCode, lt_self_iff_false, ↓reduceDIte, Sum.elim_inl]

/-- `fixedBZDetNoisySearchCode` stops at exactly `m` queries for every seed, target, and noise. -/
@[simp] theorem fixedBZDetNoisySearchCode_stoppingTime {n : ℕ} [NeZero n] (p' : ℝ) (m : ℕ)
    (ω₀ : ℕ → unitInterval) (l : Fin n) (z : ℕ → Bool) :
    (fixedBZDetNoisySearchCode n p' m ω₀).stoppingTime l z = (m : ℕ∞) := by
  rw [DetNoisySearchCode.stoppingTime_eq_iff]
  exact ⟨by rw [fixedBZDetNoisySearchCode_decisionAt_at_m]; rfl,
    fun j hj ↦ by rw [fixedBZDetNoisySearchCode_decisionAt_lt p' m ω₀ l z hj]; rfl⟩

/-- Decoded interval estimate of `fixedBZDetNoisySearchCode` equals `bzArgmax` of the `m`-step
BZ posterior. -/
theorem fixedBZDetNoisySearchCode_estimate {n : ℕ} [NeZero n] (p' : ℝ) (m : ℕ)
    (ω₀ : ℕ → unitInterval) (l : Fin n) (z : ℕ → Bool) :
    (fixedBZDetNoisySearchCode n p' m ω₀).estimate l z =
      bzArgmax (bzPosterior (bzFixedAlpha p') m
        ((fixedBZDetNoisySearchCode n p' m ω₀).history l z m)) := by
  rw [det_estimate_eq, fixedBZDetNoisySearchCode_stoppingTime, ENat.toNat_natCast,
    fixedBZDetNoisySearchCode_decisionAt_at_m, Option.getD_some]

/-- `fixedBZNoisySearchCode n p' m` is a fixed-length noisy search code. -/
theorem fixedBZNoisySearchCode_isFixedLength (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ) :
    (fixedBZNoisySearchCode n p' m).IsFixedLength := by
  intro ω₀ l₁ l₂ z₁ z₂; let ω : ℕ → unitInterval := ω₀
  change (fixedBZDetNoisySearchCode n p' m ω).stoppingTime l₁ z₁ =
    (fixedBZDetNoisySearchCode n p' m ω).stoppingTime l₂ z₂
  rw [fixedBZDetNoisySearchCode_stoppingTime, fixedBZDetNoisySearchCode_stoppingTime]

private lemma fixedBZNoisySearchCode_lintegral_condQueries (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ)
    (p : unitInterval) (l : Fin n) :
    ∫⁻ q : (fixedBZNoisySearchCode n p' m).Ω₀ × (ℕ → Bool),
        ((fixedBZNoisySearchCode n p' m).stoppingTime q.1 l q.2 : ℝ≥0∞)
        ∂((fixedBZNoisySearchCode n p' m).μ₀.prod (bscNoiseMeasure p)) = (m : ℝ≥0∞) := by
  have hconst : ∀ q : (fixedBZNoisySearchCode n p' m).Ω₀ × (ℕ → Bool),
      ((fixedBZNoisySearchCode n p' m).stoppingTime q.1 l q.2 : ℝ≥0∞) = (m : ℝ≥0∞) := fun q ↦ by
    let ω : ℕ → unitInterval := q.1
    change ((fixedBZDetNoisySearchCode n p' m ω).stoppingTime l q.2 : ℝ≥0∞) = (m : ℝ≥0∞)
    rw [fixedBZDetNoisySearchCode_stoppingTime]; rfl
  rw [lintegral_congr hconst, lintegral_const, measure_univ, mul_one]

/-- Conditional expected query count of `fixedBZNoisySearchCode` is finite for every `l`. -/
theorem fixedBZNoisySearchCode_isFiniteCondExpectedQueries (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ)
    (p : unitInterval) (l : Fin n) :
    (fixedBZNoisySearchCode n p' m).IsFiniteCondExpectedQueries p l := by
  change ∫⁻ q : (fixedBZNoisySearchCode n p' m).Ω₀ × (ℕ → Bool),
      ((fixedBZNoisySearchCode n p' m).stoppingTime q.1 l q.2 : ℝ≥0∞)
      ∂((fixedBZNoisySearchCode n p' m).μ₀.prod (bscNoiseMeasure p)) ≠ ⊤
  rw [fixedBZNoisySearchCode_lintegral_condQueries]; exact ENNReal.natCast_ne_top m

/-- Conditional expected query count of `fixedBZNoisySearchCode` equals `m`. -/
theorem fixedBZNoisySearchCode_condExpectedQueries (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ)
    (p : unitInterval) (l : Fin n) :
    (fixedBZNoisySearchCode n p' m).condExpectedQueries p l = (m : ℝ) := by
  change (∫⁻ q : (fixedBZNoisySearchCode n p' m).Ω₀ × (ℕ → Bool),
      ((fixedBZNoisySearchCode n p' m).stoppingTime q.1 l q.2 : ℝ≥0∞)
      ∂((fixedBZNoisySearchCode n p' m).μ₀.prod (bscNoiseMeasure p))).toReal = (m : ℝ)
  rw [fixedBZNoisySearchCode_lintegral_condQueries, ENNReal.toReal_natCast]

/-- Average expected query count of `fixedBZNoisySearchCode` is finite. -/
theorem fixedBZNoisySearchCode_isFiniteExpectedQueries (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ)
    (p : unitInterval) : (fixedBZNoisySearchCode n p' m).IsFiniteExpectedQueries p :=
  (NoisySearchCode.isFiniteExpectedQueries_iff _ p).mpr
    (fixedBZNoisySearchCode_isFiniteCondExpectedQueries n p' m p)

/-- Average expected query count of `fixedBZNoisySearchCode` equals `m`. -/
theorem fixedBZNoisySearchCode_expectedQueries (n : ℕ) [NeZero n] (p' : ℝ) (m : ℕ)
    (p : unitInterval) : (fixedBZNoisySearchCode n p' m).expectedQueries p = (m : ℝ) := by
  rw [NoisySearchCode.expectedQueries_eq_sum_condExpectedQueries _ p
    (fixedBZNoisySearchCode_isFiniteExpectedQueries n p' m p)]
  simp only [fixedBZNoisySearchCode_condExpectedQueries, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]

end FixedLengthBZ

/-! ### Error Probability Bound via Posterior Odds-Ratio Drift -/

section ErrorAnalysis

private noncomputable def bzOddsRatio {n : ℕ} (q : Fin n → ℝ) (l : Fin n) : ℝ :=
  (1 - q l) / q l

private noncomputable def bzCondExpRatio {n : ℕ} (p α : ℝ) (q : Fin n → ℝ)
    (j : Fin (n + 1)) (l : Fin n) : ℝ :=
  let b := decide (j.val ≤ l.val)
  (1 - p) * bzOddsRatio (bzPosteriorUpdate α q j b) l +
    p * bzOddsRatio (bzPosteriorUpdate α q j (!b)) l

private noncomputable def bzSameSideMass {n : ℕ} (q : Fin n → ℝ) (j : Fin (n + 1))
    (l : Fin n) : ℝ :=
  ∑ i : Fin n with i ≠ l ∧ decide (j.val ≤ i.val) == decide (j.val ≤ l.val), q i

private noncomputable def bzOppSideMass {n : ℕ} (q : Fin n → ℝ) (j : Fin (n + 1))
    (l : Fin n) : ℝ :=
  ∑ i : Fin n with decide (j.val ≤ i.val) ≠ decide (j.val ≤ l.val), q i

private lemma bzSameSideMass_add_bzOppSideMass {n : ℕ} {q : Fin n → ℝ}
    (hq_sum : ∑ i : Fin n, q i = 1) (j : Fin (n + 1)) (l : Fin n) :
    bzSameSideMass q j l + bzOppSideMass q j l = 1 - q l := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ.erase l : Finset (Fin n)))
    (p := fun i ↦ decide (j.val ≤ i.val) == decide (j.val ≤ l.val)) q
  rw [show (∑ i ∈ Finset.univ.erase l with decide (j.val ≤ i.val) == decide (j.val ≤ l.val),
        q i) = bzSameSideMass q j l by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp [Finset.mem_erase, and_comm],
    show (∑ i ∈ Finset.univ.erase l with
        ¬ (decide (j.val ≤ i.val) == decide (j.val ≤ l.val)), q i) = bzOppSideMass q j l by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        beq_iff_eq, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h (by rw [heq]), h⟩⟩] at hpart
  linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) q (Finset.mem_univ l)]

private lemma bzOddsRatio_update_eq {n : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) (l : Fin n) :
    bzOddsRatio (bzPosteriorUpdate α q j y) l =
      (if y == decide (j.val ≤ l.val) then
        bzSameSideMass q j l + (α / (1 - α)) * bzOppSideMass q j l
      else bzSameSideMass q j l + ((1 - α) / α) * bzOppSideMass q j l) / q l := by
  rw [bzOddsRatio,
    one_sub_bzPosteriorUpdate_eq_sum hα₀ hα₁.le (fun i ↦ (hq_pos i).le) hq_sum j y l,
    bzPosteriorUpdate_def, div_div_div_cancel_right₀
      (bzPosteriorUpdate_denom_pos hα₀ hα₁.le (fun i ↦ (hq_pos i).le) hq_sum j y).ne']
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ.filter (fun i : Fin n ↦ i ≠ l)))
    (p := fun i ↦ decide (j.val ≤ i.val) == decide (j.val ≤ l.val))
    (fun i ↦ (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i)
  rw [show (∑ i : Fin n with i ≠ l,
        (if y == decide (j.val ≤ i.val) then 2 * (1 - α) else 2 * α) * q i) =
      (if y == decide (j.val ≤ l.val) then 2 * (1 - α) else 2 * α) * bzSameSideMass q j l +
      (if y == decide (j.val ≤ l.val) then 2 * α else 2 * (1 - α)) * bzOppSideMass q j l by
    rw [← hsplit]; congr 1
    · rw [bzSameSideMass, Finset.mul_sum]; refine Finset.sum_congr ?_ fun i hi ↦ ?_
      · ext i; simp [Finset.mem_filter]
      · rw [beq_iff_eq.mp (Finset.mem_filter.mp hi).2.2]
    · rw [bzOppSideMass, Finset.mul_sum]; refine Finset.sum_congr ?_ fun i hi ↦ ?_
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, ne_eq,
          and_iff_right_iff_imp]; intro h heq; exact h (by rw [heq])
      · have hne : decide (j.val ≤ i.val) ≠ decide (j.val ≤ l.val) := by
          simpa using (Finset.mem_filter.mp hi).2
        cases h1 : decide (j.val ≤ i.val) <;> cases h2 : decide (j.val ≤ l.val) <;>
          cases y <;> simp_all]
  have h1α : (1 - α) ≠ 0 := by linarith
  have hα : α ≠ 0 := hα₀.ne'
  have hql : q l ≠ 0 := (hq_pos l).ne'
  by_cases hmatch : y == decide (j.val ≤ l.val)
  · simp only [hmatch, ↓reduceIte]; field_simp [h1α, hql]
  · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; field_simp [hα, hql]

private lemma bzFixed_noise_coeff_le {p p' : ℝ} (hp : p ≤ p') (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) :
    (1 - p) * (bzFixedAlpha p' / (1 - bzFixedAlpha p')) +
        p * ((1 - bzFixedAlpha p') / bzFixedAlpha p') ≤ 2 * Real.sqrt (p' * (1 - p')) := by
  rw [bzFixedAlpha_div_one_sub hp'₀, one_sub_bzFixedAlpha_div hp'₀ (by linarith)]
  have hs_pos : 0 < Real.sqrt (p' * (1 - p')) := Real.sqrt_pos.mpr (mul_pos hp'₀ (by linarith))
  have hs0 : Real.sqrt p' ≠ 0 := (Real.sqrt_pos.mpr hp'₀).ne'
  have hs1 : Real.sqrt (1 - p') ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [show Real.sqrt (p' / (1 - p')) = p' / Real.sqrt (p' * (1 - p')) by
      rw [Real.sqrt_div hp'₀.le, Real.sqrt_mul hp'₀.le]; field_simp [hs1]
      rw [Real.sq_sqrt hp'₀.le],
    show Real.sqrt ((1 - p') / p') = (1 - p') / Real.sqrt (p' * (1 - p')) by
      rw [Real.sqrt_div (by linarith), Real.sqrt_mul hp'₀.le]; field_simp [hs0]
      rw [Real.sq_sqrt (by linarith)],
    mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hs_pos]
  have hnn : 0 ≤ (p' - p) * (1 - 2 * p') := mul_nonneg (by linarith) (by linarith)
  calc (1 - p) * p' + p * (1 - p') ≤ 2 * (p' * (1 - p')) := by
        linarith [show 2 * (p' * (1 - p')) - ((1 - p) * p' + p * (1 - p')) =
          (p' - p) * (1 - 2 * p') by ring]
    _ = 2 * Real.sqrt (p' * (1 - p')) * Real.sqrt (p' * (1 - p')) := by
        rw [mul_assoc, Real.mul_self_sqrt (mul_nonneg hp'₀.le (by linarith))]

private lemma bzFixed_expectedRatio_cond_le {n : ℕ} {p p' : ℝ} (hp : p ≤ p')
    (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin n, q i = 1) (j : Fin (n + 1)) (l : Fin n) :
    bzCondExpRatio p (bzFixedAlpha p') q j l ≤
      (bzSameSideMass q j l + 2 * Real.sqrt (p' * (1 - p')) * bzOppSideMass q j l) / q l := by
  have hα₀ := bzFixedAlpha_pos hp'₀
  have hα₁ := bzFixedAlpha_lt_half hp'₀.le hp'₁
  rw [bzCondExpRatio, bzOddsRatio_update_eq hα₀ hα₁ hq_pos hq_sum j (decide (j.val ≤ l.val)) l,
    bzOddsRatio_update_eq hα₀ hα₁ hq_pos hq_sum j (!(decide (j.val ≤ l.val))) l]
  have hbeq1 : (decide (j.val ≤ l.val) == decide (j.val ≤ l.val)) = true := by simp
  have hbeq2 : ((!decide (j.val ≤ l.val)) == decide (j.val ≤ l.val)) = false := by
    cases decide (j.val ≤ l.val) <;> rfl
  rw [hbeq1, hbeq2]; simp only [↓reduceIte, Bool.false_eq_true]
  have hcoeff := bzFixed_noise_coeff_le hp hp'₀ hp'₁
  have hopp_nn : 0 ≤ bzOppSideMass q j l := Finset.sum_nonneg fun i _ ↦ (hq_pos i).le
  have hql_pos : 0 < q l := hq_pos l
  rw [show (1 - p) * ((bzSameSideMass q j l +
          bzFixedAlpha p' / (1 - bzFixedAlpha p') * bzOppSideMass q j l) / q l) +
        p * ((bzSameSideMass q j l +
          (1 - bzFixedAlpha p') / bzFixedAlpha p' * bzOppSideMass q j l) / q l) =
      (bzSameSideMass q j l +
        ((1 - p) * (bzFixedAlpha p' / (1 - bzFixedAlpha p')) +
          p * ((1 - bzFixedAlpha p') / bzFixedAlpha p')) * bzOppSideMass q j l) / q l by ring]
  gcongr

private lemma bzSameSideMass_of_le {n : ℕ} {q : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q i = 1)
    {j : Fin (n + 1)} {l : Fin n} (hjl : j.val ≤ l.val) :
    bzSameSideMass q j l = (1 - ∑ i : Fin n with i.val < j.val, q i) - q l := by
  have hmem : l ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hjl⟩
  have hpart : (∑ i : Fin n with i.val < j.val, q i) +
      (∑ i : Fin n with j.val ≤ i.val, q i) = 1 := by
    simpa [not_lt, hq_sum] using Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ i.val < j.val) q
  rw [bzSameSideMass, show Finset.univ.filter (fun i : Fin n ↦
        i ≠ l ∧ decide (j.val ≤ i.val) == decide (j.val ≤ l.val)) =
      (Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val)).erase l by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      decide_eq_true hjl, beq_true, decide_eq_true_eq]]
  linarith [Finset.add_sum_erase (Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val)) q hmem]

private lemma bzSameSideMass_of_gt {n : ℕ} (q : Fin n → ℝ) {j : Fin (n + 1)} {l : Fin n}
    (hlj : l.val < j.val) : bzSameSideMass q j l = (∑ i : Fin n with i.val < j.val, q i) - q l := by
  have hmem : l ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlj⟩
  rw [bzSameSideMass, show Finset.univ.filter (fun i : Fin n ↦
        i ≠ l ∧ decide (j.val ≤ i.val) == decide (j.val ≤ l.val)) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < j.val)).erase l by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      decide_eq_false (not_le_of_gt hlj), beq_false]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_of_not_le (by simpa using h2)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simp [decide_eq_false (not_le_of_gt h2)]⟩⟩]
  linarith [Finset.add_sum_erase (Finset.univ.filter (fun i : Fin n ↦ i.val < j.val)) q hmem]

private lemma sum_lt_succ_eq {n : ℕ} [NeZero n] (q : Fin n → ℝ) :
    (∑ i : Fin n with i.val < (bzMedian q).succ.val, q i) =
      (∑ i : Fin n with i < bzMedian q, q i) + q (bzMedian q) := by
  rw [show (∑ i : Fin n with i.val < (bzMedian q).succ.val, q i) =
      ∑ i : Fin n with i ≤ bzMedian q, q i by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    rw [Fin.le_def]; omega, sum_le_eq_add_sum_lt]
  ring

private lemma bzFixed_split_sameSideMass_le {n : ℕ} [NeZero n] {q : Fin n → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (l : Fin n) :
    bzFixedSplitProb q * bzSameSideMass q (bzMedian q).castSucc l +
        (1 - bzFixedSplitProb q) * bzSameSideMass q (bzMedian q).succ l ≤
      (1 / 2 : ℝ) * (1 - q l) := by
  let j₀ := bzMedian q
  let L := ∑ i : Fin n with i < j₀, q i
  let R := (1 - L) - q j₀
  have hcast_sum : (∑ i : Fin n with i.val < j₀.castSucc.val, q i) = L := sum_lt_castSucc_eq q
  have hsucc_sum : (∑ i : Fin n with i.val < j₀.succ.val, q i) = L + q j₀ := sum_lt_succ_eq q
  have hqj_ne : q j₀ ≠ 0 := (bzMedian_pos hq_sum).ne'
  have hπ₁ : bzFixedSplitProb q = (L + q j₀ - R) / (2 * q j₀) := by
    rw [bzFixedSplitProb_def, bzTau₂_def, bzLeftTau_def, hsucc_sum]; congr 1; dsimp [R]; ring
  have hπ₂ : 1 - bzFixedSplitProb q = (q j₀ + R - L) / (2 * q j₀) := by
    rw [one_sub_bzFixedSplitProb hq_sum, bzTau₁_def, bzLeftTau_def, hcast_sum]
    congr 1; dsimp [R]; ring
  rcases lt_trichotomy l j₀ with hl | rfl | hl
  · rw [bzSameSideMass_of_gt q (by simpa [Fin.val_castSucc] using hl),
      bzSameSideMass_of_gt q (by rw [Fin.val_succ]; exact Nat.lt_succ_of_lt hl),
      hcast_sum, hsucc_sum, hπ₂, hπ₁,
      show (L + q j₀ - R) / (2 * q j₀) * (L - q l) +
          (q j₀ + R - L) / (2 * q j₀) * (L + q j₀ - q l) = (1 - 2 * q l) / 2 by
        field_simp [hqj_ne]; dsimp [R]; ring]
    linarith [hq_pos l]
  · rw [bzSameSideMass_of_le hq_sum (j := j₀.castSucc) (l := j₀) (by rw [Fin.val_castSucc]),
      bzSameSideMass_of_gt q (j := j₀.succ) (l := j₀) (by rw [Fin.val_succ]; omega),
      hcast_sum, hsucc_sum, hπ₂, hπ₁,
      show (L + q j₀ - R) / (2 * q j₀) * (1 - L - q j₀) +
          (q j₀ + R - L) / (2 * q j₀) * (L + q j₀ - q j₀) =
            (q j₀ * (L + R) - (L - R) ^ 2) / (2 * q j₀) by field_simp [hqj_ne]; dsimp [R]; ring,
      div_le_iff₀ (by linarith [bzMedian_pos hq_sum]), show 1 - q j₀ = L + R by dsimp [R]; ring]
    nlinarith [sq_nonneg (L - R)]
  · rw [bzSameSideMass_of_le hq_sum (j := j₀.castSucc) (by rw [Fin.val_castSucc]; exact hl.le),
      bzSameSideMass_of_le hq_sum (j := j₀.succ) (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt hl),
      hcast_sum, hsucc_sum, hπ₂, hπ₁,
      show (L + q j₀ - R) / (2 * q j₀) * (1 - L - q l) +
          (q j₀ + R - L) / (2 * q j₀) * (1 - (L + q j₀) - q l) = (1 - 2 * q l) / 2 by
        field_simp [hqj_ne]; dsimp [R]; ring]
    linarith [hq_pos l]

private lemma bzFixed_split_expectedRatio_le {n : ℕ} [NeZero n] {p p' : ℝ} (hp : p ≤ p')
    (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin n, q i = 1) (l : Fin n) :
    bzFixedSplitProb q * bzCondExpRatio p (bzFixedAlpha p') q (bzMedian q).castSucc l +
      (1 - bzFixedSplitProb q) * bzCondExpRatio p (bzFixedAlpha p') q (bzMedian q).succ l ≤
      (1 / 2 + Real.sqrt (p' * (1 - p'))) * bzOddsRatio q l := by
  have h1 := bzFixed_expectedRatio_cond_le hp hp'₀ hp'₁ hq_pos hq_sum (bzMedian q).castSucc l
  have h2 := bzFixed_expectedRatio_cond_le hp hp'₀ hp'₁ hq_pos hq_sum (bzMedian q).succ l
  have hπ₁_nn : 0 ≤ bzFixedSplitProb q := bzFixedSplitProb_nonneg hq_sum
  have hπ₂_nn : 0 ≤ 1 - bzFixedSplitProb q := by linarith [bzFixedSplitProb_le_one hq_sum]
  have hs_lt : 2 * Real.sqrt (p' * (1 - p')) < 1 := by
    have hsq := Real.sqrt_lt_sqrt (mul_nonneg hp'₀.le (by linarith))
      (by nlinarith : p' * (1 - p') < 1 / 4)
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq; linarith
  have h1_2s_pos : 0 < 1 - 2 * Real.sqrt (p' * (1 - p')) := by linarith
  have hA := bzFixed_split_sameSideMass_le hq_pos hq_sum l
  let s := Real.sqrt (p' * (1 - p'))
  let A₁ := bzSameSideMass q (bzMedian q).castSucc l
  let A₂ := bzSameSideMass q (bzMedian q).succ l
  let B₁ := bzOppSideMass q (bzMedian q).castSucc l
  let B₂ := bzOppSideMass q (bzMedian q).succ l
  have hB1 : B₁ = (1 - q l) - A₁ := by
    linarith [bzSameSideMass_add_bzOppSideMass hq_sum (bzMedian q).castSucc l]
  have hB2 : B₂ = (1 - q l) - A₂ := by
    linarith [bzSameSideMass_add_bzOppSideMass hq_sum (bzMedian q).succ l]
  have hnum_le : bzFixedSplitProb q * (A₁ + 2 * s * B₁) +
      (1 - bzFixedSplitProb q) * (A₂ + 2 * s * B₂) ≤ (1 / 2 + s) * (1 - q l) := by
    rw [show bzFixedSplitProb q * (A₁ + 2 * s * B₁) + (1 - bzFixedSplitProb q) * (A₂ + 2 * s * B₂) =
        (1 - 2 * s) * (bzFixedSplitProb q * A₁ + (1 - bzFixedSplitProb q) * A₂) + 2 * s * (1 - q l)
      by rw [hB1, hB2]; ring]
    calc _ ≤ (1 - 2 * s) * ((1 / 2 : ℝ) * (1 - q l)) + 2 * s * (1 - q l) := by gcongr
      _ = (1 / 2 + s) * (1 - q l) := by ring
  calc _ ≤ bzFixedSplitProb q * ((A₁ + 2 * s * B₁) / q l) +
        (1 - bzFixedSplitProb q) * ((A₂ + 2 * s * B₂) / q l) := by gcongr
    _ = (bzFixedSplitProb q * (A₁ + 2 * s * B₁) +
        (1 - bzFixedSplitProb q) * (A₂ + 2 * s * B₂)) / q l := by ring
    _ ≤ ((1 / 2 + s) * (1 - q l)) / q l := by gcongr; exact (hq_pos l).le
    _ = (1 / 2 + s) * bzOddsRatio q l := by rw [bzOddsRatio]; ring

private noncomputable def bzFixedStepRatio {n : ℕ} [NeZero n] (α : ℝ) (l : Fin n)
    (q : Fin n → ℝ) (u : unitInterval) (z : Bool) : ℝ :=
  let j₀ := bzMedian q
  let jStar := if (u : ℝ) < bzFixedSplitProb q then j₀.castSucc else j₀.succ
  bzOddsRatio (bzPosteriorUpdate α q jStar (xor (decide (jStar.val ≤ l.val)) z)) l

private lemma measurable_bzFixedStepRatio_pair {n : ℕ} [NeZero n] (α : ℝ) (l : Fin n)
    (q : Fin n → ℝ) :
    Measurable (fun xz : unitInterval × Bool ↦ bzFixedStepRatio α l q xz.1 xz.2) := by
  let f1 : Bool → ℝ := fun z ↦ bzOddsRatio (bzPosteriorUpdate α q (bzMedian q).castSucc
    (xor (decide ((bzMedian q).castSucc.val ≤ l.val)) z)) l
  let f2 : Bool → ℝ := fun z ↦ bzOddsRatio (bzPosteriorUpdate α q (bzMedian q).succ
    (xor (decide ((bzMedian q).succ.val ≤ l.val)) z)) l
  rw [show (fun xz : unitInterval × Bool ↦ bzFixedStepRatio α l q xz.1 xz.2) =
      fun xz ↦ if (xz.1 : ℝ) < bzFixedSplitProb q then f1 xz.2 else f2 xz.2 by
    funext xz; simp only [bzFixedStepRatio, f1, f2]; split_ifs <;> rfl]
  exact Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
    measurable_const) ((measurable_of_finite f1).comp measurable_snd)
    ((measurable_of_finite f2).comp measurable_snd)

private lemma bzFixedStepRatio_bounded {n : ℕ} [NeZero n] (α : ℝ) (l : Fin n) (q : Fin n → ℝ) :
    ∃ M : ℝ, ∀ u z, bzFixedStepRatio α l q u z ∈ Set.Icc (-M) M := by
  let f : Bool × Bool → ℝ := fun p ↦
    let jStar := if p.1 then (bzMedian q).castSucc else (bzMedian q).succ
    bzOddsRatio (bzPosteriorUpdate α q jStar (xor (decide (jStar.val ≤ l.val)) p.2)) l
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |f p|), fun u z ↦ ?_⟩
  rw [show bzFixedStepRatio α l q u z = f (decide ((u : ℝ) < bzFixedSplitProb q), z) by
    simp only [bzFixedStepRatio, f]; by_cases hu : (u : ℝ) < bzFixedSplitProb q <;> simp [hu],
    Set.mem_Icc]
  exact abs_le.mp (Finset.le_sup' (fun p ↦ |f p|) (Finset.mem_univ _))

private lemma bzFixed_stepIntegral_le {n : ℕ} [NeZero n] {p' : ℝ}
    (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) (p : unitInterval) (hp : (p : ℝ) ≤ p')
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (l : Fin n) :
    ∫ xz : unitInterval × Bool, bzFixedStepRatio (bzFixedAlpha p') l q xz.1 xz.2
        ∂((volume : Measure unitInterval).prod (ProbabilityTheory.bernoulliMeasure true false p)) ≤
      (1 / 2 + Real.sqrt (p' * (1 - p'))) * bzOddsRatio q l := by
  let ν₀ : Measure unitInterval := volume
  let ν₁ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  obtain ⟨M, hM⟩ := bzFixedStepRatio_bounded (bzFixedAlpha p') l q
  have hint : Integrable (fun xz : unitInterval × Bool ↦
      bzFixedStepRatio (bzFixedAlpha p') l q xz.1 xz.2) (ν₀.prod ν₁) :=
    Integrable.of_mem_Icc (-M) M (measurable_bzFixedStepRatio_pair _ l q).aemeasurable
      (Filter.Eventually.of_forall fun xz ↦ hM xz.1 xz.2)
  rw [integral_prod _ hint]
  let c₁ := bzCondExpRatio (p : ℝ) (bzFixedAlpha p') q (bzMedian q).castSucc l
  let c₂ := bzCondExpRatio (p : ℝ) (bzFixedAlpha p') q (bzMedian q).succ l
  have heq_inner : ∀ u : unitInterval, (∫ z : Bool, bzFixedStepRatio (bzFixedAlpha p') l q u z
      ∂ν₁) = if (u : ℝ) < bzFixedSplitProb q then c₁ else c₂ := fun u ↦ by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [smul_eq_mul, ν₁, bernoulliMeasure_bool_real_singleton_true,
      bernoulliMeasure_bool_real_singleton_false, bzFixedStepRatio, c₁, c₂, bzCondExpRatio]
    by_cases hu : (u : ℝ) < bzFixedSplitProb q <;>
      simp only [hu, ↓reduceIte, Bool.xor_true, Bool.xor_false] <;> ring
  simp_rw [heq_inner]
  let S : Set unitInterval := {u : unitInterval | (u : ℝ) < bzFixedSplitProb q}
  have hS : MeasurableSet S := measurableSet_lt measurable_subtype_coe measurable_const
  have hg₁_eq : ∀ u : unitInterval, (if (u : ℝ) < bzFixedSplitProb q then c₁ else c₂) =
      S.indicator (fun _ ↦ c₁) u + Sᶜ.indicator (fun _ ↦ c₂) u := fun u ↦ by
    by_cases hu : u ∈ S
    · have hm : (u : ℝ) < bzFixedSplitProb q := hu; simp [S, hm, hu]
    · have hn : ¬ (u : ℝ) < bzFixedSplitProb q := hu; simp [S, hn, hu]
  simp_rw [hg₁_eq]
  rw [integral_add ((integrable_const c₁).indicator hS) ((integrable_const c₂).indicator hS.compl),
    integral_indicator_const c₁ hS, integral_indicator_const c₂ hS.compl, smul_eq_mul, smul_eq_mul]
  have hvol1 : ν₀.real S = bzFixedSplitProb q :=
    unitInterval_volume_real_lt (bzFixedSplitProb_nonneg hq_sum) (bzFixedSplitProb_le_one hq_sum)
  rw [measureReal_compl hS, probReal_univ, hvol1]
  exact bzFixed_split_expectedRatio_le hp hp'₀ hp'₁ hq_pos hq_sum l

private noncomputable def bzPrefixHistory {n : ℕ} [NeZero n] (p' : ℝ) (l : Fin n) :
    (k : ℕ) → (Fin k → unitInterval) × (Fin k → Bool) → Fin k → Fin (n + 1) × Bool
  | 0, _ => ![]
  | k + 1, p =>
    let h := bzPrefixHistory p' l k (Fin.init p.1, Fin.init p.2)
    let q := bzPosterior (bzFixedAlpha p') k h
    let j₀ := bzMedian q
    let jStar := if (p.1 (Fin.last k) : ℝ) < bzFixedSplitProb q then j₀.castSucc else j₀.succ
    Fin.snoc h (jStar, xor (decide (jStar.val ≤ l.val)) (p.2 (Fin.last k)))

private lemma fixedBZDetNoisySearchCode_history_eq_bzPrefixHistory {n : ℕ} [NeZero n]
    (p' : ℝ) (m : ℕ) (ω₀ : ℕ → unitInterval) (l : Fin n) (z : ℕ → Bool) :
    ∀ {k : ℕ}, k ≤ m → (fixedBZDetNoisySearchCode n p' m ω₀).history l z k =
      bzPrefixHistory p' l k (fun i : Fin k ↦ ω₀ i, fun i : Fin k ↦ z i) := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hk
    have hprev := ih hlt.le
    have hinit_u : Fin.init (fun i : Fin (k + 1) ↦ ω₀ i) = fun i : Fin k ↦ ω₀ i := rfl
    have hinit_z : Fin.init (fun i : Fin (k + 1) ↦ z i) = fun i : Fin k ↦ z i := rfl
    rw [DetNoisySearchCode.history_succ, bzPrefixHistory, hinit_u, hinit_z, ← hprev]
    simp only [fixedBZDetNoisySearchCode, hlt, ↓reduceDIte]; rfl

private lemma measurable_comp_finite_bz {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Finite α] [MeasurableSingletonClass α]
    {g : Ω → α} (hg : Measurable g) {F : α → Ω → β} (hF : ∀ a, Measurable (F a)) :
    Measurable fun ω ↦ F (g ω) ω := by
  intro s hs
  rw [show (fun ω ↦ F (g ω) ω) ⁻¹' s = ⋃ a : α, (g ⁻¹' {a}) ∩ (F a ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ (hg (measurableSet_singleton a)).inter (hF a hs)

private lemma measurable_bzPrefixHistory {n : ℕ} [NeZero n] (p' : ℝ) (l : Fin n) (k : ℕ) :
    Measurable (bzPrefixHistory p' l k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hinit_u : Measurable (fun p : (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) ↦
        Fin.init p.1) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst
    have hinit_b : Measurable (fun p : (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) ↦
        Fin.init p.2) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd
    let F : (Fin k → Fin (n + 1) × Bool) →
        (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) →
        Fin (k + 1) → Fin (n + 1) × Bool :=
      fun h p ↦
        let j₀ := bzMedian (bzPosterior (bzFixedAlpha p') k h)
        let jStar := if (p.1 (Fin.last k) : ℝ) <
            bzFixedSplitProb (bzPosterior (bzFixedAlpha p') k h)
          then j₀.castSucc else j₀.succ
        Fin.snoc h (jStar, xor (decide (jStar.val ≤ l.val)) (p.2 (Fin.last k)))
    rw [show bzPrefixHistory p' l (k + 1) =
        fun p ↦ F (bzPrefixHistory p' l k (Fin.init p.1, Fin.init p.2)) p from rfl]
    refine measurable_comp_finite_bz (ih.comp (hinit_u.prodMk hinit_b)) fun h ↦ ?_
    let q := bzPosterior (bzFixedAlpha p') k h
    let j₀ := bzMedian q
    have hj : Measurable (fun p : (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) ↦
        if (p.1 (Fin.last k) : ℝ) < bzFixedSplitProb q then j₀.castSucc else j₀.succ) :=
      Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst)) measurable_const)
        measurable_const measurable_const
    have hy : Measurable (fun p : (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) ↦
        xor (decide ((if (p.1 (Fin.last k) : ℝ) < bzFixedSplitProb q then j₀.castSucc
          else j₀.succ).val ≤ l.val)) (p.2 (Fin.last k))) :=
      (measurable_of_finite (fun ab : Fin (n + 1) × Bool ↦
        xor (decide (ab.1.val ≤ l.val)) ab.2)).comp
        (hj.prodMk ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
    exact (measurable_of_finite (fun jy : Fin (n + 1) × Bool ↦
      (Fin.snoc h jy : Fin (k + 1) → Fin (n + 1) × Bool))).comp (hj.prodMk hy)

private noncomputable def bzProdHistory {n : ℕ} [NeZero n] (p' : ℝ) (l : Fin n) (k : ℕ)
    (q : (ℕ → unitInterval) × (ℕ → Bool)) : Fin k → Fin (n + 1) × Bool :=
  bzPrefixHistory p' l k (fun i : Fin k ↦ q.1 i, fun i : Fin k ↦ q.2 i)

private lemma measurable_bzProdHistory {n : ℕ} [NeZero n] (p' : ℝ) (l : Fin n) (k : ℕ) :
    Measurable (bzProdHistory p' l k) :=
  (measurable_bzPrefixHistory p' l k).comp
    ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd))

private lemma indepFun_prod_pair {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {X₁ : Ω₁ → α₁} {Y₁ : Ω₁ → β₁} {X₂ : Ω₂ → α₂} {Y₂ : Ω₂ → β₂}
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (h1 : IndepFun X₁ Y₁ μ₁) (h2 : IndepFun X₂ Y₂ μ₂) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) (μ₁.prod μ₂) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun S T hS hT ↦ ?_
  have hm_inter : MeasurableSet {p : Ω₁ × Ω₂ | (X₁ p.1, X₂ p.2) ∈ S ∧ (Y₁ p.1, Y₂ p.2) ∈ T} :=
    ((hX₁.comp measurable_fst).prodMk (hX₂.comp measurable_snd) hS).inter
      ((hY₁.comp measurable_fst).prodMk (hY₂.comp measurable_snd) hT)
  have hm_S : MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2)) ⁻¹' S) :=
    ((hX₁.comp measurable_fst).prodMk (hX₂.comp measurable_snd)) hS
  have hm_T : MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) ⁻¹' T) :=
    ((hY₁.comp measurable_fst).prodMk (hY₂.comp measurable_snd)) hT
  change (μ₁.prod μ₂) {p : Ω₁ × Ω₂ | (X₁ p.1, X₂ p.2) ∈ S ∧ (Y₁ p.1, Y₂ p.2) ∈ T} = _
  rw [Measure.prod_apply hm_inter, Measure.prod_apply hm_S, Measure.prod_apply hm_T]
  let f₁ : α₁ → ℝ≥0∞ := fun a ↦ (μ₂.map X₂) (Prod.mk a ⁻¹' S)
  let g₁ : β₁ → ℝ≥0∞ := fun b ↦ (μ₂.map Y₂) (Prod.mk b ⁻¹' T)
  have h_inner : ∀ ω₁ : Ω₁,
      μ₂ (Prod.mk ω₁ ⁻¹' {p : Ω₁ × Ω₂ | (X₁ p.1, X₂ p.2) ∈ S ∧ (Y₁ p.1, Y₂ p.2) ∈ T}) =
        f₁ (X₁ ω₁) * g₁ (Y₁ ω₁) := fun ω₁ ↦ by
    have hset : Prod.mk ω₁ ⁻¹' {p : Ω₁ × Ω₂ | (X₁ p.1, X₂ p.2) ∈ S ∧ (Y₁ p.1, Y₂ p.2) ∈ T} =
        X₂ ⁻¹' (Prod.mk (X₁ ω₁) ⁻¹' S) ∩ Y₂ ⁻¹' (Prod.mk (Y₁ ω₁) ⁻¹' T) := by ext ω₂; simp
    rw [hset, indepFun_iff_measure_inter_preimage_eq_mul.mp h2 _ _
      (measurable_prodMk_left hS) (measurable_prodMk_left hT),
      ← Measure.map_apply hX₂ (measurable_prodMk_left hS),
      ← Measure.map_apply hY₂ (measurable_prodMk_left hT)]
  have h_S : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' ((fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2)) ⁻¹' S)) =
      f₁ (X₁ ω₁) := fun ω₁ ↦ by
    change μ₂ (X₂ ⁻¹' (Prod.mk (X₁ ω₁) ⁻¹' S)) = _
    rw [← Measure.map_apply hX₂ (measurable_prodMk_left hS)]
  have h_T : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' ((fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) ⁻¹' T)) =
      g₁ (Y₁ ω₁) := fun ω₁ ↦ by
    change μ₂ (Y₂ ⁻¹' (Prod.mk (Y₁ ω₁) ⁻¹' T)) = _
    rw [← Measure.map_apply hY₂ (measurable_prodMk_left hT)]
  simp_rw [h_inner, h_S, h_T]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((measurable_measure_prodMk_left hS).comp hX₁) ((measurable_measure_prodMk_left hT).comp hY₁)
    (h1.comp (measurable_measure_prodMk_left hS) (measurable_measure_prodMk_left hT))

private lemma bzFixed_expectedRatio_pow_le {n : ℕ} [NeZero n] {p' : ℝ}
    (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) (p : unitInterval) (hp : (p : ℝ) ≤ p') (l : Fin n) :
    ∀ k : ℕ, ∫ q : (ℕ → unitInterval) × (ℕ → Bool),
        bzOddsRatio (bzPosterior (bzFixedAlpha p') k (bzProdHistory p' l k q)) l
        ∂(unitSeedMeasure.prod (bscNoiseMeasure p)) ≤
      (n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ k := by
  have hα₀ := bzFixedAlpha_pos hp'₀
  have hα₁ := bzFixedAlpha_lt_half hp'₀.le hp'₁
  let μ : Measure ((ℕ → unitInterval) × (ℕ → Bool)) := unitSeedMeasure.prod (bscNoiseMeasure p)
  intro k; induction k with
  | zero =>
    have hconst : ∀ q : (ℕ → unitInterval) × (ℕ → Bool),
        bzOddsRatio (bzPosterior (bzFixedAlpha p') 0 (bzProdHistory p' l 0 q)) l =
          (n - 1 : ℝ) := fun q ↦ by
      rw [bzOddsRatio, bzPosterior_zero, bzUniformPrior_apply]
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
    simp_rw [hconst, integral_const, probReal_univ, one_smul, pow_zero, mul_one]; exact le_rfl
  | succ k ih =>
    let Hk := bzProdHistory p' l k
    let Ck : (ℕ → unitInterval) × (ℕ → Bool) → unitInterval × Bool := fun q ↦ (q.1 k, q.2 k)
    have hH_meas : Measurable Hk := measurable_bzProdHistory p' l k
    have hC_meas : Measurable Ck := ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
    have hHC_ind : IndepFun Hk Ck μ :=
      (indepFun_prod_pair (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
        (measurable_pi_apply k) (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
        (measurable_pi_apply k)
        ((isIIDSample_eval_unitSeedMeasure.indepFun_prefix_shift k).comp measurable_id
          (measurable_pi_apply 0))
        (((isIIDSample_eval_bscNoiseMeasure p).indepFun_prefix_shift k).comp measurable_id
          (measurable_pi_apply 0))).comp (measurable_bzPrefixHistory p' l k) measurable_id
    have hmap_C : μ.map Ck =
        (volume : Measure unitInterval).prod (ProbabilityTheory.bernoulliMeasure true false p) := by
      dsimp only [μ]
      rw [show Ck = Prod.map (fun u : ℕ → unitInterval ↦ u k) (fun z : ℕ → Bool ↦ z k) from rfl,
        ← Measure.map_prod_map _ _ (measurable_pi_apply k) (measurable_pi_apply k),
        unitSeedMeasure_map_eval, bscNoiseMeasure_map_eval]
    have hstep_eq : ∀ q : (ℕ → unitInterval) × (ℕ → Bool),
        bzOddsRatio (bzPosterior (bzFixedAlpha p') (k + 1) (bzProdHistory p' l (k + 1) q)) l =
          bzFixedStepRatio (bzFixedAlpha p') l (bzPosterior (bzFixedAlpha p') k (Hk q))
            (Ck q).1 (Ck q).2 := fun q ↦ by
      simp only [bzProdHistory, bzPrefixHistory, show Fin.init (fun i : Fin (k + 1) ↦ q.1 i) =
          fun i : Fin k ↦ q.1 i from rfl,
        show Fin.init (fun i : Fin (k + 1) ↦ q.2 i) = fun i : Fin k ↦ q.2 i from rfl,
        bzPosterior_succ, Fin.init_snoc, Fin.snoc_last]; rfl
    let stepKernel : (Fin k → Fin (n + 1) × Bool) × (unitInterval × Bool) → ℝ :=
      fun hx ↦ bzFixedStepRatio (bzFixedAlpha p') l (bzPosterior (bzFixedAlpha p') k hx.1)
        hx.2.1 hx.2.2
    have hm_ker : Measurable stepKernel := measurable_comp_finite_bz measurable_fst fun h ↦
      (measurable_bzFixedStepRatio_pair (bzFixedAlpha p') l
        (bzPosterior (bzFixedAlpha p') k h)).comp measurable_snd
    have h_bdd : ∃ M : ℝ, ∀ hx : (Fin k → Fin (n + 1) × Bool) × (unitInterval × Bool),
        stepKernel hx ∈ Set.Icc (-M) M := by
      let Mh := fun h : Fin k → Fin (n + 1) × Bool ↦
        Classical.choose (bzFixedStepRatio_bounded (bzFixedAlpha p') l
          (bzPosterior (bzFixedAlpha p') k h))
      refine ⟨Finset.univ.sup' Finset.univ_nonempty Mh, fun hx ↦ ?_⟩
      have hspec := Classical.choose_spec (bzFixedStepRatio_bounded (bzFixedAlpha p') l
        (bzPosterior (bzFixedAlpha p') k hx.1)) hx.2.1 hx.2.2
      have hle := Finset.le_sup' Mh (Finset.mem_univ hx.1)
      rw [Set.mem_Icc] at hspec ⊢; exact ⟨by linarith, by linarith⟩
    obtain ⟨M, hM⟩ := h_bdd
    have hprod_meas : μ.map (fun q ↦ (Hk q, Ck q)) = (μ.map Hk).prod
        ((volume : Measure unitInterval).prod
          (ProbabilityTheory.bernoulliMeasure true false p)) := by
      rw [hHC_ind.map_prod_eq_prod_map_map hH_meas.aemeasurable hC_meas.aemeasurable, hmap_C]
    have hrew_int :
        (∫ q : (ℕ → unitInterval) × (ℕ → Bool),
          bzOddsRatio (bzPosterior (bzFixedAlpha p') (k + 1) (bzProdHistory p' l (k + 1) q)) l
          ∂μ) =
        ∫ h : Fin k → Fin (n + 1) × Bool, (∫ xz : unitInterval × Bool,
          bzFixedStepRatio (bzFixedAlpha p') l (bzPosterior (bzFixedAlpha p') k h) xz.1 xz.2
          ∂((volume : Measure unitInterval).prod
            (ProbabilityTheory.bernoulliMeasure true false p))) ∂(μ.map Hk) := by
      simp_rw [hstep_eq]; change ∫ q, stepKernel (Hk q, Ck q) ∂μ = _
      rw [← integral_map (hH_meas.prodMk hC_meas).aemeasurable
          (by rw [hprod_meas]; exact hm_ker.aestronglyMeasurable),
        hprod_meas, integral_prod _ (Integrable.of_mem_Icc (-M) M hm_ker.aemeasurable
          (Filter.Eventually.of_forall hM))]
    have hc_nn : 0 ≤ 1 / 2 + Real.sqrt (p' * (1 - p')) := by
      linarith [Real.sqrt_nonneg (p' * (1 - p'))]
    calc _ = _ := hrew_int
      _ ≤ ∫ h : Fin k → Fin (n + 1) × Bool, (1 / 2 + Real.sqrt (p' * (1 - p'))) *
            bzOddsRatio (bzPosterior (bzFixedAlpha p') k h) l ∂(μ.map Hk) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun h ↦
            bzFixed_stepIntegral_le hp'₀ hp'₁ p hp
              (bzPosterior_pos hα₀ hα₁ k h) (bzPosterior_sum_eq_one hα₀ hα₁ k h) l
      _ = (1 / 2 + Real.sqrt (p' * (1 - p'))) * ∫ q : (ℕ → unitInterval) × (ℕ → Bool),
            bzOddsRatio (bzPosterior (bzFixedAlpha p') k (Hk q)) l ∂μ := by
          rw [integral_const_mul,
            integral_map hH_meas.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
      _ ≤ (1 / 2 + Real.sqrt (p' * (1 - p'))) *
            ((n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ k) :=
          mul_le_mul_of_nonneg_left ih hc_nn
      _ = (n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ (k + 1) := by ring

/-- Conditional error probability bound for `fixedBZNoisySearchCode n p' m` given true interval
`l : Fin n` when `0 < p' < 1 / 2` and `(p : ℝ) ≤ p'`. -/
theorem fixedBZNoisySearchCode_condErrorProb_le (n : ℕ) [NeZero n] {p' : ℝ}
    (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) (m : ℕ) (p : unitInterval) (hp : (p : ℝ) ≤ p')
    (l : Fin n) :
    (fixedBZNoisySearchCode n p' m).condErrorProb p l ≤
      (n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ m := by
  let μ : Measure ((ℕ → unitInterval) × (ℕ → Bool)) := unitSeedMeasure.prod (bscNoiseMeasure p)
  let E : Set ((ℕ → unitInterval) × (ℕ → Bool)) :=
    {q | (fixedBZNoisySearchCode n p' m).estimate q.1 l q.2 ≠ l}
  have hE_meas : MeasurableSet E :=
    (measurableSet_eq_fun ((fixedBZNoisySearchCode n p' m).measurable_estimate_pair l)
      measurable_const).compl
  have hα₀ := bzFixedAlpha_pos hp'₀
  have hα₁ := bzFixedAlpha_lt_half hp'₀.le hp'₁
  have hpt : ∀ q : (ℕ → unitInterval) × (ℕ → Bool),
      E.indicator (fun _ ↦ (1 : ℝ)) q ≤
        bzOddsRatio (bzPosterior (bzFixedAlpha p') m (bzProdHistory p' l m q)) l := fun q ↦ by
    have hpos := bzPosterior_pos hα₀ hα₁ m (bzProdHistory p' l m q)
    have hsum := bzPosterior_sum_eq_one hα₀ hα₁ m (bzProdHistory p' l m q)
    have hle1 : bzPosterior (bzFixedAlpha p') m (bzProdHistory p' l m q) l ≤ 1 :=
      (Finset.single_le_sum (fun i _ ↦ (hpos i).le) (Finset.mem_univ l)).trans_eq hsum
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq, bzOddsRatio]
      have hne : bzArgmax (bzPosterior (bzFixedAlpha p') m (bzProdHistory p' l m q)) ≠ l := by
        have hest : (fixedBZNoisySearchCode n p' m).estimate q.1 l q.2 =
            bzArgmax (bzPosterior (bzFixedAlpha p') m (bzProdHistory p' l m q)) := by
          change (fixedBZDetNoisySearchCode n p' m q.1).estimate l q.2 = _
          rw [fixedBZDetNoisySearchCode_estimate,
            fixedBZDetNoisySearchCode_history_eq_bzPrefixHistory p' m q.1 l q.2 le_rfl]; rfl
        rw [← hest]; exact hq
      have hhalf := bzArgmax_ne_implies_le_half (fun i ↦ (hpos i).le) hsum hne
      rw [le_div_iff₀ (hpos l)]; linarith
    · rw [Set.indicator_of_notMem hq, bzOddsRatio]; exact div_nonneg (by linarith) (hpos l).le
  have hint_R : Integrable (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦
      bzOddsRatio (bzPosterior (bzFixedAlpha p') m (bzProdHistory p' l m q)) l) μ := by
    let f : (Fin m → Fin (n + 1) × Bool) → ℝ :=
      fun h ↦ bzOddsRatio (bzPosterior (bzFixedAlpha p') m h) l
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun h ↦ |f h|)
    exact Integrable.of_mem_Icc (-M) M
      ((measurable_of_finite f).comp (measurable_bzProdHistory p' l m)).aemeasurable
      (Filter.Eventually.of_forall fun q ↦ abs_le.mp (Finset.le_sup' (fun h ↦ |f h|)
        (Finset.mem_univ _)))
  change μ.real E ≤ _; rw [← integral_indicator_one hE_meas]
  exact (integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas) hint_R hpt).trans
    (bzFixed_expectedRatio_pow_le hp'₀ hp'₁ p hp l m)

/-- Average error probability bound for `fixedBZNoisySearchCode n p' m` under uniform prior on
`Fin n` when `0 < p' < 1 / 2` and `(p : ℝ) ≤ p'`. -/
theorem fixedBZNoisySearchCode_avgErrorProb_le (n : ℕ) [NeZero n] {p' : ℝ}
    (hp'₀ : 0 < p') (hp'₁ : p' < 1 / 2) (m : ℕ) (p : unitInterval) (hp : (p : ℝ) ≤ p') :
    (fixedBZNoisySearchCode n p' m).avgErrorProb p ≤
      (n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ m := by
  rw [NoisySearchCode.avgErrorProb_eq_sum_condErrorProb]
  calc (n : ℝ)⁻¹ * ∑ l : Fin n, (fixedBZNoisySearchCode n p' m).condErrorProb p l
    _ ≤ (n : ℝ)⁻¹ * ∑ _l : Fin n, (n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ m := by
        gcongr; exact fixedBZNoisySearchCode_condErrorProb_le n hp'₀ hp'₁ m p hp _
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * ((n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ m)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (n - 1 : ℝ) * (1 / 2 + Real.sqrt (p' * (1 - p'))) ^ m := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]

end ErrorAnalysis

/-! ### Concrete Nontrivial Fixed-Length BZ Witness -/

section Witness

/-- Concrete nontrivial witness for `fixedBZNoisySearchCode` with `n = 2`, `p = 1 / 8`,
`p' = 1 / 8`, and `m = 2`: verifies nontriviality, `IsFixedLength`, exact expected queries `2`,
the BZ exponential error bound, and strict nontriviality `< 1`. -/
theorem fixedBZNoisySearchTwo_witness :
    let p : unitInterval := ⟨1 / 8, by norm_num⟩
    let S := fixedBZNoisySearchCode 2 (1 / 8) 2
    Nontrivial (Fin 2) ∧ S.IsFixedLength ∧ S.IsFiniteExpectedQueries p ∧
      S.expectedQueries p = 2 ∧
      S.avgErrorProb p ≤ (2 - 1 : ℝ) * (1 / 2 + Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8))) ^ 2 ∧
      S.avgErrorProb p < 1 := by
  let p : unitInterval := ⟨1 / 8, by norm_num⟩
  let S := fixedBZNoisySearchCode 2 (1 / 8) 2
  have hbound : S.avgErrorProb p ≤
      (2 - 1 : ℝ) * (1 / 2 + Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8))) ^ 2 :=
    fixedBZNoisySearchCode_avgErrorProb_le 2 (by norm_num) (by norm_num) 2 p (by norm_num)
  have hsqrt : Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8)) < 3 / 8 := by
    calc Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8))
      _ < Real.sqrt ((3 / 8) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 / 8 := Real.sqrt_sq (by norm_num)
  have hpow : (2 - 1 : ℝ) * (1 / 2 + Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8))) ^ 2 < 1 := by
    have hbase : 1 / 2 + Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8)) < 7 / 8 := by linarith
    have hbase_nn : 0 ≤ 1 / 2 + Real.sqrt ((1 / 8 : ℝ) * (1 - 1 / 8)) := by
      linarith [Real.sqrt_nonneg ((1 / 8 : ℝ) * (1 - 1 / 8))]
    nlinarith
  exact ⟨inferInstance, fixedBZNoisySearchCode_isFixedLength 2 (1 / 8) 2,
    fixedBZNoisySearchCode_isFiniteExpectedQueries 2 (1 / 8) 2 p,
    fixedBZNoisySearchCode_expectedQueries 2 (1 / 8) 2 p, hbound, lt_of_le_of_lt hbound hpow⟩

end Witness

end InformationTheory
