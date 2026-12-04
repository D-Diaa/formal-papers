/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Exchangeability.Randomization

/-!
# Weighted and Clipped Conformal p-Values

This module develops weighted, unweighted, and null-clipped finite-sample conformal p-values on
arbitrary preordered and linearly ordered score spaces, proves the deterministic weighted rank
super-uniformity inequality underlying weighted conformal inference, and derives finite-sample
distributional super-uniformity of unweighted conformal p-values under coordinate exchangeability.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.weightedConformalPValue`: weighted conformal p-value comparing a test score
  against weighted calibration scores.
* `ProbabilityTheory.unweightedConformalPValue`: equal-weight specialization of
  `ProbabilityTheory.weightedConformalPValue`.
* `ProbabilityTheory.weightedClippedPValue`: null-clipped weighted conformal p-value restricting
  numerator counting to designated null calibration units.

## Main results

* `ProbabilityTheory.weightedConformalPValue_nonneg`,
  `ProbabilityTheory.weightedConformalPValue_pos`,
  `ProbabilityTheory.weightedConformalPValue_le_one`,
  `ProbabilityTheory.weightedConformalPValue_antitone_sCal`,
  `ProbabilityTheory.weightedConformalPValue_mono_sTest`,
  `ProbabilityTheory.weightedConformalPValue_comp_perm`,
  `ProbabilityTheory.weightedConformalPValue_smul`: bounds, monotonicity, permutation invariance,
  and positive scale invariance of weighted conformal p-values (with parallel properties for
  unweighted and null-clipped p-values).
* `ProbabilityTheory.weightedConformalPValue_clipped_eq_weightedClippedPValue`: exact reduction of
  weighted conformal p-values with sufficiently shifted non-null scores to null-clipped p-values.
* `ProbabilityTheory.weighted_rank_superUniform_sum_le`,
  `ProbabilityTheory.unweighted_rank_superUniform_card_le`,
  `ProbabilityTheory.weightedConformalPValue_eq_full_rank`: deterministic finite-sample weighted
  and unweighted rank super-uniformity.
* `ProbabilityTheory.measurable_weightedConformalPValue`,
  `ProbabilityTheory.measurable_unweightedConformalPValue`,
  `ProbabilityTheory.measurable_weightedClippedPValue`,
  `ProbabilityTheory.measureReal_unweightedConformalPValue_le_mul_of_isExchangeable`,
  `ProbabilityTheory.measureReal_unweightedConformalPValue_le_of_isExchangeable`,
  `ProbabilityTheory.measureReal_inter_unweightedConformalPValue_le_of_isExchangeable_restrict`:
  measurability and finite-sample exchangeable super-uniformity (including restricted measures).
* `ProbabilityTheory.exists_unweightedConformalPValue_tight_witness`: non-degenerate tightness
  witness attaining exact equality at level `1 / 2`.

## References

* S. Bates, E. J. Candès, L. Lei, Y. Romano, and M. Sesia, *Testing for outliers with conformal
  p-values*, Ann. Statist. 51 (2023), no. 1, 149–178, doi:10.1214/22-aos2244.
* Y. Jin and E. J. Candès, *Selection by prediction with conformal p-values*, J. Mach. Learn.
  Res. 24 (2023), no. 244, 1–41, doi:10.48550/arxiv.2210.01408.
* R. J. Tibshirani, R. F. Barber, E. J. Candès, and A. Ramdas, *Conformal prediction under
  covariate shift*, Advances in Neural Information Processing Systems (NeurIPS) 32 (2019),
  doi:10.48550/arxiv.1904.06019.
* G. Shafer and V. Vovk, *A tutorial on conformal prediction*, J. Mach. Learn. Res. 9 (2008),
  371–421, doi:10.48550/arxiv.0706.3188.

## Tags

conformal prediction, conformal p-value, weighted rank, exchangeability, super-uniformity
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Shared weighted-indicator ratio helpers -/

private lemma weightedIndicatorRatio_nonneg {n : ℕ} {wCal : Fin n → ℝ} {wTest : ℝ}
    (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest) (p : Fin n → Prop) [DecidablePred p] :
    0 ≤ (wTest + ∑ i : Fin n, if p i then wCal i else 0) / (wTest + ∑ i : Fin n, wCal i) :=
  div_nonneg
    (add_nonneg hwTest <|
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hwCal i; exact le_rfl])
    (add_nonneg hwTest (Finset.sum_nonneg fun i _ ↦ hwCal i))

private lemma weightedIndicatorRatio_pos {n : ℕ} {wCal : Fin n → ℝ} {wTest : ℝ}
    (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 < wTest) (p : Fin n → Prop) [DecidablePred p] :
    0 < (wTest + ∑ i : Fin n, if p i then wCal i else 0) / (wTest + ∑ i : Fin n, wCal i) :=
  div_pos
    (add_pos_of_pos_of_nonneg hwTest <|
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hwCal i; exact le_rfl])
    (add_pos_of_pos_of_nonneg hwTest (Finset.sum_nonneg fun i _ ↦ hwCal i))

private lemma weightedIndicatorRatio_le_one {n : ℕ} {wCal : Fin n → ℝ} {wTest : ℝ}
    (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest) (p : Fin n → Prop) [DecidablePred p] :
    (wTest + ∑ i : Fin n, if p i then wCal i else 0) / (wTest + ∑ i : Fin n, wCal i) ≤ 1 := by
  refine div_le_one_of_le₀ (add_le_add_right ?_ wTest)
    (add_nonneg hwTest (Finset.sum_nonneg fun i _ ↦ hwCal i))
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hwCal i]

private lemma weightedIndicatorRatio_mono {n : ℕ} {wCal : Fin n → ℝ} {wTest : ℝ}
    (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest) {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ i, p i → q i) :
    (wTest + ∑ i : Fin n, if p i then wCal i else 0) / (wTest + ∑ i : Fin n, wCal i) ≤
      (wTest + ∑ i : Fin n, if q i then wCal i else 0) / (wTest + ∑ i : Fin n, wCal i) := by
  refine div_le_div_of_nonneg_right (add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) wTest)
    (add_nonneg hwTest (Finset.sum_nonneg fun i _ ↦ hwCal i))
  by_cases hp : p i
  · simp [hp, hpq i hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> [exact hwCal i; exact le_rfl]

private lemma weightedIndicatorRatio_smul {n : ℕ} (wCal : Fin n → ℝ) (wTest : ℝ)
    (p : Fin n → Prop) [DecidablePred p] {c : ℝ} (hc : 0 < c) :
    (c * wTest + ∑ i : Fin n, if p i then c * wCal i else 0) /
        (c * wTest + ∑ i : Fin n, c * wCal i) =
      (wTest + ∑ i : Fin n, if p i then wCal i else 0) / (wTest + ∑ i : Fin n, wCal i) := by
  have hnum : c * wTest + ∑ i : Fin n, (if p i then c * wCal i else 0) =
      c * (wTest + ∑ i : Fin n, if p i then wCal i else 0) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hden : c * wTest + ∑ i : Fin n, c * wCal i = c * (wTest + ∑ i : Fin n, wCal i) := by
    rw [mul_add, Finset.mul_sum]
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-! ### Weighted, unweighted, and clipped conformal p-values -/

/-- Weighted conformal p-value comparing a test score `sTest` against calibration scores `sCal`
with calibration weights `wCal` and test weight `wTest`. -/
@[expose] noncomputable def weightedConformalPValue {n : ℕ} {α : Type*} [Preorder α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (sCal : Fin n → α) (sTest : α) : ℝ := by
  classical
  exact (wTest + ∑ i : Fin n, if sCal i ≤ sTest then wCal i else 0) /
    (wTest + ∑ i : Fin n, wCal i)

/-- Unfolding formula for `ProbabilityTheory.weightedConformalPValue`. -/
theorem weightedConformalPValue_def {n : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (sCal : Fin n → α) (sTest : α) :
    weightedConformalPValue wCal wTest sCal sTest =
      (wTest + ∑ i : Fin n, if sCal i ≤ sTest then wCal i else 0) /
        (wTest + ∑ i : Fin n, wCal i) := by
  simp only [weightedConformalPValue]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

/-- A weighted conformal p-value with nonnegative calibration and test weights is nonnegative. -/
theorem weightedConformalPValue_nonneg {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest)
    (sCal : Fin n → α) (sTest : α) :
    0 ≤ weightedConformalPValue wCal wTest sCal sTest := by
  classical
  rw [weightedConformalPValue_def]
  exact weightedIndicatorRatio_nonneg hwCal hwTest (fun i ↦ sCal i ≤ sTest)

/-- A weighted conformal p-value with nonnegative calibration weights and strictly positive test
weight is strictly positive. -/
theorem weightedConformalPValue_pos {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 < wTest)
    (sCal : Fin n → α) (sTest : α) :
    0 < weightedConformalPValue wCal wTest sCal sTest := by
  classical
  rw [weightedConformalPValue_def]
  exact weightedIndicatorRatio_pos hwCal hwTest (fun i ↦ sCal i ≤ sTest)

/-- A weighted conformal p-value with nonnegative calibration and test weights is at most `1`. -/
theorem weightedConformalPValue_le_one {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest)
    (sCal : Fin n → α) (sTest : α) :
    weightedConformalPValue wCal wTest sCal sTest ≤ 1 := by
  classical
  rw [weightedConformalPValue_def]
  exact weightedIndicatorRatio_le_one hwCal hwTest (fun i ↦ sCal i ≤ sTest)

/-- Increasing calibration scores coordinatewise cannot increase a weighted conformal p-value when
all weights are nonnegative. -/
theorem weightedConformalPValue_antitone_sCal {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest)
    {sCal₁ sCal₂ : Fin n → α} (hs : ∀ i, sCal₁ i ≤ sCal₂ i) (sTest : α) :
    weightedConformalPValue wCal wTest sCal₂ sTest ≤
      weightedConformalPValue wCal wTest sCal₁ sTest := by
  classical
  rw [weightedConformalPValue_def, weightedConformalPValue_def]
  exact weightedIndicatorRatio_mono hwCal hwTest fun i h₂ ↦ (hs i).trans h₂

/-- Increasing the test score cannot decrease a weighted conformal p-value when all weights are
nonnegative. -/
theorem weightedConformalPValue_mono_sTest {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest)
    (sCal : Fin n → α) {sTest₁ sTest₂ : α} (hs : sTest₁ ≤ sTest₂) :
    weightedConformalPValue wCal wTest sCal sTest₁ ≤
      weightedConformalPValue wCal wTest sCal sTest₂ := by
  classical
  rw [weightedConformalPValue_def, weightedConformalPValue_def]
  exact weightedIndicatorRatio_mono hwCal hwTest fun _ h₁ ↦ h₁.trans hs

/-- Simultaneously permuting the calibration weights and calibration scores leaves the weighted
conformal p-value unchanged. -/
@[simp]
theorem weightedConformalPValue_comp_perm {n : ℕ} {α : Type*} [Preorder α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (sCal : Fin n → α) (sTest : α) (σ : Equiv.Perm (Fin n)) :
    weightedConformalPValue (wCal ∘ σ) wTest (sCal ∘ σ) sTest =
      weightedConformalPValue wCal wTest sCal sTest := by
  classical
  simp only [weightedConformalPValue_def, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ if sCal i ≤ sTest then wCal i else 0), Equiv.sum_comp σ wCal]

/-- Scaling all calibration and test weights by a strictly positive constant leaves the weighted
conformal p-value unchanged. -/
theorem weightedConformalPValue_smul {n : ℕ} {α : Type*} [Preorder α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (sCal : Fin n → α) (sTest : α) {c : ℝ} (hc : 0 < c) :
    weightedConformalPValue (fun i ↦ c * wCal i) (c * wTest) sCal sTest =
      weightedConformalPValue wCal wTest sCal sTest := by
  classical
  rw [weightedConformalPValue_def, weightedConformalPValue_def]
  exact weightedIndicatorRatio_smul wCal wTest (fun i ↦ sCal i ≤ sTest) hc

/-- Unweighted conformal p-value, defined as the equal-weight specialization of
`ProbabilityTheory.weightedConformalPValue`. -/
@[expose] noncomputable def unweightedConformalPValue {n : ℕ} {α : Type*} [Preorder α]
    (sCal : Fin n → α) (sTest : α) : ℝ :=
  weightedConformalPValue (fun _ ↦ 1) 1 sCal sTest

/-- Unfolding formula for `ProbabilityTheory.unweightedConformalPValue`. -/
theorem unweightedConformalPValue_def {n : ℕ} {α : Type*} [Preorder α]
    (sCal : Fin n → α) (sTest : α) :
    unweightedConformalPValue sCal sTest = weightedConformalPValue (fun _ ↦ 1) 1 sCal sTest :=
  rfl

/-- Cardinality representation of the unweighted conformal p-value. -/
theorem unweightedConformalPValue_eq_card_div {n : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    (sCal : Fin n → α) (sTest : α) :
    unweightedConformalPValue sCal sTest =
      (1 + ((Finset.univ.filter fun i : Fin n ↦ sCal i ≤ sTest).card : ℝ)) /
        ((n : ℝ) + 1) := by
  rw [unweightedConformalPValue_def, weightedConformalPValue_def]
  simp [Finset.sum_boole, add_comm]

/-- Every unweighted conformal p-value is strictly positive. -/
theorem unweightedConformalPValue_pos {n : ℕ} {α : Type*} [Preorder α]
    (sCal : Fin n → α) (sTest : α) :
    0 < unweightedConformalPValue sCal sTest :=
  weightedConformalPValue_pos (fun _ ↦ zero_le_one) zero_lt_one sCal sTest

/-- Every unweighted conformal p-value is at most `1`. -/
theorem unweightedConformalPValue_le_one {n : ℕ} {α : Type*} [Preorder α]
    (sCal : Fin n → α) (sTest : α) :
    unweightedConformalPValue sCal sTest ≤ 1 :=
  weightedConformalPValue_le_one (fun _ ↦ zero_le_one) zero_le_one sCal sTest

/-- Permuting the calibration scores leaves the unweighted conformal p-value unchanged. -/
@[simp]
theorem unweightedConformalPValue_comp_perm {n : ℕ} {α : Type*} [Preorder α]
    (sCal : Fin n → α) (sTest : α) (σ : Equiv.Perm (Fin n)) :
    unweightedConformalPValue (sCal ∘ σ) sTest = unweightedConformalPValue sCal sTest :=
  weightedConformalPValue_comp_perm (fun _ ↦ 1) 1 sCal sTest σ

/-- Null-clipped weighted conformal p-value counting only calibration units marked as null
(`isNull i = true`) whose score does not exceed `sTest`, while retaining all calibration weights
in the denominator. -/
@[expose] noncomputable def weightedClippedPValue {n : ℕ} {α : Type*} [Preorder α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α) : ℝ := by
  classical
  exact (wTest + ∑ i : Fin n, if isNull i = true ∧ sCal i ≤ sTest then wCal i else 0) /
    (wTest + ∑ i : Fin n, wCal i)

/-- Unfolding formula for `ProbabilityTheory.weightedClippedPValue`. -/
theorem weightedClippedPValue_def {n : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α) :
    weightedClippedPValue wCal wTest isNull sCal sTest =
      (wTest + ∑ i : Fin n, if isNull i = true ∧ sCal i ≤ sTest then wCal i else 0) /
        (wTest + ∑ i : Fin n, wCal i) := by
  simp only [weightedClippedPValue]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

/-- A weighted clipped conformal p-value with nonnegative weights is nonnegative. -/
theorem weightedClippedPValue_nonneg {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest)
    (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α) :
    0 ≤ weightedClippedPValue wCal wTest isNull sCal sTest := by
  classical
  rw [weightedClippedPValue_def]
  exact weightedIndicatorRatio_nonneg hwCal hwTest (fun i ↦ isNull i = true ∧ sCal i ≤ sTest)

/-- A weighted clipped conformal p-value with nonnegative calibration weights and strictly positive
test weight is strictly positive. -/
theorem weightedClippedPValue_pos {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 < wTest)
    (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α) :
    0 < weightedClippedPValue wCal wTest isNull sCal sTest := by
  classical
  rw [weightedClippedPValue_def]
  exact weightedIndicatorRatio_pos hwCal hwTest (fun i ↦ isNull i = true ∧ sCal i ≤ sTest)

/-- A weighted clipped conformal p-value with nonnegative weights is at most `1`. -/
theorem weightedClippedPValue_le_one {n : ℕ} {α : Type*} [Preorder α]
    {wCal : Fin n → ℝ} {wTest : ℝ} (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest)
    (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α) :
    weightedClippedPValue wCal wTest isNull sCal sTest ≤ 1 := by
  classical
  rw [weightedClippedPValue_def]
  exact weightedIndicatorRatio_le_one hwCal hwTest (fun i ↦ isNull i = true ∧ sCal i ≤ sTest)

/-- Simultaneously permuting the calibration weights, null mask, and calibration scores leaves the
weighted clipped conformal p-value unchanged. -/
@[simp]
theorem weightedClippedPValue_comp_perm {n : ℕ} {α : Type*} [Preorder α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α)
    (σ : Equiv.Perm (Fin n)) :
    weightedClippedPValue (wCal ∘ σ) wTest (isNull ∘ σ) (sCal ∘ σ) sTest =
      weightedClippedPValue wCal wTest isNull sCal sTest := by
  classical
  simp only [weightedClippedPValue_def, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ if isNull i = true ∧ sCal i ≤ sTest then wCal i else 0),
    Equiv.sum_comp σ wCal]

/-- Scaling all calibration and test weights by a strictly positive constant leaves the weighted
clipped conformal p-value unchanged. -/
theorem weightedClippedPValue_smul {n : ℕ} {α : Type*} [Preorder α]
    (wCal : Fin n → ℝ) (wTest : ℝ) (isNull : Fin n → Bool) (sCal : Fin n → α) (sTest : α)
    {c : ℝ} (hc : 0 < c) :
    weightedClippedPValue (fun i ↦ c * wCal i) (c * wTest) isNull sCal sTest =
      weightedClippedPValue wCal wTest isNull sCal sTest := by
  classical
  rw [weightedClippedPValue_def, weightedClippedPValue_def]
  exact weightedIndicatorRatio_smul wCal wTest (fun i ↦ isNull i = true ∧ sCal i ≤ sTest) hc

/-- Shifting non-null calibration scores (`y i = true`) by an offset `M` large enough that
`sTest < M + sCal i` reduces the ordinary weighted conformal p-value to the null-clipped weighted
conformal p-value with null indicator `fun i ↦ !(y i)`. -/
theorem weightedConformalPValue_clipped_eq_weightedClippedPValue {n : ℕ}
    (wCal : Fin n → ℝ) (wTest : ℝ) (y : Fin n → Bool) (sCal : Fin n → ℝ) (sTest M : ℝ)
    (hM : ∀ i, y i = true → sTest < M + sCal i) :
    weightedConformalPValue wCal wTest (fun i ↦ (if y i then M else 0) + sCal i) sTest =
      weightedClippedPValue wCal wTest (fun i ↦ !(y i)) sCal sTest := by
  rw [weightedConformalPValue_def, weightedClippedPValue_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hy : y i
  · simp
  · simp [not_le.mpr (hM i hy)]

/-! ### Deterministic weighted and unweighted rank super-uniformity -/

/-- **Deterministic weighted rank super-uniformity.** For any nonnegative weights
`w : Fin (m + 1) → ℝ` with strictly positive total mass and any linearly ordered score tuple
`s : Fin (m + 1) → α`, the total relative weight of indices whose weighted lower rank is at most
`α₀ ≥ 0` is itself at most `α₀`. -/
theorem weighted_rank_superUniform_sum_le {m : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin (m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (s : Fin (m + 1) → α) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    (∑ j : Fin (m + 1),
      if (∑ i : Fin (m + 1), if s i ≤ s j then w i else 0) / (∑ i : Fin (m + 1), w i) ≤ α₀
      then w j else 0) / (∑ j : Fin (m + 1), w j) ≤ α₀ := by
  set W : ℝ := ∑ i : Fin (m + 1), w i
  set A : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦
    (∑ i : Fin (m + 1), if s i ≤ s j then w i else 0) / W ≤ α₀
  rw [← Finset.sum_filter]
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [A, hA, hα₀]
  · obtain ⟨j₀, hj₀A, hj₀max⟩ := Finset.exists_max_image A s hA
    have hj₀_bound : (∑ i : Fin (m + 1), if s i ≤ s j₀ then w i else 0) / W ≤ α₀ :=
      (Finset.mem_filter.mp hj₀A).2
    have hsum_le : ∑ j ∈ A, w j ≤ ∑ i : Fin (m + 1), if s i ≤ s j₀ then w i else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hw i)
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₀max j hj⟩
    exact (div_le_div_of_nonneg_right hsum_le hw_pos.le).trans hj₀_bound

/-- **Deterministic unweighted rank super-uniformity.** For any linearly ordered score tuple
`s : Fin (m + 1) → α` and any `α₀ ≥ 0`, the fraction of indices whose normalized lower rank is at
most `α₀` is at most `α₀`. -/
theorem unweighted_rank_superUniform_card_le {m : ℕ} {α : Type*} [LinearOrder α]
    (s : Fin (m + 1) → α) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    ((Finset.univ.filter (fun j : Fin (m + 1) ↦
      (∑ i : Fin (m + 1), if s i ≤ s j then (1 : ℝ) else 0) / ((m : ℝ) + 1) ≤ α₀)).card : ℝ) /
      ((m : ℝ) + 1) ≤ α₀ := by
  have hW : (∑ _ : Fin (m + 1), (1 : ℝ)) = (m : ℝ) + 1 := by simp
  have hW_pos : (0 : ℝ) < ∑ _ : Fin (m + 1), (1 : ℝ) := by rw [hW]; positivity
  have h := weighted_rank_superUniform_sum_le (w := fun _ : Fin (m + 1) ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) hW_pos s hα₀
  simpa only [hW, Finset.sum_boole] using h

/-- Evaluating `ProbabilityTheory.weightedConformalPValue` on the first `m` coordinates against the
last coordinate `Fin.last m` agrees with the full-tuple weighted lower rank at `Fin.last m`. -/
theorem weightedConformalPValue_eq_full_rank {m : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    (w : Fin (m + 1) → ℝ) (s : Fin (m + 1) → α) :
    weightedConformalPValue (fun i : Fin m ↦ w i.castSucc) (w (Fin.last m))
      (fun i : Fin m ↦ s i.castSucc) (s (Fin.last m)) =
      (∑ i : Fin (m + 1), if s i ≤ s (Fin.last m) then w i else 0) /
        (∑ i : Fin (m + 1), w i) := by
  rw [weightedConformalPValue_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [le_refl, ↓reduceIte, add_comm]

/-! ### Measurability and finite-sample exchangeable super-uniformity -/

/-- The weighted conformal p-value is measurable as a function of measurable calibration weights,
test weight, calibration scores, and test score. -/
@[fun_prop]
theorem measurable_weightedConformalPValue {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {wCal : Ω → Fin n → ℝ} {wTest : Ω → ℝ} {sCal : Ω → Fin n → ℝ} {sTest : Ω → ℝ}
    (hwCal : Measurable wCal) (hwTest : Measurable wTest)
    (hsCal : Measurable sCal) (hsTest : Measurable sTest) :
    Measurable (fun ω ↦ weightedConformalPValue (wCal ω) (wTest ω) (sCal ω) (sTest ω)) := by
  simp only [weightedConformalPValue_def]
  refine Measurable.div ?_ ?_
  · refine hwTest.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact Measurable.ite
      (measurableSet_le ((measurable_pi_apply i).comp hsCal) hsTest)
      ((measurable_pi_apply i).comp hwCal) measurable_const
  · exact hwTest.add (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hwCal)

/-- The unweighted conformal p-value is measurable as a function of measurable calibration scores
and test score. -/
@[fun_prop]
theorem measurable_unweightedConformalPValue {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {sCal : Ω → Fin n → ℝ} {sTest : Ω → ℝ}
    (hsCal : Measurable sCal) (hsTest : Measurable sTest) :
    Measurable (fun ω ↦ unweightedConformalPValue (sCal ω) (sTest ω)) :=
  measurable_weightedConformalPValue measurable_const measurable_const hsCal hsTest

/-- The weighted clipped conformal p-value is measurable as a function of measurable calibration
weights, test weight, boolean null indicators, calibration scores, and test score. -/
@[fun_prop]
theorem measurable_weightedClippedPValue {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {wCal : Ω → Fin n → ℝ} {wTest : Ω → ℝ} {isNull : Ω → Fin n → Bool}
    {sCal : Ω → Fin n → ℝ} {sTest : Ω → ℝ}
    (hwCal : Measurable wCal) (hwTest : Measurable wTest) (hNull : Measurable isNull)
    (hsCal : Measurable sCal) (hsTest : Measurable sTest) :
    Measurable (fun ω ↦
      weightedClippedPValue (wCal ω) (wTest ω) (isNull ω) (sCal ω) (sTest ω)) := by
  simp only [weightedClippedPValue_def]
  refine Measurable.div ?_ ?_
  · refine hwTest.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    have hset : MeasurableSet {ω | isNull ω i = true ∧ sCal ω i ≤ sTest ω} :=
      (((measurable_pi_apply i).comp hNull) (measurableSet_singleton true)).inter
        (measurableSet_le ((measurable_pi_apply i).comp hsCal) hsTest)
    exact Measurable.ite hset ((measurable_pi_apply i).comp hwCal) measurable_const
  · exact hwTest.add (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hwCal)

private lemma unweightedConformalPValue_swap_last {m : ℕ} (v : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    unweightedConformalPValue
      (fun i : Fin m ↦ v (Equiv.swap j (Fin.last m) i.castSucc))
      (v (Equiv.swap j (Fin.last m) (Fin.last m))) =
      (∑ i : Fin (m + 1), if v i ≤ v j then (1 : ℝ) else 0) / ((m : ℝ) + 1) := by
  rw [unweightedConformalPValue_def]
  have hrank := weightedConformalPValue_eq_full_rank (fun _ : Fin (m + 1) ↦ (1 : ℝ))
    (fun k ↦ v (Equiv.swap j (Fin.last m) k))
  rw [hrank, Equiv.swap_apply_right]
  have hden : (∑ _ : Fin (m + 1), (1 : ℝ)) = (m : ℝ) + 1 := by simp
  rw [hden]
  congr 1
  exact Equiv.sum_comp (Equiv.swap j (Fin.last m))
    (fun i : Fin (m + 1) ↦ if v i ≤ v j then (1 : ℝ) else 0)

/-- **Finite-measure exchangeable conformal p-value super-uniformity.** If `S : Ω → Fin (m + 1) → ℝ`
is exchangeable and almost everywhere measurable under a finite measure `μ`, then for every
`α₀ ≥ 0`, the measure of `{ω | p(ω) ≤ α₀}` is at most `α₀ * μ.real Set.univ`. -/
theorem measureReal_unweightedConformalPValue_le_mul_of_isExchangeable
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → Fin (m + 1) → ℝ} (hS_exch : IsExchangeable S μ) (hS_meas : AEMeasurable S μ)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    μ.real {ω |
      unweightedConformalPValue (fun i : Fin m ↦ S ω i.castSucc) (S ω (Fin.last m)) ≤ α₀} ≤
      α₀ * μ.real Set.univ := by
  -- Step 1: Set up the measurable sublevel event `E` and measurable representative `S'` of `S`.
  let E : Set (Fin (m + 1) → ℝ) :=
    {v | unweightedConformalPValue (fun i : Fin m ↦ v i.castSucc) (v (Fin.last m)) ≤ α₀}
  have hE : MeasurableSet E := by
    have hcal : Measurable (fun v : Fin (m + 1) → ℝ ↦ fun i : Fin m ↦ v i.castSucc) :=
      Measurable.of_eval fun i : Fin m ↦ measurable_pi_apply i.castSucc
    exact measurableSet_le
      (measurable_unweightedConformalPValue hcal (measurable_pi_apply (Fin.last m)))
      measurable_const
  let S' : Ω → Fin (m + 1) → ℝ := hS_meas.mk S
  have hS'_meas : Measurable S' := hS_meas.measurable_mk
  have hmeasA (j : Fin (m + 1)) : MeasurableSet
      {ω | (fun k ↦ S' ω (Equiv.swap j (Fin.last m) k)) ∈ E} :=
    hE.preimage (measurable_comp_perm hS'_meas (Equiv.swap j (Fin.last m)))
  -- Step 2: Average over transpositions `swap j (last m)` using exchangeability.
  have hterm (j : Fin (m + 1)) : μ.real {ω | S ω ∈ E} =
      ∫ ω, ({ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E}).indicator
        (1 : Ω → ℝ) ω ∂μ := by
    have hperm := hS_exch.measureReal_preimage_comp_perm hS_meas (Equiv.swap j (Fin.last m)) hE
    have hae : ({ω' | (fun k ↦ S ω' (Equiv.swap j (Fin.last m) k)) ∈ E} : Set Ω) =ᵐ[μ]
        {ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E} := by
      filter_upwards [hS_meas.ae_eq_mk] with ω hω
      simp [S', hω]
    rw [← hperm, measureReal_congr hae, ← integral_indicator_one (hmeasA j)]
  have hsum : ((m : ℝ) + 1) * μ.real {ω | S ω ∈ E} =
      ∫ ω, ∑ j : Fin (m + 1),
        ({ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E}).indicator
          (1 : Ω → ℝ) ω ∂μ := by
    have h1 : ((m : ℝ) + 1) * μ.real {ω | S ω ∈ E} =
        ∑ j : Fin (m + 1), ∫ ω,
          ({ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E}).indicator
            (1 : Ω → ℝ) ω ∂μ := by
      rw [← Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [h1, ← integral_finsetSum _ fun j _ ↦ show Integrable (fun ω ↦
      ({ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E}).indicator
        (1 : Ω → ℝ) ω) μ from (integrable_const (1 : ℝ)).indicator (hmeasA j)]
  -- Step 3: Bound the pointwise indicator sum by deterministic unweighted rank super-uniformity.
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hint_le : ∫ ω, ∑ j : Fin (m + 1),
      ({ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E}).indicator
        (1 : Ω → ℝ) ω ∂μ ≤
      ∫ _ : Ω, (α₀ * ((m : ℝ) + 1)) ∂μ := by
    refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun ω ↦
        Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only
      have hcard_eq : (∑ j : Fin (m + 1),
          ({ω' | (fun k ↦ S' ω' (Equiv.swap j (Fin.last m) k)) ∈ E}).indicator
            (1 : Ω → ℝ) ω) =
          ((Finset.univ.filter (fun j : Fin (m + 1) ↦
            (∑ i : Fin (m + 1), if S' ω i ≤ S' ω j then (1 : ℝ) else 0) /
              ((m : ℝ) + 1) ≤ α₀)).card : ℝ) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem : ((fun k ↦ S' ω (Equiv.swap j (Fin.last m) k)) ∈ E) ↔
            (∑ i : Fin (m + 1), if S' ω i ≤ S' ω j then (1 : ℝ) else 0) /
              ((m : ℝ) + 1) ≤ α₀ := by
          dsimp only [E]
          rw [Set.mem_ofPred_eq, unweightedConformalPValue_swap_last]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hmem]
      rw [hcard_eq]
      exact (div_le_iff₀ hm_pos).mp (unweighted_rank_superUniform_card_le (S' ω) hα₀)
  have hconst : (∫ _ : Ω, (α₀ * ((m : ℝ) + 1)) ∂μ) =
      ((m : ℝ) + 1) * (α₀ * μ.real Set.univ) := by
    rw [integral_const, smul_eq_mul]; ring
  exact le_of_mul_le_mul_left (hsum.le.trans (hint_le.trans hconst.le)) hm_pos

/-- **Finite-sample exchangeable conformal p-value super-uniformity.** Under a probability measure
`μ`, if `S : Ω → Fin (m + 1) → ℝ` is exchangeable and almost everywhere measurable, then for every
`α₀ ≥ 0`, `μ.real {ω | p(ω) ≤ α₀} ≤ α₀`. -/
theorem measureReal_unweightedConformalPValue_le_of_isExchangeable
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Fin (m + 1) → ℝ} (hS_exch : IsExchangeable S μ) (hS_meas : AEMeasurable S μ)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    μ.real {ω |
      unweightedConformalPValue (fun i : Fin m ↦ S ω i.castSucc) (S ω (Fin.last m)) ≤ α₀} ≤
      α₀ := by
  simpa using measureReal_unweightedConformalPValue_le_mul_of_isExchangeable hS_exch hS_meas hα₀

/-- **Restricted-event exchangeable conformal p-value super-uniformity.** If `S` is exchangeable
under the restricted measure `μ.restrict A` for a measurable event `A`, then
`μ.real ({ω | p(ω) ≤ α₀} ∩ A) ≤ α₀ * μ.real A`, even when `μ A = 0`. -/
theorem measureReal_inter_unweightedConformalPValue_le_of_isExchangeable_restrict
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A)
    {S : Ω → Fin (m + 1) → ℝ} (hS_exch : IsExchangeable S (μ.restrict A))
    (hS_meas : AEMeasurable S (μ.restrict A)) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    μ.real ({ω |
      unweightedConformalPValue (fun i : Fin m ↦ S ω i.castSucc) (S ω (Fin.last m)) ≤ α₀} ∩ A) ≤
      α₀ * μ.real A := by
  have h := measureReal_unweightedConformalPValue_le_mul_of_isExchangeable hS_exch hS_meas hα₀
  rwa [measureReal_def, measureReal_def, Measure.restrict_apply' hA,
    Measure.restrict_apply_univ, ← measureReal_def, ← measureReal_def] at h

/-! ### Non-degenerate tightness witness -/

/-- **Tightness witness for exchangeable conformal p-value super-uniformity.** On `Bool` with the
uniform probability measure and distinct scores `![0, 1]` and `![1, 0]` on `Fin 2`, the score tuple
is exchangeable, measurable, and attains exact equality `μ.real {ω | p(ω) ≤ 1 / 2} = 1 / 2`. -/
theorem exists_unweightedConformalPValue_tight_witness :
    ∃ (μ : Measure Bool) (S : Bool → Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ IsExchangeable S μ ∧ Measurable S ∧
        μ.real {ω |
          unweightedConformalPValue (fun i : Fin 1 ↦ S ω i.castSucc) (S ω (Fin.last 1)) ≤
            (1 / 2 : ℝ)} = 1 / 2 := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let S : Bool → Fin 2 → ℝ :=
    fun b i ↦ if b then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 0)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hmeas : Measurable S := measurable_of_finite S
  have hexch : IsExchangeable S μ := by
    intro σ
    ext s hs
    rw [Measure.map_apply (measurable_comp_perm hmeas σ) hs, Measure.map_apply hmeas hs]
    have hcases : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by revert σ; decide
    rcases hcases with rfl | rfl
    · rfl
    · have hswap (b : Bool) : (fun j : Fin 2 ↦ S b (Equiv.swap (0 : Fin 2) 1 j)) = S (!b) := by
        ext j; cases b <;> fin_cases j <;> simp [S]
      have hpre : (fun ω j ↦ S ω (Equiv.swap (0 : Fin 2) 1 j)) ⁻¹' s =
          (fun ω ↦ S (!ω)) ⁻¹' s := by
        ext b; simp [hswap b]
      simp only [μ, add_apply, smul_apply, smul_eq_mul, hpre,
        Measure.dirac_apply' _ (hs.preimage (measurable_of_finite _))]
      exact add_comm _ _
  refine ⟨μ, S, hprob, hexch, hmeas, ?_⟩
  have hset : {ω : Bool |
      unweightedConformalPValue (fun i : Fin 1 ↦ S ω i.castSucc) (S ω (Fin.last 1)) ≤
        (1 / 2 : ℝ)} = {false} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, unweightedConformalPValue_def,
      weightedConformalPValue_def, Fin.sum_univ_one]
    cases b
    · change ((1 + if (1 : ℝ) ≤ 0 then (1 : ℝ) else 0) / (1 + 1) ≤ 1 / 2) ↔ false = false
      norm_num
    · change ((1 + if (0 : ℝ) ≤ 1 then (1 : ℝ) else 0) / (1 + 1) ≤ 1 / 2) ↔ true = false
      norm_num
  rw [hset, measureReal_def]
  simp only [μ, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton false), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte, Bool.true_eq_false, smul_eq_mul, mul_one,
    mul_zero, add_zero]
  norm_num [ENNReal.toReal_div]

end ProbabilityTheory
