module

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Student's One-Sample $t$-Statistic and Efron's Self-Normalized Identity

Finite-sample statistics and Efron's (1969) self-normalized representation for Student's one-sample
$t$-statistic over arbitrary finite index sets `s : Finset ι`, building on
`ProbabilityTheory.finsetSampleMean` from `PaperLib.Statistics.Clustering.Standardization`:

- Canonical definitions `besselSampleVariance`, `selfNormalizedSum`, and `studentTStatistic`, with
  `_def` unfolding lemmas, `@[simp]`/`@[simp, grind =]` normal forms, congruence, affine/scale
  symmetries, and measurability.
- Parallel-axis decomposition (`sum_sq_sub_finsetSampleMean`), sample variance nonnegativity and
  positivity/vanishing criteria, and Cauchy–Schwarz self-normalization bounds.
- Efron's identity (`studentTStatistic_eq_selfNormalizedSum_mul_sqrt`), strict monotonicity of
  `u ↦ u / √(n - u ^ 2)` on `(-√n, √n)`, one- and two-sided threshold equivalences under
  `0 < besselSampleVariance s X`, and unconditional forward implications for `0 < x`.
- Superlevel event comparisons, self-normalized tail-bound transfers, and explicit non-vacuity and
  sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

- `ProbabilityTheory.besselSampleVariance`, `ProbabilityTheory.besselSampleVariance_def`,
  `ProbabilityTheory.selfNormalizedSum`, `ProbabilityTheory.selfNormalizedSum_def`,
  `ProbabilityTheory.studentTStatistic`, `ProbabilityTheory.studentTStatistic_def`.
- `ProbabilityTheory.sum_sub_finsetSampleMean_eq_zero`,
  `ProbabilityTheory.sum_sq_sub_finsetSampleMean`,
  `ProbabilityTheory.besselSampleVariance_nonneg`, `ProbabilityTheory.besselSampleVariance_pos_iff`,
  `ProbabilityTheory.besselSampleVariance_eq_zero_iff`,
  `ProbabilityTheory.sq_selfNormalizedSum_le_card`,
  `ProbabilityTheory.abs_selfNormalizedSum_le_sqrt_card`,
  `ProbabilityTheory.sum_sq_sub_finsetSampleMean_eq_sum_sq_mul`.
- `ProbabilityTheory.sub_sq_selfNormalizedSum_pos`,
  `ProbabilityTheory.abs_selfNormalizedSum_lt_sqrt_card`,
  `ProbabilityTheory.studentTStatistic_eq_selfNormalizedSum_mul_sqrt`,
  `ProbabilityTheory.strictMonoOn_div_sqrt_sub_sq`,
  `ProbabilityTheory.sq_mul_sqrt_div_add_sq_sub_one`,
  `ProbabilityTheory.le_studentTStatistic_iff`, `ProbabilityTheory.le_abs_studentTStatistic_iff`,
  `ProbabilityTheory.mul_sqrt_le_selfNormalizedSum_of_le_studentTStatistic`,
  `ProbabilityTheory.mul_sqrt_le_abs_selfNormalizedSum_of_le_abs_studentTStatistic`.
- `ProbabilityTheory.measurable_finsetSampleMean`,
  `ProbabilityTheory.measurable_besselSampleVariance`,
  `ProbabilityTheory.measurable_selfNormalizedSum`,
  `ProbabilityTheory.measurable_studentTStatistic`,
  `ProbabilityTheory.setOf_le_studentTStatistic_subset`,
  `ProbabilityTheory.setOf_le_abs_studentTStatistic_subset`,
  `ProbabilityTheory.setOf_le_studentTStatistic_eq`,
  `ProbabilityTheory.measureReal_studentTStatistic_ge_eq_of_ae_pos`,
  `ProbabilityTheory.measureReal_studentTStatistic_ge_le`,
  `ProbabilityTheory.measureReal_studentTStatistic_ge_le_of_selfNormalizedSum_tail`,
  `ProbabilityTheory.measureReal_abs_studentTStatistic_ge_le_of_abs_selfNormalizedSum_tail`.
- `ProbabilityTheory.studentTStatistic_witness_one_three`,
  `ProbabilityTheory.not_le_studentTStatistic_iff_const_one`,
  `ProbabilityTheory.not_le_selfNormalizedSum_of_zero_le_studentTStatistic_const_neg_one`.
-/

@[expose] public section

open Finset MeasureTheory

namespace ProbabilityTheory

/-! ### Bessel sample variance, self-normalized sum, and Student $t$-statistic -/

section BasicDefs

variable {ι : Type*}

private lemma eq_empty_or_singleton_of_card_le_one {s : Finset ι} (hs : s.card ≤ 1) :
    s = ∅ ∨ ∃ i : ι, s = {i} := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨i, Finset.ext fun j ↦ ?_⟩
    exact ⟨fun hj ↦ Finset.mem_singleton.mpr (Finset.card_le_one.mp hs j hj i hi),
      fun hj ↦ Finset.mem_singleton.mp hj ▸ hi⟩

/-- Congruence of `finsetSampleMean` for samples agreeing on `s`. -/
theorem finsetSampleMean_congr {s : Finset ι} {X Y : ι → ℝ} (h : ∀ i ∈ s, X i = Y i) :
    finsetSampleMean s X = finsetSampleMean s Y := by
  simp only [finsetSampleMean_apply, Finset.sum_congr rfl h]

/-- Negation symmetry of `finsetSampleMean`. -/
theorem finsetSampleMean_neg (s : Finset ι) (X : ι → ℝ) :
    finsetSampleMean s (fun i ↦ -X i) = -finsetSampleMean s X := by
  simp [finsetSampleMean_apply, Finset.sum_neg_distrib, neg_div]

/-- Bessel-corrected sample variance of `X : ι → ℝ` over a finite index set `s`:
`(∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2) / (s.card - 1)`. -/
noncomputable def besselSampleVariance (s : Finset ι) (X : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2) / ((s.card : ℝ) - 1)

/-- Unfolding formula for `ProbabilityTheory.besselSampleVariance`. -/
theorem besselSampleVariance_def (s : Finset ι) (X : ι → ℝ) :
    besselSampleVariance s X =
      (∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2) / ((s.card : ℝ) - 1) := rfl

/-- Self-normalized sum of `X : ι → ℝ` over a finite index set `s`:
`(∑ i ∈ s, X i) / √(∑ i ∈ s, X i ^ 2)`. -/
noncomputable def selfNormalizedSum (s : Finset ι) (X : ι → ℝ) : ℝ :=
  (∑ i ∈ s, X i) / Real.sqrt (∑ i ∈ s, X i ^ 2)

/-- Unfolding formula for `ProbabilityTheory.selfNormalizedSum`. -/
theorem selfNormalizedSum_def (s : Finset ι) (X : ι → ℝ) :
    selfNormalizedSum s X = (∑ i ∈ s, X i) / Real.sqrt (∑ i ∈ s, X i ^ 2) := rfl

/-- Student's one-sample $t$-statistic of `X : ι → ℝ` over a finite index set `s`:
`√|s| * finsetSampleMean s X / √(besselSampleVariance s X)`. -/
noncomputable def studentTStatistic (s : Finset ι) (X : ι → ℝ) : ℝ :=
  Real.sqrt (s.card : ℝ) * finsetSampleMean s X / Real.sqrt (besselSampleVariance s X)

/-- Unfolding formula for `ProbabilityTheory.studentTStatistic`. -/
theorem studentTStatistic_def (s : Finset ι) (X : ι → ℝ) :
    studentTStatistic s X =
      Real.sqrt (s.card : ℝ) * finsetSampleMean s X / Real.sqrt (besselSampleVariance s X) := rfl

@[simp, grind =]
theorem besselSampleVariance_empty (X : ι → ℝ) : besselSampleVariance ∅ X = 0 := by
  simp [besselSampleVariance_def]

@[simp, grind =]
theorem besselSampleVariance_singleton (i : ι) (X : ι → ℝ) : besselSampleVariance {i} X = 0 := by
  simp [besselSampleVariance_def]

/-- Whenever `s.card ≤ 1`, the Bessel-corrected sample variance vanishes. -/
theorem besselSampleVariance_eq_zero_of_card_le_one {s : Finset ι} (hs : s.card ≤ 1) (X : ι → ℝ) :
    besselSampleVariance s X = 0 := by
  rcases eq_empty_or_singleton_of_card_le_one hs with rfl | ⟨i, rfl⟩ <;> simp

@[simp, grind =]
theorem selfNormalizedSum_empty (X : ι → ℝ) : selfNormalizedSum ∅ X = 0 := by
  simp [selfNormalizedSum_def]

@[simp, grind =]
theorem studentTStatistic_empty (X : ι → ℝ) : studentTStatistic ∅ X = 0 := by
  simp [studentTStatistic_def]

@[simp, grind =]
theorem studentTStatistic_singleton (i : ι) (X : ι → ℝ) : studentTStatistic {i} X = 0 := by
  simp [studentTStatistic_def]

/-- Whenever `s.card ≤ 1`, Student's $t$-statistic vanishes. -/
theorem studentTStatistic_eq_zero_of_card_le_one {s : Finset ι} (hs : s.card ≤ 1) (X : ι → ℝ) :
    studentTStatistic s X = 0 := by
  simp [studentTStatistic_def, besselSampleVariance_eq_zero_of_card_le_one hs X]

/-- Whenever the Bessel-corrected sample variance vanishes, Student's $t$-statistic vanishes. -/
theorem studentTStatistic_eq_zero_of_besselSampleVariance_eq_zero {s : Finset ι} {X : ι → ℝ}
    (hvar : besselSampleVariance s X = 0) : studentTStatistic s X = 0 := by
  simp [studentTStatistic_def, hvar]

/-- Congruence of `besselSampleVariance` for samples agreeing on `s`. -/
theorem besselSampleVariance_congr {s : Finset ι} {X Y : ι → ℝ} (h : ∀ i ∈ s, X i = Y i) :
    besselSampleVariance s X = besselSampleVariance s Y := by
  simp only [besselSampleVariance_def, finsetSampleMean_congr h]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

/-- Congruence of `selfNormalizedSum` for samples agreeing on `s`. -/
theorem selfNormalizedSum_congr {s : Finset ι} {X Y : ι → ℝ} (h : ∀ i ∈ s, X i = Y i) :
    selfNormalizedSum s X = selfNormalizedSum s Y := by
  simp only [selfNormalizedSum_def, Finset.sum_congr rfl h]
  congr 2; exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

/-- Congruence of `studentTStatistic` for samples agreeing on `s`. -/
theorem studentTStatistic_congr {s : Finset ι} {X Y : ι → ℝ} (h : ∀ i ∈ s, X i = Y i) :
    studentTStatistic s X = studentTStatistic s Y := by
  simp only [studentTStatistic_def, finsetSampleMean_congr h, besselSampleVariance_congr h]

@[simp]
theorem besselSampleVariance_const (s : Finset ι) (c : ℝ) :
    besselSampleVariance s (fun _ ↦ c) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [besselSampleVariance_def, finsetSampleMean_const hs]
    simp

@[simp]
theorem besselSampleVariance_neg (s : Finset ι) (X : ι → ℝ) :
    besselSampleVariance s (fun i ↦ -X i) = besselSampleVariance s X := by
  simp only [besselSampleVariance_def, finsetSampleMean_neg]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic homogeneity of `besselSampleVariance` under scalar multiplication. -/
theorem besselSampleVariance_const_mul (s : Finset ι) (c : ℝ) (X : ι → ℝ) :
    besselSampleVariance s (fun i ↦ c * X i) = c ^ 2 * besselSampleVariance s X := by
  simp only [besselSampleVariance_def, finsetSampleMean_const_mul]
  have hsum : ∑ i ∈ s, (c * X i - c * finsetSampleMean s X) ^ 2 =
      c ^ 2 * ∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, mul_div_assoc]

/-- Translation invariance of `besselSampleVariance` on a nonempty finite set. -/
theorem besselSampleVariance_add_const {s : Finset ι} (hs : s.Nonempty) (X : ι → ℝ) (c : ℝ) :
    besselSampleVariance s (fun i ↦ X i + c) = besselSampleVariance s X := by
  simp only [besselSampleVariance_def, finsetSampleMean_add_const hs]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem selfNormalizedSum_neg (s : Finset ι) (X : ι → ℝ) :
    selfNormalizedSum s (fun i ↦ -X i) = -selfNormalizedSum s X := by
  simp [selfNormalizedSum_def, Finset.sum_neg_distrib, neg_div]

/-- Positive scale invariance of `selfNormalizedSum`. -/
theorem selfNormalizedSum_const_mul_of_pos (s : Finset ι) {c : ℝ} (hc : 0 < c) (X : ι → ℝ) :
    selfNormalizedSum s (fun i ↦ c * X i) = selfNormalizedSum s X := by
  simp only [selfNormalizedSum_def, ← Finset.mul_sum]
  have hsq : ∑ i ∈ s, (c * X i) ^ 2 = c ^ 2 * ∑ i ∈ s, X i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- For a strictly positive constant sample `c > 0`, `selfNormalizedSum s (fun _ ↦ c) = √|s|`. -/
theorem selfNormalizedSum_const_of_pos (s : Finset ι) {c : ℝ} (hc : 0 < c) :
    selfNormalizedSum s (fun _ ↦ c) = Real.sqrt (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    simp only [selfNormalizedSum_def, Finset.sum_const, nsmul_eq_mul]
    rw [Real.sqrt_mul hpos.le, Real.sqrt_sq hc.le, mul_div_mul_right _ _ hc.ne', Real.div_sqrt]

@[simp]
theorem studentTStatistic_neg (s : Finset ι) (X : ι → ℝ) :
    studentTStatistic s (fun i ↦ -X i) = -studentTStatistic s X := by
  simp [studentTStatistic_def, neg_div]

@[simp]
theorem studentTStatistic_const (s : Finset ι) (c : ℝ) :
    studentTStatistic s (fun _ ↦ c) = 0 := by
  simp [studentTStatistic_def]

/-- Positive scale invariance of `studentTStatistic`. -/
theorem studentTStatistic_const_mul_of_pos (s : Finset ι) {c : ℝ} (hc : 0 < c) (X : ι → ℝ) :
    studentTStatistic s (fun i ↦ c * X i) = studentTStatistic s X := by
  simp only [studentTStatistic_def, finsetSampleMean_const_mul, besselSampleVariance_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    show Real.sqrt (s.card : ℝ) * (c * finsetSampleMean s X) =
      c * (Real.sqrt (s.card : ℝ) * finsetSampleMean s X) by ring,
    mul_div_mul_left _ _ hc.ne']

end BasicDefs

/-! ### Parallel-axis decomposition, variance characterization, and Cauchy–Schwarz -/

section AlgebraicIdentities

variable {ι : Type*}

/-- Centered deviations from the sample mean sum to zero on any nonempty finite index set. -/
theorem sum_sub_finsetSampleMean_eq_zero {s : Finset ι} (hs : s.Nonempty) (X : ι → ℝ) :
    ∑ i ∈ s, (X i - finsetSampleMean s X) = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, finsetSampleMean_apply,
    mul_div_cancel₀ _ hcard, sub_self]

/-- Parallel-axis identity:
`∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 = (∑ i ∈ s, X i ^ 2) - (∑ i ∈ s, X i) ^ 2 / s.card`. -/
theorem sum_sq_sub_finsetSampleMean (s : Finset ι) (X : ι → ℝ) :
    ∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 =
      (∑ i ∈ s, X i ^ 2) - (∑ i ∈ s, X i) ^ 2 / (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    have hexp : ∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 =
        (∑ i ∈ s, X i ^ 2) - 2 * finsetSampleMean s X * (∑ i ∈ s, X i) +
          (s.card : ℝ) * finsetSampleMean s X ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ show (X i - finsetSampleMean s X) ^ 2 =
          X i ^ 2 - 2 * finsetSampleMean s X * X i + finsetSampleMean s X ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
    rw [hexp, finsetSampleMean_apply]; field_simp [hcard]; ring

/-- For `2 ≤ s.card`, the Bessel-corrected sample variance is nonnegative. -/
theorem besselSampleVariance_nonneg {s : Finset ι} (hs : 2 ≤ s.card) (X : ι → ℝ) :
    0 ≤ besselSampleVariance s X := by
  have hden : (0 : ℝ) < (s.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hden.le

/-- For `2 ≤ s.card`, `0 < besselSampleVariance s X` iff the centered sum of squares is positive. -/
theorem besselSampleVariance_pos_iff {s : Finset ι} (hs : 2 ≤ s.card) (X : ι → ℝ) :
    0 < besselSampleVariance s X ↔ 0 < ∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 := by
  have hden : (0 : ℝ) < (s.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
  rw [besselSampleVariance_def, div_pos_iff_of_pos_right hden]

/-- For `2 ≤ s.card`, `besselSampleVariance s X = 0 ↔ ∀ i ∈ s, X i = finsetSampleMean s X`. -/
theorem besselSampleVariance_eq_zero_iff {s : Finset ι} (hs : 2 ≤ s.card) (X : ι → ℝ) :
    besselSampleVariance s X = 0 ↔ ∀ i ∈ s, X i = finsetSampleMean s X := by
  have hden : (s.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
  rw [besselSampleVariance_def, div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Cauchy–Schwarz bound for the squared self-normalized sum:
`selfNormalizedSum s X ^ 2 ≤ s.card`. -/
theorem sq_selfNormalizedSum_le_card (s : Finset ι) (X : ι → ℝ) :
    selfNormalizedSum s X ^ 2 ≤ (s.card : ℝ) := by
  rw [selfNormalizedSum_def, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (X i))]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg (X i)) with h0 | hpos
  · rw [← h0, div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ hpos]; exact sq_sum_le_card_mul_sum_sq

/-- Cauchy–Schwarz bound for the self-normalized sum: `|selfNormalizedSum s X| ≤ √|s|`. -/
theorem abs_selfNormalizedSum_le_sqrt_card (s : Finset ι) (X : ι → ℝ) :
    |selfNormalizedSum s X| ≤ Real.sqrt (s.card : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_selfNormalizedSum_le_card s X)

/-- Identity expressing `∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2` via `∑ i ∈ s, X i ^ 2` and
`selfNormalizedSum s X`. -/
theorem sum_sq_sub_finsetSampleMean_eq_sum_sq_mul (s : Finset ι) (X : ι → ℝ) :
    ∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 =
      (∑ i ∈ s, X i ^ 2) * ((s.card : ℝ) - selfNormalizedSum s X ^ 2) / (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    have hQnonneg : 0 ≤ ∑ i ∈ s, X i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hQnonneg with hQ0 | hQpos
    · have hX0 : ∀ i ∈ s, X i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (X j))).mp hQ0.symm i hi)
      rw [← hQ0, zero_mul, zero_div, sum_sq_sub_finsetSampleMean, ← hQ0,
        Finset.sum_eq_zero hX0, zero_pow two_ne_zero, zero_div, sub_self]
    · rw [sum_sq_sub_finsetSampleMean, selfNormalizedSum_def, div_pow, Real.sq_sqrt hQnonneg]
      field_simp [hcard, hQpos.ne']

end AlgebraicIdentities

/-! ### Efron's self-normalized identity and threshold equivalences -/

section EfronIdentity

variable {ι : Type*}

/-- If `2 ≤ s.card` and `0 < besselSampleVariance s X`, then
`0 < (s.card : ℝ) - selfNormalizedSum s X ^ 2`. -/
theorem sub_sq_selfNormalizedSum_pos {s : Finset ι} (hs : 2 ≤ s.card) {X : ι → ℝ}
    (hvar : 0 < besselSampleVariance s X) :
    0 < (s.card : ℝ) - selfNormalizedSum s X ^ 2 := by
  have hss := (besselSampleVariance_pos_iff hs X).mp hvar
  rw [sum_sq_sub_finsetSampleMean_eq_sum_sq_mul] at hss
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (by omega)
  have hQ : 0 ≤ ∑ i ∈ s, X i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnum := (div_pos_iff_of_pos_right hcard).mp hss
  rcases eq_or_lt_of_le hQ with hQ0 | hQpos
  · rw [← hQ0, zero_mul] at hnum; exact (lt_irrefl 0 hnum).elim
  · exact (mul_pos_iff_of_pos_left hQpos).mp hnum

/-- If `2 ≤ s.card` and `0 < besselSampleVariance s X`, then `|selfNormalizedSum s X| < √|s|`. -/
theorem abs_selfNormalizedSum_lt_sqrt_card {s : Finset ι} (hs : 2 ≤ s.card) {X : ι → ℝ}
    (hvar : 0 < besselSampleVariance s X) :
    |selfNormalizedSum s X| < Real.sqrt (s.card : ℝ) := by
  have hsub := sub_sq_selfNormalizedSum_pos hs hvar
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- **Efron's (1969) self-normalized identity**: for every finite index set `s` and real sample
`X : ι → ℝ`,
`studentTStatistic s X = selfNormalizedSum s X * √((|s| - 1) / (|s| - selfNormalizedSum s X ^ 2))`.
-/
theorem studentTStatistic_eq_selfNormalizedSum_mul_sqrt (s : Finset ι) (X : ι → ℝ) :
    studentTStatistic s X =
      selfNormalizedSum s X *
        Real.sqrt (((s.card : ℝ) - 1) / ((s.card : ℝ) - selfNormalizedSum s X ^ 2)) := by
  by_cases hs : 2 ≤ s.card
  · have hn1 : (0 : ℝ) < (s.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
    have hn : (0 : ℝ) < s.card := by linarith
    have hQnonneg : 0 ≤ ∑ i ∈ s, X i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le (besselSampleVariance_nonneg hs X) with hvar0 | hvarpos
    · have hvar0' : besselSampleVariance s X = 0 := hvar0.symm
      rw [studentTStatistic_eq_zero_of_besselSampleVariance_eq_zero hvar0']
      have hss0 : ∑ i ∈ s, (X i - finsetSampleMean s X) ^ 2 = 0 := by
        rw [besselSampleVariance_def, div_eq_zero_iff] at hvar0'; exact hvar0'.resolve_right hn1.ne'
      rw [sum_sq_sub_finsetSampleMean_eq_sum_sq_mul, div_eq_zero_iff] at hss0
      rcases mul_eq_zero.mp (hss0.resolve_right hn.ne') with hQ0 | hsub0
      · have hX0 : ∀ i ∈ s, X i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (X j))).mp hQ0 i hi)
        simp [selfNormalizedSum_def, Finset.sum_eq_zero hX0]
      · simp [hsub0]
    · have hsub := sub_sq_selfNormalizedSum_pos hs hvarpos
      have hss := (besselSampleVariance_pos_iff hs X).mp hvarpos
      have hQpos : 0 < ∑ i ∈ s, X i ^ 2 := by
        rcases eq_or_lt_of_le hQnonneg with hQ0 | hQpos
        · rw [sum_sq_sub_finsetSampleMean_eq_sum_sq_mul, ← hQ0, zero_mul, zero_div] at hss
          exact (lt_irrefl 0 hss).elim
        · exact hQpos
      have hsqQ : Real.sqrt (∑ i ∈ s, X i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
      have hsum_eq : ∑ i ∈ s, X i = selfNormalizedSum s X * Real.sqrt (∑ i ∈ s, X i ^ 2) := by
        rw [selfNormalizedSum_def, div_mul_cancel₀ _ hsqQ]
      have hvar_eq : besselSampleVariance s X =
          (∑ i ∈ s, X i ^ 2) * ((s.card : ℝ) - selfNormalizedSum s X ^ 2) /
            ((s.card : ℝ) * ((s.card : ℝ) - 1)) := by
        rw [besselSampleVariance_def, sum_sq_sub_finsetSampleMean_eq_sum_sq_mul, div_div]
      rw [studentTStatistic_def, finsetSampleMean_apply, hsum_eq, hvar_eq,
        Real.sqrt_div (mul_nonneg hQnonneg hsub.le), Real.sqrt_mul hQnonneg, Real.sqrt_mul hn.le,
        Real.sqrt_div hn1.le]
      have hsqn : Real.sqrt (s.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
      have hsqsub : Real.sqrt ((s.card : ℝ) - selfNormalizedSum s X ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr hsub).ne'
      have hsqn1 : Real.sqrt ((s.card : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
      field_simp [hsqn, hsqQ, hsqsub, hsqn1, hn.ne']
      rw [Real.sq_sqrt hn.le]
      ring
  · rcases eq_empty_or_singleton_of_card_le_one (by omega : s.card ≤ 1) with rfl | ⟨i, rfl⟩ <;> simp

private lemma sub_sq_pos_of_mem_Ioo {n u : ℝ} (hn : 0 ≤ n)
    (hu : u ∈ Set.Ioo (-Real.sqrt n) (Real.sqrt n)) : 0 < n - u ^ 2 := by
  have hsq : u ^ 2 < n := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ < Real.sqrt n ^ 2 := pow_lt_pow_left₀ (abs_lt.mpr hu) (abs_nonneg u) two_ne_zero
      _ = n := Real.sq_sqrt hn
  linarith

/-- For any `n > 0`, the map `u ↦ u / √(n - u ^ 2)` is strictly increasing on `(-√n, √n)`. -/
theorem strictMonoOn_div_sqrt_sub_sq {n : ℝ} (hn : 0 < n) :
    StrictMonoOn (fun u : ℝ ↦ u / Real.sqrt (n - u ^ 2))
      (Set.Ioo (-Real.sqrt n) (Real.sqrt n)) := by
  have h_pos : ∀ {u v : ℝ}, 0 ≤ u → u < v → v < Real.sqrt n →
      u / Real.sqrt (n - u ^ 2) < v / Real.sqrt (n - v ^ 2) := by
    intro u v hu0 huv hv
    have hsub_v := sub_sq_pos_of_mem_Ioo hn.le ⟨by linarith [Real.sqrt_pos.mpr hn], hv⟩
    have hsq_lt : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu0 two_ne_zero
    calc u / Real.sqrt (n - u ^ 2) ≤ u / Real.sqrt (n - v ^ 2) :=
          div_le_div_of_nonneg_left hu0 (Real.sqrt_pos.mpr hsub_v) (Real.sqrt_le_sqrt (by linarith))
      _ < v / Real.sqrt (n - v ^ 2) :=
          div_lt_div_of_pos_right huv (Real.sqrt_pos.mpr hsub_v)
  intro u hu v hv huv
  rcases le_or_gt 0 u with hu0 | hu_neg
  · exact h_pos hu0 huv hv.2
  · rcases le_or_gt 0 v with hv0 | hv_neg
    · exact (div_neg_of_neg_of_pos hu_neg (Real.sqrt_pos.mpr (sub_sq_pos_of_mem_Ioo hn.le hu)))
        |>.trans_le (div_nonneg hv0 (Real.sqrt_nonneg _))
    · have hneg := h_pos (u := -v) (v := -u) (by linarith) (by linarith) (by linarith [hu.1])
      simp only [neg_sq, neg_div] at hneg; linarith

private lemma efron_threshold_mem_Ioo {n : ℝ} (hn : 1 < n) (x : ℝ) :
    x * Real.sqrt (n / (n + x ^ 2 - 1)) ∈ Set.Ioo (-Real.sqrt n) (Real.sqrt n) := by
  have hden : 0 < n + x ^ 2 - 1 := by nlinarith [sq_nonneg x]
  have hsq : (x * Real.sqrt (n / (n + x ^ 2 - 1))) ^ 2 < n := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden.le), mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [sq_nonneg x]
  exact abs_lt.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq)

private lemma efron_map_threshold_eq {n : ℝ} (hn : 1 < n) (x : ℝ) :
    (x * Real.sqrt (n / (n + x ^ 2 - 1))) *
      Real.sqrt ((n - 1) / (n - (x * Real.sqrt (n / (n + x ^ 2 - 1))) ^ 2)) = x := by
  have hden : 0 < n + x ^ 2 - 1 := by nlinarith [sq_nonneg x]
  have hn0 : 0 < n := by linarith
  have hsq : (x * Real.sqrt (n / (n + x ^ 2 - 1))) ^ 2 = x ^ 2 * n / (n + x ^ 2 - 1) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hn0.le hden.le), mul_div_assoc]
  have hsub : n - (x * Real.sqrt (n / (n + x ^ 2 - 1))) ^ 2 = n * (n - 1) / (n + x ^ 2 - 1) := by
    rw [hsq]; field_simp [hden.ne']; ring
  have hquot : (n - 1) / (n - (x * Real.sqrt (n / (n + x ^ 2 - 1))) ^ 2) =
      (n + x ^ 2 - 1) / n := by
    rw [hsub]
    have hn1 : n - 1 ≠ 0 := by linarith
    field_simp [hden.ne', hn0.ne', hn1]
  rw [hquot, mul_assoc, ← Real.sqrt_mul (div_nonneg hn0.le hden.le),
    show n / (n + x ^ 2 - 1) * ((n + x ^ 2 - 1) / n) = 1 by field_simp [hden.ne', hn0.ne'],
    Real.sqrt_one, mul_one]

/-- Algebraic simplification of the squared Efron threshold for `2 ≤ s.card`. -/
theorem sq_mul_sqrt_div_add_sq_sub_one {s : Finset ι} (hs : 2 ≤ s.card) (x : ℝ) :
    (x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1))) ^ 2 =
      (s.card : ℝ) * x ^ 2 / ((s.card : ℝ) + x ^ 2 - 1) := by
  have hn : (1 : ℝ) < (s.card : ℝ) := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
  have hden : 0 < (s.card : ℝ) + x ^ 2 - 1 := by nlinarith [sq_nonneg x]
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden.le)]; ring

/-- **One-sided Efron threshold equivalence**: when `2 ≤ s.card` and
`0 < besselSampleVariance s X`, for every `x : ℝ`,
`x ≤ studentTStatistic s X ↔ x * √(|s| / (|s| + x ^ 2 - 1)) ≤ selfNormalizedSum s X`. -/
theorem le_studentTStatistic_iff {s : Finset ι} (hs : 2 ≤ s.card) {X : ι → ℝ}
    (hvar : 0 < besselSampleVariance s X) (x : ℝ) :
    x ≤ studentTStatistic s X ↔
      x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤ selfNormalizedSum s X := by
  have hn1 : (1 : ℝ) < (s.card : ℝ) := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
  have hn : (0 : ℝ) < s.card := by linarith
  have hsqn1 : 0 < Real.sqrt ((s.card : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  set u := selfNormalizedSum s X
  set v := x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1))
  have hT_eq : studentTStatistic s X =
      Real.sqrt ((s.card : ℝ) - 1) * (u / Real.sqrt ((s.card : ℝ) - u ^ 2)) := by
    rw [studentTStatistic_eq_selfNormalizedSum_mul_sqrt,
      Real.sqrt_div (by linarith : (0 : ℝ) ≤ (s.card : ℝ) - 1)]; ring
  have hx_eq : x =
      Real.sqrt ((s.card : ℝ) - 1) * (v / Real.sqrt ((s.card : ℝ) - v ^ 2)) := by
    have h := efron_map_threshold_eq hn1 x
    rw [Real.sqrt_div (by linarith : (0 : ℝ) ≤ (s.card : ℝ) - 1)] at h
    linarith [show v * (Real.sqrt ((s.card : ℝ) - 1) / Real.sqrt ((s.card : ℝ) - v ^ 2)) =
      Real.sqrt ((s.card : ℝ) - 1) * (v / Real.sqrt ((s.card : ℝ) - v ^ 2)) by ring]
  rw [hT_eq, hx_eq, mul_le_mul_iff_right₀ hsqn1]
  exact (strictMonoOn_div_sqrt_sub_sq hn).le_iff_le
    (efron_threshold_mem_Ioo hn1 x) (abs_lt.mp (abs_selfNormalizedSum_lt_sqrt_card hs hvar))

/-- **Two-sided Efron threshold equivalence**: when `2 ≤ s.card` and
`0 < besselSampleVariance s X`, for every `x : ℝ`,
`x ≤ |studentTStatistic s X| ↔ x * √(|s| / (|s| + x ^ 2 - 1)) ≤ |selfNormalizedSum s X|`. -/
theorem le_abs_studentTStatistic_iff {s : Finset ι} (hs : 2 ≤ s.card) {X : ι → ℝ}
    (hvar : 0 < besselSampleVariance s X) (x : ℝ) :
    x ≤ |studentTStatistic s X| ↔
      x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤ |selfNormalizedSum s X| := by
  have hvar_neg : 0 < besselSampleVariance s (fun i ↦ -X i) := by
    simpa [besselSampleVariance_neg] using hvar
  rw [le_abs, le_abs, le_studentTStatistic_iff hs hvar x,
    show -studentTStatistic s X = studentTStatistic s (fun i ↦ -X i) by simp,
    le_studentTStatistic_iff hs hvar_neg x, selfNormalizedSum_neg]

/-- **Unconditional one-sided Efron implication**: for every finite index set `s`, every sample
`X : ι → ℝ` (without assuming `0 < besselSampleVariance s X`), and every `x > 0`,
`x ≤ studentTStatistic s X` implies `x * √(|s| / (|s| + x ^ 2 - 1)) ≤ selfNormalizedSum s X`. -/
theorem mul_sqrt_le_selfNormalizedSum_of_le_studentTStatistic (s : Finset ι) (X : ι → ℝ)
    {x : ℝ} (hx : 0 < x) (hT : x ≤ studentTStatistic s X) :
    x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤ selfNormalizedSum s X := by
  by_cases hs : 2 ≤ s.card
  · have hTne : studentTStatistic s X ≠ 0 := (hx.trans_le hT).ne'
    have hvar : 0 < besselSampleVariance s X := by
      rcases eq_or_lt_of_le (besselSampleVariance_nonneg hs X) with h0 | hpos
      · exact absurd (studentTStatistic_eq_zero_of_besselSampleVariance_eq_zero h0.symm) hTne
      · exact hpos
    exact (le_studentTStatistic_iff hs hvar x).mp hT
  · have hT0 := studentTStatistic_eq_zero_of_card_le_one (s := s) (by omega) X
    linarith

/-- **Unconditional two-sided Efron implication**: for every finite index set `s`, every sample
`X : ι → ℝ` (without assuming `0 < besselSampleVariance s X`), and every `x > 0`,
`x ≤ |studentTStatistic s X|` implies
`x * √(|s| / (|s| + x ^ 2 - 1)) ≤ |selfNormalizedSum s X|`. -/
theorem mul_sqrt_le_abs_selfNormalizedSum_of_le_abs_studentTStatistic (s : Finset ι) (X : ι → ℝ)
    {x : ℝ} (hx : 0 < x) (hT : x ≤ |studentTStatistic s X|) :
    x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤ |selfNormalizedSum s X| := by
  rcases le_abs.mp hT with hpos | hneg
  · exact (mul_sqrt_le_selfNormalizedSum_of_le_studentTStatistic s X hx hpos).trans (le_abs_self _)
  · have hT' : x ≤ studentTStatistic s (fun i ↦ -X i) := by simpa using hneg
    have hU' := mul_sqrt_le_selfNormalizedSum_of_le_studentTStatistic s (fun i ↦ -X i) hx hT'
    rw [selfNormalizedSum_neg] at hU'
    exact hU'.trans (neg_le_abs _)

end EfronIdentity

/-! ### Superlevel event comparisons, measurability, and tail-bound transfer -/

section EventComparison

variable {Ω ι : Type*}

/-- Unconditional one-sided superlevel event inclusion for `x > 0`. -/
theorem setOf_le_studentTStatistic_subset (s : Finset ι) (X : ι → Ω → ℝ) {x : ℝ} (hx : 0 < x) :
    {ω : Ω | x ≤ studentTStatistic s (fun i ↦ X i ω)} ⊆
      {ω : Ω | x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤
        selfNormalizedSum s (fun i ↦ X i ω)} :=
  fun ω hω ↦ mul_sqrt_le_selfNormalizedSum_of_le_studentTStatistic s (fun i ↦ X i ω) hx hω

/-- Unconditional two-sided superlevel event inclusion for `x > 0`. -/
theorem setOf_le_abs_studentTStatistic_subset (s : Finset ι) (X : ι → Ω → ℝ)
    {x : ℝ} (hx : 0 < x) :
    {ω : Ω | x ≤ |studentTStatistic s (fun i ↦ X i ω)|} ⊆
      {ω : Ω | x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤
        |selfNormalizedSum s (fun i ↦ X i ω)|} :=
  fun ω hω ↦ mul_sqrt_le_abs_selfNormalizedSum_of_le_abs_studentTStatistic s (fun i ↦ X i ω) hx hω

/-- Exact superlevel event equality when `2 ≤ s.card` and sample variance is everywhere positive. -/
theorem setOf_le_studentTStatistic_eq {s : Finset ι} (hs : 2 ≤ s.card) {X : ι → Ω → ℝ}
    (hvar : ∀ ω, 0 < besselSampleVariance s (fun i ↦ X i ω)) (x : ℝ) :
    {ω : Ω | x ≤ studentTStatistic s (fun i ↦ X i ω)} =
      {ω : Ω | x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤
        selfNormalizedSum s (fun i ↦ X i ω)} :=
  Set.ext fun ω ↦ le_studentTStatistic_iff hs (hvar ω) x

end EventComparison

section MeasurabilityAndTails

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma efron_threshold_pos {s : Finset ι} (hs : 2 ≤ s.card) {x : ℝ} (hx : 0 < x) :
    0 < x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) := by
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (s.card : ℝ) + x ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; nlinarith [sq_nonneg x]
  exact mul_pos hx (Real.sqrt_pos.mpr (div_pos hn hden))

/-- Measurability of `finsetSampleMean s (fun i ↦ X i ω)` in `ω`. -/
theorem measurable_finsetSampleMean {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ finsetSampleMean s (fun i ↦ X i ω)) := by
  simpa only [finsetSampleMean_apply] using (Finset.measurable_sum s hX).div_const (s.card : ℝ)

/-- Measurability of `besselSampleVariance s (fun i ↦ X i ω)` in `ω`. -/
theorem measurable_besselSampleVariance {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ besselSampleVariance s (fun i ↦ X i ω)) := by
  have hmean := measurable_finsetSampleMean hX
  have hsum : Measurable (fun ω ↦ ∑ i ∈ s, (X i ω - finsetSampleMean s (fun j ↦ X j ω)) ^ 2) :=
    Finset.measurable_sum s fun i hi ↦ ((hX i hi).sub hmean).pow_const 2
  simpa only [besselSampleVariance_def] using hsum.div_const ((s.card : ℝ) - 1)

/-- Measurability of `selfNormalizedSum s (fun i ↦ X i ω)` in `ω`. -/
theorem measurable_selfNormalizedSum {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ selfNormalizedSum s (fun i ↦ X i ω)) := by
  have hnum := Finset.measurable_sum s hX
  have hden : Measurable (fun ω ↦ Real.sqrt (∑ i ∈ s, X i ω ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum s fun i hi ↦ (hX i hi).pow_const 2)
  exact hnum.div hden

/-- Measurability of `studentTStatistic s (fun i ↦ X i ω)` in `ω`. -/
theorem measurable_studentTStatistic {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ studentTStatistic s (fun i ↦ X i ω)) := by
  have hnum := (measurable_finsetSampleMean hX).const_mul (Real.sqrt (s.card : ℝ))
  have hden := Real.continuous_sqrt.measurable.comp (measurable_besselSampleVariance hX)
  exact hnum.div hden

/-- On any measure space `(Ω, P)`, if `2 ≤ s.card` and sample variance is positive
`P`-almost everywhere, then the one-sided superlevel events have equal real measure for all `x`. -/
theorem measureReal_studentTStatistic_ge_eq_of_ae_pos {P : Measure Ω} {s : Finset ι}
    (hs : 2 ≤ s.card) {X : ι → Ω → ℝ}
    (hvar : ∀ᵐ ω ∂P, 0 < besselSampleVariance s (fun i ↦ X i ω)) (x : ℝ) :
    P.real {ω | x ≤ studentTStatistic s (fun i ↦ X i ω)} =
      P.real {ω | x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤
        selfNormalizedSum s (fun i ↦ X i ω)} := by
  rw [measureReal_def, measureReal_def]
  refine congr_arg ENNReal.toReal (measure_congr ?_)
  filter_upwards [hvar] with ω hω
  exact le_studentTStatistic_iff hs hω x

/-- Unconditional joint upper-tail probability comparison for `x > 0` and any side event `A`. -/
theorem measureReal_studentTStatistic_ge_le {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) (X : ι → Ω → ℝ) (A : Set Ω) {x : ℝ} (hx : 0 < x) :
    P.real ({ω | x ≤ studentTStatistic s (fun i ↦ X i ω)} ∩ A) ≤
      P.real ({ω | x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1)) ≤
        selfNormalizedSum s (fun i ↦ X i ω)} ∩ A) :=
  measureReal_mono (Set.inter_subset_inter_left A (setOf_le_studentTStatistic_subset s X hx))

/-- Transfer of any one-sided self-normalized tail bound `f` to Student's $t$-statistic for
`2 ≤ s.card` and `x > 0`. -/
theorem measureReal_studentTStatistic_ge_le_of_selfNormalizedSum_tail
    {P : Measure Ω} [IsFiniteMeasure P] {s : Finset ι} (hs : 2 ≤ s.card) (X : ι → Ω → ℝ)
    {f : ℝ → ℝ} (htail : ∀ t > 0, P.real {ω | t ≤ selfNormalizedSum s (fun i ↦ X i ω)} ≤ f t)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | x ≤ studentTStatistic s (fun i ↦ X i ω)} ≤
      f (x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1))) :=
  (measureReal_mono (setOf_le_studentTStatistic_subset s X hx)).trans
    (htail _ (efron_threshold_pos hs hx))

/-- Transfer of any two-sided self-normalized tail bound `f` to `|studentTStatistic s X|` for
`2 ≤ s.card` and `x > 0`. -/
theorem measureReal_abs_studentTStatistic_ge_le_of_abs_selfNormalizedSum_tail
    {P : Measure Ω} [IsFiniteMeasure P] {s : Finset ι} (hs : 2 ≤ s.card) (X : ι → Ω → ℝ)
    {f : ℝ → ℝ}
    (htail : ∀ t > 0, P.real {ω | t ≤ |selfNormalizedSum s (fun i ↦ X i ω)|} ≤ f t)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | x ≤ |studentTStatistic s (fun i ↦ X i ω)|} ≤
      f (x * Real.sqrt ((s.card : ℝ) / ((s.card : ℝ) + x ^ 2 - 1))) :=
  (measureReal_mono (setOf_le_abs_studentTStatistic_subset s X hx)).trans
    (htail _ (efron_threshold_pos hs hx))

end MeasurabilityAndTails

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active non-vacuity witness on `Fin 2 → ℝ`: for `X = ![1, 3]`, `finsetSampleMean = 2`,
`besselSampleVariance = 2 > 0`, `selfNormalizedSum = 4 / √10`, `studentTStatistic = 2`, and
Efron's self-normalized identity holds explicitly. -/
theorem studentTStatistic_witness_one_three :
    let X : Fin 2 → ℝ := ![1, 3]
    finsetSampleMean Finset.univ X = 2 ∧
      besselSampleVariance Finset.univ X = 2 ∧
      selfNormalizedSum Finset.univ X = 4 / Real.sqrt 10 ∧
      studentTStatistic Finset.univ X = 2 ∧
      studentTStatistic Finset.univ X =
        selfNormalizedSum Finset.univ X *
          Real.sqrt ((2 - 1 : ℝ) / (2 - selfNormalizedSum Finset.univ X ^ 2)) := by
  intro X
  have hmean : finsetSampleMean Finset.univ X = 2 := by
    simp only [finsetSampleMean_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hvar : besselSampleVariance Finset.univ X = 2 := by
    rw [besselSampleVariance_def, hmean]
    simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hU : selfNormalizedSum Finset.univ X = 4 / Real.sqrt 10 := by
    simp only [selfNormalizedSum_def, Fin.sum_univ_two, X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hT : studentTStatistic Finset.univ X = 2 := by
    rw [studentTStatistic_def, hmean, hvar]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsq2]
  have hefron := studentTStatistic_eq_selfNormalizedSum_mul_sqrt Finset.univ X
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hefron
  exact ⟨hmean, hvar, hU, hT, hefron⟩

/-- Sharpness witness for the positive-variance hypothesis in Efron's threshold equivalence:
for `X = ![1, 1]` on `Fin 2`, `besselSampleVariance = 0` and `studentTStatistic = 0 < 1`, whereas
`selfNormalizedSum = √2 ≥ 1 = 1 * √(2 / (2 + 1 ^ 2 - 1))`. -/
theorem not_le_studentTStatistic_iff_const_one :
    let X : Fin 2 → ℝ := ![1, 1]
    besselSampleVariance Finset.univ X = 0 ∧
      studentTStatistic Finset.univ X = 0 ∧
      selfNormalizedSum Finset.univ X = Real.sqrt 2 ∧
      (1 : ℝ) * Real.sqrt ((2 : ℝ) / (2 + 1 ^ 2 - 1)) ≤ selfNormalizedSum Finset.univ X ∧
      ¬ ((1 : ℝ) ≤ studentTStatistic Finset.univ X ↔
        (1 : ℝ) * Real.sqrt ((2 : ℝ) / (2 + 1 ^ 2 - 1)) ≤ selfNormalizedSum Finset.univ X) := by
  intro X
  have hX : X = fun _ ↦ (1 : ℝ) := by ext i; fin_cases i <;> rfl
  have hvar : besselSampleVariance Finset.univ X = 0 := by rw [hX, besselSampleVariance_const]
  have hT : studentTStatistic Finset.univ X = 0 := by rw [hX, studentTStatistic_const]
  have hU : selfNormalizedSum Finset.univ X = Real.sqrt 2 := by
    rw [hX, selfNormalizedSum_const_of_pos Finset.univ zero_lt_one]; simp
  have hge : (1 : ℝ) * Real.sqrt ((2 : ℝ) / (2 + 1 ^ 2 - 1)) ≤ selfNormalizedSum Finset.univ X := by
    rw [hU, show (1 : ℝ) * Real.sqrt ((2 : ℝ) / (2 + 1 ^ 2 - 1)) = 1 by norm_num]
    simp
  refine ⟨hvar, hT, hU, hge, fun hiff ↦ ?_⟩
  linarith [hiff.mpr hge]

/-- Sharpness witness for `0 < x` in the unconditional forward implication: for `X = ![-1, -1]` on
`Fin 2` at `x = 0`, `0 ≤ studentTStatistic = 0` holds whereas `selfNormalizedSum = -√2 < 0`. -/
theorem not_le_selfNormalizedSum_of_zero_le_studentTStatistic_const_neg_one :
    let X : Fin 2 → ℝ := ![-1, -1]
    (0 : ℝ) ≤ studentTStatistic Finset.univ X ∧
      ¬ ((0 : ℝ) * Real.sqrt ((2 : ℝ) / (2 + 0 ^ 2 - 1)) ≤ selfNormalizedSum Finset.univ X) := by
  intro X
  have hX : X = fun _ ↦ (-1 : ℝ) := by ext i; fin_cases i <;> rfl
  have hT : studentTStatistic Finset.univ X = 0 := by rw [hX, studentTStatistic_const]
  have hU : selfNormalizedSum Finset.univ X = -Real.sqrt 2 := by
    have hneg : X = fun i ↦ -(fun _ : Fin 2 ↦ (1 : ℝ)) i := by ext i; rw [hX]
    rw [hneg, selfNormalizedSum_neg, selfNormalizedSum_const_of_pos Finset.univ zero_lt_one]; simp
  refine ⟨by rw [hT], ?_⟩
  rw [hU, zero_mul]
  linarith [Real.sqrt_pos.mpr zero_lt_two]

end Witnesses

end ProbabilityTheory
