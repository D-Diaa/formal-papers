module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horvitz-Thompson, Hájek, Sen-Yates-Grundy, and Stratified Neyman Allocation

Finite-population probability sampling theory over arbitrary finite populations `U` and stratum
index types `H`, proved under standard Lean axioms.

## Main Definitions

- `Statistics.KrigingHorvitzResolution.SamplingDesign`: probability sampling designs on `2^U`,
  with `designExpectation`, `designVariance`, `firstOrderIncl`, `secondOrderIncl`, and
  `IsFixedSizeDesign`.
- `Statistics.KrigingHorvitzResolution.horvitzThompsonEstimator`,
  `Statistics.KrigingHorvitzResolution.hajekMeanEstimator`, and
  `Statistics.KrigingHorvitzResolution.sygVarianceEstimator`: Horvitz-Thompson, Hájek, and
  Sen-Yates-Grundy estimators.
- `Statistics.KrigingHorvitzResolution.srsworDesign`: simple random sampling without replacement.
- `Statistics.KrigingHorvitzResolution.stratifiedMeanVariance`,
  `Statistics.KrigingHorvitzResolution.neymanAllocation`, and
  `Statistics.KrigingHorvitzResolution.proportionalAllocation`: stratified variance and allocation.

## Main Results

- `Statistics.KrigingHorvitzResolution.horvitzThompson_unbiased`,
  `Statistics.KrigingHorvitzResolution.horvitzThompson_variance`,
  `Statistics.KrigingHorvitzResolution.senYatesGrundy_variance`, and
  `Statistics.KrigingHorvitzResolution.sygVarianceEstimator_unbiased`: exact Horvitz-Thompson
  unbiasedness, HT and Sen-Yates-Grundy variance formulas, and SYG variance estimator
  unbiasedness (also bundled in `horvitzThompson_unbiased_senYatesGrundyVar`).
- `Statistics.KrigingHorvitzResolution.srsworDesign_htMean_variance`: exact finite-population
  correction variance `(1 - n / N) * S² / n` under SRSWOR.
- `Statistics.KrigingHorvitzResolution.stratifiedMeanVariance_neyman_le`,
  `Statistics.KrigingHorvitzResolution.stratifiedMeanVariance_prop_sub_neyman`, and
  `Statistics.KrigingHorvitzResolution.stratifiedMeanVariance_neyman_lt_prop`: Cauchy-Schwarz
  optimality of Neyman allocation and exact proportional-vs-Neyman variance gap (along with
  ANOVA / with-replacement ordering and Cochran's finite-population identity).
-/

namespace Statistics.KrigingHorvitzResolution

public section

noncomputable section

/-! ### Section 1: Finite-Population Sampling Designs -/

/-- A probability sampling design on the power set of a finite population `U`. -/
@[ext]
structure SamplingDesign (U : Type*) [Fintype U] where
  /-- Selection probability assigned to each sample subset `S ⊆ U`. -/
  prob : Finset U → ℝ
  /-- Selection probabilities are nonnegative. -/
  prob_nonneg : ∀ S, 0 ≤ prob S
  /-- Selection probabilities over all subsets of `U` sum to `1`. -/
  sum_prob_eq_one : ∑ S : Finset U, prob S = 1

section SamplingDesignAPI

variable {U : Type*} [Fintype U]

/-- Every subset probability in a sampling design is at most `1`. -/
theorem SamplingDesign.prob_le_one (p : SamplingDesign U) (S : Finset U) : p.prob S ≤ 1 :=
  (Finset.single_le_sum (fun T _ ↦ p.prob_nonneg T) (Finset.mem_univ S)).trans_eq
    p.sum_prob_eq_one

/-- Design expectation of a sample-dependent statistic `X : Finset U → ℝ`. -/
def designExpectation (p : SamplingDesign U) (X : Finset U → ℝ) : ℝ :=
  ∑ S : Finset U, p.prob S * X S

/-- Definitional expansion of `designExpectation`. -/
theorem designExpectation_def (p : SamplingDesign U) (X : Finset U → ℝ) :
    designExpectation p X = ∑ S : Finset U, p.prob S * X S := by rw [designExpectation]

/-- The design expectation of the zero statistic is `0`. -/
@[simp]
theorem designExpectation_zero (p : SamplingDesign U) :
    designExpectation p (fun _ ↦ (0 : ℝ)) = 0 := by simp [designExpectation]

/-- The design expectation of a constant statistic equals that constant. -/
@[simp]
theorem designExpectation_const (p : SamplingDesign U) (c : ℝ) :
    designExpectation p (fun _ ↦ c) = c := by
  rw [designExpectation, ← Finset.sum_mul, p.sum_prob_eq_one, one_mul]

/-- Design expectation is additive. -/
theorem designExpectation_add (p : SamplingDesign U) (X Y : Finset U → ℝ) :
    designExpectation p (fun S ↦ X S + Y S) =
      designExpectation p X + designExpectation p Y := by
  simp only [designExpectation, mul_add, Finset.sum_add_distrib]

/-- Design expectation preserves subtraction. -/
theorem designExpectation_sub (p : SamplingDesign U) (X Y : Finset U → ℝ) :
    designExpectation p (fun S ↦ X S - Y S) =
      designExpectation p X - designExpectation p Y := by
  simp only [designExpectation, mul_sub, Finset.sum_sub_distrib]

/-- Design expectation pulls out scalar multiplication. -/
theorem designExpectation_const_mul (p : SamplingDesign U) (c : ℝ) (X : Finset U → ℝ) :
    designExpectation p (fun S ↦ c * X S) = c * designExpectation p X := by
  simp only [designExpectation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Design expectation of a nonnegative statistic is nonnegative. -/
theorem designExpectation_nonneg (p : SamplingDesign U) {X : Finset U → ℝ}
    (hX : ∀ S, 0 ≤ X S) : 0 ≤ designExpectation p X :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (p.prob_nonneg S) (hX S)

/-- Design expectation is monotone. -/
theorem designExpectation_mono (p : SamplingDesign U) {X Y : Finset U → ℝ}
    (hXY : ∀ S, X S ≤ Y S) : designExpectation p X ≤ designExpectation p Y :=
  Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hXY S) (p.prob_nonneg S)

/-- Design expectation depends only on values on the support of `p`. -/
theorem designExpectation_congr_support (p : SamplingDesign U) {X Y : Finset U → ℝ}
    (h : ∀ S, p.prob S ≠ 0 → X S = Y S) : designExpectation p X = designExpectation p Y := by
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : p.prob S = 0 <;> [simp [hS]; rw [h S hS]]

/-- Design variance of a sample-dependent statistic `X : Finset U → ℝ`. -/
def designVariance (p : SamplingDesign U) (X : Finset U → ℝ) : ℝ :=
  designExpectation p (fun S ↦ (X S - designExpectation p X) ^ 2)

/-- Definitional expansion of `designVariance`. -/
theorem designVariance_def (p : SamplingDesign U) (X : Finset U → ℝ) :
    designVariance p X =
      designExpectation p (fun S ↦ (X S - designExpectation p X) ^ 2) := by rw [designVariance]

/-- Standard second-moment formula `Var(X) = E[X²] - (E[X])²`. -/
theorem designVariance_eq_sub_sq (p : SamplingDesign U) (X : Finset U → ℝ) :
    designVariance p X =
      designExpectation p (fun S ↦ X S ^ 2) - (designExpectation p X) ^ 2 := by
  set μ := designExpectation p X
  have hexp : (fun S ↦ (X S - μ) ^ 2) = fun S ↦ (X S ^ 2 - (2 * μ) * X S) + μ ^ 2 := by
    ext S; ring
  rw [designVariance, hexp, designExpectation_add, designExpectation_sub,
    designExpectation_const_mul, designExpectation_const]
  ring

/-- Design variance is always nonnegative. -/
theorem designVariance_nonneg (p : SamplingDesign U) (X : Finset U → ℝ) :
    0 ≤ designVariance p X := designExpectation_nonneg p fun _ ↦ sq_nonneg _

/-- The design variance of a constant statistic is `0`. -/
@[simp]
theorem designVariance_const (p : SamplingDesign U) (c : ℝ) :
    designVariance p (fun _ ↦ c) = 0 := by simp [designVariance]

/-- Scaling a statistic by `c` scales its design variance by `c²`. -/
theorem designVariance_const_mul (p : SamplingDesign U) (c : ℝ) (X : Finset U → ℝ) :
    designVariance p (fun S ↦ c * X S) = c ^ 2 * designVariance p X := by
  rw [designVariance, designExpectation_const_mul,
    show (fun S ↦ (c * X S - c * designExpectation p X) ^ 2) =
      fun S ↦ c ^ 2 * (X S - designExpectation p X) ^ 2 by ext S; ring,
    designExpectation_const_mul, designVariance]

/-- Dividing a statistic by `c` divides its design variance by `c²`. -/
theorem designVariance_div_const (p : SamplingDesign U) (X : Finset U → ℝ) (c : ℝ) :
    designVariance p (fun S ↦ X S / c) = designVariance p X / c ^ 2 := by
  rw [show (fun S ↦ X S / c) = fun S ↦ c⁻¹ * X S by ext S; ring,
    designVariance_const_mul, inv_pow, div_eq_inv_mul]

/-- Adding a constant to a statistic leaves its design variance unchanged. -/
theorem designVariance_add_const (p : SamplingDesign U) (X : Finset U → ℝ) (c : ℝ) :
    designVariance p (fun S ↦ X S + c) = designVariance p X := by
  rw [designVariance, designExpectation_add, designExpectation_const,
    show (fun S ↦ (X S + c - (designExpectation p X + c)) ^ 2) =
      fun S ↦ (X S - designExpectation p X) ^ 2 by ext S; ring, designVariance]

/-- Predicate characterizing fixed-size sampling designs of sample size `n`. -/
def IsFixedSizeDesign (p : SamplingDesign U) (n : ℕ) : Prop :=
  ∀ S, p.prob S ≠ 0 → S.card = n

/-- Characterization of `IsFixedSizeDesign`. -/
theorem isFixedSizeDesign_iff (p : SamplingDesign U) (n : ℕ) :
    IsFixedSizeDesign p n ↔ ∀ S, p.prob S ≠ 0 → S.card = n := Iff.rfl

section InclusionProbabilities

variable [DecidableEq U]

/-- First-order inclusion probability `π_i = P(i ∈ S)` of population unit `i`. -/
def firstOrderIncl (p : SamplingDesign U) (i : U) : ℝ :=
  ∑ S : Finset U, if i ∈ S then p.prob S else 0

/-- Definitional expansion of `firstOrderIncl`. -/
theorem firstOrderIncl_def (p : SamplingDesign U) (i : U) :
    firstOrderIncl p i = ∑ S : Finset U, if i ∈ S then p.prob S else 0 := by rw [firstOrderIncl]

/-- First-order inclusion probabilities are nonnegative. -/
theorem firstOrderIncl_nonneg (p : SamplingDesign U) (i : U) : 0 ≤ firstOrderIncl p i :=
  Finset.sum_nonneg fun S _ ↦ by split_ifs <;> [exact p.prob_nonneg S; exact le_rfl]

/-- First-order inclusion probabilities are at most `1`. -/
theorem firstOrderIncl_le_one (p : SamplingDesign U) (i : U) : firstOrderIncl p i ≤ 1 :=
  (Finset.sum_le_sum fun S _ ↦ by split_ifs <;> [exact le_rfl; exact p.prob_nonneg S]).trans_eq
    p.sum_prob_eq_one

/-- Second-order inclusion probability `π_{ij} = P(i ∈ S ∧ j ∈ S)` of units `i, j`. -/
def secondOrderIncl (p : SamplingDesign U) (i j : U) : ℝ :=
  ∑ S : Finset U, if i ∈ S ∧ j ∈ S then p.prob S else 0

/-- Definitional expansion of `secondOrderIncl`. -/
theorem secondOrderIncl_def (p : SamplingDesign U) (i j : U) :
    secondOrderIncl p i j =
      ∑ S : Finset U, if i ∈ S ∧ j ∈ S then p.prob S else 0 := by rw [secondOrderIncl]

/-- Diagonal second-order inclusion probabilities equal first-order inclusion probabilities. -/
@[simp]
theorem secondOrderIncl_self (p : SamplingDesign U) (i : U) :
    secondOrderIncl p i i = firstOrderIncl p i := by simp [secondOrderIncl, firstOrderIncl]

/-- Second-order inclusion probabilities are symmetric in `(i, j)`. -/
theorem secondOrderIncl_comm (p : SamplingDesign U) (i j : U) :
    secondOrderIncl p i j = secondOrderIncl p j i :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [and_comm]

/-- Second-order inclusion probabilities are nonnegative. -/
theorem secondOrderIncl_nonneg (p : SamplingDesign U) (i j : U) : 0 ≤ secondOrderIncl p i j :=
  Finset.sum_nonneg fun S _ ↦ by split_ifs <;> [exact p.prob_nonneg S; exact le_rfl]

/-- `π_{ij} ≤ π_i` for all units `i, j`. -/
theorem secondOrderIncl_le_firstOrderIncl_left (p : SamplingDesign U) (i j : U) :
    secondOrderIncl p i j ≤ firstOrderIncl p i := by
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 h1.1).elim
  · exact p.prob_nonneg S
  · exact le_rfl

/-- `π_{ij} ≤ π_j` for all units `i, j`. -/
theorem secondOrderIncl_le_firstOrderIncl_right (p : SamplingDesign U) (i j : U) :
    secondOrderIncl p i j ≤ firstOrderIncl p j := by
  rw [secondOrderIncl_comm]; exact secondOrderIncl_le_firstOrderIncl_left p j i

/-- Expected value of a linear sample sum `∑ i ∈ S, f i` is `∑ i, π_i * f i`. -/
theorem designExpectation_sum_subset (p : SamplingDesign U) (f : U → ℝ) :
    designExpectation p (fun S ↦ ∑ i ∈ S, f i) = ∑ i : U, firstOrderIncl p i * f i := by
  simp only [designExpectation, firstOrderIncl, Finset.sum_mul]
  calc ∑ S : Finset U, p.prob S * ∑ i ∈ S, f i
      = ∑ S : Finset U, ∑ i : U, if i ∈ S then p.prob S * f i else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    _ = ∑ i : U, ∑ S : Finset U, if i ∈ S then p.prob S * f i else 0 := Finset.sum_comm
    _ = ∑ i : U, ∑ S : Finset U, (if i ∈ S then p.prob S else 0) * f i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Expected value of a quadratic sample sum `∑ i ∈ S, ∑ j ∈ S, f i j`. -/
theorem designExpectation_double_sum_subset (p : SamplingDesign U) (f : U → U → ℝ) :
    designExpectation p (fun S ↦ ∑ i ∈ S, ∑ j ∈ S, f i j) =
      ∑ i : U, ∑ j : U, secondOrderIncl p i j * f i j := by
  simp only [designExpectation, secondOrderIncl, Finset.sum_mul]
  have hinner : ∀ S : Finset U,
      p.prob S * ∑ i ∈ S, ∑ j ∈ S, f i j =
        ∑ i : U, ∑ j : U, if i ∈ S ∧ j ∈ S then p.prob S * f i j else 0 := fun S ↦ by
    have hfilt : Finset.univ.filter (fun i : U ↦ i ∈ S) = S := by ext i; simp
    rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [hi]) fun _ _ ↦ rfl
    · simp [hi]
  calc ∑ S : Finset U, p.prob S * ∑ i ∈ S, ∑ j ∈ S, f i j
      = ∑ S : Finset U, ∑ i : U, ∑ j : U,
          if i ∈ S ∧ j ∈ S then p.prob S * f i j else 0 :=
        Finset.sum_congr rfl fun S _ ↦ hinner S
    _ = ∑ i : U, ∑ j : U, ∑ S : Finset U,
          if i ∈ S ∧ j ∈ S then p.prob S * f i j else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : U, ∑ j : U, ∑ S : Finset U,
          (if i ∈ S ∧ j ∈ S then p.prob S else 0) * f i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- For a fixed-size design of size `n`, the first-order inclusion probabilities sum to `n`. -/
theorem sum_firstOrderIncl_eq_of_fixedSize {p : SamplingDesign U} {n : ℕ}
    (hp : IsFixedSizeDesign p n) : ∑ i : U, firstOrderIncl p i = (n : ℝ) := by
  have h := designExpectation_sum_subset p (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [← h, designExpectation_congr_support p (Y := fun _ ↦ (n : ℝ))
    (fun S hS ↦ by exact_mod_cast hp S hS), designExpectation_const]

/-- For a fixed-size design of size `n`, `∑ j, π_{ij} = n * π_i`. -/
theorem sum_secondOrderIncl_eq_of_fixedSize {p : SamplingDesign U} {n : ℕ}
    (hp : IsFixedSizeDesign p n) (i : U) :
    ∑ j : U, secondOrderIncl p i j = (n : ℝ) * firstOrderIncl p i := by
  simp only [secondOrderIncl, firstOrderIncl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, true_and, ↓reduceIte]
    have hcard : ∑ j : U, (if j ∈ S then p.prob S else 0) = (S.card : ℝ) * p.prob S := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j : U ↦ j ∈ S) = S by ext j; simp,
        Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    by_cases hS : p.prob S = 0 <;> [simp [hS]; rw [hp S hS]]
  · simp [hi]

/-- For a fixed-size design of size `n`, `∑ j ≠ i, π_{ij} = (n - 1) * π_i`. -/
theorem sum_secondOrderIncl_erase_eq_of_fixedSize {p : SamplingDesign U} {n : ℕ}
    (hp : IsFixedSizeDesign p n) (i : U) :
    ∑ j ∈ Finset.univ.erase i, secondOrderIncl p i j = ((n : ℝ) - 1) * firstOrderIncl p i := by
  have hsum := sum_secondOrderIncl_eq_of_fixedSize hp i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), secondOrderIncl_self] at hsum
  linarith

/-- Key SYG cancellation identity: for fixed-size designs, `∑ j, (π_i π_j - π_{ij}) = 0`. -/
theorem sum_inclProd_sub_secondOrderIncl_eq_zero {p : SamplingDesign U} {n : ℕ}
    (hp : IsFixedSizeDesign p n) (i : U) :
    ∑ j : U, (firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_firstOrderIncl_eq_of_fixedSize hp, sum_secondOrderIncl_eq_of_fixedSize hp i]
  ring

end InclusionProbabilities

end SamplingDesignAPI

/-! ### Section 2: Horvitz-Thompson & Hájek Estimators, HT & SYG Variance -/

section HorvitzThompson

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The Horvitz-Thompson total estimator `∑ i ∈ S, y_i / π_i`. -/
def horvitzThompsonEstimator (p : SamplingDesign U) (y : U → ℝ) (S : Finset U) : ℝ :=
  ∑ i ∈ S, y i / firstOrderIncl p i

/-- Definitional expansion of `horvitzThompsonEstimator`. -/
theorem horvitzThompsonEstimator_def (p : SamplingDesign U) (y : U → ℝ) (S : Finset U) :
    horvitzThompsonEstimator p y S = ∑ i ∈ S, y i / firstOrderIncl p i := by
  rw [horvitzThompsonEstimator]

/-- The Horvitz-Thompson estimator vanishes on the zero study variable. -/
@[simp]
theorem horvitzThompsonEstimator_zero (p : SamplingDesign U) (S : Finset U) :
    horvitzThompsonEstimator p (fun _ ↦ (0 : ℝ)) S = 0 := by simp [horvitzThompsonEstimator]

/-- The Horvitz-Thompson estimator vanishes on the empty sample. -/
@[simp]
theorem horvitzThompsonEstimator_empty (p : SamplingDesign U) (y : U → ℝ) :
    horvitzThompsonEstimator p y ∅ = 0 := by simp [horvitzThompsonEstimator]

/-- Additivity of the Horvitz-Thompson estimator in the study variable. -/
theorem horvitzThompsonEstimator_add (p : SamplingDesign U) (y z : U → ℝ) (S : Finset U) :
    horvitzThompsonEstimator p (fun i ↦ y i + z i) S =
      horvitzThompsonEstimator p y S + horvitzThompsonEstimator p z S := by
  simp only [horvitzThompsonEstimator, add_div, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Horvitz-Thompson estimator in the study variable. -/
theorem horvitzThompsonEstimator_const_mul (p : SamplingDesign U) (c : ℝ) (y : U → ℝ)
    (S : Finset U) :
    horvitzThompsonEstimator p (fun i ↦ c * y i) S = c * horvitzThompsonEstimator p y S := by
  simp only [horvitzThompsonEstimator, mul_div_assoc, Finset.mul_sum]

/-- The Hájek ratio mean estimator `(∑ i ∈ S, y_i / π_i) / (∑ i ∈ S, π_i⁻¹)`. -/
def hajekMeanEstimator (p : SamplingDesign U) (y : U → ℝ) (S : Finset U) : ℝ :=
  (∑ i ∈ S, y i / firstOrderIncl p i) / (∑ i ∈ S, (firstOrderIncl p i)⁻¹)

/-- Definitional expansion of `hajekMeanEstimator`. -/
theorem hajekMeanEstimator_def (p : SamplingDesign U) (y : U → ℝ) (S : Finset U) :
    hajekMeanEstimator p y S =
      (∑ i ∈ S, y i / firstOrderIncl p i) / (∑ i ∈ S, (firstOrderIncl p i)⁻¹) := by
  rw [hajekMeanEstimator]

/-- The Hájek estimator reproduces constant variables exactly when its weight sum is nonzero. -/
theorem hajekMeanEstimator_const (p : SamplingDesign U) (c : ℝ) (S : Finset U)
    (hden : ∑ i ∈ S, (firstOrderIncl p i)⁻¹ ≠ 0) :
    hajekMeanEstimator p (fun _ ↦ c) S = c := by
  rw [hajekMeanEstimator]
  have hnum : ∑ i ∈ S, c / firstOrderIncl p i = c * ∑ i ∈ S, (firstOrderIncl p i)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum, mul_div_cancel_right₀ c hden]

/-- Under equal inclusion probabilities `π_i = n / N` on a sample of size `n > 0`, the Hájek
mean estimator coincides with `T̂_HT / N`. -/
theorem hajekMeanEstimator_eq_ht_div_card (p : SamplingDesign U) (y : U → ℝ) (S : Finset U)
    {n : ℕ} (hn : n ≠ 0) (hcard : S.card = n)
    (hπ : ∀ i ∈ S, firstOrderIncl p i = (n : ℝ) / Fintype.card U) :
    hajekMeanEstimator p y S = horvitzThompsonEstimator p y S / Fintype.card U := by
  rw [hajekMeanEstimator, horvitzThompsonEstimator]
  congr 1
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hπ i hi], Finset.sum_const, hcard, nsmul_eq_mul,
    inv_div]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hnR]

/-- Exact design unbiasedness of the Horvitz-Thompson total estimator. -/
theorem horvitzThompson_unbiased (p : SamplingDesign U) (y : U → ℝ)
    (hπ : ∀ i, 0 < firstOrderIncl p i) :
    designExpectation p (horvitzThompsonEstimator p y) = ∑ i : U, y i := by
  rw [show horvitzThompsonEstimator p y = fun S ↦ ∑ i ∈ S, y i / firstOrderIncl p i from rfl,
    designExpectation_sum_subset]
  exact Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ (y i) (hπ i).ne'

/-- Exact Horvitz-Thompson variance formula for arbitrary positive-inclusion designs. -/
theorem horvitzThompson_variance (p : SamplingDesign U) (y : U → ℝ)
    (hπ : ∀ i, 0 < firstOrderIncl p i) :
    designVariance p (horvitzThompsonEstimator p y) =
      ∑ i : U, ∑ j : U,
        (secondOrderIncl p i j - firstOrderIncl p i * firstOrderIncl p j) *
          (y i / firstOrderIncl p i) * (y j / firstOrderIncl p j) := by
  rw [designVariance_eq_sub_sq, horvitzThompson_unbiased p y hπ]
  set z : U → ℝ := fun i ↦ y i / firstOrderIncl p i
  have hsq : (fun S ↦ horvitzThompsonEstimator p y S ^ 2) =
      fun S ↦ ∑ i ∈ S, ∑ j ∈ S, z i * z j := by
    ext S; rw [horvitzThompsonEstimator, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hsq, designExpectation_double_sum_subset]
  have htot : (∑ i : U, y i) ^ 2 =
      ∑ i : U, ∑ j : U, (firstOrderIncl p i * firstOrderIncl p j) * (z i * z j) := by
    have hy : ∀ i : U, y i = firstOrderIncl p i * z i :=
      fun i ↦ (mul_div_cancel₀ (y i) (hπ i).ne').symm
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hy i, hy j]; ring
  rw [htot, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Sen-Yates-Grundy variance formula for fixed-size sampling designs. -/
theorem senYatesGrundy_variance {p : SamplingDesign U} {n : ℕ} (y : U → ℝ)
    (hp : IsFixedSizeDesign p n) (hπ : ∀ i, 0 < firstOrderIncl p i) :
    designVariance p (horvitzThompsonEstimator p y) =
      (1 / 2 : ℝ) * ∑ i : U, ∑ j : U,
        (firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) *
          (y i / firstOrderIncl p i - y j / firstOrderIncl p j) ^ 2 := by
  rw [horvitzThompson_variance p y hπ]
  set z : U → ℝ := fun i ↦ y i / firstOrderIncl p i
  set Δ : U → U → ℝ := fun i j ↦
    firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j
  have hΔ_r : ∀ i : U, ∑ j : U, Δ i j = 0 := sum_inclProd_sub_secondOrderIncl_eq_zero hp
  have hΔ_c : ∀ i j : U, Δ i j = Δ j i :=
    fun i j ↦ by simp only [Δ, mul_comm, secondOrderIncl_comm]
  have hexp : ∑ i : U, ∑ j : U, Δ i j * (z i - z j) ^ 2 =
      (∑ i : U, ∑ j : U, Δ i j * z i ^ 2) - 2 * (∑ i : U, ∑ j : U, Δ i j * z i * z j) +
        (∑ i : U, ∑ j : U, Δ i j * z j ^ 2) := by
    have h1 : ∀ i j : U, Δ i j * (z i - z j) ^ 2 =
        (Δ i j * z i ^ 2 - 2 * (Δ i j * z i * z j)) + Δ i j * z j ^ 2 := fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hL : ∑ i : U, ∑ j : U, Δ i j * z i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, hΔ_r i, zero_mul]
  have hR : ∑ i : U, ∑ j : U, Δ i j * z j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.sum_mul, show ∑ i : U, Δ i j = 0 by simpa only [hΔ_c] using hΔ_r j, zero_mul]
  have hneg : ∑ i : U, ∑ j : U,
      (secondOrderIncl p i j - firstOrderIncl p i * firstOrderIncl p j) * z i * z j =
      -(∑ i : U, ∑ j : U, Δ i j * z i * z j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Δ]; ring
  rw [hexp, hL, hR, hneg]; ring

/-- The Sen-Yates-Grundy variance estimator for fixed-size probability sampling designs. -/
def sygVarianceEstimator (p : SamplingDesign U) (y : U → ℝ) (S : Finset U) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S,
    ((firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) /
      secondOrderIncl p i j) *
      (y i / firstOrderIncl p i - y j / firstOrderIncl p j) ^ 2

/-- Definitional expansion of `sygVarianceEstimator`. -/
theorem sygVarianceEstimator_def (p : SamplingDesign U) (y : U → ℝ) (S : Finset U) :
    sygVarianceEstimator p y S =
      (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S,
        ((firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) /
          secondOrderIncl p i j) *
          (y i / firstOrderIncl p i - y j / firstOrderIncl p j) ^ 2 := by rw [sygVarianceEstimator]

/-- Exact design unbiasedness of the Sen-Yates-Grundy variance estimator when all second-order
inclusion probabilities are strictly positive. -/
theorem sygVarianceEstimator_unbiased {p : SamplingDesign U} {n : ℕ} (y : U → ℝ)
    (hp : IsFixedSizeDesign p n) (hπ₂ : ∀ i j, 0 < secondOrderIncl p i j) :
    designExpectation p (sygVarianceEstimator p y) =
      designVariance p (horvitzThompsonEstimator p y) := by
  have hπ₁ : ∀ i, 0 < firstOrderIncl p i :=
    fun i ↦ by simpa only [secondOrderIncl_self] using hπ₂ i i
  rw [senYatesGrundy_variance y hp hπ₁,
    show sygVarianceEstimator p y = fun S ↦ (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S,
      ((firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) /
        secondOrderIncl p i j) *
        (y i / firstOrderIncl p i - y j / firstOrderIncl p j) ^ 2 from rfl,
    designExpectation_const_mul, designExpectation_double_sum_subset]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_assoc, mul_div_cancel₀ _ (hπ₂ i j).ne']

/-- Nonnegativity of the SYG variance estimator under `π_{ij} ≤ π_i π_j` for `i ≠ j`. -/
theorem sygVarianceEstimator_nonneg (p : SamplingDesign U) (y : U → ℝ) (S : Finset U)
    (hneg : ∀ i j, i ≠ j → secondOrderIncl p i j ≤ firstOrderIncl p i * firstOrderIncl p j) :
    0 ≤ sygVarianceEstimator p y S := by
  rw [sygVarianceEstimator]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hneg i j hij)) (secondOrderIncl_nonneg p i j))
      (sq_nonneg _)

/-- Convenience conjunction bundling `horvitzThompson_unbiased`, `horvitzThompson_variance`,
`senYatesGrundy_variance`, and `sygVarianceEstimator_unbiased` for fixed-size designs. -/
theorem horvitzThompson_unbiased_senYatesGrundyVar {p : SamplingDesign U} {n : ℕ} (y : U → ℝ)
    (hp : IsFixedSizeDesign p n) (hπ : ∀ i, 0 < firstOrderIncl p i) :
    designExpectation p (horvitzThompsonEstimator p y) = ∑ i : U, y i ∧
      designVariance p (horvitzThompsonEstimator p y) =
        ∑ i : U, ∑ j : U,
          (secondOrderIncl p i j - firstOrderIncl p i * firstOrderIncl p j) *
            (y i / firstOrderIncl p i) * (y j / firstOrderIncl p j) ∧
      designVariance p (horvitzThompsonEstimator p y) =
        (1 / 2 : ℝ) * ∑ i : U, ∑ j : U,
          (firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) *
            (y i / firstOrderIncl p i - y j / firstOrderIncl p j) ^ 2 ∧
      ((∀ i j, 0 < secondOrderIncl p i j) →
        designExpectation p (sygVarianceEstimator p y) =
          designVariance p (horvitzThompsonEstimator p y)) :=
  ⟨horvitzThompson_unbiased p y hπ, horvitzThompson_variance p y hπ,
    senYatesGrundy_variance y hp hπ, fun hπ₂ ↦ sygVarianceEstimator_unbiased y hp hπ₂⟩

end HorvitzThompson

/-! ### Section 3: SRSWOR & Finite-Population Correction -/

section PopulationMoments

variable {U : Type*} [Fintype U]

/-- Finite-population mean `Ȳ = (∑ i, y_i) / N`. -/
def popMean (y : U → ℝ) : ℝ := (∑ i : U, y i) / Fintype.card U

/-- Definitional expansion of `popMean`. -/
theorem popMean_def (y : U → ℝ) : popMean y = (∑ i : U, y i) / Fintype.card U := by rw [popMean]

/-- Bessel-corrected finite-population variance `S² = (∑ i, (y_i - Ȳ)²) / (N - 1)`. -/
def popSampleVar (y : U → ℝ) : ℝ :=
  (∑ i : U, (y i - popMean y) ^ 2) / ((Fintype.card U : ℝ) - 1)

/-- Definitional expansion of `popSampleVar`. -/
theorem popSampleVar_def (y : U → ℝ) :
    popSampleVar y = (∑ i : U, (y i - popMean y) ^ 2) / ((Fintype.card U : ℝ) - 1) := by
  rw [popSampleVar]

/-- The Bessel-corrected population variance is nonnegative for `N ≥ 2`. -/
theorem popSampleVar_nonneg (y : U → ℝ) (hN : 2 ≤ Fintype.card U) : 0 ≤ popSampleVar y := by
  have hden : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hN
    linarith
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden.le

/-- Population variance `σ² = (∑ i, (y_i - Ȳ)²) / N` (with divisor `N`). -/
def popVar (y : U → ℝ) : ℝ := (∑ i : U, (y i - popMean y) ^ 2) / Fintype.card U

/-- Definitional expansion of `popVar`. -/
theorem popVar_def (y : U → ℝ) :
    popVar y = (∑ i : U, (y i - popMean y) ^ 2) / Fintype.card U := by rw [popVar]

private lemma half_sum_sq_diff_eq_card_mul_sum_sq_centered (y : U → ℝ)
    (hN : 1 ≤ Fintype.card U) :
    (1 / 2 : ℝ) * ∑ i : U, ∑ j : U, (y i - y j) ^ 2 =
      (Fintype.card U : ℝ) * ∑ i : U, (y i - popMean y) ^ 2 := by
  set μ := popMean y
  have hNpos : (Fintype.card U : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hN
    exact this.ne'
  have hcent : ∑ i : U, (y i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show μ = (∑ i : U, y i) / Fintype.card U from rfl, mul_div_cancel₀ _ hNpos, sub_self]
  have hexp : ∑ i : U, ∑ j : U, (y i - y j) ^ 2 =
      (∑ i : U, ∑ _j : U, (y i - μ) ^ 2) - 2 * (∑ i : U, ∑ j : U, (y i - μ) * (y j - μ)) +
        (∑ _i : U, ∑ j : U, (y j - μ) ^ 2) := by
    have h : ∀ i j : U, (y i - y j) ^ 2 =
        ((y i - μ) ^ 2 - 2 * ((y i - μ) * (y j - μ))) + (y j - μ) ^ 2 := fun _ _ ↦ by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hcross : ∑ i : U, ∑ j : U, (y i - μ) * (y j - μ) = 0 := by
    simp_rw [← Finset.mul_sum, hcent, mul_zero, Finset.sum_const_zero]
  rw [hexp, hcross]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  ring

end PopulationMoments

section SRSWOR

private lemma nat_choose_absorption (m k : ℕ) :
    (m + 1).choose (k + 1) * (k + 1) = m.choose k * (m + 1) := by
  rw [Nat.choose_succ_right_eq, ← Nat.choose_mul_succ_eq]

/-- Simple random sampling without replacement (SRSWOR) of fixed size `n ≤ |U|`. -/
def srsworDesign (U : Type*) [Fintype U] (n : ℕ)
    (hn : n ≤ Fintype.card U) : SamplingDesign U where
  prob S := if S.card = n then ((Fintype.card U).choose n : ℝ)⁻¹ else 0
  prob_nonneg S := by split_ifs <;> [positivity; exact le_rfl]
  sum_prob_eq_one := by
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun S : Finset U ↦ S.card = n) =
        (Finset.univ : Finset U).powersetCard n by ext S; simp [Finset.mem_powersetCard],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'

variable {U : Type*} [Fintype U]

/-- Explicit selection probability formula for `srsworDesign`. -/
theorem srsworDesign_prob (n : ℕ) (hn : n ≤ Fintype.card U) (S : Finset U) :
    (srsworDesign U n hn).prob S =
      if S.card = n then ((Fintype.card U).choose n : ℝ)⁻¹ else 0 := by rw [srsworDesign]

/-- SRSWOR of size `n` is a fixed-size design of size `n`. -/
theorem srsworDesign_isFixedSize (n : ℕ) (hn : n ≤ Fintype.card U) :
    IsFixedSizeDesign (srsworDesign U n hn) n := by
  intro S hS; rw [srsworDesign_prob] at hS; by_contra hne; simp [hne] at hS

variable [DecidableEq U]

private lemma card_filter_card_and_mem (n : ℕ) (hn : 1 ≤ n) (i : U) :
    (Finset.univ.filter (fun S : Finset U ↦ i ∈ S ∧ S.card = n)).card =
      (Fintype.card U - 1).choose (n - 1) := by
  have hbij : (Finset.univ.filter (fun S : Finset U ↦ i ∈ S ∧ S.card = n)).card =
      ((Finset.univ.erase i).powersetCard (n - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i (Finset.subset_univ S),
        by rw [Finset.card_erase_of_mem hS.1, hS.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.1, ← Finset.insert_erase hS₂.1, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun h ↦ (Finset.notMem_erase i Finset.univ) (hT.1 h)
      refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert_self,
        Finset.card_insert_of_notMem hiT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

private lemma card_filter_card_and_mem_pair (n : ℕ) (hn : 2 ≤ n) {i j : U} (hij : i ≠ j) :
    (Finset.univ.filter (fun S : Finset U ↦ (i ∈ S ∧ j ∈ S) ∧ S.card = n)).card =
      (Fintype.card U - 2).choose (n - 2) := by
  have hbij : (Finset.univ.filter (fun S : Finset U ↦ (i ∈ S ∧ j ∈ S) ∧ S.card = n)).card =
      (((Finset.univ.erase i).erase j).powersetCard (n - 2)).card := by
    refine Finset.card_bij (fun S _ ↦ (S.erase i).erase j) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS.1.2⟩
      refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ S)), ?_⟩
      rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hS.1.1, hS.2]; omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have hj₁ : j ∈ S₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS₁.1.2⟩
      have hj₂ : j ∈ S₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS₂.1.2⟩
      have h1 : S₁.erase i = S₂.erase i := by
        rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
      rw [← Finset.insert_erase hS₁.1.1, ← Finset.insert_erase hS₂.1.1, h1]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hjT : j ∉ T := fun h ↦ (Finset.notMem_erase j _) (hT.1 h)
      have hiT : i ∉ T := fun h ↦
        (Finset.notMem_erase i Finset.univ) (Finset.mem_of_mem_erase (hT.1 h))
      have hi_ins : i ∉ insert j T := by simp [hij, hiT]
      refine ⟨insert i (insert j T), ?_,
        by rw [Finset.erase_insert hi_ins, Finset.erase_insert hjT]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
        or_true, and_self, Finset.card_insert_of_notMem hi_ins,
        Finset.card_insert_of_notMem hjT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  rfl

/-- First-order inclusion probability under SRSWOR is `n / N` (for `1 ≤ n ≤ N`). -/
theorem srsworDesign_firstOrderIncl (n : ℕ) (hn : n ≤ Fintype.card U) (hn1 : 1 ≤ n) (i : U) :
    firstOrderIncl (srsworDesign U n hn) i = (n : ℝ) / Fintype.card U := by
  rw [firstOrderIncl_def]
  have hsum : ∑ S : Finset U, (if i ∈ S then (srsworDesign U n hn).prob S else 0) =
      ∑ S : Finset U, if i ∈ S ∧ S.card = n then ((Fintype.card U).choose n : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun S _ ↦ by rw [srsworDesign_prob]; split_ifs <;> simp_all
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_card_and_mem n hn1 i]
  have hN1 : 1 ≤ Fintype.card U := le_trans hn1 hn
  have hNpos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hN1
  have hCpos : (0 : ℝ) < ((Fintype.card U).choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have habs : (Fintype.card U).choose n * n =
      (Fintype.card U - 1).choose (n - 1) * Fintype.card U := by
    have h1 := nat_choose_absorption (Fintype.card U - 1) (n - 1)
    rwa [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hn1] at h1
  have habsR : ((Fintype.card U).choose n : ℝ) * (n : ℝ) =
      ((Fintype.card U - 1).choose (n - 1) : ℝ) * (Fintype.card U : ℝ) := by exact_mod_cast habs
  field_simp [hNpos.ne', hCpos.ne']; linarith

/-- Second-order inclusion probability under SRSWOR for distinct units `i ≠ j` (`2 ≤ N`). -/
theorem srsworDesign_secondOrderIncl (n : ℕ) (hn : n ≤ Fintype.card U) (hN : 2 ≤ Fintype.card U)
    {i j : U} (hij : i ≠ j) :
    secondOrderIncl (srsworDesign U n hn) i j =
      (n : ℝ) * ((n : ℝ) - 1) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  rw [secondOrderIncl_def]
  have hsum : ∑ S : Finset U, (if i ∈ S ∧ j ∈ S then (srsworDesign U n hn).prob S else 0) =
      ∑ S : Finset U,
        if (i ∈ S ∧ j ∈ S) ∧ S.card = n then ((Fintype.card U).choose n : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun S _ ↦ by rw [srsworDesign_prob]; split_ifs <;> simp_all
  rw [hsum, ← Finset.sum_filter]
  by_cases hn2 : 2 ≤ n
  · rw [Finset.sum_const, nsmul_eq_mul, card_filter_card_and_mem_pair n hn2 hij]
    have hN1 : 1 ≤ Fintype.card U := by omega
    have hNpos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hN1
    have hNm1 : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hN
      linarith
    have hCpos : (0 : ℝ) < ((Fintype.card U).choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have h1 : (Fintype.card U).choose n * n =
        (Fintype.card U - 1).choose (n - 1) * Fintype.card U := by
      have h := nat_choose_absorption (Fintype.card U - 1) (n - 1)
      rwa [Nat.sub_add_cancel hN1, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    have h2 : (Fintype.card U - 1).choose (n - 1) * (n - 1) =
        (Fintype.card U - 2).choose (n - 2) * (Fintype.card U - 1) := by
      have h := nat_choose_absorption (Fintype.card U - 2) (n - 2)
      rwa [show Fintype.card U - 2 + 1 = Fintype.card U - 1 by omega,
        show n - 2 + 1 = n - 1 by omega] at h
    have hcomb : (Fintype.card U).choose n * n * (n - 1) =
        (Fintype.card U - 2).choose (n - 2) * (Fintype.card U - 1) * Fintype.card U := by
      calc (Fintype.card U).choose n * n * (n - 1)
          = (Fintype.card U - 1).choose (n - 1) * (n - 1) * Fintype.card U := by rw [h1]; ring
        _ = (Fintype.card U - 2).choose (n - 2) * (Fintype.card U - 1) * Fintype.card U := by
          rw [h2]
    have hcombR : ((Fintype.card U).choose n : ℝ) * (n : ℝ) * ((n : ℝ) - 1) =
        ((Fintype.card U - 2).choose (n - 2) : ℝ) *
          ((Fintype.card U : ℝ) - 1) * (Fintype.card U : ℝ) := by
      have hcast : (((Fintype.card U).choose n * n * (n - 1) : ℕ) : ℝ) =
          (((Fintype.card U - 2).choose (n - 2) * (Fintype.card U - 1) * Fintype.card U : ℕ) :
            ℝ) := by exact_mod_cast hcomb
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hN1,
        Nat.cast_one] at hcast
      exact hcast
    field_simp [hNpos.ne', hNm1.ne', hCpos.ne']; linarith
  · have hempty : Finset.univ.filter (fun S : Finset U ↦ (i ∈ S ∧ j ∈ S) ∧ S.card = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro S _ hS
      have hsub : ({i, j} : Finset U) ⊆ S := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact hS.1.1; exact hS.1.2]
      have hle := Finset.card_le_card hsub; rw [Finset.card_pair hij, hS.2] at hle; omega
    rw [hempty, Finset.sum_empty]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp

/-- Exact finite-population correction variance formula for the Horvitz-Thompson sample mean
under SRSWOR: `Var(T̂_HT / N) = (1 - n / N) * (S² / n)`. -/
theorem srsworDesign_htMean_variance (y : U → ℝ) (n : ℕ) (hn : n ≤ Fintype.card U)
    (hn1 : 1 ≤ n) (hN : 2 ≤ Fintype.card U) :
    designVariance (srsworDesign U n hn)
        (fun S ↦ horvitzThompsonEstimator (srsworDesign U n hn) y S / Fintype.card U) =
      (1 - (n : ℝ) / Fintype.card U) * (popSampleVar y / n) := by
  set p := srsworDesign U n hn
  set N : ℝ := (Fintype.card U : ℝ) with hN_def
  have hNpos : (0 : ℝ) < N := by rw [hN_def]; exact_mod_cast (by omega : 1 ≤ Fintype.card U)
  have hNm1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by rw [hN_def]; exact_mod_cast hN
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfixed : IsFixedSizeDesign p n := srsworDesign_isFixedSize n hn
  have hπ₁ : ∀ i : U, firstOrderIncl p i = (n : ℝ) / N := srsworDesign_firstOrderIncl n hn hn1
  have hπpos : ∀ i : U, 0 < firstOrderIncl p i := fun i ↦ by rw [hπ₁ i]; exact div_pos hnpos hNpos
  rw [designVariance_div_const, senYatesGrundy_variance y hfixed hπpos]
  have hterm : ∀ i j : U,
      (firstOrderIncl p i * firstOrderIncl p j - secondOrderIncl p i j) *
          (y i / firstOrderIncl p i - y j / firstOrderIncl p j) ^ 2 =
        ((N - n) / ((n : ℝ) * (N - 1))) * (y i - y j) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [hπ₁ i, hπ₁ j, srsworDesign_secondOrderIncl n hn hN hij, ← hN_def]
      field_simp [hNpos.ne', hNm1.ne', hnpos.ne']; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hss := half_sum_sq_diff_eq_card_mul_sum_sq_centered y (by omega)
  rw [← hN_def] at hss
  rw [show (1 / 2 : ℝ) * (((N - n) / ((n : ℝ) * (N - 1))) * ∑ i : U, ∑ j : U, (y i - y j) ^ 2) =
      ((N - n) / ((n : ℝ) * (N - 1))) * ((1 / 2 : ℝ) * ∑ i : U, ∑ j : U, (y i - y j) ^ 2) by
    ring, hss, popSampleVar_def, ← hN_def]
  field_simp [hNpos.ne', hNm1.ne', hnpos.ne']

end SRSWOR

/-! ### Section 4: Stratified Sampling & Neyman Optimal Allocation -/

section StratifiedNeyman

variable {H : Type*} [Fintype H]

/-- Stratified sample mean variance under finite-population without-replacement sampling. -/
def stratifiedMeanVariance (N S a : H → ℝ) : ℝ :=
  (1 / (∑ h : H, N h) ^ 2) * ∑ h : H, N h ^ 2 * (1 - a h / N h) * (S h ^ 2 / a h)

/-- Definitional expansion of `stratifiedMeanVariance`. -/
theorem stratifiedMeanVariance_def (N S a : H → ℝ) :
    stratifiedMeanVariance N S a =
      (1 / (∑ h : H, N h) ^ 2) * ∑ h : H, N h ^ 2 * (1 - a h / N h) * (S h ^ 2 / a h) := by
  rw [stratifiedMeanVariance]

/-- Stratified sample mean variance under with-replacement (or population-variance) sampling. -/
def stratifiedMeanVarianceWR (N σ a : H → ℝ) : ℝ :=
  (1 / (∑ h : H, N h) ^ 2) * ∑ h : H, N h ^ 2 * (σ h ^ 2 / a h)

/-- Definitional expansion of `stratifiedMeanVarianceWR`. -/
theorem stratifiedMeanVarianceWR_def (N σ a : H → ℝ) :
    stratifiedMeanVarianceWR N σ a =
      (1 / (∑ h : H, N h) ^ 2) * ∑ h : H, N h ^ 2 * (σ h ^ 2 / a h) := by
  rw [stratifiedMeanVarianceWR]

/-- Neyman optimal sample allocation `a*_h = n * (N_h S_h) / (∑_k N_k S_k)`. -/
def neymanAllocation (N S : H → ℝ) (n : ℝ) (h : H) : ℝ :=
  n * (N h * S h) / (∑ k : H, N k * S k)

/-- Definitional expansion of `neymanAllocation`. -/
theorem neymanAllocation_def (N S : H → ℝ) (n : ℝ) (h : H) :
    neymanAllocation N S n h = n * (N h * S h) / (∑ k : H, N k * S k) := by rw [neymanAllocation]

/-- Proportional sample allocation `a^prop_h = n * N_h / (∑_k N_k)`. -/
def proportionalAllocation (N : H → ℝ) (n : ℝ) (h : H) : ℝ :=
  n * N h / (∑ k : H, N k)

/-- Definitional expansion of `proportionalAllocation`. -/
theorem proportionalAllocation_def (N : H → ℝ) (n : ℝ) (h : H) :
    proportionalAllocation N n h = n * N h / (∑ k : H, N k) := by rw [proportionalAllocation]

/-- Stratum-size weighted average `(∑_h N_h x_h) / (∑_h N_h)`. -/
def weightedStratumMean (N x : H → ℝ) : ℝ := (∑ h : H, N h * x h) / (∑ h : H, N h)

/-- Definitional expansion of `weightedStratumMean`. -/
theorem weightedStratumMean_def (N x : H → ℝ) :
    weightedStratumMean N x = (∑ h : H, N h * x h) / (∑ h : H, N h) := by rw [weightedStratumMean]

/-- Neyman allocation sums to the total sample size `n`. -/
theorem sum_neymanAllocation (N S : H → ℝ) (n : ℝ) (hsum : ∑ k : H, N k * S k ≠ 0) :
    ∑ h : H, neymanAllocation N S n h = n := by
  simp only [neymanAllocation, ← Finset.sum_div]
  rw [← Finset.mul_sum, mul_div_cancel_right₀ n hsum]

/-- Neyman allocation assigns strictly positive sample sizes when `N_h, S_h > 0` and `n > 0`. -/
theorem neymanAllocation_pos (N S : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n) (h : H) :
    0 < neymanAllocation N S n h := by
  rw [neymanAllocation]
  have hden : 0 < ∑ k : H, N k * S k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hN k) (hS k)) ⟨h, Finset.mem_univ h⟩
  exact div_pos (mul_pos hn (mul_pos (hN h) (hS h))) hden

/-- Proportional allocation sums to the total sample size `n`. -/
theorem sum_proportionalAllocation (N : H → ℝ) (n : ℝ) (hsum : ∑ k : H, N k ≠ 0) :
    ∑ h : H, proportionalAllocation N n h = n := by
  simp only [proportionalAllocation, ← Finset.sum_div]
  rw [← Finset.mul_sum, mul_div_cancel_right₀ n hsum]

/-- Proportional allocation is strictly positive when `N_h > 0` and `n > 0`. -/
theorem proportionalAllocation_pos (N : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hn : 0 < n) (h : H) : 0 < proportionalAllocation N n h := by
  rw [proportionalAllocation]
  exact div_pos (mul_pos hn (hN h)) (Finset.sum_pos (fun k _ ↦ hN k) ⟨h, Finset.mem_univ h⟩)

private lemma stratifiedMeanVariance_decomp (N S a : H → ℝ)
    (hN : ∀ h, N h ≠ 0) (ha : ∀ h, a h ≠ 0) :
    stratifiedMeanVariance N S a =
      (1 / (∑ h : H, N h) ^ 2) *
        ((∑ h : H, (N h * S h) ^ 2 / a h) - ∑ h : H, N h * S h ^ 2) := by
  rw [stratifiedMeanVariance, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun h _ ↦ by
    have hNh := hN h; have hah := ha h; field_simp [hNh, hah]

private lemma titu_sum_sq_div_ge (b a : H → ℝ) (ha : ∀ h, 0 < a h) :
    (∑ h : H, b h) ^ 2 ≤ (∑ h : H, a h) * (∑ h : H, b h ^ 2 / a h) := by
  have hdiff : (∑ h : H, a h) * (∑ h : H, b h ^ 2 / a h) - (∑ h : H, b h) ^ 2 =
      (1 / 2 : ℝ) * ∑ h : H, ∑ k : H, (a h * a k) * (b k / a k - b h / a h) ^ 2 := by
    have hterm : ∀ h k : H, (a h * a k) * (b k / a k - b h / a h) ^ 2 =
        (a h * (b k ^ 2 / a k) - 2 * (b h * b k)) + a k * (b h ^ 2 / a h) := fun h k ↦ by
      have hah := (ha h).ne'; have hak := (ha k).ne'; field_simp [hah, hak]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ h : H, ∑ k : H, a h * (b k ^ 2 / a k) =
        (∑ h : H, a h) * (∑ k : H, b k ^ 2 / a k) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ h : H, ∑ k : H, 2 * (b h * b k) = 2 * (∑ h : H, b h) ^ 2 := by
      rw [sq]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : ∑ h : H, ∑ k : H, a k * (b h ^ 2 / a h) =
        (∑ k : H, a k) * (∑ h : H, b h ^ 2 / a h) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2, h3]; ring
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ∑ h : H, ∑ k : H, (a h * a k) * (b k / a k - b h / a h) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_pos (ha h) (ha k)).le (sq_nonneg _))
  linarith

/-- Universal Cauchy-Schwarz lower bound on stratified mean variance for every positive
allocation `a` with `∑_h a_h = n`. -/
theorem stratifiedMeanVariance_lower_bound (N S a : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (ha : ∀ h, 0 < a h) (han : ∑ h : H, a h = n) (hn : 0 < n) :
    (∑ h : H, N h * S h) ^ 2 / (n * (∑ h : H, N h) ^ 2) -
        (∑ h : H, N h * S h ^ 2) / (∑ h : H, N h) ^ 2 ≤
      stratifiedMeanVariance N S a := by
  rw [stratifiedMeanVariance_decomp N S a (fun h ↦ (hN h).ne') (fun h ↦ (ha h).ne')]
  have hcs := titu_sum_sq_div_ge (fun h ↦ N h * S h) a ha
  rw [han] at hcs
  have hdiv : (∑ h : H, N h * S h) ^ 2 / n ≤ ∑ h : H, (N h * S h) ^ 2 / a h := by
    rw [div_le_iff₀ hn]; linarith
  have hstep := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hdiv (∑ h : H, N h * S h ^ 2)) (by positivity : 0 ≤ 1 / (∑ h : H, N h) ^ 2)
  rwa [show (1 / (∑ h : H, N h) ^ 2) *
      ((∑ h : H, N h * S h) ^ 2 / n - ∑ h : H, N h * S h ^ 2) =
      (∑ h : H, N h * S h) ^ 2 / (n * (∑ h : H, N h) ^ 2) -
        (∑ h : H, N h * S h ^ 2) / (∑ h : H, N h) ^ 2 by ring] at hstep

/-- Exact closed-form stratified mean variance achieved by Neyman optimal allocation. -/
theorem stratifiedMeanVariance_neyman (N S : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n) :
    stratifiedMeanVariance N S (neymanAllocation N S n) =
      (∑ h : H, N h * S h) ^ 2 / (n * (∑ h : H, N h) ^ 2) -
        (∑ h : H, N h * S h ^ 2) / (∑ h : H, N h) ^ 2 := by
  by_cases hH : IsEmpty H
  · simp [stratifiedMeanVariance]
  · obtain ⟨h0⟩ := not_isEmpty_iff.mp hH
    have ha := neymanAllocation_pos N S n hN hS hn
    rw [stratifiedMeanVariance_decomp N S _ (fun h ↦ (hN h).ne') (fun h ↦ (ha h).ne')]
    have hNSpos : 0 < ∑ k : H, N k * S k :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hN k) (hS k)) ⟨h0, Finset.mem_univ h0⟩
    have hterm : ∀ h : H, (N h * S h) ^ 2 / neymanAllocation N S n h =
        (N h * S h) * ((∑ k : H, N k * S k) / n) := fun h ↦ by
      rw [neymanAllocation]; have hNhSh := (mul_pos (hN h) (hS h)).ne'
      field_simp [hNhSh, hNSpos.ne', hn.ne']
    simp_rw [hterm, ← Finset.sum_mul]; ring

/-- Neyman optimality theorem: among all positive allocations `a` summing to `n`, Neyman
allocation globally minimizes `stratifiedMeanVariance N S a`. -/
theorem stratifiedMeanVariance_neyman_le (N S a : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (ha : ∀ h, 0 < a h)
    (han : ∑ h : H, a h = n) (hn : 0 < n) :
    stratifiedMeanVariance N S (neymanAllocation N S n) ≤ stratifiedMeanVariance N S a := by
  rw [stratifiedMeanVariance_neyman N S n hN hS hn]
  exact stratifiedMeanVariance_lower_bound N S a n hN ha han hn

/-- Exact closed-form stratified mean variance under proportional allocation. -/
theorem stratifiedMeanVariance_proportional (N S : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hn : 0 < n) :
    stratifiedMeanVariance N S (proportionalAllocation N n) =
      (1 / (n * (∑ h : H, N h))) * (∑ h : H, N h * S h ^ 2) -
        (∑ h : H, N h * S h ^ 2) / (∑ h : H, N h) ^ 2 := by
  by_cases hH : IsEmpty H
  · simp [stratifiedMeanVariance]
  · obtain ⟨h0⟩ := not_isEmpty_iff.mp hH
    have hNtot : 0 < ∑ k : H, N k := Finset.sum_pos (fun k _ ↦ hN k) ⟨h0, Finset.mem_univ h0⟩
    have ha := proportionalAllocation_pos N n hN hn
    rw [stratifiedMeanVariance_decomp N S _ (fun h ↦ (hN h).ne') (fun h ↦ (ha h).ne')]
    have hsum : ∑ h : H, (N h * S h) ^ 2 / proportionalAllocation N n h =
        ((∑ k : H, N k) / n) * ∑ h : H, N h * S h ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [proportionalAllocation]; have hNh := (hN h).ne'; field_simp [hNh, hNtot.ne', hn.ne']
    rw [hsum]; field_simp [hNtot.ne', hn.ne']

/-- Exact variance gap between proportional and Neyman allocation:
`V_prop - V_opt = (1 / (n * N)) * ∑_h N_h (S_h - S̄)²`. -/
theorem stratifiedMeanVariance_prop_sub_neyman (N S : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n) :
    stratifiedMeanVariance N S (proportionalAllocation N n) -
        stratifiedMeanVariance N S (neymanAllocation N S n) =
      (1 / (n * (∑ h : H, N h))) *
        ∑ h : H, N h * (S h - weightedStratumMean N S) ^ 2 := by
  by_cases hH : IsEmpty H
  · simp [stratifiedMeanVariance]
  · obtain ⟨h0⟩ := not_isEmpty_iff.mp hH
    have hNtot : 0 < ∑ k : H, N k := Finset.sum_pos (fun k _ ↦ hN k) ⟨h0, Finset.mem_univ h0⟩
    rw [stratifiedMeanVariance_proportional N S n hN hn,
      stratifiedMeanVariance_neyman N S n hN hS hn]
    set Sbar := weightedStratumMean N S
    have hss : ∑ h : H, N h * (S h - Sbar) ^ 2 =
        (∑ h : H, N h * S h ^ 2) - (∑ h : H, N h * S h) ^ 2 / (∑ h : H, N h) := by
      have hexp : ∀ h : H, N h * (S h - Sbar) ^ 2 =
          (N h * S h ^ 2 - (2 * Sbar) * (N h * S h)) + Sbar ^ 2 * N h := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Sbar, weightedStratumMean]; field_simp [hNtot.ne']; ring
    rw [hss]; field_simp [hNtot.ne', hn.ne']; ring

/-- Neyman allocation never has larger variance than proportional allocation (`V_opt ≤ V_prop`). -/
theorem stratifiedMeanVariance_neyman_le_prop (N S : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n) :
    stratifiedMeanVariance N S (neymanAllocation N S n) ≤
      stratifiedMeanVariance N S (proportionalAllocation N n) := by
  by_cases hH : IsEmpty H
  · simp [stratifiedMeanVariance]
  · obtain ⟨h0⟩ := not_isEmpty_iff.mp hH
    have hNtot : 0 < ∑ k : H, N k := Finset.sum_pos (fun k _ ↦ hN k) ⟨h0, Finset.mem_univ h0⟩
    have hgap := stratifiedMeanVariance_prop_sub_neyman N S n hN hS hn
    have hnonneg : 0 ≤ (1 / (n * (∑ h : H, N h))) *
        ∑ h : H, N h * (S h - weightedStratumMean N S) ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun h _ ↦ mul_nonneg (hN h).le (sq_nonneg _))
    linarith

/-- Neyman allocation strictly improves upon proportional allocation (`V_opt < V_prop`) whenever
two strata have distinct standard deviations `S h₁ ≠ S h₂`. -/
theorem stratifiedMeanVariance_neyman_lt_prop (N S : H → ℝ) (n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n)
    {h₁ h₂ : H} (hne : S h₁ ≠ S h₂) :
    stratifiedMeanVariance N S (neymanAllocation N S n) <
      stratifiedMeanVariance N S (proportionalAllocation N n) := by
  have hNtot : 0 < ∑ k : H, N k := Finset.sum_pos (fun k _ ↦ hN k) ⟨h₁, Finset.mem_univ h₁⟩
  have hgap := stratifiedMeanVariance_prop_sub_neyman N S n hN hS hn
  set Sbar := weightedStratumMean N S
  have hex : ∃ h : H, S h ≠ Sbar := by
    by_cases h1 : S h₁ = Sbar
    · exact ⟨h₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨h₁, h1⟩
  obtain ⟨hstar, hstar_ne⟩ := hex
  have hterm_pos : 0 < N hstar * (S hstar - Sbar) ^ 2 :=
    mul_pos (hN hstar) (sq_pos_of_ne_zero (sub_ne_zero.mpr hstar_ne))
  have hsum_pos : 0 < ∑ h : H, N h * (S h - Sbar) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun h ↦ N h * (S h - Sbar) ^ 2)
        (fun h _ ↦ mul_nonneg (hN h).le (sq_nonneg _)) (Finset.mem_univ hstar))
  have hpos : 0 < (1 / (n * (∑ h : H, N h))) * ∑ h : H, N h * (S h - Sbar) ^ 2 :=
    mul_pos (by positivity) hsum_pos
  linarith

/-- Unconditional variance ordering for with-replacement (or population-variance) stratified
sampling: `V_WR(neyman) ≤ V_WR(prop) ≤ σ² / n`. -/
theorem stratifiedMeanVarianceWR_chain (N σ μ : H → ℝ) (σ_tot μ_tot n : ℝ)
    (hN : ∀ h, 0 < N h) (hσ : ∀ h, 0 < σ h) (hn : 0 < n)
    (hanova : (∑ h : H, N h) * σ_tot ^ 2 =
      (∑ h : H, N h * σ h ^ 2) + ∑ h : H, N h * (μ h - μ_tot) ^ 2) :
    stratifiedMeanVarianceWR N σ (neymanAllocation N σ n) ≤
        stratifiedMeanVarianceWR N σ (proportionalAllocation N n) ∧
      stratifiedMeanVarianceWR N σ (proportionalAllocation N n) ≤ σ_tot ^ 2 / n := by
  by_cases hH : IsEmpty H
  · simp only [stratifiedMeanVarianceWR, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact ⟨le_rfl, div_nonneg (sq_nonneg _) hn.le⟩
  · obtain ⟨h0⟩ := not_isEmpty_iff.mp hH
    have hNtot : 0 < ∑ k : H, N k := Finset.sum_pos (fun k _ ↦ hN k) ⟨h0, Finset.mem_univ h0⟩
    have hNσpos : 0 < ∑ k : H, N k * σ k :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hN k) (hσ k)) ⟨h0, Finset.mem_univ h0⟩
    have hopt_eq : stratifiedMeanVarianceWR N σ (neymanAllocation N σ n) =
        (∑ h : H, N h * σ h) ^ 2 / (n * (∑ h : H, N h) ^ 2) := by
      rw [stratifiedMeanVarianceWR]
      have hterm : ∀ h : H, N h ^ 2 * (σ h ^ 2 / neymanAllocation N σ n h) =
          (N h * σ h) * ((∑ k : H, N k * σ k) / n) := fun h ↦ by
        rw [neymanAllocation]; have hNh := (hN h).ne'; have hσh := (hσ h).ne'
        field_simp [hNh, hσh, hNσpos.ne', hn.ne']
      simp_rw [hterm, ← Finset.sum_mul]; ring
    have hprop_eq : stratifiedMeanVarianceWR N σ (proportionalAllocation N n) =
        (∑ h : H, N h * σ h ^ 2) / (n * (∑ h : H, N h)) := by
      rw [stratifiedMeanVarianceWR]
      have hterm : ∀ h : H, N h ^ 2 * (σ h ^ 2 / proportionalAllocation N n h) =
          ((∑ k : H, N k) / n) * (N h * σ h ^ 2) := fun h ↦ by
        rw [proportionalAllocation]; have hNh := (hN h).ne'; field_simp [hNh, hNtot.ne', hn.ne']
      simp_rw [hterm, ← Finset.mul_sum]; field_simp [hNtot.ne', hn.ne']
    constructor
    · rw [hopt_eq, hprop_eq]
      have hcs : (∑ h : H, N h * σ h) ^ 2 ≤ (∑ h : H, N h) * (∑ h : H, N h * σ h ^ 2) := by
        have h := titu_sum_sq_div_ge (fun h ↦ N h * σ h) N hN
        have hs : ∀ h : H, (N h * σ h) ^ 2 / N h = N h * σ h ^ 2 := fun h ↦ by
          have hNh := (hN h).ne'; field_simp [hNh]
        simpa only [hs] using h
      rw [div_le_div_iff₀ (by positivity : 0 < n * (∑ h : H, N h) ^ 2) (mul_pos hn hNtot)]
      have hpos : 0 < n * (∑ h : H, N h) := mul_pos hn hNtot
      nlinarith
    · rw [hprop_eq]
      have hbet : 0 ≤ ∑ h : H, N h * (μ h - μ_tot) ^ 2 :=
        Finset.sum_nonneg fun h _ ↦ mul_nonneg (hN h).le (sq_nonneg _)
      have hle : ∑ h : H, N h * σ h ^ 2 ≤ (∑ h : H, N h) * σ_tot ^ 2 := by linarith
      rw [div_le_div_iff₀ (mul_pos hn hNtot) hn]; nlinarith

/-- Exact Cochran finite-population identity comparing SRSWOR and proportional stratified mean
variances for Bessel-corrected variances. -/
theorem cochran_srs_sub_prop_variance (N S μ : H → ℝ) (S_tot μ_tot n : ℝ)
    (hN : ∀ h, 0 < N h) (hn : 0 < n) (hN_gt_one : 1 < ∑ h : H, N h)
    (hanova : ((∑ h : H, N h) - 1) * S_tot ^ 2 =
      (∑ h : H, (N h - 1) * S h ^ 2) + ∑ h : H, N h * (μ h - μ_tot) ^ 2) :
    (1 - n / (∑ h : H, N h)) * (S_tot ^ 2 / n) -
        stratifiedMeanVariance N S (proportionalAllocation N n) =
      (((∑ h : H, N h) - n) / (n * (∑ h : H, N h) * ((∑ h : H, N h) - 1))) *
        ((∑ h : H, N h * (μ h - μ_tot) ^ 2) -
          (1 / (∑ h : H, N h)) * ∑ h : H, ((∑ k : H, N k) - N h) * S h ^ 2) := by
  rw [stratifiedMeanVariance_proportional N S n hN hn]
  set Ntot := ∑ h : H, N h
  have hNpos : 0 < Ntot := by linarith
  have hNm1 : 0 < Ntot - 1 := by linarith
  have hS_tot : S_tot ^ 2 =
      ((∑ h : H, (N h - 1) * S h ^ 2) + ∑ h : H, N h * (μ h - μ_tot) ^ 2) / (Ntot - 1) := by
    rw [eq_div_iff hNm1.ne']; linarith
  have hcorr : ∑ h : H, (Ntot - N h) * S h ^ 2 =
      Ntot * (∑ h : H, S h ^ 2) - ∑ h : H, N h * S h ^ 2 := by
    have h : ∀ h : H, (Ntot - N h) * S h ^ 2 = Ntot * S h ^ 2 - N h * S h ^ 2 := fun _ ↦ by ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hwithin : ∑ h : H, (N h - 1) * S h ^ 2 =
      (∑ h : H, N h * S h ^ 2) - ∑ h : H, S h ^ 2 := by
    have h : ∀ h : H, (N h - 1) * S h ^ 2 = N h * S h ^ 2 - S h ^ 2 := fun _ ↦ by ring
    simp_rw [h, Finset.sum_sub_distrib]
  rw [hS_tot, hwithin, hcorr]; field_simp [hNpos.ne', hNm1.ne', hn.ne']; ring

/-- Cochran's variance ordering `V_opt ≤ V_prop ≤ V_SRS` under finite-population sampling whenever
`n ≤ N` and the between-stratum SS dominates `(1 / N) * ∑_h (N - N_h) S_h²`. -/
theorem cochran_stratified_variance_chain (N S μ : H → ℝ) (S_tot μ_tot n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n)
    (hn_le : n ≤ ∑ h : H, N h) (hN_gt_one : 1 < ∑ h : H, N h)
    (hanova : ((∑ h : H, N h) - 1) * S_tot ^ 2 =
      (∑ h : H, (N h - 1) * S h ^ 2) + ∑ h : H, N h * (μ h - μ_tot) ^ 2)
    (hdom : (1 / (∑ h : H, N h)) * ∑ h : H, ((∑ k : H, N k) - N h) * S h ^ 2 ≤
      ∑ h : H, N h * (μ h - μ_tot) ^ 2) :
    stratifiedMeanVariance N S (neymanAllocation N S n) ≤
        stratifiedMeanVariance N S (proportionalAllocation N n) ∧
      stratifiedMeanVariance N S (proportionalAllocation N n) ≤
        (1 - n / (∑ h : H, N h)) * (S_tot ^ 2 / n) := by
  refine ⟨stratifiedMeanVariance_neyman_le_prop N S n hN hS hn, ?_⟩
  have hcoch := cochran_srs_sub_prop_variance N S μ S_tot μ_tot n hN hn hN_gt_one hanova
  have hfac : 0 ≤ ((∑ h : H, N h) - n) / (n * (∑ h : H, N h) * ((∑ h : H, N h) - 1)) := by
    have h1 : 0 ≤ (∑ h : H, N h) - n := sub_nonneg.mpr hn_le
    have h2 : 0 < ∑ h : H, N h := by linarith
    have h3 : 0 < (∑ h : H, N h) - 1 := by linarith
    exact div_nonneg h1 (by positivity)
  have hdiff : 0 ≤ (1 - n / (∑ h : H, N h)) * (S_tot ^ 2 / n) -
      stratifiedMeanVariance N S (proportionalAllocation N n) := by
    rw [hcoch]; exact mul_nonneg hfac (sub_nonneg.mpr hdom)
  linarith

/-- Bundled Neyman optimal allocation theorem for stratified sampling. -/
theorem neymanOptimalAllocation_stratifiedVariance (N S μ : H → ℝ) (S_tot μ_tot n : ℝ)
    (hN : ∀ h, 0 < N h) (hS : ∀ h, 0 < S h) (hn : 0 < n) (hN_gt_one : 1 < ∑ h : H, N h)
    (hanova : ((∑ h : H, N h) - 1) * S_tot ^ 2 =
      (∑ h : H, (N h - 1) * S h ^ 2) + ∑ h : H, N h * (μ h - μ_tot) ^ 2) :
    (∀ a : H → ℝ, (∀ h, 0 < a h) → ∑ h : H, a h = n →
      stratifiedMeanVariance N S (neymanAllocation N S n) ≤ stratifiedMeanVariance N S a) ∧
    (stratifiedMeanVariance N S (proportionalAllocation N n) -
        stratifiedMeanVariance N S (neymanAllocation N S n) =
      (1 / (n * (∑ h : H, N h))) *
        ∑ h : H, N h * (S h - weightedStratumMean N S) ^ 2) ∧
    (stratifiedMeanVariance N S (neymanAllocation N S n) ≤
      stratifiedMeanVariance N S (proportionalAllocation N n)) ∧
    ((1 - n / (∑ h : H, N h)) * (S_tot ^ 2 / n) -
        stratifiedMeanVariance N S (proportionalAllocation N n) =
      (((∑ h : H, N h) - n) / (n * (∑ h : H, N h) * ((∑ h : H, N h) - 1))) *
        ((∑ h : H, N h * (μ h - μ_tot) ^ 2) -
          (1 / (∑ h : H, N h)) * ∑ h : H, ((∑ k : H, N k) - N h) * S h ^ 2)) :=
  ⟨fun a ha han ↦ stratifiedMeanVariance_neyman_le N S a n hN hS ha han hn,
    stratifiedMeanVariance_prop_sub_neyman N S n hN hS hn,
    stratifiedMeanVariance_neyman_le_prop N S n hN hS hn,
    cochran_srs_sub_prop_variance N S μ S_tot μ_tot n hN hn hN_gt_one hanova⟩

end StratifiedNeyman

section StratifiedANOVA

variable {U H : Type*} [Fintype U] [DecidableEq H]

/-- The subset of population units belonging to stratum `h`. -/
def stratumUnits (stratum : U → H) (h : H) : Finset U :=
  Finset.univ.filter fun i ↦ stratum i = h

/-- Stratum mean `μ_h = (∑_{i ∈ U_h} y_i) / N_h`. -/
def stratumMean (stratum : U → H) (y : U → ℝ) (h : H) : ℝ :=
  (∑ i ∈ stratumUnits stratum h, y i) / (stratumUnits stratum h).card

/-- Stratum population variance `σ_h² = (∑_{i ∈ U_h} (y_i - μ_h)²) / N_h`. -/
def stratumPopVar (stratum : U → H) (y : U → ℝ) (h : H) : ℝ :=
  (∑ i ∈ stratumUnits stratum h, (y i - stratumMean stratum y h) ^ 2) /
    (stratumUnits stratum h).card

/-- Exact ANOVA sum-of-squares decomposition for any partitioned finite population `U → H`. -/
theorem stratified_anova_sum_sq [Fintype H] (stratum : U → H) (y : U → ℝ) :
    ∑ i : U, (y i - popMean y) ^ 2 =
      (∑ h : H, ∑ i ∈ stratumUnits stratum h, (y i - stratumMean stratum y h) ^ 2) +
        ∑ h : H, ((stratumUnits stratum h).card : ℝ) *
          (stratumMean stratum y h - popMean y) ^ 2 := by
  have hpart : ∑ i : U, (y i - popMean y) ^ 2 =
      ∑ h : H, ∑ i ∈ stratumUnits stratum h, (y i - popMean y) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := stratum) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]; rfl
  rw [hpart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  set Uh := stratumUnits stratum h
  set μh := stratumMean stratum y h
  set μ := popMean y
  by_cases hcard : Uh.card = 0
  · have hempty : Uh = ∅ := Finset.card_eq_zero.mp hcard
    simp [hempty]
  · have hcardR : (Uh.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    have hcent : ∑ i ∈ Uh, (y i - μh) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        show μh = (∑ i ∈ Uh, y i) / (Uh.card : ℝ) from rfl, mul_div_cancel₀ _ hcardR, sub_self]
    have hexp : ∀ i ∈ Uh, (y i - μ) ^ 2 =
        ((y i - μh) ^ 2 + 2 * (μh - μ) * (y i - μh)) + (μh - μ) ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcent, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Exact Law of Total Variance for a stratified finite population:
`∑_h N_h σ_h² + ∑_h N_h (μ_h - Ȳ)² = N σ²`. -/
theorem stratified_anova_popVar [Fintype H] (stratum : U → H) (y : U → ℝ)
    (hN : 1 ≤ Fintype.card U) :
    (∑ h : H, ((stratumUnits stratum h).card : ℝ) * stratumPopVar stratum y h) +
        (∑ h : H, ((stratumUnits stratum h).card : ℝ) *
          (stratumMean stratum y h - popMean y) ^ 2) =
      (Fintype.card U : ℝ) * popVar y := by
  have hNpos : (Fintype.card U : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hN
    exact this.ne'
  have h1 : ∀ h : H, ((stratumUnits stratum h).card : ℝ) * stratumPopVar stratum y h =
      ∑ i ∈ stratumUnits stratum h, (y i - stratumMean stratum y h) ^ 2 := fun h ↦ by
    by_cases hc : (stratumUnits stratum h).card = 0
    · have hempty : stratumUnits stratum h = ∅ := Finset.card_eq_zero.mp hc
      simp [hempty]
    · rw [stratumPopVar, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)]
  simp_rw [h1]
  rw [← stratified_anova_sum_sq stratum y, popVar, mul_div_cancel₀ _ hNpos]

end StratifiedANOVA

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private def fin3Pair01 : Finset (Fin 3) := {0, 1}

private def fin3Pair02 : Finset (Fin 3) := {0, 2}

private def fin3Pair12 : Finset (Fin 3) := {1, 2}

private def fin3UnequalProb (S : Finset (Fin 3)) : ℝ :=
  if S = fin3Pair01 then (1 / 2 : ℝ)
  else if S = fin3Pair02 then (1 / 3 : ℝ)
  else if S = fin3Pair12 then (1 / 6 : ℝ)
  else 0

private lemma sum_fin3UnequalProb_eq (f : Finset (Fin 3) → ℝ) :
    ∑ S : Finset (Fin 3), fin3UnequalProb S * f S =
      (1 / 2 : ℝ) * f fin3Pair01 + (1 / 3 : ℝ) * f fin3Pair02 + (1 / 6 : ℝ) * f fin3Pair12 := by
  have hsupp : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 3))),
      S ∉ ({fin3Pair01, fin3Pair02, fin3Pair12} : Finset (Finset (Fin 3))) →
        fin3UnequalProb S * f S = 0 := fun S _ hS ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    simp [fin3UnequalProb, hS.1, hS.2.1, hS.2.2]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp]
  have hne : fin3Pair01 ≠ fin3Pair02 ∧ fin3Pair01 ≠ fin3Pair12 ∧ fin3Pair02 ≠ fin3Pair12 :=
    ⟨by decide, by decide, by decide⟩
  rw [Finset.sum_insert (by simp [hne.1, hne.2.1]),
    Finset.sum_insert (by simp [hne.2.2]), Finset.sum_singleton]
  simp [fin3UnequalProb, hne.1.symm, hne.2.1.symm, hne.2.2.symm]; ring

/-- Concrete unequal-probability fixed-size (`n = 2`) sampling design on `Fin 3` with
`p({0,1}) = 1/2`, `p({0,2}) = 1/3`, and `p({1,2}) = 1/6`. -/
def fin3UnequalDesign : SamplingDesign (Fin 3) where
  prob := fin3UnequalProb
  prob_nonneg S := by unfold fin3UnequalProb; split_ifs <;> norm_num
  sum_prob_eq_one := by
    have h := sum_fin3UnequalProb_eq (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h; rw [h]; norm_num

/-- `fin3UnequalDesign` is a fixed-size design of sample size `2`. -/
theorem fin3UnequalDesign_isFixedSize : IsFixedSizeDesign fin3UnequalDesign 2 := by
  intro S hS; change fin3UnequalProb S ≠ 0 at hS; unfold fin3UnequalProb at hS
  split_ifs at hS with h1 h2 h3
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · exact (hS rfl).elim

/-- `fin3UnequalDesign` has unequal first-order inclusion probabilities (`π_0 = 5/6 ≠ 1/2 = π_2`).
-/
theorem fin3UnequalDesign_firstOrderIncl_neq :
    firstOrderIncl fin3UnequalDesign 0 ≠ firstOrderIncl fin3UnequalDesign 2 := by
  have heval : ∀ i : Fin 3, firstOrderIncl fin3UnequalDesign i =
      (1 / 2 : ℝ) * (if i ∈ fin3Pair01 then 1 else 0) +
        (1 / 3 : ℝ) * (if i ∈ fin3Pair02 then 1 else 0) +
        (1 / 6 : ℝ) * (if i ∈ fin3Pair12 then 1 else 0) := fun i ↦ by
    have h : firstOrderIncl fin3UnequalDesign i =
        ∑ S : Finset (Fin 3), fin3UnequalProb S * (if i ∈ S then (1 : ℝ) else 0) := by
      rw [firstOrderIncl_def]
      exact Finset.sum_congr rfl fun S _ ↦ by
        change (if i ∈ S then fin3UnequalProb S else 0) = _; split_ifs <;> ring
    rw [h, sum_fin3UnequalProb_eq]
  rw [heval 0, heval 2]; simp [fin3Pair01, fin3Pair02, fin3Pair12]; norm_num

/-- Every pair of units in `fin3UnequalDesign` has strictly positive second-order inclusion
probability. -/
theorem fin3UnequalDesign_secondOrderIncl_pos (i j : Fin 3) :
    0 < secondOrderIncl fin3UnequalDesign i j := by
  have heval : secondOrderIncl fin3UnequalDesign i j =
      (1 / 2 : ℝ) * (if i ∈ fin3Pair01 ∧ j ∈ fin3Pair01 then 1 else 0) +
        (1 / 3 : ℝ) * (if i ∈ fin3Pair02 ∧ j ∈ fin3Pair02 then 1 else 0) +
        (1 / 6 : ℝ) * (if i ∈ fin3Pair12 ∧ j ∈ fin3Pair12 then 1 else 0) := by
    have h : secondOrderIncl fin3UnequalDesign i j =
        ∑ S : Finset (Fin 3), fin3UnequalProb S * (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) := by
      rw [secondOrderIncl_def]
      exact Finset.sum_congr rfl fun S _ ↦ by
        change (if i ∈ S ∧ j ∈ S then fin3UnequalProb S else 0) = _; split_ifs <;> ring
    rw [h, sum_fin3UnequalProb_eq]
  rw [heval]; fin_cases i <;> fin_cases j <;> simp [fin3Pair01, fin3Pair02, fin3Pair12] <;> norm_num

/-- Non-vacuity and sharpness witness for `horvitzThompson_unbiased_senYatesGrundyVar` on a
genuinely unequal-probability fixed-size design (`Fin 3`, `n = 2`). -/
theorem fin3UnequalDesign_ht_syg_witness (y : Fin 3 → ℝ) :
    firstOrderIncl fin3UnequalDesign 0 ≠ firstOrderIncl fin3UnequalDesign 2 ∧
      designExpectation fin3UnequalDesign (horvitzThompsonEstimator fin3UnequalDesign y) =
        ∑ i : Fin 3, y i ∧
      designVariance fin3UnequalDesign (horvitzThompsonEstimator fin3UnequalDesign y) =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (firstOrderIncl fin3UnequalDesign i * firstOrderIncl fin3UnequalDesign j -
            secondOrderIncl fin3UnequalDesign i j) *
            (y i / firstOrderIncl fin3UnequalDesign i -
              y j / firstOrderIncl fin3UnequalDesign j) ^ 2 ∧
      designExpectation fin3UnequalDesign (sygVarianceEstimator fin3UnequalDesign y) =
        designVariance fin3UnequalDesign (horvitzThompsonEstimator fin3UnequalDesign y) := by
  have hπ₁ : ∀ i : Fin 3, 0 < firstOrderIncl fin3UnequalDesign i :=
    fun i ↦ by simpa only [secondOrderIncl_self] using fin3UnequalDesign_secondOrderIncl_pos i i
  have hmain := horvitzThompson_unbiased_senYatesGrundyVar y fin3UnequalDesign_isFixedSize hπ₁
  exact ⟨fin3UnequalDesign_firstOrderIncl_neq, hmain.1, hmain.2.2.1,
    hmain.2.2.2 fin3UnequalDesign_secondOrderIncl_pos⟩

/-- Concrete two-stratum witness (`N = (10, 10)`, `S = (1, 3)`, `μ = (0, 10)`, `n = 4`)
demonstrating strict variance dominance `V_opt = 3/4 < 1 = V_prop < 118/19 = V_SRS`. -/
theorem twoStratum_strict_dominance_witness :
    let N : Fin 2 → ℝ := fun _ ↦ 10
    let S : Fin 2 → ℝ := fun h ↦ if h = 0 then 1 else 3
    let μ : Fin 2 → ℝ := fun h ↦ if h = 0 then 0 else 10
    let n : ℝ := 4
    let S_tot_sq : ℝ := 590 / 19
    ((∑ h : Fin 2, N h) - 1) * S_tot_sq =
        (∑ h : Fin 2, (N h - 1) * S h ^ 2) + ∑ h : Fin 2, N h * (μ h - 5) ^ 2 ∧
      stratifiedMeanVariance N S (neymanAllocation N S n) = 3 / 4 ∧
      stratifiedMeanVariance N S (proportionalAllocation N n) = 1 ∧
      (1 - n / (∑ h : Fin 2, N h)) * (S_tot_sq / n) = 118 / 19 ∧
      stratifiedMeanVariance N S (neymanAllocation N S n) <
        stratifiedMeanVariance N S (proportionalAllocation N n) ∧
      stratifiedMeanVariance N S (proportionalAllocation N n) <
        (1 - n / (∑ h : Fin 2, N h)) * (S_tot_sq / n) := by
  intro N S μ n S_tot_sq
  have hN : ∀ h : Fin 2, 0 < N h := fun _ ↦ by norm_num [N]
  have hS : ∀ h : Fin 2, 0 < S h := fun h ↦ by fin_cases h <;> norm_num [S]
  have hn : 0 < n := by norm_num [n]
  have hNsum : ∑ h : Fin 2, N h = 20 := by simp [N]; norm_num
  have hNSsum : ∑ h : Fin 2, N h * S h = 40 := by simp [Fin.sum_univ_two, N, S]; norm_num
  have hNS2sum : ∑ h : Fin 2, N h * S h ^ 2 = 100 := by simp [Fin.sum_univ_two, N, S]; norm_num
  have hanova : ((∑ h : Fin 2, N h) - 1) * S_tot_sq =
      (∑ h : Fin 2, (N h - 1) * S h ^ 2) + ∑ h : Fin 2, N h * (μ h - 5) ^ 2 := by
    simp [Fin.sum_univ_two, N, S, μ, S_tot_sq]; norm_num
  have hopt : stratifiedMeanVariance N S (neymanAllocation N S n) = 3 / 4 := by
    rw [stratifiedMeanVariance_neyman N S n hN hS hn, hNsum, hNSsum, hNS2sum]; norm_num [n]
  have hprop : stratifiedMeanVariance N S (proportionalAllocation N n) = 1 := by
    rw [stratifiedMeanVariance_proportional N S n hN hn, hNsum, hNS2sum]; norm_num [n]
  have hsrs : (1 - n / (∑ h : Fin 2, N h)) * (S_tot_sq / n) = 118 / 19 := by
    rw [hNsum]; norm_num [n, S_tot_sq]
  exact ⟨hanova, hopt, hprop, hsrs, by linarith, by linarith⟩

end Witnesses

end

end

end Statistics.KrigingHorvitzResolution
