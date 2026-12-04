module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.ProbabilityMassFunction.TotalVariation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Total Variation Distance and Le Cam's Two-Point Method

Finite-alphabet probability mass vectors, total variation distance (normalized to `[0, 1]`),
equivalent positive-part and likelihood-ratio representations, convexity under mixtures, data
processing under stochastic kernels, comparison with `MeasureTheory.tvDist`, and Le Cam's
deterministic, randomized, and side-information two-point hypothesis-testing lower bounds.

## Main declarations

- **Finite probability distributions & total variation distance**:
  `Statistics.IsFiniteProbDist`, `Statistics.isFiniteProbDist_pmf`, `Statistics.finiteTVDist`,
  `Statistics.finiteTVDist_eq_sum_max_zero_sub`,
  `Statistics.finiteTVDist_eq_sum_mul_max_zero_one_sub_div`, `Statistics.finiteTVDist_le_sum_min`,
  `Statistics.finiteTVDist_mixture_right_le`, `Statistics.finiteTVDist_mixture_left_le`,
  `Statistics.finiteTVDist_pushforward_le`, `Statistics.finiteTVDist_pmf_eq_half_tvDist`,
  `Statistics.two_mul_finiteTVDist_pmf_eq_tvDist`.
- **Le Cam's two-point method & side-information bounds**:
  `Statistics.binaryDistinguishSuccess`, `Statistics.randBinaryDistinguishSuccess`,
  `Statistics.randBinaryDistinguishSuccess_le`, `Statistics.binaryDistinguishSuccess_le`,
  `Statistics.le_finiteTVDist_of_binaryDistinguishSuccess`,
  `Statistics.le_finiteTVDist_of_randBinaryDistinguishSuccess`, `Statistics.mlBinaryDecision`,
  `Statistics.binaryDistinguishSuccess_mlBinaryDecision_eq`,
  `Statistics.exists_binaryDistinguishSuccess_eq`, `Statistics.avg_binaryDistinguishSuccess_le`,
  `Statistics.le_avg_finiteTVDist_of_avg_binaryDistinguishSuccess`.
- **Positive & negative witnesses**:
  `Statistics.bernoulliFinTwo`, `Statistics.finiteTVDist_bernoulliFinTwo_witness`,
  `Statistics.exists_binaryDistinguishSuccess_bernoulliFinTwo_witness`,
  `Statistics.not_isFiniteProbDist_neg_witness`, `Statistics.exists_not_isFiniteProbDist_fin_two`.
-/

public section

open scoped BigOperators ENNReal

namespace Statistics

/-! ### Finite Probability Distributions -/

/-- A real-valued weight vector on a finite type `α` is a finite probability distribution if every
entry is nonnegative and the entries sum to `1`. -/
@[expose]
def IsFiniteProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Definitional unfolding of `IsFiniteProbDist`. -/
theorem isFiniteProbDist_def {α : Type*} [Fintype α] (p : α → ℝ) :
    IsFiniteProbDist p = ((∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1) :=
  rfl

/-- Characterization of `IsFiniteProbDist` as entrywise nonnegativity and unit total mass. -/
@[simp]
theorem isFiniteProbDist_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    IsFiniteProbDist p ↔ (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1 :=
  Iff.rfl

/-- Every probability weight in a finite probability distribution is nonnegative. -/
theorem IsFiniteProbDist.nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsFiniteProbDist p) (x : α) : 0 ≤ p x :=
  hp.1 x

/-- The probability weights of a finite probability distribution sum to `1`. -/
theorem IsFiniteProbDist.sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsFiniteProbDist p) : ∑ x : α, p x = 1 :=
  hp.2

/-- Every probability weight in a finite probability distribution is at most `1`. -/
theorem IsFiniteProbDist.le_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsFiniteProbDist p) (x : α) : p x ≤ 1 := by
  calc
    p x ≤ ∑ y : α, p y :=
      Finset.single_le_sum (fun y _ ↦ hp.nonneg y) (Finset.mem_univ x)
    _ = 1 := hp.sum_eq_one

/-- Every probability weight in a finite probability distribution lies in `[0, 1]`. -/
theorem IsFiniteProbDist.mem_Icc {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsFiniteProbDist p) (x : α) : p x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.nonneg x, hp.le_one x⟩

/-- The real-valued mass function of a `PMF` on a finite type is a finite probability
distribution. -/
theorem isFiniteProbDist_pmf {α : Type*} [Fintype α] (p : PMF α) :
    IsFiniteProbDist (fun x ↦ (p x).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hne : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ :=
    fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (p.coe_le_one x)
  have hsum : ∑ x : α, p x = 1 :=
    (p.2.unique (hasSum_fintype _)).symm
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-! ### Finite Total Variation Distance -/

/-- Total variation distance between two real-valued functions on a finite type `α`, normalized by
`1 / 2` so that probability distributions have distance in `[0, 1]`. -/
@[expose]
noncomputable def finiteTVDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Definitional unfolding of `finiteTVDist`. -/
theorem finiteTVDist_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    finiteTVDist p q = (1 / 2 : ℝ) * ∑ x : α, |p x - q x| :=
  rfl

/-- Applied unfolding lemma for `finiteTVDist`. -/
@[simp]
theorem finiteTVDist_apply {α : Type*} [Fintype α] (p q : α → ℝ) :
    finiteTVDist p q = (1 / 2 : ℝ) * ∑ x : α, |p x - q x| :=
  rfl

/-- `finiteTVDist` is always nonnegative. -/
theorem finiteTVDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ finiteTVDist p q := by
  rw [finiteTVDist_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ abs_nonneg _)

/-- The finite total variation distance from any vector to itself is `0`. -/
theorem finiteTVDist_self {α : Type*} [Fintype α] (p : α → ℝ) :
    finiteTVDist p p = 0 := by
  simp

/-- `finiteTVDist` is symmetric. -/
theorem finiteTVDist_comm {α : Type*} [Fintype α] (p q : α → ℝ) :
    finiteTVDist p q = finiteTVDist q p := by
  simp only [finiteTVDist_def, abs_sub_comm]

/-- Triangle inequality for `finiteTVDist`. -/
theorem finiteTVDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    finiteTVDist p r ≤ finiteTVDist p q + finiteTVDist q r := by
  simp only [finiteTVDist_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  exact abs_sub_le (p x) (q x) (r x)

/-- For two finite probability distributions, `finiteTVDist` is at most `1`. -/
theorem finiteTVDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsFiniteProbDist p) (hq : IsFiniteProbDist q) :
    finiteTVDist p q ≤ 1 := by
  rw [finiteTVDist_def]
  have hsum : ∑ x : α, |p x - q x| ≤ 2 := by
    calc
      ∑ x : α, |p x - q x| ≤ ∑ x : α, (p x + q x) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        calc
          |p x - q x| ≤ |p x| + |q x| := abs_sub (p x) (q x)
          _ = p x + q x := by rw [abs_of_nonneg (hp.nonneg x), abs_of_nonneg (hq.nonneg x)]
      _ = (∑ x : α, p x) + ∑ x : α, q x := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [hp.sum_eq_one, hq.sum_eq_one]
      _ = 2 := by norm_num
  linarith

private lemma abs_eq_two_mul_max_zero_sub (a : ℝ) : |a| = 2 * max 0 a - a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_right ha]
    ring
  · rw [abs_of_nonpos ha, max_eq_left ha]
    ring

/-- Positive-part formula for `finiteTVDist` whenever `p` and `q` have the same total mass. -/
theorem finiteTVDist_eq_sum_max_zero_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hsum : ∑ x : α, p x = ∑ x : α, q x) :
    finiteTVDist p q = ∑ x : α, max 0 (p x - q x) := by
  rw [finiteTVDist_def]
  have h1 :
      ∑ x : α, |p x - q x| =
        2 * (∑ x : α, max 0 (p x - q x)) - ((∑ x : α, p x) - ∑ x : α, q x) := by
    simp_rw [abs_eq_two_mul_max_zero_sub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  linarith

/-- Likelihood-ratio representation of `finiteTVDist` when `q` is absolutely continuous with
respect to `p` (`p x = 0 → q x = 0`). -/
theorem finiteTVDist_eq_sum_mul_max_zero_one_sub_div {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = ∑ x : α, q x)
    (habs : ∀ x, p x = 0 → q x = 0) :
    finiteTVDist p q = ∑ x : α, p x * max 0 (1 - q x / p x) := by
  rw [finiteTVDist_eq_sum_max_zero_sub hsum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hp x) with hpx | hpx
  · have hqx : q x = 0 := habs x hpx.symm
    simp [← hpx, hqx]
  · rw [mul_max_of_nonneg _ _ hpx.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hpx.ne']

/-- Minimum-mass upper bound on `finiteTVDist` for equal-mass nonnegative vectors. -/
theorem finiteTVDist_le_sum_min {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsum : ∑ x : α, p x = ∑ x : α, q x) :
    finiteTVDist p q ≤ ∑ x : α, min (p x) |p x - q x| := by
  rw [finiteTVDist_eq_sum_max_zero_sub hsum]
  refine Finset.sum_le_sum fun x _ ↦ le_min ?_ ?_
  · exact max_le (hp x) (sub_le_self (p x) (hq x))
  · exact max_le (abs_nonneg _) (le_abs_self _)

/-! ### Convexity, Data Processing, and Bridge to `MeasureTheory.tvDist` -/

/-- Right-argument convexity of `finiteTVDist` under finite convex combinations. -/
theorem finiteTVDist_mixture_right_le {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → ℝ) (w : ι → ℝ) (q : ι → α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) :
    finiteTVDist p (fun x ↦ ∑ i : ι, w i * q i x) ≤ ∑ i : ι, w i * finiteTVDist p (q i) := by
  simp only [finiteTVDist_def]
  have h1 :
      ∑ x : α, |p x - ∑ i : ι, w i * q i x| ≤
        ∑ i : ι, w i * ∑ x : α, |p x - q i x| := by
    calc
      ∑ x : α, |p x - ∑ i : ι, w i * q i x| ≤
          ∑ x : α, ∑ i : ι, w i * |p x - q i x| := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hdiff : p x - ∑ i : ι, w i * q i x = ∑ i : ι, w i * (p x - q i x) := by
          calc
            p x - ∑ i : ι, w i * q i x = (∑ i : ι, w i) * p x - ∑ i : ι, w i * q i x := by
              rw [hsum, one_mul]
            _ = (∑ i : ι, w i * p x) - ∑ i : ι, w i * q i x := by rw [Finset.sum_mul]
            _ = ∑ i : ι, w i * (p x - q i x) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        rw [hdiff]
        calc
          |∑ i : ι, w i * (p x - q i x)| ≤ ∑ i : ι, |w i * (p x - q i x)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : ι, w i * |p x - q i x| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw i)]
      _ = ∑ i : ι, ∑ x : α, w i * |p x - q i x| := Finset.sum_comm
      _ = ∑ i : ι, w i * ∑ x : α, |p x - q i x| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
  calc
    (1 / 2 : ℝ) * ∑ x : α, |p x - ∑ i : ι, w i * q i x| ≤
        (1 / 2 : ℝ) * ∑ i : ι, w i * ∑ x : α, |p x - q i x| :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = ∑ i : ι, w i * ((1 / 2 : ℝ) * ∑ x : α, |p x - q i x|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Left-argument convexity of `finiteTVDist` under finite convex combinations. -/
theorem finiteTVDist_mixture_left_le {α ι : Type*} [Fintype α] [Fintype ι]
    (w : ι → ℝ) (p : ι → α → ℝ) (q : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) :
    finiteTVDist (fun x ↦ ∑ i : ι, w i * p i x) q ≤ ∑ i : ι, w i * finiteTVDist (p i) q := by
  rw [finiteTVDist_comm]
  simpa only [finiteTVDist_comm q] using finiteTVDist_mixture_right_le q w p hw hsum

/-- Data processing inequality: pushing forward through any finite stochastic kernel `K` cannot
increase `finiteTVDist`. -/
theorem finiteTVDist_pushforward_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (K : α → β → ℝ)
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_sum : ∀ x, ∑ y : β, K x y = 1) :
    finiteTVDist (fun y ↦ ∑ x : α, p x * K x y) (fun y ↦ ∑ x : α, q x * K x y) ≤
      finiteTVDist p q := by
  simp only [finiteTVDist_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ y : β, |(∑ x : α, p x * K x y) - ∑ x : α, q x * K x y| ≤
        ∑ y : β, ∑ x : α, |p x - q x| * K x y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hdiff :
          (∑ x : α, p x * K x y) - ∑ x : α, q x * K x y =
            ∑ x : α, (p x - q x) * K x y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hdiff]
      calc
        |∑ x : α, (p x - q x) * K x y| ≤ ∑ x : α, |(p x - q x) * K x y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : α, |p x - q x| * K x y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK_nonneg x y)]
    _ = ∑ x : α, ∑ y : β, |p x - q x| * K x y := Finset.sum_comm
    _ = ∑ x : α, |p x - q x| := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, hK_sum x, mul_one]

/-- Comparison with `MeasureTheory.tvDist`: because Mathlib defines `MeasureTheory.tvDist`
without the `1 / 2` factor, `finiteTVDist` equals `(1 / 2) * MeasureTheory.tvDist`. -/
theorem finiteTVDist_pmf_eq_half_tvDist {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (p q : PMF α) :
    finiteTVDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) =
      (1 / 2 : ℝ) * MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  rw [finiteTVDist_def, ← ProbabilityTheory.pmfTvDist_eq_tvDist, ProbabilityTheory.pmfTvDist_eq_sum]

/-- Twice `finiteTVDist` on finite `PMF`s equals `MeasureTheory.tvDist`. -/
theorem two_mul_finiteTVDist_pmf_eq_tvDist {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (p q : PMF α) :
    2 * finiteTVDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) =
      MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  linarith [finiteTVDist_pmf_eq_half_tvDist p q]

/-! ### Le Cam's Two-Point Hypothesis Testing Method -/

/-- Average success probability of a deterministic binary decision rule `dec : α → Bool` under
uniform prior `1 / 2` on `{p₀, p₁}` (`false` selects `p₀`, `true` selects `p₁`). -/
@[expose]
noncomputable def binaryDistinguishSuccess {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (dec : α → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ x : α, if dec x = false then p₀ x else 0) +
    (1 / 2 : ℝ) * (∑ x : α, if dec x = true then p₁ x else 0)

/-- Definitional unfolding of `binaryDistinguishSuccess`. -/
theorem binaryDistinguishSuccess_def {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (dec : α → Bool) :
    binaryDistinguishSuccess p₀ p₁ dec =
      (1 / 2 : ℝ) * (∑ x : α, if dec x = false then p₀ x else 0) +
        (1 / 2 : ℝ) * (∑ x : α, if dec x = true then p₁ x else 0) :=
  rfl

/-- Applied unfolding lemma for `binaryDistinguishSuccess`. -/
@[simp]
theorem binaryDistinguishSuccess_apply {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (dec : α → Bool) :
    binaryDistinguishSuccess p₀ p₁ dec =
      (1 / 2 : ℝ) * (∑ x : α, if dec x = false then p₀ x else 0) +
        (1 / 2 : ℝ) * (∑ x : α, if dec x = true then p₁ x else 0) :=
  rfl

/-- Average success probability of a randomized binary decision rule `r : α → ℝ` (selecting `p₁`
with probability `r x` and `p₀` with probability `1 - r x`) under uniform prior `1 / 2`. -/
@[expose]
noncomputable def randBinaryDistinguishSuccess {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (r : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ x : α, (1 - r x) * p₀ x) + (1 / 2 : ℝ) * (∑ x : α, r x * p₁ x)

/-- Definitional unfolding of `randBinaryDistinguishSuccess`. -/
theorem randBinaryDistinguishSuccess_def {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (r : α → ℝ) :
    randBinaryDistinguishSuccess p₀ p₁ r =
      (1 / 2 : ℝ) * (∑ x : α, (1 - r x) * p₀ x) + (1 / 2 : ℝ) * (∑ x : α, r x * p₁ x) :=
  rfl

/-- Applied unfolding lemma for `randBinaryDistinguishSuccess`. -/
@[simp]
theorem randBinaryDistinguishSuccess_apply {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (r : α → ℝ) :
    randBinaryDistinguishSuccess p₀ p₁ r =
      (1 / 2 : ℝ) * (∑ x : α, (1 - r x) * p₀ x) + (1 / 2 : ℝ) * (∑ x : α, r x * p₁ x) :=
  rfl

/-- Every deterministic decision rule `dec : α → Bool` agrees with the indicator randomized rule
`fun x ↦ if dec x then 1 else 0`. -/
theorem binaryDistinguishSuccess_eq_rand {α : Type*} [Fintype α]
    (p₀ p₁ : α → ℝ) (dec : α → Bool) :
    binaryDistinguishSuccess p₀ p₁ dec =
      randBinaryDistinguishSuccess p₀ p₁ (fun x ↦ if dec x then 1 else 0) := by
  simp only [binaryDistinguishSuccess_def, randBinaryDistinguishSuccess_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases dec x <;> simp
  · congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases dec x <;> simp

/-- Advantage representation of `randBinaryDistinguishSuccess` when `p₀` has unit mass. -/
theorem randBinaryDistinguishSuccess_eq_half_add {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (r : α → ℝ) :
    randBinaryDistinguishSuccess p₀ p₁ r =
      1 / 2 + (1 / 2 : ℝ) * ∑ x : α, r x * (p₁ x - p₀ x) := by
  rw [randBinaryDistinguishSuccess_def]
  have h1 :
      (∑ x : α, (1 - r x) * p₀ x) + ∑ x : α, r x * p₁ x =
        (∑ x : α, p₀ x) + ∑ x : α, r x * (p₁ x - p₀ x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hp₀.sum_eq_one] at h1
  linarith

/-- Randomized Le Cam upper bound: no randomized test `r : α → [0, 1]` distinguishes `p₀` and
`p₁` with average success probability exceeding `1 / 2 + (1 / 2) * finiteTVDist p₀ p₁`. -/
theorem randBinaryDistinguishSuccess_le {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (hp₁ : IsFiniteProbDist p₁)
    {r : α → ℝ} (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) :
    randBinaryDistinguishSuccess p₀ p₁ r ≤ 1 / 2 + (1 / 2 : ℝ) * finiteTVDist p₀ p₁ := by
  rw [randBinaryDistinguishSuccess_eq_half_add hp₀ r, finiteTVDist_comm p₀ p₁,
    finiteTVDist_eq_sum_max_zero_sub (hp₁.sum_eq_one.trans hp₀.sum_eq_one.symm)]
  refine add_le_add_right
    (mul_le_mul_of_nonneg_left (a := (1 / 2 : ℝ))
      (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num))
    (1 / 2 : ℝ)
  obtain ⟨hr0, hr1⟩ := hr x
  calc
    r x * (p₁ x - p₀ x) ≤ r x * max 0 (p₁ x - p₀ x) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hr0
    _ ≤ 1 * max 0 (p₁ x - p₀ x) :=
      mul_le_mul_of_nonneg_right hr1 (le_max_left (0 : ℝ) (p₁ x - p₀ x))
    _ = max 0 (p₁ x - p₀ x) := one_mul _

/-- Deterministic Le Cam upper bound: no deterministic test `dec : α → Bool` distinguishes `p₀`
and `p₁` with average success probability exceeding `1 / 2 + (1 / 2) * finiteTVDist p₀ p₁`. -/
theorem binaryDistinguishSuccess_le {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (hp₁ : IsFiniteProbDist p₁)
    (dec : α → Bool) :
    binaryDistinguishSuccess p₀ p₁ dec ≤ 1 / 2 + (1 / 2 : ℝ) * finiteTVDist p₀ p₁ := by
  rw [binaryDistinguishSuccess_eq_rand]
  refine randBinaryDistinguishSuccess_le hp₀ hp₁ fun x ↦ ?_
  cases dec x <;> simp

/-- Lower bound on `finiteTVDist p₀ p₁` from any deterministic test achieving success probability
at least `acc`. -/
theorem le_finiteTVDist_of_binaryDistinguishSuccess {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (hp₁ : IsFiniteProbDist p₁)
    (dec : α → Bool) {acc : ℝ} (hacc : acc ≤ binaryDistinguishSuccess p₀ p₁ dec) :
    2 * acc - 1 ≤ finiteTVDist p₀ p₁ := by
  linarith [binaryDistinguishSuccess_le hp₀ hp₁ dec]

/-- Lower bound on `finiteTVDist p₀ p₁` from any randomized test achieving success probability at
least `acc`. -/
theorem le_finiteTVDist_of_randBinaryDistinguishSuccess {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (hp₁ : IsFiniteProbDist p₁)
    {r : α → ℝ} (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1)
    {acc : ℝ} (hacc : acc ≤ randBinaryDistinguishSuccess p₀ p₁ r) :
    2 * acc - 1 ≤ finiteTVDist p₀ p₁ := by
  linarith [randBinaryDistinguishSuccess_le hp₀ hp₁ hr]

/-- The maximum-likelihood binary decision rule selecting `true` (`p₁`) iff `p₀ x < p₁ x`. -/
@[expose]
noncomputable def mlBinaryDecision {α : Type*} (p₀ p₁ : α → ℝ) (x : α) : Bool :=
  decide (p₀ x < p₁ x)

/-- Definitional unfolding of `mlBinaryDecision`. -/
theorem mlBinaryDecision_def {α : Type*} (p₀ p₁ : α → ℝ) :
    mlBinaryDecision p₀ p₁ = fun x ↦ decide (p₀ x < p₁ x) :=
  rfl

/-- Applied unfolding lemma for `mlBinaryDecision`. -/
@[simp]
theorem mlBinaryDecision_apply {α : Type*} (p₀ p₁ : α → ℝ) (x : α) :
    mlBinaryDecision p₀ p₁ x = decide (p₀ x < p₁ x) :=
  rfl

/-- Sharpness of Le Cam's bound: the maximum-likelihood decision rule `mlBinaryDecision p₀ p₁`
achieves equality `1 / 2 + (1 / 2) * finiteTVDist p₀ p₁`. -/
theorem binaryDistinguishSuccess_mlBinaryDecision_eq {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (hp₁ : IsFiniteProbDist p₁) :
    binaryDistinguishSuccess p₀ p₁ (mlBinaryDecision p₀ p₁) =
      1 / 2 + (1 / 2 : ℝ) * finiteTVDist p₀ p₁ := by
  rw [binaryDistinguishSuccess_eq_rand, randBinaryDistinguishSuccess_eq_half_add hp₀,
    finiteTVDist_comm p₀ p₁,
    finiteTVDist_eq_sum_max_zero_sub (hp₁.sum_eq_one.trans hp₀.sum_eq_one.symm)]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : p₀ x < p₁ x
  · have hpos : 0 ≤ p₁ x - p₀ x := sub_nonneg.mpr h.le
    simp [mlBinaryDecision_apply, h, max_eq_right hpos]
  · have hnonpos : p₁ x - p₀ x ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
    simp [mlBinaryDecision_apply, h, max_eq_left hnonpos]

/-- Existence of a deterministic decision rule achieving the exact Le Cam upper bound. -/
theorem exists_binaryDistinguishSuccess_eq {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : IsFiniteProbDist p₀) (hp₁ : IsFiniteProbDist p₁) :
    ∃ dec : α → Bool,
      binaryDistinguishSuccess p₀ p₁ dec = 1 / 2 + (1 / 2 : ℝ) * finiteTVDist p₀ p₁ :=
  ⟨mlBinaryDecision p₀ p₁, binaryDistinguishSuccess_mlBinaryDecision_eq hp₀ hp₁⟩

/-! ### Partially-Revealed / Side-Information Le Cam Bounds -/

/-- Side-information randomized Le Cam upper bound: averaging randomized distinguishing success
over a finite side-information distribution `w` is bounded by `1 / 2` plus half the average total
variation distance. -/
theorem avg_randBinaryDistinguishSuccess_le {α Ξ : Type*} [Fintype α] [Fintype Ξ]
    (w : Ξ → ℝ) (p₀ p₁ : Ξ → α → ℝ) (r : Ξ → α → ℝ)
    (hw : ∀ ξ, 0 ≤ w ξ) (hw_sum : ∑ ξ : Ξ, w ξ = 1)
    (hp₀ : ∀ ξ, IsFiniteProbDist (p₀ ξ)) (hp₁ : ∀ ξ, IsFiniteProbDist (p₁ ξ))
    (hr : ∀ ξ x, r ξ x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ ξ : Ξ, w ξ * randBinaryDistinguishSuccess (p₀ ξ) (p₁ ξ) (r ξ) ≤
      1 / 2 + (1 / 2 : ℝ) * ∑ ξ : Ξ, w ξ * finiteTVDist (p₀ ξ) (p₁ ξ) := by
  calc
    ∑ ξ : Ξ, w ξ * randBinaryDistinguishSuccess (p₀ ξ) (p₁ ξ) (r ξ) ≤
        ∑ ξ : Ξ, w ξ * (1 / 2 + (1 / 2 : ℝ) * finiteTVDist (p₀ ξ) (p₁ ξ)) := by
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (randBinaryDistinguishSuccess_le (hp₀ ξ) (hp₁ ξ) (hr ξ)) (hw ξ)
    _ = (∑ ξ : Ξ, w ξ) * (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * ∑ ξ : Ξ, w ξ * finiteTVDist (p₀ ξ) (p₁ ξ) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      ring
    _ = 1 / 2 + (1 / 2 : ℝ) * ∑ ξ : Ξ, w ξ * finiteTVDist (p₀ ξ) (p₁ ξ) := by
      rw [hw_sum, one_mul]

/-- Side-information deterministic Le Cam upper bound over a finite side-information index `Ξ`. -/
theorem avg_binaryDistinguishSuccess_le {α Ξ : Type*} [Fintype α] [Fintype Ξ]
    (w : Ξ → ℝ) (p₀ p₁ : Ξ → α → ℝ) (dec : Ξ → α → Bool)
    (hw : ∀ ξ, 0 ≤ w ξ) (hw_sum : ∑ ξ : Ξ, w ξ = 1)
    (hp₀ : ∀ ξ, IsFiniteProbDist (p₀ ξ)) (hp₁ : ∀ ξ, IsFiniteProbDist (p₁ ξ)) :
    ∑ ξ : Ξ, w ξ * binaryDistinguishSuccess (p₀ ξ) (p₁ ξ) (dec ξ) ≤
      1 / 2 + (1 / 2 : ℝ) * ∑ ξ : Ξ, w ξ * finiteTVDist (p₀ ξ) (p₁ ξ) := by
  simp_rw [binaryDistinguishSuccess_eq_rand]
  refine avg_randBinaryDistinguishSuccess_le w p₀ p₁ _ hw hw_sum hp₀ hp₁ fun ξ x ↦ ?_
  cases dec ξ x <;> simp

/-- Lower bound on average total variation distance from side-information deterministic testing
accuracy `acc`. -/
theorem le_avg_finiteTVDist_of_avg_binaryDistinguishSuccess {α Ξ : Type*} [Fintype α] [Fintype Ξ]
    (w : Ξ → ℝ) (p₀ p₁ : Ξ → α → ℝ) (dec : Ξ → α → Bool)
    (hw : ∀ ξ, 0 ≤ w ξ) (hw_sum : ∑ ξ : Ξ, w ξ = 1)
    (hp₀ : ∀ ξ, IsFiniteProbDist (p₀ ξ)) (hp₁ : ∀ ξ, IsFiniteProbDist (p₁ ξ))
    {acc : ℝ} (hacc : acc ≤ ∑ ξ : Ξ, w ξ * binaryDistinguishSuccess (p₀ ξ) (p₁ ξ) (dec ξ)) :
    2 * acc - 1 ≤ ∑ ξ : Ξ, w ξ * finiteTVDist (p₀ ξ) (p₁ ξ) := by
  linarith [avg_binaryDistinguishSuccess_le w p₀ p₁ dec hw hw_sum hp₀ hp₁]

/-- Lower bound on average total variation distance from side-information randomized testing
accuracy `acc`. -/
theorem le_avg_finiteTVDist_of_avg_randBinaryDistinguishSuccess {α Ξ : Type*}
    [Fintype α] [Fintype Ξ]
    (w : Ξ → ℝ) (p₀ p₁ : Ξ → α → ℝ) (r : Ξ → α → ℝ)
    (hw : ∀ ξ, 0 ≤ w ξ) (hw_sum : ∑ ξ : Ξ, w ξ = 1)
    (hp₀ : ∀ ξ, IsFiniteProbDist (p₀ ξ)) (hp₁ : ∀ ξ, IsFiniteProbDist (p₁ ξ))
    (hr : ∀ ξ x, r ξ x ∈ Set.Icc (0 : ℝ) 1)
    {acc : ℝ} (hacc : acc ≤ ∑ ξ : Ξ, w ξ * randBinaryDistinguishSuccess (p₀ ξ) (p₁ ξ) (r ξ)) :
    2 * acc - 1 ≤ ∑ ξ : Ξ, w ξ * finiteTVDist (p₀ ξ) (p₁ ξ) := by
  linarith [avg_randBinaryDistinguishSuccess_le w p₀ p₁ r hw hw_sum hp₀ hp₁ hr]

/-! ### Positive and Negative Witnesses on `Fin 2` -/

/-- Bernoulli distribution on `Fin 2` assigning mass `1 - θ` to `0` and `θ` to `1`. -/
@[expose]
def bernoulliFinTwo (θ : ℝ) : Fin 2 → ℝ :=
  ![1 - θ, θ]

/-- Definitional unfolding of `bernoulliFinTwo`. -/
theorem bernoulliFinTwo_def (θ : ℝ) : bernoulliFinTwo θ = ![1 - θ, θ] :=
  rfl

/-- Evaluation of `bernoulliFinTwo` at `0`. -/
@[simp]
theorem bernoulliFinTwo_zero (θ : ℝ) : bernoulliFinTwo θ 0 = 1 - θ :=
  rfl

/-- Evaluation of `bernoulliFinTwo` at `1`. -/
@[simp]
theorem bernoulliFinTwo_one (θ : ℝ) : bernoulliFinTwo θ 1 = θ :=
  rfl

/-- Characterization of when `bernoulliFinTwo θ` is a finite probability distribution. -/
theorem isFiniteProbDist_bernoulliFinTwo_iff {θ : ℝ} :
    IsFiniteProbDist (bernoulliFinTwo θ) ↔ 0 ≤ θ ∧ θ ≤ 1 := by
  rw [isFiniteProbDist_iff]
  constructor
  · rintro ⟨hnonneg, _⟩
    exact ⟨hnonneg 1, sub_nonneg.mp (hnonneg 0)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact sub_nonneg.mpr h1
      · exact h0
    · simp [Fin.sum_univ_two]

/-- `bernoulliFinTwo θ` is a finite probability distribution for `0 ≤ θ ≤ 1`. -/
theorem isFiniteProbDist_bernoulliFinTwo {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsFiniteProbDist (bernoulliFinTwo θ) :=
  isFiniteProbDist_bernoulliFinTwo_iff.mpr ⟨h0, h1⟩

/-- Positive witness: `bernoulliFinTwo (3 / 4)` (`![1/4, 3/4]`) is a finite probability
distribution. -/
theorem isFiniteProbDist_bernoulliFinTwo_three_fourths :
    IsFiniteProbDist (bernoulliFinTwo (3 / 4)) :=
  isFiniteProbDist_bernoulliFinTwo (by norm_num) (by norm_num)

/-- Positive witness: `bernoulliFinTwo (1 / 4)` (`![3/4, 1/4]`) is a finite probability
distribution. -/
theorem isFiniteProbDist_bernoulliFinTwo_one_fourth :
    IsFiniteProbDist (bernoulliFinTwo (1 / 4)) :=
  isFiniteProbDist_bernoulliFinTwo (by norm_num) (by norm_num)

/-- Concrete positive witness: the total variation distance between `![1/4, 3/4]` and
`![3/4, 1/4]` on `Fin 2` is `1 / 2`. -/
theorem finiteTVDist_bernoulliFinTwo_witness :
    finiteTVDist (bernoulliFinTwo (3 / 4)) (bernoulliFinTwo (1 / 4)) = 1 / 2 := by
  rw [finiteTVDist_def, Fin.sum_univ_two]
  simp only [bernoulliFinTwo_zero, bernoulliFinTwo_one]
  norm_num

/-- Concrete positive witness inhabiting `IsFiniteProbDist` on `Fin 2` with `finiteTVDist = 1 / 2`
and optimal deterministic distinguishing accuracy `3 / 4`. -/
theorem exists_binaryDistinguishSuccess_bernoulliFinTwo_witness :
    ∃ (p₀ p₁ : Fin 2 → ℝ) (dec : Fin 2 → Bool),
      IsFiniteProbDist p₀ ∧ IsFiniteProbDist p₁ ∧
        finiteTVDist p₀ p₁ = 1 / 2 ∧ binaryDistinguishSuccess p₀ p₁ dec = 3 / 4 := by
  refine ⟨bernoulliFinTwo (3 / 4), bernoulliFinTwo (1 / 4),
    mlBinaryDecision (bernoulliFinTwo (3 / 4)) (bernoulliFinTwo (1 / 4)),
    isFiniteProbDist_bernoulliFinTwo_three_fourths,
    isFiniteProbDist_bernoulliFinTwo_one_fourth,
    finiteTVDist_bernoulliFinTwo_witness, ?_⟩
  rw [binaryDistinguishSuccess_mlBinaryDecision_eq
    isFiniteProbDist_bernoulliFinTwo_three_fourths
    isFiniteProbDist_bernoulliFinTwo_one_fourth,
    finiteTVDist_bernoulliFinTwo_witness]
  norm_num

/-- Negative witness: `![(-1 : ℝ), 2]` is not a finite probability distribution because its `0`-th
entry is negative. -/
theorem not_isFiniteProbDist_neg_witness :
    ¬ IsFiniteProbDist (![(-1 : ℝ), 2]) := by
  intro h
  have h0 : (0 : ℝ) ≤ (![(-1 : ℝ), 2]) 0 := h.nonneg 0
  simp at h0
  linarith

/-- Existence of a vector on `Fin 2` that fails `IsFiniteProbDist`. -/
theorem exists_not_isFiniteProbDist_fin_two :
    ∃ p : Fin 2 → ℝ, ¬ IsFiniteProbDist p :=
  ⟨![(-1 : ℝ), 2], not_isFiniteProbDist_neg_witness⟩

end Statistics
