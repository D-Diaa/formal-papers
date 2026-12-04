module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Binary Confusion Matrices, Classification Accuracy, and Matthews Correlation Coefficient

Finite-sample binary confusion-matrix counts, classification accuracy, and Matthews correlation
coefficient (Yule's $\phi$-coefficient) over arbitrary finite index types `[Fintype ι]`:

1. **Binary confusion-matrix counts** (`ProbabilityTheory.truePosCount`,
   `ProbabilityTheory.trueNegCount`, `ProbabilityTheory.falsePosCount`,
   `ProbabilityTheory.falseNegCount`): counts of `(obs i, pred i)` pairs on `ι → Bool`,
   four-way sample partition, marginal and agreement decompositions, swap duality, label-negation
   symmetries, and bijection invariance.
2. **Classification accuracy** (`ProbabilityTheory.accuracyCounts`,
   `ProbabilityTheory.accuracy`): contingency-table and finite-sample accuracy, `[0, 1]` bounds,
   agreement-rate representation, swap and simultaneous-negation invariance, bijection invariance,
   nonempty complement under label negation, and exact `= 1` / `= 0` boundary characterizations.
3. **Matthews correlation coefficient** (`ProbabilityTheory.matthewsDenomSq`,
   `ProbabilityTheory.matthewsCorrCounts`, `ProbabilityTheory.matthewsCorr`): squared marginal
   product, Lagrange-type polynomial identity (`ProbabilityTheory.matthewsDenomSq_sub_sq`),
   determinant bound (`ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq`), `[-1, 1]` bounds,
   symmetries and anti-symmetries under label negation, non-degeneracy characterization
   (`ProbabilityTheory.matthewsDenomSq_pos_iff`), and exact `= 1` / `= -1` boundary
   characterizations.
4. **Concrete four-point witnesses**: exact evaluations on `Fin 4` for perfect agreement, complete
   reversal, and an asymmetric contingency table (`AC = 3 / 4`, `MCC = 1 / Real.sqrt 3`).

## Main declarations

- `ProbabilityTheory.truePosCount`, `ProbabilityTheory.trueNegCount`,
  `ProbabilityTheory.falsePosCount`, `ProbabilityTheory.falseNegCount`,
  `ProbabilityTheory.truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount`.
- `ProbabilityTheory.accuracyCounts`, `ProbabilityTheory.accuracy`,
  `ProbabilityTheory.accuracy_eq_card_filter_div`, `ProbabilityTheory.accuracyCounts_mem_Icc`,
  `ProbabilityTheory.accuracy_nonneg`, `ProbabilityTheory.accuracy_le_one`,
  `ProbabilityTheory.accuracy_mem_Icc`, `ProbabilityTheory.accuracy_symm`,
  `ProbabilityTheory.accuracy_self`, `ProbabilityTheory.accuracy_neg_right`,
  `ProbabilityTheory.accuracy_neg_both`, `ProbabilityTheory.accuracy_comp_equiv`,
  `ProbabilityTheory.accuracy_eq_one_iff`, `ProbabilityTheory.accuracy_eq_zero_iff`.
- `ProbabilityTheory.matthewsDenomSq`, `ProbabilityTheory.matthewsCorrCounts`,
  `ProbabilityTheory.matthewsCorr`, `ProbabilityTheory.matthewsDenomSq_sub_sq`,
  `ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq`,
  `ProbabilityTheory.matthewsCorrCounts_mem_Icc`,
  `ProbabilityTheory.matthewsCorrCounts_eq_one_iff`,
  `ProbabilityTheory.matthewsCorrCounts_eq_neg_one_iff`, `ProbabilityTheory.matthewsCorr_mem_Icc`,
  `ProbabilityTheory.matthewsCorr_symm`, `ProbabilityTheory.matthewsCorr_neg_both`,
  `ProbabilityTheory.matthewsCorr_neg_right`, `ProbabilityTheory.matthewsCorr_neg_left`,
  `ProbabilityTheory.matthewsCorr_comp_equiv`, `ProbabilityTheory.matthewsDenomSq_pos_iff`,
  `ProbabilityTheory.matthewsCorr_eq_one_iff`, `ProbabilityTheory.matthewsCorr_eq_neg_one_iff`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Binary confusion-matrix counts -/

section ConfusionCounts

variable {ι : Type*} [Fintype ι]

/-- Number of true positives (`obs i = true` and `pred i = true`) for binary labelings
`obs, pred : ι → Bool`. -/
def truePosCount (obs pred : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ obs i = true ∧ pred i = true).card

/-- Unfolding formula for `truePosCount`. -/
theorem truePosCount_def (obs pred : ι → Bool) :
    truePosCount obs pred = (Finset.univ.filter fun i ↦ obs i = true ∧ pred i = true).card :=
  rfl

/-- Number of true negatives (`obs i = false` and `pred i = false`) for binary labelings
`obs, pred : ι → Bool`. -/
def trueNegCount (obs pred : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ obs i = false ∧ pred i = false).card

/-- Unfolding formula for `trueNegCount`. -/
theorem trueNegCount_def (obs pred : ι → Bool) :
    trueNegCount obs pred = (Finset.univ.filter fun i ↦ obs i = false ∧ pred i = false).card :=
  rfl

/-- Number of false positives (`obs i = false` and `pred i = true`) for binary labelings
`obs, pred : ι → Bool`. -/
def falsePosCount (obs pred : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ obs i = false ∧ pred i = true).card

/-- Unfolding formula for `falsePosCount`. -/
theorem falsePosCount_def (obs pred : ι → Bool) :
    falsePosCount obs pred = (Finset.univ.filter fun i ↦ obs i = false ∧ pred i = true).card :=
  rfl

/-- Number of false negatives (`obs i = true` and `pred i = false`) for binary labelings
`obs, pred : ι → Bool`. -/
def falseNegCount (obs pred : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ obs i = true ∧ pred i = false).card

/-- Unfolding formula for `falseNegCount`. -/
theorem falseNegCount_def (obs pred : ι → Bool) :
    falseNegCount obs pred = (Finset.univ.filter fun i ↦ obs i = true ∧ pred i = false).card :=
  rfl

private lemma card_filter_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i' ↦ p (e i')).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun i' _ ↦ e i') ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i' hi'
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi'
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using hi

@[simp, grind =]
theorem truePosCount_self (obs : ι → Bool) :
    truePosCount obs obs = (Finset.univ.filter fun i ↦ obs i = true).card := by
  simp [truePosCount_def]

@[simp, grind =]
theorem trueNegCount_self (obs : ι → Bool) :
    trueNegCount obs obs = (Finset.univ.filter fun i ↦ obs i = false).card := by
  simp [trueNegCount_def]

@[simp, grind =]
theorem falsePosCount_self (obs : ι → Bool) : falsePosCount obs obs = 0 := by
  simp [falsePosCount_def]

@[simp, grind =]
theorem falseNegCount_self (obs : ι → Bool) : falseNegCount obs obs = 0 := by
  simp [falseNegCount_def]

@[simp, grind =]
theorem truePosCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    truePosCount obs pred = 0 := by
  simp [truePosCount_def]

@[simp, grind =]
theorem trueNegCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    trueNegCount obs pred = 0 := by
  simp [trueNegCount_def]

@[simp, grind =]
theorem falsePosCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    falsePosCount obs pred = 0 := by
  simp [falsePosCount_def]

@[simp, grind =]
theorem falseNegCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    falseNegCount obs pred = 0 := by
  simp [falseNegCount_def]

/-- Swapping `obs` and `pred` leaves `truePosCount` unchanged. -/
theorem truePosCount_swap (obs pred : ι → Bool) :
    truePosCount pred obs = truePosCount obs pred := by
  simp only [truePosCount_def, and_comm]

/-- Swapping `obs` and `pred` leaves `trueNegCount` unchanged. -/
theorem trueNegCount_swap (obs pred : ι → Bool) :
    trueNegCount pred obs = trueNegCount obs pred := by
  simp only [trueNegCount_def, and_comm]

/-- Swapping `obs` and `pred` turns `falsePosCount` into `falseNegCount`. -/
theorem falsePosCount_swap (obs pred : ι → Bool) :
    falsePosCount pred obs = falseNegCount obs pred := by
  simp only [falsePosCount_def, falseNegCount_def, and_comm]

/-- Swapping `obs` and `pred` turns `falseNegCount` into `falsePosCount`. -/
theorem falseNegCount_swap (obs pred : ι → Bool) :
    falseNegCount pred obs = falsePosCount obs pred := by
  simp only [falseNegCount_def, falsePosCount_def, and_comm]

@[simp]
theorem truePosCount_neg_right (obs pred : ι → Bool) :
    truePosCount obs (fun i ↦ !pred i) = falseNegCount obs pred := by
  simp [truePosCount_def, falseNegCount_def]

@[simp]
theorem trueNegCount_neg_right (obs pred : ι → Bool) :
    trueNegCount obs (fun i ↦ !pred i) = falsePosCount obs pred := by
  simp [trueNegCount_def, falsePosCount_def]

@[simp]
theorem falsePosCount_neg_right (obs pred : ι → Bool) :
    falsePosCount obs (fun i ↦ !pred i) = trueNegCount obs pred := by
  simp [falsePosCount_def, trueNegCount_def]

@[simp]
theorem falseNegCount_neg_right (obs pred : ι → Bool) :
    falseNegCount obs (fun i ↦ !pred i) = truePosCount obs pred := by
  simp [falseNegCount_def, truePosCount_def]

@[simp]
theorem truePosCount_neg_left (obs pred : ι → Bool) :
    truePosCount (fun i ↦ !obs i) pred = falsePosCount obs pred := by
  simp [truePosCount_def, falsePosCount_def]

@[simp]
theorem trueNegCount_neg_left (obs pred : ι → Bool) :
    trueNegCount (fun i ↦ !obs i) pred = falseNegCount obs pred := by
  simp [trueNegCount_def, falseNegCount_def]

@[simp]
theorem falsePosCount_neg_left (obs pred : ι → Bool) :
    falsePosCount (fun i ↦ !obs i) pred = truePosCount obs pred := by
  simp [falsePosCount_def, truePosCount_def]

@[simp]
theorem falseNegCount_neg_left (obs pred : ι → Bool) :
    falseNegCount (fun i ↦ !obs i) pred = trueNegCount obs pred := by
  simp [falseNegCount_def, trueNegCount_def]

/-- Simultaneously negating `obs` and `pred` turns `truePosCount` into `trueNegCount`. -/
theorem truePosCount_neg_both (obs pred : ι → Bool) :
    truePosCount (fun i ↦ !obs i) (fun i ↦ !pred i) = trueNegCount obs pred := by
  simp

/-- Simultaneously negating `obs` and `pred` turns `trueNegCount` into `truePosCount`. -/
theorem trueNegCount_neg_both (obs pred : ι → Bool) :
    trueNegCount (fun i ↦ !obs i) (fun i ↦ !pred i) = truePosCount obs pred := by
  simp

/-- Simultaneously negating `obs` and `pred` turns `falsePosCount` into `falseNegCount`. -/
theorem falsePosCount_neg_both (obs pred : ι → Bool) :
    falsePosCount (fun i ↦ !obs i) (fun i ↦ !pred i) = falseNegCount obs pred := by
  simp

/-- Simultaneously negating `obs` and `pred` turns `falseNegCount` into `falsePosCount`. -/
theorem falseNegCount_neg_both (obs pred : ι → Bool) :
    falseNegCount (fun i ↦ !obs i) (fun i ↦ !pred i) = falsePosCount obs pred := by
  simp

/-- Reindexing by an equivalence preserves `truePosCount`. -/
theorem truePosCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    truePosCount (obs ∘ e) (pred ∘ e) = truePosCount obs pred :=
  card_filter_comp_equiv e (fun i ↦ obs i = true ∧ pred i = true)

/-- Reindexing by an equivalence preserves `trueNegCount`. -/
theorem trueNegCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    trueNegCount (obs ∘ e) (pred ∘ e) = trueNegCount obs pred :=
  card_filter_comp_equiv e (fun i ↦ obs i = false ∧ pred i = false)

/-- Reindexing by an equivalence preserves `falsePosCount`. -/
theorem falsePosCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    falsePosCount (obs ∘ e) (pred ∘ e) = falsePosCount obs pred :=
  card_filter_comp_equiv e (fun i ↦ obs i = false ∧ pred i = true)

/-- Reindexing by an equivalence preserves `falseNegCount`. -/
theorem falseNegCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    falseNegCount (obs ∘ e) (pred ∘ e) = falseNegCount obs pred :=
  card_filter_comp_equiv e (fun i ↦ obs i = true ∧ pred i = false)

/-- Sum of true positives and false negatives equals the number of positive observations. -/
theorem truePosCount_add_falseNegCount (obs pred : ι → Bool) :
    truePosCount obs pred + falseNegCount obs pred =
      (Finset.univ.filter fun i ↦ obs i = true).card := by
  rw [truePosCount_def, falseNegCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases obs i <;> cases pred i <;> simp

/-- Sum of true negatives and false positives equals the number of negative observations. -/
theorem trueNegCount_add_falsePosCount (obs pred : ι → Bool) :
    trueNegCount obs pred + falsePosCount obs pred =
      (Finset.univ.filter fun i ↦ obs i = false).card := by
  rw [trueNegCount_def, falsePosCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases obs i <;> cases pred i <;> simp

/-- Sum of true positives and false positives equals the number of positive predictions. -/
theorem truePosCount_add_falsePosCount (obs pred : ι → Bool) :
    truePosCount obs pred + falsePosCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = true).card := by
  simpa only [truePosCount_swap, falsePosCount_swap] using truePosCount_add_falseNegCount pred obs

/-- Sum of true negatives and false negatives equals the number of negative predictions. -/
theorem trueNegCount_add_falseNegCount (obs pred : ι → Bool) :
    trueNegCount obs pred + falseNegCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = false).card := by
  simpa only [trueNegCount_swap, falseNegCount_swap] using trueNegCount_add_falsePosCount pred obs

/-- Sum of true positives and true negatives equals the number of exact agreements
`pred i = obs i`. -/
theorem truePosCount_add_trueNegCount (obs pred : ι → Bool) :
    truePosCount obs pred + trueNegCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = obs i).card := by
  rw [truePosCount_def, trueNegCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases obs i <;> cases pred i <;> simp

/-- Sum of false positives and false negatives equals the number of disagreements
`pred i = !obs i`. -/
theorem falsePosCount_add_falseNegCount (obs pred : ι → Bool) :
    falsePosCount obs pred + falseNegCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = !obs i).card := by
  simpa [add_comm] using truePosCount_add_trueNegCount obs (fun i ↦ !pred i)

/-- **Four-way sample partition**: the four confusion-matrix counts sum to `Fintype.card ι`. -/
theorem truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount (obs pred : ι → Bool) :
    truePosCount obs pred + trueNegCount obs pred + falsePosCount obs pred +
      falseNegCount obs pred = Fintype.card ι := by
  have hrearr :
      truePosCount obs pred + trueNegCount obs pred + falsePosCount obs pred +
          falseNegCount obs pred =
        (truePosCount obs pred + falseNegCount obs pred) +
          (trueNegCount obs pred + falsePosCount obs pred) := by
    omega
  rw [hrearr, truePosCount_add_falseNegCount, trueNegCount_add_falsePosCount,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases obs i <;> simp

end ConfusionCounts

/-! ### Classification accuracy -/

section Accuracy

/-- Contingency-table classification accuracy `(tp + tn) / (tp + tn + fp + fn)`, evaluating to
`0` when the total count vanishes by totalized division. -/
noncomputable def accuracyCounts (tp tn fp fn : ℝ) : ℝ :=
  (tp + tn) / (tp + tn + fp + fn)

/-- Function-level unfolding formula for `accuracyCounts`. -/
theorem accuracyCounts_def :
    accuracyCounts = fun tp tn fp fn : ℝ ↦ (tp + tn) / (tp + tn + fp + fn) :=
  rfl

/-- Evaluation formula for `accuracyCounts`. -/
@[simp, grind =]
theorem accuracyCounts_apply (tp tn fp fn : ℝ) :
    accuracyCounts tp tn fp fn = (tp + tn) / (tp + tn + fp + fn) :=
  rfl

/-- `accuracyCounts` is nonnegative for nonnegative contingency-table counts. -/
theorem accuracyCounts_nonneg {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    0 ≤ accuracyCounts tp tn fp fn := by
  rw [accuracyCounts_apply]
  positivity

/-- `accuracyCounts` is at most `1` for nonnegative contingency-table counts. -/
theorem accuracyCounts_le_one {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    accuracyCounts tp tn fp fn ≤ 1 := by
  rw [accuracyCounts_apply]
  rcases eq_or_lt_of_le (by linarith : 0 ≤ tp + tn + fp + fn) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]; linarith

/-- `accuracyCounts` lies in `[0, 1]` for nonnegative contingency-table counts. -/
theorem accuracyCounts_mem_Icc {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    accuracyCounts tp tn fp fn ∈ Set.Icc 0 1 :=
  ⟨accuracyCounts_nonneg htp htn hfp hfn, accuracyCounts_le_one htp htn hfp hfn⟩

/-- For nonnegative contingency-table counts with positive total, `accuracyCounts = 1` if and only
if both off-diagonal error counts vanish (`fp = 0 ∧ fn = 0`). -/
theorem accuracyCounts_eq_one_iff {tp tn fp fn : ℝ} (_htp : 0 ≤ tp) (_htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    accuracyCounts tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [accuracyCounts_apply, div_eq_one_iff_eq htot.ne']
  constructor
  · intro h
    have hsum : fp + fn = 0 := by linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- For nonnegative contingency-table counts with positive total, `accuracyCounts = 0` if and only
if both diagonal agreement counts vanish (`tp = 0 ∧ tn = 0`). -/
theorem accuracyCounts_eq_zero_iff {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (_hfp : 0 ≤ fp) (_hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    accuracyCounts tp tn fp fn = 0 ↔ tp = 0 ∧ tn = 0 := by
  rw [accuracyCounts_apply, div_eq_zero_iff, or_iff_left htot.ne']
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

variable {ι : Type*} [Fintype ι]

/-- Finite-sample classification accuracy of binary predictions `pred` against observations `obs`:
the proportion `(TP + TN) / (TP + TN + FP + FN)`. -/
noncomputable def accuracy (obs pred : ι → Bool) : ℝ :=
  accuracyCounts (truePosCount obs pred) (trueNegCount obs pred)
    (falsePosCount obs pred) (falseNegCount obs pred)

/-- Unfolding formula for `accuracy`. -/
theorem accuracy_def (obs pred : ι → Bool) :
    accuracy obs pred =
      accuracyCounts (truePosCount obs pred) (trueNegCount obs pred)
        (falsePosCount obs pred) (falseNegCount obs pred) :=
  rfl

/-- Finite-sample classification accuracy equals the empirical agreement rate
`#{i | pred i = obs i} / Fintype.card ι`. -/
theorem accuracy_eq_card_filter_div (obs pred : ι → Bool) :
    accuracy obs pred =
      ((Finset.univ.filter fun i ↦ pred i = obs i).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [accuracy_def, accuracyCounts_apply]
  have hnum : (truePosCount obs pred : ℝ) + (trueNegCount obs pred : ℝ) =
      ((Finset.univ.filter fun i ↦ pred i = obs i).card : ℝ) := by
    exact_mod_cast truePosCount_add_trueNegCount obs pred
  have hden : (truePosCount obs pred : ℝ) + (trueNegCount obs pred : ℝ) +
      (falsePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount obs pred
  rw [hden, hnum]

/-- `accuracy` is nonnegative. -/
theorem accuracy_nonneg (obs pred : ι → Bool) : 0 ≤ accuracy obs pred :=
  accuracyCounts_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `accuracy` is bounded above by `1`. -/
theorem accuracy_le_one (obs pred : ι → Bool) : accuracy obs pred ≤ 1 :=
  accuracyCounts_le_one (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `accuracy` takes values in `[0, 1]`. -/
theorem accuracy_mem_Icc (obs pred : ι → Bool) : accuracy obs pred ∈ Set.Icc 0 1 :=
  ⟨accuracy_nonneg obs pred, accuracy_le_one obs pred⟩

/-- Classification accuracy is symmetric between observed and predicted labels. -/
theorem accuracy_symm (obs pred : ι → Bool) : accuracy pred obs = accuracy obs pred := by
  rw [accuracy_def, accuracy_def, accuracyCounts_apply, accuracyCounts_apply,
    truePosCount_swap obs pred, trueNegCount_swap obs pred, falsePosCount_swap obs pred,
    falseNegCount_swap obs pred]
  ring

/-- On a nonempty sample, any classifier agrees with itself with accuracy `1`. -/
theorem accuracy_self [Nonempty ι] (obs : ι → Bool) : accuracy obs obs = 1 := by
  rw [accuracy_def, accuracyCounts_apply, falsePosCount_self, falseNegCount_self,
    Nat.cast_zero, add_zero, add_zero]
  have hden : (0 : ℝ) < (truePosCount obs obs : ℝ) + (trueNegCount obs obs : ℝ) := by
    have hsum : truePosCount obs obs + trueNegCount obs obs = Fintype.card ι := by
      have h := truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount obs obs
      rw [falsePosCount_self, falseNegCount_self, add_zero, add_zero] at h
      exact h
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast hsum ▸ hpos
  exact div_self hden.ne'

/-- On a nonempty sample, negating the predicted labels complements accuracy:
`accuracy obs (fun i ↦ !pred i) = 1 - accuracy obs pred`. -/
theorem accuracy_neg_right [Nonempty ι] (obs pred : ι → Bool) :
    accuracy obs (fun i ↦ !pred i) = 1 - accuracy obs pred := by
  rw [accuracy_def, accuracy_def, accuracyCounts_apply, accuracyCounts_apply,
    truePosCount_neg_right, trueNegCount_neg_right, falsePosCount_neg_right,
    falseNegCount_neg_right]
  have hden1 : (truePosCount obs pred : ℝ) + (trueNegCount obs pred : ℝ) +
      (falsePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount obs pred
  have hden2 : (falseNegCount obs pred : ℝ) + (falsePosCount obs pred : ℝ) +
      (trueNegCount obs pred : ℝ) + (truePosCount obs pred : ℝ) = (Fintype.card ι : ℝ) := by
    linarith
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hden1, hden2]
  field_simp [hpos]
  linarith

/-- On a nonempty sample, negating the observed labels complements accuracy:
`accuracy (fun i ↦ !obs i) pred = 1 - accuracy obs pred`. -/
theorem accuracy_neg_left [Nonempty ι] (obs pred : ι → Bool) :
    accuracy (fun i ↦ !obs i) pred = 1 - accuracy obs pred := by
  rw [accuracy_symm, accuracy_neg_right, accuracy_symm]

/-- Simultaneously negating both `obs` and `pred` leaves `accuracy` invariant. -/
theorem accuracy_neg_both (obs pred : ι → Bool) :
    accuracy (fun i ↦ !obs i) (fun i ↦ !pred i) = accuracy obs pred := by
  simp only [accuracy_def, accuracyCounts_apply, truePosCount_neg_both, trueNegCount_neg_both,
    falsePosCount_neg_both, falseNegCount_neg_both]
  ring

/-- Reindexing by an equivalence leaves `accuracy` invariant. -/
theorem accuracy_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (obs pred : ι → Bool) :
    accuracy (obs ∘ e) (pred ∘ e) = accuracy obs pred := by
  simp only [accuracy_def, truePosCount_comp_equiv, trueNegCount_comp_equiv,
    falsePosCount_comp_equiv, falseNegCount_comp_equiv]

/-- On a nonempty sample, `accuracy obs pred = 1` if and only if `pred = obs`. -/
theorem accuracy_eq_one_iff [Nonempty ι] (obs pred : ι → Bool) :
    accuracy obs pred = 1 ↔ pred = obs := by
  have htot : (0 : ℝ) < (truePosCount obs pred : ℝ) + (trueNegCount obs pred : ℝ) +
      (falsePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ) := by
    have hsum : truePosCount obs pred + trueNegCount obs pred + falsePosCount obs pred +
        falseNegCount obs pred = Fintype.card ι :=
      truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount obs pred
    exact_mod_cast hsum ▸ Fintype.card_pos
  rw [accuracy_def, accuracyCounts_eq_one_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) htot]
  simp only [Nat.cast_eq_zero, falsePosCount_def, falseNegCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨hfp, hfn⟩
    ext i
    cases ho : obs i <;> cases hp : pred i
    · rfl
    · exact False.elim (hfp ho hp)
    · exact False.elim (hfn ho hp)
    · rfl
  · rintro rfl
    exact ⟨fun i ho hp ↦ by rw [ho] at hp; exact Bool.noConfusion hp,
      fun i ho hp ↦ by rw [ho] at hp; exact Bool.noConfusion hp⟩

/-- On a nonempty sample, `accuracy obs pred = 0` if and only if `pred i = !obs i` for every
`i`. -/
theorem accuracy_eq_zero_iff [Nonempty ι] (obs pred : ι → Bool) :
    accuracy obs pred = 0 ↔ ∀ i, pred i = !obs i := by
  have hcomp := accuracy_neg_right obs pred
  have heq : accuracy obs pred = 0 ↔ accuracy obs (fun i ↦ !pred i) = 1 := by
    constructor <;> intro h <;> linarith
  rw [heq, accuracy_eq_one_iff]
  constructor
  · intro h i
    have hi := congrFun h i
    cases ho : obs i <;> cases hp : pred i <;> simp_all
  · intro h
    ext i
    simp [h i]

end Accuracy

/-! ### Matthews correlation coefficient (Yule's phi-coefficient) -/

section MatthewsCorrelation

/-- Squared denominator `(tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)` in the Matthews
correlation coefficient formula. -/
noncomputable def matthewsDenomSq (tp tn fp fn : ℝ) : ℝ :=
  (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)

/-- Function-level unfolding formula for `matthewsDenomSq`. -/
theorem matthewsDenomSq_def :
    matthewsDenomSq = fun tp tn fp fn : ℝ ↦ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) :=
  rfl

/-- Evaluation formula for `matthewsDenomSq`. -/
@[simp, grind =]
theorem matthewsDenomSq_apply (tp tn fp fn : ℝ) :
    matthewsDenomSq tp tn fp fn = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) :=
  rfl

/-- `matthewsDenomSq` is nonnegative for nonnegative contingency-table counts. -/
theorem matthewsDenomSq_nonneg {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    0 ≤ matthewsDenomSq tp tn fp fn := by
  rw [matthewsDenomSq_apply]
  positivity

/-- Contingency-table Matthews correlation coefficient (Yule's $\phi$-coefficient):
`(tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn)`, evaluating to `0` when the
denominator vanishes. -/
noncomputable def matthewsCorrCounts (tp tn fp fn : ℝ) : ℝ :=
  (tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn)

/-- Function-level unfolding formula for `matthewsCorrCounts`. -/
theorem matthewsCorrCounts_def :
    matthewsCorrCounts =
      fun tp tn fp fn : ℝ ↦ (tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn) :=
  rfl

/-- Evaluation formula for `matthewsCorrCounts`. -/
@[simp, grind =]
theorem matthewsCorrCounts_apply (tp tn fp fn : ℝ) :
    matthewsCorrCounts tp tn fp fn =
      (tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn) :=
  rfl

/-- **Matthews Lagrange-type polynomial identity**: exact decomposition of
`matthewsDenomSq tp tn fp fn - (tp * tn - fp * fn) ^ 2` into a product of nonnegative sums for
nonnegative counts. -/
theorem matthewsDenomSq_sub_sq (tp tn fp fn : ℝ) :
    matthewsDenomSq tp tn fp fn - (tp * tn - fp * fn) ^ 2 =
      (tp + tn + fp + fn) *
        (tp * fp * fn + tp * tn * fp + tp * tn * fn + tn * fp * fn) := by
  rw [matthewsDenomSq_apply]
  ring

/-- For nonnegative contingency-table counts, `|tp * tn - fp * fn|` is bounded above by
`Real.sqrt (matthewsDenomSq tp tn fp fn)`. -/
theorem abs_sub_le_sqrt_matthewsDenomSq {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |tp * tn - fp * fn| ≤ Real.sqrt (matthewsDenomSq tp tn fp fn) := by
  have hdiff : 0 ≤ matthewsDenomSq tp tn fp fn - (tp * tn - fp * fn) ^ 2 := by
    rw [matthewsDenomSq_sub_sq]
    positivity
  exact Real.abs_le_sqrt (by linarith)

/-- For all nonnegative contingency-table counts (including degenerate tables with zero
denominator), `matthewsCorrCounts tp tn fp fn ∈ [-1, 1]`. -/
theorem matthewsCorrCounts_mem_Icc {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    matthewsCorrCounts tp tn fp fn ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [matthewsCorrCounts_apply]
  have habs := abs_sub_le_sqrt_matthewsDenomSq htp htn hfp hfn
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (matthewsDenomSq tp tn fp fn)) with h0 | hpos
  · rw [← h0, div_zero]
    exact ⟨by norm_num, by norm_num⟩
  · have hdiv : |tp * tn - fp * fn| / Real.sqrt (matthewsDenomSq tp tn fp fn) ≤ 1 :=
      (div_le_one hpos).mpr habs
    rw [← abs_of_pos hpos, ← abs_div] at hdiv
    exact abs_le.mp hdiv

/-- For nonnegative contingency-table counts with `0 < matthewsDenomSq tp tn fp fn`,
`matthewsCorrCounts tp tn fp fn = 1` if and only if `fp = 0 ∧ fn = 0`. -/
theorem matthewsCorrCounts_eq_one_iff {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hD : 0 < matthewsDenomSq tp tn fp fn) :
    matthewsCorrCounts tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  have hsqrt : 0 < Real.sqrt (matthewsDenomSq tp tn fp fn) := Real.sqrt_pos.mpr hD
  rw [matthewsCorrCounts_apply, div_eq_one_iff_eq hsqrt.ne']
  constructor
  · intro h
    have hsq : (tp * tn - fp * fn) ^ 2 = matthewsDenomSq tp tn fp fn := by
      rw [h, Real.sq_sqrt hD.le]
    have hzero : (tp + tn + fp + fn) *
        (tp * fp * fn + tp * tn * fp + tp * tn * fn + tn * fp * fn) = 0 := by
      linarith [matthewsDenomSq_sub_sq tp tn fp fn]
    have htot : 0 < tp + tn + fp + fn := by
      rw [matthewsDenomSq_apply] at hD
      by_contra hle
      push Not at hle
      have htp_fp : tp + fp = 0 := by linarith
      rw [htp_fp, zero_mul, zero_mul, zero_mul] at hD
      exact lt_irrefl 0 hD
    have hcub : tp * fp * fn + tp * tn * fp + tp * tn * fn + tn * fp * fn = 0 :=
      (mul_eq_zero.mp hzero).resolve_left htot.ne'
    have hprod_pos : 0 < tp * tn := by
      have hnum_pos : 0 < tp * tn - fp * fn := h ▸ hsqrt
      have hfpfn : 0 ≤ fp * fn := mul_nonneg hfp hfn
      linarith
    have h1 : tp * tn * fp = 0 := by
      have ha : 0 ≤ tp * fp * fn := by positivity
      have hb : 0 ≤ tp * tn * fp := by positivity
      have hc : 0 ≤ tp * tn * fn := by positivity
      have hd : 0 ≤ tn * fp * fn := by positivity
      linarith
    have h2 : tp * tn * fn = 0 := by
      have ha : 0 ≤ tp * fp * fn := by positivity
      have hb : 0 ≤ tp * tn * fp := by positivity
      have hc : 0 ≤ tp * tn * fn := by positivity
      have hd : 0 ≤ tn * fp * fn := by positivity
      linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_left hprod_pos.ne',
      (mul_eq_zero.mp h2).resolve_left hprod_pos.ne'⟩
  · rintro ⟨rfl, rfl⟩
    have hD' : matthewsDenomSq tp tn 0 0 = (tp * tn) ^ 2 := by
      rw [matthewsDenomSq_apply]; ring
    rw [hD', Real.sqrt_sq (mul_nonneg htp htn)]
    ring

/-- For nonnegative contingency-table counts with `0 < matthewsDenomSq tp tn fp fn`,
`matthewsCorrCounts tp tn fp fn = -1` if and only if `tp = 0 ∧ tn = 0`. -/
theorem matthewsCorrCounts_eq_neg_one_iff {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hD : 0 < matthewsDenomSq tp tn fp fn) :
    matthewsCorrCounts tp tn fp fn = -1 ↔ tp = 0 ∧ tn = 0 := by
  have hDswap : matthewsDenomSq fp fn tp tn = matthewsDenomSq tp tn fp fn := by
    simp only [matthewsDenomSq_apply]; ring
  have hneg : matthewsCorrCounts tp tn fp fn = -matthewsCorrCounts fp fn tp tn := by
    simp only [matthewsCorrCounts_apply, hDswap]; ring
  have heq : matthewsCorrCounts tp tn fp fn = -1 ↔ matthewsCorrCounts fp fn tp tn = 1 := by
    rw [hneg]; constructor <;> intro h <;> linarith
  rw [heq]
  exact matthewsCorrCounts_eq_one_iff hfp hfn htp htn (hDswap ▸ hD)

variable {ι : Type*} [Fintype ι]

/-- Finite-sample Matthews correlation coefficient (Yule's $\phi$-coefficient) of binary
predictions `pred` against observations `obs`. -/
noncomputable def matthewsCorr (obs pred : ι → Bool) : ℝ :=
  matthewsCorrCounts (truePosCount obs pred) (trueNegCount obs pred)
    (falsePosCount obs pred) (falseNegCount obs pred)

/-- Unfolding formula for `matthewsCorr`. -/
theorem matthewsCorr_def (obs pred : ι → Bool) :
    matthewsCorr obs pred =
      matthewsCorrCounts (truePosCount obs pred) (trueNegCount obs pred)
        (falsePosCount obs pred) (falseNegCount obs pred) :=
  rfl

/-- `matthewsCorr` takes values in `[-1, 1]`. -/
theorem matthewsCorr_mem_Icc (obs pred : ι → Bool) :
    matthewsCorr obs pred ∈ Set.Icc (-1 : ℝ) 1 :=
  matthewsCorrCounts_mem_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Matthews correlation coefficient is symmetric between observed and predicted labels. -/
theorem matthewsCorr_symm (obs pred : ι → Bool) :
    matthewsCorr pred obs = matthewsCorr obs pred := by
  rw [matthewsCorr_def, matthewsCorr_def, matthewsCorrCounts_apply, matthewsCorrCounts_apply,
    matthewsDenomSq_apply, matthewsDenomSq_apply, truePosCount_swap obs pred,
    trueNegCount_swap obs pred, falsePosCount_swap obs pred, falseNegCount_swap obs pred]
  have hD :
      ((truePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ)) *
          ((truePosCount obs pred : ℝ) + (falsePosCount obs pred : ℝ)) *
          ((trueNegCount obs pred : ℝ) + (falseNegCount obs pred : ℝ)) *
          ((trueNegCount obs pred : ℝ) + (falsePosCount obs pred : ℝ)) =
        ((truePosCount obs pred : ℝ) + (falsePosCount obs pred : ℝ)) *
          ((truePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ)) *
          ((trueNegCount obs pred : ℝ) + (falsePosCount obs pred : ℝ)) *
          ((trueNegCount obs pred : ℝ) + (falseNegCount obs pred : ℝ)) := by
    ring
  rw [hD]
  ring

/-- Simultaneously flipping both observed and predicted class labels leaves `matthewsCorr`
invariant. -/
theorem matthewsCorr_neg_both (obs pred : ι → Bool) :
    matthewsCorr (fun i ↦ !obs i) (fun i ↦ !pred i) = matthewsCorr obs pred := by
  simp only [matthewsCorr_def, matthewsCorrCounts_apply, matthewsDenomSq_apply,
    truePosCount_neg_both, trueNegCount_neg_both, falsePosCount_neg_both, falseNegCount_neg_both]
  ring_nf

/-- Negating the predicted labels negates `matthewsCorr`. -/
theorem matthewsCorr_neg_right (obs pred : ι → Bool) :
    matthewsCorr obs (fun i ↦ !pred i) = -matthewsCorr obs pred := by
  simp only [matthewsCorr_def, matthewsCorrCounts_apply, matthewsDenomSq_apply,
    truePosCount_neg_right, trueNegCount_neg_right, falsePosCount_neg_right,
    falseNegCount_neg_right]
  have hD :
      ((falseNegCount obs pred : ℝ) + (trueNegCount obs pred : ℝ)) *
          ((falseNegCount obs pred : ℝ) + (truePosCount obs pred : ℝ)) *
          ((falsePosCount obs pred : ℝ) + (trueNegCount obs pred : ℝ)) *
          ((falsePosCount obs pred : ℝ) + (truePosCount obs pred : ℝ)) =
        ((truePosCount obs pred : ℝ) + (falsePosCount obs pred : ℝ)) *
          ((truePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ)) *
          ((trueNegCount obs pred : ℝ) + (falsePosCount obs pred : ℝ)) *
          ((trueNegCount obs pred : ℝ) + (falseNegCount obs pred : ℝ)) := by
    ring
  rw [hD]
  ring

/-- Negating the observed labels negates `matthewsCorr`. -/
theorem matthewsCorr_neg_left (obs pred : ι → Bool) :
    matthewsCorr (fun i ↦ !obs i) pred = -matthewsCorr obs pred := by
  rw [matthewsCorr_symm, matthewsCorr_neg_right, matthewsCorr_symm]

/-- Reindexing by an equivalence leaves `matthewsCorr` invariant. -/
theorem matthewsCorr_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    matthewsCorr (obs ∘ e) (pred ∘ e) = matthewsCorr obs pred := by
  simp only [matthewsCorr_def, truePosCount_comp_equiv, trueNegCount_comp_equiv,
    falsePosCount_comp_equiv, falseNegCount_comp_equiv]

/-- Characterization of non-degenerate contingency denominators: `0 < matthewsDenomSq` on
`(obs, pred)` if and only if both `obs` and `pred` attain both `true` and `false`. -/
theorem matthewsDenomSq_pos_iff (obs pred : ι → Bool) :
    0 < matthewsDenomSq (truePosCount obs pred) (trueNegCount obs pred)
        (falsePosCount obs pred) (falseNegCount obs pred) ↔
      (∃ i, obs i = true) ∧ (∃ i, obs i = false) ∧
        (∃ i, pred i = true) ∧ (∃ i, pred i = false) := by
  have h1 : (truePosCount obs pred : ℝ) + (falsePosCount obs pred : ℝ) =
      ((Finset.univ.filter fun i ↦ pred i = true).card : ℝ) := by
    exact_mod_cast truePosCount_add_falsePosCount obs pred
  have h2 : (truePosCount obs pred : ℝ) + (falseNegCount obs pred : ℝ) =
      ((Finset.univ.filter fun i ↦ obs i = true).card : ℝ) := by
    exact_mod_cast truePosCount_add_falseNegCount obs pred
  have h3 : (trueNegCount obs pred : ℝ) + (falsePosCount obs pred : ℝ) =
      ((Finset.univ.filter fun i ↦ obs i = false).card : ℝ) := by
    exact_mod_cast trueNegCount_add_falsePosCount obs pred
  have h4 : (trueNegCount obs pred : ℝ) + (falseNegCount obs pred : ℝ) =
      ((Finset.univ.filter fun i ↦ pred i = false).card : ℝ) := by
    exact_mod_cast trueNegCount_add_falseNegCount obs pred
  rw [matthewsDenomSq_apply, h1, h2, h3, h4]
  have hpos_iff : ∀ p : ι → Bool, ∀ b : Bool,
      (0 : ℝ) < ((Finset.univ.filter fun i ↦ p i = b).card : ℝ) ↔ ∃ i, p i = b := by
    intro p b
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  constructor
  · intro hD
    have hpT : 0 < ((Finset.univ.filter fun i ↦ pred i = true).card : ℝ) := by
      by_contra hle
      have h0 : ((Finset.univ.filter fun i ↦ pred i = true).card : ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      simp [h0] at hD
    have hoT : 0 < ((Finset.univ.filter fun i ↦ obs i = true).card : ℝ) := by
      by_contra hle
      have h0 : ((Finset.univ.filter fun i ↦ obs i = true).card : ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      simp [h0] at hD
    have hoF : 0 < ((Finset.univ.filter fun i ↦ obs i = false).card : ℝ) := by
      by_contra hle
      have h0 : ((Finset.univ.filter fun i ↦ obs i = false).card : ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      simp [h0] at hD
    have hpF : 0 < ((Finset.univ.filter fun i ↦ pred i = false).card : ℝ) := by
      by_contra hle
      have h0 : ((Finset.univ.filter fun i ↦ pred i = false).card : ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      simp [h0] at hD
    exact ⟨(hpos_iff obs true).mp hoT, (hpos_iff obs false).mp hoF,
      (hpos_iff pred true).mp hpT, (hpos_iff pred false).mp hpF⟩
  · rintro ⟨hoT, hoF, hpT, hpF⟩
    exact mul_pos (mul_pos (mul_pos ((hpos_iff pred true).mpr hpT)
      ((hpos_iff obs true).mpr hoT)) ((hpos_iff obs false).mpr hoF))
      ((hpos_iff pred false).mpr hpF)

/-- For non-constant observed and predicted labelings, `matthewsCorr obs pred = 1` if and only if
`pred = obs`. -/
theorem matthewsCorr_eq_one_iff (obs pred : ι → Bool)
    (hobsT : ∃ i, obs i = true) (hobsF : ∃ i, obs i = false)
    (hpredT : ∃ i, pred i = true) (hpredF : ∃ i, pred i = false) :
    matthewsCorr obs pred = 1 ↔ pred = obs := by
  have hD : 0 < matthewsDenomSq (truePosCount obs pred) (trueNegCount obs pred)
      (falsePosCount obs pred) (falseNegCount obs pred) :=
    (matthewsDenomSq_pos_iff obs pred).mpr ⟨hobsT, hobsF, hpredT, hpredF⟩
  rw [matthewsCorr_def, matthewsCorrCounts_eq_one_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hD]
  simp only [Nat.cast_eq_zero, falsePosCount_def, falseNegCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨hfp, hfn⟩
    ext i
    cases ho : obs i <;> cases hp : pred i
    · rfl
    · exact False.elim (hfp ho hp)
    · exact False.elim (hfn ho hp)
    · rfl
  · rintro rfl
    exact ⟨fun i ho hp ↦ by rw [ho] at hp; exact Bool.noConfusion hp,
      fun i ho hp ↦ by rw [ho] at hp; exact Bool.noConfusion hp⟩

/-- For non-constant observed and predicted labelings, `matthewsCorr obs pred = -1` if and only if
`pred i = !obs i` for every `i`. -/
theorem matthewsCorr_eq_neg_one_iff (obs pred : ι → Bool)
    (hobsT : ∃ i, obs i = true) (hobsF : ∃ i, obs i = false)
    (hpredT : ∃ i, pred i = true) (hpredF : ∃ i, pred i = false) :
    matthewsCorr obs pred = -1 ↔ ∀ i, pred i = !obs i := by
  have hneg : matthewsCorr obs pred = -1 ↔ matthewsCorr obs (fun i ↦ !pred i) = 1 := by
    rw [matthewsCorr_neg_right]; constructor <;> intro h <;> linarith
  have hpredT' : ∃ i, (!pred i) = true := by
    obtain ⟨i, hi⟩ := hpredF
    exact ⟨i, by simp [hi]⟩
  have hpredF' : ∃ i, (!pred i) = false := by
    obtain ⟨i, hi⟩ := hpredT
    exact ⟨i, by simp [hi]⟩
  rw [hneg, matthewsCorr_eq_one_iff obs (fun i ↦ !pred i) hobsT hobsF hpredT' hpredF']
  constructor
  · intro h i
    have hi := congrFun h i
    cases ho : obs i <;> cases hp : pred i <;> simp_all
  · intro h
    ext i
    simp [h i]

end MatthewsCorrelation

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Perfect agreement on `Fin 4` (`![true, true, false, false]` vs itself) achieves
`accuracy = 1`. -/
theorem accuracy_fin4_perfect :
    accuracy (![true, true, false, false] : Fin 4 → Bool) ![true, true, false, false] = 1 :=
  accuracy_self _

/-- Perfect agreement on `Fin 4` (`![true, true, false, false]` vs itself) achieves
`matthewsCorr = 1`. -/
theorem matthewsCorr_fin4_perfect :
    matthewsCorr (![true, true, false, false] : Fin 4 → Bool) ![true, true, false, false] = 1 :=
  (matthewsCorr_eq_one_iff _ _ ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨2, rfl⟩).mpr rfl

/-- Complete reversal on `Fin 4` (`![true, true, false, false]` vs `![false, false, true, true]`)
achieves `accuracy = 0`. -/
theorem accuracy_fin4_reversed :
    accuracy (![true, true, false, false] : Fin 4 → Bool) ![false, false, true, true] = 0 := by
  rw [accuracy_eq_zero_iff]
  intro i
  fin_cases i <;> rfl

/-- Complete reversal on `Fin 4` (`![true, true, false, false]` vs `![false, false, true, true]`)
achieves `matthewsCorr = -1`. -/
theorem matthewsCorr_fin4_reversed :
    matthewsCorr (![true, true, false, false] : Fin 4 → Bool)
      ![false, false, true, true] = -1 := by
  rw [matthewsCorr_eq_neg_one_iff _ _ ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩]
  intro i
  fin_cases i <;> rfl

/-- Asymmetric classification on `Fin 4` (`![true, true, false, false]` vs
`![true, true, true, false]`) has `TP = 2`, `TN = 1`, `FP = 1`, `FN = 0` and achieves
`accuracy = 3 / 4`. -/
theorem accuracy_fin4_asymmetric :
    accuracy (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 3 / 4 := by
  have htp : truePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 2 := by decide
  have htn : trueNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfp : falsePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfn : falseNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 0 := by decide
  rw [accuracy_def, htp, htn, hfp, hfn, accuracyCounts_apply]
  norm_num

/-- Asymmetric classification on `Fin 4` (`![true, true, false, false]` vs
`![true, true, true, false]`) achieves `matthewsCorr = 1 / Real.sqrt 3`. -/
theorem matthewsCorr_fin4_asymmetric :
    matthewsCorr (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 / Real.sqrt 3 := by
  have htp : truePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 2 := by decide
  have htn : trueNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfp : falsePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfn : falseNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 0 := by decide
  rw [matthewsCorr_def, htp, htn, hfp, hfn, matthewsCorrCounts_apply, matthewsDenomSq_apply]
  have h12 : Real.sqrt (((↑(2 : ℕ) : ℝ) + ↑(1 : ℕ)) * (↑(2 : ℕ) + ↑(0 : ℕ)) *
      (↑(1 : ℕ) + ↑(1 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ))) = 2 * Real.sqrt 3 := by
    have hmul : ((↑(2 : ℕ) : ℝ) + ↑(1 : ℕ)) * (↑(2 : ℕ) + ↑(0 : ℕ)) *
        (↑(1 : ℕ) + ↑(1 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ)) = 2 ^ 2 * 3 := by norm_num
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h12]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq]
  norm_num

end Witnesses

end ProbabilityTheory
