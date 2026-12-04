/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fleiss's Kappa for Multi-Rater Nominal Agreement

Reusable statistical infrastructure for Fleiss's $\kappa$ coefficient (Fleiss, 1971) measuring
inter-rater reliability across $n$ items, $m$ nominal categories, and $N$ raters per item over
finite item and category types `ι` and `κ`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Statistics.fleissCategoryProportion`: overall proportion $C_j = \frac{1}{N |\iota|}
  \sum_{i \in \iota} P(d_i, c_j)$ of ratings assigned to category `j`.
* `Statistics.fleissItemAgreement`: proportion $R_i = \frac{1}{\binom{N}{2}} \sum_{j \in \kappa}
  \binom{P(d_i, c_j)}{2}$ of agreeing rater pairs on item `i`.
* `Statistics.fleissExpectedAgreement`: expected chance pair agreement
  $C_E = \sum_{j \in \kappa} C_j^2$.
* `Statistics.fleissObservedAgreement`: mean observed pair agreement
  $\overline{R} = \frac{1}{|\iota|} \sum_{i \in \iota} R_i$.
* `Statistics.fleissKappa`: Fleiss's $\kappa = (\overline{R} - C_E) / (1 - C_E)$.

## Main results

* `Statistics.sum_fleissCategoryProportion`, `Statistics.fleissCategoryProportion_mem_Icc`:
  unit sum and $[0, 1]$ range bounds for category proportions.
* `Statistics.fleissItemAgreement_mem_Icc`, `Statistics.fleissItemAgreement_eq_one_iff`:
  $[0, 1]$ range bounds and unanimous-item characterization for item pair agreement.
* `Statistics.fleissExpectedAgreement_mem_Icc`, `Statistics.fleissExpectedAgreement_eq_one_iff`:
  $[0, 1]$ range bounds and single-category concentration characterization for $C_E$.
* `Statistics.fleissObservedAgreement_mem_Icc`, `Statistics.fleissObservedAgreement_eq_one_iff`:
  $[0, 1]$ range bounds and unanimous-table characterization for $\overline{R}$.
* `Statistics.fleissKappa_le_one`, `Statistics.fleissKappa_eq_one_iff`,
  `Statistics.fleissKappa_pos_iff`, `Statistics.fleissKappa_eq_zero_iff`,
  `Statistics.fleissKappa_neg_iff`, `Statistics.fleissKappa_ge_neg_div`:
  upper bound $\kappa \le 1$, extremal and sign characterizations, and marginal-dependent lower
  bound $-C_E / (1 - C_E) \le \kappa$.
* `Statistics.fleissKappa_perfect_example`, `Statistics.fleissKappa_disagreement_example`,
  `Statistics.fleissKappa_chance_example`, `Statistics.fleissKappa_partial_example`:
  concrete evaluations for $\kappa \in \{1, -1, 0, 1 / 4\}$.

## References

* J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological Bulletin
  76(5) (1971), 378–382, doi:10.1037/h0031619.
* J. L. Fleiss, B. Levin, and M. C. Paik, *Statistical Methods for Rates and Proportions*, 3rd ed.,
  Wiley Series in Probability and Statistics, Wiley, 2003, doi:10.1002/0471445428.
* A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley Series in Probability and Statistics,
  Wiley, 2002, doi:10.1002/0471249688.
* R. Falotico and P. Quatto, *Fleiss' kappa statistic without paradoxes*, Quality & Quantity
  (2014), doi:10.1007/s11135-014-0003-1.

## Tags

Fleiss's kappa, inter-rater agreement, nominal classification, reliability
-/

public section

open scoped BigOperators

namespace Statistics

/-! ### Definitions of Fleiss's kappa components -/

section CategoryDefinitions

variable {ι κ : Type*} [Fintype ι]

/-- Overall proportion of annotations assigned to category `j` across all items in `ι` when
each item is rated by `numRaters` annotators:
$C_j = \frac{1}{N n} \sum_{i \in \iota} P(d_i, c_j)$. -/
@[expose]
noncomputable def fleissCategoryProportion (counts : ι → κ → ℕ) (numRaters : ℕ) (j : κ) : ℝ :=
  (∑ i : ι, (counts i j : ℝ)) / ((numRaters : ℝ) * (Fintype.card ι : ℝ))

/-- Definitional equality for `fleissCategoryProportion`. -/
theorem fleissCategoryProportion_def (counts : ι → κ → ℕ) (numRaters : ℕ) (j : κ) :
    fleissCategoryProportion counts numRaters j =
      (∑ i : ι, (counts i j : ℝ)) / ((numRaters : ℝ) * (Fintype.card ι : ℝ)) := by
  unfold fleissCategoryProportion
  rfl

/-- Zero rating counts yield zero category proportion. -/
@[simp]
theorem fleissCategoryProportion_zero (numRaters : ℕ) (j : κ) :
    fleissCategoryProportion (fun (_ : ι) (_ : κ) ↦ 0) numRaters j = 0 := by
  simp [fleissCategoryProportion_def]

end CategoryDefinitions

section ItemDefinitions

variable {ι κ : Type*} [Fintype κ]

/-- Proportion of agreeing rater pairs on item `i` out of $\binom{N}{2}$ possible pairs:
$R_i = \frac{1}{\binom{N}{2}} \sum_{j \in \kappa} \binom{P(d_i, c_j)}{2}$. -/
@[expose]
noncomputable def fleissItemAgreement (counts : ι → κ → ℕ) (numRaters : ℕ) (i : ι) : ℝ :=
  (∑ j : κ, ((counts i j).choose 2 : ℝ)) / ((numRaters.choose 2 : ℕ) : ℝ)

/-- Definitional equality for `fleissItemAgreement`. -/
theorem fleissItemAgreement_def (counts : ι → κ → ℕ) (numRaters : ℕ) (i : ι) :
    fleissItemAgreement counts numRaters i =
      (∑ j : κ, ((counts i j).choose 2 : ℝ)) / ((numRaters.choose 2 : ℕ) : ℝ) := by
  unfold fleissItemAgreement
  rfl

/-- Zero rating counts yield zero item pair agreement. -/
@[simp]
theorem fleissItemAgreement_zero (numRaters : ℕ) (i : ι) :
    fleissItemAgreement (fun (_ : ι) (_ : κ) ↦ 0) numRaters i = 0 := by
  simp [fleissItemAgreement_def]

end ItemDefinitions

section AggregateDefinitions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Expected pair agreement by random chance under the empirical marginal category proportions:
$C_E = \sum_{j \in \kappa} C_j^2$. -/
@[expose]
noncomputable def fleissExpectedAgreement (counts : ι → κ → ℕ) (numRaters : ℕ) : ℝ :=
  ∑ j : κ, (fleissCategoryProportion counts numRaters j) ^ 2

/-- Definitional equality for `fleissExpectedAgreement`. -/
theorem fleissExpectedAgreement_def (counts : ι → κ → ℕ) (numRaters : ℕ) :
    fleissExpectedAgreement counts numRaters =
      ∑ j : κ, (fleissCategoryProportion counts numRaters j) ^ 2 := by
  unfold fleissExpectedAgreement
  rfl

/-- Mean observed pair agreement across all items in `ι`:
$\overline{R} = \frac{1}{n} \sum_{i \in \iota} R_i$. -/
@[expose]
noncomputable def fleissObservedAgreement (counts : ι → κ → ℕ) (numRaters : ℕ) : ℝ :=
  (∑ i : ι, fleissItemAgreement counts numRaters i) / (Fintype.card ι : ℝ)

/-- Definitional equality for `fleissObservedAgreement`. -/
theorem fleissObservedAgreement_def (counts : ι → κ → ℕ) (numRaters : ℕ) :
    fleissObservedAgreement counts numRaters =
      (∑ i : ι, fleissItemAgreement counts numRaters i) / (Fintype.card ι : ℝ) := by
  unfold fleissObservedAgreement
  rfl

/-- Fleiss's $\kappa$ inter-rater reliability coefficient:
$\kappa = \frac{\overline{R} - C_E}{1 - C_E}$. -/
@[expose]
noncomputable def fleissKappa (counts : ι → κ → ℕ) (numRaters : ℕ) : ℝ :=
  (fleissObservedAgreement counts numRaters - fleissExpectedAgreement counts numRaters) /
    (1 - fleissExpectedAgreement counts numRaters)

/-- Definitional equality for `fleissKappa`. -/
theorem fleissKappa_def (counts : ι → κ → ℕ) (numRaters : ℕ) :
    fleissKappa counts numRaters =
      (fleissObservedAgreement counts numRaters - fleissExpectedAgreement counts numRaters) /
        (1 - fleissExpectedAgreement counts numRaters) := by
  unfold fleissKappa
  rfl

/-- Zero rating counts yield zero expected agreement. -/
@[simp]
theorem fleissExpectedAgreement_zero (numRaters : ℕ) :
    fleissExpectedAgreement (fun (_ : ι) (_ : κ) ↦ 0) numRaters = 0 := by
  simp [fleissExpectedAgreement_def]

/-- Zero rating counts yield zero observed agreement. -/
@[simp]
theorem fleissObservedAgreement_zero (numRaters : ℕ) :
    fleissObservedAgreement (fun (_ : ι) (_ : κ) ↦ 0) numRaters = 0 := by
  simp [fleissObservedAgreement_def]

/-- Zero rating counts yield zero Fleiss's $\kappa$. -/
@[simp]
theorem fleissKappa_zero (numRaters : ℕ) :
    fleissKappa (fun (_ : ι) (_ : κ) ↦ 0) numRaters = 0 := by
  simp [fleissKappa_def]

end AggregateDefinitions

/-! ### Combinatorial identities for pair counts -/

section PairCountHelpers

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [Nat.mul_add, Nat.mul_add, two_mul_choose_two, two_mul_choose_two, two_mul_choose_two]
  cases a <;> cases b <;> simp; ring

private lemma sum_choose_two_le_choose_two_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, (f x).choose 2 ≤ (∑ x ∈ s, f x).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, choose_two_add]
    exact le_add_of_le_of_nonneg (Nat.add_le_add_left ih _) (Nat.zero_le _)

private lemma sum_choose_two_eq_choose_two_sum_iff {α : Type*} (s : Finset α) (f : α → ℕ)
    (hsum : 2 ≤ ∑ x ∈ s, f x) :
    ∑ x ∈ s, (f x).choose 2 = (∑ x ∈ s, f x).choose 2 ↔
      ∃ x ∈ s, f x = ∑ y ∈ s, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha] at hsum ⊢
    rw [choose_two_add]
    have hle := sum_choose_two_le_choose_two_sum s f
    constructor
    · intro heq
      have hprod0 : f a * ∑ x ∈ s, f x = 0 := by omega
      rcases Nat.mul_eq_zero.mp hprod0 with hfa | hrest
      · have hs2 : 2 ≤ ∑ x ∈ s, f x := by omega
        have heq' : ∑ x ∈ s, (f x).choose 2 = (∑ x ∈ s, f x).choose 2 := by
          simp only [hfa, Nat.choose_zero_succ] at heq
          omega
        obtain ⟨x, hxs, hfx⟩ := (ih hs2).mp heq'
        exact ⟨x, Finset.mem_insert_of_mem hxs, by omega⟩
      · exact ⟨a, Finset.mem_insert_self a s, by omega⟩
    · rintro ⟨x, hx, hfx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · have hrest : ∑ y ∈ s, f y = 0 := by omega
        have hall0 : ∀ y ∈ s, f y = 0 := Finset.sum_eq_zero_iff.mp hrest
        have hch0 : ∑ y ∈ s, (f y).choose 2 = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by simp [hall0 y hy]
        simp [hrest, hch0]
      · have hle_mem : f x ≤ ∑ y ∈ s, f y := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hxs
        have hfa : f a = 0 := by omega
        have hs2 : 2 ≤ ∑ y ∈ s, f y := by omega
        have heq_s : ∑ y ∈ s, (f y).choose 2 = (∑ y ∈ s, f y).choose 2 :=
          (ih hs2).mpr ⟨x, hxs, by omega⟩
        simp [hfa, heq_s]

end PairCountHelpers

/-! ### Range bounds and characterizations -/

section ItemBounds

variable {ι κ : Type*}

/-- Category proportions are nonnegative. -/
theorem fleissCategoryProportion_nonneg [Fintype ι] (counts : ι → κ → ℕ) (numRaters : ℕ)
    (j : κ) :
    0 ≤ fleissCategoryProportion counts numRaters j := by
  rw [fleissCategoryProportion_def]
  positivity

/-- Item pair agreement is nonnegative. -/
theorem fleissItemAgreement_nonneg [Fintype κ] (counts : ι → κ → ℕ) (numRaters : ℕ) (i : ι) :
    0 ≤ fleissItemAgreement counts numRaters i := by
  rw [fleissItemAgreement_def]
  positivity

/-- Item pair agreement is at most `1` when item `i` receives `numRaters` annotations. -/
theorem fleissItemAgreement_le_one [Fintype κ] (counts : ι → κ → ℕ) {numRaters : ℕ} {i : ι}
    (hrow : ∑ j : κ, counts i j = numRaters) :
    fleissItemAgreement counts numRaters i ≤ 1 := by
  rw [fleissItemAgreement_def]
  by_cases hden : ((numRaters.choose 2 : ℕ) : ℝ) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : (0 : ℝ) < (numRaters.choose 2 : ℕ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hden)
    rw [div_le_one hpos]
    have hnat : ∑ j : κ, (counts i j).choose 2 ≤ numRaters.choose 2 := by
      rw [← hrow]
      exact sum_choose_two_le_choose_two_sum Finset.univ (counts i)
    exact_mod_cast hnat

/-- Item pair agreement lies in `[0, 1]` when item `i` receives `numRaters` annotations. -/
theorem fleissItemAgreement_mem_Icc [Fintype κ] (counts : ι → κ → ℕ) {numRaters : ℕ} {i : ι}
    (hrow : ∑ j : κ, counts i j = numRaters) :
    fleissItemAgreement counts numRaters i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fleissItemAgreement_nonneg counts numRaters i, fleissItemAgreement_le_one counts hrow⟩

/-- For `2 ≤ numRaters` and `∑ j, counts i j = numRaters`, `fleissItemAgreement = 1`
if and only if all `numRaters` annotators place item `i` in the same category. -/
theorem fleissItemAgreement_eq_one_iff [Fintype κ] (counts : ι → κ → ℕ) {numRaters : ℕ} {i : ι}
    (hN : 2 ≤ numRaters) (hrow : ∑ j : κ, counts i j = numRaters) :
    fleissItemAgreement counts numRaters i = 1 ↔ ∃ j : κ, counts i j = numRaters := by
  have hden_pos : (0 : ℝ) < (numRaters.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_pos hN
  rw [fleissItemAgreement_def, div_eq_one_iff_eq hden_pos.ne']
  norm_cast
  conv_lhs => rw [← hrow]
  rw [sum_choose_two_eq_choose_two_sum_iff Finset.univ (counts i) (by omega)]
  simp [hrow]

end ItemBounds

section Bounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- When `ι` is nonempty, `0 < numRaters`, and every item receives `numRaters` annotations,
the category proportions sum to `1`. -/
theorem sum_fleissCategoryProportion [Nonempty ι] (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hN : 0 < numRaters) (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    ∑ j : κ, fleissCategoryProportion counts numRaters j = 1 := by
  simp only [fleissCategoryProportion_def]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hrow_real : ∀ i : ι, ∑ j : κ, (counts i j : ℝ) = (numRaters : ℝ) := fun i ↦ by
    exact_mod_cast hrow i
  simp only [hrow_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN_ne : (numRaters : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hN_ne, hn_ne]

/-- Every category proportion is at most `1` when each item receives `numRaters` annotations. -/
theorem fleissCategoryProportion_le_one (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) (j : κ) :
    fleissCategoryProportion counts numRaters j ≤ 1 := by
  by_cases hι : IsEmpty ι
  · simp [fleissCategoryProportion_def]
  · rw [not_isEmpty_iff] at hι
    by_cases hN : numRaters = 0
    · simp [fleissCategoryProportion_def, hN]
    · have hNpos : 0 < numRaters := Nat.pos_of_ne_zero hN
      have hsum := sum_fleissCategoryProportion counts hNpos hrow
      calc
        fleissCategoryProportion counts numRaters j
          ≤ ∑ k : κ, fleissCategoryProportion counts numRaters k :=
            Finset.single_le_sum (fun k _ ↦ fleissCategoryProportion_nonneg counts numRaters k)
              (Finset.mem_univ j)
        _ = 1 := hsum

/-- Every category proportion lies in `[0, 1]` when each item receives `numRaters` annotations. -/
theorem fleissCategoryProportion_mem_Icc (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) (j : κ) :
    fleissCategoryProportion counts numRaters j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fleissCategoryProportion_nonneg counts numRaters j,
    fleissCategoryProportion_le_one counts hrow j⟩

/-- Expected chance agreement is nonnegative. -/
theorem fleissExpectedAgreement_nonneg (counts : ι → κ → ℕ) (numRaters : ℕ) :
    0 ≤ fleissExpectedAgreement counts numRaters := by
  rw [fleissExpectedAgreement_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Expected chance agreement is at most `1` when each item receives `numRaters` annotations. -/
theorem fleissExpectedAgreement_le_one (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    fleissExpectedAgreement counts numRaters ≤ 1 := by
  by_cases hι : IsEmpty ι
  · simp [fleissExpectedAgreement_def, fleissCategoryProportion_def]
  · rw [not_isEmpty_iff] at hι
    by_cases hN : numRaters = 0
    · simp [fleissExpectedAgreement_def, fleissCategoryProportion_def, hN]
    · have hNpos : 0 < numRaters := Nat.pos_of_ne_zero hN
      calc
        fleissExpectedAgreement counts numRaters
          = ∑ j : κ, (fleissCategoryProportion counts numRaters j) ^ 2 :=
            fleissExpectedAgreement_def counts numRaters
        _ ≤ ∑ j : κ, fleissCategoryProportion counts numRaters j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h0 := fleissCategoryProportion_nonneg counts numRaters j
            have h1 := fleissCategoryProportion_le_one counts hrow j
            nlinarith
        _ = 1 := sum_fleissCategoryProportion counts hNpos hrow

/-- Expected chance agreement lies in `[0, 1]` when each item receives `numRaters` annotations. -/
theorem fleissExpectedAgreement_mem_Icc (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    fleissExpectedAgreement counts numRaters ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fleissExpectedAgreement_nonneg counts numRaters,
    fleissExpectedAgreement_le_one counts hrow⟩

/-- When `ι` is nonempty, `0 < numRaters`, and each item receives `numRaters` annotations,
`fleissExpectedAgreement = 1` if and only if all annotations fall into a single category. -/
theorem fleissExpectedAgreement_eq_one_iff [Nonempty ι] (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hN : 0 < numRaters) (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    fleissExpectedAgreement counts numRaters = 1 ↔
      ∃ j₀ : κ, ∀ i : ι, counts i j₀ = numRaters := by
  classical
  have hsum := sum_fleissCategoryProportion counts hN hrow
  have hdiff :
      1 - fleissExpectedAgreement counts numRaters =
        ∑ j : κ, fleissCategoryProportion counts numRaters j *
          (1 - fleissCategoryProportion counts numRaters j) := by
    conv_lhs => rw [← hsum, fleissExpectedAgreement_def]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · -- Step 1: C_E = 1 forces some category proportion to equal 1, saturating every item row.
    intro heq
    have hzero :
        ∑ j : κ, fleissCategoryProportion counts numRaters j *
          (1 - fleissCategoryProportion counts numRaters j) = 0 := by linarith
    have hterm :
        ∀ j ∈ (Finset.univ : Finset κ),
          fleissCategoryProportion counts numRaters j *
            (1 - fleissCategoryProportion counts numRaters j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (fleissCategoryProportion_nonneg counts numRaters j)
          (sub_nonneg.mpr (fleissCategoryProportion_le_one counts hrow j))).mp hzero
    have hex : ∃ j₀ : κ, fleissCategoryProportion counts numRaters j₀ = 1 := by
      by_contra hall
      push Not at hall
      have hall0 : ∀ j : κ, fleissCategoryProportion counts numRaters j = 0 := fun j ↦ by
        rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with h0 | h1
        · exact h0
        · exact False.elim (hall j (by linarith))
      simp [hall0] at hsum
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨j₀, fun i ↦ ?_⟩
    rw [fleissCategoryProportion_def] at hj₀
    have hN_ne : (numRaters : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_nat : ∑ x : ι, counts x j₀ = Fintype.card ι * numRaters := by
      rw [div_eq_one_iff_eq (mul_ne_zero hN_ne hn_ne), mul_comm, ← Nat.cast_mul] at hj₀
      exact_mod_cast hj₀
    have hle_i : ∀ x : ι, counts x j₀ ≤ numRaters := fun x ↦ by
      rw [← hrow x]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    by_contra hne
    have hlt_i : counts i j₀ < numRaters := lt_of_le_of_ne (hle_i i) hne
    have hstrict : ∑ x : ι, counts x j₀ < ∑ _x : ι, numRaters :=
      Finset.sum_lt_sum (fun x _ ↦ hle_i x) ⟨i, Finset.mem_univ i, hlt_i⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hstrict
    omega
  · -- Step 2: Single-category concentration forces category proportions to be an indicator vector.
    rintro ⟨j₀, hj₀⟩
    have hprop : ∀ j : κ,
        fleissCategoryProportion counts numRaters j = if j = j₀ then 1 else 0 := by
      intro j
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        simp only [↓reduceIte, fleissCategoryProportion_def, hj₀, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hN_ne : (numRaters : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hN_ne, hn_ne]
      · simp only [hjj₀, ↓reduceIte, fleissCategoryProportion_def]
        have hzero_i : ∀ i : ι, counts i j = 0 := fun i ↦ by
          have hrow_i := hrow i
          have hj₀_i := hj₀ i
          have hle : counts i j₀ + counts i j ≤ ∑ k : κ, counts i k := by
            have hsub : ({j₀, j} : Finset κ) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg (f := counts i) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hjj₀)] at hsum_pair
          omega
        simp [hzero_i]
    simp [fleissExpectedAgreement_def, hprop]

/-- Mean observed agreement is nonnegative. -/
theorem fleissObservedAgreement_nonneg (counts : ι → κ → ℕ) (numRaters : ℕ) :
    0 ≤ fleissObservedAgreement counts numRaters := by
  rw [fleissObservedAgreement_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ fleissItemAgreement_nonneg counts numRaters i)
    (Nat.cast_nonneg _)

/-- Mean observed agreement is at most `1` when each item receives `numRaters` annotations. -/
theorem fleissObservedAgreement_le_one (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    fleissObservedAgreement counts numRaters ≤ 1 := by
  by_cases hι : IsEmpty ι
  · simp [fleissObservedAgreement_def]
  · rw [not_isEmpty_iff] at hι
    rw [fleissObservedAgreement_def]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hpos]
    calc
      ∑ i : ι, fleissItemAgreement counts numRaters i
        ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ fleissItemAgreement_le_one counts (hrow i)
      _ = (Fintype.card ι : ℝ) := by simp

/-- Mean observed agreement lies in `[0, 1]` when each item receives `numRaters` annotations. -/
theorem fleissObservedAgreement_mem_Icc (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    fleissObservedAgreement counts numRaters ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fleissObservedAgreement_nonneg counts numRaters,
    fleissObservedAgreement_le_one counts hrow⟩

/-- When `ι` is nonempty, `2 ≤ numRaters`, and each item receives `numRaters` annotations,
`fleissObservedAgreement = 1` if and only if on every item all raters agree on a single category. -/
theorem fleissObservedAgreement_eq_one_iff [Nonempty ι] (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hN : 2 ≤ numRaters) (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters) :
    fleissObservedAgreement counts numRaters = 1 ↔
      ∀ i : ι, ∃ j : κ, counts i j = numRaters := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [fleissObservedAgreement_def, div_eq_one_iff_eq hn_pos.ne']
  have hall_one :
      (∑ i : ι, fleissItemAgreement counts numRaters i = (Fintype.card ι : ℝ)) ↔
        ∀ i : ι, fleissItemAgreement counts numRaters i = 1 := by
    have hsub :
        (Fintype.card ι : ℝ) - ∑ i : ι, fleissItemAgreement counts numRaters i =
          ∑ i : ι, (1 - fleissItemAgreement counts numRaters i) := by
      rw [Finset.sum_sub_distrib]
      simp
    constructor
    · intro heq
      have hz : ∑ i : ι, (1 - fleissItemAgreement counts numRaters i) = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.mpr (fleissItemAgreement_le_one counts (hrow i))).mp hz
      intro i
      linarith [hterm i (Finset.mem_univ i)]
    · intro hall
      simp [hall]
  rw [hall_one]
  exact forall_congr' fun i ↦ fleissItemAgreement_eq_one_iff counts hN (hrow i)

/-- Whenever `fleissExpectedAgreement < 1` and each item receives `numRaters` annotations,
Fleiss's $\kappa$ is bounded above by `1`. -/
theorem fleissKappa_le_one (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters)
    (hce : fleissExpectedAgreement counts numRaters < 1) :
    fleissKappa counts numRaters ≤ 1 := by
  rw [fleissKappa_def, div_le_one (sub_pos.mpr hce)]
  linarith [fleissObservedAgreement_le_one counts hrow]

/-- When `ι` is nonempty, `2 ≤ numRaters`, each item receives `numRaters` annotations, and
`fleissExpectedAgreement < 1`, `fleissKappa = 1` if and only if on every item all raters agree on
a single category. -/
theorem fleissKappa_eq_one_iff [Nonempty ι] (counts : ι → κ → ℕ) {numRaters : ℕ}
    (hN : 2 ≤ numRaters) (hrow : ∀ i : ι, ∑ j : κ, counts i j = numRaters)
    (hce : fleissExpectedAgreement counts numRaters < 1) :
    fleissKappa counts numRaters = 1 ↔ ∀ i : ι, ∃ j : κ, counts i j = numRaters := by
  rw [fleissKappa_def, div_eq_one_iff_eq (sub_pos.mpr hce).ne', sub_left_inj,
    fleissObservedAgreement_eq_one_iff counts hN hrow]

/-- When `fleissExpectedAgreement < 1`, `fleissKappa > 0` iff observed agreement exceeds expected
chance agreement. -/
theorem fleissKappa_pos_iff (counts : ι → κ → ℕ) (numRaters : ℕ)
    (hce : fleissExpectedAgreement counts numRaters < 1) :
    0 < fleissKappa counts numRaters ↔
      fleissExpectedAgreement counts numRaters < fleissObservedAgreement counts numRaters := by
  rw [fleissKappa_def, div_pos_iff_of_pos_right (sub_pos.mpr hce), sub_pos]

/-- When `fleissExpectedAgreement < 1`, `fleissKappa = 0` iff observed agreement equals expected
chance agreement. -/
theorem fleissKappa_eq_zero_iff (counts : ι → κ → ℕ) (numRaters : ℕ)
    (hce : fleissExpectedAgreement counts numRaters < 1) :
    fleissKappa counts numRaters = 0 ↔
      fleissObservedAgreement counts numRaters = fleissExpectedAgreement counts numRaters := by
  rw [fleissKappa_def, div_eq_zero_iff, or_iff_left (sub_pos.mpr hce).ne', sub_eq_zero]

/-- When `fleissExpectedAgreement < 1`, `fleissKappa < 0` iff observed agreement falls below
expected chance agreement. -/
theorem fleissKappa_neg_iff (counts : ι → κ → ℕ) (numRaters : ℕ)
    (hce : fleissExpectedAgreement counts numRaters < 1) :
    fleissKappa counts numRaters < 0 ↔
      fleissObservedAgreement counts numRaters < fleissExpectedAgreement counts numRaters := by
  have hpos := sub_pos.mpr hce
  rw [fleissKappa_def, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  · exact fun hlt ↦ Or.inr ⟨sub_neg.mpr hlt, hpos⟩

/-- Marginal-dependent lower bound on Fleiss's $\kappa$: whenever `fleissExpectedAgreement < 1`,
`fleissKappa counts numRaters ≥ -fleissExpectedAgreement counts numRaters /
(1 - fleissExpectedAgreement counts numRaters)`. -/
theorem fleissKappa_ge_neg_div (counts : ι → κ → ℕ) (numRaters : ℕ)
    (hce : fleissExpectedAgreement counts numRaters < 1) :
    -fleissExpectedAgreement counts numRaters / (1 - fleissExpectedAgreement counts numRaters) ≤
      fleissKappa counts numRaters := by
  rw [fleissKappa_def, div_le_div_iff_of_pos_right (sub_pos.mpr hce)]
  linarith [fleissObservedAgreement_nonneg counts numRaters]

end Bounds

/-! ### Concrete evaluations -/

section Examples

/-- Perfect agreement across two items and two categories with three raters yields
`fleissKappa = 1`. -/
theorem fleissKappa_perfect_example :
    fleissKappa (fun (i : Fin 2) (j : Fin 2) ↦ if i = j then 3 else 0) 3 = 1 := by
  have hprop : ∀ j : Fin 2,
      fleissCategoryProportion (fun (i : Fin 2) (k : Fin 2) ↦ if i = k then 3 else 0) 3 j =
        1 / 2 := by
    intro j
    fin_cases j <;> norm_num [fleissCategoryProportion_def, Fin.sum_univ_two]
  have hce :
      fleissExpectedAgreement (fun (i : Fin 2) (k : Fin 2) ↦ if i = k then 3 else 0) 3 = 1 / 2 := by
    simp only [fleissExpectedAgreement_def, Fin.sum_univ_two, hprop]
    norm_num
  have hobs :
      fleissObservedAgreement (fun (i : Fin 2) (k : Fin 2) ↦ if i = k then 3 else 0) 3 = 1 := by
    norm_num [fleissObservedAgreement_def, fleissItemAgreement_def, Fin.sum_univ_two]
  rw [fleissKappa_def, hobs, hce]
  norm_num

/-- Complete pair disagreement where every item is split `(1, 1)` across two categories with two
raters yields `fleissKappa = -1`. -/
theorem fleissKappa_disagreement_example :
    fleissKappa (fun (_ : Fin 2) (_ : Fin 2) ↦ 1) 2 = -1 := by
  have hce : fleissExpectedAgreement (fun (_ : Fin 2) (_ : Fin 2) ↦ 1) 2 = 1 / 2 := by
    norm_num [fleissExpectedAgreement_def, fleissCategoryProportion_def, Fin.sum_univ_two]
  have hobs : fleissObservedAgreement (fun (_ : Fin 2) (_ : Fin 2) ↦ 1) 2 = 0 := by
    have hch1 : Nat.choose 1 2 = 0 := by decide
    norm_num [fleissObservedAgreement_def, fleissItemAgreement_def, Fin.sum_univ_two, hch1]
  rw [fleissKappa_def, hobs, hce]
  norm_num

/-- Chance-level agreement across four items and two categories with two raters and rows
`[[2, 0], [0, 2], [1, 1], [1, 1]]` yields `fleissKappa = 0`. -/
theorem fleissKappa_chance_example :
    let counts : Fin 4 → Fin 2 → ℕ := fun i j ↦
      if i = 0 then (if j = 0 then 2 else 0)
      else if i = 1 then (if j = 0 then 0 else 2)
      else 1
    fleissKappa counts 2 = 0 := by
  intro counts
  have hce : fleissExpectedAgreement counts 2 = 1 / 2 := by
    norm_num [counts, fleissExpectedAgreement_def, fleissCategoryProportion_def,
      Fin.sum_univ_four, Fin.sum_univ_two]
  have hobs : fleissObservedAgreement counts 2 = 1 / 2 := by
    have hch1 : Nat.choose 1 2 = 0 := by decide
    norm_num [counts, fleissObservedAgreement_def, fleissItemAgreement_def,
      Fin.sum_univ_four, Fin.sum_univ_two, hch1]
  rw [fleissKappa_def, hobs, hce]
  norm_num

/-- Partial agreement on a `2 × 2` rating table with counts `[[3, 0], [1, 2]]` and `3` raters
yields `fleissExpectedAgreement = 5 / 9`, `fleissObservedAgreement = 2 / 3`, and
`fleissKappa = 1 / 4`. -/
theorem fleissKappa_partial_example :
    let counts : Fin 2 → Fin 2 → ℕ := fun i j ↦
      if i = 0 then (if j = 0 then 3 else 0) else (if j = 0 then 1 else 2)
    fleissExpectedAgreement counts 3 = 5 / 9 ∧
    fleissObservedAgreement counts 3 = 2 / 3 ∧
    fleissKappa counts 3 = 1 / 4 := by
  intro counts
  have hce : fleissExpectedAgreement counts 3 = 5 / 9 := by
    norm_num [counts, fleissExpectedAgreement_def, fleissCategoryProportion_def, Fin.sum_univ_two]
  have hobs : fleissObservedAgreement counts 3 = 2 / 3 := by
    norm_num [counts, fleissObservedAgreement_def, fleissItemAgreement_def, Fin.sum_univ_two]
  refine ⟨hce, hobs, ?_⟩
  rw [fleissKappa_def, hobs, hce]
  norm_num

end Examples

end Statistics
