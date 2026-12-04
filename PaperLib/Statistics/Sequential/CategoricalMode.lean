/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Sequential.WaldIdentity

/-!
# Categorical Mode Hypotheses and Empirical Category Statistics

This module develops probability-mass-function mode hypotheses on arbitrary (possibly countably
infinite) category spaces, together with sequential empirical category counts, empirical
frequencies, observed-category sets, and measurability with respect to prefix filtrations, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Attainment of positive suprema**: any nonnegative summable real family indexed by an arbitrary
   type `ι` has bounded range and attains its supremum whenever that supremum is strictly positive.
2. **Runner-up probability and categorical mode hypotheses**: for any `P : PMF α` on an arbitrary
   alphabet `α`, `P.toProbDist` is summable with total mass `1`, and relative to a reference
   category `r : α`, the runner-up probability `P.runnerUpProb r`, modal gap `P.modalGap r`, null
   hypothesis set `PMF.modeNullSet r`, and alternative hypothesis set `PMF.modeAltSet r` admit
   attainment and pointwise characterizations.
3. **Sequential empirical category statistics and measurability**: for an `α`-valued discrete-time
   process `X : ℕ → Ω → α`, the empirical counts `ProbabilityTheory.categoryCount`, empirical
   frequencies `ProbabilityTheory.categoryFreq`, and observed-category sets
   `ProbabilityTheory.observedCategories` satisfy recursion, fiberwise summation identities,
   partial-sum identification, and measurability with respect to
   `ProbabilityTheory.prefixFiltration`.
4. **Countably infinite full-support witnesses**: explicit geometric and tied-geometric
   distributions on `ℕ` witness both `PMF.modeAltSet 0` and `PMF.modeNullSet 0` with strictly
   positive point masses everywhere.

## Main definitions

* `PMF.runnerUpProb`, `PMF.modalGap`: runner-up probability and modal gap of `P : PMF α` relative
  to a reference category `r : α`.
* `PMF.modeNullSet`, `PMF.modeAltSet`: composite null and alternative mode hypothesis sets on
  `PMF α`.
* `ProbabilityTheory.categoryCount`, `ProbabilityTheory.categoryFreq`,
  `ProbabilityTheory.observedCategories`: sequential empirical counts, relative frequencies, and
  finite sets of observed categories.

## Main results

* `ProbabilityTheory.bddAbove_range_of_summable_nonneg`,
  `ProbabilityTheory.exists_eq_iSup_of_summable_nonneg`: boundedness above and attainment of a
  positive supremum for nonnegative summable real families.
* `PMF.summable_toProbDist`, `PMF.tsum_toProbDist`, `PMF.toProbDist_le_one`,
  `PMF.runnerUpProb_add_toProbDist_le_one`: summability, normalization, and top-two mass bound.
* `PMF.exists_ne_eq_runnerUpProb_of_pos`, `PMF.exists_runnerUp_ge_of_mem_modeNullSet`,
  `PMF.mem_modeNullSet_iff_exists_ge`, `PMF.mem_modeAltSet_iff_forall_lt`: runner-up attainment
  and pointwise characterizations of `PMF.modeNullSet` and `PMF.modeAltSet`.
* `ProbabilityTheory.cast_categoryCount_eq_partialSumProcess`,
  `ProbabilityTheory.sum_categoryCount_observedCategories`,
  `ProbabilityTheory.sum_categoryFreq_observedCategories`: partial-sum identification and
  observed-category summation identities.
* `ProbabilityTheory.measurable_categoryCount`,
  `ProbabilityTheory.stronglyMeasurable_categoryCount_real`,
  `ProbabilityTheory.stronglyMeasurable_categoryFreq`,
  `ProbabilityTheory.measurableSet_mem_observedCategories`: prefix-filtration measurability.
* `ProbabilityTheory.exists_nontrivial_infinite_modeAlt_and_modeNull`: countably infinite
  full-support witnesses for `PMF.modeAltSet 0` and `PMF.modeNullSet 0`.

## References

* [L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*][wasserman2004]
  (2004), Springer Texts in Statistics, Springer, New York, doi:10.1007/978-0-387-21736-9,
  ISBN 0-387-40272-1, Zbl 1053.62005.
* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*][boucheron_lugosi_massart_2013] (2013), Oxford University Press,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.

## Tags

categorical distribution, mode testing, runner-up probability, empirical frequency,
sequential statistics
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### Attainment of Positive Suprema for Nonnegative Summable Families -/

namespace ProbabilityTheory

/-- The range of any nonnegative summable real family is bounded above (by its total sum). -/
theorem bddAbove_range_of_summable_nonneg {ι : Type*} {x : ι → ℝ}
    (hnn : ∀ a, 0 ≤ x a) (hsum : Summable x) :
    BddAbove (Set.range x) := by
  refine ⟨∑' b, x b, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact hsum.le_tsum a fun b _ ↦ hnn b

/-- Any nonnegative summable real family with strictly positive supremum attains its supremum at
some index. -/
theorem exists_eq_iSup_of_summable_nonneg {ι : Type*} {x : ι → ℝ}
    (hnn : ∀ a, 0 ≤ x a) (hsum : Summable x) (hpos : 0 < ⨆ a, x a) :
    ∃ a : ι, x a = ⨆ b, x b := by
  have hbdd : BddAbove (Set.range x) := bddAbove_range_of_summable_nonneg hnn hsum
  have hne_ι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hpos
  set s : ℝ := ⨆ b, x b
  set S : Set ι := {a | s / 2 < x a}
  have hhalf_pos : 0 < s / 2 := half_pos hpos
  have hS_fin : S.Finite := by
    have hmem : {a : ι | x a < s / 2} ∈ Filter.cofinite :=
      hsum.tendsto_cofinite_zero (Iio_mem_nhds hhalf_pos)
    have hcompl_fin : ({a : ι | x a < s / 2}ᶜ : Set ι).Finite := hmem
    refine hcompl_fin.subset fun a ha ↦ ?_
    change ¬ x a < s / 2
    exact not_lt.mpr (le_of_lt ha)
  have hS_ne : S.Nonempty := by
    have hlt : s / 2 < ⨆ b, x b := half_lt_self hpos
    exact (lt_ciSup_iff hbdd).mp hlt
  let F : Finset ι := hS_fin.toFinset
  have hF_ne : F.Nonempty := by
    rcases hS_ne with ⟨a, ha⟩
    exact ⟨a, hS_fin.mem_toFinset.mpr ha⟩
  rcases Finset.exists_max_image F x hF_ne with ⟨a₀, ha₀F, hmax⟩
  have ha₀S : s / 2 < x a₀ := hS_fin.mem_toFinset.mp ha₀F
  refine ⟨a₀, le_antisymm (le_ciSup hbdd a₀) (ciSup_le fun b ↦ ?_)⟩
  by_cases hb : b ∈ F
  · exact hmax b hb
  · have hble : x b ≤ s / 2 := not_lt.mp fun hlt ↦ hb (hS_fin.mem_toFinset.mpr hlt)
    exact hble.trans ha₀S.le

end ProbabilityTheory

/-! ### Categorical Mode Hypotheses on `PMF α` -/

namespace PMF

section RunnerUpAndMode

variable {α : Type*}

/-- For any probability mass function `P : PMF α`, the real-valued probability vector
`P.toProbDist` is summable. -/
theorem summable_toProbDist (P : PMF α) : Summable P.toProbDist := by
  have htsum : ∑' a, P a ≠ ⊤ := by
    rw [P.tsum_coe]
    exact ENNReal.one_ne_top
  simpa [PMF.toProbDist_def] using ENNReal.summable_toReal htsum

/-- For any probability mass function `P : PMF α`, the total sum of `P.toProbDist` equals `1`. -/
theorem tsum_toProbDist (P : PMF α) : ∑' a, P.toProbDist a = 1 := by
  have hne : ∀ a, P a ≠ ⊤ := fun a ↦ P.apply_ne_top a
  simp only [PMF.toProbDist_apply]
  rw [← ENNReal.tsum_toReal_eq hne, P.tsum_coe, ENNReal.toReal_one]

/-- Every coordinate of `P.toProbDist` is at most `1`. -/
theorem toProbDist_le_one (P : PMF α) (a : α) : P.toProbDist a ≤ 1 := by
  rw [PMF.toProbDist_apply]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using P.coe_le_one a)

/-- The **runner-up probability** of a probability mass function `P : PMF α` relative to a
reference category `r : α`, defined as `⨆_{a ≠ r} P.toProbDist a`. -/
@[expose] noncomputable def runnerUpProb (P : PMF α) (r : α) : ℝ :=
  ⨆ a : {a : α // a ≠ r}, P.toProbDist a.1

/-- Definitional expansion of `PMF.runnerUpProb`. -/
theorem runnerUpProb_def (P : PMF α) (r : α) :
    P.runnerUpProb r = ⨆ a : {a : α // a ≠ r}, P.toProbDist a.1 :=
  rfl

private theorem bddAbove_range_runnerUp (P : PMF α) (r : α) :
    BddAbove (Set.range fun a : {a : α // a ≠ r} ↦ P.toProbDist a.1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact P.toProbDist_le_one a.1

/-- The runner-up probability `P.runnerUpProb r` is always nonnegative. -/
theorem runnerUpProb_nonneg (P : PMF α) (r : α) : 0 ≤ P.runnerUpProb r :=
  Real.iSup_nonneg fun a ↦ P.toProbDist_nonneg a.1

/-- The runner-up probability `P.runnerUpProb r` is always at most `1`. -/
theorem runnerUpProb_le_one (P : PMF α) (r : α) : P.runnerUpProb r ≤ 1 := by
  by_cases h : Nonempty {a : α // a ≠ r}
  · exact ciSup_le fun a ↦ P.toProbDist_le_one a.1
  · rw [not_nonempty_iff] at h
    rw [runnerUpProb_def, Real.iSup_of_isEmpty]
    exact zero_le_one

/-- For every category `a ≠ r`, its probability `P.toProbDist a` is bounded above by
`P.runnerUpProb r`. -/
theorem toProbDist_le_runnerUpProb (P : PMF α) {r a : α} (ha : a ≠ r) :
    P.toProbDist a ≤ P.runnerUpProb r :=
  le_ciSup (P.bddAbove_range_runnerUp r) ⟨a, ha⟩

/-- Characterization of `P.runnerUpProb r ≤ c` for nonnegative thresholds `c`, valid on any type
`α` (including subsingletons). -/
theorem runnerUpProb_le_iff_of_nonneg (P : PMF α) (r : α) {c : ℝ} (hc : 0 ≤ c) :
    P.runnerUpProb r ≤ c ↔ ∀ a : α, a ≠ r → P.toProbDist a ≤ c := by
  constructor
  · intro hle a ha
    exact (P.toProbDist_le_runnerUpProb ha).trans hle
  · intro hall
    by_cases h : Nonempty {a : α // a ≠ r}
    · exact ciSup_le fun a ↦ hall a.1 a.2
    · rw [not_nonempty_iff] at h
      rw [runnerUpProb_def, Real.iSup_of_isEmpty]
      exact hc

/-- Characterization of `P.runnerUpProb r ≤ c` on any nontrivial alphabet `α`. -/
theorem runnerUpProb_le_iff [Nontrivial α] (P : PMF α) (r : α) {c : ℝ} :
    P.runnerUpProb r ≤ c ↔ ∀ a : α, a ≠ r → P.toProbDist a ≤ c := by
  have hne : Nonempty {a : α // a ≠ r} := by
    rcases exists_ne r with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩⟩
  constructor
  · intro hle a ha
    exact (P.toProbDist_le_runnerUpProb ha).trans hle
  · intro hall
    exact ciSup_le fun a ↦ hall a.1 a.2

/-- The sum of the probability of `r` and its runner-up probability never exceeds `1`. -/
theorem runnerUpProb_add_toProbDist_le_one (P : PMF α) (r : α) :
    P.toProbDist r + P.runnerUpProb r ≤ 1 := by
  classical
  have hsub : 0 ≤ 1 - P.toProbDist r := sub_nonneg.mpr (P.toProbDist_le_one r)
  suffices P.runnerUpProb r ≤ 1 - P.toProbDist r by linarith
  rw [P.runnerUpProb_le_iff_of_nonneg r hsub]
  intro a ha
  have hpair : P.toProbDist r + P.toProbDist a ≤ ∑' b, P.toProbDist b := by
    have hsum_pair :
        ∑ b ∈ ({r, a} : Finset α), P.toProbDist b = P.toProbDist r + P.toProbDist a := by
      rw [Finset.sum_pair ha.symm]
    rw [← hsum_pair]
    exact P.summable_toProbDist.sum_le_tsum ({r, a} : Finset α) fun b _ ↦ P.toProbDist_nonneg b
  rw [P.tsum_toProbDist] at hpair
  linarith

/-- Whenever `P.runnerUpProb r > 0`, some category `a ≠ r` attains the runner-up probability. -/
theorem exists_ne_eq_runnerUpProb_of_pos (P : PMF α) (r : α) (hpos : 0 < P.runnerUpProb r) :
    ∃ a : α, a ≠ r ∧ P.toProbDist a = P.runnerUpProb r := by
  have hsum : Summable fun a : {a : α // a ≠ r} ↦ P.toProbDist a.1 :=
    P.summable_toProbDist.comp_injective Subtype.val_injective
  have hnn : ∀ a : {a : α // a ≠ r}, 0 ≤ P.toProbDist a.1 := fun a ↦ P.toProbDist_nonneg a.1
  rcases ProbabilityTheory.exists_eq_iSup_of_summable_nonneg hnn hsum hpos with ⟨⟨a, ha⟩, hxa⟩
  exact ⟨a, ha, hxa⟩

/-- The **mode null hypothesis set** `PMF.modeNullSet r`, consisting of all probability mass
functions `P : PMF α` for which category `r` is not the unique strict mode
(`P.toProbDist r ≤ P.runnerUpProb r`). -/
@[expose] def modeNullSet (r : α) : Set (PMF α) :=
  {P | P.toProbDist r ≤ P.runnerUpProb r}

/-- The **mode alternative hypothesis set** `PMF.modeAltSet r`, consisting of all probability mass
functions `P : PMF α` for which category `r` is the unique strict mode
(`P.runnerUpProb r < P.toProbDist r`). -/
@[expose] def modeAltSet (r : α) : Set (PMF α) :=
  {P | P.runnerUpProb r < P.toProbDist r}

/-- The **modal gap** `P.modalGap r = P.toProbDist r - P.runnerUpProb r` of a probability mass
function `P` at category `r`. -/
@[expose] noncomputable def modalGap (P : PMF α) (r : α) : ℝ :=
  P.toProbDist r - P.runnerUpProb r

/-- Definitional expansion of `PMF.modeNullSet`. -/
theorem modeNullSet_def (r : α) :
    modeNullSet r = {P | P.toProbDist r ≤ P.runnerUpProb r} :=
  rfl

/-- Membership characterization for `PMF.modeNullSet`. -/
@[simp, grind =]
theorem mem_modeNullSet_iff {r : α} {P : PMF α} :
    P ∈ modeNullSet r ↔ P.toProbDist r ≤ P.runnerUpProb r :=
  Iff.rfl

/-- Definitional expansion of `PMF.modeAltSet`. -/
theorem modeAltSet_def (r : α) :
    modeAltSet r = {P | P.runnerUpProb r < P.toProbDist r} :=
  rfl

/-- Membership characterization for `PMF.modeAltSet`. -/
@[simp, grind =]
theorem mem_modeAltSet_iff {r : α} {P : PMF α} :
    P ∈ modeAltSet r ↔ P.runnerUpProb r < P.toProbDist r :=
  Iff.rfl

/-- Definitional expansion of `PMF.modalGap`. -/
theorem modalGap_def (P : PMF α) (r : α) :
    P.modalGap r = P.toProbDist r - P.runnerUpProb r :=
  rfl

/-- The complement of `PMF.modeNullSet r` is `PMF.modeAltSet r`. -/
@[simp, grind =]
theorem modeNullSet_compl_eq_modeAltSet (r : α) :
    (modeNullSet r)ᶜ = modeAltSet r := by
  ext P
  simp [not_le]

/-- The complement of `PMF.modeAltSet r` is `PMF.modeNullSet r`. -/
@[simp, grind =]
theorem modeAltSet_compl_eq_modeNullSet (r : α) :
    (modeAltSet r)ᶜ = modeNullSet r := by
  ext P
  simp [not_lt]

/-- The null and alternative mode hypothesis sets are disjoint. -/
theorem disjoint_modeNullSet_modeAltSet (r : α) :
    Disjoint (modeNullSet r) (modeAltSet r) := by
  rw [← modeNullSet_compl_eq_modeAltSet]
  exact disjoint_compl_right

/-- A distribution lies in `PMF.modeAltSet r` if and only if its modal gap at `r` is strictly
positive. -/
theorem mem_modeAltSet_iff_modalGap_pos {P : PMF α} {r : α} :
    P ∈ modeAltSet r ↔ 0 < P.modalGap r := by
  rw [mem_modeAltSet_iff, modalGap_def, sub_pos]

/-- A distribution lies in `PMF.modeNullSet r` if and only if its modal gap at `r` is
nonpositive. -/
theorem mem_modeNullSet_iff_modalGap_nonpos {P : PMF α} {r : α} :
    P ∈ modeNullSet r ↔ P.modalGap r ≤ 0 := by
  rw [mem_modeNullSet_iff, modalGap_def, sub_nonpos]

/-- Under the mode null hypothesis `P ∈ PMF.modeNullSet r`, there always exists a competing
category `a ≠ r` attaining `P.runnerUpProb r` with probability at least `P.toProbDist r`. -/
theorem exists_runnerUp_ge_of_mem_modeNullSet {P : PMF α} {r : α} (hP : P ∈ modeNullSet r) :
    ∃ a : α, a ≠ r ∧ P.toProbDist a = P.runnerUpProb r ∧ P.toProbDist r ≤ P.toProbDist a := by
  have hle : P.toProbDist r ≤ P.runnerUpProb r := hP
  have hpos : 0 < P.runnerUpProb r := by
    by_cases hr : 0 < P.toProbDist r
    · exact lt_of_lt_of_le hr hle
    · have hr0 : P.toProbDist r = 0 := le_antisymm (not_lt.mp hr) (P.toProbDist_nonneg r)
      have hex : ∃ b : α, P.toProbDist b ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑' b, P.toProbDist b = 0 := by simp only [hall, tsum_zero]
        rw [P.tsum_toProbDist] at hzero
        exact one_ne_zero hzero
      rcases hex with ⟨b, hbne⟩
      have hbpos : 0 < P.toProbDist b := lt_of_le_of_ne (P.toProbDist_nonneg b) (Ne.symm hbne)
      have hbr : b ≠ r := by
        intro hEq
        subst hEq
        exact hbne hr0
      exact lt_of_lt_of_le hbpos (P.toProbDist_le_runnerUpProb hbr)
  rcases P.exists_ne_eq_runnerUpProb_of_pos r hpos with ⟨a, ha, hEq⟩
  exact ⟨a, ha, hEq, hEq ▸ hle⟩

/-- Pointwise characterization of `PMF.modeNullSet r`: `r` fails to be the unique strict mode if
and only if some other category `a ≠ r` has probability at least `P.toProbDist r`. -/
theorem mem_modeNullSet_iff_exists_ge {P : PMF α} {r : α} :
    P ∈ modeNullSet r ↔ ∃ a : α, a ≠ r ∧ P.toProbDist r ≤ P.toProbDist a := by
  constructor
  · intro hP
    rcases exists_runnerUp_ge_of_mem_modeNullSet hP with ⟨a, ha, _, hle⟩
    exact ⟨a, ha, hle⟩
  · rintro ⟨a, ha, hle⟩
    exact hle.trans (P.toProbDist_le_runnerUpProb ha)

/-- Pointwise characterization of `PMF.modeAltSet r`: `r` is the unique strict mode if and only
if every other category `a ≠ r` has strictly smaller probability than `P.toProbDist r`. -/
theorem mem_modeAltSet_iff_forall_lt {P : PMF α} {r : α} :
    P ∈ modeAltSet r ↔ ∀ a : α, a ≠ r → P.toProbDist a < P.toProbDist r := by
  rw [← modeNullSet_compl_eq_modeAltSet, Set.mem_compl_iff, mem_modeNullSet_iff_exists_ge]
  push Not
  rfl

end RunnerUpAndMode

end PMF

/-! ### Empirical Category Counts, Frequencies, and Observed Categories -/

namespace ProbabilityTheory

section EmpiricalCategoryStatistics

variable {Ω α : Type*} [DecidableEq α]

/-- The empirical count of category `a` among the first `t` observations
`X 0 ω, …, X (t - 1) ω`. -/
@[expose] def categoryCount (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) : ℕ :=
  ((Finset.range t).filter (fun i ↦ X i ω = a)).card

/-- The empirical relative frequency of category `a` among the first `t` observations
`X 0 ω, …, X (t - 1) ω` (with value `0` when `t = 0`). -/
@[expose] noncomputable def categoryFreq (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) : ℝ :=
  (categoryCount X t a ω : ℝ) / (t : ℝ)

/-- The finite set of distinct categories observed among the first `t` observations
`X 0 ω, …, X (t - 1) ω`. -/
@[expose] def observedCategories (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) : Finset α :=
  (Finset.range t).image (fun i ↦ X i ω)

/-- Definitional expansion of `ProbabilityTheory.categoryCount`. -/
theorem categoryCount_def (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    categoryCount X t a ω = ((Finset.range t).filter (fun i ↦ X i ω = a)).card :=
  rfl

/-- At horizon `0`, every empirical category count vanishes. -/
@[simp, grind =]
theorem categoryCount_zero (X : ℕ → Ω → α) (a : α) (ω : Ω) :
    categoryCount X 0 a ω = 0 := by
  simp [categoryCount]

/-- One-step recursion for `ProbabilityTheory.categoryCount`. -/
theorem categoryCount_succ (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    categoryCount X (t + 1) a ω = categoryCount X t a ω + if X t ω = a then 1 else 0 := by
  simp only [categoryCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- The empirical count of any category among `t` observations is at most `t`. -/
theorem categoryCount_le (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    categoryCount X t a ω ≤ t := by
  calc
    categoryCount X t a ω ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

/-- Empirical category counts are monotone in the sample horizon `t`. -/
theorem categoryCount_mono (X : ℕ → Ω → α) {s t : ℕ} (hst : s ≤ t) (a : α) (ω : Ω) :
    categoryCount X s a ω ≤ categoryCount X t a ω :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hst))

/-- Expressing `categoryCount` as a finite sum of `{0, 1}` indicator terms. -/
theorem categoryCount_eq_sum_ite (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    categoryCount X t a ω = ∑ i ∈ Finset.range t, if X i ω = a then 1 else 0 := by
  simp [categoryCount_def, Finset.sum_boole]

/-- The real-cast empirical count `(categoryCount X t a ω : ℝ)` coincides with
`partialSumProcess` of the real indicator increments `fun i ω' ↦ if X i ω' = a then 1 else 0`. -/
theorem cast_categoryCount_eq_partialSumProcess (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    (categoryCount X t a ω : ℝ) =
      partialSumProcess (fun i ω' ↦ if X i ω' = a then (1 : ℝ) else 0) t ω := by
  rw [categoryCount_eq_sum_ite, partialSumProcess_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Definitional expansion of `ProbabilityTheory.categoryFreq`. -/
theorem categoryFreq_def (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    categoryFreq X t a ω = (categoryCount X t a ω : ℝ) / (t : ℝ) :=
  rfl

/-- At horizon `0`, every empirical category frequency vanishes. -/
@[simp, grind =]
theorem categoryFreq_zero (X : ℕ → Ω → α) (a : α) (ω : Ω) :
    categoryFreq X 0 a ω = 0 := by
  simp [categoryFreq]

/-- Empirical category frequencies are always nonnegative. -/
theorem categoryFreq_nonneg (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    0 ≤ categoryFreq X t a ω := by
  rw [categoryFreq_def]
  positivity

/-- Empirical category frequencies are always at most `1`. -/
theorem categoryFreq_le_one (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    categoryFreq X t a ω ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [categoryFreq_def, div_le_one (Nat.cast_pos.mpr ht)]
    exact Nat.cast_le.mpr (categoryCount_le X t a ω)

/-- Definitional expansion of `ProbabilityTheory.observedCategories`. -/
theorem observedCategories_def (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    observedCategories X t ω = (Finset.range t).image (fun i ↦ X i ω) :=
  rfl

/-- At horizon `0`, no categories have been observed. -/
@[simp, grind =]
theorem observedCategories_zero (X : ℕ → Ω → α) (ω : Ω) :
    observedCategories X 0 ω = ∅ := by
  simp [observedCategories]

/-- One-step recursion for `ProbabilityTheory.observedCategories`. -/
theorem observedCategories_succ (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    observedCategories X (t + 1) ω = insert (X t ω) (observedCategories X t ω) := by
  simp [observedCategories_def, Finset.range_add_one]

/-- Membership characterization for `ProbabilityTheory.observedCategories`. -/
theorem mem_observedCategories_iff (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    a ∈ observedCategories X t ω ↔ ∃ i < t, X i ω = a := by
  simp [observedCategories_def]

/-- Observed-category sets are monotone in the sample horizon `t`. -/
theorem observedCategories_mono (X : ℕ → Ω → α) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    observedCategories X s ω ⊆ observedCategories X t ω :=
  Finset.image_subset_image (Finset.range_mono hst)

/-- At most `t` distinct categories can be observed in `t` samples. -/
theorem card_observedCategories_le (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    (observedCategories X t ω).card ≤ t := by
  calc
    (observedCategories X t ω).card ≤ (Finset.range t).card := Finset.card_image_le
    _ = t := Finset.card_range t

/-- A category has strictly positive empirical count at horizon `t` if and only if it belongs to
`observedCategories X t ω`. -/
theorem categoryCount_pos_iff_mem_observedCategories (X : ℕ → Ω → α) (t : ℕ) (a : α) (ω : Ω) :
    0 < categoryCount X t a ω ↔ a ∈ observedCategories X t ω := by
  rw [categoryCount_def, Finset.card_pos, mem_observedCategories_iff]
  constructor
  · rintro ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hit, hia⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hit, hia⟩⟩

/-- A category has zero empirical count at horizon `t` if and only if it does not belong to
`observedCategories X t ω`. -/
theorem categoryCount_eq_zero_iff_notMem_observedCategories (X : ℕ → Ω → α) (t : ℕ) (a : α)
    (ω : Ω) :
    categoryCount X t a ω = 0 ↔ a ∉ observedCategories X t ω := by
  rw [← categoryCount_pos_iff_mem_observedCategories, not_lt, Nat.le_zero]

/-- Summing empirical category counts over all observed categories recovers the sample size `t`. -/
theorem sum_categoryCount_observedCategories (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    ∑ a ∈ observedCategories X t ω, categoryCount X t a ω = t := by
  have hfib :=
    Finset.card_eq_sum_card_fiberwise (s := Finset.range t)
      (t := observedCategories X t ω) (f := fun i ↦ X i ω)
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)
  rw [Finset.card_range] at hfib
  exact hfib.symm

/-- For any positive sample size `t > 0`, the empirical frequencies sum to `1` over the observed
categories. -/
theorem sum_categoryFreq_observedCategories (X : ℕ → Ω → α) {t : ℕ} (ht : 0 < t) (ω : Ω) :
    ∑ a ∈ observedCategories X t ω, categoryFreq X t a ω = 1 := by
  simp only [categoryFreq_def, ← Finset.sum_div, ← Nat.cast_sum,
    sum_categoryCount_observedCategories]
  exact div_self (Nat.cast_ne_zero.mpr ht.ne')

end EmpiricalCategoryStatistics

section EmpiricalMeasurability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  [DecidableEq α]

/-- The empirical count `categoryCount X t a` is measurable with respect to the prefix σ-algebra
`prefixFiltration X hX t`. -/
theorem measurable_categoryCount (X : ℕ → Ω → α) (hX : ∀ k, Measurable (X k)) (t : ℕ) (a : α) :
    Measurable[prefixFiltration X hX t] (fun ω ↦ categoryCount X t a ω) := by
  have heq : (fun ω ↦ categoryCount X t a ω) =
      fun ω ↦ ∑ i ∈ Finset.range t, if X i ω = a then (1 : ℕ) else 0 :=
    funext fun ω ↦ categoryCount_eq_sum_ite X t a ω
  rw [heq]
  refine Finset.measurable_sum (Finset.range t) fun i hi ↦ ?_
  have hit : i < t := Finset.mem_range.mp hi
  have hmeas_set : MeasurableSet[prefixFiltration X hX t] {ω | X i ω = a} :=
    measurable_prefixFiltration_of_lt X hX hit (measurableSet_singleton a)
  exact Measurable.ite hmeas_set measurable_const measurable_const

/-- The real-valued empirical count `fun ω ↦ (categoryCount X t a ω : ℝ)` is strongly measurable
with respect to `prefixFiltration X hX t`. -/
theorem stronglyMeasurable_categoryCount_real (X : ℕ → Ω → α) (hX : ∀ k, Measurable (X k))
    (t : ℕ) (a : α) :
    StronglyMeasurable[prefixFiltration X hX t] (fun ω ↦ (categoryCount X t a ω : ℝ)) :=
  (measurable_from_top.comp (measurable_categoryCount X hX t a)).stronglyMeasurable

/-- The empirical frequency `categoryFreq X t a` is strongly measurable with respect to
`prefixFiltration X hX t`. -/
theorem stronglyMeasurable_categoryFreq (X : ℕ → Ω → α) (hX : ∀ k, Measurable (X k))
    (t : ℕ) (a : α) :
    StronglyMeasurable[prefixFiltration X hX t] (fun ω ↦ categoryFreq X t a ω) := by
  have hmeas : Measurable[prefixFiltration X hX t] (fun ω ↦ (categoryCount X t a ω : ℝ)) :=
    measurable_from_top.comp (measurable_categoryCount X hX t a)
  exact (hmeas.div_const (t : ℝ)).stronglyMeasurable

/-- The event that category `a` has been observed among the first `t` samples is measurable with
respect to `prefixFiltration X hX t`. -/
theorem measurableSet_mem_observedCategories (X : ℕ → Ω → α) (hX : ∀ k, Measurable (X k))
    (t : ℕ) (a : α) :
    MeasurableSet[prefixFiltration X hX t] {ω | a ∈ observedCategories X t ω} := by
  have heq : {ω | a ∈ observedCategories X t ω} = ⋃ i ∈ Finset.range t, X i ⁻¹' {a} := by
    ext ω
    simp [mem_observedCategories_iff]
  rw [heq]
  refine Finset.measurableSet_biUnion (Finset.range t) fun i hi ↦ ?_
  exact measurable_prefixFiltration_of_lt X hX (Finset.mem_range.mp hi) (measurableSet_singleton a)

end EmpiricalMeasurability

/-! ### Nontrivial Countably Infinite Witnesses -/

section InfiniteWitnesses

private lemma tsum_half_pow_succ_ennreal :
    ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
  rw [hsub, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma hasSum_half_pow_succ_ennreal :
    HasSum (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) 1 :=
  tsum_half_pow_succ_ennreal ▸ CompleteLattice.summable.hasSum

private noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1), hasSum_half_pow_succ_ennreal⟩

private lemma geomHalfPMF_toProbDist (n : ℕ) :
    geomHalfPMF.toProbDist n = (2 : ℝ)⁻¹ ^ (n + 1) := by
  change ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)).toReal = (2 : ℝ)⁻¹ ^ (n + 1)
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma geomHalfPMF_runnerUpProb_zero : geomHalfPMF.runnerUpProb 0 = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [geomHalfPMF.runnerUpProb_le_iff 0]
    intro n hn
    rw [geomHalfPMF_toProbDist]
    have hge : 2 ≤ n + 1 := Nat.succ_le_succ (Nat.pos_of_ne_zero hn)
    calc
      (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (2 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      _ = 1 / 4 := by norm_num
  · calc
      (1 / 4 : ℝ) = geomHalfPMF.toProbDist 1 := by
        rw [geomHalfPMF_toProbDist]
        norm_num
      _ ≤ geomHalfPMF.runnerUpProb 0 :=
        geomHalfPMF.toProbDist_le_runnerUpProb (by norm_num)

private noncomputable def tiedGeomWeights : ℕ → ℝ≥0∞
  | 0 => (4 : ℝ≥0∞)⁻¹
  | 1 => (4 : ℝ≥0∞)⁻¹
  | n + 2 => (2 : ℝ≥0∞)⁻¹ ^ (n + 2)

private lemma hasSum_tiedGeomWeights : HasSum tiedGeomWeights 1 := by
  suffices htsum : ∑' n : ℕ, tiedGeomWeights n = 1 from
    htsum ▸ CompleteLattice.summable.hasSum
  rw [tsum_eq_zero_add' CompleteLattice.summable,
    tsum_eq_zero_add' CompleteLattice.summable]
  have htail : ∑' n : ℕ, tiedGeomWeights (n + 2) = (2 : ℝ≥0∞)⁻¹ := by
    have hfun : (fun n : ℕ ↦ tiedGeomWeights (n + 2)) =
        fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      ext n
      simp [tiedGeomWeights, pow_succ']
    rw [hfun, ENNReal.tsum_mul_left, tsum_half_pow_succ_ennreal, mul_one]
  change (4 : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0∞)⁻¹ + ∑' n : ℕ, tiedGeomWeights (n + 2)) = 1
  rw [htail, ← add_assoc]
  have h44 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
      norm_num
    rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  rw [h44, ENNReal.inv_two_add_inv_two]

private noncomputable def tiedGeomPMF : PMF ℕ :=
  ⟨tiedGeomWeights, hasSum_tiedGeomWeights⟩

private lemma tiedGeomPMF_toProbDist_zero : tiedGeomPMF.toProbDist 0 = 1 / 4 := by
  change ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma tiedGeomPMF_toProbDist_one : tiedGeomPMF.toProbDist 1 = 1 / 4 := by
  change ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma tiedGeomPMF_toProbDist_add_two (n : ℕ) :
    tiedGeomPMF.toProbDist (n + 2) = (2 : ℝ)⁻¹ ^ (n + 2) := by
  change ((2 : ℝ≥0∞)⁻¹ ^ (n + 2)).toReal = (2 : ℝ)⁻¹ ^ (n + 2)
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma tiedGeomPMF_runnerUpProb_zero : tiedGeomPMF.runnerUpProb 0 = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [tiedGeomPMF.runnerUpProb_le_iff 0]
    intro n hn
    match n with
    | 0 => exact absurd rfl hn
    | 1 => rw [tiedGeomPMF_toProbDist_one]
    | n + 2 =>
      rw [tiedGeomPMF_toProbDist_add_two]
      calc
        (2 : ℝ)⁻¹ ^ (n + 2) ≤ (2 : ℝ)⁻¹ ^ (2 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 2 n)
        _ = 1 / 4 := by norm_num
  · calc
      (1 / 4 : ℝ) = tiedGeomPMF.toProbDist 1 := tiedGeomPMF_toProbDist_one.symm
      _ ≤ tiedGeomPMF.runnerUpProb 0 := tiedGeomPMF.toProbDist_le_runnerUpProb (by norm_num)

/-- Explicit countably infinite full-support witnesses on `ℕ`: a geometric distribution lying in
`PMF.modeAltSet 0` with `P₁(0) = 1/2`, runner-up probability `1/4`, and modal gap `1/4`, together
with a tied full-support distribution lying in `PMF.modeNullSet 0` with `P₂(0) = 1/4`, runner-up
probability `1/4`, and modal gap `0`. -/
theorem exists_nontrivial_infinite_modeAlt_and_modeNull :
    ∃ P₁ P₂ : PMF ℕ,
      (∀ n, 0 < P₁.toProbDist n) ∧
      P₁ ∈ PMF.modeAltSet 0 ∧
      P₁.toProbDist 0 = 1 / 2 ∧
      P₁.runnerUpProb 0 = 1 / 4 ∧
      P₁.modalGap 0 = 1 / 4 ∧
      (∀ n, 0 < P₂.toProbDist n) ∧
      P₂ ∈ PMF.modeNullSet 0 ∧
      P₂.toProbDist 0 = 1 / 4 ∧
      P₂.runnerUpProb 0 = 1 / 4 ∧
      P₂.modalGap 0 = 0 := by
  have hgeom0 : geomHalfPMF.toProbDist 0 = 1 / 2 := by
    rw [geomHalfPMF_toProbDist]
    norm_num
  refine ⟨geomHalfPMF, tiedGeomPMF, ?_, ?_, hgeom0, geomHalfPMF_runnerUpProb_zero, ?_,
    ?_, ?_, tiedGeomPMF_toProbDist_zero, tiedGeomPMF_runnerUpProb_zero, ?_⟩
  · intro n
    rw [geomHalfPMF_toProbDist]
    positivity
  · rw [PMF.mem_modeAltSet_iff, hgeom0, geomHalfPMF_runnerUpProb_zero]
    norm_num
  · rw [PMF.modalGap_def, hgeom0, geomHalfPMF_runnerUpProb_zero]
    norm_num
  · intro n
    match n with
    | 0 => rw [tiedGeomPMF_toProbDist_zero]; norm_num
    | 1 => rw [tiedGeomPMF_toProbDist_one]; norm_num
    | n + 2 => rw [tiedGeomPMF_toProbDist_add_two]; positivity
  · rw [PMF.mem_modeNullSet_iff, tiedGeomPMF_toProbDist_zero, tiedGeomPMF_runnerUpProb_zero]
  · rw [PMF.modalGap_def, tiedGeomPMF_toProbDist_zero, tiedGeomPMF_runnerUpProb_zero, sub_self]

end InfiniteWitnesses

end ProbabilityTheory
