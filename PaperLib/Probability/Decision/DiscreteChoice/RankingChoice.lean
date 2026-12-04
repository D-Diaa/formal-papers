/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Ranking-Based Discrete Choice Models, Assortment Regularity, and Consistent Choice Tuples

This module formalizes finite ranking-based discrete choice models (random preference distributions
over permutations $\Sigma = \mathrm{Perm}(\alpha)$) on a finite linearly ordered alternative set
$\alpha$:

1. **Top-choice ranking sets** (`ProbabilityTheory.topChoiceFinset`): for an assortment
   $S \subseteq \alpha$ and alternative $i \in \alpha$, the set $\mathcal{D}_i(S)$ of permutations
   $\sigma$ preferring $i$ over every $j \in S$, together with minimum-rank equivalence,
   disjointness, partitioning over nonempty assortments, and assortment monotonicity.
2. **Choice probabilities and expected revenues** (`ProbabilityTheory.rankingChoiceProb`,
   `ProbabilityTheory.rankingExpectedRevenue`): finite mixture probabilities and linear expected
   revenues over rankings, establishing simplex conservation (`ProbabilityTheory.IsProbDist`),
   regularity (antitonicity under assortment enlargement), continuity in ranking weights, and
   min/max revenue bounds.
3. **Consistent choice tuples** (`ProbabilityTheory.tupleRankings`,
   `ProbabilityTheory.consistentChoiceTuples`): joint preference intersections across an indexed
   collection of past assortments and exact partitioning of the permutation group.
4. **Non-vacuity witnesses on `Fin 2`**: genuine ranking-mixture distribution exhibiting strict
   regularity contraction and consistent vs. inconsistent choice tuples.

## Main declarations

* `ProbabilityTheory.topChoiceFinset`, `ProbabilityTheory.topChoiceFinset_def`,
  `ProbabilityTheory.mem_topChoiceFinset`, `ProbabilityTheory.mem_topChoiceFinset_iff_lt`,
  `ProbabilityTheory.mem_topChoiceFinset_iff_inf'`, `ProbabilityTheory.disjoint_topChoiceFinset`,
  `ProbabilityTheory.biUnion_topChoiceFinset`, `ProbabilityTheory.topChoiceFinset_subset_of_subset`
* `ProbabilityTheory.rankingChoiceProb`, `ProbabilityTheory.rankingChoiceProb_def`,
  `ProbabilityTheory.rankingChoiceProb_eq_zero_of_notMem`,
  `ProbabilityTheory.isProbDist_rankingChoiceProb`,
  `ProbabilityTheory.rankingChoiceProb_antitone_assortment`,
  `ProbabilityTheory.continuous_rankingChoiceProb`
* `ProbabilityTheory.rankingExpectedRevenue`, `ProbabilityTheory.rankingExpectedRevenue_def`,
  `ProbabilityTheory.rankingExpectedRevenue_eq_sum_assortment`,
  `ProbabilityTheory.continuous_rankingExpectedRevenue`,
  `ProbabilityTheory.inf'_le_rankingExpectedRevenue`,
  `ProbabilityTheory.rankingExpectedRevenue_le_sup'`
* `ProbabilityTheory.tupleRankings`, `ProbabilityTheory.consistentChoiceTuples`,
  `ProbabilityTheory.biUnion_tupleRankings`,
  `ProbabilityTheory.biUnion_tupleRankings_inter_topChoice`
* `ProbabilityTheory.rankingChoice_fin2_witness`, `ProbabilityTheory.tupleRankings_fin2_witness`
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Top-Choice Ranking Sets -/

section TopChoice

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The finite set of permutations `σ : Equiv.Perm α` under which alternative `i` belongs to `S`
and is strictly preferred (minimal rank `σ i`) among all alternatives in `S`. -/
def topChoiceFinset (S : Finset α) (i : α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ ↦ i ∈ S ∧ ∀ j ∈ S, σ i ≤ σ j

/-- Definitional unfolding of `ProbabilityTheory.topChoiceFinset`. -/
theorem topChoiceFinset_def (S : Finset α) (i : α) :
    topChoiceFinset S i = Finset.univ.filter fun σ ↦ i ∈ S ∧ ∀ j ∈ S, σ i ≤ σ j :=
  rfl

/-- Membership characterization for `ProbabilityTheory.topChoiceFinset`. -/
@[simp, grind =]
theorem mem_topChoiceFinset {S : Finset α} {i : α} {σ : Equiv.Perm α} :
    σ ∈ topChoiceFinset S i ↔ i ∈ S ∧ ∀ j ∈ S, σ i ≤ σ j := by
  simp [topChoiceFinset_def]

/-- Strict-inequality characterization of `ProbabilityTheory.topChoiceFinset` using injectivity of
permutations. -/
theorem mem_topChoiceFinset_iff_lt {S : Finset α} {i : α} {σ : Equiv.Perm α} :
    σ ∈ topChoiceFinset S i ↔ i ∈ S ∧ ∀ j ∈ S, j ≠ i → σ i < σ j := by
  rw [mem_topChoiceFinset]
  refine ⟨fun ⟨hi, hle⟩ ↦ ⟨hi, fun j hj hne ↦ lt_of_le_of_ne (hle j hj) ?_⟩,
    fun ⟨hi, hlt⟩ ↦ ⟨hi, fun j hj ↦ ?_⟩⟩
  · exact fun heq ↦ hne (σ.injective heq.symm)
  · rcases eq_or_ne j i with rfl | hne
    · exact le_rfl
    · exact (hlt j hj hne).le

/-- Infimum characterization of `ProbabilityTheory.topChoiceFinset` on a nonempty assortment `S`.
-/
theorem mem_topChoiceFinset_iff_inf' {S : Finset α} (hS : S.Nonempty) {i : α} {σ : Equiv.Perm α} :
    σ ∈ topChoiceFinset S i ↔ i ∈ S ∧ σ i = S.inf' hS σ := by
  rw [mem_topChoiceFinset]
  refine ⟨fun ⟨hi, hle⟩ ↦ ⟨hi, le_antisymm (Finset.le_inf' hS σ hle) (Finset.inf'_le σ hi)⟩,
    fun ⟨hi, heq⟩ ↦ ⟨hi, fun j hj ↦ heq ▸ Finset.inf'_le σ hj⟩⟩

/-- On the empty assortment, every top-choice ranking set is empty. -/
@[simp]
theorem topChoiceFinset_empty (i : α) : topChoiceFinset (∅ : Finset α) i = ∅ := by
  ext σ; simp

/-- Any alternative outside `S` has empty top-choice ranking set. -/
theorem topChoiceFinset_eq_empty_of_notMem {S : Finset α} {i : α} (hi : i ∉ S) :
    topChoiceFinset S i = ∅ := by
  ext σ; simp [hi]

/-- On a singleton assortment `{i}`, every permutation chooses `i`. -/
@[simp]
theorem topChoiceFinset_singleton_self (i : α) : topChoiceFinset ({i} : Finset α) i = Finset.univ :=
  by ext σ; simp

/-- On a singleton assortment `{i}`, any `j ≠ i` has empty top-choice ranking set. -/
theorem topChoiceFinset_singleton_of_ne {i j : α} (hne : j ≠ i) :
    topChoiceFinset ({i} : Finset α) j = ∅ :=
  topChoiceFinset_eq_empty_of_notMem (Finset.notMem_singleton.mpr hne)

/-- Top-choice ranking sets for distinct alternatives in the same assortment `S` are disjoint. -/
theorem disjoint_topChoiceFinset (S : Finset α) {i j : α} (hij : i ≠ j) :
    Disjoint (topChoiceFinset S i) (topChoiceFinset S j) := by
  rw [Finset.disjoint_left]
  intro σ hi hj
  rw [mem_topChoiceFinset] at hi hj
  exact hij (σ.injective (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)))

/-- Pairwise disjointness of `topChoiceFinset S` over `(S : Set α)`. -/
theorem pairwise_disjoint_topChoiceFinset (S : Finset α) :
    (S : Set α).PairwiseDisjoint (topChoiceFinset S) :=
  fun _ _ _ _ hij ↦ disjoint_topChoiceFinset S hij

/-- For any nonempty assortment `S`, the top-choice sets `{topChoiceFinset S i | i ∈ S}`
partition `Finset.univ : Finset (Equiv.Perm α)`. -/
theorem biUnion_topChoiceFinset {S : Finset α} (hS : S.Nonempty) :
    S.biUnion (topChoiceFinset S) = Finset.univ := by
  ext σ
  simp only [Finset.mem_biUnion, mem_topChoiceFinset, Finset.mem_univ, iff_true]
  obtain ⟨i, hi, himin⟩ := Finset.exists_mem_eq_inf' hS σ
  exact ⟨i, hi, hi, fun j hj ↦ himin ▸ Finset.inf'_le σ hj⟩

/-- Enlarging an assortment shrinks each incumbent alternative's top-choice ranking set. -/
theorem topChoiceFinset_subset_of_subset {S₁ S₂ : Finset α} (hsub : S₁ ⊆ S₂) {i : α}
    (hi : i ∈ S₁) :
    topChoiceFinset S₂ i ⊆ topChoiceFinset S₁ i := by
  intro σ hσ
  rw [mem_topChoiceFinset] at hσ ⊢
  exact ⟨hi, fun j hj ↦ hσ.2 j (hsub hj)⟩

end TopChoice

/-! ### 2. Ranking-Based Choice Probabilities and Expected Revenue -/

section ChoiceProbAndRevenue

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Predicted probability that alternative `i` is chosen from assortment `S` under ranking
distribution `lam : Equiv.Perm α → ℝ`. -/
def rankingChoiceProb (lam : Equiv.Perm α → ℝ) (S : Finset α) (i : α) : ℝ :=
  ∑ σ ∈ topChoiceFinset S i, lam σ

/-- Definitional unfolding of `ProbabilityTheory.rankingChoiceProb`. -/
theorem rankingChoiceProb_def (lam : Equiv.Perm α → ℝ) (S : Finset α) (i : α) :
    rankingChoiceProb lam S i = ∑ σ ∈ topChoiceFinset S i, lam σ :=
  rfl

/-- Indicator-sum expansion of `ProbabilityTheory.rankingChoiceProb` over all permutations. -/
theorem rankingChoiceProb_eq_sum_ite (lam : Equiv.Perm α → ℝ) (S : Finset α) (i : α) :
    rankingChoiceProb lam S i =
      ∑ σ : Equiv.Perm α, if σ ∈ topChoiceFinset S i then lam σ else 0 := by
  rw [rankingChoiceProb_def]
  symm
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Choice probability vanishes on the empty assortment. -/
@[simp]
theorem rankingChoiceProb_empty (lam : Equiv.Perm α → ℝ) (i : α) :
    rankingChoiceProb lam (∅ : Finset α) i = 0 := by
  simp [rankingChoiceProb_def]

/-- Choice probability vanishes for any alternative outside the offered assortment `S`. -/
theorem rankingChoiceProb_eq_zero_of_notMem (lam : Equiv.Perm α → ℝ) {S : Finset α} {i : α}
    (hi : i ∉ S) :
    rankingChoiceProb lam S i = 0 := by
  simp [rankingChoiceProb_def, topChoiceFinset_eq_empty_of_notMem hi]

/-- On a singleton assortment `{i}`, the choice probability of `i` equals total mass
`∑ σ, lam σ`. -/
theorem rankingChoiceProb_singleton_self (lam : Equiv.Perm α → ℝ) (i : α) :
    rankingChoiceProb lam ({i} : Finset α) i = ∑ σ : Equiv.Perm α, lam σ := by
  simp [rankingChoiceProb_def]

/-- Nonnegative ranking weights induce nonnegative choice probabilities. -/
theorem rankingChoiceProb_nonneg {lam : Equiv.Perm α → ℝ} (hlam : ∀ σ, 0 ≤ lam σ)
    (S : Finset α) (i : α) :
    0 ≤ rankingChoiceProb lam S i :=
  Finset.sum_nonneg fun σ _ ↦ hlam σ

/-- Over any nonempty assortment `S`, the choice probabilities of alternatives in `S` sum to the
total ranking mass `∑ σ, lam σ`. -/
theorem sum_rankingChoiceProb_eq_sum (lam : Equiv.Perm α → ℝ) {S : Finset α} (hS : S.Nonempty) :
    ∑ i ∈ S, rankingChoiceProb lam S i = ∑ σ : Equiv.Perm α, lam σ := by
  simp_rw [rankingChoiceProb_def]
  rw [← Finset.sum_biUnion (pairwise_disjoint_topChoiceFinset S), biUnion_topChoiceFinset hS]

/-- Over any nonempty assortment `S`, choice probabilities across the full alternative space `α`
sum to `∑ σ, lam σ`. -/
theorem sum_univ_rankingChoiceProb (lam : Equiv.Perm α → ℝ) {S : Finset α} (hS : S.Nonempty) :
    ∑ i : α, rankingChoiceProb lam S i = ∑ σ : Equiv.Perm α, lam σ := by
  rw [← Finset.sum_subset (Finset.subset_univ S)
    fun i _ hi ↦ rankingChoiceProb_eq_zero_of_notMem lam hi]
  exact sum_rankingChoiceProb_eq_sum lam hS

/-- Any probability distribution over rankings induces a valid probability distribution on `α`
for every nonempty assortment `S`. -/
theorem isProbDist_rankingChoiceProb {lam : Equiv.Perm α → ℝ} (hlam : IsProbDist lam)
    {S : Finset α} (hS : S.Nonempty) :
    IsProbDist (rankingChoiceProb lam S) :=
  isProbDist_iff.mpr
    ⟨fun i ↦ rankingChoiceProb_nonneg hlam.nonneg S i,
      (sum_univ_rankingChoiceProb lam hS).trans hlam.sum_eq_one⟩

/-- Under a probability distribution over rankings, every choice probability is at most `1`. -/
theorem rankingChoiceProb_le_one {lam : Equiv.Perm α → ℝ} (hlam : IsProbDist lam)
    (S : Finset α) (i : α) :
    rankingChoiceProb lam S i ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · exact (isProbDist_rankingChoiceProb hlam hS).le_one i

/-- **Regularity** of ranking-based choice models: expanding an assortment `S₁ ⊆ S₂` can only
decrease the choice probability of any alternative `i ∈ S₁`. -/
theorem rankingChoiceProb_antitone_assortment {lam : Equiv.Perm α → ℝ} (hlam : ∀ σ, 0 ≤ lam σ)
    {S₁ S₂ : Finset α} (hsub : S₁ ⊆ S₂) {i : α} (hi : i ∈ S₁) :
    rankingChoiceProb lam S₂ i ≤ rankingChoiceProb lam S₁ i := by
  rw [rankingChoiceProb_def, rankingChoiceProb_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (topChoiceFinset_subset_of_subset hsub hi)
    fun σ _ _ ↦ hlam σ

/-- Linearity-induced continuity of `lam ↦ rankingChoiceProb lam S i` on `Equiv.Perm α → ℝ`. -/
theorem continuous_rankingChoiceProb (S : Finset α) (i : α) :
    Continuous (fun lam : Equiv.Perm α → ℝ ↦ rankingChoiceProb lam S i) := by
  simp_rw [rankingChoiceProb_def]
  fun_prop

/-- Expected revenue `∑ i, r i * rankingChoiceProb lam S i` generated by offering assortment `S`
under revenue vector `r` and ranking distribution `lam`. -/
def rankingExpectedRevenue (r : α → ℝ) (lam : Equiv.Perm α → ℝ) (S : Finset α) : ℝ :=
  ∑ i : α, r i * rankingChoiceProb lam S i

/-- Definitional unfolding of `ProbabilityTheory.rankingExpectedRevenue`. -/
theorem rankingExpectedRevenue_def (r : α → ℝ) (lam : Equiv.Perm α → ℝ) (S : Finset α) :
    rankingExpectedRevenue r lam S = ∑ i : α, r i * rankingChoiceProb lam S i :=
  rfl

/-- Expected revenue sums only over alternatives belonging to `S`. -/
theorem rankingExpectedRevenue_eq_sum_assortment (r : α → ℝ) (lam : Equiv.Perm α → ℝ)
    (S : Finset α) :
    rankingExpectedRevenue r lam S = ∑ i ∈ S, r i * rankingChoiceProb lam S i := by
  rw [rankingExpectedRevenue_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
  rw [rankingChoiceProb_eq_zero_of_notMem lam hi, mul_zero]

/-- Inner-product expression for `ProbabilityTheory.rankingExpectedRevenue`. -/
theorem rankingExpectedRevenue_eq_dotProduct (r : α → ℝ) (lam : Equiv.Perm α → ℝ)
    (S : Finset α) :
    rankingExpectedRevenue r lam S = dotProduct r (rankingChoiceProb lam S) :=
  rfl

/-- Expected revenue of the empty assortment vanishes. -/
@[simp]
theorem rankingExpectedRevenue_empty (r : α → ℝ) (lam : Equiv.Perm α → ℝ) :
    rankingExpectedRevenue r lam (∅ : Finset α) = 0 := by
  simp [rankingExpectedRevenue_def]

/-- Expected revenue of a singleton assortment `{i}` equals `r i` whenever `lam` is a
probability distribution. -/
theorem rankingExpectedRevenue_singleton (r : α → ℝ) {lam : Equiv.Perm α → ℝ}
    (hlam : IsProbDist lam) (i : α) :
    rankingExpectedRevenue r lam ({i} : Finset α) = r i := by
  rw [rankingExpectedRevenue_eq_sum_assortment, Finset.sum_singleton,
    rankingChoiceProb_singleton_self, hlam.sum_eq_one, mul_one]

/-- Continuity of `lam ↦ rankingExpectedRevenue r lam S` on `Equiv.Perm α → ℝ`. -/
theorem continuous_rankingExpectedRevenue (r : α → ℝ) (S : Finset α) :
    Continuous (fun lam : Equiv.Perm α → ℝ ↦ rankingExpectedRevenue r lam S) := by
  simp_rw [rankingExpectedRevenue_def, rankingChoiceProb_def]
  fun_prop

/-- Lower bound on expected revenue by the minimum revenue in a nonempty assortment `S`. -/
theorem inf'_le_rankingExpectedRevenue (r : α → ℝ) {lam : Equiv.Perm α → ℝ}
    (hlam : IsProbDist lam) {S : Finset α} (hS : S.Nonempty) :
    S.inf' hS r ≤ rankingExpectedRevenue r lam S := by
  rw [rankingExpectedRevenue_eq_sum_assortment]
  calc S.inf' hS r = S.inf' hS r * ∑ i ∈ S, rankingChoiceProb lam S i := by
        rw [sum_rankingChoiceProb_eq_sum lam hS, hlam.sum_eq_one, mul_one]
    _ = ∑ i ∈ S, S.inf' hS r * rankingChoiceProb lam S i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ S, r i * rankingChoiceProb lam S i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le r hi)
          (rankingChoiceProb_nonneg hlam.nonneg S i)

/-- Upper bound on expected revenue by the maximum revenue in a nonempty assortment `S`. -/
theorem rankingExpectedRevenue_le_sup' (r : α → ℝ) {lam : Equiv.Perm α → ℝ}
    (hlam : IsProbDist lam) {S : Finset α} (hS : S.Nonempty) :
    rankingExpectedRevenue r lam S ≤ S.sup' hS r := by
  rw [rankingExpectedRevenue_eq_sum_assortment]
  calc ∑ i ∈ S, r i * rankingChoiceProb lam S i
      ≤ ∑ i ∈ S, S.sup' hS r * rankingChoiceProb lam S i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_right (Finset.le_sup' r hi)
          (rankingChoiceProb_nonneg hlam.nonneg S i)
    _ = S.sup' hS r * ∑ i ∈ S, rankingChoiceProb lam S i := (Finset.mul_sum _ _ _).symm
    _ = S.sup' hS r := by
        rw [sum_rankingChoiceProb_eq_sum lam hS, hlam.sum_eq_one, mul_one]

end ChoiceProbAndRevenue

/-! ### 3. Consistent Choice Tuples Across Historical Assortments -/

section ChoiceTuples

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]

/-- Set of permutations `σ` that simultaneously select `sel m` from `past m` for every `m : ι`. -/
def tupleRankings (past : ι → Finset α) (sel : ι → α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ ↦ ∀ m, σ ∈ topChoiceFinset (past m) (sel m)

/-- Definitional unfolding of `ProbabilityTheory.tupleRankings`. -/
theorem tupleRankings_def (past : ι → Finset α) (sel : ι → α) :
    tupleRankings past sel = Finset.univ.filter fun σ ↦ ∀ m, σ ∈ topChoiceFinset (past m) (sel m) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.tupleRankings`. -/
@[simp, grind =]
theorem mem_tupleRankings {past : ι → Finset α} {sel : ι → α} {σ : Equiv.Perm α} :
    σ ∈ tupleRankings past sel ↔ ∀ m, σ ∈ topChoiceFinset (past m) (sel m) := by
  simp [tupleRankings_def]

/-- If `sel m ∉ past m` for some `m`, then `tupleRankings past sel = ∅`. -/
theorem tupleRankings_eq_empty_of_not_forall_mem {past : ι → Finset α} {sel : ι → α}
    (h : ¬ ∀ m, sel m ∈ past m) :
    tupleRankings past sel = ∅ := by
  ext σ
  simp only [mem_tupleRankings, Finset.notMem_empty, iff_false]
  intro hmem
  exact h fun m ↦ (mem_topChoiceFinset.mp (hmem m)).1

/-- Distinct choice tuples have disjoint ranking sets. -/
theorem disjoint_tupleRankings (past : ι → Finset α) {sel₁ sel₂ : ι → α} (hne : sel₁ ≠ sel₂) :
    Disjoint (tupleRankings past sel₁) (tupleRankings past sel₂) := by
  rw [Finset.disjoint_left]
  intro σ h₁ h₂
  apply hne
  ext m
  have h1m := mem_tupleRankings.mp h₁ m
  have h2m := mem_tupleRankings.mp h₂ m
  by_contra hm
  exact Finset.disjoint_left.mp (disjoint_topChoiceFinset (past m) hm) h1m h2m

/-- The finite set of **consistent choice tuples** `sel : ι → α` satisfying `sel m ∈ past m` for
every `m` and realized by at least one ranking `σ ∈ Equiv.Perm α`. -/
def consistentChoiceTuples [DecidableEq ι] (past : ι → Finset α) : Finset (ι → α) :=
  (Fintype.piFinset past).filter fun sel ↦ (tupleRankings past sel).Nonempty

/-- Definitional unfolding of `ProbabilityTheory.consistentChoiceTuples`. -/
theorem consistentChoiceTuples_def [DecidableEq ι] (past : ι → Finset α) :
    consistentChoiceTuples past =
      (Fintype.piFinset past).filter fun sel ↦ (tupleRankings past sel).Nonempty :=
  rfl

/-- Membership characterization for `ProbabilityTheory.consistentChoiceTuples`. -/
@[simp, grind =]
theorem mem_consistentChoiceTuples [DecidableEq ι] {past : ι → Finset α} {sel : ι → α} :
    sel ∈ consistentChoiceTuples past ↔
      (∀ m, sel m ∈ past m) ∧ (tupleRankings past sel).Nonempty := by
  simp [consistentChoiceTuples_def]

/-- When every historical assortment `past m` is nonempty, the disjoint sets
`tupleRankings past sel` for `sel ∈ consistentChoiceTuples past` partition
`Finset.univ : Finset (Equiv.Perm α)`. -/
theorem biUnion_tupleRankings [DecidableEq ι] {past : ι → Finset α}
    (hpast : ∀ m, (past m).Nonempty) :
    (consistentChoiceTuples past).biUnion (tupleRankings past) = Finset.univ := by
  ext σ
  simp only [Finset.mem_biUnion, mem_consistentChoiceTuples, mem_tupleRankings, Finset.mem_univ,
    iff_true]
  choose sel hsel using fun m ↦ Finset.exists_mem_eq_inf' (hpast m) σ
  refine ⟨sel, ⟨fun m ↦ (hsel m).1, ⟨σ, mem_tupleRankings.mpr fun m ↦ ?_⟩⟩, fun m ↦ ?_⟩
  · exact (mem_topChoiceFinset_iff_inf' (hpast m)).mpr ⟨(hsel m).1, (hsel m).2.symm⟩
  · exact (mem_topChoiceFinset_iff_inf' (hpast m)).mpr ⟨(hsel m).1, (hsel m).2.symm⟩

/-- Pairwise disjointness of `tupleRankings past sel` across `consistentChoiceTuples past`. -/
theorem pairwise_disjoint_tupleRankings [DecidableEq ι] (past : ι → Finset α) :
    (consistentChoiceTuples past : Set (ι → α)).PairwiseDisjoint (tupleRankings past) :=
  fun _ _ _ _ hne ↦ disjoint_tupleRankings past hne

/-- For any nonempty assortment `S` and choice tuple `sel`, partitioning `tupleRankings past sel`
by the top choice in `S` recovers `tupleRankings past sel`. -/
theorem biUnion_tupleRankings_inter_topChoice (past : ι → Finset α) (sel : ι → α)
    {S : Finset α} (hS : S.Nonempty) :
    S.biUnion (fun i ↦ tupleRankings past sel ∩ topChoiceFinset S i) = tupleRankings past sel := by
  ext σ
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨_, _, hσ, _⟩
    exact hσ
  · intro hσ
    have hmem : σ ∈ S.biUnion (topChoiceFinset S) := by
      rw [biUnion_topChoiceFinset hS]
      exact Finset.mem_univ σ
    obtain ⟨i, hi, htop⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨i, hi, hσ, htop⟩

/-- Pairwise disjointness of the refinement `tupleRankings past sel ∩ topChoiceFinset S i`
over distinct `i ∈ S`. -/
theorem disjoint_tupleRankings_inter_topChoice (past : ι → Finset α) (sel : ι → α)
    (S : Finset α) {i j : α} (hij : i ≠ j) :
    Disjoint (tupleRankings past sel ∩ topChoiceFinset S i)
      (tupleRankings past sel ∩ topChoiceFinset S j) :=
  Finset.disjoint_of_subset_right Finset.inter_subset_right
    (Finset.disjoint_of_subset_left Finset.inter_subset_right (disjoint_topChoiceFinset S hij))

end ChoiceTuples

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Nontrivial witness on `Fin 2`: a mixed ranking distribution over `Equiv.Perm (Fin 2)` yields
a valid probability distribution under `rankingChoiceProb`, with strict regularity contraction
when enlarging `{0}` to `{0, 1}`. -/
theorem rankingChoice_fin2_witness :
    let lam : Equiv.Perm (Fin 2) → ℝ := fun σ ↦ if σ = 1 then (1 / 3 : ℝ)
      else if σ = Equiv.swap (0 : Fin 2) 1 then (2 / 3 : ℝ) else 0
    IsProbDist lam ∧
      IsProbDist (rankingChoiceProb lam ({0, 1} : Finset (Fin 2))) ∧
      rankingChoiceProb lam ({0, 1} : Finset (Fin 2)) 0 <
        rankingChoiceProb lam ({0} : Finset (Fin 2)) 0 := by
  intro lam
  have hswap : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  have h1 : lam 1 = (1 / 3 : ℝ) := by simp [lam]
  have hs : lam (Equiv.swap (0 : Fin 2) 1) = (2 / 3 : ℝ) := by simp [lam, hswap]
  have hlam : IsProbDist lam := by
    rw [isProbDist_iff]
    refine ⟨fun σ ↦ ?_, ?_⟩
    · dsimp only [lam]
      split_ifs <;> norm_num
    · have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
          {1, Equiv.swap (0 : Fin 2) 1} := by
        decide
      rw [huniv, Finset.sum_pair hswap.symm, h1, hs]
      norm_num
  have hp01 : IsProbDist (rankingChoiceProb lam ({0, 1} : Finset (Fin 2))) :=
    isProbDist_rankingChoiceProb hlam ⟨0, by simp⟩
  have htop01 : topChoiceFinset ({0, 1} : Finset (Fin 2)) 0 = {1} := by decide
  have hlt : rankingChoiceProb lam ({0, 1} : Finset (Fin 2)) 0 <
      rankingChoiceProb lam ({0} : Finset (Fin 2)) 0 := by
    rw [rankingChoiceProb_def, htop01, Finset.sum_singleton, h1,
      rankingChoiceProb_singleton_self, hlam.sum_eq_one]
    norm_num
  exact ⟨hlam, hp01, hlt⟩

/-- Witness on `Fin 2` separating the consistent choice tuple `(0, 0)` from the inconsistent
tuple `(0, 1)` across identical past assortments `{0, 1}`. -/
theorem tupleRankings_fin2_witness :
    let past : Fin 2 → Finset (Fin 2) := fun _ ↦ {0, 1}
    (fun _ : Fin 2 ↦ (0 : Fin 2)) ∈ consistentChoiceTuples past ∧
      (fun m : Fin 2 ↦ m) ∉ consistentChoiceTuples past := by
  intro past
  refine ⟨?_, ?_⟩
  · rw [mem_consistentChoiceTuples]
    refine ⟨fun _ ↦ by simp [past], ⟨1, mem_tupleRankings.mpr fun _ ↦ ?_⟩⟩
    decide
  · rw [mem_consistentChoiceTuples]
    rintro ⟨_, σ, hσ⟩
    have h0 := mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ 0)
    have h1 := mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ 1)
    have h01 : σ 0 ≤ σ 1 := h0.2 1 (by simp [past])
    have h10 : σ 1 ≤ σ 0 := h1.2 0 (by simp [past])
    have heq : (0 : Fin 2) = 1 := σ.injective (le_antisymm h01 h10)
    exact absurd heq (by decide)

end Witnesses

end ProbabilityTheory
