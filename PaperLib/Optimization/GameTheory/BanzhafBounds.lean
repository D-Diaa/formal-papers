module

public import PaperLib.Optimization.GameTheory.WeightedVoting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Bounds on Critical Coalitions and Banzhaf Power Indices

This module establishes classical upper bounds on critical coalition weights, critical counts, and
absolute Banzhaf power indices for single-quota weighted voting games (`WeightedVotingGame`):

1. Upper bounds on the total weight of a coalition in which every member is critical, together with
   positivity of the quota whenever a coalition of size at least `2` is mutually critical.
2. Subcoalition and superset exclusion bounds for critical counts and absolute Banzhaf indices,
   together with two-sided exclusion and extremal-size functions `minWinningAvoidSize` and
   `maxLosingWithSize`.
3. General coalition-cardinality window binomial bounds, the Dubey–Shapley central-binomial
   relaxation, average Banzhaf power index bounds via the combinatorial identity
   `mul_choose_eq_card_mul_choose_sub`, and weight-extremum threshold specializations.
4. Sharpness and exact-equality witnesses on `majorityThreeGame` and the four-voter threshold game
   `thresholdFourGame`.

## Main declarations

- `GameTheory.WeightedVotingGame.card_sub_one_mul_coalitionWeight_lt`,
  `GameTheory.WeightedVotingGame.coalitionWeight_lt_card_mul_quota_div_of_forall_isCritical`,
  `GameTheory.WeightedVotingGame.quota_pos_of_forall_isCritical`,
  `GameTheory.WeightedVotingGame.not_forall_isCritical_of_quota_nonpos`: weight and quota bounds
  for mutually critical coalitions.
- `GameTheory.WeightedVotingGame.criticalCount_le_sub_pow_of_subset`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_one_sub_pow_of_subset`,
  `GameTheory.WeightedVotingGame.criticalCount_le_sub_pow_of_avoid`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_one_sub_pow_of_avoid`,
  `GameTheory.WeightedVotingGame.criticalCount_le_two_sided`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_two_pow_sub`,
  `GameTheory.WeightedVotingGame.minWinningAvoidSize`,
  `GameTheory.WeightedVotingGame.maxLosingWithSize`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_two_pow_sub_extrema`: subcoalition,
  superset, and two-sided extremal exclusion bounds.
- `GameTheory.WeightedVotingGame.criticalCount_le_sum_choose`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_sum_choose_div`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_dubeyShapley`,
  `GameTheory.WeightedVotingGame.totalCriticalCount_le_sum_mul_choose`,
  `GameTheory.WeightedVotingGame.sum_absBanzhafIndex_div_card_le`,
  `GameTheory.mul_choose_eq_card_mul_choose_sub`,
  `GameTheory.WeightedVotingGame.sum_absBanzhafIndex_div_card_le_sum_choose`: cardinality-window
  binomial bounds and average Banzhaf bounds.
- `GameTheory.WeightedVotingGame.criticalCount_le_sum_choose_of_weights_bounds`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_sum_choose_of_weights_bounds`,
  `GameTheory.WeightedVotingGame.totalCriticalCount_le_sum_mul_choose_of_weights_bounds`,
  `GameTheory.WeightedVotingGame.sum_absBanzhafIndex_div_card_le_of_weights_bounds`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_sum_choose_of_weights_sub_bounds`,
  `GameTheory.WeightedVotingGame.totalCriticalCount_le_sum_mul_choose_of_weights_sub_bounds`,
  `GameTheory.WeightedVotingGame.sum_absBanzhafIndex_div_card_le_of_weights_sub_bounds`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex_le_sum_choose_of_weights_le`: weight-extremum
  threshold specializations (both two-sided and lower-threshold-only).
- `GameTheory.thresholdFourGame`,
  `GameTheory.coalitionWeight_majorityThreeGame_pair_lt`,
  `GameTheory.absBanzhafIndex_majorityThreeGame_eq_extrema_bound`,
  `GameTheory.absBanzhafIndex_majorityThreeGame_eq_binomial_bound`,
  `GameTheory.absBanzhafIndex_thresholdFourGame_eq_binomial_bound`,
  `GameTheory.sum_absBanzhafIndex_thresholdFourGame_eq_binomial_bound`: exact-equality and
  sharpness witnesses.
-/

@[expose] public section

namespace GameTheory

section CombinatorialHelpers

private lemma card_filter_mem_powerset {ι : Type*} [DecidableEq ι] (S : Finset ι) {i : ι}
    (hi : i ∈ S) : (S.powerset.filter fun C ↦ i ∈ C).card = 2 ^ (S.card - 1) := by
  have himg : S.powerset.filter (fun C ↦ i ∈ C) = ((S.erase i).powerset).image (insert i) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hCS, hiC⟩
      refine ⟨C.erase i, fun j hj ↦ ?_, Finset.insert_erase hiC⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hCS (Finset.mem_erase.mp hj).2⟩
    · rintro ⟨D, hDS, rfl⟩
      refine ⟨Finset.insert_subset_iff.mpr ⟨hi, ?_⟩, Finset.mem_insert_self i D⟩
      exact hDS.trans (Finset.erase_subset i S)
  have hinj : Set.InjOn (insert i) ((S.erase i).powerset : Set (Finset ι)) := by
    intro D₁ hD₁ D₂ hD₂ hEq
    have hi₁ : i ∉ D₁ := fun hmem ↦
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_coe.mp hD₁)) hmem)).1 rfl
    have hi₂ : i ∉ D₂ := fun hmem ↦
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_coe.mp hD₂)) hmem)).1 rfl
    calc
      D₁ = (insert i D₁).erase i := (Finset.erase_insert hi₁).symm
      _ = (insert i D₂).erase i := congrArg (fun T ↦ T.erase i) hEq
      _ = D₂ := Finset.erase_insert hi₂
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_erase_of_mem hi]

private lemma card_filter_mem_superset {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {H : Finset ι} (hiH : i ∉ H) :
    ((Finset.univ.powerset.filter fun C : Finset ι ↦ i ∈ C).filter fun C ↦ H ⊆ C).card =
      2 ^ (Fintype.card ι - 1 - H.card) := by
  have himg :
      ((Finset.univ.powerset.filter fun C : Finset ι ↦ i ∈ C).filter fun C ↦ H ⊆ C) =
        ((Finset.univ \ insert i H).powerset).image (fun T ↦ T ∪ insert i H) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hiC, hHC⟩
      have hsub : insert i H ⊆ C := Finset.insert_subset_iff.mpr ⟨hiC, hHC⟩
      refine ⟨C \ insert i H, ?_, Finset.sdiff_union_of_subset hsub⟩
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
    · rintro ⟨T, _, rfl⟩
      exact ⟨Finset.mem_union_right T (Finset.mem_insert_self i H),
        (Finset.subset_insert i H).trans Finset.subset_union_right⟩
  have hinj : Set.InjOn (fun T ↦ T ∪ insert i H)
      ((Finset.univ \ insert i H).powerset : Set (Finset ι)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hdisj₁ : Disjoint T₁ (insert i H) := by
      rw [Finset.disjoint_left]
      intro j hj
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁)) hj)).2
    have hdisj₂ : Disjoint T₂ (insert i H) := by
      rw [Finset.disjoint_left]
      intro j hj
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂)) hj)).2
    calc
      T₁ = (T₁ ∪ insert i H) \ insert i H := (Finset.union_sdiff_cancel_right hdisj₁).symm
      _ = (T₂ ∪ insert i H) \ insert i H := congrArg (fun S ↦ S \ insert i H) hEq
      _ = T₂ := Finset.union_sdiff_cancel_right hdisj₂
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_powerset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_insert_of_notMem hiH, Nat.sub_sub, add_comm]

private lemma mul_choose_eq_mul_choose_sub {n j : ℕ} (hj : 1 ≤ j) :
    j * n.choose j = n * (n - 1).choose (j - 1) := by
  rcases n with _ | n
  · rcases j with _ | j
    · omega
    · simp
  · rcases j with _ | j
    · omega
    · simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n j).symm

private lemma nat_cast_card_Icc_eq_max (a b : ℕ) :
    ((Finset.Icc a b).card : ℝ) = max ((b : ℝ) - (a : ℝ) + 1) 0 := by
  rw [Nat.card_Icc]
  by_cases hab : a ≤ b + 1
  · have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
      rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcast, max_eq_left]
    have : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hab
    linarith
  · have hzero : b + 1 - a = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
    rw [hzero, Nat.cast_zero, max_eq_right]
    have : (b : ℝ) + 1 < (a : ℝ) := by exact_mod_cast lt_of_not_ge hab
    linarith

private lemma map_symm_map {ι κ : Type*} (e : ι ≃ κ) (D : Finset κ) :
    (D.map e.symm.toEmbedding).map e.toEmbedding = D := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
    fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

end CombinatorialHelpers

namespace WeightedVotingGame

section CriticalWeightBound

variable {ι : Type*}

/-- Product-form weight upper bound for a nonempty coalition `C` in which every member is
critical: `((C.card : ℝ) - 1) * G.coalitionWeight C < (C.card : ℝ) * G.quota`. -/
theorem card_sub_one_mul_coalitionWeight_lt (G : WeightedVotingGame ι) {C : Finset ι}
    (hC : C.Nonempty) (hcrit : ∀ i ∈ C, G.IsCritical i C) :
    ((C.card : ℝ) - 1) * G.coalitionWeight C < (C.card : ℝ) * G.quota := by
  have hlt : ∀ i ∈ C, G.coalitionWeight C < G.quota + G.weights i := by
    intro i hi
    linarith [(hcrit i hi).sub_lt_quota]
  have hsum : ∑ _i ∈ C, G.coalitionWeight C < ∑ i ∈ C, (G.quota + G.weights i) :=
    Finset.sum_lt_sum_of_nonempty hC hlt
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← coalitionWeight_def] at hsum
  linarith

/-- Weight upper bound for a coalition `C` of size at least `2` in which every member is critical:
`G.coalitionWeight C < (C.card : ℝ) * G.quota / ((C.card : ℝ) - 1)`. -/
theorem coalitionWeight_lt_card_mul_quota_div_of_forall_isCritical (G : WeightedVotingGame ι)
    {C : Finset ι} (hC : 2 ≤ C.card) (hcrit : ∀ i ∈ C, G.IsCritical i C) :
    G.coalitionWeight C < (C.card : ℝ) * G.quota / ((C.card : ℝ) - 1) := by
  have hpos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC
    linarith
  exact (lt_div_iff₀' hpos).mpr
    (G.card_sub_one_mul_coalitionWeight_lt (Finset.card_pos.mp (by omega)) hcrit)

/-- Any game admitting a mutually critical coalition of cardinality at least `2` must have
strictly positive quota. -/
theorem quota_pos_of_forall_isCritical (G : WeightedVotingGame ι) {C : Finset ι} (hC : 2 ≤ C.card)
    (hcrit : ∀ i ∈ C, G.IsCritical i C) : 0 < G.quota := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hwin : G.quota ≤ G.coalitionWeight C := by
    simpa only [isWinning_iff] using (hcrit i hi).isWinning
  have hdiv := G.coalitionWeight_lt_card_mul_quota_div_of_forall_isCritical hC hcrit
  have hpos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC
    linarith
  have hlt : G.quota * ((C.card : ℝ) - 1) < (C.card : ℝ) * G.quota :=
    (lt_div_iff₀ hpos).mp (hwin.trans_lt hdiv)
  linarith

/-- When `G.quota ≤ 0`, no coalition of cardinality at least `2` can have every member critical. -/
theorem not_forall_isCritical_of_quota_nonpos (G : WeightedVotingGame ι) (hq : G.quota ≤ 0)
    {C : Finset ι} (hC : 2 ≤ C.card) : ¬ ∀ i ∈ C, G.IsCritical i C :=
  fun hcrit ↦ absurd (G.quota_pos_of_forall_isCritical hC hcrit) (not_lt_of_ge hq)

end CriticalWeightBound

section ExtremaBounds

private lemma criticalCoalitions_subset_filter_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedVotingGame ι) (i : ι) :
    G.criticalCoalitions i ⊆ (Finset.univ : Finset ι).powerset.filter fun C ↦ i ∈ C := by
  intro C hC
  rw [mem_criticalCoalitions] at hC
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), hC.mem⟩

private lemma disjoint_criticalCoalitions_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedVotingGame ι) {i : ι} {B : Finset ι}
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota) :
    Disjoint (G.criticalCoalitions i) (B.powerset.filter fun C ↦ i ∈ C) := by
  rw [Finset.disjoint_left]
  intro C hC hCF₁
  rw [mem_criticalCoalitions] at hC
  rw [Finset.mem_filter, Finset.mem_powerset] at hCF₁
  have hwin : G.quota ≤ G.coalitionWeight C := by
    simpa only [isWinning_iff] using hC.isWinning
  exact absurd (hB C hCF₁.1 hCF₁.2) (not_lt_of_ge hwin)

private lemma disjoint_criticalCoalitions_avoid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedVotingGame ι) {i : ι} {H : Finset ι} (hiH : i ∉ H)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S) :
    Disjoint (G.criticalCoalitions i)
      (((Finset.univ : Finset ι).powerset.filter fun C ↦ i ∈ C).filter fun C ↦ H ⊆ C) := by
  rw [Finset.disjoint_left]
  intro C hC hCF₂
  rw [mem_criticalCoalitions, isCritical_iff_erase] at hC
  rw [Finset.mem_filter] at hCF₂
  have hHsub : H ⊆ C.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hji ↦ hiH (hji ▸ hj), hCF₂.2 hj⟩
  exact hC.2.2 (hH (C.erase i) hHsub (Finset.notMem_erase i C))

private lemma card_criticalCoalitions_add_subset_le {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B : Finset ι} (hiB : i ∈ B)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota) :
    G.criticalCount i + 2 ^ (B.card - 1) ≤ 2 ^ (Fintype.card ι - 1) := by
  classical
  let F := (Finset.univ : Finset ι).powerset.filter fun C ↦ i ∈ C
  let F₁ := B.powerset.filter fun C ↦ i ∈ C
  have hF_card : F.card = 2 ^ (Fintype.card ι - 1) := by
    simpa only [F, Finset.card_univ] using card_filter_mem_powerset Finset.univ (Finset.mem_univ i)
  have hF₁_card : F₁.card = 2 ^ (B.card - 1) := card_filter_mem_powerset B hiB
  have hF₁_sub : F₁ ⊆ F := fun C hC ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), (Finset.mem_filter.mp hC).2⟩
  have hle : (G.criticalCoalitions i).card + F₁.card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_criticalCoalitions_subset G hB)]
    exact Finset.card_le_card
      (Finset.union_subset (criticalCoalitions_subset_filter_mem G i) hF₁_sub)
  rw [← criticalCount_def, hF₁_card, hF_card] at hle
  exact hle

private lemma card_criticalCoalitions_add_avoid_le {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {H : Finset ι} (hiH : i ∉ H)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S) :
    G.criticalCount i + 2 ^ (Fintype.card ι - 1 - H.card) ≤ 2 ^ (Fintype.card ι - 1) := by
  classical
  let F := (Finset.univ : Finset ι).powerset.filter fun C ↦ i ∈ C
  let F₂ := F.filter fun C ↦ H ⊆ C
  have hF_card : F.card = 2 ^ (Fintype.card ι - 1) := by
    simpa only [F, Finset.card_univ] using card_filter_mem_powerset Finset.univ (Finset.mem_univ i)
  have hF₂_card : F₂.card = 2 ^ (Fintype.card ι - 1 - H.card) :=
    card_filter_mem_superset i hiH
  have hle : (G.criticalCoalitions i).card + F₂.card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_criticalCoalitions_avoid G hiH hH)]
    exact Finset.card_le_card
      (Finset.union_subset (criticalCoalitions_subset_filter_mem G i) (Finset.filter_subset _ F))
  rw [← criticalCount_def, hF₂_card, hF_card] at hle
  exact hle

private lemma card_criticalCoalitions_add_two_sided_le {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B H : Finset ι} (hiB : i ∈ B) (hiH : i ∉ H)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S)
    (hdisj : ∀ C ⊆ B, i ∈ C → ¬ H ⊆ C) :
    G.criticalCount i + (2 ^ (B.card - 1) + 2 ^ (Fintype.card ι - 1 - H.card)) ≤
      2 ^ (Fintype.card ι - 1) := by
  classical
  let F := (Finset.univ : Finset ι).powerset.filter fun C ↦ i ∈ C
  let F₁ := B.powerset.filter fun C ↦ i ∈ C
  let F₂ := F.filter fun C ↦ H ⊆ C
  have hF_card : F.card = 2 ^ (Fintype.card ι - 1) := by
    simpa only [F, Finset.card_univ] using card_filter_mem_powerset Finset.univ (Finset.mem_univ i)
  have hF₁_card : F₁.card = 2 ^ (B.card - 1) := card_filter_mem_powerset B hiB
  have hF₂_card : F₂.card = 2 ^ (Fintype.card ι - 1 - H.card) :=
    card_filter_mem_superset i hiH
  have hF₁_sub : F₁ ⊆ F := fun C hC ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), (Finset.mem_filter.mp hC).2⟩
  have hdisj₁₂ : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    rw [Finset.mem_filter, Finset.mem_powerset] at hC₁
    rw [Finset.mem_filter] at hC₂
    exact hdisj C hC₁.1 hC₁.2 hC₂.2
  have hdisjC : Disjoint (G.criticalCoalitions i) (F₁ ∪ F₂) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_criticalCoalitions_subset G hB, disjoint_criticalCoalitions_avoid G hiH hH⟩
  have hle : (G.criticalCoalitions i).card + (F₁.card + F₂.card) ≤ F.card := by
    rw [← Finset.card_union_of_disjoint hdisj₁₂, ← Finset.card_union_of_disjoint hdisjC]
    exact Finset.card_le_card (Finset.union_subset (criticalCoalitions_subset_filter_mem G i)
      (Finset.union_subset hF₁_sub (Finset.filter_subset _ F)))
  rw [← criticalCount_def, hF₁_card, hF₂_card, hF_card] at hle
  exact hle

/-- Subcoalition exclusion bound on `WeightedVotingGame.criticalCount`: if `i ∈ B` and every
subcoalition `C ⊆ B` containing `i` has weight strictly below `G.quota`, then
`G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) - 2 ^ (B.card - 1)`. -/
theorem criticalCount_le_sub_pow_of_subset {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    {i : ι} {B : Finset ι} (hiB : i ∈ B)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota) :
    G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) - 2 ^ (B.card - 1) := by
  classical
  exact Nat.le_sub_of_add_le (card_criticalCoalitions_add_subset_le G hiB hB)

/-- Specialization of `criticalCount_le_sub_pow_of_subset` when weights in `B` are nonnegative
and `G.coalitionWeight B < G.quota`. -/
theorem criticalCount_le_sub_pow_of_subset_nonneg {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B : Finset ι} (hiB : i ∈ B)
    (hw : ∀ j ∈ B, 0 ≤ G.weights j) (hB : G.coalitionWeight B < G.quota) :
    G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) - 2 ^ (B.card - 1) :=
  G.criticalCount_le_sub_pow_of_subset hiB fun _ hCB _ ↦
    (G.coalitionWeight_mono hCB hw).trans_lt hB

/-- Subcoalition exclusion bound on `WeightedVotingGame.absBanzhafIndex`:
`G.absBanzhafIndex i ≤ 1 - (2 : ℝ) ^ ((B.card : ℤ) - (Fintype.card ι : ℤ))`. -/
theorem absBanzhafIndex_le_one_sub_pow_of_subset {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B : Finset ι} (hiB : i ∈ B)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota) :
    G.absBanzhafIndex i ≤ 1 - (2 : ℝ) ^ ((B.card : ℤ) - (Fintype.card ι : ℤ)) := by
  classical
  have hleR :
      (G.criticalCount i : ℝ) + (2 : ℝ) ^ (B.card - 1) ≤ (2 : ℝ) ^ (Fintype.card ι - 1) := by
    exact_mod_cast card_criticalCoalitions_add_subset_le G hiB hB
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - 1) := by positivity
  have hdiv : G.absBanzhafIndex i ≤
      1 - (2 : ℝ) ^ (B.card - 1) / (2 : ℝ) ^ (Fintype.card ι - 1) := by
    rw [absBanzhafIndex_def, sub_eq_add_neg, le_add_neg_iff_add_le, ← add_div,
      div_le_one hpow]
    linarith
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨i, hiB⟩
  have hNpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hexp :
      (2 : ℝ) ^ (B.card - 1) / (2 : ℝ) ^ (Fintype.card ι - 1) =
        (2 : ℝ) ^ ((B.card : ℤ) - (Fintype.card ι : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (B.card - 1), ← zpow_natCast (2 : ℝ) (Fintype.card ι - 1),
      ← zpow_sub₀ (two_ne_zero)]
    congr 1
    omega
  rwa [hexp] at hdiv

/-- Specialization of `absBanzhafIndex_le_one_sub_pow_of_subset` when weights in `B` are
nonnegative and `G.coalitionWeight B < G.quota`. -/
theorem absBanzhafIndex_le_one_sub_pow_of_subset_nonneg {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B : Finset ι} (hiB : i ∈ B)
    (hw : ∀ j ∈ B, 0 ≤ G.weights j) (hB : G.coalitionWeight B < G.quota) :
    G.absBanzhafIndex i ≤ 1 - (2 : ℝ) ^ ((B.card : ℤ) - (Fintype.card ι : ℤ)) :=
  G.absBanzhafIndex_le_one_sub_pow_of_subset hiB fun _ hCB _ ↦
    (G.coalitionWeight_mono hCB hw).trans_lt hB

/-- Superset exclusion bound on `WeightedVotingGame.criticalCount`: if `i ∉ H` and every
coalition `S` with `H ⊆ S` and `i ∉ S` is winning, then
`G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) - 2 ^ (Fintype.card ι - 1 - H.card)`. -/
theorem criticalCount_le_sub_pow_of_avoid {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    {i : ι} {H : Finset ι} (hiH : i ∉ H)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S) :
    G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) - 2 ^ (Fintype.card ι - 1 - H.card) := by
  classical
  exact Nat.le_sub_of_add_le (card_criticalCoalitions_add_avoid_le G hiH hH)

/-- Specialization of `criticalCount_le_sub_pow_of_avoid` when weights off `i` are nonnegative
and `H` is winning. -/
theorem criticalCount_le_sub_pow_of_avoid_nonneg {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {H : Finset ι} (hiH : i ∉ H)
    (hw : ∀ j : ι, j ≠ i → 0 ≤ G.weights j) (hH : G.IsWinning H) :
    G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) - 2 ^ (Fintype.card ι - 1 - H.card) :=
  G.criticalCount_le_sub_pow_of_avoid hiH fun _ hHS hiS ↦
    hH.mono hHS fun j _ ↦ hw j fun hji ↦ hiS (hji ▸ ‹j ∈ _›)

/-- Superset exclusion bound on `WeightedVotingGame.absBanzhafIndex`:
`G.absBanzhafIndex i ≤ 1 - (2 : ℝ) ^ (-(H.card : ℤ))`. -/
theorem absBanzhafIndex_le_one_sub_pow_of_avoid {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {H : Finset ι} (hiH : i ∉ H)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S) :
    G.absBanzhafIndex i ≤ 1 - (2 : ℝ) ^ (-(H.card : ℤ)) := by
  classical
  have hleR :
      (G.criticalCount i : ℝ) + (2 : ℝ) ^ (Fintype.card ι - 1 - H.card) ≤
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
    exact_mod_cast card_criticalCoalitions_add_avoid_le G hiH hH
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - 1) := by positivity
  have hdiv : G.absBanzhafIndex i ≤
      1 - (2 : ℝ) ^ (Fintype.card ι - 1 - H.card) / (2 : ℝ) ^ (Fintype.card ι - 1) := by
    rw [absBanzhafIndex_def, sub_eq_add_neg, le_add_neg_iff_add_le, ← add_div,
      div_le_one hpow]
    linarith
  have hHle : H.card + 1 ≤ Fintype.card ι := by
    simpa only [Finset.card_insert_of_notMem hiH] using Finset.card_le_univ (insert i H)
  have hexp :
      (2 : ℝ) ^ (Fintype.card ι - 1 - H.card) / (2 : ℝ) ^ (Fintype.card ι - 1) =
        (2 : ℝ) ^ (-(H.card : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (Fintype.card ι - 1 - H.card),
      ← zpow_natCast (2 : ℝ) (Fintype.card ι - 1), ← zpow_sub₀ (two_ne_zero)]
    congr 1
    omega
  rwa [hexp] at hdiv

/-- Specialization of `absBanzhafIndex_le_one_sub_pow_of_avoid` when weights off `i` are
nonnegative and `H` is winning. -/
theorem absBanzhafIndex_le_one_sub_pow_of_avoid_nonneg {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {H : Finset ι} (hiH : i ∉ H)
    (hw : ∀ j : ι, j ≠ i → 0 ≤ G.weights j) (hH : G.IsWinning H) :
    G.absBanzhafIndex i ≤ 1 - (2 : ℝ) ^ (-(H.card : ℤ)) :=
  G.absBanzhafIndex_le_one_sub_pow_of_avoid hiH fun _ hHS hiS ↦
    hH.mono hHS fun j hjS ↦ hw j fun hji ↦ hiS (hji ▸ hjS)

/-- Two-sided exclusion bound on `WeightedVotingGame.criticalCount` under explicit disjointness
of the excluded families (`∀ C ⊆ B, i ∈ C → ¬ H ⊆ C`). -/
theorem criticalCount_le_two_sided_of_disjoint {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B H : Finset ι} (hiB : i ∈ B) (hiH : i ∉ H)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S)
    (hdisj : ∀ C ⊆ B, i ∈ C → ¬ H ⊆ C) :
    G.criticalCount i ≤
      2 ^ (Fintype.card ι - 1) - 2 ^ (B.card - 1) - 2 ^ (Fintype.card ι - 1 - H.card) := by
  classical
  rw [Nat.sub_sub]
  exact Nat.le_sub_of_add_le (card_criticalCoalitions_add_two_sided_le G hiB hiH hB hH hdisj)

/-- Two-sided exclusion bound on `WeightedVotingGame.criticalCount` when `0 ≤ G.weights i`. -/
theorem criticalCount_le_two_sided {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι) {i : ι}
    {B H : Finset ι} (hiB : i ∈ B) (hiH : i ∉ H)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S) (hwi : 0 ≤ G.weights i) :
    G.criticalCount i ≤
      2 ^ (Fintype.card ι - 1) - 2 ^ (B.card - 1) - 2 ^ (Fintype.card ι - 1 - H.card) := by
  classical
  refine G.criticalCount_le_two_sided_of_disjoint hiB hiH hB hH fun C hCB hiC hHC ↦ ?_
  have hHsub : H ⊆ C.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hji ↦ hiH (hji ▸ hj), hHC hj⟩
  have hwin : G.quota ≤ G.coalitionWeight (C.erase i) := by
    simpa only [isWinning_iff] using hH (C.erase i) hHsub (Finset.notMem_erase i C)
  rw [G.coalitionWeight_erase hiC] at hwin
  linarith [hB C hCB hiC]

/-- Two-sided exclusion bound on `WeightedVotingGame.absBanzhafIndex` under explicit
disjointness of the excluded families. -/
theorem absBanzhafIndex_le_two_pow_sub_of_disjoint {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} {B H : Finset ι} (hiB : i ∈ B) (hiH : i ∉ H)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S)
    (hdisj : ∀ C ⊆ B, i ∈ C → ¬ H ⊆ C) :
    G.absBanzhafIndex i ≤
      ((2 : ℝ) ^ Fintype.card ι - (2 : ℝ) ^ B.card - (2 : ℝ) ^ (Fintype.card ι - H.card)) /
        (2 : ℝ) ^ Fintype.card ι := by
  classical
  have hleR :
      (G.criticalCount i : ℝ) +
          ((2 : ℝ) ^ (B.card - 1) + (2 : ℝ) ^ (Fintype.card ι - 1 - H.card)) ≤
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
    exact_mod_cast card_criticalCoalitions_add_two_sided_le G hiB hiH hB hH hdisj
  have hNpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨i, hiB⟩
  have hHle : H.card + 1 ≤ Fintype.card ι := by
    simpa only [Finset.card_insert_of_notMem hiH] using Finset.card_le_univ (insert i H)
  have h2N : (2 : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1) = (2 : ℝ) ^ Fintype.card ι := by
    rw [← pow_succ', Nat.sub_add_cancel hNpos]
  have h2B : (2 : ℝ) * (2 : ℝ) ^ (B.card - 1) = (2 : ℝ) ^ B.card := by
    rw [← pow_succ', Nat.sub_add_cancel hBpos]
  have h2H :
      (2 : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1 - H.card) = (2 : ℝ) ^ (Fintype.card ι - H.card) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [absBanzhafIndex_def]
  have hmul :
      2 * (G.criticalCount i : ℝ) ≤
        (2 : ℝ) ^ Fintype.card ι - (2 : ℝ) ^ B.card - (2 : ℝ) ^ (Fintype.card ι - H.card) := by
    linarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  calc
    (G.criticalCount i : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1)
        = (2 * (G.criticalCount i : ℝ)) / ((2 : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) := by
            rw [mul_div_mul_left _ _ two_ne_zero]
    _ = (2 * (G.criticalCount i : ℝ)) / (2 : ℝ) ^ Fintype.card ι := by rw [h2N]
    _ ≤ ((2 : ℝ) ^ Fintype.card ι - (2 : ℝ) ^ B.card - (2 : ℝ) ^ (Fintype.card ι - H.card)) /
          (2 : ℝ) ^ Fintype.card ι := div_le_div_of_nonneg_right hmul hpow.le

/-- Two-sided exclusion bound on `WeightedVotingGame.absBanzhafIndex` when `0 ≤ G.weights i`:
`G.absBanzhafIndex i ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ B.card - (2 : ℝ) ^ (n - H.card)) / (2 : ℝ) ^ n`. -/
theorem absBanzhafIndex_le_two_pow_sub {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    {i : ι} {B H : Finset ι} (hiB : i ∈ B) (hiH : i ∉ H)
    (hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota)
    (hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S) (hwi : 0 ≤ G.weights i) :
    G.absBanzhafIndex i ≤
      ((2 : ℝ) ^ Fintype.card ι - (2 : ℝ) ^ B.card - (2 : ℝ) ^ (Fintype.card ι - H.card)) /
        (2 : ℝ) ^ Fintype.card ι := by
  classical
  refine G.absBanzhafIndex_le_two_pow_sub_of_disjoint hiB hiH hB hH fun C hCB hiC hHC ↦ ?_
  have hHsub : H ⊆ C.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hji ↦ hiH (hji ▸ hj), hHC hj⟩
  have hwin : G.quota ≤ G.coalitionWeight (C.erase i) := by
    simpa only [isWinning_iff] using hH (C.erase i) hHsub (Finset.notMem_erase i C)
  rw [G.coalitionWeight_erase hiC] at hwin
  linarith [hB C hCB hiC]

/-- Minimum cardinality $h(i)$ of a winning coalition in `G` avoiding player `i` (totalized to
`0` by `Nat.sInf_empty` when no winning coalition avoids `i`). -/
noncomputable def minWinningAvoidSize {ι : Type*} (G : WeightedVotingGame ι) (i : ι) : ℕ :=
  sInf {k : ℕ | ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H ∧ H.card = k}

theorem minWinningAvoidSize_def {ι : Type*} (G : WeightedVotingGame ι) (i : ι) :
    G.minWinningAvoidSize i =
      sInf {k : ℕ | ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H ∧ H.card = k} := rfl

/-- Every winning coalition avoiding `i` has cardinality at least `G.minWinningAvoidSize i`. -/
theorem minWinningAvoidSize_le {ι : Type*} (G : WeightedVotingGame ι) {i : ι} {H : Finset ι}
    (hiH : i ∉ H) (hH : G.IsWinning H) : G.minWinningAvoidSize i ≤ H.card := by
  rw [minWinningAvoidSize_def]
  exact Nat.sInf_le ⟨H, hiH, hH, rfl⟩

/-- Whenever some winning coalition avoids `i`, there exists a winning coalition avoiding `i` of
cardinality `G.minWinningAvoidSize i`. -/
theorem exists_avoid_isWinning_card_eq_minWinningAvoidSize {ι : Type*}
    (G : WeightedVotingGame ι) {i : ι} (hwin : ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H) :
    ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H ∧ H.card = G.minWinningAvoidSize i := by
  obtain ⟨H, hiH, hH⟩ := hwin
  have hne : {k : ℕ | ∃ H' : Finset ι, i ∉ H' ∧ G.IsWinning H' ∧ H'.card = k}.Nonempty :=
    ⟨H.card, H, hiH, hH, rfl⟩
  rw [minWinningAvoidSize_def]
  exact Nat.sInf_mem hne

/-- If a winning coalition avoids `i`, then `G.minWinningAvoidSize i ≤ Fintype.card ι - 1`. -/
theorem minWinningAvoidSize_le_card_sub_one {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    {i : ι} (hwin : ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H) :
    G.minWinningAvoidSize i ≤ Fintype.card ι - 1 := by
  classical
  obtain ⟨H, hiH, hH⟩ := hwin
  have hHle : H.card ≤ Fintype.card ι - 1 := by
    have hle : H.card + 1 ≤ Fintype.card ι := by
      simpa only [Finset.card_insert_of_notMem hiH] using Finset.card_le_univ (insert i H)
    omega
  exact (G.minWinningAvoidSize_le hiH hH).trans hHle

/-- When `0 < G.quota` and a winning coalition avoids `i`, `1 ≤ G.minWinningAvoidSize i`. -/
theorem one_le_minWinningAvoidSize {ι : Type*} (G : WeightedVotingGame ι) {i : ι}
    (hq : 0 < G.quota) (hwin : ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H) :
    1 ≤ G.minWinningAvoidSize i := by
  obtain ⟨H, _, hH, hcard⟩ := G.exists_avoid_isWinning_card_eq_minWinningAvoidSize hwin
  rw [← hcard]
  exact Finset.card_pos.mpr (hH.nonempty_of_quota_pos hq)

/-- When `G.quota ≤ 0`, `∅` is winning and avoids `i`, so `G.minWinningAvoidSize i = 0`. -/
theorem minWinningAvoidSize_eq_zero_of_quota_nonpos {ι : Type*} (G : WeightedVotingGame ι)
    (hq : G.quota ≤ 0) (i : ι) : G.minWinningAvoidSize i = 0 := by
  have hwin : G.IsWinning ∅ := by simpa only [isWinning_iff, coalitionWeight_empty] using hq
  have hle : G.minWinningAvoidSize i ≤ (∅ : Finset ι).card :=
    G.minWinningAvoidSize_le (Finset.notMem_empty i) hwin
  rw [Finset.card_empty] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Guarded default: if no winning coalition avoids `i`, `G.minWinningAvoidSize i = 0`. -/
theorem minWinningAvoidSize_eq_zero_of_not_exists {ι : Type*} (G : WeightedVotingGame ι)
    {i : ι} (hnone : ¬ ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H) :
    G.minWinningAvoidSize i = 0 := by
  rw [minWinningAvoidSize_def]
  have hempty : {k : ℕ | ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H ∧ H.card = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro H hiH hH _
    exact hnone ⟨H, hiH, hH⟩
  rw [hempty, Nat.sInf_empty]

/-- Reindexing invariance of `WeightedVotingGame.minWinningAvoidSize`. -/
@[simp, grind =] theorem minWinningAvoidSize_reindex {ι κ : Type*} (G : WeightedVotingGame ι)
    (e : ι ≃ κ) (i : ι) :
    (G.reindex e).minWinningAvoidSize (e i) = G.minWinningAvoidSize i := by
  simp only [minWinningAvoidSize_def]
  congr 1
  ext k
  constructor
  · rintro ⟨H, hei, hH, rfl⟩
    refine ⟨H.map e.symm.toEmbedding, ?_, ?_, Finset.card_map _⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq, exists_eq_right]
      exact hei
    · rwa [← isWinning_reindex_map_iff (G := G) (e := e), map_symm_map e H]
  · rintro ⟨H, hi, hH, rfl⟩
    refine ⟨H.map e.toEmbedding, ?_, isWinning_reindex_map_iff.mpr hH, Finset.card_map _⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq, exists_eq_right]
    exact hi

/-- Maximum cardinality $t(i)$ of a losing coalition in `G` containing player `i` (totalized to
`0` by `csSup_empty` when every coalition containing `i` is winning). -/
noncomputable def maxLosingWithSize {ι : Type*} (G : WeightedVotingGame ι) (i : ι) : ℕ :=
  sSup {k : ℕ | ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B ∧ B.card = k}

theorem maxLosingWithSize_def {ι : Type*} (G : WeightedVotingGame ι) (i : ι) :
    G.maxLosingWithSize i =
      sSup {k : ℕ | ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B ∧ B.card = k} := rfl

private lemma bddAbove_losingWithSize {ι : Type*} [Finite ι] (G : WeightedVotingGame ι)
    (i : ι) :
    BddAbove {k : ℕ | ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B ∧ B.card = k} := by
  let _ := Fintype.ofFinite ι
  exact ⟨Fintype.card ι, by rintro k ⟨B, _, _, rfl⟩; exact Finset.card_le_univ B⟩

/-- Every losing coalition containing `i` has cardinality at most `G.maxLosingWithSize i`. -/
theorem le_maxLosingWithSize {ι : Type*} [Finite ι] (G : WeightedVotingGame ι) {i : ι}
    {B : Finset ι} (hiB : i ∈ B) (hB : ¬ G.IsWinning B) :
    B.card ≤ G.maxLosingWithSize i := by
  rw [maxLosingWithSize_def]
  exact le_csSup (bddAbove_losingWithSize G i) ⟨B, hiB, hB, rfl⟩

/-- Whenever some losing coalition contains `i`, there exists a losing coalition containing `i` of
cardinality `G.maxLosingWithSize i`. -/
theorem exists_mem_not_isWinning_card_eq_maxLosingWithSize {ι : Type*} [Finite ι]
    (G : WeightedVotingGame ι) {i : ι} (hlose : ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B) :
    ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B ∧ B.card = G.maxLosingWithSize i := by
  obtain ⟨B, hiB, hB⟩ := hlose
  have hne : {k : ℕ | ∃ B' : Finset ι, i ∈ B' ∧ ¬ G.IsWinning B' ∧ B'.card = k}.Nonempty :=
    ⟨B.card, B, hiB, hB, rfl⟩
  rw [maxLosingWithSize_def]
  exact Nat.sSup_mem hne (bddAbove_losingWithSize G i)

/-- When `G.weights i < G.quota`, `{i}` is losing, so `1 ≤ G.maxLosingWithSize i`. -/
theorem one_le_maxLosingWithSize {ι : Type*} [Finite ι] (G : WeightedVotingGame ι) {i : ι}
    (hwi : G.weights i < G.quota) : 1 ≤ G.maxLosingWithSize i := by
  have hnot : ¬ G.IsWinning ({i} : Finset ι) := by
    simp only [isWinning_iff, coalitionWeight_singleton, not_le]
    exact hwi
  simpa only [Finset.card_singleton] using G.le_maxLosingWithSize (Finset.mem_singleton_self i) hnot

/-- `G.maxLosingWithSize i` never exceeds `Fintype.card ι`. -/
theorem maxLosingWithSize_le_card {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι) (i : ι) :
    G.maxLosingWithSize i ≤ Fintype.card ι := by
  rw [maxLosingWithSize_def]
  exact csSup_le' (by rintro k ⟨B, _, _, rfl⟩; exact Finset.card_le_univ B)

/-- Guarded default: if no losing coalition contains `i`, `G.maxLosingWithSize i = 0`. -/
theorem maxLosingWithSize_eq_zero_of_not_exists {ι : Type*}
    (G : WeightedVotingGame ι) {i : ι} (hnone : ¬ ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B) :
    G.maxLosingWithSize i = 0 := by
  rw [maxLosingWithSize_def]
  have hempty : {k : ℕ | ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B ∧ B.card = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro B hiB hB _
    exact hnone ⟨B, hiB, hB⟩
  rw [hempty]
  simp

/-- Reindexing invariance of `WeightedVotingGame.maxLosingWithSize`. -/
@[simp, grind =] theorem maxLosingWithSize_reindex {ι κ : Type*}
    (G : WeightedVotingGame ι) (e : ι ≃ κ) (i : ι) :
    (G.reindex e).maxLosingWithSize (e i) = G.maxLosingWithSize i := by
  simp only [maxLosingWithSize_def]
  congr 1
  ext k
  constructor
  · rintro ⟨B, hei, hB, rfl⟩
    refine ⟨B.map e.symm.toEmbedding, ?_, ?_, Finset.card_map _⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq, exists_eq_right]
      exact hei
    · rwa [← isWinning_reindex_map_iff (G := G) (e := e), map_symm_map e B]
  · rintro ⟨B, hi, hB, rfl⟩
    refine ⟨B.map e.toEmbedding, ?_, ?_, Finset.card_map _⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq, exists_eq_right]
      exact hi
    · rwa [isWinning_reindex_map_iff]

/-- Extremal-size two-sided bound on `WeightedVotingGame.absBanzhafIndex` assuming a winning
coalition avoids `i` and `{i}` is losing (`G.weights i < G.quota`):
`G.absBanzhafIndex i ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ t - (2 : ℝ) ^ (n - h)) / (2 : ℝ) ^ n`
where `t = G.maxLosingWithSize i` and `h = G.minWinningAvoidSize i`. -/
theorem absBanzhafIndex_le_two_pow_sub_extrema_of_exists {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {i : ι} (hw : ∀ j : ι, 0 ≤ G.weights j)
    (hwi : G.weights i < G.quota) (hwin : ∃ H : Finset ι, i ∉ H ∧ G.IsWinning H) :
    G.absBanzhafIndex i ≤
      ((2 : ℝ) ^ Fintype.card ι - (2 : ℝ) ^ G.maxLosingWithSize i -
        (2 : ℝ) ^ (Fintype.card ι - G.minWinningAvoidSize i)) /
        (2 : ℝ) ^ Fintype.card ι := by
  have hlose : ∃ B : Finset ι, i ∈ B ∧ ¬ G.IsWinning B := by
    refine ⟨{i}, Finset.mem_singleton_self i, ?_⟩
    simp only [isWinning_iff, coalitionWeight_singleton, not_le]
    exact hwi
  obtain ⟨B, hiB, hBnot, hBcard⟩ := G.exists_mem_not_isWinning_card_eq_maxLosingWithSize hlose
  obtain ⟨H, hiH, hHwin, hHcard⟩ := G.exists_avoid_isWinning_card_eq_minWinningAvoidSize hwin
  have hB : ∀ C ⊆ B, i ∈ C → G.coalitionWeight C < G.quota := by
    intro C hCB _
    rw [isWinning_iff, not_le] at hBnot
    exact (G.coalitionWeight_mono hCB fun j _ ↦ hw j).trans_lt hBnot
  have hH : ∀ S : Finset ι, H ⊆ S → i ∉ S → G.IsWinning S :=
    fun S hHS _ ↦ hHwin.mono hHS fun j _ ↦ hw j
  have hbound := G.absBanzhafIndex_le_two_pow_sub hiB hiH hB hH (hw i)
  rwa [hBcard, hHcard] at hbound

/-- Extremal-size two-sided bound on `WeightedVotingGame.absBanzhafIndex` using the sum of
weights avoiding `i`: if all weights are nonnegative, `G.weights i < G.quota`, and
`G.quota ≤ ∑ j ∈ Finset.univ.erase i, G.weights j`, then
`G.absBanzhafIndex i ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ t - (2 : ℝ) ^ (n - h)) / (2 : ℝ) ^ n`
where `t = G.maxLosingWithSize i` and `h = G.minWinningAvoidSize i`. -/
theorem absBanzhafIndex_le_two_pow_sub_extrema {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedVotingGame ι) {i : ι} (hw : ∀ j : ι, 0 ≤ G.weights j)
    (hwi : G.weights i < G.quota)
    (hq : G.quota ≤ ∑ j ∈ Finset.univ.erase i, G.weights j) :
    G.absBanzhafIndex i ≤
      ((2 : ℝ) ^ Fintype.card ι - (2 : ℝ) ^ G.maxLosingWithSize i -
        (2 : ℝ) ^ (Fintype.card ι - G.minWinningAvoidSize i)) /
        (2 : ℝ) ^ Fintype.card ι := by
  refine G.absBanzhafIndex_le_two_pow_sub_extrema_of_exists hw hwi
    ⟨Finset.univ.erase i, Finset.notMem_erase i Finset.univ, ?_⟩
  simpa only [isWinning_iff, coalitionWeight_def] using hq

end ExtremaBounds

section BinomialBounds

/-- Cardinality-window upper bound on `WeightedVotingGame.criticalCount`: if every critical
coalition for `i` has cardinality in `[L, U]`, then
`G.criticalCount i ≤ ∑ j ∈ Finset.Icc (max L 1) (min U n), (n - 1).choose (j - 1)`. -/
theorem criticalCount_le_sum_choose {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι) (i : ι)
    (L U : ℕ) (hLU : ∀ C : Finset ι, G.IsCritical i C → L ≤ C.card ∧ C.card ≤ U) :
    G.criticalCount i ≤
      ∑ j ∈ Finset.Icc (max L 1) (min U (Fintype.card ι)),
        (Fintype.card ι - 1).choose (j - 1) := by
  classical
  let I := Finset.Icc (max L 1) (min U (Fintype.card ι))
  have hmaps : ∀ C ∈ G.criticalCoalitions i, C.card ∈ I := by
    intro C hC
    rw [mem_criticalCoalitions] at hC
    have hmem : 1 ≤ C.card := Finset.card_pos.mpr ⟨i, hC.mem⟩
    have huniv : C.card ≤ Fintype.card ι := Finset.card_le_univ C
    obtain ⟨hL, hU⟩ := hLU C hC
    exact Finset.mem_Icc.mpr ⟨max_le hL hmem, le_min hU huniv⟩
  rw [criticalCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (le_max_right L 1).trans (Finset.mem_Icc.mp hj).1
  have hcard :
      ((G.criticalCoalitions i).filter fun C ↦ C.card = j).card ≤
        ((Finset.univ.erase i).powersetCard (j - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun C ↦ C.erase i) ?_ ?_
    · intro C hC
      simp only [Finset.mem_coe, Finset.mem_filter, mem_criticalCoalitions] at hC
      refine Finset.mem_powersetCard.mpr ⟨fun k hk ↦ ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
      · rw [Finset.card_erase_of_mem hC.1.mem, hC.2]
    · intro C₁ hC₁ C₂ hC₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, mem_criticalCoalitions] at hC₁ hC₂
      calc
        C₁ = insert i (C₁.erase i) := (Finset.insert_erase hC₁.1.mem).symm
        _ = insert i (C₂.erase i) := congrArg (insert i) hEq
        _ = C₂ := Finset.insert_erase hC₂.1.mem
  rwa [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ] at hcard

/-- Cardinality-window upper bound on `WeightedVotingGame.absBanzhafIndex`. -/
theorem absBanzhafIndex_le_sum_choose_div {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    (i : ι) (L U : ℕ) (hLU : ∀ C : Finset ι, G.IsCritical i C → L ≤ C.card ∧ C.card ≤ U) :
    G.absBanzhafIndex i ≤
      (∑ j ∈ Finset.Icc (max L 1) (min U (Fintype.card ι)),
        ((Fintype.card ι - 1).choose (j - 1) : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  rw [absBanzhafIndex_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast G.criticalCount_le_sum_choose i L U hLU

/-- Dubey–Shapley central-binomial relaxation for `WeightedVotingGame.absBanzhafIndex` over a
cardinality window `[L, U]`. -/
theorem absBanzhafIndex_le_dubeyShapley {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    (i : ι) (L U : ℕ) (hLU : ∀ C : Finset ι, G.IsCritical i C → L ≤ C.card ∧ C.card ≤ U) :
    G.absBanzhafIndex i ≤
      max ((min U (Fintype.card ι) : ℝ) - (max L 1 : ℝ) + 1) 0 /
        (2 : ℝ) ^ (Fintype.card ι - 1) *
        ((Fintype.card ι - 1).choose ((Fintype.card ι - 1) / 2) : ℝ) := by
  let I := Finset.Icc (max L 1) (min U (Fintype.card ι))
  have hsum :
      ∑ j ∈ I, ((Fintype.card ι - 1).choose (j - 1) : ℝ) ≤
        (I.card : ℝ) * ((Fintype.card ι - 1).choose ((Fintype.card ι - 1) / 2) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact_mod_cast Nat.choose_le_middle (j - 1) (Fintype.card ι - 1)
  have hdiv :
      (∑ j ∈ I, ((Fintype.card ι - 1).choose (j - 1) : ℝ)) / (2 : ℝ) ^ (Fintype.card ι - 1) ≤
        (I.card : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1) *
          ((Fintype.card ι - 1).choose ((Fintype.card ι - 1) / 2) : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  have hcard :
      (I.card : ℝ) = max ((min U (Fintype.card ι) : ℝ) - (max L 1 : ℝ) + 1) 0 := by
    rw [nat_cast_card_Icc_eq_max]
    simp only [Nat.cast_max, Nat.cast_min, Nat.cast_one]
  rw [← hcard]
  exact (G.absBanzhafIndex_le_sum_choose_div i L U hLU).trans hdiv

/-- Cardinality-window upper bound on `WeightedVotingGame.totalCriticalCount`: if every critical
pair `(i, C)` has `L ≤ C.card ≤ U`, then
`G.totalCriticalCount ≤ ∑ j ∈ Finset.Icc (max L 1) (min U n), j * n.choose j`. -/
theorem totalCriticalCount_le_sum_mul_choose {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    (L U : ℕ) (hLU : ∀ i : ι, ∀ C : Finset ι, G.IsCritical i C → L ≤ C.card ∧ C.card ≤ U) :
    G.totalCriticalCount ≤
      ∑ j ∈ Finset.Icc (max L 1) (min U (Fintype.card ι)), j * (Fintype.card ι).choose j := by
  classical
  let I := Finset.Icc (max L 1) (min U (Fintype.card ι))
  let K : Finset (Finset ι) := Finset.univ.filter fun C ↦ C.card ∈ I
  have htot :
      G.totalCriticalCount =
        ∑ C : Finset ι, ∑ i : ι, (if G.IsCritical i C then 1 else 0) := by
    rw [totalCriticalCount_def]
    calc
      ∑ i : ι, G.criticalCount i
          = ∑ i : ι, (G.criticalCoalitions i).card := by simp only [criticalCount_def]
      _ = ∑ i : ι, ∑ C : Finset ι, (if G.IsCritical i C then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfilter : Finset.univ.filter (fun C : Finset ι ↦ G.IsCritical i C) =
              G.criticalCoalitions i := by
            ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_criticalCoalitions]
          rw [← hfilter, Finset.card_filter]
      _ = ∑ C : Finset ι, ∑ i : ι, (if G.IsCritical i C then 1 else 0) := Finset.sum_comm
  have hsupport :
      (∑ C : Finset ι, ∑ i : ι, (if G.IsCritical i C then 1 else 0)) =
        ∑ C ∈ K, ∑ i : ι, (if G.IsCritical i C then 1 else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ K) fun C _ hCK ↦ ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hcrit
    exfalso
    apply hCK
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ C, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact max_le (hLU i C hcrit).1 (Finset.card_pos.mpr ⟨i, hcrit.mem⟩)
    · exact le_min (hLU i C hcrit).2 (Finset.card_le_univ C)
  have hle_card :
      (∑ C ∈ K, ∑ i : ι, (if G.IsCritical i C then 1 else 0)) ≤ ∑ C ∈ K, C.card := by
    refine Finset.sum_le_sum fun C _ ↦ ?_
    calc
      ∑ i : ι, (if G.IsCritical i C then 1 else 0)
          ≤ ∑ i : ι, (if i ∈ C then 1 else 0) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with h₁ h₂
              · exact le_rfl
              · exact absurd h₁.mem h₂
              · exact Nat.zero_le 1
              · exact le_rfl
      _ = C.card := by simp
  have hK_eq : K = I.biUnion (fun j ↦ (Finset.univ : Finset ι).powersetCard j) := by
    ext C
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨C.card, h, rfl⟩, fun ⟨j, hj, hcard⟩ ↦ hcard ▸ hj⟩
  have hdisj :
      (I : Set ℕ).PairwiseDisjoint (fun j ↦ (Finset.univ : Finset ι).powersetCard j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC₁ hC₂
    rw [Finset.mem_powersetCard] at hC₁ hC₂
    exact hne (hC₁.2.symm.trans hC₂.2)
  have hsumK :
      ∑ C ∈ K, C.card = ∑ j ∈ I, j * (Fintype.card ι).choose j := by
    rw [hK_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ C ∈ (Finset.univ : Finset ι).powersetCard j, C.card
          = ∑ _C ∈ (Finset.univ : Finset ι).powersetCard j, j := by
              refine Finset.sum_congr rfl fun C hC ↦ (Finset.mem_powersetCard.mp hC).2
      _ = ((Finset.univ : Finset ι).powersetCard j).card * j := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = j * (Fintype.card ι).choose j := by
          rw [Finset.card_powersetCard, Finset.card_univ, mul_comm]
  rw [htot, hsupport]
  exact hle_card.trans_eq hsumK

/-- Average absolute Banzhaf index upper bound over a cardinality window `[L, U]`. -/
theorem sum_absBanzhafIndex_div_card_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : WeightedVotingGame ι) (L U : ℕ)
    (hLU : ∀ i : ι, ∀ C : Finset ι, G.IsCritical i C → L ≤ C.card ∧ C.card ≤ U) :
    (∑ i : ι, G.absBanzhafIndex i) / (Fintype.card ι : ℝ) ≤
      (∑ j ∈ Finset.Icc (max L 1) (min U (Fintype.card ι)),
        (j : ℝ) * ((Fintype.card ι).choose j : ℝ)) /
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) := by
  rw [G.sum_absBanzhafIndex_eq, div_div, mul_comm ((2 : ℝ) ^ (Fintype.card ι - 1))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast G.totalCriticalCount_le_sum_mul_choose L U hLU

end BinomialBounds

end WeightedVotingGame

section CombinatorialIdentities

/-- Combinatorial identity equating normalized weighted binomial sums with shifted binomial sums:
`(∑ j ∈ s, j * n.choose j) / (n * 2 ^ (n - 1)) = (∑ j ∈ s, (n - 1).choose (j - 1)) / 2 ^ (n - 1)`
whenever `0 < n` and `1 ≤ j` for all `j ∈ s`. -/
theorem mul_choose_eq_card_mul_choose_sub (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j) :
    (∑ j ∈ s, (j : ℝ) * (n.choose j : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ (n - 1)) =
      (∑ j ∈ s, ((n - 1).choose (j - 1) : ℝ)) / (2 : ℝ) ^ (n - 1) := by
  have hsum :
      ∑ j ∈ s, (j : ℝ) * (n.choose j : ℝ) =
        (n : ℝ) * ∑ j ∈ s, ((n - 1).choose (j - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact_mod_cast mul_choose_eq_mul_choose_sub (hs j hj)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hsum, mul_div_mul_left _ _ hn_ne]

end CombinatorialIdentities

namespace WeightedVotingGame

section WeightThresholds

/-- Equivalent shifted-binomial form of `sum_absBanzhafIndex_div_card_le`. -/
theorem sum_absBanzhafIndex_div_card_le_sum_choose {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : WeightedVotingGame ι) (L U : ℕ)
    (hLU : ∀ i : ι, ∀ C : Finset ι, G.IsCritical i C → L ≤ C.card ∧ C.card ≤ U) :
    (∑ i : ι, G.absBanzhafIndex i) / (Fintype.card ι : ℝ) ≤
      (∑ j ∈ Finset.Icc (max L 1) (min U (Fintype.card ι)),
        ((Fintype.card ι - 1).choose (j - 1) : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  refine (G.sum_absBanzhafIndex_div_card_le L U hLU).trans_eq ?_
  exact mul_choose_eq_card_mul_choose_sub (Fintype.card ι) Fintype.card_pos _ fun j hj ↦
    (le_max_right L 1).trans (Finset.mem_Icc.mp hj).1

private lemma card_ge_succ_of_mul_lt_quota {ι : Type*} (G : WeightedVotingGame ι)
    {w_max : ℝ} (hwmax_nonneg : 0 ≤ w_max) (hw : ∀ j : ι, G.weights j ≤ w_max) {m : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) {i : ι} {C : Finset ι} (hcrit : G.IsCritical i C) :
    m + 1 ≤ C.card := by
  have hwin : G.quota ≤ G.coalitionWeight C := by
    simpa only [isWinning_iff] using hcrit.isWinning
  have hC_upper : G.coalitionWeight C ≤ (C.card : ℝ) * w_max := by
    rw [coalitionWeight_def]
    calc
      ∑ j ∈ C, G.weights j ≤ ∑ _j ∈ C, w_max := Finset.sum_le_sum fun j _ ↦ hw j
      _ = (C.card : ℝ) * w_max := by rw [Finset.sum_const, nsmul_eq_mul]
  by_contra hle
  have hCm : (C.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hle
  have hmul : (C.card : ℝ) * w_max ≤ (m : ℝ) * w_max :=
    mul_le_mul_of_nonneg_right hCm hwmax_nonneg
  linarith

/-- Weight-extremum threshold localization: if `0 ≤ w_min ≤ G.weights j ≤ w_max` for all `j`,
`m * w_max < G.quota`, and `G.quota ≤ M * w_min`, then every critical pair `(i, C)` has
cardinality in `[m + 1, min M (Fintype.card ι)]`. -/
theorem isCritical_card_bounds_of_weights_bounds {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM : G.quota ≤ (M : ℝ) * w_min) {i : ι} {C : Finset ι}
    (hcrit : G.IsCritical i C) : m + 1 ≤ C.card ∧ C.card ≤ min M (Fintype.card ι) := by
  classical
  have hm_lt : m + 1 ≤ C.card :=
    card_ge_succ_of_mul_lt_quota G (hwmin.trans ((hw i).1.trans (hw i).2))
      (fun j ↦ (hw j).2) hm hcrit
  have hC_lower : ((C.card - 1 : ℕ) : ℝ) * w_min ≤ G.coalitionWeight C - G.weights i := by
    rw [← G.coalitionWeight_erase hcrit.mem, coalitionWeight_def]
    calc
      ((C.card - 1 : ℕ) : ℝ) * w_min
          = ∑ _j ∈ C.erase i, w_min := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hcrit.mem]
      _ ≤ ∑ j ∈ C.erase i, G.weights j := Finset.sum_le_sum fun j _ ↦ (hw j).1
  have hltM : C.card - 1 < M := by
    by_contra hle
    have hMC : (M : ℝ) ≤ ((C.card - 1 : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hle
    have hmul : (M : ℝ) * w_min ≤ ((C.card - 1 : ℕ) : ℝ) * w_min :=
      mul_le_mul_of_nonneg_right hMC hwmin
    linarith [hcrit.sub_lt_quota]
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨i, hcrit.mem⟩
  exact ⟨hm_lt, le_min (by omega) (Finset.card_le_univ C)⟩

/-- Lower-threshold localization without an upper weight threshold `w_min` (e.g. when `w_min = 0`):
if `0 ≤ G.weights j ≤ w_max` for all `j` and `m * w_max < G.quota`, then every critical pair
`(i, C)` satisfies `m + 1 ≤ C.card ≤ Fintype.card ι`. -/
theorem isCritical_card_bounds_of_weights_le {ι : Type*} [Fintype ι] (G : WeightedVotingGame ι)
    {w_max : ℝ} (hw : ∀ j : ι, 0 ≤ G.weights j ∧ G.weights j ≤ w_max) {m : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) {i : ι} {C : Finset ι} (hcrit : G.IsCritical i C) :
    m + 1 ≤ C.card ∧ C.card ≤ Fintype.card ι :=
  ⟨card_ge_succ_of_mul_lt_quota G ((hw i).1.trans (hw i).2) (fun j ↦ (hw j).2) hm hcrit,
    Finset.card_le_univ C⟩

/-- Weight-extremum threshold upper bound on `WeightedVotingGame.criticalCount`. -/
theorem criticalCount_le_sum_choose_of_weights_bounds {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM : G.quota ≤ (M : ℝ) * w_min) :
    G.criticalCount i ≤
      ∑ j ∈ Finset.Icc (m + 1) (min M (Fintype.card ι)),
        (Fintype.card ι - 1).choose (j - 1) := by
  have hmax : max (m + 1) 1 = m + 1 := max_eq_left (Nat.succ_le_succ (Nat.zero_le m))
  have hmin : min (min M (Fintype.card ι)) (Fintype.card ι) = min M (Fintype.card ι) :=
    min_eq_left (min_le_right M _)
  rw [← hmax, ← hmin]
  exact G.criticalCount_le_sum_choose i (m + 1) (min M (Fintype.card ι))
    fun _ hcrit ↦ G.isCritical_card_bounds_of_weights_bounds hwmin hw hm hM hcrit

/-- Weight-extremum threshold upper bound on `WeightedVotingGame.absBanzhafIndex`. -/
theorem absBanzhafIndex_le_sum_choose_of_weights_bounds {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM : G.quota ≤ (M : ℝ) * w_min) :
    G.absBanzhafIndex i ≤
      (∑ j ∈ Finset.Icc (m + 1) (min M (Fintype.card ι)),
        ((Fintype.card ι - 1).choose (j - 1) : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  rw [absBanzhafIndex_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast G.criticalCount_le_sum_choose_of_weights_bounds i hwmin hw hm hM

/-- Weight-extremum threshold upper bound on `WeightedVotingGame.totalCriticalCount`. -/
theorem totalCriticalCount_le_sum_mul_choose_of_weights_bounds {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM : G.quota ≤ (M : ℝ) * w_min) :
    G.totalCriticalCount ≤
      ∑ j ∈ Finset.Icc (m + 1) (min M (Fintype.card ι)), j * (Fintype.card ι).choose j := by
  have hmax : max (m + 1) 1 = m + 1 := max_eq_left (Nat.succ_le_succ (Nat.zero_le m))
  have hmin : min (min M (Fintype.card ι)) (Fintype.card ι) = min M (Fintype.card ι) :=
    min_eq_left (min_le_right M _)
  rw [← hmax, ← hmin]
  exact G.totalCriticalCount_le_sum_mul_choose (m + 1) (min M (Fintype.card ι))
    fun _ _ hcrit ↦ G.isCritical_card_bounds_of_weights_bounds hwmin hw hm hM hcrit

/-- Weight-extremum threshold upper bound on the average absolute Banzhaf index. -/
theorem sum_absBanzhafIndex_div_card_le_of_weights_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : WeightedVotingGame ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM : G.quota ≤ (M : ℝ) * w_min) :
    (∑ i : ι, G.absBanzhafIndex i) / (Fintype.card ι : ℝ) ≤
      (∑ j ∈ Finset.Icc (m + 1) (min M (Fintype.card ι)),
        (j : ℝ) * ((Fintype.card ι).choose j : ℝ)) /
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) := by
  have hmax : max (m + 1) 1 = m + 1 := max_eq_left (Nat.succ_le_succ (Nat.zero_le m))
  have hmin : min (min M (Fintype.card ι)) (Fintype.card ι) = min M (Fintype.card ι) :=
    min_eq_left (min_le_right M _)
  rw [← hmax, ← hmin]
  exact G.sum_absBanzhafIndex_div_card_le (m + 1) (min M (Fintype.card ι))
    fun _ _ hcrit ↦ G.isCritical_card_bounds_of_weights_bounds hwmin hw hm hM hcrit

private lemma sub_one_mul_ge_quota_of_mul_sub {ι : Type*} [Nonempty ι]
    {G : WeightedVotingGame ι} {w_min w_max : ℝ}
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {M' : ℕ} (hM' : 1 ≤ M')
    (hsub : G.quota ≤ (M' : ℝ) * w_min - w_max) :
    G.quota ≤ ((M' - 1 : ℕ) : ℝ) * w_min := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hle : w_min ≤ w_max := (hw j₀).1.trans (hw j₀).2
  have hcast : ((M' - 1 : ℕ) : ℝ) = (M' : ℝ) - 1 := by
    rw [Nat.cast_sub hM', Nat.cast_one]
  rw [hcast]
  linarith

/-- Corollary of `criticalCount_le_sum_choose_of_weights_bounds` using an upper threshold
`M' ≥ 1` with `M' * w_min - w_max ≥ G.quota` (setting `M := M' - 1`). -/
theorem criticalCount_le_sum_choose_of_weights_sub_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : WeightedVotingGame ι) (i : ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M' : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM' : 1 ≤ M')
    (hsub : G.quota ≤ (M' : ℝ) * w_min - w_max) :
    G.criticalCount i ≤
      ∑ j ∈ Finset.Icc (m + 1) (min (M' - 1) (Fintype.card ι)),
        (Fintype.card ι - 1).choose (j - 1) :=
  G.criticalCount_le_sum_choose_of_weights_bounds i hwmin hw hm
    (sub_one_mul_ge_quota_of_mul_sub hw hM' hsub)

/-- Corollary of `absBanzhafIndex_le_sum_choose_of_weights_bounds` using `M' ≥ 1` with
`M' * w_min - w_max ≥ G.quota` (setting `M := M' - 1`). -/
theorem absBanzhafIndex_le_sum_choose_of_weights_sub_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : WeightedVotingGame ι) (i : ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M' : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM' : 1 ≤ M')
    (hsub : G.quota ≤ (M' : ℝ) * w_min - w_max) :
    G.absBanzhafIndex i ≤
      (∑ j ∈ Finset.Icc (m + 1) (min (M' - 1) (Fintype.card ι)),
        ((Fintype.card ι - 1).choose (j - 1) : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) :=
  G.absBanzhafIndex_le_sum_choose_of_weights_bounds i hwmin hw hm
    (sub_one_mul_ge_quota_of_mul_sub hw hM' hsub)

/-- Corollary of `totalCriticalCount_le_sum_mul_choose_of_weights_bounds` using `M' ≥ 1` with
`M' * w_min - w_max ≥ G.quota` (setting `M := M' - 1`). -/
theorem totalCriticalCount_le_sum_mul_choose_of_weights_sub_bounds {ι : Type*} [Fintype ι]
    [Nonempty ι] (G : WeightedVotingGame ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M' : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM' : 1 ≤ M')
    (hsub : G.quota ≤ (M' : ℝ) * w_min - w_max) :
    G.totalCriticalCount ≤
      ∑ j ∈ Finset.Icc (m + 1) (min (M' - 1) (Fintype.card ι)),
        j * (Fintype.card ι).choose j :=
  G.totalCriticalCount_le_sum_mul_choose_of_weights_bounds hwmin hw hm
    (sub_one_mul_ge_quota_of_mul_sub hw hM' hsub)

/-- Corollary of `sum_absBanzhafIndex_div_card_le_of_weights_bounds` using `M' ≥ 1` with
`M' * w_min - w_max ≥ G.quota` (setting `M := M' - 1`). -/
theorem sum_absBanzhafIndex_div_card_le_of_weights_sub_bounds {ι : Type*} [Fintype ι]
    [Nonempty ι] (G : WeightedVotingGame ι) {w_min w_max : ℝ} (hwmin : 0 ≤ w_min)
    (hw : ∀ j : ι, w_min ≤ G.weights j ∧ G.weights j ≤ w_max) {m M' : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) (hM' : 1 ≤ M')
    (hsub : G.quota ≤ (M' : ℝ) * w_min - w_max) :
    (∑ i : ι, G.absBanzhafIndex i) / (Fintype.card ι : ℝ) ≤
      (∑ j ∈ Finset.Icc (m + 1) (min (M' - 1) (Fintype.card ι)),
        (j : ℝ) * ((Fintype.card ι).choose j : ℝ)) /
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) :=
  G.sum_absBanzhafIndex_div_card_le_of_weights_bounds hwmin hw hm
    (sub_one_mul_ge_quota_of_mul_sub hw hM' hsub)

/-- Lower-threshold-only specialization (`U = Fintype.card ι`) of
`criticalCount_le_sum_choose_of_weights_bounds`. -/
theorem criticalCount_le_sum_choose_of_weights_le {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) {w_max : ℝ}
    (hw : ∀ j : ι, 0 ≤ G.weights j ∧ G.weights j ≤ w_max) {m : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) :
    G.criticalCount i ≤
      ∑ j ∈ Finset.Icc (m + 1) (Fintype.card ι), (Fintype.card ι - 1).choose (j - 1) := by
  have hmax : max (m + 1) 1 = m + 1 := max_eq_left (Nat.succ_le_succ (Nat.zero_le m))
  have hmin : min (Fintype.card ι) (Fintype.card ι) = Fintype.card ι := min_self _
  simpa only [hmax, hmin] using G.criticalCount_le_sum_choose i (m + 1) (Fintype.card ι)
    fun _ hcrit ↦ G.isCritical_card_bounds_of_weights_le hw hm hcrit

/-- Lower-threshold-only specialization (`U = Fintype.card ι`) of
`absBanzhafIndex_le_sum_choose_of_weights_bounds`. -/
theorem absBanzhafIndex_le_sum_choose_of_weights_le {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) {w_max : ℝ}
    (hw : ∀ j : ι, 0 ≤ G.weights j ∧ G.weights j ≤ w_max) {m : ℕ}
    (hm : (m : ℝ) * w_max < G.quota) :
    G.absBanzhafIndex i ≤
      (∑ j ∈ Finset.Icc (m + 1) (Fintype.card ι), ((Fintype.card ι - 1).choose (j - 1) : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  rw [absBanzhafIndex_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast G.criticalCount_le_sum_choose_of_weights_le i hw hm

/-- Lower-threshold-only specialization (`U = Fintype.card ι`) of
`totalCriticalCount_le_sum_mul_choose_of_weights_bounds`. -/
theorem totalCriticalCount_le_sum_mul_choose_of_weights_le {ι : Type*} [Fintype ι]
    (G : WeightedVotingGame ι) {w_max : ℝ} (hw : ∀ j : ι, 0 ≤ G.weights j ∧ G.weights j ≤ w_max)
    {m : ℕ} (hm : (m : ℝ) * w_max < G.quota) :
    G.totalCriticalCount ≤
      ∑ j ∈ Finset.Icc (m + 1) (Fintype.card ι), j * (Fintype.card ι).choose j := by
  have hmax : max (m + 1) 1 = m + 1 := max_eq_left (Nat.succ_le_succ (Nat.zero_le m))
  have hmin : min (Fintype.card ι) (Fintype.card ι) = Fintype.card ι := min_self _
  simpa only [hmax, hmin] using G.totalCriticalCount_le_sum_mul_choose (m + 1) (Fintype.card ι)
    fun _ _ hcrit ↦ G.isCritical_card_bounds_of_weights_le hw hm hcrit

/-- Lower-threshold-only specialization (`U = Fintype.card ι`) of
`sum_absBanzhafIndex_div_card_le_of_weights_bounds`. -/
theorem sum_absBanzhafIndex_div_card_le_of_weights_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : WeightedVotingGame ι) {w_max : ℝ} (hw : ∀ j : ι, 0 ≤ G.weights j ∧ G.weights j ≤ w_max)
    {m : ℕ} (hm : (m : ℝ) * w_max < G.quota) :
    (∑ i : ι, G.absBanzhafIndex i) / (Fintype.card ι : ℝ) ≤
      (∑ j ∈ Finset.Icc (m + 1) (Fintype.card ι), (j : ℝ) * ((Fintype.card ι).choose j : ℝ)) /
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) := by
  have hmax : max (m + 1) 1 = m + 1 := max_eq_left (Nat.succ_le_succ (Nat.zero_le m))
  have hmin : min (Fintype.card ι) (Fintype.card ι) = Fintype.card ι := min_self _
  simpa only [hmax, hmin] using G.sum_absBanzhafIndex_div_card_le (m + 1) (Fintype.card ι)
    fun _ _ hcrit ↦ G.isCritical_card_bounds_of_weights_le hw hm hcrit

end WeightThresholds

end WeightedVotingGame

section SharpnessWitnesses

/-- Four-voter `3`-of-`4` threshold voting game on `Fin 4` with unit weights `1` and quota `3`. -/
def thresholdFourGame : WeightedVotingGame (Fin 4) where
  weights _ := 1
  quota := 3

theorem thresholdFourGame_def : thresholdFourGame = ⟨fun _ ↦ 1, 3⟩ := rfl

@[simp, grind =] theorem thresholdFourGame_weights (i : Fin 4) :
    thresholdFourGame.weights i = 1 := rfl

@[simp, grind =] theorem thresholdFourGame_quota : thresholdFourGame.quota = 3 := rfl

@[simp, grind =] theorem coalitionWeight_thresholdFourGame (C : Finset (Fin 4)) :
    thresholdFourGame.coalitionWeight C = (C.card : ℝ) := by
  simp [WeightedVotingGame.coalitionWeight_def]

theorem isWinning_thresholdFourGame_iff {C : Finset (Fin 4)} :
    thresholdFourGame.IsWinning C ↔ 3 ≤ C.card := by
  simp only [WeightedVotingGame.isWinning_iff, thresholdFourGame_quota,
    coalitionWeight_thresholdFourGame]
  exact_mod_cast Iff.rfl

theorem isCritical_thresholdFourGame_iff {i : Fin 4} {C : Finset (Fin 4)} :
    thresholdFourGame.IsCritical i C ↔ i ∈ C ∧ C.card = 3 := by
  simp only [WeightedVotingGame.isCritical_iff, isWinning_thresholdFourGame_iff,
    coalitionWeight_thresholdFourGame, thresholdFourGame_weights, thresholdFourGame_quota]
  constructor
  · rintro ⟨hi, hcard, hlt⟩
    have hnat : C.card < 4 := by exact_mod_cast (show (C.card : ℝ) < 4 by linarith)
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hcard⟩; exact ⟨hi, by omega, by rw [hcard]; norm_num⟩

/-- Every voter in `thresholdFourGame` is critical in exactly `3` coalitions. -/
theorem criticalCount_thresholdFourGame (i : Fin 4) :
    thresholdFourGame.criticalCount i = 3 := by
  rw [WeightedVotingGame.criticalCount_def]
  have hfilter : thresholdFourGame.criticalCoalitions i =
      Finset.univ.filter fun C : Finset (Fin 4) ↦ i ∈ C ∧ C.card = 3 := by
    ext C
    simp only [WeightedVotingGame.mem_criticalCoalitions, isCritical_thresholdFourGame_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilter]
  clear hfilter; revert i; decide

/-- The total critical count of `thresholdFourGame` is `12`. -/
theorem totalCriticalCount_thresholdFourGame : thresholdFourGame.totalCriticalCount = 12 := by
  simp only [WeightedVotingGame.totalCriticalCount_def, criticalCount_thresholdFourGame,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Every voter in `thresholdFourGame` has absolute Banzhaf index `3 / 8`. -/
theorem absBanzhafIndex_thresholdFourGame (i : Fin 4) :
    thresholdFourGame.absBanzhafIndex i = 3 / 8 := by
  rw [WeightedVotingGame.absBanzhafIndex_def, criticalCount_thresholdFourGame, Fintype.card_fin]
  norm_num [Nat.cast_ofNat]

/-- Concrete witness for the critical-weight bound on `{0, 1}` in `majorityThreeGame`: both
members are critical and the weight `2` satisfies the strict upper bound `2 < 2 * 2 / (2 - 1)`. -/
theorem coalitionWeight_majorityThreeGame_pair_lt :
    (∀ i ∈ ({0, 1} : Finset (Fin 3)), majorityThreeGame.IsCritical i {0, 1}) ∧
      majorityThreeGame.coalitionWeight {0, 1} <
        (({0, 1} : Finset (Fin 3)).card : ℝ) * majorityThreeGame.quota /
          ((({0, 1} : Finset (Fin 3)).card : ℝ) - 1) := by
  have hcrit : ∀ i ∈ ({0, 1} : Finset (Fin 3)), majorityThreeGame.IsCritical i {0, 1} := by
    intro i hi
    rw [isCritical_majorityThreeGame_iff]
    exact ⟨hi, rfl⟩
  exact ⟨hcrit,
    majorityThreeGame.coalitionWeight_lt_card_mul_quota_div_of_forall_isCritical (by decide) hcrit⟩

/-- Exact sharpness and non-vacuity witness for
`WeightedVotingGame.absBanzhafIndex_le_two_pow_sub_extrema` on `majorityThreeGame`: `i` satisfies
all hypotheses of the theorem, `minWinningAvoidSize i = 2`, `maxLosingWithSize i = 1`, and
equality holds with both sides equal to `1 / 2`. -/
theorem absBanzhafIndex_majorityThreeGame_eq_extrema_bound (i : Fin 3) :
    majorityThreeGame.minWinningAvoidSize i = 2 ∧
      majorityThreeGame.maxLosingWithSize i = 1 ∧
      majorityThreeGame.absBanzhafIndex i =
        ((2 : ℝ) ^ Fintype.card (Fin 3) - (2 : ℝ) ^ majorityThreeGame.maxLosingWithSize i -
          (2 : ℝ) ^ (Fintype.card (Fin 3) - majorityThreeGame.minWinningAvoidSize i)) /
          (2 : ℝ) ^ Fintype.card (Fin 3) := by
  have hle :
      majorityThreeGame.absBanzhafIndex i ≤
        ((2 : ℝ) ^ Fintype.card (Fin 3) - (2 : ℝ) ^ majorityThreeGame.maxLosingWithSize i -
          (2 : ℝ) ^ (Fintype.card (Fin 3) - majorityThreeGame.minWinningAvoidSize i)) /
          (2 : ℝ) ^ Fintype.card (Fin 3) :=
    majorityThreeGame.absBanzhafIndex_le_two_pow_sub_extrema (fun _ ↦ by norm_num) (by norm_num)
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
  have hmin : majorityThreeGame.minWinningAvoidSize i = 2 := by
    apply le_antisymm
    · have hle' := majorityThreeGame.minWinningAvoidSize_le (Finset.notMem_erase i Finset.univ) (by
        rw [isWinning_majorityThreeGame_iff, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin])
      simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin] using hle'
    · obtain ⟨H, hiH, hHwin, hHcard⟩ :=
        majorityThreeGame.exists_avoid_isWinning_card_eq_minWinningAvoidSize
          ⟨Finset.univ.erase i, Finset.notMem_erase i Finset.univ, by
            rw [isWinning_majorityThreeGame_iff, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]⟩
      rw [← hHcard]
      exact isWinning_majorityThreeGame_iff.mp hHwin
  have hmax : majorityThreeGame.maxLosingWithSize i = 1 := by
    apply le_antisymm
    · refine Nat.le_of_lt_succ ?_
      by_contra hge
      have hlose : ∃ B : Finset (Fin 3), i ∈ B ∧ ¬ majorityThreeGame.IsWinning B :=
        ⟨{i}, Finset.mem_singleton_self i, by simp⟩
      obtain ⟨B, _, hBnot, hBcard⟩ :=
        majorityThreeGame.exists_mem_not_isWinning_card_eq_maxLosingWithSize hlose
      have hB2 : 2 ≤ B.card := by omega
      exact hBnot (isWinning_majorityThreeGame_iff.mpr hB2)
    · exact majorityThreeGame.one_le_maxLosingWithSize (by norm_num)
  refine ⟨hmin, hmax, le_antisymm hle ?_⟩
  rw [hmin, hmax, absBanzhafIndex_majorityThreeGame, Fintype.card_fin]
  norm_num

/-- Exact sharpness of the binomial cardinality-window bound and Dubey–Shapley bound on
`majorityThreeGame` (`m = 1`, `M = 2`). -/
theorem absBanzhafIndex_majorityThreeGame_eq_binomial_bound (i : Fin 3) :
    majorityThreeGame.absBanzhafIndex i =
        (∑ j ∈ Finset.Icc 2 (min 2 (Fintype.card (Fin 3))),
          ((Fintype.card (Fin 3) - 1).choose (j - 1) : ℝ)) /
          (2 : ℝ) ^ (Fintype.card (Fin 3) - 1) ∧
      majorityThreeGame.absBanzhafIndex i =
        max ((min 2 (Fintype.card (Fin 3)) : ℝ) - (max 2 1 : ℝ) + 1) 0 /
          (2 : ℝ) ^ (Fintype.card (Fin 3) - 1) *
          ((Fintype.card (Fin 3) - 1).choose ((Fintype.card (Fin 3) - 1) / 2) : ℝ) := by
  rw [absBanzhafIndex_majorityThreeGame, Fintype.card_fin]
  norm_num [Nat.choose]

/-- Exact sharpness and non-vacuity witness for the binomial cardinality-window bound
(`absBanzhafIndex_le_sum_choose_of_weights_bounds`) and Dubey–Shapley relaxation
(`absBanzhafIndex_le_dubeyShapley`) on `thresholdFourGame` (`m = 2`, `M = 3`). -/
theorem absBanzhafIndex_thresholdFourGame_eq_binomial_bound (i : Fin 4) :
    thresholdFourGame.absBanzhafIndex i =
        (∑ j ∈ Finset.Icc 3 (min 3 (Fintype.card (Fin 4))),
          ((Fintype.card (Fin 4) - 1).choose (j - 1) : ℝ)) /
          (2 : ℝ) ^ (Fintype.card (Fin 4) - 1) ∧
      thresholdFourGame.absBanzhafIndex i =
        max ((min 3 (Fintype.card (Fin 4)) : ℝ) - (max 3 1 : ℝ) + 1) 0 /
          (2 : ℝ) ^ (Fintype.card (Fin 4) - 1) *
          ((Fintype.card (Fin 4) - 1).choose ((Fintype.card (Fin 4) - 1) / 2) : ℝ) := by
  have hle :
      thresholdFourGame.absBanzhafIndex i ≤
        (∑ j ∈ Finset.Icc 3 (min 3 (Fintype.card (Fin 4))),
          ((Fintype.card (Fin 4) - 1).choose (j - 1) : ℝ)) /
          (2 : ℝ) ^ (Fintype.card (Fin 4) - 1) :=
    thresholdFourGame.absBanzhafIndex_le_sum_choose_of_weights_bounds i
      (w_min := 1) (w_max := 1) (m := 2) (M := 3)
      (by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  have hds :
      thresholdFourGame.absBanzhafIndex i ≤
        max ((min 3 (Fintype.card (Fin 4)) : ℝ) - (max 3 1 : ℝ) + 1) 0 /
          (2 : ℝ) ^ (Fintype.card (Fin 4) - 1) *
          ((Fintype.card (Fin 4) - 1).choose ((Fintype.card (Fin 4) - 1) / 2) : ℝ) :=
    thresholdFourGame.absBanzhafIndex_le_dubeyShapley i 3 3 fun _ hcrit ↦
      ⟨by rw [isCritical_thresholdFourGame_iff.mp hcrit |>.2],
        by rw [isCritical_thresholdFourGame_iff.mp hcrit |>.2]⟩
  refine ⟨le_antisymm hle ?_, le_antisymm hds ?_⟩ <;>
    · rw [absBanzhafIndex_thresholdFourGame, Fintype.card_fin]
      norm_num [Nat.choose]

/-- Exact sharpness of `totalCriticalCount_le_sum_mul_choose` and `sum_absBanzhafIndex_div_card_le`
on `thresholdFourGame` (`m = 2`, `M = 3`). -/
theorem sum_absBanzhafIndex_thresholdFourGame_eq_binomial_bound :
    thresholdFourGame.totalCriticalCount =
        ∑ j ∈ Finset.Icc 3 (min 3 (Fintype.card (Fin 4))),
          j * (Fintype.card (Fin 4)).choose j ∧
      (∑ i : Fin 4, thresholdFourGame.absBanzhafIndex i) / (Fintype.card (Fin 4) : ℝ) =
        (∑ j ∈ Finset.Icc 3 (min 3 (Fintype.card (Fin 4))),
          (j : ℝ) * ((Fintype.card (Fin 4)).choose j : ℝ)) /
          ((Fintype.card (Fin 4) : ℝ) * (2 : ℝ) ^ (Fintype.card (Fin 4) - 1)) := by
  have htot := thresholdFourGame.totalCriticalCount_le_sum_mul_choose_of_weights_bounds
    (w_min := 1) (w_max := 1) (m := 2) (M := 3)
    (by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  have havg := thresholdFourGame.sum_absBanzhafIndex_div_card_le_of_weights_bounds
    (w_min := 1) (w_max := 1) (m := 2) (M := 3)
    (by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  refine ⟨le_antisymm htot ?_, le_antisymm havg ?_⟩
  · rw [totalCriticalCount_thresholdFourGame, Fintype.card_fin]
    norm_num [Nat.choose]
  · simp only [absBanzhafIndex_thresholdFourGame, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.choose]

end SharpnessWitnesses

end GameTheory
