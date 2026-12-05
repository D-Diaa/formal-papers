module

public import PaperLib.Optimization.GameTheory.CoalitionInteraction
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted Voting Games, Multi-Quota Systems, and Banzhaf Power Indices

This module defines single-quota (`WeightedVotingGame`) and multi-quota
(`MultiWeightedVotingGame`) weighted voting games over arbitrary player index types `ι`, together
with coalition weights (`coalitionWeight`), winning coalitions (`IsWinning`), critical players
(`IsCritical`, formulated without `[DecidableEq ι]`, alongside `isCritical_iff_erase`), critical
coalition finsets and counts (`criticalCoalitions`, `criticalCount`, `totalCriticalCount`),
absolute and normalized Banzhaf power indices (`absBanzhafIndex`, `normBanzhafIndex`), `Equiv`
reindexing (`reindex`), the `k = 1` equivalence (`WeightedVotingGame.equivMulti`), uniform and
coordinatewise positive scaling invariance (`scale`, `scaleVec`), dummy-player vanishing, bounds,
exact identification with cooperative-game `GameTheory.Coalition.banzhafValue`, and canonical
benchmark witnesses (`majorityThreeGame`, `dictatorGame`, `dualQuotaThreeGame`).

## Main declarations

- `GameTheory.WeightedVotingGame`, `GameTheory.MultiWeightedVotingGame`: single-quota and
  `k`-quota weighted voting game structures.
- `GameTheory.WeightedVotingGame.coalitionWeight`, `GameTheory.WeightedVotingGame.IsWinning`,
  `GameTheory.WeightedVotingGame.IsCritical`, `GameTheory.WeightedVotingGame.isCritical_iff_erase`,
  `GameTheory.WeightedVotingGame.criticalCoalitions`,
  `GameTheory.WeightedVotingGame.criticalCount`,
  `GameTheory.WeightedVotingGame.totalCriticalCount`,
  `GameTheory.WeightedVotingGame.absBanzhafIndex`,
  `GameTheory.WeightedVotingGame.normBanzhafIndex`: single-quota Banzhaf power index API.
- `GameTheory.MultiWeightedVotingGame.coalitionWeight`,
  `GameTheory.MultiWeightedVotingGame.IsWinning`, `GameTheory.MultiWeightedVotingGame.IsCritical`,
  `GameTheory.MultiWeightedVotingGame.isCritical_iff_erase`,
  `GameTheory.MultiWeightedVotingGame.criticalCoalitions`,
  `GameTheory.MultiWeightedVotingGame.criticalCount`,
  `GameTheory.MultiWeightedVotingGame.totalCriticalCount`,
  `GameTheory.MultiWeightedVotingGame.absBanzhafIndex`,
  `GameTheory.MultiWeightedVotingGame.normBanzhafIndex`: multi-quota Banzhaf power index API.
- `GameTheory.WeightedVotingGame.reindex`, `GameTheory.MultiWeightedVotingGame.reindex`,
  `GameTheory.WeightedVotingGame.toMulti`, `GameTheory.MultiWeightedVotingGame.toSingle`,
  `GameTheory.WeightedVotingGame.equivMulti`, `GameTheory.WeightedVotingGame.scale`,
  `GameTheory.MultiWeightedVotingGame.scaleVec`, `GameTheory.MultiWeightedVotingGame.scale`:
  reindexing, `k = 1` equivalence, and scaling invariance.
- `GameTheory.WeightedVotingGame.absBanzhafIndex_eq_coalitionBanzhafValue`,
  `GameTheory.MultiWeightedVotingGame.absBanzhafIndex_eq_coalitionBanzhafValue`: identification
  with `GameTheory.Coalition.banzhafValue` on characteristic functions of nonnegative-weight games.
- `GameTheory.majorityThreeGame`, `GameTheory.dictatorGame`, `GameTheory.dualQuotaThreeGame`,
  `GameTheory.totalCriticalCount_zero_witness`: benchmark and sharpness witnesses.
-/

@[expose] public section

namespace GameTheory

section Helpers

private lemma card_image_insert_powerset_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (((Finset.univ.erase i).powerset).image (insert i)).card = 2 ^ (Fintype.card ι - 1) := by
  have hinj : Set.InjOn (insert i) ((Finset.univ.erase i).powerset : Set (Finset ι)) := by
    intro D₁ hD₁ D₂ hD₂ hEq
    have hi₁ : i ∉ D₁ := fun hi ↦
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_coe.mp hD₁)) hi)).1 rfl
    have hi₂ : i ∉ D₂ := fun hi ↦
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_coe.mp hD₂)) hi)).1 rfl
    calc
      D₁ = (insert i D₁).erase i := (Finset.erase_insert hi₁).symm
      _ = (insert i D₂).erase i := congrArg (fun S ↦ S.erase i) hEq
      _ = D₂ := Finset.erase_insert hi₂
  rw [Finset.card_image_of_injOn hinj, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

private lemma card_subset_mem_le {ι : Type*} [Fintype ι] (i : ι) (s : Finset (Finset ι))
    (hs : ∀ C ∈ s, i ∈ C) : s.card ≤ 2 ^ (Fintype.card ι - 1) := by
  classical
  have hsub : s ⊆ ((Finset.univ.erase i).powerset).image (insert i) := by
    intro C hC
    rw [Finset.mem_image]
    refine ⟨C.erase i, Finset.mem_powerset.mpr fun j hj ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩, Finset.insert_erase (hs C hC)⟩
  exact (Finset.card_le_card hsub).trans (card_image_insert_powerset_erase i).le

private lemma map_symm_map {ι κ : Type*} (e : ι ≃ κ) (D : Finset κ) :
    (D.map e.symm.toEmbedding).map e.toEmbedding = D := by
  ext k
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨j, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
    fun hk ↦ ⟨e.symm k, ⟨k, hk, rfl⟩, e.apply_symm_apply k⟩⟩

private lemma card_map_reindex_eq {ι κ : Type*} (e : ι ≃ κ)
    (s : Finset (Finset ι)) (t : Finset (Finset κ))
    (hiff : ∀ C : Finset ι, C.map e.toEmbedding ∈ t ↔ C ∈ s) : s.card = t.card := by
  refine Finset.card_bij (fun C _ ↦ C.map e.toEmbedding)
    (fun C hC ↦ (hiff C).mpr hC)
    (fun _ _ _ _ hEq ↦ Finset.map_injective e.toEmbedding hEq) ?_
  intro D hD
  refine ⟨D.map e.symm.toEmbedding, ?_, map_symm_map e D⟩
  rwa [← hiff, map_symm_map e D]

private lemma sum_nat_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (f : ι → ℕ) (g : κ → ℕ) (hfg : ∀ i : ι, g (e i) = f i) : ∑ k : κ, g k = ∑ i : ι, f i := by
  simpa only [hfg] using (Fintype.sum_equiv e (fun i ↦ g (e i)) g (fun _ ↦ rfl)).symm

private lemma nat_cast_div_le_one {c d : ℕ} (hcd : c ≤ d) : (c : ℝ) / (d : ℝ) ≤ 1 := by
  by_cases hd : d = 0
  · subst hd; simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).mpr (Nat.cast_le.mpr hcd)

private lemma sum_nat_cast_div_eq_one {ι : Type*} [Fintype ι] (c : ι → ℕ)
    (hpos : 0 < ∑ j : ι, c j) : ∑ i : ι, (c i : ℝ) / ((∑ j : ι, c j : ℕ) : ℝ) = 1 := by
  have hne : ((∑ j : ι, c j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [← Finset.sum_div]; push_cast at hne ⊢; exact div_self hne

private lemma nat_cast_div_eq_abs_div_sum {ι : Type*} [Fintype ι] (c : ι → ℕ) (m : ℕ) (i : ι) :
    (c i : ℝ) / ((∑ j : ι, c j : ℕ) : ℝ) =
      ((c i : ℝ) / (2 : ℝ) ^ m) / ∑ j : ι, (c j : ℝ) / (2 : ℝ) ^ m := by
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hpow]; push_cast; rfl

end Helpers

section SingleQuota

/-- A single-quota weighted voting game over player index type `ι`, specified by real voter
weights `weights : ι → ℝ` and winning threshold `quota : ℝ`. -/
@[ext]
structure WeightedVotingGame (ι : Type*) where
  /-- Voting weight assigned to each player $i \in \iota$. -/
  weights : ι → ℝ
  /-- Quota threshold required for a coalition to win. -/
  quota : ℝ

namespace WeightedVotingGame

section Core

variable {ι : Type*}

/-- Total voting weight $\sum_{i \in C} w_i$ of a finite coalition $C \subseteq \iota$. -/
def coalitionWeight (G : WeightedVotingGame ι) (C : Finset ι) : ℝ := ∑ i ∈ C, G.weights i

theorem coalitionWeight_def (G : WeightedVotingGame ι) (C : Finset ι) :
    G.coalitionWeight C = ∑ i ∈ C, G.weights i := rfl

@[simp, grind =] theorem coalitionWeight_empty (G : WeightedVotingGame ι) :
    G.coalitionWeight ∅ = 0 := Finset.sum_empty

@[simp, grind =] theorem coalitionWeight_singleton (G : WeightedVotingGame ι) (i : ι) :
    G.coalitionWeight {i} = G.weights i := Finset.sum_singleton G.weights i

theorem coalitionWeight_insert [DecidableEq ι] (G : WeightedVotingGame ι) {i : ι} {C : Finset ι}
    (hi : i ∉ C) : G.coalitionWeight (insert i C) = G.weights i + G.coalitionWeight C :=
  Finset.sum_insert hi

theorem coalitionWeight_erase [DecidableEq ι] (G : WeightedVotingGame ι) {i : ι} {C : Finset ι}
    (hi : i ∈ C) : G.coalitionWeight (C.erase i) = G.coalitionWeight C - G.weights i := by
  simpa only [coalitionWeight_def] using Finset.sum_erase_eq_sub hi

/-- Coalition weight is monotone under inclusion when weights are nonnegative. -/
theorem coalitionWeight_mono (G : WeightedVotingGame ι) {C D : Finset ι} (hCD : C ⊆ D)
    (hw : ∀ i ∈ D, 0 ≤ G.weights i) : G.coalitionWeight C ≤ G.coalitionWeight D :=
  Finset.sum_le_sum_of_subset_of_nonneg hCD fun i hi _ ↦ hw i hi

/-- A coalition `C` is winning in `G` if its total weight meets or exceeds `G.quota`. -/
def IsWinning (G : WeightedVotingGame ι) (C : Finset ι) : Prop := G.quota ≤ G.coalitionWeight C

theorem isWinning_def (G : WeightedVotingGame ι) (C : Finset ι) :
    G.IsWinning C = (G.quota ≤ G.coalitionWeight C) := rfl

@[simp, grind =] theorem isWinning_iff {G : WeightedVotingGame ι} {C : Finset ι} :
    G.IsWinning C ↔ G.quota ≤ G.coalitionWeight C := Iff.rfl

/-- Monotonicity of winning coalitions under inclusion for nonnegative weights. -/
theorem IsWinning.mono {G : WeightedVotingGame ι} {C D : Finset ι} (hC : G.IsWinning C)
    (hCD : C ⊆ D) (hw : ∀ i ∈ D, 0 ≤ G.weights i) : G.IsWinning D :=
  hC.trans (G.coalitionWeight_mono hCD hw)

/-- When `0 < G.quota`, every winning coalition is nonempty. -/
theorem IsWinning.nonempty_of_quota_pos {G : WeightedVotingGame ι} {C : Finset ι}
    (hC : G.IsWinning C) (hq : 0 < G.quota) : C.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
  simp only [isWinning_iff, coalitionWeight_empty] at hC; linarith

/-- Player `i` is critical (a swinger) in coalition `C` if `i ∈ C`, `C` is winning, and removing
`i`'s weight drops the total weight strictly below `G.quota`. -/
def IsCritical (G : WeightedVotingGame ι) (i : ι) (C : Finset ι) : Prop :=
  i ∈ C ∧ G.IsWinning C ∧ G.coalitionWeight C - G.weights i < G.quota

theorem isCritical_def (G : WeightedVotingGame ι) (i : ι) (C : Finset ι) :
    G.IsCritical i C = (i ∈ C ∧ G.IsWinning C ∧ G.coalitionWeight C - G.weights i < G.quota) :=
  rfl

@[simp, grind =] theorem isCritical_iff {G : WeightedVotingGame ι} {i : ι} {C : Finset ι} :
    G.IsCritical i C ↔ i ∈ C ∧ G.IsWinning C ∧ G.coalitionWeight C - G.weights i < G.quota :=
  Iff.rfl

/-- Under decidable equality, `i` is critical in `C` iff `i ∈ C`, `C` wins, and `C.erase i`
does not win. -/
theorem isCritical_iff_erase [DecidableEq ι] {G : WeightedVotingGame ι} {i : ι} {C : Finset ι} :
    G.IsCritical i C ↔ i ∈ C ∧ G.IsWinning C ∧ ¬ G.IsWinning (C.erase i) := by
  simp only [isCritical_iff, isWinning_iff, not_le]
  refine and_congr_right fun hi ↦ and_congr_right fun _ ↦ ?_
  rw [G.coalitionWeight_erase hi]

theorem IsCritical.mem {G : WeightedVotingGame ι} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : i ∈ C := h.1

theorem IsCritical.isWinning {G : WeightedVotingGame ι} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : G.IsWinning C := h.2.1

theorem IsCritical.sub_lt_quota {G : WeightedVotingGame ι} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : G.coalitionWeight C - G.weights i < G.quota := h.2.2

/-- Every critical player in a coalition has strictly positive weight. -/
theorem IsCritical.weights_pos {G : WeightedVotingGame ι} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : 0 < G.weights i := by
  have hw := h.isWinning; rw [isWinning_iff] at hw; linarith [h.sub_lt_quota]

/-- A player with nonpositive weight is never critical in any coalition. -/
theorem not_isCritical_of_weights_nonpos {G : WeightedVotingGame ι} {i : ι}
    (hwi : G.weights i ≤ 0) (C : Finset ι) : ¬ G.IsCritical i C :=
  fun h ↦ absurd h.weights_pos (not_lt_of_ge hwi)

end Core

section Banzhaf

variable {ι : Type*} [Fintype ι]

/-- Finset of coalitions in which player `i` is critical. -/
noncomputable def criticalCoalitions (G : WeightedVotingGame ι) (i : ι) : Finset (Finset ι) :=
  @Finset.filter (Finset ι) (fun C ↦ G.IsCritical i C) (Classical.decPred _) Finset.univ

theorem criticalCoalitions_def (G : WeightedVotingGame ι) (i : ι) :
    G.criticalCoalitions i =
      @Finset.filter (Finset ι) (fun C ↦ G.IsCritical i C) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_criticalCoalitions {G : WeightedVotingGame ι} {i : ι}
    {C : Finset ι} : C ∈ G.criticalCoalitions i ↔ G.IsCritical i C := by
  simp only [criticalCoalitions_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A player with nonpositive weight has an empty finset of critical coalitions. -/
theorem criticalCoalitions_eq_empty_of_weights_nonpos {G : WeightedVotingGame ι} {i : ι}
    (hwi : G.weights i ≤ 0) : G.criticalCoalitions i = ∅ := by
  ext C; simp only [mem_criticalCoalitions, Finset.notMem_empty, iff_false]
  exact not_isCritical_of_weights_nonpos hwi C

/-- Number of coalitions in which player `i` is critical. -/
noncomputable def criticalCount (G : WeightedVotingGame ι) (i : ι) : ℕ :=
  (G.criticalCoalitions i).card

theorem criticalCount_def (G : WeightedVotingGame ι) (i : ι) :
    G.criticalCount i = (G.criticalCoalitions i).card := rfl

/-- Every player is critical in at most $2^{|\iota| - 1}$ coalitions. -/
theorem criticalCount_le_two_pow_card_sub_one (G : WeightedVotingGame ι) (i : ι) :
    G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) :=
  card_subset_mem_le i (G.criticalCoalitions i) fun _ hC ↦ (mem_criticalCoalitions.mp hC).mem

/-- A player with nonpositive weight has critical count $0$. -/
theorem criticalCount_eq_zero_of_weights_nonpos {G : WeightedVotingGame ι} {i : ι}
    (hwi : G.weights i ≤ 0) : G.criticalCount i = 0 := by
  rw [criticalCount_def, criticalCoalitions_eq_empty_of_weights_nonpos hwi, Finset.card_empty]

/-- Total number of critical player-coalition pairs across all players. -/
noncomputable def totalCriticalCount (G : WeightedVotingGame ι) : ℕ := ∑ i : ι, G.criticalCount i

theorem totalCriticalCount_def (G : WeightedVotingGame ι) :
    G.totalCriticalCount = ∑ i : ι, G.criticalCount i := rfl

/-- Each player's critical count is at most `G.totalCriticalCount`. -/
theorem criticalCount_le_totalCriticalCount (G : WeightedVotingGame ι) (i : ι) :
    G.criticalCount i ≤ G.totalCriticalCount :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem totalCriticalCount_pos_iff {G : WeightedVotingGame ι} :
    0 < G.totalCriticalCount ↔ ∃ i : ι, ∃ C : Finset ι, G.IsCritical i C := by
  rw [totalCriticalCount_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨i, _, hi⟩
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hi
    exact ⟨i, C, mem_criticalCoalitions.mp hC⟩
  · rintro ⟨i, C, hC⟩
    exact ⟨i, Finset.mem_univ i, Finset.card_pos.mpr ⟨C, mem_criticalCoalitions.mpr hC⟩⟩

/-- Absolute Banzhaf power index $\beta_i(G) = \gamma_i(G) / 2^{|\iota| - 1}$ of player `i`. -/
noncomputable def absBanzhafIndex (G : WeightedVotingGame ι) (i : ι) : ℝ :=
  (G.criticalCount i : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1)

theorem absBanzhafIndex_def (G : WeightedVotingGame ι) (i : ι) :
    G.absBanzhafIndex i = (G.criticalCount i : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1) := rfl

/-- The absolute Banzhaf index is nonnegative. -/
theorem absBanzhafIndex_nonneg (G : WeightedVotingGame ι) (i : ι) : 0 ≤ G.absBanzhafIndex i := by
  rw [absBanzhafIndex_def]; positivity

/-- The absolute Banzhaf index is at most $1$. -/
theorem absBanzhafIndex_le_one (G : WeightedVotingGame ι) (i : ι) : G.absBanzhafIndex i ≤ 1 := by
  rw [absBanzhafIndex_def, div_le_one (by positivity)]
  exact_mod_cast G.criticalCount_le_two_pow_card_sub_one i

/-- Dummy-player vanishing (nonpositive weight): `G.weights i ≤ 0 → G.absBanzhafIndex i = 0`. -/
theorem absBanzhafIndex_eq_zero_of_weights_nonpos {G : WeightedVotingGame ι} {i : ι}
    (hwi : G.weights i ≤ 0) : G.absBanzhafIndex i = 0 := by
  rw [absBanzhafIndex_def, criticalCount_eq_zero_of_weights_nonpos hwi, Nat.cast_zero, zero_div]

/-- Dummy-player vanishing: `G.weights i = 0 → G.absBanzhafIndex i = 0`. -/
theorem absBanzhafIndex_eq_zero_of_weights_eq_zero {G : WeightedVotingGame ι} {i : ι}
    (hwi : G.weights i = 0) : G.absBanzhafIndex i = 0 :=
  absBanzhafIndex_eq_zero_of_weights_nonpos hwi.le

/-- Sum of absolute Banzhaf indices across all players. -/
theorem sum_absBanzhafIndex_eq (G : WeightedVotingGame ι) :
    ∑ i : ι, G.absBanzhafIndex i =
      (G.totalCriticalCount : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1) := by
  simp only [absBanzhafIndex_def, ← Finset.sum_div, totalCriticalCount_def]; push_cast; rfl

/-- Normalized Banzhaf power index $\tilde{\beta}_i(G) = \gamma_i(G) / \sum_j \gamma_j(G)$ of
player `i` (returning `0` by Lean division totalization when `G.totalCriticalCount = 0`). -/
noncomputable def normBanzhafIndex (G : WeightedVotingGame ι) (i : ι) : ℝ :=
  (G.criticalCount i : ℝ) / (G.totalCriticalCount : ℝ)

theorem normBanzhafIndex_def (G : WeightedVotingGame ι) (i : ι) :
    G.normBanzhafIndex i = (G.criticalCount i : ℝ) / (G.totalCriticalCount : ℝ) := rfl

/-- When no critical pairs exist, the normalized Banzhaf index vanishes. -/
theorem normBanzhafIndex_eq_zero_of_totalCriticalCount_eq_zero {G : WeightedVotingGame ι}
    (hzero : G.totalCriticalCount = 0) (i : ι) : G.normBanzhafIndex i = 0 := by
  rw [normBanzhafIndex_def, hzero, Nat.cast_zero, div_zero]

/-- The normalized Banzhaf index is nonnegative. -/
theorem normBanzhafIndex_nonneg (G : WeightedVotingGame ι) (i : ι) : 0 ≤ G.normBanzhafIndex i := by
  rw [normBanzhafIndex_def]; positivity

/-- The normalized Banzhaf index is at most $1$. -/
theorem normBanzhafIndex_le_one (G : WeightedVotingGame ι) (i : ι) : G.normBanzhafIndex i ≤ 1 := by
  rw [normBanzhafIndex_def]; exact nat_cast_div_le_one (G.criticalCount_le_totalCriticalCount i)

/-- The normalized Banzhaf indices sum to $1$ whenever `0 < G.totalCriticalCount`. -/
theorem sum_normBanzhafIndex_eq_one {G : WeightedVotingGame ι} (hpos : 0 < G.totalCriticalCount) :
    ∑ i : ι, G.normBanzhafIndex i = 1 := by
  simp only [normBanzhafIndex_def, totalCriticalCount_def]
  exact sum_nat_cast_div_eq_one G.criticalCount hpos

/-- Ratio identity relating the normalized and absolute Banzhaf indices. -/
theorem normBanzhafIndex_eq_absBanzhafIndex_div_sum (G : WeightedVotingGame ι) (i : ι) :
    G.normBanzhafIndex i = G.absBanzhafIndex i / ∑ j : ι, G.absBanzhafIndex j := by
  simp only [normBanzhafIndex_def, absBanzhafIndex_def, totalCriticalCount_def]
  exact nat_cast_div_eq_abs_div_sum G.criticalCount (Fintype.card ι - 1) i

/-- Dummy-player vanishing for `WeightedVotingGame.normBanzhafIndex`. -/
theorem normBanzhafIndex_eq_zero_of_weights_eq_zero {G : WeightedVotingGame ι} {i : ι}
    (hwi : G.weights i = 0) : G.normBanzhafIndex i = 0 := by
  rw [normBanzhafIndex_def, criticalCount_eq_zero_of_weights_nonpos hwi.le, Nat.cast_zero,
    zero_div]

end Banzhaf

section ReindexAndScale

variable {ι κ μ : Type*}

/-- Reindex a single-quota weighted voting game along an equivalence `e : ι ≃ κ`. -/
def reindex (G : WeightedVotingGame ι) (e : ι ≃ κ) : WeightedVotingGame κ where
  weights j := G.weights (e.symm j)
  quota := G.quota

theorem reindex_def (G : WeightedVotingGame ι) (e : ι ≃ κ) :
    G.reindex e = ⟨fun j ↦ G.weights (e.symm j), G.quota⟩ := rfl

@[simp, grind =] theorem reindex_weights (G : WeightedVotingGame ι) (e : ι ≃ κ) (j : κ) :
    (G.reindex e).weights j = G.weights (e.symm j) := rfl

@[simp, grind =] theorem reindex_quota (G : WeightedVotingGame ι) (e : ι ≃ κ) :
    (G.reindex e).quota = G.quota := rfl

@[simp] theorem reindex_refl (G : WeightedVotingGame ι) : G.reindex (Equiv.refl ι) = G := by
  ext <;> rfl

theorem reindex_trans (G : WeightedVotingGame ι) (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (G.reindex e₁).reindex e₂ = G.reindex (e₁.trans e₂) := rfl

@[simp, grind =] theorem coalitionWeight_reindex_map (G : WeightedVotingGame ι) (e : ι ≃ κ)
    (C : Finset ι) : (G.reindex e).coalitionWeight (C.map e.toEmbedding) = G.coalitionWeight C := by
  simp only [coalitionWeight_def, Finset.sum_map, Equiv.coe_toEmbedding, reindex_weights,
    Equiv.symm_apply_apply]

theorem isWinning_reindex_map_iff {G : WeightedVotingGame ι} {e : ι ≃ κ} {C : Finset ι} :
    (G.reindex e).IsWinning (C.map e.toEmbedding) ↔ G.IsWinning C := by
  simp only [isWinning_iff, reindex_quota, coalitionWeight_reindex_map]

theorem isCritical_reindex_map_iff {G : WeightedVotingGame ι} {e : ι ≃ κ} {i : ι}
    {C : Finset ι} : (G.reindex e).IsCritical (e i) (C.map e.toEmbedding) ↔ G.IsCritical i C := by
  simp only [isCritical_iff, Finset.mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq,
    exists_eq_right, isWinning_reindex_map_iff, coalitionWeight_reindex_map, reindex_weights,
    Equiv.symm_apply_apply, reindex_quota]

/-- Reindexing invariance of `WeightedVotingGame.criticalCount`. -/
@[simp, grind =] theorem criticalCount_reindex [Fintype ι] [Fintype κ] (G : WeightedVotingGame ι)
    (e : ι ≃ κ) (i : ι) : (G.reindex e).criticalCount (e i) = G.criticalCount i := by
  rw [criticalCount_def, criticalCount_def]
  refine (card_map_reindex_eq e (G.criticalCoalitions i) ((G.reindex e).criticalCoalitions (e i))
    fun C ↦ ?_).symm
  simp only [mem_criticalCoalitions, isCritical_reindex_map_iff]

/-- Reindexing invariance of `WeightedVotingGame.totalCriticalCount`. -/
@[simp, grind =] theorem totalCriticalCount_reindex [Fintype ι] [Fintype κ]
    (G : WeightedVotingGame ι) (e : ι ≃ κ) :
    (G.reindex e).totalCriticalCount = G.totalCriticalCount :=
  sum_nat_equiv e G.criticalCount (G.reindex e).criticalCount (G.criticalCount_reindex e)

/-- Reindexing invariance of `WeightedVotingGame.absBanzhafIndex`. -/
@[simp, grind =] theorem absBanzhafIndex_reindex [Fintype ι] [Fintype κ]
    (G : WeightedVotingGame ι) (e : ι ≃ κ) (i : ι) :
    (G.reindex e).absBanzhafIndex (e i) = G.absBanzhafIndex i := by
  simp only [absBanzhafIndex_def, criticalCount_reindex, Fintype.card_congr e]

/-- Reindexing invariance of `WeightedVotingGame.normBanzhafIndex`. -/
@[simp, grind =] theorem normBanzhafIndex_reindex [Fintype ι] [Fintype κ]
    (G : WeightedVotingGame ι) (e : ι ≃ κ) (i : ι) :
    (G.reindex e).normBanzhafIndex (e i) = G.normBanzhafIndex i := by
  simp only [normBanzhafIndex_def, criticalCount_reindex, totalCriticalCount_reindex]

/-- Symmetry: two players with equal weights have equal absolute Banzhaf indices. -/
theorem absBanzhafIndex_eq_of_weights_eq [Fintype ι] (G : WeightedVotingGame ι) {i j : ι}
    (hij : G.weights i = G.weights j) : G.absBanzhafIndex i = G.absBanzhafIndex j := by
  classical
  have hgame : G.reindex (Equiv.swap i j) = G := by
    ext k
    · simp only [reindex_weights, Equiv.symm_swap]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    · rfl
  have h := G.absBanzhafIndex_reindex (Equiv.swap i j) i
  rw [hgame, Equiv.swap_apply_left] at h; exact h.symm

/-- Scalar scaling of a single-quota weighted voting game by `c : ℝ`. -/
def scale (G : WeightedVotingGame ι) (c : ℝ) : WeightedVotingGame ι where
  weights i := c * G.weights i
  quota := c * G.quota

theorem scale_def (G : WeightedVotingGame ι) (c : ℝ) :
    G.scale c = ⟨fun i ↦ c * G.weights i, c * G.quota⟩ := rfl

@[simp, grind =] theorem scale_weights (G : WeightedVotingGame ι) (c : ℝ) (i : ι) :
    (G.scale c).weights i = c * G.weights i := rfl

@[simp, grind =] theorem scale_quota (G : WeightedVotingGame ι) (c : ℝ) :
    (G.scale c).quota = c * G.quota := rfl

@[simp, grind =] theorem coalitionWeight_scale (G : WeightedVotingGame ι) (c : ℝ) (C : Finset ι) :
    (G.scale c).coalitionWeight C = c * G.coalitionWeight C := by
  simp only [coalitionWeight_def, scale_weights, Finset.mul_sum]

theorem isWinning_scale_iff {G : WeightedVotingGame ι} {c : ℝ} (hc : 0 < c) {C : Finset ι} :
    (G.scale c).IsWinning C ↔ G.IsWinning C := by
  simp only [isWinning_iff, scale_quota, coalitionWeight_scale, mul_le_mul_iff_right₀ hc]

theorem isCritical_scale_iff {G : WeightedVotingGame ι} {c : ℝ} (hc : 0 < c) {i : ι}
    {C : Finset ι} : (G.scale c).IsCritical i C ↔ G.IsCritical i C := by
  simp only [isCritical_iff, isWinning_scale_iff hc, coalitionWeight_scale, scale_weights,
    scale_quota, ← mul_sub, mul_lt_mul_iff_right₀ hc]

/-- Positive scaling preserves critical counts in a single-quota game. -/
theorem criticalCount_scale [Fintype ι] {G : WeightedVotingGame ι} {c : ℝ} (hc : 0 < c) (i : ι) :
    (G.scale c).criticalCount i = G.criticalCount i := by
  rw [criticalCount_def, criticalCount_def]
  congr 1; ext C; simp only [mem_criticalCoalitions, isCritical_scale_iff hc]

/-- Positive scaling preserves total critical count in a single-quota game. -/
theorem totalCriticalCount_scale [Fintype ι] {G : WeightedVotingGame ι} {c : ℝ} (hc : 0 < c) :
    (G.scale c).totalCriticalCount = G.totalCriticalCount := by
  simp only [totalCriticalCount_def, criticalCount_scale hc]

/-- Positive scaling invariance of `WeightedVotingGame.absBanzhafIndex`. -/
theorem absBanzhafIndex_scale [Fintype ι] {G : WeightedVotingGame ι} {c : ℝ} (hc : 0 < c)
    (i : ι) : (G.scale c).absBanzhafIndex i = G.absBanzhafIndex i := by
  simp only [absBanzhafIndex_def, criticalCount_scale hc]

/-- Positive scaling invariance of `WeightedVotingGame.normBanzhafIndex`. -/
theorem normBanzhafIndex_scale [Fintype ι] {G : WeightedVotingGame ι} {c : ℝ} (hc : 0 < c)
    (i : ι) : (G.scale c).normBanzhafIndex i = G.normBanzhafIndex i := by
  simp only [normBanzhafIndex_def, criticalCount_scale hc, totalCriticalCount_scale hc]

end ReindexAndScale

end WeightedVotingGame

end SingleQuota

section MultiQuota

/-- A multi-quota weighted voting game with `k` simultaneous voting criteria over player index
type `ι`, specified by weight vectors `weights : ι → Fin k → ℝ` and quota vector
`quota : Fin k → ℝ`. -/
@[ext]
structure MultiWeightedVotingGame (ι : Type*) (k : ℕ) where
  /-- Weight vector assigned to each player $i \in \iota$ across the $k$ criteria. -/
  weights : ι → Fin k → ℝ
  /-- Quota vector across the $k$ criteria required for a coalition to win. -/
  quota : Fin k → ℝ

namespace MultiWeightedVotingGame

section Core

variable {ι : Type*} {k : ℕ}

/-- Total voting weight $\sum_{i \in C} w_{i, r}$ of coalition `C` in coordinate `r : Fin k`. -/
def coalitionWeight (G : MultiWeightedVotingGame ι k) (C : Finset ι) (r : Fin k) : ℝ :=
  ∑ i ∈ C, G.weights i r

theorem coalitionWeight_def (G : MultiWeightedVotingGame ι k) (C : Finset ι) (r : Fin k) :
    G.coalitionWeight C r = ∑ i ∈ C, G.weights i r := rfl

@[simp, grind =] theorem coalitionWeight_empty (G : MultiWeightedVotingGame ι k) (r : Fin k) :
    G.coalitionWeight ∅ r = 0 := Finset.sum_empty

@[simp, grind =] theorem coalitionWeight_singleton (G : MultiWeightedVotingGame ι k) (i : ι)
    (r : Fin k) : G.coalitionWeight {i} r = G.weights i r :=
  Finset.sum_singleton (fun j ↦ G.weights j r) i

theorem coalitionWeight_insert [DecidableEq ι] (G : MultiWeightedVotingGame ι k) {i : ι}
    {C : Finset ι} (hi : i ∉ C) (r : Fin k) :
    G.coalitionWeight (insert i C) r = G.weights i r + G.coalitionWeight C r :=
  Finset.sum_insert hi

theorem coalitionWeight_erase [DecidableEq ι] (G : MultiWeightedVotingGame ι k) {i : ι}
    {C : Finset ι} (hi : i ∈ C) (r : Fin k) :
    G.coalitionWeight (C.erase i) r = G.coalitionWeight C r - G.weights i r := by
  simpa only [coalitionWeight_def] using Finset.sum_erase_eq_sub hi

/-- Coordinatewise coalition weight is monotone under inclusion when weights are nonnegative. -/
theorem coalitionWeight_mono (G : MultiWeightedVotingGame ι k) {C D : Finset ι} (hCD : C ⊆ D)
    (hw : ∀ i ∈ D, ∀ r : Fin k, 0 ≤ G.weights i r) (r : Fin k) :
    G.coalitionWeight C r ≤ G.coalitionWeight D r :=
  Finset.sum_le_sum_of_subset_of_nonneg hCD fun i hi _ ↦ hw i hi r

/-- Coalition `C` is winning in a multi-quota game `G` if it meets every quota coordinate `r`. -/
def IsWinning (G : MultiWeightedVotingGame ι k) (C : Finset ι) : Prop :=
  ∀ r : Fin k, G.quota r ≤ G.coalitionWeight C r

theorem isWinning_def (G : MultiWeightedVotingGame ι k) (C : Finset ι) :
    G.IsWinning C = (∀ r : Fin k, G.quota r ≤ G.coalitionWeight C r) := rfl

@[simp, grind =] theorem isWinning_iff {G : MultiWeightedVotingGame ι k} {C : Finset ι} :
    G.IsWinning C ↔ ∀ r : Fin k, G.quota r ≤ G.coalitionWeight C r := Iff.rfl

/-- Monotonicity of winning coalitions under inclusion for nonnegative weights. -/
theorem IsWinning.mono {G : MultiWeightedVotingGame ι k} {C D : Finset ι} (hC : G.IsWinning C)
    (hCD : C ⊆ D) (hw : ∀ i ∈ D, ∀ r : Fin k, 0 ≤ G.weights i r) : G.IsWinning D :=
  fun r ↦ (hC r).trans (G.coalitionWeight_mono hCD hw r)

/-- Player `i` is critical in coalition `C` of a multi-quota game `G` if `i ∈ C`, `C` is
winning, and removing `i` causes at least one quota criterion `r : Fin k` to fail. -/
def IsCritical (G : MultiWeightedVotingGame ι k) (i : ι) (C : Finset ι) : Prop :=
  i ∈ C ∧ G.IsWinning C ∧ ∃ r : Fin k, G.coalitionWeight C r - G.weights i r < G.quota r

theorem isCritical_def (G : MultiWeightedVotingGame ι k) (i : ι) (C : Finset ι) :
    G.IsCritical i C =
      (i ∈ C ∧ G.IsWinning C ∧ ∃ r : Fin k, G.coalitionWeight C r - G.weights i r < G.quota r) :=
  rfl

@[simp, grind =] theorem isCritical_iff {G : MultiWeightedVotingGame ι k} {i : ι} {C : Finset ι} :
    G.IsCritical i C ↔
      i ∈ C ∧ G.IsWinning C ∧ ∃ r : Fin k, G.coalitionWeight C r - G.weights i r < G.quota r :=
  Iff.rfl

/-- Under decidable equality, `i` is critical in `C` iff `i ∈ C`, `C` wins, and `C.erase i`
does not win. -/
theorem isCritical_iff_erase [DecidableEq ι] {G : MultiWeightedVotingGame ι k} {i : ι}
    {C : Finset ι} : G.IsCritical i C ↔ i ∈ C ∧ G.IsWinning C ∧ ¬ G.IsWinning (C.erase i) := by
  simp only [isCritical_iff, isWinning_iff, not_forall, not_le]
  refine and_congr_right fun hi ↦ and_congr_right fun _ ↦ exists_congr fun r ↦ ?_
  rw [G.coalitionWeight_erase hi r]

theorem IsCritical.mem {G : MultiWeightedVotingGame ι k} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : i ∈ C := h.1

theorem IsCritical.isWinning {G : MultiWeightedVotingGame ι k} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : G.IsWinning C := h.2.1

/-- Every critical player in a multi-quota game has positive weight in some coordinate. -/
theorem IsCritical.exists_weights_pos {G : MultiWeightedVotingGame ι k} {i : ι} {C : Finset ι}
    (h : G.IsCritical i C) : ∃ r : Fin k, 0 < G.weights i r := by
  obtain ⟨r, hr⟩ := h.2.2; have hw := h.isWinning r; exact ⟨r, by linarith⟩

/-- A player with nonpositive weights in all coordinates is never critical. -/
theorem not_isCritical_of_weights_nonpos {G : MultiWeightedVotingGame ι k} {i : ι}
    (hwi : ∀ r : Fin k, G.weights i r ≤ 0) (C : Finset ι) : ¬ G.IsCritical i C := by
  intro h; obtain ⟨r, hr⟩ := h.exists_weights_pos; exact absurd hr (not_lt_of_ge (hwi r))

end Core

section Banzhaf

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Finset of coalitions in which player `i` is critical in a multi-quota game. -/
noncomputable def criticalCoalitions (G : MultiWeightedVotingGame ι k) (i : ι) :
    Finset (Finset ι) :=
  @Finset.filter (Finset ι) (fun C ↦ G.IsCritical i C) (Classical.decPred _) Finset.univ

theorem criticalCoalitions_def (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.criticalCoalitions i =
      @Finset.filter (Finset ι) (fun C ↦ G.IsCritical i C) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_criticalCoalitions {G : MultiWeightedVotingGame ι k} {i : ι}
    {C : Finset ι} : C ∈ G.criticalCoalitions i ↔ G.IsCritical i C := by
  simp only [criticalCoalitions_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A player with nonpositive weight vector has no critical coalitions. -/
theorem criticalCoalitions_eq_empty_of_weights_nonpos {G : MultiWeightedVotingGame ι k} {i : ι}
    (hwi : ∀ r : Fin k, G.weights i r ≤ 0) : G.criticalCoalitions i = ∅ := by
  ext C; simp only [mem_criticalCoalitions, Finset.notMem_empty, iff_false]
  exact not_isCritical_of_weights_nonpos hwi C

/-- Number of coalitions in which player `i` is critical in a multi-quota game. -/
noncomputable def criticalCount (G : MultiWeightedVotingGame ι k) (i : ι) : ℕ :=
  (G.criticalCoalitions i).card

theorem criticalCount_def (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.criticalCount i = (G.criticalCoalitions i).card := rfl

/-- Every player is critical in at most $2^{|\iota| - 1}$ coalitions in a multi-quota game. -/
theorem criticalCount_le_two_pow_card_sub_one (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.criticalCount i ≤ 2 ^ (Fintype.card ι - 1) :=
  card_subset_mem_le i (G.criticalCoalitions i) fun _ hC ↦ (mem_criticalCoalitions.mp hC).mem

/-- A player with nonpositive weight vector has critical count $0$. -/
theorem criticalCount_eq_zero_of_weights_nonpos {G : MultiWeightedVotingGame ι k} {i : ι}
    (hwi : ∀ r : Fin k, G.weights i r ≤ 0) : G.criticalCount i = 0 := by
  rw [criticalCount_def, criticalCoalitions_eq_empty_of_weights_nonpos hwi, Finset.card_empty]

/-- Total number of critical player-coalition pairs across all players in a multi-quota game. -/
noncomputable def totalCriticalCount (G : MultiWeightedVotingGame ι k) : ℕ :=
  ∑ i : ι, G.criticalCount i

theorem totalCriticalCount_def (G : MultiWeightedVotingGame ι k) :
    G.totalCriticalCount = ∑ i : ι, G.criticalCount i := rfl

/-- Each player's critical count is at most `G.totalCriticalCount`. -/
theorem criticalCount_le_totalCriticalCount (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.criticalCount i ≤ G.totalCriticalCount :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem totalCriticalCount_pos_iff {G : MultiWeightedVotingGame ι k} :
    0 < G.totalCriticalCount ↔ ∃ i : ι, ∃ C : Finset ι, G.IsCritical i C := by
  rw [totalCriticalCount_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨i, _, hi⟩
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hi
    exact ⟨i, C, mem_criticalCoalitions.mp hC⟩
  · rintro ⟨i, C, hC⟩
    exact ⟨i, Finset.mem_univ i, Finset.card_pos.mpr ⟨C, mem_criticalCoalitions.mpr hC⟩⟩

/-- Absolute Banzhaf power index $\beta_i(G) = \gamma_i(G) / 2^{|\iota| - 1}$ in a multi-quota
game. -/
noncomputable def absBanzhafIndex (G : MultiWeightedVotingGame ι k) (i : ι) : ℝ :=
  (G.criticalCount i : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1)

theorem absBanzhafIndex_def (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.absBanzhafIndex i = (G.criticalCount i : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1) := rfl

/-- The absolute Banzhaf index of a multi-quota game is nonnegative. -/
theorem absBanzhafIndex_nonneg (G : MultiWeightedVotingGame ι k) (i : ι) :
    0 ≤ G.absBanzhafIndex i := by
  rw [absBanzhafIndex_def]; positivity

/-- The absolute Banzhaf index of a multi-quota game is at most $1$. -/
theorem absBanzhafIndex_le_one (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.absBanzhafIndex i ≤ 1 := by
  rw [absBanzhafIndex_def, div_le_one (by positivity)]
  exact_mod_cast G.criticalCount_le_two_pow_card_sub_one i

/-- Dummy-player vanishing (nonpositive weight vector) in a multi-quota game. -/
theorem absBanzhafIndex_eq_zero_of_weights_nonpos {G : MultiWeightedVotingGame ι k} {i : ι}
    (hwi : ∀ r : Fin k, G.weights i r ≤ 0) : G.absBanzhafIndex i = 0 := by
  rw [absBanzhafIndex_def, criticalCount_eq_zero_of_weights_nonpos hwi, Nat.cast_zero, zero_div]

/-- Dummy-player vanishing in a multi-quota game: `G.weights i = 0 → G.absBanzhafIndex i = 0`. -/
theorem absBanzhafIndex_eq_zero_of_weights_eq_zero {G : MultiWeightedVotingGame ι k} {i : ι}
    (hwi : G.weights i = 0) : G.absBanzhafIndex i = 0 :=
  absBanzhafIndex_eq_zero_of_weights_nonpos fun r ↦ by rw [hwi, Pi.zero_apply]

/-- Sum of absolute Banzhaf indices across all players in a multi-quota game. -/
theorem sum_absBanzhafIndex_eq (G : MultiWeightedVotingGame ι k) :
    ∑ i : ι, G.absBanzhafIndex i =
      (G.totalCriticalCount : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1) := by
  simp only [absBanzhafIndex_def, ← Finset.sum_div, totalCriticalCount_def]; push_cast; rfl

/-- Normalized Banzhaf power index $\tilde{\beta}_i(G) = \gamma_i(G) / \sum_j \gamma_j(G)$ in a
multi-quota game (returning `0` by Lean division totalization when `G.totalCriticalCount = 0`). -/
noncomputable def normBanzhafIndex (G : MultiWeightedVotingGame ι k) (i : ι) : ℝ :=
  (G.criticalCount i : ℝ) / (G.totalCriticalCount : ℝ)

theorem normBanzhafIndex_def (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.normBanzhafIndex i = (G.criticalCount i : ℝ) / (G.totalCriticalCount : ℝ) := rfl

/-- When no critical pairs exist in a multi-quota game, the normalized index vanishes. -/
theorem normBanzhafIndex_eq_zero_of_totalCriticalCount_eq_zero {G : MultiWeightedVotingGame ι k}
    (hzero : G.totalCriticalCount = 0) (i : ι) : G.normBanzhafIndex i = 0 := by
  rw [normBanzhafIndex_def, hzero, Nat.cast_zero, div_zero]

/-- The normalized Banzhaf index of a multi-quota game is nonnegative. -/
theorem normBanzhafIndex_nonneg (G : MultiWeightedVotingGame ι k) (i : ι) :
    0 ≤ G.normBanzhafIndex i := by
  rw [normBanzhafIndex_def]; positivity

/-- The normalized Banzhaf index of a multi-quota game is at most $1$. -/
theorem normBanzhafIndex_le_one (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.normBanzhafIndex i ≤ 1 := by
  rw [normBanzhafIndex_def]; exact nat_cast_div_le_one (G.criticalCount_le_totalCriticalCount i)

/-- The normalized Banzhaf indices of a multi-quota game sum to $1$ whenever
`0 < G.totalCriticalCount`. -/
theorem sum_normBanzhafIndex_eq_one {G : MultiWeightedVotingGame ι k}
    (hpos : 0 < G.totalCriticalCount) : ∑ i : ι, G.normBanzhafIndex i = 1 := by
  simp only [normBanzhafIndex_def, totalCriticalCount_def]
  exact sum_nat_cast_div_eq_one G.criticalCount hpos

/-- Ratio identity relating normalized and absolute Banzhaf indices in a multi-quota game. -/
theorem normBanzhafIndex_eq_absBanzhafIndex_div_sum (G : MultiWeightedVotingGame ι k) (i : ι) :
    G.normBanzhafIndex i = G.absBanzhafIndex i / ∑ j : ι, G.absBanzhafIndex j := by
  simp only [normBanzhafIndex_def, absBanzhafIndex_def, totalCriticalCount_def]
  exact nat_cast_div_eq_abs_div_sum G.criticalCount (Fintype.card ι - 1) i

/-- Dummy-player vanishing for `MultiWeightedVotingGame.normBanzhafIndex`. -/
theorem normBanzhafIndex_eq_zero_of_weights_eq_zero {G : MultiWeightedVotingGame ι k} {i : ι}
    (hwi : G.weights i = 0) : G.normBanzhafIndex i = 0 := by
  rw [normBanzhafIndex_def,
    criticalCount_eq_zero_of_weights_nonpos (fun r ↦ by rw [hwi, Pi.zero_apply]),
    Nat.cast_zero, zero_div]

end Banzhaf

section ReindexAndScale

variable {ι κ μ : Type*} {k : ℕ}

/-- Reindex a multi-quota weighted voting game along an equivalence `e : ι ≃ κ`. -/
def reindex (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) : MultiWeightedVotingGame κ k where
  weights j r := G.weights (e.symm j) r
  quota := G.quota

theorem reindex_def (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) :
    G.reindex e = ⟨fun j r ↦ G.weights (e.symm j) r, G.quota⟩ := rfl

@[simp, grind =] theorem reindex_weights (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) (j : κ)
    (r : Fin k) : (G.reindex e).weights j r = G.weights (e.symm j) r := rfl

@[simp, grind =] theorem reindex_quota (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ)
    (r : Fin k) : (G.reindex e).quota r = G.quota r := rfl

@[simp] theorem reindex_refl (G : MultiWeightedVotingGame ι k) :
    G.reindex (Equiv.refl ι) = G := by ext <;> rfl

theorem reindex_trans (G : MultiWeightedVotingGame ι k) (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (G.reindex e₁).reindex e₂ = G.reindex (e₁.trans e₂) := rfl

@[simp, grind =] theorem coalitionWeight_reindex_map (G : MultiWeightedVotingGame ι k)
    (e : ι ≃ κ) (C : Finset ι) (r : Fin k) :
    (G.reindex e).coalitionWeight (C.map e.toEmbedding) r = G.coalitionWeight C r := by
  simp only [coalitionWeight_def, Finset.sum_map, Equiv.coe_toEmbedding, reindex_weights,
    Equiv.symm_apply_apply]

theorem isWinning_reindex_map_iff {G : MultiWeightedVotingGame ι k} {e : ι ≃ κ} {C : Finset ι} :
    (G.reindex e).IsWinning (C.map e.toEmbedding) ↔ G.IsWinning C := by
  simp only [isWinning_iff, reindex_quota, coalitionWeight_reindex_map]

theorem isCritical_reindex_map_iff {G : MultiWeightedVotingGame ι k} {e : ι ≃ κ} {i : ι}
    {C : Finset ι} : (G.reindex e).IsCritical (e i) (C.map e.toEmbedding) ↔ G.IsCritical i C := by
  simp only [isCritical_iff, Finset.mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq,
    exists_eq_right, isWinning_reindex_map_iff, coalitionWeight_reindex_map, reindex_weights,
    Equiv.symm_apply_apply, reindex_quota]

/-- Reindexing invariance of `MultiWeightedVotingGame.criticalCount`. -/
@[simp, grind =] theorem criticalCount_reindex [Fintype ι] [Fintype κ]
    (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) (i : ι) :
    (G.reindex e).criticalCount (e i) = G.criticalCount i := by
  rw [criticalCount_def, criticalCount_def]
  refine (card_map_reindex_eq e (G.criticalCoalitions i) ((G.reindex e).criticalCoalitions (e i))
    fun C ↦ ?_).symm
  simp only [mem_criticalCoalitions, isCritical_reindex_map_iff]

/-- Reindexing invariance of `MultiWeightedVotingGame.totalCriticalCount`. -/
@[simp, grind =] theorem totalCriticalCount_reindex [Fintype ι] [Fintype κ]
    (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) :
    (G.reindex e).totalCriticalCount = G.totalCriticalCount :=
  sum_nat_equiv e G.criticalCount (G.reindex e).criticalCount (G.criticalCount_reindex e)

/-- Reindexing invariance of `MultiWeightedVotingGame.absBanzhafIndex`. -/
@[simp, grind =] theorem absBanzhafIndex_reindex [Fintype ι] [Fintype κ]
    (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) (i : ι) :
    (G.reindex e).absBanzhafIndex (e i) = G.absBanzhafIndex i := by
  simp only [absBanzhafIndex_def, criticalCount_reindex, Fintype.card_congr e]

/-- Reindexing invariance of `MultiWeightedVotingGame.normBanzhafIndex`. -/
@[simp, grind =] theorem normBanzhafIndex_reindex [Fintype ι] [Fintype κ]
    (G : MultiWeightedVotingGame ι k) (e : ι ≃ κ) (i : ι) :
    (G.reindex e).normBanzhafIndex (e i) = G.normBanzhafIndex i := by
  simp only [normBanzhafIndex_def, criticalCount_reindex, totalCriticalCount_reindex]

/-- Symmetry: two players with identical weight vectors have equal absolute Banzhaf indices. -/
theorem absBanzhafIndex_eq_of_weights_eq [Fintype ι] (G : MultiWeightedVotingGame ι k) {i j : ι}
    (hij : G.weights i = G.weights j) : G.absBanzhafIndex i = G.absBanzhafIndex j := by
  classical
  have hgame : G.reindex (Equiv.swap i j) = G := by
    ext m r
    · simp only [reindex_weights, Equiv.symm_swap]
      by_cases hmi : m = i
      · subst hmi; simp [hij]
      · by_cases hmj : m = j
        · subst hmj; simp [hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
    · rfl
  have h := G.absBanzhafIndex_reindex (Equiv.swap i j) i
  rw [hgame, Equiv.swap_apply_left] at h; exact h.symm

/-- Coordinatewise scaling of a multi-quota weighted voting game by `c : Fin k → ℝ`. -/
def scaleVec (G : MultiWeightedVotingGame ι k) (c : Fin k → ℝ) : MultiWeightedVotingGame ι k where
  weights i r := c r * G.weights i r
  quota r := c r * G.quota r

theorem scaleVec_def (G : MultiWeightedVotingGame ι k) (c : Fin k → ℝ) :
    G.scaleVec c = ⟨fun i r ↦ c r * G.weights i r, fun r ↦ c r * G.quota r⟩ := rfl

@[simp, grind =] theorem scaleVec_weights (G : MultiWeightedVotingGame ι k) (c : Fin k → ℝ)
    (i : ι) (r : Fin k) : (G.scaleVec c).weights i r = c r * G.weights i r := rfl

@[simp, grind =] theorem scaleVec_quota (G : MultiWeightedVotingGame ι k) (c : Fin k → ℝ)
    (r : Fin k) : (G.scaleVec c).quota r = c r * G.quota r := rfl

@[simp, grind =] theorem coalitionWeight_scaleVec (G : MultiWeightedVotingGame ι k)
    (c : Fin k → ℝ) (C : Finset ι) (r : Fin k) :
    (G.scaleVec c).coalitionWeight C r = c r * G.coalitionWeight C r := by
  simp only [coalitionWeight_def, scaleVec_weights, Finset.mul_sum]

theorem isWinning_scaleVec_iff {G : MultiWeightedVotingGame ι k} {c : Fin k → ℝ}
    (hc : ∀ r : Fin k, 0 < c r) {C : Finset ι} : (G.scaleVec c).IsWinning C ↔ G.IsWinning C := by
  simp only [isWinning_iff, scaleVec_quota, coalitionWeight_scaleVec]
  exact forall_congr' fun r ↦ mul_le_mul_iff_right₀ (hc r)

theorem isCritical_scaleVec_iff {G : MultiWeightedVotingGame ι k} {c : Fin k → ℝ}
    (hc : ∀ r : Fin k, 0 < c r) {i : ι} {C : Finset ι} :
    (G.scaleVec c).IsCritical i C ↔ G.IsCritical i C := by
  simp only [isCritical_iff, isWinning_scaleVec_iff hc, coalitionWeight_scaleVec, scaleVec_weights,
    scaleVec_quota]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun r ↦ ?_
  rw [← mul_sub, mul_lt_mul_iff_right₀ (hc r)]

/-- Coordinatewise positive scaling preserves critical counts in a multi-quota game. -/
theorem criticalCount_scaleVec [Fintype ι] {G : MultiWeightedVotingGame ι k} {c : Fin k → ℝ}
    (hc : ∀ r : Fin k, 0 < c r) (i : ι) : (G.scaleVec c).criticalCount i = G.criticalCount i := by
  rw [criticalCount_def, criticalCount_def]
  congr 1; ext C; simp only [mem_criticalCoalitions, isCritical_scaleVec_iff hc]

/-- Coordinatewise positive scaling preserves total critical count in a multi-quota game. -/
theorem totalCriticalCount_scaleVec [Fintype ι] {G : MultiWeightedVotingGame ι k} {c : Fin k → ℝ}
    (hc : ∀ r : Fin k, 0 < c r) :
    (G.scaleVec c).totalCriticalCount = G.totalCriticalCount := by
  simp only [totalCriticalCount_def, criticalCount_scaleVec hc]

/-- Coordinatewise positive scaling invariance of `MultiWeightedVotingGame.absBanzhafIndex`. -/
theorem absBanzhafIndex_scaleVec [Fintype ι] {G : MultiWeightedVotingGame ι k} {c : Fin k → ℝ}
    (hc : ∀ r : Fin k, 0 < c r) (i : ι) :
    (G.scaleVec c).absBanzhafIndex i = G.absBanzhafIndex i := by
  simp only [absBanzhafIndex_def, criticalCount_scaleVec hc]

/-- Coordinatewise positive scaling invariance of `MultiWeightedVotingGame.normBanzhafIndex`. -/
theorem normBanzhafIndex_scaleVec [Fintype ι] {G : MultiWeightedVotingGame ι k} {c : Fin k → ℝ}
    (hc : ∀ r : Fin k, 0 < c r) (i : ι) :
    (G.scaleVec c).normBanzhafIndex i = G.normBanzhafIndex i := by
  simp only [normBanzhafIndex_def, criticalCount_scaleVec hc, totalCriticalCount_scaleVec hc]

/-- Uniform scalar scaling of a multi-quota weighted voting game by `c : ℝ`. -/
def scale (G : MultiWeightedVotingGame ι k) (c : ℝ) : MultiWeightedVotingGame ι k :=
  G.scaleVec fun _ ↦ c

theorem scale_def (G : MultiWeightedVotingGame ι k) (c : ℝ) :
    G.scale c = G.scaleVec (fun _ ↦ c) := rfl

@[simp, grind =] theorem scale_weights (G : MultiWeightedVotingGame ι k) (c : ℝ) (i : ι)
    (r : Fin k) : (G.scale c).weights i r = c * G.weights i r := rfl

@[simp, grind =] theorem scale_quota (G : MultiWeightedVotingGame ι k) (c : ℝ) (r : Fin k) :
    (G.scale c).quota r = c * G.quota r := rfl

/-- Uniform positive scaling invariance of `MultiWeightedVotingGame.absBanzhafIndex`. -/
theorem absBanzhafIndex_scale [Fintype ι] {G : MultiWeightedVotingGame ι k} {c : ℝ} (hc : 0 < c)
    (i : ι) : (G.scale c).absBanzhafIndex i = G.absBanzhafIndex i :=
  absBanzhafIndex_scaleVec (fun _ ↦ hc) i

/-- Uniform positive scaling invariance of `MultiWeightedVotingGame.normBanzhafIndex`. -/
theorem normBanzhafIndex_scale [Fintype ι] {G : MultiWeightedVotingGame ι k} {c : ℝ} (hc : 0 < c)
    (i : ι) : (G.scale c).normBanzhafIndex i = G.normBanzhafIndex i :=
  normBanzhafIndex_scaleVec (fun _ ↦ hc) i

end ReindexAndScale

end MultiWeightedVotingGame

end MultiQuota

section SingleToMultiEquiv

variable {ι : Type*}

/-- Embed a single-quota weighted voting game as a $1$-quota multi-weighted voting game. -/
def WeightedVotingGame.toMulti (G : WeightedVotingGame ι) : MultiWeightedVotingGame ι 1 where
  weights i _ := G.weights i
  quota _ := G.quota

theorem WeightedVotingGame.toMulti_def (G : WeightedVotingGame ι) :
    G.toMulti = ⟨fun i _ ↦ G.weights i, fun _ ↦ G.quota⟩ := rfl

@[simp, grind =] theorem WeightedVotingGame.toMulti_weights (G : WeightedVotingGame ι) (i : ι)
    (r : Fin 1) : G.toMulti.weights i r = G.weights i := rfl

@[simp, grind =] theorem WeightedVotingGame.toMulti_quota (G : WeightedVotingGame ι)
    (r : Fin 1) : G.toMulti.quota r = G.quota := rfl

@[simp, grind =] theorem WeightedVotingGame.coalitionWeight_toMulti (G : WeightedVotingGame ι)
    (C : Finset ι) (r : Fin 1) : G.toMulti.coalitionWeight C r = G.coalitionWeight C := rfl

/-- `G.toMulti` has the exact same winning coalitions as `G`. -/
theorem WeightedVotingGame.isWinning_toMulti_iff {G : WeightedVotingGame ι} {C : Finset ι} :
    G.toMulti.IsWinning C ↔ G.IsWinning C := by
  simp only [MultiWeightedVotingGame.isWinning_iff, WeightedVotingGame.toMulti_quota,
    WeightedVotingGame.coalitionWeight_toMulti, WeightedVotingGame.isWinning_iff,
    Fin.forall_fin_one]

/-- `G.toMulti` has the exact same critical pairs as `G`. -/
theorem WeightedVotingGame.isCritical_toMulti_iff {G : WeightedVotingGame ι} {i : ι}
    {C : Finset ι} : G.toMulti.IsCritical i C ↔ G.IsCritical i C := by
  simp only [MultiWeightedVotingGame.isCritical_iff, WeightedVotingGame.isWinning_toMulti_iff,
    WeightedVotingGame.coalitionWeight_toMulti, WeightedVotingGame.toMulti_weights,
    WeightedVotingGame.toMulti_quota, Fin.exists_fin_one, WeightedVotingGame.isCritical_iff]

@[simp, grind =] theorem WeightedVotingGame.criticalCoalitions_toMulti [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) :
    G.toMulti.criticalCoalitions i = G.criticalCoalitions i := by
  ext C; simp only [MultiWeightedVotingGame.mem_criticalCoalitions,
    WeightedVotingGame.isCritical_toMulti_iff, WeightedVotingGame.mem_criticalCoalitions]

@[simp, grind =] theorem WeightedVotingGame.criticalCount_toMulti [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) : G.toMulti.criticalCount i = G.criticalCount i := by
  rw [MultiWeightedVotingGame.criticalCount_def, WeightedVotingGame.criticalCoalitions_toMulti,
    WeightedVotingGame.criticalCount_def]

@[simp, grind =] theorem WeightedVotingGame.totalCriticalCount_toMulti [Fintype ι]
    (G : WeightedVotingGame ι) : G.toMulti.totalCriticalCount = G.totalCriticalCount := by
  simp only [MultiWeightedVotingGame.totalCriticalCount_def,
    WeightedVotingGame.criticalCount_toMulti, WeightedVotingGame.totalCriticalCount_def]

/-- `WeightedVotingGame.toMulti` preserves the absolute Banzhaf index. -/
@[simp, grind =] theorem WeightedVotingGame.absBanzhafIndex_toMulti [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) : G.toMulti.absBanzhafIndex i = G.absBanzhafIndex i := by
  simp only [MultiWeightedVotingGame.absBanzhafIndex_def,
    WeightedVotingGame.criticalCount_toMulti, WeightedVotingGame.absBanzhafIndex_def]

/-- `WeightedVotingGame.toMulti` preserves the normalized Banzhaf index. -/
@[simp, grind =] theorem WeightedVotingGame.normBanzhafIndex_toMulti [Fintype ι]
    (G : WeightedVotingGame ι) (i : ι) :
    G.toMulti.normBanzhafIndex i = G.normBanzhafIndex i := by
  simp only [MultiWeightedVotingGame.normBanzhafIndex_def,
    WeightedVotingGame.criticalCount_toMulti, WeightedVotingGame.totalCriticalCount_toMulti,
    WeightedVotingGame.normBanzhafIndex_def]

theorem WeightedVotingGame.toMulti_reindex {κ : Type*} (G : WeightedVotingGame ι) (e : ι ≃ κ) :
    (G.reindex e).toMulti = G.toMulti.reindex e := rfl

theorem WeightedVotingGame.toMulti_scale (G : WeightedVotingGame ι) (c : ℝ) :
    (G.scale c).toMulti = G.toMulti.scale c := rfl

/-- Project a $1$-quota multi-weighted voting game to a single-quota weighted voting game. -/
def MultiWeightedVotingGame.toSingle (G : MultiWeightedVotingGame ι 1) : WeightedVotingGame ι where
  weights i := G.weights i 0
  quota := G.quota 0

theorem MultiWeightedVotingGame.toSingle_def (G : MultiWeightedVotingGame ι 1) :
    G.toSingle = ⟨fun i ↦ G.weights i 0, G.quota 0⟩ := rfl

@[simp, grind =] theorem MultiWeightedVotingGame.toSingle_weights (G : MultiWeightedVotingGame ι 1)
    (i : ι) : G.toSingle.weights i = G.weights i 0 := rfl

@[simp, grind =] theorem MultiWeightedVotingGame.toSingle_quota (G : MultiWeightedVotingGame ι 1) :
    G.toSingle.quota = G.quota 0 := rfl

/-- Canonical equivalence between single-quota weighted voting games and $1$-quota multi-weighted
voting games. -/
def WeightedVotingGame.equivMulti (ι : Type*) :
    WeightedVotingGame ι ≃ MultiWeightedVotingGame ι 1 where
  toFun := WeightedVotingGame.toMulti
  invFun := MultiWeightedVotingGame.toSingle
  left_inv G := by ext <;> rfl
  right_inv G := by ext i r <;> simp [Fin.eq_zero]

@[simp] theorem WeightedVotingGame.equivMulti_apply (G : WeightedVotingGame ι) :
    WeightedVotingGame.equivMulti ι G = G.toMulti := rfl

@[simp] theorem WeightedVotingGame.equivMulti_symm_apply (G : MultiWeightedVotingGame ι 1) :
    (WeightedVotingGame.equivMulti ι).symm G = G.toSingle := rfl

end SingleToMultiEquiv

section CoalitionInteractionBridge

open Coalition in
/-- For a single-quota weighted voting game with `0 ≤ G.weights i`, the absolute Banzhaf index
`G.absBanzhafIndex i` coincides with `GameTheory.Coalition.banzhafValue` of the winning-coalition
characteristic function `fun C ↦ if G.IsWinning C then 1 else 0`. -/
theorem WeightedVotingGame.absBanzhafIndex_eq_coalitionBanzhafValue
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : WeightedVotingGame ι)
    [DecidablePred G.IsWinning] {i : ι} (hwi : 0 ≤ G.weights i) :
    G.absBanzhafIndex i =
      banzhafValue (fun C : Finset ι ↦ if G.IsWinning C then (1 : ℝ) else 0) i := by
  classical
  rw [WeightedVotingGame.absBanzhafIndex_def, banzhafValue_def, div_eq_inv_mul]
  congr 1
  have hterm : ∀ U ∈ (Finset.univ.erase i).powerset,
      ((if G.IsWinning (insert i U) then (1 : ℝ) else 0) -
        (if G.IsWinning U then (1 : ℝ) else 0)) =
      if G.IsCritical i (insert i U) then (1 : ℝ) else 0 := by
    intro U hU
    have hiU : i ∉ U := fun hi ↦
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp hU) hi)).1 rfl
    have hcrit : G.IsCritical i (insert i U) ↔ G.IsWinning (insert i U) ∧ ¬ G.IsWinning U := by
      rw [WeightedVotingGame.isCritical_iff_erase, Finset.erase_insert hiU]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_insert_self i U, h.1, h.2⟩⟩
    by_cases hUwin : G.IsWinning U
    · have hIwin : G.IsWinning (insert i U) := by
        rw [WeightedVotingGame.isWinning_iff, G.coalitionWeight_insert hiU]
        rw [WeightedVotingGame.isWinning_iff] at hUwin
        linarith
      have hnc : ¬ G.IsCritical i (insert i U) := fun h ↦ (hcrit.mp h).2 hUwin
      rw [ite_eq_left hIwin, ite_eq_left hUwin, ite_eq_right hnc, sub_self]
    · by_cases hIwin : G.IsWinning (insert i U)
      · have hc : G.IsCritical i (insert i U) := hcrit.mpr ⟨hIwin, hUwin⟩
        rw [ite_eq_left hIwin, ite_eq_right hUwin, ite_eq_left hc, sub_zero]
      · have hnc : ¬ G.IsCritical i (insert i U) := fun h ↦ hIwin (hcrit.mp h).1
        rw [ite_eq_right hIwin, ite_eq_right hUwin, ite_eq_right hnc, sub_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  rw [WeightedVotingGame.criticalCount_def]
  refine Finset.card_bij (fun C _ ↦ C.erase i)
    (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ hEq ↦ ?_) (fun U hU ↦ ?_)
  · rw [WeightedVotingGame.mem_criticalCoalitions] at hC
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj ↦ ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · rwa [Finset.insert_erase hC.mem]
  · have h₁ : i ∈ C₁ := (WeightedVotingGame.mem_criticalCoalitions.mp hC₁).mem
    have h₂ : i ∈ C₂ := (WeightedVotingGame.mem_criticalCoalitions.mp hC₂).mem
    calc
      C₁ = insert i (C₁.erase i) := (Finset.insert_erase h₁).symm
      _ = insert i (C₂.erase i) := congrArg (insert i) hEq
      _ = C₂ := Finset.insert_erase h₂
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    have hiU : i ∉ U := fun hi ↦ (Finset.mem_erase.mp (hU.1 hi)).1 rfl
    exact ⟨insert i U, WeightedVotingGame.mem_criticalCoalitions.mpr hU.2,
      Finset.erase_insert hiU⟩

open Coalition in
/-- For a multi-quota weighted voting game with `∀ r, 0 ≤ G.weights i r`, the absolute Banzhaf
index `G.absBanzhafIndex i` coincides with `GameTheory.Coalition.banzhafValue` of the
winning-coalition characteristic function `fun C ↦ if G.IsWinning C then 1 else 0`. -/
theorem MultiWeightedVotingGame.absBanzhafIndex_eq_coalitionBanzhafValue
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (G : MultiWeightedVotingGame ι k)
    [DecidablePred G.IsWinning] {i : ι} (hwi : ∀ r : Fin k, 0 ≤ G.weights i r) :
    G.absBanzhafIndex i =
      banzhafValue (fun C : Finset ι ↦ if G.IsWinning C then (1 : ℝ) else 0) i := by
  classical
  rw [MultiWeightedVotingGame.absBanzhafIndex_def, banzhafValue_def, div_eq_inv_mul]
  congr 1
  have hterm : ∀ U ∈ (Finset.univ.erase i).powerset,
      ((if G.IsWinning (insert i U) then (1 : ℝ) else 0) -
        (if G.IsWinning U then (1 : ℝ) else 0)) =
      if G.IsCritical i (insert i U) then (1 : ℝ) else 0 := by
    intro U hU
    have hiU : i ∉ U := fun hi ↦
      (Finset.mem_erase.mp ((Finset.mem_powerset.mp hU) hi)).1 rfl
    have hcrit : G.IsCritical i (insert i U) ↔ G.IsWinning (insert i U) ∧ ¬ G.IsWinning U := by
      rw [MultiWeightedVotingGame.isCritical_iff_erase, Finset.erase_insert hiU]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_insert_self i U, h.1, h.2⟩⟩
    by_cases hUwin : G.IsWinning U
    · have hIwin : G.IsWinning (insert i U) := by
        intro r
        rw [G.coalitionWeight_insert hiU r]
        linarith [hUwin r, hwi r]
      have hnc : ¬ G.IsCritical i (insert i U) := fun h ↦ (hcrit.mp h).2 hUwin
      rw [ite_eq_left hIwin, ite_eq_left hUwin, ite_eq_right hnc, sub_self]
    · by_cases hIwin : G.IsWinning (insert i U)
      · have hc : G.IsCritical i (insert i U) := hcrit.mpr ⟨hIwin, hUwin⟩
        rw [ite_eq_left hIwin, ite_eq_right hUwin, ite_eq_left hc, sub_zero]
      · have hnc : ¬ G.IsCritical i (insert i U) := fun h ↦ hIwin (hcrit.mp h).1
        rw [ite_eq_right hIwin, ite_eq_right hUwin, ite_eq_right hnc, sub_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  rw [MultiWeightedVotingGame.criticalCount_def]
  refine Finset.card_bij (fun C _ ↦ C.erase i)
    (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ hEq ↦ ?_) (fun U hU ↦ ?_)
  · rw [MultiWeightedVotingGame.mem_criticalCoalitions] at hC
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj ↦ ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · rwa [Finset.insert_erase hC.mem]
  · have h₁ : i ∈ C₁ := (MultiWeightedVotingGame.mem_criticalCoalitions.mp hC₁).mem
    have h₂ : i ∈ C₂ := (MultiWeightedVotingGame.mem_criticalCoalitions.mp hC₂).mem
    calc
      C₁ = insert i (C₁.erase i) := (Finset.insert_erase h₁).symm
      _ = insert i (C₂.erase i) := congrArg (insert i) hEq
      _ = C₂ := Finset.insert_erase h₂
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    have hiU : i ∉ U := fun hi ↦ (Finset.mem_erase.mp (hU.1 hi)).1 rfl
    exact ⟨insert i U, MultiWeightedVotingGame.mem_criticalCoalitions.mpr hU.2,
      Finset.erase_insert hiU⟩

end CoalitionInteractionBridge

section Witnesses

/-- Three-voter simple majority game on `Fin 3` with unit weights `1` and quota `2`. -/
def majorityThreeGame : WeightedVotingGame (Fin 3) where
  weights _ := 1
  quota := 2

theorem majorityThreeGame_def : majorityThreeGame = ⟨fun _ ↦ 1, 2⟩ := rfl

@[simp, grind =] theorem majorityThreeGame_weights (i : Fin 3) :
    majorityThreeGame.weights i = 1 := rfl

@[simp, grind =] theorem majorityThreeGame_quota : majorityThreeGame.quota = 2 := rfl

@[simp, grind =] theorem coalitionWeight_majorityThreeGame (C : Finset (Fin 3)) :
    majorityThreeGame.coalitionWeight C = (C.card : ℝ) := by
  simp [WeightedVotingGame.coalitionWeight_def]

theorem isWinning_majorityThreeGame_iff {C : Finset (Fin 3)} :
    majorityThreeGame.IsWinning C ↔ 2 ≤ C.card := by
  simp only [WeightedVotingGame.isWinning_iff, majorityThreeGame_quota,
    coalitionWeight_majorityThreeGame]
  exact_mod_cast Iff.rfl

theorem isCritical_majorityThreeGame_iff {i : Fin 3} {C : Finset (Fin 3)} :
    majorityThreeGame.IsCritical i C ↔ i ∈ C ∧ C.card = 2 := by
  simp only [WeightedVotingGame.isCritical_iff, isWinning_majorityThreeGame_iff,
    coalitionWeight_majorityThreeGame, majorityThreeGame_weights, majorityThreeGame_quota]
  constructor
  · rintro ⟨hi, hcard, hlt⟩
    have hnat : C.card < 3 := by exact_mod_cast (show (C.card : ℝ) < 3 by linarith)
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hcard⟩; exact ⟨hi, by omega, by rw [hcard]; norm_num⟩

theorem isWinning_majorityThreeGame_pair :
    majorityThreeGame.IsWinning ({0, 1} : Finset (Fin 3)) := by
  rw [isWinning_majorityThreeGame_iff]; decide

theorem not_isWinning_majorityThreeGame_singleton :
    ¬ majorityThreeGame.IsWinning ({0} : Finset (Fin 3)) := by
  rw [isWinning_majorityThreeGame_iff]; decide

theorem isCritical_majorityThreeGame_pair :
    majorityThreeGame.IsCritical 0 ({0, 1} : Finset (Fin 3)) := by
  rw [isCritical_majorityThreeGame_iff]; decide

theorem not_isCritical_majorityThreeGame_univ :
    ¬ majorityThreeGame.IsCritical 0 (Finset.univ : Finset (Fin 3)) := by
  rw [isCritical_majorityThreeGame_iff]; decide

/-- Every voter in `majorityThreeGame` is critical in exactly `2` coalitions. -/
theorem criticalCount_majorityThreeGame (i : Fin 3) : majorityThreeGame.criticalCount i = 2 := by
  rw [WeightedVotingGame.criticalCount_def]
  have hfilter : majorityThreeGame.criticalCoalitions i =
      Finset.univ.filter fun C : Finset (Fin 3) ↦ i ∈ C ∧ C.card = 2 := by
    ext C; simp only [WeightedVotingGame.mem_criticalCoalitions, isCritical_majorityThreeGame_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilter]
  clear hfilter; revert i; decide

/-- The total critical count of `majorityThreeGame` is `6`. -/
theorem totalCriticalCount_majorityThreeGame : majorityThreeGame.totalCriticalCount = 6 := by
  simp only [WeightedVotingGame.totalCriticalCount_def, criticalCount_majorityThreeGame,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Every voter in `majorityThreeGame` has absolute Banzhaf index `1 / 2`. -/
theorem absBanzhafIndex_majorityThreeGame (i : Fin 3) :
    majorityThreeGame.absBanzhafIndex i = 1 / 2 := by
  rw [WeightedVotingGame.absBanzhafIndex_def, criticalCount_majorityThreeGame, Fintype.card_fin]
  norm_num [Nat.cast_ofNat]

/-- Every voter in `majorityThreeGame` has normalized Banzhaf index `1 / 3`. -/
theorem normBanzhafIndex_majorityThreeGame (i : Fin 3) :
    majorityThreeGame.normBanzhafIndex i = 1 / 3 := by
  rw [WeightedVotingGame.normBanzhafIndex_def, criticalCount_majorityThreeGame,
    totalCriticalCount_majorityThreeGame]
  norm_num [Nat.cast_ofNat]

/-- Dictator voting game with dictator `d : ι`: voter `d` has weight `1`, every other voter has
weight `0`, and `quota = 1`. -/
def dictatorGame {ι : Type*} [DecidableEq ι] (d : ι) : WeightedVotingGame ι where
  weights i := if i = d then 1 else 0
  quota := 1

theorem dictatorGame_def {ι : Type*} [DecidableEq ι] (d : ι) :
    dictatorGame d = ⟨fun i ↦ if i = d then 1 else 0, 1⟩ := rfl

@[simp, grind =] theorem dictatorGame_weights {ι : Type*} [DecidableEq ι] (d i : ι) :
    (dictatorGame d).weights i = if i = d then 1 else 0 := rfl

@[simp, grind =] theorem dictatorGame_quota {ι : Type*} [DecidableEq ι] (d : ι) :
    (dictatorGame d).quota = 1 := rfl

@[simp, grind =] theorem coalitionWeight_dictatorGame {ι : Type*} [DecidableEq ι] (d : ι)
    (C : Finset ι) : (dictatorGame d).coalitionWeight C = if d ∈ C then 1 else 0 := by
  simp only [WeightedVotingGame.coalitionWeight_def, dictatorGame_weights, Finset.sum_ite_eq']

theorem isWinning_dictatorGame_iff {ι : Type*} [DecidableEq ι] {d : ι} {C : Finset ι} :
    (dictatorGame d).IsWinning C ↔ d ∈ C := by
  simp only [WeightedVotingGame.isWinning_iff, dictatorGame_quota, coalitionWeight_dictatorGame]
  split_ifs with hd <;> simp [hd]

theorem isCritical_dictatorGame_iff {ι : Type*} [DecidableEq ι] {d i : ι} {C : Finset ι} :
    (dictatorGame d).IsCritical i C ↔ i = d ∧ d ∈ C := by
  simp only [WeightedVotingGame.isCritical_iff, isWinning_dictatorGame_iff,
    coalitionWeight_dictatorGame, dictatorGame_weights, dictatorGame_quota]
  constructor
  · rintro ⟨_, hd, hlt⟩
    by_cases hid : i = d
    · exact ⟨hid, hd⟩
    · simp [hd, hid] at hlt
  · rintro ⟨rfl, hd⟩; exact ⟨hd, hd, by simp [hd]⟩

/-- Dictator `d` is critical in every coalition containing `d`. -/
theorem criticalCount_dictatorGame_self {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι) :
    (dictatorGame d).criticalCount d = 2 ^ (Fintype.card ι - 1) := by
  rw [WeightedVotingGame.criticalCount_def]
  have himg : (dictatorGame d).criticalCoalitions d =
      ((Finset.univ.erase d).powerset).image (insert d) := by
    ext C
    simp only [WeightedVotingGame.mem_criticalCoalitions, isCritical_dictatorGame_iff, true_and,
      Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro hdC
      refine ⟨C.erase d, fun j hj ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩, Finset.insert_erase hdC⟩
    · rintro ⟨D, _, rfl⟩; exact Finset.mem_insert_self d D
  rw [himg, card_image_insert_powerset_erase d]

/-- Total critical count of `dictatorGame d` equals $2^{|\iota| - 1}$. -/
theorem totalCriticalCount_dictatorGame {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι) :
    (dictatorGame d).totalCriticalCount = 2 ^ (Fintype.card ι - 1) := by
  rw [WeightedVotingGame.totalCriticalCount_def, Fintype.sum_eq_single d]
  · exact criticalCount_dictatorGame_self d
  · intro i hi; exact WeightedVotingGame.criticalCount_eq_zero_of_weights_nonpos (by simp [hi])

/-- Dictator `d` attains the sharp maximum absolute Banzhaf index `1`. -/
theorem absBanzhafIndex_dictatorGame_self {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι) :
    (dictatorGame d).absBanzhafIndex d = 1 := by
  rw [WeightedVotingGame.absBanzhafIndex_def, criticalCount_dictatorGame_self, Nat.cast_pow,
    Nat.cast_ofNat]
  exact div_self (by positivity)

/-- Every non-dictator `i ≠ d` has absolute Banzhaf index `0` in `dictatorGame d`. -/
theorem absBanzhafIndex_dictatorGame_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {d i : ι}
    (hi : i ≠ d) : (dictatorGame d).absBanzhafIndex i = 0 :=
  WeightedVotingGame.absBanzhafIndex_eq_zero_of_weights_eq_zero (by simp [hi])

/-- Dictator `d` has normalized Banzhaf index `1`. -/
theorem normBanzhafIndex_dictatorGame_self {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι) :
    (dictatorGame d).normBanzhafIndex d = 1 := by
  rw [WeightedVotingGame.normBanzhafIndex_def, criticalCount_dictatorGame_self,
    totalCriticalCount_dictatorGame, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

/-- Every non-dictator `i ≠ d` has normalized Banzhaf index `0` in `dictatorGame d`. -/
theorem normBanzhafIndex_dictatorGame_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {d i : ι}
    (hi : i ≠ d) : (dictatorGame d).normBanzhafIndex i = 0 :=
  WeightedVotingGame.normBanzhafIndex_eq_zero_of_weights_eq_zero (by simp [hi])

/-- Non-degenerate 2-quota voting game on `Fin 3`: criterion `0` requires a 2-of-3 majority, and
criterion `1` gives voter `0` veto power (`weights 0 1 = 1`, `quota 1 = 1`). -/
def dualQuotaThreeGame : MultiWeightedVotingGame (Fin 3) 2 where
  weights i r := match r with
    | 0 => 1
    | 1 => if i = 0 then 1 else 0
  quota r := match r with
    | 0 => 2
    | 1 => 1

theorem dualQuotaThreeGame_def :
    dualQuotaThreeGame =
      ⟨fun i r ↦ match r with | 0 => 1 | 1 => if i = 0 then 1 else 0,
       fun r ↦ match r with | 0 => 2 | 1 => 1⟩ := rfl

theorem isWinning_dualQuotaThreeGame_iff {C : Finset (Fin 3)} :
    dualQuotaThreeGame.IsWinning C ↔ 2 ≤ C.card ∧ 0 ∈ C := by
  rw [MultiWeightedVotingGame.isWinning_iff, Fin.forall_fin_two]
  simp only [dualQuotaThreeGame_def, MultiWeightedVotingGame.coalitionWeight_def]
  have hw0 : ∑ _i ∈ C, (1 : ℝ) = (C.card : ℝ) := by simp
  have hw1 : ∑ i ∈ C, (if i = (0 : Fin 3) then (1 : ℝ) else 0) =
      if (0 : Fin 3) ∈ C then 1 else 0 := by simp [Finset.sum_ite_eq']
  rw [hw0, hw1]
  constructor
  · rintro ⟨h0, h1⟩
    have hmem : (0 : Fin 3) ∈ C := by
      by_contra h0n; simp only [h0n, ↓reduceIte] at h1; linarith
    exact ⟨by exact_mod_cast h0, hmem⟩
  · rintro ⟨hcard, h0⟩; exact ⟨by exact_mod_cast hcard, by simp [h0]⟩

/-- Voter `0` is critical in `C` for `dualQuotaThreeGame` iff `0 ∈ C` and `2 ≤ C.card`, giving
`absBanzhafIndex 0 = 3 / 4`. -/
theorem absBanzhafIndex_dualQuotaThreeGame_zero :
    dualQuotaThreeGame.absBanzhafIndex 0 = 3 / 4 := by
  have hcrit : ∀ C : Finset (Fin 3), dualQuotaThreeGame.IsCritical 0 C ↔ 0 ∈ C ∧ 2 ≤ C.card := by
    intro C
    rw [MultiWeightedVotingGame.isCritical_iff_erase, isWinning_dualQuotaThreeGame_iff,
      isWinning_dualQuotaThreeGame_iff]
    exact ⟨fun ⟨h0, ⟨hc, _⟩, _⟩ ↦ ⟨h0, hc⟩, fun ⟨h0, hc⟩ ↦ ⟨h0, ⟨hc, h0⟩, by simp⟩⟩
  have hcard : dualQuotaThreeGame.criticalCount 0 = 3 := by
    rw [MultiWeightedVotingGame.criticalCount_def]
    have hfilter : dualQuotaThreeGame.criticalCoalitions 0 =
        Finset.univ.filter fun C : Finset (Fin 3) ↦ 0 ∈ C ∧ 2 ≤ C.card := by
      ext C; simp only [MultiWeightedVotingGame.mem_criticalCoalitions, hcrit C,
        Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilter]; decide
  rw [MultiWeightedVotingGame.absBanzhafIndex_def, hcard, Fintype.card_fin]
  norm_num [Nat.cast_ofNat]

/-- The normalized Banzhaf indices of `dualQuotaThreeGame` sum to `1`. -/
theorem sum_normBanzhafIndex_dualQuotaThreeGame :
    ∑ i : Fin 3, dualQuotaThreeGame.normBanzhafIndex i = 1 := by
  apply MultiWeightedVotingGame.sum_normBanzhafIndex_eq_one
  rw [MultiWeightedVotingGame.totalCriticalCount_pos_iff]
  refine ⟨0, {0, 1}, ?_⟩
  rw [MultiWeightedVotingGame.isCritical_iff_erase, isWinning_dualQuotaThreeGame_iff,
    isWinning_dualQuotaThreeGame_iff]
  simp

/-- Sharpness witness for `0 < G.totalCriticalCount` in `sum_normBanzhafIndex_eq_one`: with
`quota = 0` and unit weights on `Fin 2`, `totalCriticalCount = 0` and the normalized sum is `0`. -/
theorem totalCriticalCount_zero_witness :
    let G : WeightedVotingGame (Fin 2) := ⟨fun _ ↦ 1, 0⟩
    G.totalCriticalCount = 0 ∧ ∑ i : Fin 2, G.normBanzhafIndex i = 0 := by
  intro G
  have hnc : ∀ i : Fin 2, ∀ C : Finset (Fin 2), ¬ G.IsCritical i C := by
    intro i C h
    have hlt : G.coalitionWeight C - G.weights i < 0 := h.sub_lt_quota
    have hge : 0 ≤ G.coalitionWeight C - G.weights i := by
      rw [← G.coalitionWeight_erase h.mem]
      exact Finset.sum_nonneg fun _ _ ↦ by norm_num [G]
    linarith
  have hcnt : ∀ i : Fin 2, G.criticalCount i = 0 := by
    intro i
    rw [WeightedVotingGame.criticalCount_def, Finset.card_eq_zero]
    ext C
    simpa only [WeightedVotingGame.mem_criticalCoalitions, Finset.notMem_empty, iff_false] using
      hnc i C
  have htot : G.totalCriticalCount = 0 := by
    simp [WeightedVotingGame.totalCriticalCount_def, hcnt]
  refine ⟨htot, ?_⟩
  simp [WeightedVotingGame.normBanzhafIndex_def, htot]

end Witnesses

end GameTheory
