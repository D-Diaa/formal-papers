module

public import PaperLib.Optimization.ChanceConstrained.Partition

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nontrivial `Fin 3` Witnesses for Scenario-Partitioned Chance-Constrained Programming

Concrete `Fin 3` and `ℝ` witnesses exercising the chance-constrained and scenario-partitioned
feasibility predicates, strict approximation hierarchy, and sharpness of weight nonnegativity from
`PaperLib.Optimization.ChanceConstrained.Partition`:

1. `ChanceConstrained.finThreeSplitPartition` (`{{0}, {1, 2}}`).
2. Positive and negative witnesses for `ChanceConstrained.IsWeightedJCCFeasible`,
   `ChanceConstrained.IsLowerPartitionFeasible`, and `ChanceConstrained.IsUpperPartitionFeasible`.
3. Strict value hierarchy witness `lowerPartitionVal < weightedJCCVal < upperPartitionVal`
   (`1 < 2 < 3`).
4. Sharpness counterexample showing that dropping `∀ s, 0 ≤ p s` invalidates both
   `IsWeightedJCCFeasible → IsLowerPartitionFeasible` and
   `lowerPartitionVal ≤ weightedJCCVal`, even when `∑ s, p s = 1` and `0 ≤ τ ≤ 1`.

## Main declarations

- `ChanceConstrained.finThreeSplitPartition`, `ChanceConstrained.finThreeSplitPartition_def`,
  `ChanceConstrained.parts_finThreeSplitPartition`.
- `ChanceConstrained.exists_isWeightedJCCFeasible_fin_three`,
  `ChanceConstrained.exists_not_isWeightedJCCFeasible_fin_three`.
- `ChanceConstrained.exists_isLowerPartitionFeasible_fin_three`,
  `ChanceConstrained.exists_not_isLowerPartitionFeasible_fin_three`.
- `ChanceConstrained.exists_isUpperPartitionFeasible_fin_three`,
  `ChanceConstrained.exists_not_isUpperPartitionFeasible_fin_three`.
- `ChanceConstrained.exists_strict_partition_hierarchy_fin_three`.
- `ChanceConstrained.exists_signed_weight_not_lowerPartitionFeasible_fin_three`.
-/

@[expose] public section

open scoped Finset

namespace ChanceConstrained

/-- The two-block partition `{{0}, {1, 2}}` of `Fin 3` via `fun i : Fin 3 ↦ decide (i = 0)`. -/
def finThreeSplitPartition : Finpartition (Finset.univ : Finset (Fin 3)) :=
  Finpartition.ker fun i : Fin 3 ↦ decide (i = 0)

theorem finThreeSplitPartition_def :
    finThreeSplitPartition = Finpartition.ker fun i : Fin 3 ↦ decide (i = 0) := rfl

@[simp]
theorem parts_finThreeSplitPartition :
    finThreeSplitPartition.parts = {{0}, {1, 2}} := by
  let f : Fin 3 → Bool := fun i ↦ decide (i = 0)
  have hpart0 : Finset.univ.filter (fun j : Fin 3 ↦ f 0 = f j) = {0} := by decide
  have hpart1 : Finset.univ.filter (fun j : Fin 3 ↦ f 1 = f j) = {1, 2} := by decide
  have hpart2 : Finset.univ.filter (fun j : Fin 3 ↦ f 2 = f j) = {1, 2} := by decide
  ext B
  rw [finThreeSplitPartition_def]
  change B ∈ (Finpartition.ker f).parts ↔ B ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3)))
  rw [Finpartition.mem_parts_ker_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · change Finset.univ.filter (fun j : Fin 3 ↦ f 0 = f j) ∈ _
      rw [hpart0]; decide
    · change Finset.univ.filter (fun j : Fin 3 ↦ f 1 = f j) ∈ _
      rw [hpart1]; decide
    · change Finset.univ.filter (fun j : Fin 3 ↦ f 2 = f j) ∈ _
      rw [hpart2]; decide
  · intro hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact ⟨0, hpart0.symm⟩
    · obtain rfl := Finset.mem_singleton.mp hB
      exact ⟨1, hpart1.symm⟩

private def finThreeThresholdSets : Fin 3 → Set ℝ
  | 0 => Set.Ici 1
  | 1 => Set.Ici 2
  | 2 => Set.Ici 3

private lemma floor_one_third_mul_three :
    ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋₊ = 1 := by
  have h : (1 / 3 : ℝ) * Fintype.card (Fin 3) = 1 := by norm_num [Fintype.card_fin]
  rw [h, Nat.floor_one]

private lemma isLowerPartitionFeasible_finThree_iff {x : ℝ} :
    IsLowerPartitionFeasible (Set.Ici 0) finThreeThresholdSets
        (uniformScenarioWeight (Fin 3)) (1 / 3) finThreeSplitPartition x ↔ 1 ≤ x := by
  rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_one_third_mul_three]
  constructor
  · rintro ⟨_, hcard⟩
    by_contra hlt
    push Not at hlt
    have h0 : ({0} : Finset (Fin 3)) ∈
        infeasibleParts finThreeThresholdSets finThreeSplitPartition x := by
      rw [mem_infeasibleParts_iff, parts_finThreeSplitPartition]
      exact ⟨by decide, fun hx ↦ (mem_partFeasibleSet_iff.mp hx 0 (by decide)).not_gt hlt⟩
    have h12 : ({1, 2} : Finset (Fin 3)) ∈
        infeasibleParts finThreeThresholdSets finThreeSplitPartition x := by
      rw [mem_infeasibleParts_iff, parts_finThreeSplitPartition]
      refine ⟨by decide, fun hx ↦ ?_⟩
      have h2 : (2 : ℝ) ≤ x := mem_partFeasibleSet_iff.mp hx 1 (by decide)
      linarith
    have hsub : ({{0}, {1, 2}} : Finset (Finset (Fin 3))) ⊆
        infeasibleParts finThreeThresholdSets finThreeSplitPartition x := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact h0
      · exact (Finset.mem_singleton.mp hB) ▸ h12
    have h2le : 2 ≤ #(infeasibleParts finThreeThresholdSets finThreeSplitPartition x) :=
      (by decide : 2 ≤ #({{0}, {1, 2}} : Finset (Finset (Fin 3)))).trans (Finset.card_le_card hsub)
    omega
  · intro hx1
    refine ⟨by change (0 : ℝ) ≤ x; linarith, ?_⟩
    have hnot0 : ({0} : Finset (Fin 3)) ∉
        infeasibleParts finThreeThresholdSets finThreeSplitPartition x := by
      rw [mem_infeasibleParts_iff]
      rintro ⟨_, hnot⟩
      exact hnot (mem_partFeasibleSet_iff.mpr fun s hs ↦ by
        obtain rfl : s = 0 := Finset.mem_singleton.mp hs
        exact hx1)
    have hsub : infeasibleParts finThreeThresholdSets finThreeSplitPartition x ⊆ {{1, 2}} := by
      intro B hB
      have hBp := (mem_infeasibleParts_iff.mp hB).1
      rw [parts_finThreeSplitPartition] at hBp
      rcases Finset.mem_insert.mp hBp with rfl | hBp
      · exact (hnot0 hB).elim
      · exact hBp
    exact (Finset.card_le_card hsub).trans (by decide)

private lemma isWeightedJCCFeasible_finThree_iff {x : ℝ} :
    IsWeightedJCCFeasible (Set.Ici 0) finThreeThresholdSets
        (uniformScenarioWeight (Fin 3)) (1 / 3) x ↔ 2 ≤ x := by
  rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_one_third_mul_three]
  constructor
  · rintro ⟨_, hcard⟩
    by_contra hlt
    push Not at hlt
    have h1 : (1 : Fin 3) ∈ infeasibleScenarios finThreeThresholdSets x := by
      rw [mem_infeasibleScenarios_iff]; exact fun h : (2 : ℝ) ≤ x ↦ h.not_gt hlt
    have h2 : (2 : Fin 3) ∈ infeasibleScenarios finThreeThresholdSets x := by
      rw [mem_infeasibleScenarios_iff]; exact fun h : (3 : ℝ) ≤ x ↦ by linarith
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆ infeasibleScenarios finThreeThresholdSets x := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact h1
      · exact (Finset.mem_singleton.mp hs) ▸ h2
    have h2le : 2 ≤ #(infeasibleScenarios finThreeThresholdSets x) :=
      (by decide : 2 ≤ #({1, 2} : Finset (Fin 3))).trans (Finset.card_le_card hsub)
    omega
  · intro hx2
    refine ⟨by change (0 : ℝ) ≤ x; linarith, ?_⟩
    have hsub : infeasibleScenarios finThreeThresholdSets x ⊆ {2} := by
      intro s hs
      have hnot := mem_infeasibleScenarios_iff.mp hs
      fin_cases s
      · exact (hnot (by change (1 : ℝ) ≤ x; linarith)).elim
      · exact (hnot hx2).elim
      · exact Finset.mem_singleton_self 2
    exact (Finset.card_le_card hsub).trans (by decide)

private lemma isUpperPartitionFeasible_finThree_iff {x : ℝ} :
    IsUpperPartitionFeasible (Set.Ici 0) finThreeThresholdSets
        (uniformScenarioWeight (Fin 3)) (1 / 3) finThreeSplitPartition x ↔ 3 ≤ x := by
  rw [isUpperPartitionFeasible_iff]
  constructor
  · rintro ⟨_, hsum⟩
    by_contra hlt
    push Not at hlt
    have hnot12 : ({1, 2} : Finset (Fin 3)) ∉
        feasibleParts finThreeThresholdSets finThreeSplitPartition x := by
      rw [mem_feasibleParts_iff]
      rintro ⟨_, hx⟩
      have h3 : (3 : ℝ) ≤ x := mem_partFeasibleSet_iff.mp hx 2 (by decide)
      linarith
    have hsub : feasibleParts finThreeThresholdSets finThreeSplitPartition x ⊆ {{0}} := by
      intro B hB
      have hBp := (mem_feasibleParts_iff.mp hB).1
      rw [parts_finThreeSplitPartition] at hBp
      rcases Finset.mem_insert.mp hBp with rfl | hBp
      · exact Finset.mem_singleton_self _
      · exact (hnot12 ((Finset.mem_singleton.mp hBp) ▸ hB)).elim
    have hle : ∑ B ∈ feasibleParts finThreeThresholdSets finThreeSplitPartition x,
        partSumWeight (uniformScenarioWeight (Fin 3)) B ≤ 1 / 3 := by
      calc ∑ B ∈ feasibleParts finThreeThresholdSets finThreeSplitPartition x,
            partSumWeight (uniformScenarioWeight (Fin 3)) B
          ≤ ∑ B ∈ ({{0}} : Finset (Finset (Fin 3))),
              partSumWeight (uniformScenarioWeight (Fin 3)) B :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              partSumWeight_nonneg fun s _ ↦ uniformScenarioWeight_nonneg s
        _ = 1 / 3 := by norm_num [Fintype.card_fin]
    linarith
  · intro hx3
    refine ⟨by change (0 : ℝ) ≤ x; linarith, ?_⟩
    have hmem12 : ({1, 2} : Finset (Fin 3)) ∈
        feasibleParts finThreeThresholdSets finThreeSplitPartition x := by
      rw [mem_feasibleParts_iff, parts_finThreeSplitPartition]
      refine ⟨by decide, mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · change (2 : ℝ) ≤ x; linarith
      · obtain rfl : s = 2 := Finset.mem_singleton.mp hs
        exact hx3
    have hle : (2 / 3 : ℝ) ≤
        partSumWeight (uniformScenarioWeight (Fin 3)) ({1, 2} : Finset (Fin 3)) := by
      have hcard : #({1, 2} : Finset (Fin 3)) = 2 := by decide
      simp only [partSumWeight_apply, uniformScenarioWeight_apply, Finset.sum_const, nsmul_eq_mul,
        hcard, Fintype.card_fin]
      norm_num
    have hsingle := Finset.single_le_sum
      (f := partSumWeight (uniformScenarioWeight (Fin 3)))
      (fun _ _ ↦ partSumWeight_nonneg fun s _ ↦ uniformScenarioWeight_nonneg s) hmem12
    linarith

/-- Positive witness for `IsWeightedJCCFeasible` on `Fin 3` and `ℝ`. -/
theorem exists_isWeightedJCCFeasible_fin_three :
    ∃ (Xset : Set ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ x : ℝ),
      IsWeightedJCCFeasible Xset Xs p τ x :=
  ⟨Set.Ici 0, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3, 2,
    isWeightedJCCFeasible_finThree_iff.mpr le_rfl⟩

/-- Negative witness for `IsWeightedJCCFeasible` on `Fin 3` and `ℝ`. -/
theorem exists_not_isWeightedJCCFeasible_fin_three :
    ∃ (Xset : Set ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ x : ℝ),
      x ∈ Xset ∧ ¬ IsWeightedJCCFeasible Xset Xs p τ x :=
  ⟨Set.Ici 0, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3, 1,
    by norm_num, fun h ↦ by linarith [isWeightedJCCFeasible_finThree_iff.mp h]⟩

/-- Positive witness for `IsLowerPartitionFeasible` on `Fin 3` and `ℝ`. -/
theorem exists_isLowerPartitionFeasible_fin_three :
    ∃ (Xset : Set ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : ℝ),
      IsLowerPartitionFeasible Xset Xs p τ P x :=
  ⟨Set.Ici 0, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3,
    finThreeSplitPartition, 1, isLowerPartitionFeasible_finThree_iff.mpr le_rfl⟩

/-- Negative witness for `IsLowerPartitionFeasible` on `Fin 3` and `ℝ`. -/
theorem exists_not_isLowerPartitionFeasible_fin_three :
    ∃ (Xset : Set ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : ℝ),
      x ∈ Xset ∧ ¬ IsLowerPartitionFeasible Xset Xs p τ P x :=
  ⟨Set.Ici 0, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3,
    finThreeSplitPartition, 0, le_rfl,
    fun h ↦ by linarith [isLowerPartitionFeasible_finThree_iff.mp h]⟩

/-- Positive witness for `IsUpperPartitionFeasible` on `Fin 3` and `ℝ`. -/
theorem exists_isUpperPartitionFeasible_fin_three :
    ∃ (Xset : Set ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : ℝ),
      IsUpperPartitionFeasible Xset Xs p τ P x :=
  ⟨Set.Ici 0, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3,
    finThreeSplitPartition, 3, isUpperPartitionFeasible_finThree_iff.mpr le_rfl⟩

/-- Negative witness for `IsUpperPartitionFeasible` on `Fin 3` and `ℝ`. -/
theorem exists_not_isUpperPartitionFeasible_fin_three :
    ∃ (Xset : Set ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : ℝ),
      x ∈ Xset ∧ ¬ IsUpperPartitionFeasible Xset Xs p τ P x :=
  ⟨Set.Ici 0, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3,
    finThreeSplitPartition, 2, by norm_num,
    fun h ↦ by linarith [isUpperPartitionFeasible_finThree_iff.mp h]⟩

/-- **Strict approximation hierarchy witness on `Fin 3`**: there exist equiprobable weights,
threshold safe sets on `ℝ`, and a partition `P` such that
`lowerPartitionVal < weightedJCCVal < upperPartitionVal` (`1 < 2 < 3`). -/
theorem exists_strict_partition_hierarchy_fin_three :
    ∃ (Xset : Set ℝ) (f : ℝ → ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      lowerPartitionVal Xset f Xs p τ P < weightedJCCVal Xset f Xs p τ ∧
      weightedJCCVal Xset f Xs p τ < upperPartitionVal Xset f Xs p τ P := by
  refine ⟨Set.Ici 0, id, finThreeThresholdSets, uniformScenarioWeight (Fin 3), 1 / 3,
    finThreeSplitPartition, uniformScenarioWeight_nonneg, sum_uniformScenarioWeight, ?_, ?_⟩
  · rw [lowerPartitionVal_eq_coe_of_isMin (x := 1)
        (isLowerPartitionFeasible_finThree_iff.mpr le_rfl)
        (fun _ hy ↦ isLowerPartitionFeasible_finThree_iff.mp hy),
      weightedJCCVal_eq_coe_of_isMin (x := 2)
        (isWeightedJCCFeasible_finThree_iff.mpr le_rfl)
        (fun _ hy ↦ isWeightedJCCFeasible_finThree_iff.mp hy)]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  · rw [weightedJCCVal_eq_coe_of_isMin (x := 2)
        (isWeightedJCCFeasible_finThree_iff.mpr le_rfl)
        (fun _ hy ↦ isWeightedJCCFeasible_finThree_iff.mp hy),
      upperPartitionVal_eq_coe_of_isMin (x := 3)
        (isUpperPartitionFeasible_finThree_iff.mpr le_rfl)
        (fun _ hy ↦ isUpperPartitionFeasible_finThree_iff.mp hy)]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

private def finThreeSignedWeight : Fin 3 → ℝ
  | 0 => 3
  | 1 => -1
  | 2 => -1

/-- **Sharpness of scenario-weight nonnegativity on `Fin 3`**: without `∀ s, 0 ≤ p s` (even when
`∑ s, p s = 1`, `0 ≤ τ ≤ 1`, and `f` is bounded below on `Xset`), `IsWeightedJCCFeasible` does not
imply `IsLowerPartitionFeasible`, and `lowerPartitionVal ≤ weightedJCCVal` fails. -/
theorem exists_signed_weight_not_lowerPartitionFeasible_fin_three :
    ∃ (Xset : Set ℝ) (f : ℝ → ℝ) (Xs : Fin 3 → Set ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : ℝ),
      ∑ s, p s = 1 ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ BddBelow (f '' Xset) ∧
      IsWeightedJCCFeasible Xset Xs p τ x ∧
      ¬ IsLowerPartitionFeasible Xset Xs p τ P x ∧
      ¬ (lowerPartitionVal Xset f Xs p τ P ≤ weightedJCCVal Xset f Xs p τ) := by
  let Xs : Fin 3 → Set ℝ := fun _ ↦ Set.Ici 1
  have hpsum : ∑ s : Fin 3, finThreeSignedWeight s = 1 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]
    norm_num [finThreeSignedWeight]
  have hXbdd : BddBelow ((id : ℝ → ℝ) '' Set.Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hjcc0 : IsWeightedJCCFeasible (Set.Ici 0) Xs finThreeSignedWeight 1 0 := by
    refine ⟨le_rfl, ?_⟩
    have hempty : feasibleScenarios Xs (0 : ℝ) = ∅ := by
      ext s; simp [Xs]
    rw [hempty]; norm_num
  have hmin12 : partMinWeight finThreeSignedWeight ({1, 2} : Finset (Fin 3)) = -1 := by
    refine le_antisymm ?_ ?_
    · simpa [finThreeSignedWeight] using
        partMinWeight_le_of_mem (p := finThreeSignedWeight) (B := {1, 2}) (s := 1) (by decide)
    · refine (le_partMinWeight_iff ⟨1, by decide⟩).mpr fun s hs ↦ ?_
      rcases Finset.mem_insert.mp hs with rfl | hs
      · norm_num [finThreeSignedWeight]
      · obtain rfl : s = 2 := Finset.mem_singleton.mp hs
        norm_num [finThreeSignedWeight]
  have hlb_iff : ∀ y : ℝ,
      IsLowerPartitionFeasible (Set.Ici 0) Xs finThreeSignedWeight 1 finThreeSplitPartition y ↔
        1 ≤ y := by
    intro y
    rw [isLowerPartitionFeasible_iff_sum_infeasibleParts_le]
    by_cases hy1 : 1 ≤ y
    · have hempty : infeasibleParts Xs finThreeSplitPartition y = ∅ := by
        ext B
        rw [mem_infeasibleParts_iff]
        simp only [Finset.notMem_empty, iff_false, not_and, Classical.not_not]
        intro _
        exact mem_partFeasibleSet_iff.mpr fun _ _ ↦ hy1
      rw [hempty]
      exact ⟨fun _ ↦ hy1, fun _ ↦ ⟨by change (0 : ℝ) ≤ y; linarith, by norm_num⟩⟩
    · have hy_lt : y < 1 := lt_of_not_ge hy1
      have hall : infeasibleParts Xs finThreeSplitPartition y = {{0}, {1, 2}} := by
        ext B
        rw [mem_infeasibleParts_iff, parts_finThreeSplitPartition]
        refine and_iff_left_of_imp fun hB hx ↦ ?_
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact (mem_partFeasibleSet_iff.mp hx 0 (by decide)).not_gt hy_lt
        · obtain rfl := Finset.mem_singleton.mp hB
          exact (mem_partFeasibleSet_iff.mp hx 1 (by decide)).not_gt hy_lt
      have hne_sets : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
      have hsum2 : ∑ B ∈ infeasibleParts Xs finThreeSplitPartition y,
          partMinWeight finThreeSignedWeight B = 2 := by
        rw [hall, Finset.sum_pair hne_sets, partMinWeight_singleton, hmin12]
        norm_num [finThreeSignedWeight]
      rw [hsum2]
      exact ⟨fun ⟨_, hle⟩ ↦ absurd hle (by norm_num), fun h ↦ (hy1 h).elim⟩
  refine ⟨Set.Ici 0, id, Xs, finThreeSignedWeight, 1, finThreeSplitPartition, 0,
    hpsum, zero_le_one, le_rfl, hXbdd, hjcc0, fun h ↦ by linarith [(hlb_iff 0).mp h], ?_⟩
  rw [lowerPartitionVal_eq_coe_of_isMin (x := 1) ((hlb_iff 1).mpr le_rfl)
      (fun _ hy ↦ (hlb_iff _).mp hy),
    weightedJCCVal_eq_coe_of_isMin (x := 0) hjcc0 (fun _ hy ↦ hy.1)]
  exact not_le.mpr (WithTop.coe_lt_coe.mpr zero_lt_one)

end ChanceConstrained
