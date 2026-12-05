module

public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite-Index Subgroup Slices, Subgroup Growth Sequences, and Cumulative Decompositions

Foundational definitions and slice/count API for subgroup growth and normal subgroup growth on
groups `G`: exact and cumulative finite-index subgroup slices (`Group.subgroupsOfIndex`,
`Group.subgroupsOfIndexLe`, `Group.normalSubgroupsOfIndex`, `Group.normalSubgroupsOfIndexLe`),
pointwise and cumulative subgroup counting functions (`Group.subgroupGrowth`,
`Group.cumulSubgroupGrowth`, `Group.normalSubgroupGrowth`, `Group.cumulNormalSubgroupGrowth`,
guarded at `n = 0`), the finitary subgroup growth class `Group.HasFiniteSubgroupGrowth`, boundary
evaluations at indices `0` and `1`, interval-union and cumulative sum decompositions, monotonicity,
and commutative-group slice coincidence.

## Main declarations

- `Group.subgroupsOfIndex`, `Group.subgroupsOfIndexLe`, `Group.normalSubgroupsOfIndex`,
  `Group.normalSubgroupsOfIndexLe`, `Group.subgroupGrowth`, `Group.cumulSubgroupGrowth`,
  `Group.normalSubgroupGrowth`, `Group.cumulNormalSubgroupGrowth`.
- `Group.HasFiniteSubgroupGrowth`, `Group.hasFiniteSubgroupGrowth_iff`,
  `Group.hasFiniteSubgroupGrowth_iff_forall_subgroupsOfIndexLe`,
  `Group.instHasFiniteSubgroupGrowthOfFinite`.
- `Group.subgroupsOfIndex_one`, `Group.subgroupsOfIndexLe_zero`, `Group.subgroupsOfIndexLe_one`,
  `Group.subgroupsOfIndexLe_eq_biUnion_Icc`, `Group.pairwiseDisjoint_subgroupsOfIndex`,
  `Group.normalSubgroupsOfIndex_one`, `Group.normalSubgroupsOfIndexLe_zero`,
  `Group.normalSubgroupsOfIndexLe_one`, `Group.normalSubgroupsOfIndexLe_eq_biUnion_Icc`.
- `Group.normalSubgroupsOfIndex_eq_subgroupsOfIndex`,
  `Group.normalSubgroupsOfIndexLe_eq_subgroupsOfIndexLe`,
  `Group.normalSubgroupGrowth_eq_subgroupGrowth`,
  `Group.cumulNormalSubgroupGrowth_eq_cumulSubgroupGrowth`.
- `Group.cumulSubgroupGrowth_eq_sum_Icc`, `Group.cumulSubgroupGrowth_eq_sum_range`,
  `Group.cumulNormalSubgroupGrowth_eq_sum_Icc`, `Group.cumulNormalSubgroupGrowth_eq_sum_range`,
  `Group.subgroupGrowth_le_cumulSubgroupGrowth`, `Group.cumulSubgroupGrowth_mono`,
  `Group.normalSubgroupGrowth_le_subgroupGrowth`,
  `Group.cumulNormalSubgroupGrowth_le_cumulSubgroupGrowth`.
-/
public section

namespace Group

/-! ### Subgroup Slices and Counting Functions -/

section SlicesAndCounts
variable (G : Type*) [Group G]

/-- Subgroups of `G` whose `Subgroup.index` equals `n` (finite-index when `n ≠ 0`). -/
def subgroupsOfIndex (n : ℕ) : Set (Subgroup G) := {H : Subgroup G | H.index = n}

/-- Definitional unfolding of `Group.subgroupsOfIndex`. -/
theorem subgroupsOfIndex_def (n : ℕ) : subgroupsOfIndex G n = {H : Subgroup G | H.index = n} := by
  rw [subgroupsOfIndex]

/-- Finite-index subgroups of `G` of index at most `N` (`1 ≤ H.index ∧ H.index ≤ N`). -/
def subgroupsOfIndexLe (N : ℕ) : Set (Subgroup G) := {H : Subgroup G | 1 ≤ H.index ∧ H.index ≤ N}

/-- Definitional unfolding of `Group.subgroupsOfIndexLe`. -/
theorem subgroupsOfIndexLe_def (N : ℕ) :
    subgroupsOfIndexLe G N = {H : Subgroup G | 1 ≤ H.index ∧ H.index ≤ N} := by
  rw [subgroupsOfIndexLe]

/-- Normal subgroups of `G` whose `Subgroup.index` equals `n`. -/
def normalSubgroupsOfIndex (n : ℕ) : Set (Subgroup G) := {H : Subgroup G | H.Normal ∧ H.index = n}

/-- Definitional unfolding of `Group.normalSubgroupsOfIndex`. -/
theorem normalSubgroupsOfIndex_def (n : ℕ) :
    normalSubgroupsOfIndex G n = {H : Subgroup G | H.Normal ∧ H.index = n} := by
  rw [normalSubgroupsOfIndex]

/-- Finite-index normal subgroups of `G` of index at most `N`. -/
def normalSubgroupsOfIndexLe (N : ℕ) : Set (Subgroup G) :=
  {H : Subgroup G | H.Normal ∧ 1 ≤ H.index ∧ H.index ≤ N}

/-- Definitional unfolding of `Group.normalSubgroupsOfIndexLe`. -/
theorem normalSubgroupsOfIndexLe_def (N : ℕ) :
    normalSubgroupsOfIndexLe G N = {H : Subgroup G | H.Normal ∧ 1 ≤ H.index ∧ H.index ≤ N} := by
  rw [normalSubgroupsOfIndexLe]

/-- The number $a_n(G)$ of subgroups of `G` of finite index `n`, guarded to `0` at `n = 0`. -/
noncomputable def subgroupGrowth (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card (subgroupsOfIndex G n)

/-- Definitional unfolding of `Group.subgroupGrowth`. -/
theorem subgroupGrowth_def (n : ℕ) :
    subgroupGrowth G n = if n = 0 then 0 else Nat.card (subgroupsOfIndex G n) := by
  rw [subgroupGrowth]

/-- The cumulative number $s_N(G)$ of finite-index subgroups of `G` of index at most `N`. -/
noncomputable def cumulSubgroupGrowth (N : ℕ) : ℕ := Nat.card (subgroupsOfIndexLe G N)

/-- Definitional unfolding of `Group.cumulSubgroupGrowth`. -/
theorem cumulSubgroupGrowth_def (N : ℕ) :
    cumulSubgroupGrowth G N = Nat.card (subgroupsOfIndexLe G N) := by rw [cumulSubgroupGrowth]

/-- The number $a_n^{\triangleleft}(G)$ of normal subgroups of `G` of finite index `n`. -/
noncomputable def normalSubgroupGrowth (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card (normalSubgroupsOfIndex G n)

/-- Definitional unfolding of `Group.normalSubgroupGrowth`. -/
theorem normalSubgroupGrowth_def (n : ℕ) :
    normalSubgroupGrowth G n = if n = 0 then 0 else Nat.card (normalSubgroupsOfIndex G n) := by
  rw [normalSubgroupGrowth]

/-- Cumulative number $s_N^{\triangleleft}(G)$ of normal subgroups of `G` of index at most `N`. -/
noncomputable def cumulNormalSubgroupGrowth (N : ℕ) : ℕ := Nat.card (normalSubgroupsOfIndexLe G N)

/-- Definitional unfolding of `Group.cumulNormalSubgroupGrowth`. -/
theorem cumulNormalSubgroupGrowth_def (N : ℕ) :
    cumulNormalSubgroupGrowth G N = Nat.card (normalSubgroupsOfIndexLe G N) := by
  rw [cumulNormalSubgroupGrowth]

/-- A group `G` has finite subgroup growth if every positive-index slice is finite. -/
class HasFiniteSubgroupGrowth : Prop where
  /-- Every positive-index subgroup slice `subgroupsOfIndex G n` (`n ≠ 0`) is finite. -/
  finite_subgroupsOfIndex : ∀ {n : ℕ}, n ≠ 0 → (subgroupsOfIndex G n).Finite
end SlicesAndCounts

section SliceAPI
variable {G : Type*} [Group G]

/-- A subgroup `H` belongs to `subgroupsOfIndex G n` iff `H.index = n`. -/
@[simp, grind =] theorem mem_subgroupsOfIndex_iff {n : ℕ} {H : Subgroup G} :
    H ∈ subgroupsOfIndex G n ↔ H.index = n := by rw [subgroupsOfIndex_def]; rfl

/-- The unique subgroup of `G` of index `1` is the whole group `⊤`. -/
theorem subgroupsOfIndex_one : subgroupsOfIndex G 1 = {⊤} := by ext H; simp

/-- Every subgroup in `subgroupsOfIndex G n` for `n ≠ 0` has `Subgroup.FiniteIndex`. -/
theorem finiteIndex_of_mem_subgroupsOfIndex {n : ℕ} (hn : n ≠ 0) {H : Subgroup G}
    (hH : H ∈ subgroupsOfIndex G n) : H.FiniteIndex :=
  ⟨(mem_subgroupsOfIndex_iff.mp hH).symm ▸ hn⟩

/-- A subgroup `H` belongs to `subgroupsOfIndexLe G N` iff `1 ≤ H.index ∧ H.index ≤ N`. -/
@[simp, grind =] theorem mem_subgroupsOfIndexLe_iff {N : ℕ} {H : Subgroup G} :
    H ∈ subgroupsOfIndexLe G N ↔ 1 ≤ H.index ∧ H.index ≤ N := by rw [subgroupsOfIndexLe_def]; rfl

/-- The cumulative finite-index subgroup slice at cutoff `0` is empty. -/
@[simp, grind =] theorem subgroupsOfIndexLe_zero : subgroupsOfIndexLe G 0 = ∅ := by
  ext H; simp only [mem_subgroupsOfIndexLe_iff, Set.mem_empty_iff_false, iff_false]; omega

/-- Every subgroup in `subgroupsOfIndexLe G N` has `Subgroup.FiniteIndex`. -/
theorem finiteIndex_of_mem_subgroupsOfIndexLe {N : ℕ} {H : Subgroup G}
    (hH : H ∈ subgroupsOfIndexLe G N) : H.FiniteIndex :=
  ⟨Nat.one_le_iff_ne_zero.mp (mem_subgroupsOfIndexLe_iff.mp hH).1⟩

/-- The cumulative slice of finite-index subgroups of index at most `1` is `{⊤}`. -/
theorem subgroupsOfIndexLe_one : subgroupsOfIndexLe G 1 = {⊤} := by
  ext H; simp only [mem_subgroupsOfIndexLe_iff, Set.mem_singleton_iff, ← Subgroup.index_eq_one]
  omega

/-- Decomposition of `subgroupsOfIndexLe G N` into `⋃ k ∈ Finset.Icc 1 N, subgroupsOfIndex G k`. -/
theorem subgroupsOfIndexLe_eq_biUnion_Icc (N : ℕ) :
    subgroupsOfIndexLe G N = ⋃ k ∈ Finset.Icc 1 N, subgroupsOfIndex G k := by
  ext H
  simp only [mem_subgroupsOfIndexLe_iff, Set.mem_iUnion, Finset.mem_Icc, mem_subgroupsOfIndex_iff]
  exact ⟨fun h ↦ ⟨H.index, h, rfl⟩, fun ⟨k, hk, hH⟩ ↦ hH ▸ hk⟩

/-- Distinct index slices `subgroupsOfIndex G n` are pairwise disjoint. -/
theorem pairwiseDisjoint_subgroupsOfIndex :
    (Set.univ : Set ℕ).PairwiseDisjoint (subgroupsOfIndex G) :=
  fun _ _ _ _ hmn ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hmn ((mem_subgroupsOfIndex_iff.mp h₁).symm.trans (mem_subgroupsOfIndex_iff.mp h₂))

/-- A subgroup `H` belongs to `normalSubgroupsOfIndex G n` iff `H` is normal of index `n`. -/
@[simp, grind =] theorem mem_normalSubgroupsOfIndex_iff {n : ℕ} {H : Subgroup G} :
    H ∈ normalSubgroupsOfIndex G n ↔ H.Normal ∧ H.index = n := by
  rw [normalSubgroupsOfIndex_def]; rfl

/-- Every normal subgroup of index `n` is a subgroup of index `n`. -/
theorem normalSubgroupsOfIndex_subset_subgroupsOfIndex (n : ℕ) :
    normalSubgroupsOfIndex G n ⊆ subgroupsOfIndex G n :=
  fun _ hH ↦ mem_subgroupsOfIndex_iff.mpr (mem_normalSubgroupsOfIndex_iff.mp hH).2

/-- The unique normal subgroup of `G` of index `1` is `⊤`. -/
theorem normalSubgroupsOfIndex_one : normalSubgroupsOfIndex G 1 = {⊤} := by
  ext H; simp only [mem_normalSubgroupsOfIndex_iff, Subgroup.index_eq_one, Set.mem_singleton_iff,
    and_iff_right_iff_imp]; rintro rfl; infer_instance

/-- Distinct normal-subgroup index slices `normalSubgroupsOfIndex G n` are pairwise disjoint. -/
theorem pairwiseDisjoint_normalSubgroupsOfIndex :
    (Set.univ : Set ℕ).PairwiseDisjoint (normalSubgroupsOfIndex G) :=
  fun _ _ _ _ hmn ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hmn ((mem_normalSubgroupsOfIndex_iff.mp h₁).2.symm.trans
      (mem_normalSubgroupsOfIndex_iff.mp h₂).2)

/-- A subgroup `H` belongs to `normalSubgroupsOfIndexLe G N` iff `H` is normal with
`1 ≤ H.index ∧ H.index ≤ N`. -/
@[simp, grind =] theorem mem_normalSubgroupsOfIndexLe_iff {N : ℕ} {H : Subgroup G} :
    H ∈ normalSubgroupsOfIndexLe G N ↔ H.Normal ∧ 1 ≤ H.index ∧ H.index ≤ N := by
  rw [normalSubgroupsOfIndexLe_def]; rfl

/-- The cumulative finite-index normal subgroup slice at cutoff `0` is empty. -/
@[simp, grind =] theorem normalSubgroupsOfIndexLe_zero : normalSubgroupsOfIndexLe G 0 = ∅ := by
  ext H; simp only [mem_normalSubgroupsOfIndexLe_iff, Set.mem_empty_iff_false, iff_false]; omega

/-- The cumulative slice of finite-index normal subgroups of index at most `1` is `{⊤}`. -/
theorem normalSubgroupsOfIndexLe_one : normalSubgroupsOfIndexLe G 1 = {⊤} := by
  ext H; simp only [mem_normalSubgroupsOfIndexLe_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ Subgroup.index_eq_one.mp (by omega), ?_⟩
  rintro rfl; exact ⟨inferInstance, by simp, by simp⟩

/-- Every normal subgroup of finite index at most `N` belongs to `subgroupsOfIndexLe G N`. -/
theorem normalSubgroupsOfIndexLe_subset_subgroupsOfIndexLe (N : ℕ) :
    normalSubgroupsOfIndexLe G N ⊆ subgroupsOfIndexLe G N :=
  fun _ hH ↦ mem_subgroupsOfIndexLe_iff.mpr (mem_normalSubgroupsOfIndexLe_iff.mp hH).2

/-- Decomposition of `normalSubgroupsOfIndexLe G N` over `1 ≤ k ≤ N`. -/
theorem normalSubgroupsOfIndexLe_eq_biUnion_Icc (N : ℕ) :
    normalSubgroupsOfIndexLe G N = ⋃ k ∈ Finset.Icc 1 N, normalSubgroupsOfIndex G k := by
  ext H; simp only [mem_normalSubgroupsOfIndexLe_iff, Set.mem_iUnion, Finset.mem_Icc,
    mem_normalSubgroupsOfIndex_iff]
  exact ⟨fun ⟨hn, h₁, h₂⟩ ↦ ⟨H.index, ⟨h₁, h₂⟩, hn, rfl⟩, fun ⟨k, hk, hn, hH⟩ ↦ ⟨hn, hH ▸ hk⟩⟩

/-- At index `0`, the guarded subgroup growth count `subgroupGrowth G 0` vanishes. -/
@[simp, grind =] theorem subgroupGrowth_zero : subgroupGrowth G 0 = 0 := by
  simp [subgroupGrowth_def]

/-- Every group `G` has exactly one subgroup of index `1` (`subgroupGrowth G 1 = 1`). -/
@[simp, grind =] theorem subgroupGrowth_one : subgroupGrowth G 1 = 1 := by
  rw [subgroupGrowth_def, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim, subgroupsOfIndex_one,
    Nat.card_coe_set_eq, Set.ncard_singleton]

/-- For `n ≠ 0`, `subgroupGrowth G n` equals `Nat.card (subgroupsOfIndex G n)`. -/
theorem subgroupGrowth_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth G n = Nat.card (subgroupsOfIndex G n) := by simp [subgroupGrowth_def, hn]

/-- At cutoff `0`, the cumulative subgroup growth count `cumulSubgroupGrowth G 0` vanishes. -/
@[simp, grind =] theorem cumulSubgroupGrowth_zero : cumulSubgroupGrowth G 0 = 0 := by
  simp [cumulSubgroupGrowth_def]

/-- Every group `G` has cumulative subgroup growth `1` at cutoff `1`. -/
@[simp, grind =] theorem cumulSubgroupGrowth_one : cumulSubgroupGrowth G 1 = 1 := by
  rw [cumulSubgroupGrowth_def, subgroupsOfIndexLe_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- At index `0`, the guarded normal subgroup growth count `normalSubgroupGrowth G 0` vanishes. -/
@[simp, grind =] theorem normalSubgroupGrowth_zero : normalSubgroupGrowth G 0 = 0 := by
  simp [normalSubgroupGrowth_def]

/-- Every group `G` has exactly one normal subgroup of index `1`. -/
@[simp, grind =] theorem normalSubgroupGrowth_one : normalSubgroupGrowth G 1 = 1 := by
  rw [normalSubgroupGrowth_def, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
    normalSubgroupsOfIndex_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- For `n ≠ 0`, `normalSubgroupGrowth G n` equals `Nat.card (normalSubgroupsOfIndex G n)`. -/
theorem normalSubgroupGrowth_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    normalSubgroupGrowth G n = Nat.card (normalSubgroupsOfIndex G n) := by
  simp [normalSubgroupGrowth_def, hn]

/-- At cutoff `0`, `cumulNormalSubgroupGrowth G 0` vanishes. -/
@[simp, grind =] theorem cumulNormalSubgroupGrowth_zero : cumulNormalSubgroupGrowth G 0 = 0 := by
  simp [cumulNormalSubgroupGrowth_def]

/-- Every group `G` has cumulative normal subgroup growth `1` at cutoff `1`. -/
@[simp, grind =] theorem cumulNormalSubgroupGrowth_one : cumulNormalSubgroupGrowth G 1 = 1 := by
  rw [cumulNormalSubgroupGrowth_def, normalSubgroupsOfIndexLe_one, Nat.card_coe_set_eq,
    Set.ncard_singleton]

/-- Unfolding equivalence characterizing `Group.HasFiniteSubgroupGrowth G`. -/
theorem hasFiniteSubgroupGrowth_iff :
    HasFiniteSubgroupGrowth G ↔ ∀ {n : ℕ}, n ≠ 0 → (subgroupsOfIndex G n).Finite :=
  ⟨fun h ↦ h.finite_subgroupsOfIndex, fun h ↦ ⟨h⟩⟩

/-- Under `HasFiniteSubgroupGrowth G`, `subgroupsOfIndexLe G N` is finite for every `N : ℕ`. -/
theorem HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe [HasFiniteSubgroupGrowth G] (N : ℕ) :
    (subgroupsOfIndexLe G N).Finite := by
  rw [subgroupsOfIndexLe_eq_biUnion_Icc]
  exact (Finset.finite_toSet _).biUnion fun k hk ↦
    HasFiniteSubgroupGrowth.finite_subgroupsOfIndex
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)

/-- `G` has finite subgroup growth iff every cumulative slice `subgroupsOfIndexLe G N` is finite. -/
theorem hasFiniteSubgroupGrowth_iff_forall_subgroupsOfIndexLe :
    HasFiniteSubgroupGrowth G ↔ ∀ N : ℕ, (subgroupsOfIndexLe G N).Finite := by
  refine ⟨fun h N ↦ h.finite_subgroupsOfIndexLe N,
    fun h ↦ ⟨fun {n} hn ↦ (h n).subset fun H hH ↦ ?_⟩⟩
  rw [mem_subgroupsOfIndex_iff] at hH
  exact mem_subgroupsOfIndexLe_iff.mpr ⟨hH ▸ Nat.one_le_iff_ne_zero.mpr hn, hH.le⟩

/-- Under `HasFiniteSubgroupGrowth G`, `normalSubgroupsOfIndex G n` is finite for `n ≠ 0`. -/
theorem HasFiniteSubgroupGrowth.finite_normalSubgroupsOfIndex [HasFiniteSubgroupGrowth G] {n : ℕ}
    (hn : n ≠ 0) : (normalSubgroupsOfIndex G n).Finite :=
  (HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hn).subset
    (normalSubgroupsOfIndex_subset_subgroupsOfIndex n)

/-- Under `HasFiniteSubgroupGrowth G`, `normalSubgroupsOfIndexLe G N` is finite for every `N`. -/
theorem HasFiniteSubgroupGrowth.finite_normalSubgroupsOfIndexLe [HasFiniteSubgroupGrowth G]
    (N : ℕ) : (normalSubgroupsOfIndexLe G N).Finite :=
  (HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe N).subset
    (normalSubgroupsOfIndexLe_subset_subgroupsOfIndexLe N)

/-- Every finite group has finite subgroup growth. -/
instance instHasFiniteSubgroupGrowthOfFinite [Finite G] : HasFiniteSubgroupGrowth G where
  finite_subgroupsOfIndex _ := by
    have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
    exact Set.toFinite _
end SliceAPI

section CommGroupSlices
variable {G : Type*} [CommGroup G]

/-- In a commutative group, `normalSubgroupsOfIndex` agrees with `subgroupsOfIndex`. -/
theorem normalSubgroupsOfIndex_eq_subgroupsOfIndex (n : ℕ) :
    normalSubgroupsOfIndex G n = subgroupsOfIndex G n := by
  ext H; simp only [mem_normalSubgroupsOfIndex_iff, mem_subgroupsOfIndex_iff, and_iff_right_iff_imp]
  intro; infer_instance

/-- In a commutative group, `normalSubgroupsOfIndexLe` agrees with `subgroupsOfIndexLe`. -/
theorem normalSubgroupsOfIndexLe_eq_subgroupsOfIndexLe (N : ℕ) :
    normalSubgroupsOfIndexLe G N = subgroupsOfIndexLe G N := by
  ext H; simp only [mem_normalSubgroupsOfIndexLe_iff, mem_subgroupsOfIndexLe_iff,
    and_iff_right_iff_imp]; intro; infer_instance

/-- In a commutative group, normal subgroup growth coincides with subgroup growth. -/
theorem normalSubgroupGrowth_eq_subgroupGrowth (n : ℕ) :
    normalSubgroupGrowth G n = subgroupGrowth G n := by
  simp only [normalSubgroupGrowth_def, subgroupGrowth_def,
    normalSubgroupsOfIndex_eq_subgroupsOfIndex]

/-- In a commutative group, cumulative normal subgroup growth equals cumulative subgroup growth. -/
theorem cumulNormalSubgroupGrowth_eq_cumulSubgroupGrowth (N : ℕ) :
    cumulNormalSubgroupGrowth G N = cumulSubgroupGrowth G N := by
  simp only [cumulNormalSubgroupGrowth_def, cumulSubgroupGrowth_def,
    normalSubgroupsOfIndexLe_eq_subgroupsOfIndexLe]
end CommGroupSlices

/-! ### Cumulative Sum Decompositions and Monotonicity -/

section CumulativeAndMonotonicity
private lemma sum_Icc_one_eq_sum_range_succ {f : ℕ → ℕ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range (N + 1), f k := by
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), hf, zero_add]

private lemma ncard_cumulative_eq_sum_Icc {α : Type*} {L S : ℕ → Set α} (h0 : L 0 = ∅)
    (hsucc : ∀ N, L (N + 1) = L N ∪ S (N + 1)) (hdisj : ∀ N, Disjoint (L N) (S (N + 1)))
    (hfinL : ∀ N, (L N).Finite) (hfinS : ∀ {n}, n ≠ 0 → (S n).Finite) (N : ℕ) :
    Nat.card ↥(L N) = ∑ k ∈ Finset.Icc 1 N, if k = 0 then 0 else Nat.card ↥(S k) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [hsucc N, Nat.card_coe_set_eq,
      Set.ncard_union_eq (hdisj N) (hfinL N) (hfinS (Nat.succ_ne_zero N)),
      ← Nat.card_coe_set_eq, ih, ← Nat.card_coe_set_eq, Finset.sum_Icc_succ_top (Nat.succ_pos N),
      ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero N h).elim]

/-- Under `HasFiniteSubgroupGrowth G`, `cumulSubgroupGrowth G N` sums `subgroupGrowth G k` over
`1 ≤ k ≤ N`. -/
theorem cumulSubgroupGrowth_eq_sum_Icc (G : Type*) [Group G] [HasFiniteSubgroupGrowth G] (N : ℕ) :
    cumulSubgroupGrowth G N = ∑ k ∈ Finset.Icc 1 N, subgroupGrowth G k := by
  simp_rw [cumulSubgroupGrowth_def, subgroupGrowth_def]
  exact ncard_cumulative_eq_sum_Icc subgroupsOfIndexLe_zero
    (fun M ↦ by ext H; simp only [mem_subgroupsOfIndexLe_iff, Set.mem_union,
      mem_subgroupsOfIndex_iff]; omega)
    (fun M ↦ Set.disjoint_left.mpr fun H h₁ h₂ ↦ by
      simp only [mem_subgroupsOfIndexLe_iff, mem_subgroupsOfIndex_iff] at h₁ h₂; omega)
    HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe
    HasFiniteSubgroupGrowth.finite_subgroupsOfIndex N

/-- Under `HasFiniteSubgroupGrowth G`, `cumulSubgroupGrowth G N` sums `subgroupGrowth G k` over
`Finset.range (N + 1)`. -/
theorem cumulSubgroupGrowth_eq_sum_range (G : Type*) [Group G] [HasFiniteSubgroupGrowth G]
    (N : ℕ) : cumulSubgroupGrowth G N = ∑ k ∈ Finset.range (N + 1), subgroupGrowth G k :=
  (cumulSubgroupGrowth_eq_sum_Icc G N).trans (sum_Icc_one_eq_sum_range_succ subgroupGrowth_zero N)

/-- Under `HasFiniteSubgroupGrowth G`, `cumulNormalSubgroupGrowth G N` sums
`normalSubgroupGrowth G k` over `1 ≤ k ≤ N`. -/
theorem cumulNormalSubgroupGrowth_eq_sum_Icc (G : Type*) [Group G] [HasFiniteSubgroupGrowth G]
    (N : ℕ) : cumulNormalSubgroupGrowth G N = ∑ k ∈ Finset.Icc 1 N, normalSubgroupGrowth G k := by
  simp_rw [cumulNormalSubgroupGrowth_def, normalSubgroupGrowth_def]
  exact ncard_cumulative_eq_sum_Icc normalSubgroupsOfIndexLe_zero
    (fun M ↦ by
      ext H; simp only [mem_normalSubgroupsOfIndexLe_iff, Set.mem_union,
        mem_normalSubgroupsOfIndex_iff]
      exact ⟨fun ⟨hn, h₁, h₂⟩ ↦ (eq_or_lt_of_le h₂).elim (fun hEq ↦ Or.inr ⟨hn, hEq⟩)
        (fun _ ↦ Or.inl ⟨hn, h₁, by omega⟩),
        fun h ↦ h.elim (fun ⟨hn, h₁, _⟩ ↦ ⟨hn, h₁, by omega⟩)
          (fun ⟨hn, _⟩ ↦ ⟨hn, by omega, by omega⟩)⟩)
    (fun M ↦ Set.disjoint_left.mpr fun H h₁ h₂ ↦ by
      simp only [mem_normalSubgroupsOfIndexLe_iff, mem_normalSubgroupsOfIndex_iff] at h₁ h₂; omega)
    HasFiniteSubgroupGrowth.finite_normalSubgroupsOfIndexLe
    HasFiniteSubgroupGrowth.finite_normalSubgroupsOfIndex N

/-- Under `HasFiniteSubgroupGrowth G`, `cumulNormalSubgroupGrowth G N` sums
`normalSubgroupGrowth G k` over `Finset.range (N + 1)`. -/
theorem cumulNormalSubgroupGrowth_eq_sum_range (G : Type*) [Group G] [HasFiniteSubgroupGrowth G]
    (N : ℕ) :
    cumulNormalSubgroupGrowth G N = ∑ k ∈ Finset.range (N + 1), normalSubgroupGrowth G k :=
  (cumulNormalSubgroupGrowth_eq_sum_Icc G N).trans
    (sum_Icc_one_eq_sum_range_succ normalSubgroupGrowth_zero N)
variable {G : Type*} [Group G] [HasFiniteSubgroupGrowth G]

/-- Under `HasFiniteSubgroupGrowth G`, `subgroupGrowth G n ≤ cumulSubgroupGrowth G N` (`n ≤ N`). -/
theorem subgroupGrowth_le_cumulSubgroupGrowth {n N : ℕ} (h : n ≤ N) :
    subgroupGrowth G n ≤ cumulSubgroupGrowth G N := by
  rw [cumulSubgroupGrowth_eq_sum_range]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range_succ_iff.mpr h)

/-- Under `HasFiniteSubgroupGrowth G`, `cumulSubgroupGrowth G` is monotone. -/
theorem cumulSubgroupGrowth_mono : Monotone (cumulSubgroupGrowth G) := fun _ _ hMN ↦ by
  simp only [cumulSubgroupGrowth_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hMN 1))

/-- Under `HasFiniteSubgroupGrowth G`, `normalSubgroupGrowth G n ≤ cumulNormalSubgroupGrowth G N`
for `n ≤ N`. -/
theorem normalSubgroupGrowth_le_cumulNormalSubgroupGrowth {n N : ℕ} (h : n ≤ N) :
    normalSubgroupGrowth G n ≤ cumulNormalSubgroupGrowth G N := by
  rw [cumulNormalSubgroupGrowth_eq_sum_range]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range_succ_iff.mpr h)

/-- Under `HasFiniteSubgroupGrowth G`, `cumulNormalSubgroupGrowth G` is monotone. -/
theorem cumulNormalSubgroupGrowth_mono : Monotone (cumulNormalSubgroupGrowth G) := fun _ _ hMN ↦ by
  simp only [cumulNormalSubgroupGrowth_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hMN 1))

/-- Under `HasFiniteSubgroupGrowth G`, normal subgroup growth is at most subgroup growth. -/
theorem normalSubgroupGrowth_le_subgroupGrowth (n : ℕ) :
    normalSubgroupGrowth G n ≤ subgroupGrowth G n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [normalSubgroupGrowth_of_ne_zero hn, subgroupGrowth_of_ne_zero hn, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (normalSubgroupsOfIndex_subset_subgroupsOfIndex n)
      (HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hn)

/-- Under `HasFiniteSubgroupGrowth G`, cumulative normal subgroup growth is at most cumulative
subgroup growth. -/
theorem cumulNormalSubgroupGrowth_le_cumulSubgroupGrowth (N : ℕ) :
    cumulNormalSubgroupGrowth G N ≤ cumulSubgroupGrowth G N := by
  simp only [cumulNormalSubgroupGrowth_eq_sum_Icc, cumulSubgroupGrowth_eq_sum_Icc]
  exact Finset.sum_le_sum fun k _ ↦ normalSubgroupGrowth_le_subgroupGrowth k
end CumulativeAndMonotonicity

end Group

end
