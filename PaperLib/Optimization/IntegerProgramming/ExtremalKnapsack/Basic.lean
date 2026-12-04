module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Knapsack Problems: Min-Max Packing and Max-Min Cover

Reusable optimization infrastructure for the minimum-cost maximal knapsack packing problem and the
maximum-profit minimal knapsack cover problem over finite item sets:

1. **Knapsack weight, value, maximal packings, and minimal covers (`Optimization.totalWeight`,
   `Optimization.totalValue`, `Optimization.IsMaximalPacking`, `Optimization.IsMinimalCover`,
   `Optimization.exists_isMaximalPacking`, `Optimization.exists_isMinimalCover`)**:
   - Total weight and additive value over finite subsets, with `@[simp]` algebraic identities.
   - Maximal packing (`IsMaximalPacking w c P`) and minimal cover (`IsMinimalCover w d C`)
     predicates, decidability instances, and greedy existence theorems.
2. **Optimal objective attainment and integer-value bridges (`Optimization.optMinMaxPack`,
   `Optimization.optMaxMinCover`, `Optimization.optMinMaxPackNat`,
   `Optimization.optMaxMinCoverNat`, `Optimization.IsPackApprox`,
   `Optimization.IsCoverApprox`)**:
   - Exact attainment and extrema characterizations (`IsGLB_optMinMaxPack`,
     `exists_isMaximalPacking_eq_optMinMaxPack`, `IsLUB_optMaxMinCover`,
     `exists_isMinimalCover_eq_optMaxMinCover`), integer-valued optimal objectives with real-cast
     bridges, and multiplicative approximation predicates.
3. **Bundled knapsack instances and value-to-weight ratio spread (`Optimization.KnapsackInstance`,
   `Optimization.KnapsackInstance.minRatio`, `Optimization.KnapsackInstance.maxRatio`,
   `Optimization.KnapsackInstance.spread`)**:
   - Bundled positive-weight nonnegative-value knapsack instances, ratio spread bounds
     (`Optimization.KnapsackInstance.one_le_spread`,
     `Optimization.KnapsackInstance.minRatio_mul_le_maxRatio`,
     `Optimization.KnapsackInstance.totalValue_le_spread_mul`).

## Main declarations

- `Optimization.totalWeight`, `Optimization.totalValue`, `Optimization.IsMaximalPacking`,
  `Optimization.IsMinimalCover`, `Optimization.exists_isMaximalPacking`,
  `Optimization.exists_isMinimalCover`, `Optimization.optMinMaxPack`,
  `Optimization.optMaxMinCover`, `Optimization.IsGLB_optMinMaxPack`,
  `Optimization.exists_isMaximalPacking_eq_optMinMaxPack`,
  `Optimization.optMinMaxPack_le_of_isMaximalPacking`, `Optimization.IsLUB_optMaxMinCover`,
  `Optimization.exists_isMinimalCover_eq_optMaxMinCover`,
  `Optimization.le_optMaxMinCover_of_isMinimalCover`, `Optimization.optMinMaxPackNat`,
  `Optimization.natCast_optMinMaxPackNat`, `Optimization.optMaxMinCoverNat`,
  `Optimization.natCast_optMaxMinCoverNat`, `Optimization.IsPackApprox`,
  `Optimization.IsCoverApprox`, `Optimization.KnapsackInstance`,
  `Optimization.KnapsackInstance.minRatio`, `Optimization.KnapsackInstance.maxRatio`,
  `Optimization.KnapsackInstance.spread`, `Optimization.KnapsackInstance.spread_def`,
  `Optimization.KnapsackInstance.minRatio_pos`,
  `Optimization.KnapsackInstance.minRatio_mul_totalWeight_le`,
  `Optimization.KnapsackInstance.totalValue_le_maxRatio_mul`,
  `Optimization.KnapsackInstance.one_le_spread`,
  `Optimization.KnapsackInstance.minRatio_mul_le_maxRatio`,
  `Optimization.KnapsackInstance.totalValue_le_spread_mul`.
-/

@[expose] public section

namespace Optimization

/-! ### Finite-item knapsack weight, value, packings, covers, and ratio spread -/

section BasicDefinitions

/-- Total integer weight of a finite item subset `S`. -/
def totalWeight {ι : Type*} (w : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, w i

/-- Definitional unfolding lemma for `Optimization.totalWeight`. -/
lemma totalWeight_def {ι : Type*} (w : ι → ℕ) (S : Finset ι) :
    totalWeight w S = ∑ i ∈ S, w i := rfl

/-- Total weight of the empty subset is `0`. -/
@[simp, grind =]
lemma totalWeight_empty {ι : Type*} (w : ι → ℕ) : totalWeight w ∅ = 0 := by
  simp [totalWeight]

/-- Total weight of a singleton `{i}` equals `w i`. -/
@[simp, grind =]
lemma totalWeight_singleton {ι : Type*} (w : ι → ℕ) (i : ι) : totalWeight w {i} = w i := by
  simp [totalWeight]

/-- Total weight after inserting an item `i ∉ S`. -/
@[simp]
lemma totalWeight_insert {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {i : ι} {S : Finset ι}
    (hi : i ∉ S) : totalWeight w (insert i S) = w i + totalWeight w S := by
  simp [totalWeight, hi]

/-- Total weight after erasing an item `i ∈ S`. -/
@[simp]
lemma totalWeight_erase {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {i : ι} {S : Finset ι}
    (hi : i ∈ S) : totalWeight w (S.erase i) = totalWeight w S - w i :=
  Nat.eq_sub_of_add_eq (Finset.sum_erase_add _ _ hi)

/-- Additive decomposition of `totalWeight w S` around an element `i ∈ S`. -/
lemma totalWeight_erase_add {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {i : ι} {S : Finset ι}
    (hi : i ∈ S) : totalWeight w (S.erase i) + w i = totalWeight w S := by
  simp [totalWeight, Finset.sum_erase_add _ _ hi]

/-- Total weight of a set difference `T \ S` when `S ⊆ T`. -/
@[simp]
lemma totalWeight_sdiff {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {S T : Finset ι}
    (h : S ⊆ T) : totalWeight w (T \ S) = totalWeight w T - totalWeight w S :=
  Nat.eq_sub_of_add_eq (Finset.sum_sdiff h)

/-- Total weight of a disjoint union `S ∪ T`. -/
@[simp]
lemma totalWeight_union_disjoint {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {S T : Finset ι}
    (h : Disjoint S T) : totalWeight w (S ∪ T) = totalWeight w S + totalWeight w T := by
  simp [totalWeight, Finset.sum_union h]

/-- Monotonicity of `totalWeight` under subset inclusion. -/
lemma totalWeight_subset_le {ι : Type*} (w : ι → ℕ) {S T : Finset ι} (h : S ⊆ T) :
    totalWeight w S ≤ totalWeight w T :=
  Finset.sum_le_sum_of_subset h

/-- Complementary partition identity for `totalWeight`. -/
@[simp]
lemma totalWeight_compl_add {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    (S : Finset ι) : totalWeight w S + totalWeight w Sᶜ = totalWeight w Finset.univ := by
  simp [totalWeight, Finset.sum_add_sum_compl]

/-- Total additive value of a finite item subset `S` taking values in an `AddCommMonoid`. -/
def totalValue {ι β : Type*} [AddCommMonoid β] (v : ι → β) (S : Finset ι) : β :=
  ∑ i ∈ S, v i

/-- Definitional unfolding lemma for `Optimization.totalValue`. -/
lemma totalValue_def {ι β : Type*} [AddCommMonoid β] (v : ι → β) (S : Finset ι) :
    totalValue v S = ∑ i ∈ S, v i := rfl

/-- Total value of the empty subset is `0`. -/
@[simp, grind =]
lemma totalValue_empty {ι β : Type*} [AddCommMonoid β] (v : ι → β) : totalValue v ∅ = 0 := by
  simp [totalValue]

/-- Total value of a singleton `{i}` equals `v i`. -/
@[simp, grind =]
lemma totalValue_singleton {ι β : Type*} [AddCommMonoid β] (v : ι → β) (i : ι) :
    totalValue v {i} = v i := by
  simp [totalValue]

/-- Total value after inserting an item `i ∉ S`. -/
@[simp]
lemma totalValue_insert {ι β : Type*} [DecidableEq ι] [AddCommMonoid β] (v : ι → β)
    {i : ι} {S : Finset ι} (hi : i ∉ S) :
    totalValue v (insert i S) = v i + totalValue v S := by
  simp [totalValue, hi]

/-- Total value after erasing an item `i ∈ S` for group-valued costs. -/
@[simp]
lemma totalValue_erase {ι β : Type*} [DecidableEq ι] [AddCommGroup β] (v : ι → β)
    {i : ι} {S : Finset ι} (hi : i ∈ S) :
    totalValue v (S.erase i) = totalValue v S - v i := by
  simp [totalValue, Finset.sum_erase_eq_sub hi]

/-- Additive decomposition of `totalValue v S` around an element `i ∈ S`. -/
lemma totalValue_erase_add {ι β : Type*} [DecidableEq ι] [AddCommMonoid β] (v : ι → β)
    {i : ι} {S : Finset ι} (hi : i ∈ S) :
    totalValue v (S.erase i) + v i = totalValue v S := by
  simp [totalValue, Finset.sum_erase_add _ _ hi]

/-- Complementary partition identity for `totalValue`. -/
@[simp]
lemma totalValue_compl_add {ι β : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid β]
    (v : ι → β) (S : Finset ι) :
    totalValue v S + totalValue v Sᶜ = totalValue v Finset.univ := by
  simp [totalValue, Finset.sum_add_sum_compl]

/-- Complementary value formula `totalValue v Sᶜ = totalValue v Finset.univ - totalValue v S`. -/
lemma totalValue_compl {ι β : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (v : ι → β) (S : Finset ι) :
    totalValue v Sᶜ = totalValue v Finset.univ - totalValue v S :=
  eq_sub_of_add_eq' (totalValue_compl_add v S)

/-- Total value of a disjoint union `S ∪ T`. -/
lemma totalValue_union_disjoint {ι β : Type*} [DecidableEq ι] [AddCommMonoid β] (v : ι → β)
    {S T : Finset ι} (h : Disjoint S T) :
    totalValue v (S ∪ T) = totalValue v S + totalValue v T := by
  simp [totalValue, Finset.sum_union h]

/-- Nonnegativity of `totalValue` when all item values are nonnegative. -/
lemma totalValue_nonneg {ι : Type*} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset ι) :
    0 ≤ totalValue v S :=
  Finset.sum_nonneg fun i _ ↦ hv i

/-- Monotonicity of `totalValue` under subset inclusion for nonnegative item values. -/
lemma totalValue_subset_le {ι : Type*} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {S T : Finset ι}
    (h : S ⊆ T) : totalValue v S ≤ totalValue v T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ hv i

/-- A subset `P` is a maximal packing for weights `w` and capacity `c` if its total weight is at
most `c` and adding any excluded item strictly exceeds `c`. -/
def IsMaximalPacking {ι : Type*} (w : ι → ℕ) (c : ℕ) (P : Finset ι) : Prop :=
  totalWeight w P ≤ c ∧ ∀ j ∉ P, c < totalWeight w P + w j

/-- Definitional unfolding lemma for `Optimization.IsMaximalPacking`. -/
lemma isMaximalPacking_def {ι : Type*} (w : ι → ℕ) (c : ℕ) (P : Finset ι) :
    IsMaximalPacking w c P ↔ totalWeight w P ≤ c ∧ ∀ j ∉ P, c < totalWeight w P + w j :=
  Iff.rfl

/-- Characterization equivalence for `Optimization.IsMaximalPacking`. -/
lemma isMaximalPacking_iff {ι : Type*} (w : ι → ℕ) (c : ℕ) (P : Finset ι) :
    IsMaximalPacking w c P ↔ totalWeight w P ≤ c ∧ ∀ j ∉ P, c < totalWeight w P + w j :=
  Iff.rfl

/-- Decidability of `Optimization.IsMaximalPacking` over finite item types. -/
instance instDecidablePredIsMaximalPacking {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (c : ℕ) : DecidablePred (IsMaximalPacking w c) := fun P ↦
  decidable_of_iff (totalWeight w P ≤ c ∧ ∀ j : ι, j ∈ P ∨ c < totalWeight w P + w j)
    (by simp [IsMaximalPacking, or_iff_not_imp_left])

/-- A subset `C` is a minimal cover for weights `w` and threshold `d` if its total weight is at
least `d` and removing any included item drops the total weight strictly below `d`. -/
def IsMinimalCover {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ) (C : Finset ι) : Prop :=
  d ≤ totalWeight w C ∧ ∀ j ∈ C, totalWeight w (C.erase j) < d

/-- Definitional unfolding lemma for `Optimization.IsMinimalCover`. -/
lemma isMinimalCover_def {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ) (C : Finset ι) :
    IsMinimalCover w d C ↔ d ≤ totalWeight w C ∧ ∀ j ∈ C, totalWeight w (C.erase j) < d :=
  Iff.rfl

/-- Characterization equivalence for `Optimization.IsMinimalCover`. -/
lemma isMinimalCover_iff {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ) (C : Finset ι) :
    IsMinimalCover w d C ↔ d ≤ totalWeight w C ∧ ∀ j ∈ C, totalWeight w (C.erase j) < d :=
  Iff.rfl

/-- Decidability of `Optimization.IsMinimalCover`. -/
instance instDecidablePredIsMinimalCover {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ) :
    DecidablePred (IsMinimalCover w d) := fun C ↦
  decidable_of_iff (d ≤ totalWeight w C ∧ ∀ j ∈ C, totalWeight w (C.erase j) < d)
    (isMinimalCover_iff w d C).symm

private lemma exists_isMaximalPacking_aux {ι : Type*}
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (c : ℕ) :
    ∀ k : ℕ, ∀ S : Finset ι, totalWeight w S ≤ c → c - totalWeight w S = k →
      ∃ P : Finset ι, IsMaximalPacking w c P := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS hk
    by_cases hmax : ∀ j ∉ S, c < totalWeight w S + w j
    · exact ⟨S, hS, hmax⟩
    · push Not at hmax
      obtain ⟨j, hjS, hjw⟩ := hmax
      have hwj : 0 < w j := hw j
      have hS' : totalWeight w (insert j S) ≤ c := by
        rw [totalWeight_insert w hjS]
        omega
      have hk' : c - totalWeight w (insert j S) < k := by
        rw [totalWeight_insert w hjS]
        omega
      exact ih (c - totalWeight w (insert j S)) hk' (insert j S) hS' rfl

/-- Every knapsack instance with positive item weights admits at least one maximal packing,
constructed via greedy insertion from `∅`. -/
theorem exists_isMaximalPacking {ι : Type*} (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (c : ℕ) : ∃ P : Finset ι, IsMaximalPacking w c P :=
  exists_isMaximalPacking_aux w hw c c ∅ (by simp) (by simp)

private lemma exists_isMinimalCover_aux {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ) :
    ∀ k : ℕ, ∀ S : Finset ι, S.card = k → d ≤ totalWeight w S →
      ∃ C : Finset ι, IsMinimalCover w d C := by
  intro k
  induction k with
  | zero =>
    intro S hcard hd
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨∅, hd, fun j hj ↦ by simp at hj⟩
  | succ k ih =>
    intro S hcard hd
    by_cases hmin : ∀ j ∈ S, totalWeight w (S.erase j) < d
    · exact ⟨S, hd, hmin⟩
    · push Not at hmin
      obtain ⟨j, hjS, hjw⟩ := hmin
      have hcard' : (S.erase j).card = k := by
        rw [Finset.card_erase_of_mem hjS, hcard]
        omega
      exact ih (S.erase j) hcard' hjw

/-- Every knapsack instance with `d ≤ totalWeight w Finset.univ` admits at least one minimal
cover, constructed via greedy deletion from `Finset.univ`. -/
theorem exists_isMinimalCover {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (d : ℕ)
    (hd : d ≤ totalWeight w Finset.univ) : ∃ C : Finset ι, IsMinimalCover w d C :=
  exists_isMinimalCover_aux w d Finset.univ.card Finset.univ rfl hd

/-- Optimal objective value of the minimum-cost maximal knapsack packing problem. -/
noncomputable def optMinMaxPack {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = x}

/-- Definitional unfolding lemma for `Optimization.optMinMaxPack`. -/
lemma optMinMaxPack_def {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) :
    optMinMaxPack w v c =
      sInf {x : ℝ | ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = x} :=
  rfl

/-- Optimal objective value of the maximum-cost minimal knapsack cover problem. -/
noncomputable def optMaxMinCover {ι : Type*} [DecidableEq ι]
    (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x}

/-- Definitional unfolding lemma for `Optimization.optMaxMinCover`. -/
lemma optMaxMinCover_def {ι : Type*} [DecidableEq ι]
    (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) :
    optMaxMinCover w v d =
      sSup {x : ℝ | ∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x} :=
  rfl

private lemma exists_isMaximalPacking_isGLB {ι : Type*} [Finite ι]
    (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) {P₀ : Finset ι} (hP₀ : IsMaximalPacking w c P₀) :
    ∃ P : Finset ι, IsMaximalPacking w c P ∧
      IsGLB {x : ℝ | ∃ Q : Finset ι, IsMaximalPacking w c Q ∧ totalValue v Q = x}
        (totalValue v P) := by
  classical
  let _ := Fintype.ofFinite ι
  let S := Finset.univ.powerset.filter (IsMaximalPacking w c)
  have hS : S.Nonempty :=
    ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hP₀⟩⟩
  obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_mem_eq_inf' hS (totalValue v)
  have hP : IsMaximalPacking w c P := (Finset.mem_filter.mp hPmem).2
  refine ⟨P, hP, ⟨?_, fun y hy ↦ hy ⟨P, hP, rfl⟩⟩⟩
  rintro x ⟨Q, hQ, rfl⟩
  rw [← hPmin]
  exact Finset.inf'_le (totalValue v)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hQ⟩)

/-- When all weights are positive, `optMinMaxPack w v c` is attained by a maximal packing. -/
theorem exists_isMaximalPacking_eq_optMinMaxPack {ι : Type*} [Finite ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℝ) (c : ℕ) :
    ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = optMinMaxPack w v c := by
  obtain ⟨P₀, hP₀⟩ := exists_isMaximalPacking w hw c
  obtain ⟨P, hP, hglb⟩ := exists_isMaximalPacking_isGLB w v c hP₀
  exact ⟨P, hP, (hglb.csInf_eq ⟨totalValue v P, P, hP, rfl⟩).symm⟩

/-- `optMinMaxPack w v c` is the greatest lower bound of values of maximal packings. -/
theorem IsGLB_optMinMaxPack {ι : Type*} [Finite ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℝ) (c : ℕ) :
    IsGLB {x : ℝ | ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = x}
      (optMinMaxPack w v c) := by
  obtain ⟨P₀, hP₀⟩ := exists_isMaximalPacking w hw c
  obtain ⟨P, hP, hglb⟩ := exists_isMaximalPacking_isGLB w v c hP₀
  rwa [optMinMaxPack_def, hglb.csInf_eq ⟨totalValue v P, P, hP, rfl⟩]

/-- Every maximal packing has value at least `optMinMaxPack w v c`. -/
theorem optMinMaxPack_le_of_isMaximalPacking {ι : Type*} [Finite ι]
    (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) {P : Finset ι} (hP : IsMaximalPacking w c P) :
    optMinMaxPack w v c ≤ totalValue v P := by
  obtain ⟨P', hP', hglb⟩ := exists_isMaximalPacking_isGLB w v c hP
  rw [optMinMaxPack_def, hglb.csInf_eq ⟨totalValue v P', P', hP', rfl⟩]
  exact hglb.1 ⟨P, hP, rfl⟩

private lemma exists_isMinimalCover_isLUB {ι : Type*} [Finite ι] [DecidableEq ι]
    (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) {C₀ : Finset ι} (hC₀ : IsMinimalCover w d C₀) :
    ∃ C : Finset ι, IsMinimalCover w d C ∧
      IsLUB {x : ℝ | ∃ Q : Finset ι, IsMinimalCover w d Q ∧ totalValue v Q = x}
        (totalValue v C) := by
  let _ := Fintype.ofFinite ι
  let S := Finset.univ.powerset.filter (IsMinimalCover w d)
  have hS : S.Nonempty :=
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hC₀⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_mem_eq_sup' hS (totalValue v)
  have hC : IsMinimalCover w d C := (Finset.mem_filter.mp hCmem).2
  refine ⟨C, hC, ⟨?_, fun y hy ↦ hy ⟨C, hC, rfl⟩⟩⟩
  rintro x ⟨Q, hQ, rfl⟩
  rw [← hCmax]
  exact Finset.le_sup' (totalValue v)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hQ⟩)

/-- When `d ≤ totalWeight w Finset.univ`, `optMaxMinCover w v d` is attained by a minimal
cover. -/
theorem exists_isMinimalCover_eq_optMaxMinCover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    ∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = optMaxMinCover w v d := by
  obtain ⟨C₀, hC₀⟩ := exists_isMinimalCover w d hd
  obtain ⟨C, hC, hlub⟩ := exists_isMinimalCover_isLUB w v d hC₀
  exact ⟨C, hC, (hlub.csSup_eq ⟨totalValue v C, C, hC, rfl⟩).symm⟩

/-- `optMaxMinCover w v d` is the least upper bound of values of minimal covers when
`d ≤ totalWeight w Finset.univ`. -/
theorem IsLUB_optMaxMinCover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    IsLUB {x : ℝ | ∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x}
      (optMaxMinCover w v d) := by
  obtain ⟨C₀, hC₀⟩ := exists_isMinimalCover w d hd
  obtain ⟨C, hC, hlub⟩ := exists_isMinimalCover_isLUB w v d hC₀
  rwa [optMaxMinCover_def, hlub.csSup_eq ⟨totalValue v C, C, hC, rfl⟩]

/-- Every minimal cover has value at most `optMaxMinCover w v d`. -/
theorem le_optMaxMinCover_of_isMinimalCover {ι : Type*} [Finite ι] [DecidableEq ι]
    (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) {C : Finset ι} (hC : IsMinimalCover w d C) :
    totalValue v C ≤ optMaxMinCover w v d := by
  obtain ⟨C', hC', hlub⟩ := exists_isMinimalCover_isLUB w v d hC
  rw [optMaxMinCover_def, hlub.csSup_eq ⟨totalValue v C', C', hC', rfl⟩]
  exact hlub.1 ⟨C, hC, rfl⟩

/-- Bundled knapsack instance over index type `ι` with positive integer weights and nonnegative
real costs/values. -/
@[ext]
structure KnapsackInstance (ι : Type*) where
  /-- Positive integer item weights. -/
  w : ι → ℕ
  /-- Positivity proof for item weights. -/
  hw : ∀ i, 0 < w i
  /-- Nonnegative real item costs/values. -/
  v : ι → ℝ
  /-- Nonnegativity proof for item costs/values. -/
  hv : ∀ i, 0 ≤ v i

namespace KnapsackInstance

/-- Minimum value-to-weight ratio `v i / w i` over a nonempty finite knapsack instance. -/
noncomputable def minRatio {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ inst.v i / (inst.w i : ℝ))

/-- Maximum value-to-weight ratio `v i / w i` over a nonempty finite knapsack instance. -/
noncomputable def maxRatio {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ inst.v i / (inst.w i : ℝ))

/-- Ratio spread `maxRatio / minRatio` of a nonempty finite knapsack instance. -/
noncomputable def spread {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) : ℝ :=
  maxRatio inst hne / minRatio inst hne

/-- Definitional unfolding lemma for `Optimization.KnapsackInstance.spread`. -/
@[simp, grind =]
lemma spread_def {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι) (hne : Nonempty ι) :
    spread inst hne = maxRatio inst hne / minRatio inst hne :=
  rfl

/-- When all item values are positive, `minRatio` is strictly positive. -/
theorem minRatio_pos {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) (hpos : ∀ i, 0 < inst.v i) : 0 < minRatio inst hne := by
  rw [minRatio, Finset.lt_inf'_iff]
  intro i _
  exact div_pos (hpos i) (Nat.cast_pos.mpr (inst.hw i))

/-- Lower bound on `totalValue inst.v S` via `minRatio * totalWeight inst.w S`. -/
theorem minRatio_mul_totalWeight_le {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) (S : Finset ι) :
    minRatio inst hne * (totalWeight inst.w S : ℝ) ≤ totalValue inst.v S := by
  rw [totalWeight, totalValue, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : minRatio inst hne ≤ inst.v i / (inst.w i : ℝ) :=
    Finset.inf'_le (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i)
  have hwi : (0 : ℝ) < (inst.w i : ℝ) := Nat.cast_pos.mpr (inst.hw i)
  exact (le_div_iff₀ hwi).mp hle

/-- Upper bound on `totalValue inst.v S` via `maxRatio * totalWeight inst.w S`. -/
theorem totalValue_le_maxRatio_mul {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) (S : Finset ι) :
    totalValue inst.v S ≤ maxRatio inst hne * (totalWeight inst.w S : ℝ) := by
  rw [totalWeight, totalValue, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : inst.v i / (inst.w i : ℝ) ≤ maxRatio inst hne :=
    Finset.le_sup' (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i)
  have hwi : (0 : ℝ) < (inst.w i : ℝ) := Nat.cast_pos.mpr (inst.hw i)
  exact (div_le_iff₀ hwi).mp hle

/-- The ratio spread is at least `1` whenever all item values are positive. -/
theorem one_le_spread {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) (hpos : ∀ i, 0 < inst.v i) : 1 ≤ spread inst hne := by
  obtain ⟨i₀⟩ := hne
  have hmin_pos : 0 < minRatio inst ⟨i₀⟩ := minRatio_pos inst ⟨i₀⟩ hpos
  have h1 : minRatio inst ⟨i₀⟩ ≤ inst.v i₀ / (inst.w i₀ : ℝ) :=
    Finset.inf'_le (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i₀)
  have h2 : inst.v i₀ / (inst.w i₀ : ℝ) ≤ maxRatio inst ⟨i₀⟩ :=
    Finset.le_sup' (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i₀)
  exact (one_le_div hmin_pos).mpr (le_trans h1 h2)

/-- Weight-ordered ratio inequality `minRatio * w(S) ≤ maxRatio * w(T)` whenever
`totalWeight inst.w S ≤ totalWeight inst.w T`. -/
theorem minRatio_mul_le_maxRatio {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) {S T : Finset ι}
    (hST : totalWeight inst.w S ≤ totalWeight inst.w T) :
    minRatio inst hne * (totalWeight inst.w S : ℝ) ≤
      maxRatio inst hne * (totalWeight inst.w T : ℝ) := by
  obtain ⟨i₀⟩ := hne
  have hmax_nonneg : 0 ≤ maxRatio inst ⟨i₀⟩ := by
    have hle : inst.v i₀ / (inst.w i₀ : ℝ) ≤ maxRatio inst ⟨i₀⟩ :=
      Finset.le_sup' (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i₀)
    exact le_trans (div_nonneg (inst.hv i₀) (Nat.cast_nonneg _)) hle
  have h1 : minRatio inst ⟨i₀⟩ ≤ maxRatio inst ⟨i₀⟩ := le_trans
    (Finset.inf'_le (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i₀))
    (Finset.le_sup' (fun j ↦ inst.v j / (inst.w j : ℝ)) (Finset.mem_univ i₀))
  have hST_real : (totalWeight inst.w S : ℝ) ≤ (totalWeight inst.w T : ℝ) :=
    Nat.cast_le.mpr hST
  calc
    minRatio inst ⟨i₀⟩ * (totalWeight inst.w S : ℝ)
      ≤ maxRatio inst ⟨i₀⟩ * (totalWeight inst.w S : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ ≤ maxRatio inst ⟨i₀⟩ * (totalWeight inst.w T : ℝ) :=
        mul_le_mul_of_nonneg_left hST_real hmax_nonneg

/-- Value bound via ratio spread: if `totalWeight inst.w S ≤ totalWeight inst.w T` and all item
values are positive, then `totalValue inst.v S ≤ spread inst hne * totalValue inst.v T`. -/
theorem totalValue_le_spread_mul {ι : Type*} [Fintype ι] (inst : KnapsackInstance ι)
    (hne : Nonempty ι) (hpos : ∀ i, 0 < inst.v i) {S T : Finset ι}
    (hST : totalWeight inst.w S ≤ totalWeight inst.w T) :
    totalValue inst.v S ≤ spread inst hne * totalValue inst.v T := by
  have hmin_pos : 0 < minRatio inst hne := minRatio_pos inst hne hpos
  have hspread_nonneg : 0 ≤ spread inst hne := le_trans zero_le_one (one_le_spread inst hne hpos)
  have hS : totalValue inst.v S ≤ maxRatio inst hne * (totalWeight inst.w S : ℝ) :=
    totalValue_le_maxRatio_mul inst hne S
  have hT : minRatio inst hne * (totalWeight inst.w T : ℝ) ≤ totalValue inst.v T :=
    minRatio_mul_totalWeight_le inst hne T
  have hST_real : (totalWeight inst.w S : ℝ) ≤ (totalWeight inst.w T : ℝ) :=
    Nat.cast_le.mpr hST
  have hmax_eq : maxRatio inst hne = spread inst hne * minRatio inst hne := by
    rw [spread_def, div_mul_cancel₀ _ (ne_of_gt hmin_pos)]
  calc
    totalValue inst.v S
      ≤ maxRatio inst hne * (totalWeight inst.w S : ℝ) := hS
    _ = spread inst hne * (minRatio inst hne * (totalWeight inst.w S : ℝ)) := by
        rw [hmax_eq, mul_assoc]
    _ ≤ spread inst hne * (minRatio inst hne * (totalWeight inst.w T : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hspread_nonneg
        exact mul_le_mul_of_nonneg_left hST_real (le_of_lt hmin_pos)
    _ ≤ spread inst hne * totalValue inst.v T :=
        mul_le_mul_of_nonneg_left hT hspread_nonneg

end KnapsackInstance

/-- Integer-valued optimal objective of the minimum-cost maximal knapsack packing problem. -/
noncomputable def optMinMaxPackNat {ι : Type*} (w v : ι → ℕ) (c : ℕ) : ℕ :=
  @dite ℕ
    (∃ x : ℕ, ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = x)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Definitional unfolding lemma for `Optimization.optMinMaxPackNat`. -/
lemma optMinMaxPackNat_def {ι : Type*} (w v : ι → ℕ) (c : ℕ) :
    optMinMaxPackNat w v c =
      @dite ℕ
        (∃ x : ℕ, ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = x)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ 0) :=
  rfl

/-- Every maximal packing has integer cost at least `optMinMaxPackNat w v c`. -/
theorem optMinMaxPackNat_le_of_isMaximalPacking {ι : Type*} (w v : ι → ℕ) (c : ℕ)
    {P : Finset ι} (hP : IsMaximalPacking w c P) :
    optMinMaxPackNat w v c ≤ totalValue v P := by
  have hex : ∃ x : ℕ, ∃ Q : Finset ι, IsMaximalPacking w c Q ∧ totalValue v Q = x :=
    ⟨totalValue v P, P, hP, rfl⟩
  rw [optMinMaxPackNat_def, dite_eq_left hex]
  exact @Nat.find_min' _ (Classical.decPred _) hex (totalValue v P) ⟨P, hP, rfl⟩

/-- When all weights are positive, `optMinMaxPackNat w v c` is attained by a maximal packing. -/
theorem exists_isMaximalPacking_eq_optMinMaxPackNat {ι : Type*} (w v : ι → ℕ)
    (hw : ∀ i, 0 < w i) (c : ℕ) :
    ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = optMinMaxPackNat w v c := by
  obtain ⟨P₀, hP₀⟩ := exists_isMaximalPacking w hw c
  have hex : ∃ x : ℕ, ∃ P : Finset ι, IsMaximalPacking w c P ∧ totalValue v P = x :=
    ⟨totalValue v P₀, P₀, hP₀, rfl⟩
  rw [optMinMaxPackNat_def, dite_eq_left hex]
  exact @Nat.find_spec _ (Classical.decPred _) hex

/-- Real-cast compatibility `(optMinMaxPackNat w v c : ℝ) = optMinMaxPack w (fun i ↦ (v i : ℝ)) c`
when all weights are positive. -/
@[simp]
theorem natCast_optMinMaxPackNat {ι : Type*} [Finite ι] (w v : ι → ℕ)
    (hw : ∀ i, 0 < w i) (c : ℕ) :
    (optMinMaxPackNat w v c : ℝ) = optMinMaxPack w (fun i ↦ (v i : ℝ)) c := by
  obtain ⟨P₁, hP₁, hv₁⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw c
  obtain ⟨P₂, hP₂, hv₂⟩ := exists_isMaximalPacking_eq_optMinMaxPack w hw (fun i ↦ (v i : ℝ)) c
  have hcast : ∀ P : Finset ι,
      ((totalValue v P : ℕ) : ℝ) = totalValue (fun i ↦ (v i : ℝ)) P := by
    intro P; simp [totalValue]
  have h12 : optMinMaxPackNat w v c ≤ totalValue v P₂ :=
    optMinMaxPackNat_le_of_isMaximalPacking w v c hP₂
  have h21 : optMinMaxPack w (fun i ↦ (v i : ℝ)) c ≤ totalValue (fun i ↦ (v i : ℝ)) P₁ :=
    optMinMaxPack_le_of_isMaximalPacking w (fun i ↦ (v i : ℝ)) c hP₁
  rw [← hcast P₁, hv₁] at h21
  have h12' : (optMinMaxPackNat w v c : ℝ) ≤ optMinMaxPack w (fun i ↦ (v i : ℝ)) c := by
    simpa [← hv₂, ← hcast P₂] using (Nat.cast_le (α := ℝ)).mpr h12
  exact le_antisymm h12' h21

/-- Integer-valued optimal objective of the maximum-profit minimal knapsack cover problem. -/
noncomputable def optMaxMinCoverNat {ι : Type*} [DecidableEq ι] (w v : ι → ℕ) (d : ℕ) : ℕ :=
  @dite ℕ
    (∃ b : ℕ, ∀ x : ℕ, (∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x) → x ≤ b)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Definitional unfolding lemma for `Optimization.optMaxMinCoverNat`. -/
lemma optMaxMinCoverNat_def {ι : Type*} [DecidableEq ι] (w v : ι → ℕ) (d : ℕ) :
    optMaxMinCoverNat w v d =
      @dite ℕ
        (∃ b : ℕ, ∀ x : ℕ, (∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x) → x ≤ b)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ 0) :=
  rfl

private lemma exists_upperBound_minimalCover_values {ι : Type*} [Finite ι] [DecidableEq ι]
    (w v : ι → ℕ) (d : ℕ) :
    ∃ b : ℕ, ∀ x : ℕ, (∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x) → x ≤ b := by
  let _ := Fintype.ofFinite ι
  refine ⟨totalValue v Finset.univ, ?_⟩
  rintro x ⟨C, _, rfl⟩
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Every minimal cover has integer profit at most `optMaxMinCoverNat w v d`. -/
theorem le_optMaxMinCoverNat_of_isMinimalCover {ι : Type*} [Finite ι] [DecidableEq ι]
    (w v : ι → ℕ) (d : ℕ) {C : Finset ι} (hC : IsMinimalCover w d C) :
    totalValue v C ≤ optMaxMinCoverNat w v d := by
  have hex := exists_upperBound_minimalCover_values w v d
  rw [optMaxMinCoverNat_def, dite_eq_left hex]
  exact @Nat.find_spec _ (Classical.decPred _) hex (totalValue v C) ⟨C, hC, rfl⟩

/-- When `d ≤ totalWeight w Finset.univ`, `optMaxMinCoverNat w v d` is attained by a minimal
cover. -/
theorem exists_isMinimalCover_eq_optMaxMinCoverNat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w v : ι → ℕ) (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    ∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = optMaxMinCoverNat w v d := by
  obtain ⟨C₀, hC₀⟩ := exists_isMinimalCover w d hd
  have hex := exists_upperBound_minimalCover_values w v d
  rw [optMaxMinCoverNat_def, dite_eq_left hex]
  set M := @Nat.find _ (Classical.decPred _) hex
  by_contra hnone
  push Not at hnone
  have hle0 : totalValue v C₀ ≤ M :=
    @Nat.find_spec _ (Classical.decPred _) hex (totalValue v C₀) ⟨C₀, hC₀, rfl⟩
  have hne0 : totalValue v C₀ ≠ M := hnone C₀ hC₀
  have hMpos : 0 < M := by omega
  have hlt : M - 1 < M := Nat.sub_lt hMpos Nat.zero_lt_one
  have hsub : ∀ x : ℕ, (∃ C : Finset ι, IsMinimalCover w d C ∧ totalValue v C = x) → x ≤ M - 1 := by
    rintro x ⟨C, hC, rfl⟩
    have hxle : totalValue v C ≤ M :=
      @Nat.find_spec _ (Classical.decPred _) hex (totalValue v C) ⟨C, hC, rfl⟩
    have hxne : totalValue v C ≠ M := hnone C hC
    omega
  exact @Nat.find_min _ (Classical.decPred _) hex (M - 1) hlt hsub

/-- Real-cast compatibility `(optMaxMinCoverNat w v d : ℝ) = optMaxMinCover w (fun i ↦ (v i : ℝ)) d`
when `d ≤ totalWeight w Finset.univ`. -/
@[simp]
theorem natCast_optMaxMinCoverNat {ι : Type*} [Fintype ι] [DecidableEq ι] (w v : ι → ℕ)
    (d : ℕ) (hd : d ≤ totalWeight w Finset.univ) :
    (optMaxMinCoverNat w v d : ℝ) = optMaxMinCover w (fun i ↦ (v i : ℝ)) d := by
  obtain ⟨C₁, hC₁, hv₁⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v d hd
  obtain ⟨C₂, hC₂, hv₂⟩ := exists_isMinimalCover_eq_optMaxMinCover w (fun i ↦ (v i : ℝ)) d hd
  have hcast : ∀ C : Finset ι,
      ((totalValue v C : ℕ) : ℝ) = totalValue (fun i ↦ (v i : ℝ)) C := by
    intro C; simp [totalValue]
  have h12 : totalValue v C₂ ≤ optMaxMinCoverNat w v d :=
    le_optMaxMinCoverNat_of_isMinimalCover w v d hC₂
  have h21 : totalValue (fun i ↦ (v i : ℝ)) C₁ ≤ optMaxMinCover w (fun i ↦ (v i : ℝ)) d :=
    le_optMaxMinCover_of_isMinimalCover w (fun i ↦ (v i : ℝ)) d hC₁
  rw [← hcast C₁, hv₁] at h21
  have h12' : optMaxMinCover w (fun i ↦ (v i : ℝ)) d ≤ (optMaxMinCoverNat w v d : ℝ) := by
    simpa [← hv₂, ← hcast C₂] using (Nat.cast_le (α := ℝ)).mpr h12
  exact le_antisymm h21 h12'

/-- A subset `P` is an `α`-approximate solution for minimum-cost maximal packing if `P` is a
maximal packing and `totalValue v P ≤ α * optMinMaxPack w v c`. -/
def IsPackApprox {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) (α : ℝ) (P : Finset ι) : Prop :=
  IsMaximalPacking w c P ∧ totalValue v P ≤ α * optMinMaxPack w v c

/-- Definitional unfolding lemma for `Optimization.IsPackApprox`. -/
lemma isPackApprox_def {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) (α : ℝ) (P : Finset ι) :
    IsPackApprox w v c α P =
      (IsMaximalPacking w c P ∧ totalValue v P ≤ α * optMinMaxPack w v c) :=
  rfl

/-- Characterization equivalence for `Optimization.IsPackApprox`. -/
@[simp, grind =]
lemma isPackApprox_iff {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (c : ℕ) (α : ℝ) (P : Finset ι) :
    IsPackApprox w v c α P ↔
      IsMaximalPacking w c P ∧ totalValue v P ≤ α * optMinMaxPack w v c :=
  Iff.rfl

/-- A subset `C` is an `α`-approximate solution for maximum-profit minimal cover if `C` is a
minimal cover and `optMaxMinCover w v d ≤ α * totalValue v C` (equivalently
`optMaxMinCover w v d / α ≤ totalValue v C` for `0 < α`). -/
def IsCoverApprox {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) (α : ℝ)
    (C : Finset ι) : Prop :=
  IsMinimalCover w d C ∧ optMaxMinCover w v d ≤ α * totalValue v C

/-- Definitional unfolding lemma for `Optimization.IsCoverApprox`. -/
lemma isCoverApprox_def {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) (α : ℝ)
    (C : Finset ι) :
    IsCoverApprox w v d α C =
      (IsMinimalCover w d C ∧ optMaxMinCover w v d ≤ α * totalValue v C) :=
  rfl

/-- Characterization equivalence for `Optimization.IsCoverApprox`. -/
@[simp, grind =]
lemma isCoverApprox_iff {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (v : ι → ℝ) (d : ℕ) (α : ℝ)
    (C : Finset ι) :
    IsCoverApprox w v d α C ↔
      IsMinimalCover w d C ∧ optMaxMinCover w v d ≤ α * totalValue v C :=
  Iff.rfl

/-- Division-form equivalence for `Optimization.IsCoverApprox` when `0 < α`. -/
theorem isCoverApprox_iff_div {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (v : ι → ℝ) (d : ℕ)
    {α : ℝ} (hα : 0 < α) (C : Finset ι) :
    IsCoverApprox w v d α C ↔
      IsMinimalCover w d C ∧ optMaxMinCover w v d / α ≤ totalValue v C := by
  rw [isCoverApprox_iff, div_le_iff₀' hα]

end BasicDefinitions

end Optimization
