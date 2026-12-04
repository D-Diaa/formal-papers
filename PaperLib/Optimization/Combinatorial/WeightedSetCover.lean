module

public import PaperLib.Combinatorics.SetFamily.CriticalCover
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted Set Cover, Weighted Set Partitioning, and Downward-Closed Uncrossing

Reusable combinatorial optimization infrastructure for the Weighted Set Cover Problem (WSCP) and
Weighted Set Partitioning Problem (WSPP) over finite set families `ℋ : Finset (Finset α)`:

1. **Set-cover objective (`setCoverCost`)**: additive cost `∑ Q ∈ 𝒞, c Q` over an additive
   commutative monoid `K`, with empty, singleton, insertion, erasure, and subset-monotonicity API.
2. **Nonempty downward closure and cost monotonicity**: `IsNonemptyDownwardClosed` (requiring
   closure under nonempty subsets so `∅` may be excluded from `ℋ`), `IsSetCostMonotone`, and
   `IsStrictSetCostMonotone`.
3. **Weighted set partitioning and budget-preserving uncrossing**: `IsWeightedSetPartition` and
   `exists_isWeightedSetPartition_budget_le_of_cover`, refining any feasible cover `𝒞` in a
   nonempty downward-closed family `ℋ` into a disjoint nonempty partition `P` without increasing
   two simultaneous monotone nonnegative costs `(c, w)` or the cardinality `P.card ≤ 𝒞.card`.
4. **Optimality, strict-monotonicity collapse, and extended optimal values**: `IsOptimalSetCover`,
   `IsOptimalSetPartition`, `IsOptimalSetCover.isWeightedSetPartition_of_strictMono`,
   `optSetCoverCost` and `optSetPartitionCost` in `WithTop K` (mapping infeasible instances to `⊤`),
   and `optSetPartitionCost_eq_optSetCoverCost_of_monotone`.
5. **Binary ILP formulation bridge**: `subfamilyIndicator`, `selectedSubfamily`, `binaryCoverCost`,
   `IsBinaryCoverVector`, and `IsBinaryPartitionVector` built on `Optimization.IsBinary`, proving
   exact feasibility and optimality equivalences for WSCP unconditionally and for WSPP under
   `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty`.
6. **Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3`**: strict-monotone collapse
   witness, overlapping optimal cover under non-strict monotone cost, infinite and finite strict
   WSCP-vs-WSPP gaps when `IsNonemptyDownwardClosed` or `IsSetCostMonotone` fails, and binary
   partition ILP sharpness witnesses.

## Main declarations

- `Optimization.setCoverCost`, `Optimization.setCoverCost_apply`, `Optimization.setCoverCost_empty`,
  `Optimization.setCoverCost_singleton`, `Optimization.setCoverCost_insert_of_notMem`,
  `Optimization.setCoverCost_erase_le`, `Optimization.setCoverCost_mono`.
- `Optimization.IsNonemptyDownwardClosed`, `Optimization.isNonemptyDownwardClosed_of_isLowerSet`,
  `Optimization.IsNonemptyDownwardClosed.singleton_mem`,
  `Optimization.IsNonemptyDownwardClosed.exists_singleton_mem`,
  `Optimization.IsSetCostMonotone`, `Optimization.IsStrictSetCostMonotone`,
  `Optimization.IsStrictSetCostMonotone.isSetCostMonotone`.
- `Optimization.IsWeightedSetPartition`,
  `Optimization.exists_isWeightedSetPartition_budget_le_of_cover`,
  `Optimization.exists_isWeightedSetPartition_cost_le_of_cover`,
  `Optimization.exists_isWeightedSetPartition_of_isCoveredBy`.
- `Optimization.IsOptimalSetCover`, `Optimization.IsOptimalSetPartition`,
  `Optimization.IsOptimalSetCover.isWeightedSetPartition_of_strictMono`,
  `Optimization.optSetCoverCost`, `Optimization.optSetPartitionCost`,
  `Optimization.exists_isOptimalSetCover_of_isCoveredBy`,
  `Optimization.exists_isOptimalSetPartition_of_isCoveredBy`,
  `Optimization.optSetCoverCost_le_optSetPartitionCost`,
  `Optimization.optSetPartitionCost_eq_optSetCoverCost_of_monotone`.
- `Optimization.subfamilyIndicator`, `Optimization.selectedSubfamily`,
  `Optimization.binaryCoverCost`, `Optimization.IsBinaryCoverVector`,
  `Optimization.IsBinaryPartitionVector`, `Optimization.isBinaryCoverVector_subfamilyIndicator_iff`,
  `Optimization.isBinaryPartitionVector_subfamilyIndicator_iff`,
  `Optimization.isOptimalSetCover_iff_binary`, `Optimization.isOptimalSetPartition_iff_binary`.
- `Optimization.wscpFamilyFin3`, `Optimization.wscpStrictCostFin3`,
  `Optimization.isOptimalSetCover_wscpWitnessFin3`,
  `Optimization.exists_isOptimalSetCover_not_isWeightedSetPartition_of_monotone`,
  `Optimization.exists_optSetCoverCost_lt_optSetPartitionCost_of_not_downwardClosed`,
  `Optimization.exists_optSetCoverCost_lt_optSetPartitionCost_of_not_monotone`,
  `Optimization.exists_isBinaryPartitionVector_not_isWeightedSetPartition_fin2`.
-/

@[expose] public section

namespace Optimization

/-! ### Set-cover objective and basic monotonicity -/

section SetCoverCost

variable {α K : Type*}

section AddCommMonoid
variable [AddCommMonoid K]

/-- Total additive cost `∑ Q ∈ 𝒞, c Q` of a subfamily `𝒞 : Finset (Finset α)`. -/
def setCoverCost (c : Finset α → K) (𝒞 : Finset (Finset α)) : K :=
  ∑ Q ∈ 𝒞, c Q

/-- Definitional formula for `setCoverCost`. -/
lemma setCoverCost_def (c : Finset α → K) : setCoverCost c = fun 𝒞 ↦ ∑ Q ∈ 𝒞, c Q := rfl

@[simp, grind =]
lemma setCoverCost_apply (c : Finset α → K) (𝒞 : Finset (Finset α)) :
    setCoverCost c 𝒞 = ∑ Q ∈ 𝒞, c Q := rfl

/-- The cost of an empty subfamily is `0`. -/
theorem setCoverCost_empty (c : Finset α → K) : setCoverCost c ∅ = 0 := by simp

/-- The cost of a singleton subfamily `{Q}` is `c Q`. -/
theorem setCoverCost_singleton (c : Finset α → K) (Q : Finset α) : setCoverCost c {Q} = c Q := by
  simp

/-- Inserting a fresh set `Q ∉ 𝒞` adds `c Q` to `setCoverCost`. -/
theorem setCoverCost_insert_of_notMem [DecidableEq α] (c : Finset α → K)
    {Q : Finset α} {𝒞 : Finset (Finset α)} (hQ : Q ∉ 𝒞) :
    setCoverCost c (insert Q 𝒞) = c Q + setCoverCost c 𝒞 := by
  simp [Finset.sum_insert hQ]

/-- Splitting out a member `Q ∈ 𝒞` from `setCoverCost c 𝒞`. -/
theorem setCoverCost_add_erase [DecidableEq α] (c : Finset α → K)
    {Q : Finset α} {𝒞 : Finset (Finset α)} (hQ : Q ∈ 𝒞) :
    c Q + setCoverCost c (𝒞.erase Q) = setCoverCost c 𝒞 := by
  simpa [setCoverCost_apply] using Finset.add_sum_erase 𝒞 c hQ

end AddCommMonoid

section Ordered
variable [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- A subfamily of nonnegative-cost sets has nonnegative `setCoverCost`. -/
theorem setCoverCost_nonneg {c : Finset α → K} {𝒞 : Finset (Finset α)}
    (hc : ∀ Q ∈ 𝒞, 0 ≤ c Q) : 0 ≤ setCoverCost c 𝒞 :=
  Finset.sum_nonneg hc

/-- Monotonicity of `setCoverCost` under inclusion when added sets have nonnegative cost. -/
theorem setCoverCost_mono {c : Finset α → K} {𝒞₁ 𝒞₂ : Finset (Finset α)}
    (hsub : 𝒞₁ ⊆ 𝒞₂) (hc : ∀ Q ∈ 𝒞₂, Q ∉ 𝒞₁ → 0 ≤ c Q) :
    setCoverCost c 𝒞₁ ≤ setCoverCost c 𝒞₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub hc

/-- Pointwise comparison of cost functions transfers to `setCoverCost`. -/
theorem setCoverCost_le_of_cost_le {c₁ c₂ : Finset α → K} {𝒞 : Finset (Finset α)}
    (hc : ∀ Q ∈ 𝒞, c₁ Q ≤ c₂ Q) : setCoverCost c₁ 𝒞 ≤ setCoverCost c₂ 𝒞 :=
  Finset.sum_le_sum hc

/-- Erasing a nonnegative-cost set `Q` does not increase `setCoverCost`. -/
theorem setCoverCost_erase_le [DecidableEq α] {c : Finset α → K} {𝒞 : Finset (Finset α)}
    {Q : Finset α} (hQ : Q ∈ 𝒞 → 0 ≤ c Q) :
    setCoverCost c (𝒞.erase Q) ≤ setCoverCost c 𝒞 := by
  refine setCoverCost_mono (Finset.erase_subset Q 𝒞) fun R hR hRne ↦ ?_
  have hReq : R = Q := by by_contra hne; exact hRne (Finset.mem_erase.mpr ⟨hne, hR⟩)
  subst hReq; exact hQ hR

/-- Inserting a nonnegative-cost set `Q` increases `setCoverCost` by at most `c Q`. -/
theorem setCoverCost_insert_le [DecidableEq α] {c : Finset α → K}
    {Q : Finset α} {𝒞 : Finset (Finset α)} (hQ : 0 ≤ c Q) :
    setCoverCost c (insert Q 𝒞) ≤ c Q + setCoverCost c 𝒞 := by
  by_cases hmem : Q ∈ 𝒞
  · rw [Finset.insert_eq_of_mem hmem]; exact le_add_of_nonneg_left hQ
  · rw [setCoverCost_insert_of_notMem c hmem]

end Ordered

section StrictOrdered
variable [AddCommMonoid K] [PartialOrder K] [AddLeftStrictMono K]

/-- Erasing a strictly positive-cost member `Q ∈ 𝒞` strictly decreases `setCoverCost`. -/
theorem setCoverCost_erase_lt [DecidableEq α] {c : Finset α → K} {𝒞 : Finset (Finset α)}
    {Q : Finset α} (hQmem : Q ∈ 𝒞) (hQpos : 0 < c Q) :
    setCoverCost c (𝒞.erase Q) < setCoverCost c 𝒞 := by
  rw [← setCoverCost_add_erase c hQmem, add_comm (c Q)]
  simpa [add_zero] using add_lt_add_right hQpos (setCoverCost c (𝒞.erase Q))

end StrictOrdered

end SetCoverCost

/-! ### Nonempty downward-closed set families and set-cost monotonicity -/

section DownwardClosedAndMonotone

variable {α K : Type*}

/-- A finite set family `ℋ` is *nonempty downward-closed* if every nonempty subset `B ⊆ A` of a
member `A ∈ ℋ` also belongs to `ℋ`. This avoids requiring `∅ ∈ ℋ`. -/
def IsNonemptyDownwardClosed (ℋ : Finset (Finset α)) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B.Nonempty → B ⊆ A → B ∈ ℋ

/-- Definitional formula for `IsNonemptyDownwardClosed`. -/
lemma isNonemptyDownwardClosed_def (ℋ : Finset (Finset α)) :
    IsNonemptyDownwardClosed ℋ =
      ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B.Nonempty → B ⊆ A → B ∈ ℋ := rfl

@[simp, grind =]
lemma isNonemptyDownwardClosed_iff (ℋ : Finset (Finset α)) :
    IsNonemptyDownwardClosed ℋ ↔
      ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B.Nonempty → B ⊆ A → B ∈ ℋ := Iff.rfl

/-- Membership transfer along nonempty subsets in a nonempty downward-closed family. -/
theorem IsNonemptyDownwardClosed.mem_of_subset {ℋ : Finset (Finset α)}
    (hdown : IsNonemptyDownwardClosed ℋ) {A B : Finset α}
    (hA : A ∈ ℋ) (hB : B.Nonempty) (hBA : B ⊆ A) : B ∈ ℋ := hdown hA hB hBA

/-- Any `IsLowerSet` family of finsets is automatically nonempty downward-closed. -/
theorem isNonemptyDownwardClosed_of_isLowerSet {ℋ : Finset (Finset α)}
    (hlow : IsLowerSet (ℋ : Set (Finset α))) : IsNonemptyDownwardClosed ℋ :=
  fun _ _ hA _ hBA ↦ hlow hBA hA

/-- If `ℋ` is nonempty downward-closed and `v ∈ A ∈ ℋ`, then `{v} ∈ ℋ`. -/
theorem IsNonemptyDownwardClosed.singleton_mem {ℋ : Finset (Finset α)}
    (hdown : IsNonemptyDownwardClosed ℋ) {A : Finset α} (hA : A ∈ ℋ) {v : α} (hv : v ∈ A) :
    ({v} : Finset α) ∈ ℋ :=
  hdown hA (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hv)

/-- If `ℋ` is nonempty downward-closed and `A ∈ ℋ` is nonempty, then some `{v} ∈ ℋ` with `v ∈
A`. -/
theorem IsNonemptyDownwardClosed.exists_singleton_mem {ℋ : Finset (Finset α)}
    (hdown : IsNonemptyDownwardClosed ℋ) {A : Finset α} (hA : A ∈ ℋ) (hAne : A.Nonempty) :
    ∃ v ∈ A, ({v} : Finset α) ∈ ℋ :=
  let ⟨v, hv⟩ := hAne
  ⟨v, hv, hdown.singleton_mem hA hv⟩

/-- In a nonempty downward-closed family covering `V`, every `v ∈ V` satisfies `{v} ∈ ℋ`. -/
theorem IsNonemptyDownwardClosed.singleton_mem_of_isCoveredBy {ℋ : Finset (Finset α)}
    {V : Finset α} (hdown : IsNonemptyDownwardClosed ℋ) (hcov : ℋ.IsCoveredBy V)
    {v : α} (hv : v ∈ V) : ({v} : Finset α) ∈ ℋ := by
  obtain ⟨A, hA, hvA⟩ := (Finset.isCoveredBy_def ℋ V).mp hcov v hv
  exact hdown.singleton_mem hA hvA

/-- A cost function `c : Finset α → K` is *set-monotone* on `ℋ` if `B ⊆ A` implies `c B ≤ c A`
for all `A, B ∈ ℋ`. -/
def IsSetCostMonotone [LE K] (c : Finset α → K) (ℋ : Finset (Finset α)) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B ∈ ℋ → B ⊆ A → c B ≤ c A

/-- Definitional formula for `IsSetCostMonotone`. -/
lemma isSetCostMonotone_def [LE K] (c : Finset α → K) (ℋ : Finset (Finset α)) :
    IsSetCostMonotone c ℋ = ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B ∈ ℋ → B ⊆ A → c B ≤ c A := rfl

@[simp, grind =]
lemma isSetCostMonotone_iff [LE K] (c : Finset α → K) (ℋ : Finset (Finset α)) :
    IsSetCostMonotone c ℋ ↔ ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B ∈ ℋ → B ⊆ A → c B ≤ c A := Iff.rfl

/-- Subset-monotonicity projection for `IsSetCostMonotone`. -/
theorem IsSetCostMonotone.le_of_subset [LE K] {c : Finset α → K} {ℋ : Finset (Finset α)}
    (hc : IsSetCostMonotone c ℋ) {A B : Finset α} (hA : A ∈ ℋ) (hB : B ∈ ℋ) (hBA : B ⊆ A) :
    c B ≤ c A := hc hA hB hBA

/-- Restricting to a subfamily preserves `IsSetCostMonotone`. -/
theorem IsSetCostMonotone.mono [LE K] {c : Finset α → K} {ℋ₁ ℋ₂ : Finset (Finset α)}
    (hsub : ℋ₁ ⊆ ℋ₂) (hc : IsSetCostMonotone c ℋ₂) : IsSetCostMonotone c ℋ₁ :=
  fun _ _ hA hB hBA ↦ hc (hsub hA) (hsub hB) hBA

/-- Every constant set cost function is set-monotone. -/
theorem isSetCostMonotone_const [Preorder K] (k : K) (ℋ : Finset (Finset α)) :
    IsSetCostMonotone (fun _ ↦ k) ℋ := fun _ _ _ _ _ ↦ le_rfl

/-- A cost function `c : Finset α → K` is *strictly set-monotone* on `ℋ` if `B ⊂ A` implies
`c B < c A` for all `A, B ∈ ℋ`. -/
def IsStrictSetCostMonotone [LT K] (c : Finset α → K) (ℋ : Finset (Finset α)) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B ∈ ℋ → B ⊂ A → c B < c A

/-- Definitional formula for `IsStrictSetCostMonotone`. -/
lemma isStrictSetCostMonotone_def [LT K] (c : Finset α → K) (ℋ : Finset (Finset α)) :
    IsStrictSetCostMonotone c ℋ = ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B ∈ ℋ → B ⊂ A → c B < c A := rfl

@[simp, grind =]
lemma isStrictSetCostMonotone_iff [LT K] (c : Finset α → K) (ℋ : Finset (Finset α)) :
    IsStrictSetCostMonotone c ℋ ↔ ∀ ⦃A B : Finset α⦄, A ∈ ℋ → B ∈ ℋ → B ⊂ A → c B < c A :=
  Iff.rfl

/-- Proper-subset strict-monotonicity projection for `IsStrictSetCostMonotone`. -/
theorem IsStrictSetCostMonotone.lt_of_ssubset [LT K] {c : Finset α → K} {ℋ : Finset (Finset α)}
    (hc : IsStrictSetCostMonotone c ℋ) {A B : Finset α} (hA : A ∈ ℋ) (hB : B ∈ ℋ)
    (hBA : B ⊂ A) : c B < c A := hc hA hB hBA

/-- Restricting to a subfamily preserves `IsStrictSetCostMonotone`. -/
theorem IsStrictSetCostMonotone.mono [LT K] {c : Finset α → K} {ℋ₁ ℋ₂ : Finset (Finset α)}
    (hsub : ℋ₁ ⊆ ℋ₂) (hc : IsStrictSetCostMonotone c ℋ₂) : IsStrictSetCostMonotone c ℋ₁ :=
  fun _ _ hA hB hBA ↦ hc (hsub hA) (hsub hB) hBA

/-- Every strictly set-monotone cost over a partial order is set-monotone. -/
theorem IsStrictSetCostMonotone.isSetCostMonotone [PartialOrder K] {c : Finset α → K}
    {ℋ : Finset (Finset α)} (hc : IsStrictSetCostMonotone c ℋ) : IsSetCostMonotone c ℋ := by
  intro A B hA hB hBA
  by_cases heq : B = A
  · rw [heq]
  · exact (hc hA hB (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, heq⟩)).le

end DownwardClosedAndMonotone

/-! ### Weighted set partitions and budget-preserving uncrossing -/

section WeightedSetPartition

variable {α : Type*}

/-- A subfamily `𝒞 ⊆ ℋ` is a *weighted set partition* of `V` if it covers `V` (`ℋ.IsFamilyCover V
𝒞`), every member `Q ∈ 𝒞` is nonempty, and members of `𝒞` are pairwise disjoint. -/
def IsWeightedSetPartition (ℋ : Finset (Finset α)) (V : Finset α)
    (𝒞 : Finset (Finset α)) : Prop :=
  ℋ.IsFamilyCover V 𝒞 ∧ (∀ Q ∈ 𝒞, Q.Nonempty) ∧ (𝒞 : Set (Finset α)).PairwiseDisjoint id

/-- Definitional formula for `IsWeightedSetPartition`. -/
lemma isWeightedSetPartition_def (ℋ : Finset (Finset α)) (V : Finset α)
    (𝒞 : Finset (Finset α)) :
    IsWeightedSetPartition ℋ V 𝒞 =
      (ℋ.IsFamilyCover V 𝒞 ∧ (∀ Q ∈ 𝒞, Q.Nonempty) ∧
        (𝒞 : Set (Finset α)).PairwiseDisjoint id) := rfl

@[simp, grind =]
lemma isWeightedSetPartition_iff (ℋ : Finset (Finset α)) (V : Finset α)
    (𝒞 : Finset (Finset α)) :
    IsWeightedSetPartition ℋ V 𝒞 ↔
      ℋ.IsFamilyCover V 𝒞 ∧ (∀ Q ∈ 𝒞, Q.Nonempty) ∧
        (𝒞 : Set (Finset α)).PairwiseDisjoint id := Iff.rfl

/-- Every weighted set partition is a family cover. -/
theorem IsWeightedSetPartition.isFamilyCover {ℋ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (h : IsWeightedSetPartition ℋ V 𝒞) : ℋ.IsFamilyCover V 𝒞 := h.1

/-- Every weighted set partition `𝒞` is a subfamily of `ℋ`. -/
theorem IsWeightedSetPartition.subset {ℋ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (h : IsWeightedSetPartition ℋ V 𝒞) : 𝒞 ⊆ ℋ :=
  ((Finset.isFamilyCover_def ℋ V 𝒞).mp h.1).1

/-- Every set in a weighted set partition is nonempty. -/
theorem IsWeightedSetPartition.nonempty_mem {ℋ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (h : IsWeightedSetPartition ℋ V 𝒞) {Q : Finset α} (hQ : Q ∈ 𝒞) :
    Q.Nonempty := h.2.1 Q hQ

/-- Members of a weighted set partition are pairwise disjoint. -/
theorem IsWeightedSetPartition.pairwiseDisjoint {ℋ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (h : IsWeightedSetPartition ℋ V 𝒞) :
    (𝒞 : Set (Finset α)).PairwiseDisjoint id := h.2.2

/-- A weighted set partition certifies `ℋ.IsCoveredBy V`. -/
theorem IsWeightedSetPartition.isCoveredBy {ℋ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (h : IsWeightedSetPartition ℋ V 𝒞) : ℋ.IsCoveredBy V :=
  h.isFamilyCover.isCoveredBy

/-- Enlarging the ambient family `ℋ₁ ⊆ ℋ₂` preserves `IsWeightedSetPartition`. -/
theorem IsWeightedSetPartition.mono_left {ℋ₁ ℋ₂ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (hsub : ℋ₁ ⊆ ℋ₂) (h : IsWeightedSetPartition ℋ₁ V 𝒞) :
    IsWeightedSetPartition ℋ₂ V 𝒞 := ⟨h.1.mono_left hsub, h.2⟩

/-- The empty subfamily is always a weighted set partition of `∅`. -/
theorem isWeightedSetPartition_empty (ℋ : Finset (Finset α)) : IsWeightedSetPartition ℋ ∅ ∅ :=
  ⟨(Finset.isFamilyCover_empty_right ℋ ∅).mpr (Finset.empty_subset ℋ),
   fun _ hQ ↦ False.elim (Finset.notMem_empty _ hQ), by simp⟩

/-- In a weighted set partition, the sum of member cardinalities equals the union cardinality. -/
theorem IsWeightedSetPartition.sum_card_eq_card_biUnion [DecidableEq α]
    {ℋ : Finset (Finset α)} {V : Finset α} {𝒞 : Finset (Finset α)}
    (h : IsWeightedSetPartition ℋ V 𝒞) :
    ∑ Q ∈ 𝒞, Q.card = (𝒞.biUnion id).card :=
  (Finset.card_biUnion fun _ hA _ hB hne ↦ h.pairwiseDisjoint hA hB hne).symm

end WeightedSetPartition

section Uncrossing

variable {α : Type*}

private lemma isFamilyCover_erase_empty [DecidableEq α] {ℋ : Finset (Finset α)}
    {V : Finset α} {𝒞 : Finset (Finset α)} (hcov : ℋ.IsFamilyCover V 𝒞) :
    ℋ.IsFamilyCover V (𝒞.erase ∅) := by
  rw [Finset.isFamilyCover_def] at hcov ⊢
  refine ⟨(Finset.erase_subset ∅ 𝒞).trans hcov.1, fun v hv ↦ ?_⟩
  obtain ⟨Q, hQ, hvQ⟩ := hcov.2 v hv
  refine ⟨Q, Finset.mem_erase.mpr ⟨fun hQ0 ↦ ?_, hQ⟩, hvQ⟩
  subst hQ0; exact Finset.notMem_empty v hvQ

private lemma sum_card_succ_erase_lt [DecidableEq α] {𝒞 : Finset (Finset α)} {Q : Finset α}
    (hQ : Q ∈ 𝒞) : ∑ R ∈ 𝒞.erase Q, (R.card + 1) < ∑ R ∈ 𝒞, (R.card + 1) := by
  have hsum : (Q.card + 1) + ∑ R ∈ 𝒞.erase Q, (R.card + 1) = ∑ R ∈ 𝒞, (R.card + 1) :=
    Finset.add_sum_erase 𝒞 (fun R ↦ R.card + 1) hQ
  omega

private lemma exists_overlap_of_not_pairwiseDisjoint {𝒞 : Finset (Finset α)}
    (hno : ¬ (𝒞 : Set (Finset α)).PairwiseDisjoint id) :
    ∃ A ∈ 𝒞, ∃ B ∈ 𝒞, A ≠ B ∧ ∃ x, x ∈ A ∧ x ∈ B := by
  change ¬ ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ≠ B → Disjoint A B at hno
  push Not at hno
  obtain ⟨A, hA, B, hB, hne, hnd⟩ := hno
  obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hnd
  exact ⟨A, hA, B, hB, hne, x, hxA, hxB⟩

private lemma isFamilyCover_erase_of_subset [DecidableEq α] {ℋ : Finset (Finset α)}
    {V : Finset α} {𝒞 : Finset (Finset α)} (hcov : ℋ.IsFamilyCover V 𝒞) {A B : Finset α}
    (hA : A ∈ 𝒞) (hne : A ≠ B) (hsub : B ⊆ A) : ℋ.IsFamilyCover V (𝒞.erase B) := by
  rw [Finset.isFamilyCover_def] at hcov ⊢
  refine ⟨(Finset.erase_subset B 𝒞).trans hcov.1, fun v hv ↦ ?_⟩
  obtain ⟨Q, hQ, hvQ⟩ := hcov.2 v hv
  by_cases hQB : Q = B
  · subst hQB; exact ⟨A, Finset.mem_erase.mpr ⟨hne, hA⟩, hsub hvQ⟩
  · exact ⟨Q, Finset.mem_erase.mpr ⟨hQB, hQ⟩, hvQ⟩

private lemma sdiff_nonempty_and_ssubset_of_overlap [DecidableEq α] {A B : Finset α}
    (hnot : ¬ B ⊆ A) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) :
    (B \ A).Nonempty ∧ B \ A ⊂ B := by
  obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp hnot
  refine ⟨⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩⟩
  have hxmem : x ∈ B \ A := by rw [heq]; exact hxB
  exact (Finset.mem_sdiff.mp hxmem).2 hxA

private lemma isFamilyCover_insert_sdiff_erase [DecidableEq α] {ℋ : Finset (Finset α)}
    {V : Finset α} {𝒞 : Finset (Finset α)} (hdown : IsNonemptyDownwardClosed ℋ)
    (hcov : ℋ.IsFamilyCover V 𝒞) {A B : Finset α} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) (hne : A ≠ B)
    (hnot : ¬ B ⊆ A) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) :
    ℋ.IsFamilyCover V (insert (B \ A) (𝒞.erase B)) ∧ B \ A ∈ ℋ ∧ B \ A ⊂ B := by
  obtain ⟨hBne, hBss⟩ := sdiff_nonempty_and_ssubset_of_overlap hnot hxA hxB
  rw [Finset.isFamilyCover_def] at hcov ⊢
  have hB'H : B \ A ∈ ℋ := hdown (hcov.1 hB) hBne Finset.sdiff_subset
  refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hB'H, (Finset.erase_subset B 𝒞).trans hcov.1⟩,
    fun v hv ↦ ?_⟩, hB'H, hBss⟩
  obtain ⟨Q, hQ, hvQ⟩ := hcov.2 v hv
  by_cases hQB : Q = B
  · by_cases hvA : v ∈ A
    · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hA⟩), hvA⟩
    · exact ⟨B \ A, Finset.mem_insert_self _ _, Finset.mem_sdiff.mpr ⟨hQB ▸ hvQ, hvA⟩⟩
  · exact ⟨Q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hQB, hQ⟩), hvQ⟩

private lemma sum_card_succ_insert_sdiff_erase_lt [DecidableEq α] {𝒞 : Finset (Finset α)}
    {A B : Finset α} (hB : B ∈ 𝒞) (hBss : B \ A ⊂ B) :
    ∑ R ∈ insert (B \ A) (𝒞.erase B), (R.card + 1) < ∑ R ∈ 𝒞, (R.card + 1) := by
  have hcard : (B \ A).card < B.card := Finset.card_lt_card hBss
  have hsum_ins : ∑ R ∈ insert (B \ A) (𝒞.erase B), (R.card + 1) ≤
      ((B \ A).card + 1) + ∑ R ∈ 𝒞.erase B, (R.card + 1) := by
    by_cases hmem : B \ A ∈ 𝒞.erase B
    · rw [Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
    · rw [Finset.sum_insert hmem]
  have hsum_orig : (B.card + 1) + ∑ R ∈ 𝒞.erase B, (R.card + 1) = ∑ R ∈ 𝒞, (R.card + 1) :=
    Finset.add_sum_erase 𝒞 (fun R ↦ R.card + 1) hB
  omega

private lemma setCoverCost_insert_sdiff_erase_le [DecidableEq α] {K : Type*}
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {ℋ : Finset (Finset α)} {𝒞 : Finset (Finset α)} {c : Finset α → K}
    (hc_mono : IsSetCostMonotone c ℋ) (hc_nonneg : ∀ Q ∈ ℋ, 0 ≤ c Q)
    (h𝒞 : 𝒞 ⊆ ℋ) {A B : Finset α} (hB : B ∈ 𝒞) (hB'H : B \ A ∈ ℋ) :
    setCoverCost c (insert (B \ A) (𝒞.erase B)) ≤ setCoverCost c 𝒞 := by
  by_cases hmem : B \ A ∈ 𝒞.erase B
  · rw [Finset.insert_eq_of_mem hmem]; exact setCoverCost_erase_le fun h ↦ hc_nonneg B (h𝒞 h)
  · rw [setCoverCost_insert_of_notMem c hmem, ← setCoverCost_add_erase c hB]
    exact add_le_add_left (hc_mono (h𝒞 hB) hB'H Finset.sdiff_subset) _

private lemma setCoverCost_insert_sdiff_erase_lt [DecidableEq α] {K : Type*}
    [AddCommMonoid K] [PartialOrder K] [AddLeftStrictMono K]
    {ℋ : Finset (Finset α)} {𝒞 : Finset (Finset α)} {c : Finset α → K}
    (hc_strict : IsStrictSetCostMonotone c ℋ) (hc_pos : ∀ Q ∈ ℋ, 0 < c Q)
    (h𝒞 : 𝒞 ⊆ ℋ) {A B : Finset α} (hB : B ∈ 𝒞) (hB'H : B \ A ∈ ℋ) (hBss : B \ A ⊂ B) :
    setCoverCost c (insert (B \ A) (𝒞.erase B)) < setCoverCost c 𝒞 := by
  by_cases hmem : B \ A ∈ 𝒞.erase B
  · rw [Finset.insert_eq_of_mem hmem]; exact setCoverCost_erase_lt hB (hc_pos B (h𝒞 hB))
  · rw [setCoverCost_insert_of_notMem c hmem, ← setCoverCost_add_erase c hB,
      add_comm (c (B \ A)), add_comm (c B)]
    exact add_lt_add_right (hc_strict (h𝒞 hB) hB'H hBss) (setCoverCost c (𝒞.erase B))

/-- **Budget- and cost-preserving downward-closed uncrossing**: in a nonempty downward-closed
family `ℋ`, any cover `𝒞` of `V` refines to a weighted set partition `P` of `V` without
increasing two simultaneous nonnegative monotone costs `(c, w)` or the cardinality `P.card`. -/
theorem exists_isWeightedSetPartition_budget_le_of_cover
    {K₁ K₂ : Type*}
    [AddCommMonoid K₁] [PartialOrder K₁] [IsOrderedAddMonoid K₁]
    [AddCommMonoid K₂] [PartialOrder K₂] [IsOrderedAddMonoid K₂]
    {ℋ : Finset (Finset α)} {V : Finset α} {𝒞 : Finset (Finset α)}
    {c : Finset α → K₁} {w : Finset α → K₂}
    (hdown : IsNonemptyDownwardClosed ℋ)
    (hc_mono : IsSetCostMonotone c ℋ) (hc_nonneg : ∀ Q ∈ ℋ, 0 ≤ c Q)
    (hw_mono : IsSetCostMonotone w ℋ) (hw_nonneg : ∀ Q ∈ ℋ, 0 ≤ w Q)
    (hcov : ℋ.IsFamilyCover V 𝒞) :
    ∃ P, IsWeightedSetPartition ℋ V P ∧
      setCoverCost c P ≤ setCoverCost c 𝒞 ∧
      setCoverCost w P ≤ setCoverCost w 𝒞 ∧
      P.card ≤ 𝒞.card := by
  classical
  induction hn : ∑ Q ∈ 𝒞, (Q.card + 1) using Nat.strong_induction_on generalizing 𝒞 with
  | ind n ih =>
    have h𝒞sub : 𝒞 ⊆ ℋ := ((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1
    by_cases hEmpty : (∅ : Finset α) ∈ 𝒞
    · have hlt : ∑ Q ∈ 𝒞.erase ∅, (Q.card + 1) < n := hn ▸ sum_card_succ_erase_lt hEmpty
      obtain ⟨P, hP, hcP, hwP, hcardP⟩ := ih _ hlt (isFamilyCover_erase_empty hcov) rfl
      exact ⟨P, hP, hcP.trans (setCoverCost_erase_le fun h ↦ hc_nonneg ∅ (h𝒞sub h)),
        hwP.trans (setCoverCost_erase_le fun h ↦ hw_nonneg ∅ (h𝒞sub h)),
        hcardP.trans Finset.card_erase_le⟩
    · have hne : ∀ Q ∈ 𝒞, Q.Nonempty := fun Q hQ ↦
        Finset.nonempty_iff_ne_empty.mpr fun hQ0 ↦ hEmpty (hQ0 ▸ hQ)
      by_cases hdisj : (𝒞 : Set (Finset α)).PairwiseDisjoint id
      · exact ⟨𝒞, ⟨hcov, hne, hdisj⟩, le_rfl, le_rfl, le_rfl⟩
      · obtain ⟨A, hA, B, hB, hneAB, x, hxA, hxB⟩ := exists_overlap_of_not_pairwiseDisjoint hdisj
        by_cases hsubBA : B ⊆ A
        · have hlt : ∑ Q ∈ 𝒞.erase B, (Q.card + 1) < n := hn ▸ sum_card_succ_erase_lt hB
          obtain ⟨P, hP, hcP, hwP, hcardP⟩ :=
            ih _ hlt (isFamilyCover_erase_of_subset hcov hA hneAB hsubBA) rfl
          exact ⟨P, hP, hcP.trans (setCoverCost_erase_le fun h ↦ hc_nonneg B (h𝒞sub h)),
            hwP.trans (setCoverCost_erase_le fun h ↦ hw_nonneg B (h𝒞sub h)),
            hcardP.trans Finset.card_erase_le⟩
        · obtain ⟨hcov', hB'H, hBss⟩ :=
            isFamilyCover_insert_sdiff_erase hdown hcov hA hB hneAB hsubBA hxA hxB
          have hlt : ∑ Q ∈ insert (B \ A) (𝒞.erase B), (Q.card + 1) < n :=
            hn ▸ sum_card_succ_insert_sdiff_erase_lt hB hBss
          obtain ⟨P, hP, hcP, hwP, hcardP⟩ := ih _ hlt hcov' rfl
          exact ⟨P, hP,
            hcP.trans (setCoverCost_insert_sdiff_erase_le hc_mono hc_nonneg h𝒞sub hB hB'H),
            hwP.trans (setCoverCost_insert_sdiff_erase_le hw_mono hw_nonneg h𝒞sub hB hB'H),
            hcardP.trans ((Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one hB))⟩

/-- Single-cost specialization of `exists_isWeightedSetPartition_budget_le_of_cover`. -/
theorem exists_isWeightedSetPartition_cost_le_of_cover
    {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {ℋ : Finset (Finset α)} {V : Finset α} {𝒞 : Finset (Finset α)} {c : Finset α → K}
    (hdown : IsNonemptyDownwardClosed ℋ)
    (hc_mono : IsSetCostMonotone c ℋ) (hc_nonneg : ∀ Q ∈ ℋ, 0 ≤ c Q)
    (hcov : ℋ.IsFamilyCover V 𝒞) :
    ∃ P, IsWeightedSetPartition ℋ V P ∧ setCoverCost c P ≤ setCoverCost c 𝒞 ∧ P.card ≤ 𝒞.card := by
  obtain ⟨P, hP, hcP, -, hcardP⟩ :=
    exists_isWeightedSetPartition_budget_le_of_cover (w := fun _ ↦ (0 : ℕ))
      hdown hc_mono hc_nonneg (isSetCostMonotone_const 0 ℋ) (fun _ _ ↦ Nat.zero_le 0) hcov
  exact ⟨P, hP, hcP, hcardP⟩

/-- Every nonempty downward-closed covering family admits a weighted set partition. -/
theorem exists_isWeightedSetPartition_of_isCoveredBy {ℋ : Finset (Finset α)} {V : Finset α}
    (hdown : IsNonemptyDownwardClosed ℋ) (hcov : ℋ.IsCoveredBy V) :
    ∃ P, IsWeightedSetPartition ℋ V P := by
  obtain ⟨𝒞, h𝒞⟩ := (Finset.isCoveredBy_iff_exists_isFamilyCover ℋ V).mp hcov
  obtain ⟨P, hP, -, -⟩ := exists_isWeightedSetPartition_cost_le_of_cover (c := fun _ ↦ (0 : ℕ))
    hdown (isSetCostMonotone_const 0 ℋ) (fun _ _ ↦ Nat.zero_le 0) h𝒞
  exact ⟨P, hP⟩

end Uncrossing

/-! ### Optimality, strict-monotonicity collapse, and extended optimal values -/

section Optimality

variable {α K : Type*}

section OptimalPredicates
variable [AddCommMonoid K] [LE K]

/-- A subfamily `𝒞` is an *optimal set cover* of `V` in `ℋ` for cost `c` if it covers `V` and
minimizes `setCoverCost c` among all covers of `V` in `ℋ`. -/
def IsOptimalSetCover (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) (𝒞 : Finset (Finset α)) : Prop :=
  ℋ.IsFamilyCover V 𝒞 ∧ ∀ 𝒞', ℋ.IsFamilyCover V 𝒞' → setCoverCost c 𝒞 ≤ setCoverCost c 𝒞'

/-- Definitional formula for `IsOptimalSetCover`. -/
lemma isOptimalSetCover_def (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) (𝒞 : Finset (Finset α)) :
    IsOptimalSetCover ℋ V c 𝒞 =
      (ℋ.IsFamilyCover V 𝒞 ∧
        ∀ 𝒞', ℋ.IsFamilyCover V 𝒞' → setCoverCost c 𝒞 ≤ setCoverCost c 𝒞') := rfl

@[simp, grind =]
lemma isOptimalSetCover_iff (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) (𝒞 : Finset (Finset α)) :
    IsOptimalSetCover ℋ V c 𝒞 ↔
      ℋ.IsFamilyCover V 𝒞 ∧
        ∀ 𝒞', ℋ.IsFamilyCover V 𝒞' → setCoverCost c 𝒞 ≤ setCoverCost c 𝒞' := Iff.rfl

/-- An optimal set cover is feasible. -/
theorem IsOptimalSetCover.isFamilyCover {ℋ : Finset (Finset α)} {V : Finset α}
    {c : Finset α → K} {𝒞 : Finset (Finset α)} (h : IsOptimalSetCover ℋ V c 𝒞) :
    ℋ.IsFamilyCover V 𝒞 := h.1

/-- An optimal set cover attains cost at most any feasible cover. -/
theorem IsOptimalSetCover.le_cost {ℋ : Finset (Finset α)} {V : Finset α}
    {c : Finset α → K} {𝒞 𝒞' : Finset (Finset α)} (h : IsOptimalSetCover ℋ V c 𝒞)
    (h' : ℋ.IsFamilyCover V 𝒞') : setCoverCost c 𝒞 ≤ setCoverCost c 𝒞' := h.2 𝒞' h'

/-- A subfamily `P` is an *optimal weighted set partition* of `V` in `ℋ` for cost `c` if it is a
weighted set partition and minimizes `setCoverCost c` among all partitions of `V` in `ℋ`. -/
def IsOptimalSetPartition (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) (P : Finset (Finset α)) : Prop :=
  IsWeightedSetPartition ℋ V P ∧
    ∀ P', IsWeightedSetPartition ℋ V P' → setCoverCost c P ≤ setCoverCost c P'

/-- Definitional formula for `IsOptimalSetPartition`. -/
lemma isOptimalSetPartition_def (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) (P : Finset (Finset α)) :
    IsOptimalSetPartition ℋ V c P =
      (IsWeightedSetPartition ℋ V P ∧
        ∀ P', IsWeightedSetPartition ℋ V P' → setCoverCost c P ≤ setCoverCost c P') := rfl

@[simp, grind =]
lemma isOptimalSetPartition_iff (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) (P : Finset (Finset α)) :
    IsOptimalSetPartition ℋ V c P ↔
      IsWeightedSetPartition ℋ V P ∧
        ∀ P', IsWeightedSetPartition ℋ V P' → setCoverCost c P ≤ setCoverCost c P' := Iff.rfl

/-- An optimal weighted set partition is a weighted set partition. -/
theorem IsOptimalSetPartition.isWeightedSetPartition {ℋ : Finset (Finset α)} {V : Finset α}
    {c : Finset α → K} {P : Finset (Finset α)} (h : IsOptimalSetPartition ℋ V c P) :
    IsWeightedSetPartition ℋ V P := h.1

/-- An optimal weighted set partition is a family cover. -/
theorem IsOptimalSetPartition.isFamilyCover {ℋ : Finset (Finset α)} {V : Finset α}
    {c : Finset α → K} {P : Finset (Finset α)} (h : IsOptimalSetPartition ℋ V c P) :
    ℋ.IsFamilyCover V P := h.1.isFamilyCover

/-- An optimal weighted set partition attains cost at most any weighted set partition. -/
theorem IsOptimalSetPartition.le_cost {ℋ : Finset (Finset α)} {V : Finset α}
    {c : Finset α → K} {P P' : Finset (Finset α)} (h : IsOptimalSetPartition ℋ V c P)
    (h' : IsWeightedSetPartition ℋ V P') : setCoverCost c P ≤ setCoverCost c P' := h.2 P' h'

end OptimalPredicates

/-- **Strict-monotonicity partition collapse**: if `ℋ` is nonempty downward-closed and `c` is
strictly set-monotone and strictly positive on `ℋ`, then every optimal set cover `𝒞` is already a
weighted set partition and hence an optimal weighted set partition. -/
theorem IsOptimalSetCover.isWeightedSetPartition_of_strictMono
    [AddCommMonoid K] [PartialOrder K] [AddLeftStrictMono K]
    {ℋ : Finset (Finset α)} {V : Finset α} {c : Finset α → K} {𝒞 : Finset (Finset α)}
    (hdown : IsNonemptyDownwardClosed ℋ)
    (hc_strict : IsStrictSetCostMonotone c ℋ) (hc_pos : ∀ Q ∈ ℋ, 0 < c Q)
    (hopt : IsOptimalSetCover ℋ V c 𝒞) :
    IsWeightedSetPartition ℋ V 𝒞 ∧ IsOptimalSetPartition ℋ V c 𝒞 := by
  classical
  have hcov : ℋ.IsFamilyCover V 𝒞 := hopt.isFamilyCover
  have h𝒞sub : 𝒞 ⊆ ℋ := ((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1
  have hne : ∀ Q ∈ 𝒞, Q.Nonempty := fun Q hQ ↦
    Finset.nonempty_iff_ne_empty.mpr fun hQ0 ↦ by
      subst hQ0
      exact not_lt_of_ge (hopt.le_cost (isFamilyCover_erase_empty hcov))
        (setCoverCost_erase_lt hQ (hc_pos ∅ (h𝒞sub hQ)))
  have hdisj : (𝒞 : Set (Finset α)).PairwiseDisjoint id := by
    by_contra hno
    obtain ⟨A, hA, B, hB, hneAB, x, hxA, hxB⟩ := exists_overlap_of_not_pairwiseDisjoint hno
    by_cases hsubBA : B ⊆ A
    · exact not_lt_of_ge (hopt.le_cost (isFamilyCover_erase_of_subset hcov hA hneAB hsubBA))
        (setCoverCost_erase_lt hB (hc_pos B (h𝒞sub hB)))
    · obtain ⟨hcov', hB'H, hBss⟩ :=
        isFamilyCover_insert_sdiff_erase hdown hcov hA hB hneAB hsubBA hxA hxB
      exact not_lt_of_ge (hopt.le_cost hcov')
        (setCoverCost_insert_sdiff_erase_lt hc_strict hc_pos h𝒞sub hB hB'H hBss)
  have hpart : IsWeightedSetPartition ℋ V 𝒞 := ⟨hcov, hne, hdisj⟩
  exact ⟨hpart, hpart, fun P' hP' ↦ hopt.le_cost hP'.isFamilyCover⟩

section OptValues

variable [AddCommMonoid K] [LinearOrder K]

/-- Extended optimal WSCP value in `WithTop K`, mapping infeasible instances to `⊤`. -/
noncomputable def optSetCoverCost (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) : WithTop K := by
  classical
  exact (ℋ.powerset.filter fun 𝒞 ↦ ℋ.IsFamilyCover V 𝒞).inf fun 𝒞 ↦
    ((setCoverCost c 𝒞 : K) : WithTop K)

/-- Definitional formula for `optSetCoverCost`. -/
lemma optSetCoverCost_def (ℋ : Finset (Finset α)) (V : Finset α) (c : Finset α → K) :
    optSetCoverCost ℋ V c =
      (by classical exact (ℋ.powerset.filter fun 𝒞 ↦ ℋ.IsFamilyCover V 𝒞).inf fun 𝒞 ↦
        ((setCoverCost c 𝒞 : K) : WithTop K)) := rfl

/-- Every feasible set cover upper-bounds `optSetCoverCost`. -/
theorem optSetCoverCost_le_of_isFamilyCover {ℋ : Finset (Finset α)} {V : Finset α}
    (c : Finset α → K) {𝒞 : Finset (Finset α)} (hcov : ℋ.IsFamilyCover V 𝒞) :
    optSetCoverCost ℋ V c ≤ ((setCoverCost c 𝒞 : K) : WithTop K) := by
  classical
  have hmem : 𝒞 ∈ ℋ.powerset.filter fun 𝒞' ↦ ℋ.IsFamilyCover V 𝒞' :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1, hcov⟩
  simpa [optSetCoverCost_def] using
    Finset.inf_le (f := fun 𝒞' ↦ ((setCoverCost c 𝒞' : K) : WithTop K)) hmem

/-- Greatest-lower-bound characterization of `optSetCoverCost` in `WithTop K`. -/
theorem le_optSetCoverCost_iff (ℋ : Finset (Finset α)) (V : Finset α) (c : Finset α → K)
    (a : WithTop K) :
    a ≤ optSetCoverCost ℋ V c ↔
      ∀ 𝒞, ℋ.IsFamilyCover V 𝒞 → a ≤ ((setCoverCost c 𝒞 : K) : WithTop K) := by
  classical
  rw [optSetCoverCost_def, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h 𝒞 hcov ↦ h 𝒞 ⟨((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1, hcov⟩,
    fun h 𝒞 ⟨_, hcov⟩ ↦ h 𝒞 hcov⟩

/-- `optSetCoverCost ℋ V c = ⊤` if and only if `ℋ` fails to cover `V`. -/
@[simp, grind =]
theorem optSetCoverCost_eq_top_iff (ℋ : Finset (Finset α)) (V : Finset α) (c : Finset α → K) :
    optSetCoverCost ℋ V c = ⊤ ↔ ¬ ℋ.IsCoveredBy V := by
  classical
  rw [optSetCoverCost_def, Finset.inf_eq_top_iff, Finset.isCoveredBy_iff_exists_isFamilyCover]
  simp only [Finset.mem_filter, Finset.mem_powerset, WithTop.coe_ne_top, not_exists]
  exact ⟨fun h 𝒞 hcov ↦ h 𝒞 ⟨((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1, hcov⟩,
    fun h 𝒞 ⟨_, hcov⟩ ↦ h 𝒞 hcov⟩

/-- Whenever `ℋ.IsCoveredBy V`, an optimal set cover exists and attains `optSetCoverCost`. -/
theorem exists_isOptimalSetCover_of_isCoveredBy {ℋ : Finset (Finset α)} {V : Finset α}
    (c : Finset α → K) (hcov : ℋ.IsCoveredBy V) :
    ∃ 𝒞, IsOptimalSetCover ℋ V c 𝒞 ∧
      ((setCoverCost c 𝒞 : K) : WithTop K) = optSetCoverCost ℋ V c := by
  classical
  let S := ℋ.powerset.filter fun 𝒞 ↦ ℋ.IsFamilyCover V 𝒞
  obtain ⟨𝒞₀, h𝒞₀⟩ := (Finset.isCoveredBy_iff_exists_isFamilyCover ℋ V).mp hcov
  have hSne : S.Nonempty := ⟨𝒞₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.isFamilyCover_def ℋ V 𝒞₀).mp h𝒞₀).1, h𝒞₀⟩⟩
  obtain ⟨𝒞, h𝒞S, hinf⟩ := Finset.exists_mem_eq_inf S hSne
    fun 𝒞' ↦ ((setCoverCost c 𝒞' : K) : WithTop K)
  have h𝒞cov : ℋ.IsFamilyCover V 𝒞 := (Finset.mem_filter.mp h𝒞S).2
  have heq : ((setCoverCost c 𝒞 : K) : WithTop K) = optSetCoverCost ℋ V c := hinf.symm
  refine ⟨𝒞, ⟨h𝒞cov, fun 𝒞' h𝒞' ↦ ?_⟩, heq⟩
  exact WithTop.coe_le_coe.mp (heq.trans_le (optSetCoverCost_le_of_isFamilyCover c h𝒞'))

/-- Any optimal set cover attains `optSetCoverCost`. -/
theorem IsOptimalSetCover.coe_setCoverCost_eq_optSetCoverCost {ℋ : Finset (Finset α)}
    {V : Finset α} {c : Finset α → K} {𝒞 : Finset (Finset α)}
    (h : IsOptimalSetCover ℋ V c 𝒞) :
    ((setCoverCost c 𝒞 : K) : WithTop K) = optSetCoverCost ℋ V c :=
  le_antisymm
    ((le_optSetCoverCost_iff ℋ V c _).mpr fun _ h' ↦ WithTop.coe_le_coe.mpr (h.le_cost h'))
    (optSetCoverCost_le_of_isFamilyCover c h.isFamilyCover)

/-- Extended optimal WSPP value in `WithTop K`, mapping partition-infeasible instances to `⊤`. -/
noncomputable def optSetPartitionCost (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) : WithTop K := by
  classical
  exact (ℋ.powerset.filter fun P ↦ IsWeightedSetPartition ℋ V P).inf fun P ↦
    ((setCoverCost c P : K) : WithTop K)

/-- Definitional formula for `optSetPartitionCost`. -/
lemma optSetPartitionCost_def (ℋ : Finset (Finset α)) (V : Finset α) (c : Finset α → K) :
    optSetPartitionCost ℋ V c =
      (by classical exact (ℋ.powerset.filter fun P ↦ IsWeightedSetPartition ℋ V P).inf fun P ↦
        ((setCoverCost c P : K) : WithTop K)) := rfl

/-- Every feasible weighted set partition upper-bounds `optSetPartitionCost`. -/
theorem optSetPartitionCost_le_of_isWeightedSetPartition {ℋ : Finset (Finset α)} {V : Finset α}
    (c : Finset α → K) {P : Finset (Finset α)} (hpart : IsWeightedSetPartition ℋ V P) :
    optSetPartitionCost ℋ V c ≤ ((setCoverCost c P : K) : WithTop K) := by
  classical
  have hmem : P ∈ ℋ.powerset.filter fun P' ↦ IsWeightedSetPartition ℋ V P' :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hpart.subset, hpart⟩
  simpa [optSetPartitionCost_def] using
    Finset.inf_le (f := fun P' ↦ ((setCoverCost c P' : K) : WithTop K)) hmem

/-- Greatest-lower-bound characterization of `optSetPartitionCost` in `WithTop K`. -/
theorem le_optSetPartitionCost_iff (ℋ : Finset (Finset α)) (V : Finset α) (c : Finset α → K)
    (a : WithTop K) :
    a ≤ optSetPartitionCost ℋ V c ↔
      ∀ P, IsWeightedSetPartition ℋ V P → a ≤ ((setCoverCost c P : K) : WithTop K) := by
  classical
  rw [optSetPartitionCost_def, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h P hpart ↦ h P ⟨hpart.subset, hpart⟩, fun h P ⟨_, hpart⟩ ↦ h P hpart⟩

/-- `optSetPartitionCost ℋ V c = ⊤` iff no weighted set partition of `V` exists in `ℋ`. -/
@[simp, grind =]
theorem optSetPartitionCost_eq_top_iff (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) :
    optSetPartitionCost ℋ V c = ⊤ ↔ ∀ P, ¬ IsWeightedSetPartition ℋ V P := by
  classical
  rw [optSetPartitionCost_def, Finset.inf_eq_top_iff]
  simp only [Finset.mem_filter, Finset.mem_powerset, WithTop.coe_ne_top]
  exact ⟨fun h P hpart ↦ h P ⟨hpart.subset, hpart⟩, fun h P ⟨_, hpart⟩ ↦ h P hpart⟩

/-- For a nonempty downward-closed family, `optSetPartitionCost = ⊤` iff `¬ ℋ.IsCoveredBy V`. -/
theorem optSetPartitionCost_eq_top_iff_of_downwardClosed {ℋ : Finset (Finset α)}
    (hdown : IsNonemptyDownwardClosed ℋ) (V : Finset α) (c : Finset α → K) :
    optSetPartitionCost ℋ V c = ⊤ ↔ ¬ ℋ.IsCoveredBy V := by
  rw [optSetPartitionCost_eq_top_iff]
  exact ⟨fun hno hcov ↦ let ⟨P, hP⟩ := exists_isWeightedSetPartition_of_isCoveredBy hdown hcov
      hno P hP,
    fun hncov P hP ↦ hncov hP.isCoveredBy⟩

/-- Whenever a weighted set partition exists, an optimal one exists and attains
`optSetPartitionCost`. -/
theorem exists_isOptimalSetPartition_of_exists_isWeightedSetPartition {ℋ : Finset (Finset α)}
    {V : Finset α} (c : Finset α → K) (hex : ∃ P, IsWeightedSetPartition ℋ V P) :
    ∃ P, IsOptimalSetPartition ℋ V c P ∧
      ((setCoverCost c P : K) : WithTop K) = optSetPartitionCost ℋ V c := by
  classical
  let S := ℋ.powerset.filter fun P ↦ IsWeightedSetPartition ℋ V P
  obtain ⟨P₀, hP₀⟩ := hex
  have hSne : S.Nonempty := ⟨P₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hP₀.subset, hP₀⟩⟩
  obtain ⟨P, hPS, hinf⟩ := Finset.exists_mem_eq_inf S hSne
    fun P' ↦ ((setCoverCost c P' : K) : WithTop K)
  have hPpart : IsWeightedSetPartition ℋ V P := (Finset.mem_filter.mp hPS).2
  have heq : ((setCoverCost c P : K) : WithTop K) = optSetPartitionCost ℋ V c := hinf.symm
  refine ⟨P, ⟨hPpart, fun P' hP' ↦ ?_⟩, heq⟩
  exact WithTop.coe_le_coe.mp
    (heq.trans_le (optSetPartitionCost_le_of_isWeightedSetPartition c hP'))

/-- In a nonempty downward-closed covering family, an optimal partition exists and attains
`optSetPartitionCost`. -/
theorem exists_isOptimalSetPartition_of_isCoveredBy {ℋ : Finset (Finset α)} {V : Finset α}
    (c : Finset α → K) (hdown : IsNonemptyDownwardClosed ℋ) (hcov : ℋ.IsCoveredBy V) :
    ∃ P, IsOptimalSetPartition ℋ V c P ∧
      ((setCoverCost c P : K) : WithTop K) = optSetPartitionCost ℋ V c :=
  exists_isOptimalSetPartition_of_exists_isWeightedSetPartition c
    (exists_isWeightedSetPartition_of_isCoveredBy hdown hcov)

/-- Any optimal weighted set partition attains `optSetPartitionCost`. -/
theorem IsOptimalSetPartition.coe_setCoverCost_eq_optSetPartitionCost {ℋ : Finset (Finset α)}
    {V : Finset α} {c : Finset α → K} {P : Finset (Finset α)}
    (h : IsOptimalSetPartition ℋ V c P) :
    ((setCoverCost c P : K) : WithTop K) = optSetPartitionCost ℋ V c :=
  le_antisymm
    ((le_optSetPartitionCost_iff ℋ V c _).mpr fun _ h' ↦ WithTop.coe_le_coe.mpr (h.le_cost h'))
    (optSetPartitionCost_le_of_isWeightedSetPartition c h.isWeightedSetPartition)

/-- Unconditionally, `optSetCoverCost ℋ V c ≤ optSetPartitionCost ℋ V c`. -/
theorem optSetCoverCost_le_optSetPartitionCost (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → K) : optSetCoverCost ℋ V c ≤ optSetPartitionCost ℋ V c :=
  (le_optSetPartitionCost_iff ℋ V c _).mpr fun _ hpart ↦
    optSetCoverCost_le_of_isFamilyCover c hpart.isFamilyCover

/-- **WSCP = WSPP optimal-value equality**: when `ℋ` is nonempty downward-closed and `c` is
set-monotone and nonnegative on `ℋ`, `optSetPartitionCost ℋ V c = optSetCoverCost ℋ V c`. -/
theorem optSetPartitionCost_eq_optSetCoverCost_of_monotone [IsOrderedAddMonoid K]
    {ℋ : Finset (Finset α)} (V : Finset α) {c : Finset α → K}
    (hdown : IsNonemptyDownwardClosed ℋ)
    (hc_mono : IsSetCostMonotone c ℋ) (hc_nonneg : ∀ Q ∈ ℋ, 0 ≤ c Q) :
    optSetPartitionCost ℋ V c = optSetCoverCost ℋ V c := by
  refine le_antisymm ?_ (optSetCoverCost_le_optSetPartitionCost ℋ V c)
  by_cases hcov : ℋ.IsCoveredBy V
  · obtain ⟨𝒞, h𝒞opt, h𝒞eq⟩ := exists_isOptimalSetCover_of_isCoveredBy c hcov
    obtain ⟨P, hP, hcP, -⟩ :=
      exists_isWeightedSetPartition_cost_le_of_cover hdown hc_mono hc_nonneg h𝒞opt.isFamilyCover
    exact (optSetPartitionCost_le_of_isWeightedSetPartition c hP).trans
      ((WithTop.coe_le_coe.mpr hcP).trans_eq h𝒞eq)
  · rw [(optSetCoverCost_eq_top_iff ℋ V c).mpr hcov]; exact le_top

end OptValues

end Optimality

/-! ### Characteristic-vector and binary ILP formulation bridge -/

section BinaryILP

variable {α : Type*}

/-- `{0, 1}` indicator vector `Finset α → ℝ` of a subfamily `𝒞 : Finset (Finset α)`. -/
noncomputable def subfamilyIndicator (𝒞 : Finset (Finset α)) (S : Finset α) : ℝ := by
  classical exact if S ∈ 𝒞 then 1 else 0

/-- Definitional formula for `subfamilyIndicator`. -/
lemma subfamilyIndicator_def (𝒞 : Finset (Finset α)) (S : Finset α) :
    subfamilyIndicator 𝒞 S = (by classical exact if S ∈ 𝒞 then 1 else 0) := rfl

@[simp, grind =]
lemma subfamilyIndicator_of_mem {𝒞 : Finset (Finset α)} {S : Finset α} (hS : S ∈ 𝒞) :
    subfamilyIndicator 𝒞 S = 1 := by classical simp [subfamilyIndicator_def, hS]

@[simp, grind =]
lemma subfamilyIndicator_of_notMem {𝒞 : Finset (Finset α)} {S : Finset α} (hS : S ∉ 𝒞) :
    subfamilyIndicator 𝒞 S = 0 := by classical simp [subfamilyIndicator_def, hS]

/-- Every entry of `subfamilyIndicator 𝒞` is binary (`∈ {0, 1}`). -/
theorem isBinary_subfamilyIndicator (𝒞 : Finset (Finset α)) (S : Finset α) :
    IsBinary (subfamilyIndicator 𝒞 S) := by
  classical rw [subfamilyIndicator_def]; exact isBinary_ite (S ∈ 𝒞)

/-- `subfamilyIndicator 𝒞 S = 1` if and only if `S ∈ 𝒞`. -/
theorem subfamilyIndicator_eq_one_iff {𝒞 : Finset (Finset α)} {S : Finset α} :
    subfamilyIndicator 𝒞 S = 1 ↔ S ∈ 𝒞 := by by_cases hS : S ∈ 𝒞 <;> simp [hS]

/-- `subfamilyIndicator 𝒞 S = 0` if and only if `S ∉ 𝒞`. -/
theorem subfamilyIndicator_eq_zero_iff {𝒞 : Finset (Finset α)} {S : Finset α} :
    subfamilyIndicator 𝒞 S = 0 ↔ S ∉ 𝒞 := by by_cases hS : S ∈ 𝒞 <;> simp [hS]

/-- `subfamilyIndicator` is injective on `Finset (Finset α)`. -/
theorem subfamilyIndicator_injective : Function.Injective (subfamilyIndicator (α := α)) := by
  intro 𝒞₁ 𝒞₂ h; ext S; rw [← subfamilyIndicator_eq_one_iff, ← subfamilyIndicator_eq_one_iff, h]

/-- Subfamily `{S ∈ ℋ | x S = 1}` selected by a vector `x : Finset α → ℝ`. -/
noncomputable def selectedSubfamily (ℋ : Finset (Finset α)) (x : Finset α → ℝ) :
    Finset (Finset α) := by classical exact ℋ.filter fun S ↦ x S = 1

/-- Definitional formula for `selectedSubfamily`. -/
lemma selectedSubfamily_def (ℋ : Finset (Finset α)) (x : Finset α → ℝ) :
    selectedSubfamily ℋ x = (by classical exact ℋ.filter fun S ↦ x S = 1) := rfl

@[simp, grind =]
lemma mem_selectedSubfamily {ℋ : Finset (Finset α)} {x : Finset α → ℝ} {S : Finset α} :
    S ∈ selectedSubfamily ℋ x ↔ S ∈ ℋ ∧ x S = 1 := by
  classical simp [selectedSubfamily_def]

/-- `selectedSubfamily ℋ x` is always contained in `ℋ`. -/
theorem selectedSubfamily_subset (ℋ : Finset (Finset α)) (x : Finset α → ℝ) :
    selectedSubfamily ℋ x ⊆ ℋ := fun _ hS ↦ (mem_selectedSubfamily.mp hS).1

/-- Round-trip `selectedSubfamily ℋ (subfamilyIndicator 𝒞) = 𝒞` for `𝒞 ⊆ ℋ`. -/
@[simp]
theorem selectedSubfamily_subfamilyIndicator {ℋ 𝒞 : Finset (Finset α)} (h𝒞 : 𝒞 ⊆ ℋ) :
    selectedSubfamily ℋ (subfamilyIndicator 𝒞) = 𝒞 := by
  ext S; simp only [mem_selectedSubfamily, subfamilyIndicator_eq_one_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h𝒞 h, h⟩⟩

/-- Round-trip `subfamilyIndicator (selectedSubfamily ℋ x) = x` for binary vectors supported on
`ℋ`. -/
theorem subfamilyIndicator_selectedSubfamily {ℋ : Finset (Finset α)} {x : Finset α → ℝ}
    (hbin : ∀ S, IsBinary (x S)) (hsupp : ∀ S, S ∉ ℋ → x S = 0) :
    subfamilyIndicator (selectedSubfamily ℋ x) = x := by
  funext S
  by_cases hS : S ∈ ℋ
  · by_cases hx : x S = 1
    · simp [hS, hx]
    · have hnot : S ∉ selectedSubfamily ℋ x := fun hmem ↦ hx (mem_selectedSubfamily.mp hmem).2
      rw [subfamilyIndicator_of_notMem hnot, (hbin S).eq_zero_of_ne_one hx]
  · have hnot : S ∉ selectedSubfamily ℋ x := fun hmem ↦ hS (mem_selectedSubfamily.mp hmem).1
    rw [subfamilyIndicator_of_notMem hnot, hsupp S hS]

/-- Linear ILP objective `∑ S ∈ ℋ, c S * x S` on `x : Finset α → ℝ`. -/
def binaryCoverCost (ℋ : Finset (Finset α)) (c : Finset α → ℝ) (x : Finset α → ℝ) : ℝ :=
  ∑ S ∈ ℋ, c S * x S

/-- Definitional formula for `binaryCoverCost`. -/
lemma binaryCoverCost_def (ℋ : Finset (Finset α)) (c : Finset α → ℝ) :
    binaryCoverCost ℋ c = fun x ↦ ∑ S ∈ ℋ, c S * x S := rfl

@[simp, grind =]
lemma binaryCoverCost_apply (ℋ : Finset (Finset α)) (c x : Finset α → ℝ) :
    binaryCoverCost ℋ c x = ∑ S ∈ ℋ, c S * x S := rfl

/-- On `𝒞 ⊆ ℋ`, `binaryCoverCost ℋ c (subfamilyIndicator 𝒞)` equals `setCoverCost c 𝒞`. -/
theorem binaryCoverCost_subfamilyIndicator {ℋ 𝒞 : Finset (Finset α)} (c : Finset α → ℝ)
    (h𝒞 : 𝒞 ⊆ ℋ) : binaryCoverCost ℋ c (subfamilyIndicator 𝒞) = setCoverCost c 𝒞 := by
  classical
  rw [binaryCoverCost_apply, setCoverCost_apply]
  rw [← Finset.sum_subset h𝒞 (fun S _ hS ↦ by simp [hS])]
  exact Finset.sum_congr rfl fun S hS ↦ by simp [hS]

/-- For binary vectors supported on `ℋ`, `setCoverCost` of `selectedSubfamily` equals
`binaryCoverCost`. -/
theorem setCoverCost_selectedSubfamily {ℋ : Finset (Finset α)} {x : Finset α → ℝ}
    (c : Finset α → ℝ) (hbin : ∀ S, IsBinary (x S)) (hsupp : ∀ S, S ∉ ℋ → x S = 0) :
    setCoverCost c (selectedSubfamily ℋ x) = binaryCoverCost ℋ c x := by
  conv_rhs => rw [← subfamilyIndicator_selectedSubfamily hbin hsupp]
  exact (binaryCoverCost_subfamilyIndicator c (selectedSubfamily_subset ℋ x)).symm

section Decidable

variable [DecidableEq α]

/-- Binary ILP feasibility for WSCP: `x` is binary everywhere, vanishes outside `ℋ`, and
satisfies `1 ≤ ∑ S ∈ ℋ with v ∈ S, x S` for every `v ∈ V`. -/
def IsBinaryCoverVector (ℋ : Finset (Finset α)) (V : Finset α) (x : Finset α → ℝ) : Prop :=
  (∀ S, IsBinary (x S)) ∧ (∀ S, S ∉ ℋ → x S = 0) ∧ ∀ v ∈ V, 1 ≤ ∑ S ∈ ℋ with v ∈ S, x S

/-- Definitional formula for `IsBinaryCoverVector`. -/
lemma isBinaryCoverVector_def (ℋ : Finset (Finset α)) (V : Finset α) (x : Finset α → ℝ) :
    IsBinaryCoverVector ℋ V x =
      ((∀ S, IsBinary (x S)) ∧ (∀ S, S ∉ ℋ → x S = 0) ∧
        ∀ v ∈ V, 1 ≤ ∑ S ∈ ℋ with v ∈ S, x S) := rfl

@[simp, grind =]
lemma isBinaryCoverVector_iff (ℋ : Finset (Finset α)) (V : Finset α) (x : Finset α → ℝ) :
    IsBinaryCoverVector ℋ V x ↔
      (∀ S, IsBinary (x S)) ∧ (∀ S, S ∉ ℋ → x S = 0) ∧
        ∀ v ∈ V, 1 ≤ ∑ S ∈ ℋ with v ∈ S, x S := Iff.rfl

/-- Binariness projection of `IsBinaryCoverVector`. -/
theorem IsBinaryCoverVector.isBinary {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryCoverVector ℋ V x) (S : Finset α) : IsBinary (x S) := hx.1 S

/-- Support-vanishing projection of `IsBinaryCoverVector`. -/
theorem IsBinaryCoverVector.eq_zero_of_notMem {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryCoverVector ℋ V x) {S : Finset α} (hS : S ∉ ℋ) :
    x S = 0 := hx.2.1 S hS

/-- Covering-sum inequality projection of `IsBinaryCoverVector`. -/
theorem IsBinaryCoverVector.one_le_sum {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryCoverVector ℋ V x) {v : α} (hv : v ∈ V) :
    1 ≤ ∑ S ∈ ℋ with v ∈ S, x S := hx.2.2 v hv

/-- Binary ILP feasibility for WSPP: `x` is binary everywhere, vanishes outside `ℋ`, and
satisfies `∑ S ∈ ℋ with v ∈ S, x S = 1` for every `v ∈ V`. -/
def IsBinaryPartitionVector (ℋ : Finset (Finset α)) (V : Finset α) (x : Finset α → ℝ) : Prop :=
  (∀ S, IsBinary (x S)) ∧ (∀ S, S ∉ ℋ → x S = 0) ∧ ∀ v ∈ V, ∑ S ∈ ℋ with v ∈ S, x S = 1

/-- Definitional formula for `IsBinaryPartitionVector`. -/
lemma isBinaryPartitionVector_def (ℋ : Finset (Finset α)) (V : Finset α) (x : Finset α → ℝ) :
    IsBinaryPartitionVector ℋ V x =
      ((∀ S, IsBinary (x S)) ∧ (∀ S, S ∉ ℋ → x S = 0) ∧
        ∀ v ∈ V, ∑ S ∈ ℋ with v ∈ S, x S = 1) := rfl

@[simp, grind =]
lemma isBinaryPartitionVector_iff (ℋ : Finset (Finset α)) (V : Finset α) (x : Finset α → ℝ) :
    IsBinaryPartitionVector ℋ V x ↔
      (∀ S, IsBinary (x S)) ∧ (∀ S, S ∉ ℋ → x S = 0) ∧
        ∀ v ∈ V, ∑ S ∈ ℋ with v ∈ S, x S = 1 := Iff.rfl

/-- Binariness projection of `IsBinaryPartitionVector`. -/
theorem IsBinaryPartitionVector.isBinary {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryPartitionVector ℋ V x) (S : Finset α) : IsBinary (x S) :=
  hx.1 S

/-- Support-vanishing projection of `IsBinaryPartitionVector`. -/
theorem IsBinaryPartitionVector.eq_zero_of_notMem {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryPartitionVector ℋ V x) {S : Finset α} (hS : S ∉ ℋ) :
    x S = 0 := hx.2.1 S hS

/-- Partition-sum equality projection of `IsBinaryPartitionVector`. -/
theorem IsBinaryPartitionVector.sum_eq_one {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryPartitionVector ℋ V x) {v : α} (hv : v ∈ V) :
    ∑ S ∈ ℋ with v ∈ S, x S = 1 := hx.2.2 v hv

/-- Every binary partition vector is a binary cover vector. -/
theorem IsBinaryPartitionVector.isBinaryCoverVector {ℋ : Finset (Finset α)} {V : Finset α}
    {x : Finset α → ℝ} (hx : IsBinaryPartitionVector ℋ V x) : IsBinaryCoverVector ℋ V x :=
  ⟨hx.1, hx.2.1, fun v hv ↦ (hx.2.2 v hv).ge⟩

private lemma sum_filter_subfamilyIndicator (ℋ 𝒞 : Finset (Finset α)) (h𝒞 : 𝒞 ⊆ ℋ) (v : α) :
    ∑ S ∈ ℋ with v ∈ S, subfamilyIndicator 𝒞 S = ((𝒞.filter fun S ↦ v ∈ S).card : ℝ) := by
  calc
    ∑ S ∈ ℋ with v ∈ S, subfamilyIndicator 𝒞 S
        = ∑ S ∈ ℋ.filter (fun S ↦ v ∈ S), if S ∈ 𝒞 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S ∈ 𝒞 <;> simp [hS]
    _ = ((({S ∈ ℋ | v ∈ S} ∩ 𝒞).card : ℕ) : ℝ) := by simp
    _ = ((𝒞.filter fun S ↦ v ∈ S).card : ℝ) := by
          congr 2; ext S; simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hv⟩, hS⟩ ↦ ⟨hS, hv⟩, fun ⟨hS, hv⟩ ↦ ⟨⟨h𝒞 hS, hv⟩, hS⟩⟩

/-- Exact WSCP feasibility equivalence between subfamilies `𝒞` and binary indicator vectors
`subfamilyIndicator 𝒞`. -/
theorem isBinaryCoverVector_subfamilyIndicator_iff (ℋ : Finset (Finset α)) (V : Finset α)
    (𝒞 : Finset (Finset α)) :
    IsBinaryCoverVector ℋ V (subfamilyIndicator 𝒞) ↔ ℋ.IsFamilyCover V 𝒞 := by
  rw [Finset.isFamilyCover_def]
  constructor
  · intro hx
    have h𝒞 : 𝒞 ⊆ ℋ := fun S hS ↦ by
      by_contra hnot
      have h0 := hx.eq_zero_of_notMem hnot
      rw [subfamilyIndicator_of_mem hS] at h0; norm_num at h0
    refine ⟨h𝒞, fun v hv ↦ ?_⟩
    have h1 := hx.one_le_sum hv
    rw [sum_filter_subfamilyIndicator ℋ 𝒞 h𝒞 v] at h1
    have hcard : 0 < (𝒞.filter fun S ↦ v ∈ S).card := by
      have hnat : (1 : ℕ) ≤ (𝒞.filter fun S ↦ v ∈ S).card := by exact_mod_cast h1
      omega
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hcard
    exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
  · intro ⟨h𝒞, hcov⟩
    refine ⟨isBinary_subfamilyIndicator 𝒞, fun S hS ↦
      subfamilyIndicator_of_notMem fun hSC ↦ hS (h𝒞 hSC), fun v hv ↦ ?_⟩
    rw [sum_filter_subfamilyIndicator ℋ 𝒞 h𝒞 v]
    obtain ⟨S, hS, hvS⟩ := hcov v hv
    exact_mod_cast (Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hvS⟩⟩ :
      1 ≤ (𝒞.filter fun S' ↦ v ∈ S').card)

/-- Every binary cover vector selects a feasible family cover `selectedSubfamily ℋ x`. -/
theorem IsBinaryCoverVector.isFamilyCover_selectedSubfamily {ℋ : Finset (Finset α)}
    {V : Finset α} {x : Finset α → ℝ} (hx : IsBinaryCoverVector ℋ V x) :
    ℋ.IsFamilyCover V (selectedSubfamily ℋ x) := by
  rw [← isBinaryCoverVector_subfamilyIndicator_iff,
    subfamilyIndicator_selectedSubfamily hx.1 hx.2.1]
  exact hx

/-- For binary cover vectors, `setCoverCost` of `selectedSubfamily` equals `binaryCoverCost`. -/
theorem IsBinaryCoverVector.setCoverCost_selectedSubfamily {ℋ : Finset (Finset α)}
    {V : Finset α} {x : Finset α → ℝ} (c : Finset α → ℝ) (hx : IsBinaryCoverVector ℋ V x) :
    setCoverCost c (selectedSubfamily ℋ x) = binaryCoverCost ℋ c x :=
  Optimization.setCoverCost_selectedSubfamily c hx.1 hx.2.1

/-- Exact WSCP optimality equivalence between `IsOptimalSetCover` and binary ILP minimization. -/
theorem isOptimalSetCover_iff_binary (ℋ : Finset (Finset α)) (V : Finset α)
    (c : Finset α → ℝ) (𝒞 : Finset (Finset α)) :
    IsOptimalSetCover ℋ V c 𝒞 ↔
      IsBinaryCoverVector ℋ V (subfamilyIndicator 𝒞) ∧
        ∀ x, IsBinaryCoverVector ℋ V x →
          binaryCoverCost ℋ c (subfamilyIndicator 𝒞) ≤ binaryCoverCost ℋ c x := by
  rw [isOptimalSetCover_iff]
  constructor
  · intro ⟨hcov, hmin⟩
    have h𝒞 : 𝒞 ⊆ ℋ := ((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1
    refine ⟨(isBinaryCoverVector_subfamilyIndicator_iff ℋ V 𝒞).mpr hcov, fun x hx ↦ ?_⟩
    rw [binaryCoverCost_subfamilyIndicator c h𝒞, ← hx.setCoverCost_selectedSubfamily c]
    exact hmin _ hx.isFamilyCover_selectedSubfamily
  · intro ⟨hbin, hmin⟩
    have hcov : ℋ.IsFamilyCover V 𝒞 := (isBinaryCoverVector_subfamilyIndicator_iff ℋ V 𝒞).mp hbin
    have h𝒞 : 𝒞 ⊆ ℋ := ((Finset.isFamilyCover_def ℋ V 𝒞).mp hcov).1
    refine ⟨hcov, fun 𝒞' h𝒞' ↦ ?_⟩
    have h𝒞'sub : 𝒞' ⊆ ℋ := ((Finset.isFamilyCover_def ℋ V 𝒞').mp h𝒞').1
    rw [← binaryCoverCost_subfamilyIndicator c h𝒞, ← binaryCoverCost_subfamilyIndicator c h𝒞'sub]
    exact hmin _ ((isBinaryCoverVector_subfamilyIndicator_iff ℋ V 𝒞').mpr h𝒞')

/-- An optimal binary cover vector induces an optimal set cover `selectedSubfamily ℋ x`. -/
theorem isOptimalSetCover_selectedSubfamily_of_binary {ℋ : Finset (Finset α)} {V : Finset α}
    {c : Finset α → ℝ} {x : Finset α → ℝ} (hx : IsBinaryCoverVector ℋ V x)
    (hmin : ∀ x', IsBinaryCoverVector ℋ V x' → binaryCoverCost ℋ c x ≤ binaryCoverCost ℋ c x') :
    IsOptimalSetCover ℋ V c (selectedSubfamily ℋ x) := by
  rw [isOptimalSetCover_iff_binary, subfamilyIndicator_selectedSubfamily hx.1 hx.2.1]
  exact ⟨hx, hmin⟩

/-- Every binary cover vector upper-bounds `optSetCoverCost` in `WithTop ℝ`. -/
theorem optSetCoverCost_le_coe_binaryCoverCost {ℋ : Finset (Finset α)} {V : Finset α}
    (c : Finset α → ℝ) {x : Finset α → ℝ} (hx : IsBinaryCoverVector ℋ V x) :
    optSetCoverCost ℋ V c ≤ (binaryCoverCost ℋ c x : WithTop ℝ) := by
  rw [← hx.setCoverCost_selectedSubfamily c]
  exact optSetCoverCost_le_of_isFamilyCover c hx.isFamilyCover_selectedSubfamily

/-- Unconditionally, every weighted set partition induces a binary partition vector. -/
theorem isBinaryPartitionVector_of_isWeightedSetPartition {ℋ : Finset (Finset α)} {V : Finset α}
    {P : Finset (Finset α)} (hpart : IsWeightedSetPartition ℋ V P) :
    IsBinaryPartitionVector ℋ V (subfamilyIndicator P) := by
  have h𝒞 : P ⊆ ℋ := hpart.subset
  refine ⟨isBinary_subfamilyIndicator P, fun S hS ↦
    subfamilyIndicator_of_notMem fun hSP ↦ hS (h𝒞 hSP), fun v hv ↦ ?_⟩
  rw [sum_filter_subfamilyIndicator ℋ P h𝒞 v]
  obtain ⟨Q, hQ, hvQ⟩ := ((Finset.isFamilyCover_def ℋ V P).mp hpart.isFamilyCover).2 v hv
  have hfilt : P.filter (fun S ↦ v ∈ S) = {Q} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hS, hvS⟩ ↦ ?_, fun hSQ ↦ hSQ ▸ ⟨hQ, hvQ⟩⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hpart.pairwiseDisjoint hS hQ hne) hvS hvQ
  rw [hfilt, Finset.card_singleton]; norm_num

/-- **Exact WSPP binary ILP equivalence**: assuming `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty`,
`subfamilyIndicator P` is a binary partition vector iff `P` is a weighted set partition of `V`. -/
theorem isBinaryPartitionVector_subfamilyIndicator_iff {ℋ : Finset (Finset α)} {V : Finset α}
    (hsub : ∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty) (P : Finset (Finset α)) :
    IsBinaryPartitionVector ℋ V (subfamilyIndicator P) ↔ IsWeightedSetPartition ℋ V P := by
  refine ⟨fun hx ↦ ?_, isBinaryPartitionVector_of_isWeightedSetPartition⟩
  have hcov : ℋ.IsFamilyCover V P :=
    (isBinaryCoverVector_subfamilyIndicator_iff ℋ V P).mp hx.isBinaryCoverVector
  have hP : P ⊆ ℋ := ((Finset.isFamilyCover_def ℋ V P).mp hcov).1
  refine ⟨hcov, fun Q hQ ↦ (hsub Q (hP hQ)).2, fun A hA B hB hne ↦ ?_⟩
  change Disjoint A B
  rw [Finset.disjoint_left]; intro v hvA hvB
  have heq := hx.sum_eq_one ((hsub A (hP hA)).1 hvA)
  rw [sum_filter_subfamilyIndicator ℋ P hP v] at heq
  have hcard1 : (P.filter fun S ↦ v ∈ S).card = 1 := by exact_mod_cast heq
  have hpair : ({A, B} : Finset (Finset α)) ⊆ P.filter fun S ↦ v ∈ S := by
    intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hA, hvA⟩
    · exact Finset.mem_filter.mpr ⟨hB, hvB⟩
  have htwo : 2 ≤ (P.filter fun S ↦ v ∈ S).card :=
    (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hpair)
  omega

/-- Under `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty`, every binary partition vector selects a weighted set
partition `selectedSubfamily ℋ x`. -/
theorem IsBinaryPartitionVector.isWeightedSetPartition_selectedSubfamily
    {ℋ : Finset (Finset α)} {V : Finset α} {x : Finset α → ℝ}
    (hsub : ∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty) (hx : IsBinaryPartitionVector ℋ V x) :
    IsWeightedSetPartition ℋ V (selectedSubfamily ℋ x) := by
  rw [← isBinaryPartitionVector_subfamilyIndicator_iff hsub,
    subfamilyIndicator_selectedSubfamily hx.1 hx.2.1]
  exact hx

/-- For binary partition vectors, `setCoverCost` of `selectedSubfamily` equals `binaryCoverCost`. -/
theorem IsBinaryPartitionVector.setCoverCost_selectedSubfamily {ℋ : Finset (Finset α)}
    {V : Finset α} {x : Finset α → ℝ} (c : Finset α → ℝ) (hx : IsBinaryPartitionVector ℋ V x) :
    setCoverCost c (selectedSubfamily ℋ x) = binaryCoverCost ℋ c x :=
  Optimization.setCoverCost_selectedSubfamily c hx.1 hx.2.1

/-- Under `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty`, exact WSPP optimality equivalence between
`IsOptimalSetPartition` and binary ILP minimization. -/
theorem isOptimalSetPartition_iff_binary {ℋ : Finset (Finset α)} {V : Finset α}
    (hsub : ∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty) (c : Finset α → ℝ) (P : Finset (Finset α)) :
    IsOptimalSetPartition ℋ V c P ↔
      IsBinaryPartitionVector ℋ V (subfamilyIndicator P) ∧
        ∀ x, IsBinaryPartitionVector ℋ V x →
          binaryCoverCost ℋ c (subfamilyIndicator P) ≤ binaryCoverCost ℋ c x := by
  rw [isOptimalSetPartition_iff]
  constructor
  · intro ⟨hpart, hmin⟩
    refine ⟨isBinaryPartitionVector_of_isWeightedSetPartition hpart, fun x hx ↦ ?_⟩
    rw [binaryCoverCost_subfamilyIndicator c hpart.subset, ← hx.setCoverCost_selectedSubfamily c]
    exact hmin _ (hx.isWeightedSetPartition_selectedSubfamily hsub)
  · intro ⟨hbin, hmin⟩
    have hpart := (isBinaryPartitionVector_subfamilyIndicator_iff hsub P).mp hbin
    refine ⟨hpart, fun P' hP' ↦ ?_⟩
    rw [← binaryCoverCost_subfamilyIndicator c hpart.subset,
      ← binaryCoverCost_subfamilyIndicator c hP'.subset]
    exact hmin _ (isBinaryPartitionVector_of_isWeightedSetPartition hP')

/-- Under `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty`, an optimal binary partition vector induces an optimal
weighted set partition `selectedSubfamily ℋ x`. -/
theorem isOptimalSetPartition_selectedSubfamily_of_binary {ℋ : Finset (Finset α)} {V : Finset α}
    (hsub : ∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty) {c : Finset α → ℝ} {x : Finset α → ℝ}
    (hx : IsBinaryPartitionVector ℋ V x)
    (hmin : ∀ x', IsBinaryPartitionVector ℋ V x' →
      binaryCoverCost ℋ c x ≤ binaryCoverCost ℋ c x') :
    IsOptimalSetPartition ℋ V c (selectedSubfamily ℋ x) := by
  rw [isOptimalSetPartition_iff_binary hsub, subfamilyIndicator_selectedSubfamily hx.1 hx.2.1]
  exact ⟨hx, hmin⟩

/-- Under `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty`, every binary partition vector upper-bounds
`optSetPartitionCost` in `WithTop ℝ`. -/
theorem optSetPartitionCost_le_coe_binaryCoverCost {ℋ : Finset (Finset α)} {V : Finset α}
    (hsub : ∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty) (c : Finset α → ℝ) {x : Finset α → ℝ}
    (hx : IsBinaryPartitionVector ℋ V x) :
    optSetPartitionCost ℋ V c ≤ (binaryCoverCost ℋ c x : WithTop ℝ) := by
  rw [← hx.setCoverCost_selectedSubfamily c]
  exact optSetPartitionCost_le_of_isWeightedSetPartition c
    (hx.isWeightedSetPartition_selectedSubfamily hsub)

end Decidable

end BinaryILP

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Three-element downward-closed covering family `{{0}, {1}, {2}, {0, 1}, {1, 2}}` on `Fin 3`. -/
def wscpFamilyFin3 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 1}, {1, 2}}

/-- Strictly set-monotone and strictly positive cost `S.card + 1` on `Fin 3`. -/
noncomputable def wscpStrictCostFin3 (S : Finset (Fin 3)) : ℝ := (S.card : ℝ) + 1

/-- `wscpFamilyFin3` is nonempty downward-closed. -/
theorem isNonemptyDownwardClosed_wscpFamilyFin3 : IsNonemptyDownwardClosed wscpFamilyFin3 := by
  have hmem : ∀ A ∈ wscpFamilyFin3, ∀ B : Finset (Fin 3),
      B.Nonempty → B ⊆ A → B ∈ wscpFamilyFin3 := by decide
  exact fun _ _ hA hBne hBA ↦ hmem _ hA _ hBne hBA

/-- `wscpStrictCostFin3` is strictly set-monotone on `wscpFamilyFin3`. -/
theorem isStrictSetCostMonotone_wscpStrictCostFin3 :
    IsStrictSetCostMonotone wscpStrictCostFin3 wscpFamilyFin3 := by
  intro A B _ _ hBA
  have hcast : (B.card : ℝ) < (A.card : ℝ) := Nat.cast_lt.mpr (Finset.card_lt_card hBA)
  dsimp only [wscpStrictCostFin3]; linarith

/-- Every finite subset of `Fin 3` has strictly positive `wscpStrictCostFin3`. -/
theorem wscpStrictCostFin3_pos (Q : Finset (Fin 3)) :
    0 < wscpStrictCostFin3 Q := by dsimp only [wscpStrictCostFin3]; positivity

private lemma wscpFamilyFin3_sum_card_ge_three {𝒞 : Finset (Finset (Fin 3))}
    (hcov : wscpFamilyFin3.IsFamilyCover Finset.univ 𝒞) : 3 ≤ ∑ Q ∈ 𝒞, Q.card := by
  calc 3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
    _ ≤ (𝒞.biUnion id).card :=
        Finset.card_le_card ((Finset.isFamilyCover_iff_biUnion _ _ _).mp hcov).2
    _ ≤ ∑ Q ∈ 𝒞, Q.card := Finset.card_biUnion_le

private lemma wscpFamilyFin3_cover_card_ge_two {𝒞 : Finset (Finset (Fin 3))}
    (hcov : wscpFamilyFin3.IsFamilyCover Finset.univ 𝒞) : 2 ≤ 𝒞.card := by
  have h3 := wscpFamilyFin3_sum_card_ge_three hcov
  have hmax : ∀ Q ∈ wscpFamilyFin3, Q.card ≤ 2 := by decide
  have hsum : ∑ Q ∈ 𝒞, Q.card ≤ 𝒞.card * 2 := by
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum fun Q hQ ↦
      hmax Q (((Finset.isFamilyCover_def _ _ _).mp hcov).1 hQ)
  omega

/-- Positive witness on `Fin 3`: `{{0, 1}, {2}}` is an optimal set cover, optimal weighted set
partition, and its indicator satisfies both `IsBinaryCoverVector` and `IsBinaryPartitionVector`. -/
theorem isOptimalSetCover_wscpWitnessFin3 :
    let 𝒞 : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
    IsOptimalSetCover wscpFamilyFin3 Finset.univ wscpStrictCostFin3 𝒞 ∧
      IsOptimalSetPartition wscpFamilyFin3 Finset.univ wscpStrictCostFin3 𝒞 ∧
      IsBinaryCoverVector wscpFamilyFin3 Finset.univ (subfamilyIndicator 𝒞) ∧
      IsBinaryPartitionVector wscpFamilyFin3 Finset.univ (subfamilyIndicator 𝒞) := by
  intro 𝒞
  have hcov : wscpFamilyFin3.IsFamilyCover Finset.univ 𝒞 := by rw [Finset.isFamilyCover_def]; decide
  have hcost𝒞 : setCoverCost wscpStrictCostFin3 𝒞 = 5 := by
    have hne : ({0, 1} : Finset (Fin 3)) ∉ ({{2}} : Finset (Finset (Fin 3))) := by decide
    rw [setCoverCost_insert_of_notMem wscpStrictCostFin3 hne, setCoverCost_singleton]
    norm_num [wscpStrictCostFin3]
  have hopt : IsOptimalSetCover wscpFamilyFin3 Finset.univ wscpStrictCostFin3 𝒞 := by
    refine ⟨hcov, fun 𝒞' h𝒞' ↦ ?_⟩
    rw [hcost𝒞]
    have hsum_eq : ∀ s : Finset (Finset (Fin 3)),
        ((∑ Q ∈ s, Q.card : ℕ) : ℝ) = ∑ Q ∈ s, (Q.card : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert Q s hQ ih => simp [Finset.sum_insert hQ, ih]
    have hbi : (3 : ℝ) ≤ ∑ Q ∈ 𝒞', (Q.card : ℝ) := by
      rw [← hsum_eq 𝒞']
      exact_mod_cast wscpFamilyFin3_sum_card_ge_three h𝒞'
    have h2 : (2 : ℝ) ≤ (𝒞'.card : ℝ) := by exact_mod_cast wscpFamilyFin3_cover_card_ge_two h𝒞'
    rw [setCoverCost_apply]
    simp_rw [wscpStrictCostFin3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hpart := hopt.isWeightedSetPartition_of_strictMono isNonemptyDownwardClosed_wscpFamilyFin3
    isStrictSetCostMonotone_wscpStrictCostFin3 (fun Q _ ↦ wscpStrictCostFin3_pos Q)
  exact ⟨hopt, hpart.2, (isBinaryCoverVector_subfamilyIndicator_iff _ _ _).mpr hcov,
    isBinaryPartitionVector_of_isWeightedSetPartition hpart.1⟩

/-- Sharpness of strict monotonicity in `isWeightedSetPartition_of_strictMono`: under non-strict
monotone positive constant cost `1`, `{{0, 1}, {1, 2}}` is optimal yet fails
`IsWeightedSetPartition`. -/
theorem exists_isOptimalSetCover_not_isWeightedSetPartition_of_monotone :
    ∃ (ℋ : Finset (Finset (Fin 3))) (V : Finset (Fin 3)) (c : Finset (Fin 3) → ℝ)
      (𝒞 : Finset (Finset (Fin 3))),
      IsNonemptyDownwardClosed ℋ ∧ IsSetCostMonotone c ℋ ∧ (∀ Q ∈ ℋ, 0 < c Q) ∧
      IsOptimalSetCover ℋ V c 𝒞 ∧ ¬ IsWeightedSetPartition ℋ V 𝒞 := by
  let 𝒞 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  refine ⟨wscpFamilyFin3, Finset.univ, fun _ ↦ 1, 𝒞,
    isNonemptyDownwardClosed_wscpFamilyFin3, isSetCostMonotone_const 1 wscpFamilyFin3,
    fun _ _ ↦ by norm_num, ⟨by rw [Finset.isFamilyCover_def]; decide, fun 𝒞' h𝒞' ↦ ?_⟩,
    fun hpart ↦ ?_⟩
  · have hne : ({0, 1} : Finset (Fin 3)) ∉ ({{1, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [setCoverCost_insert_of_notMem _ hne, setCoverCost_singleton]
    have h2 : (2 : ℝ) ≤ (𝒞'.card : ℝ) := by exact_mod_cast wscpFamilyFin3_cover_card_ge_two h𝒞'
    rw [setCoverCost_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  · have hdisj : Disjoint ({0, 1} : Finset (Fin 3)) {1, 2} :=
      hpart.pairwiseDisjoint (by decide : ({0, 1} : Finset (Fin 3)) ∈ 𝒞)
        (by decide : ({1, 2} : Finset (Fin 3)) ∈ 𝒞) (by decide)
    exact Finset.disjoint_left.mp hdisj
      (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
      (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))

/-- Sharpness of `IsNonemptyDownwardClosed`: removing singletons from `wscpFamilyFin3` gives an
instance with strictly set-monotone positive cost where `optSetCoverCost < optSetPartitionCost`
(with `optSetPartitionCost = ⊤`). -/
theorem exists_optSetCoverCost_lt_optSetPartitionCost_of_not_downwardClosed :
    ∃ (ℋ : Finset (Finset (Fin 3))) (V : Finset (Fin 3)) (c : Finset (Fin 3) → ℝ),
      ¬ IsNonemptyDownwardClosed ℋ ∧ IsStrictSetCostMonotone c ℋ ∧ (∀ Q ∈ ℋ, 0 < c Q) ∧
      ℋ.IsCoveredBy V ∧ optSetCoverCost ℋ V c < optSetPartitionCost ℋ V c := by
  let ℋ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  have hsubW : ℋ ⊆ wscpFamilyFin3 := by decide
  refine ⟨ℋ, Finset.univ, wscpStrictCostFin3, fun hdown ↦ ?_,
    isStrictSetCostMonotone_wscpStrictCostFin3.mono hsubW,
    fun Q _ ↦ wscpStrictCostFin3_pos Q, by rw [Finset.isCoveredBy_def]; decide, ?_⟩
  · have hno0 : ({0} : Finset (Fin 3)) ∉ ℋ := by decide
    exact hno0 (hdown (by decide : ({0, 1} : Finset (Fin 3)) ∈ ℋ)
      (Finset.singleton_nonempty 0) (by decide))
  · have hcov : ℋ.IsFamilyCover Finset.univ ℋ := by rw [Finset.isFamilyCover_def]; decide
    have htop : optSetPartitionCost ℋ Finset.univ wscpStrictCostFin3 = ⊤ := by
      rw [optSetPartitionCost_eq_top_iff]; intro P hP
      obtain ⟨Q₀, hQ₀P, h0Q₀⟩ := ((Finset.isFamilyCover_def ℋ Finset.univ P).mp
        hP.isFamilyCover).2 0 (Finset.mem_univ 0)
      obtain ⟨Q₂, hQ₂P, h2Q₂⟩ := ((Finset.isFamilyCover_def ℋ Finset.univ P).mp
        hP.isFamilyCover).2 2 (Finset.mem_univ 2)
      have h0eq : ∀ Q ∈ ℋ, (0 : Fin 3) ∈ Q → Q = {0, 1} := by decide
      have h2eq : ∀ Q ∈ ℋ, (2 : Fin 3) ∈ Q → Q = {1, 2} := by decide
      have hQ₀eq := h0eq Q₀ (hP.subset hQ₀P) h0Q₀
      have hQ₂eq := h2eq Q₂ (hP.subset hQ₂P) h2Q₂
      subst hQ₀eq; subst hQ₂eq
      have hdisj : Disjoint ({0, 1} : Finset (Fin 3)) {1, 2} :=
        hP.pairwiseDisjoint hQ₀P hQ₂P (by decide)
      exact Finset.disjoint_left.mp hdisj
        (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
        (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
    rw [htop]
    exact lt_of_le_of_lt (optSetCoverCost_le_of_isFamilyCover wscpStrictCostFin3 hcov)
      (WithTop.coe_lt_top _)

/-- Sharpness of `IsSetCostMonotone`: in a nonempty downward-closed family with strictly positive
non-monotone cost, both `optSetCoverCost` and `optSetPartitionCost` can be finite yet satisfy
`optSetCoverCost < optSetPartitionCost` (`2 < 11`). -/
theorem exists_optSetCoverCost_lt_optSetPartitionCost_of_not_monotone :
    ∃ (ℋ : Finset (Finset (Fin 3))) (V : Finset (Fin 3)) (c : Finset (Fin 3) → ℝ),
      IsNonemptyDownwardClosed ℋ ∧ ¬ IsSetCostMonotone c ℋ ∧ (∀ Q ∈ ℋ, 0 < c Q) ∧
      optSetCoverCost ℋ V c < optSetPartitionCost ℋ V c ∧ optSetPartitionCost ℋ V c ≠ ⊤ := by
  let c : Finset (Fin 3) → ℝ := fun S ↦ if S.card = 2 then 1 else 10
  let 𝒞 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  refine ⟨wscpFamilyFin3, Finset.univ, c, isNonemptyDownwardClosed_wscpFamilyFin3,
    fun hmono ↦ ?_, fun _ _ ↦ by dsimp only [c]; split_ifs <;> norm_num, ?_, ?_⟩
  · have hle := hmono (by decide : ({0, 1} : Finset (Fin 3)) ∈ wscpFamilyFin3)
      (by decide : ({0} : Finset (Fin 3)) ∈ wscpFamilyFin3) (by decide)
    norm_num [c] at hle
  · have hcov : wscpFamilyFin3.IsFamilyCover Finset.univ 𝒞 := by
      rw [Finset.isFamilyCover_def]; decide
    have hcost𝒞 : setCoverCost c 𝒞 = 2 := by
      have hne : ({0, 1} : Finset (Fin 3)) ∉ ({{1, 2}} : Finset (Finset (Fin 3))) := by decide
      rw [setCoverCost_insert_of_notMem c hne, setCoverCost_singleton]; norm_num [c]
    have hlow : ((11 : ℝ) : WithTop ℝ) ≤ optSetPartitionCost wscpFamilyFin3 Finset.univ c := by
      rw [le_optSetPartitionCost_iff]; intro P hP
      have hsum3 : ∑ Q ∈ P, Q.card = 3 := by
        rw [hP.sum_card_eq_card_biUnion]
        have hbi : P.biUnion id = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _)
          ((Finset.isFamilyCover_iff_biUnion _ _ _).mp hP.isFamilyCover).2
        rw [hbi, Finset.card_fin]
      have hex1 : ∃ Q ∈ P, Q.card = 1 := by
        by_contra hno; push Not at hno
        have hcard12 : ∀ R ∈ wscpFamilyFin3, R.card = 1 ∨ R.card = 2 := by decide
        have heven : ∀ Q ∈ P, Q.card = 2 := fun Q hQ ↦
          (hcard12 Q (hP.subset hQ)).resolve_left (hno Q hQ)
        have h2mul : ∑ Q ∈ P, Q.card = 2 * P.card := by
          simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_congr rfl heven
        omega
      obtain ⟨Q₁, hQ₁P, hQ₁card⟩ := hex1
      have hPcard2 := wscpFamilyFin3_cover_card_ge_two hP.isFamilyCover
      have hpos : 0 < (P.erase Q₁).card := by rw [Finset.card_erase_of_mem hQ₁P]; omega
      obtain ⟨Q₂, hQ₂er⟩ := Finset.card_pos.mp hpos
      have h1le : ∀ Q ∈ (P.erase Q₁).erase Q₂, 0 ≤ c Q := fun _ _ ↦ by
        dsimp only [c]; split_ifs <;> norm_num
      have hge1 : 1 ≤ c Q₂ := by dsimp only [c]; split_ifs <;> norm_num
      have hcQ₁ : c Q₁ = 10 := by simp [c, hQ₁card]
      have hnn := setCoverCost_nonneg h1le
      have h11 : 11 ≤ setCoverCost c P := by
        rw [← setCoverCost_add_erase c hQ₁P, ← setCoverCost_add_erase c hQ₂er, hcQ₁]; linarith
      exact WithTop.coe_le_coe.mpr h11
    have hlt2 : (2 : WithTop ℝ) < 11 := WithTop.coe_lt_coe.mpr (by norm_num)
    exact (optSetCoverCost_le_of_isFamilyCover c hcov).trans_lt
      (by rw [hcost𝒞]; exact hlt2.trans_le hlow)
  · rw [ne_eq,
      optSetPartitionCost_eq_top_iff_of_downwardClosed isNonemptyDownwardClosed_wscpFamilyFin3]
    push Not; rw [Finset.isCoveredBy_def]; decide

/-- Sharpness of `∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty` for the binary partition ILP equivalence on
`Fin 2`: violating either `S ⊆ V` or `S.Nonempty` yields a binary partition indicator vector whose
underlying subfamily fails `IsWeightedSetPartition`. -/
theorem exists_isBinaryPartitionVector_not_isWeightedSetPartition_fin2 :
    (∃ (ℋ : Finset (Finset (Fin 2))) (V : Finset (Fin 2)) (𝒞 : Finset (Finset (Fin 2))),
      (∀ S ∈ ℋ, S.Nonempty) ∧
      IsBinaryPartitionVector ℋ V (subfamilyIndicator 𝒞) ∧ ¬ IsWeightedSetPartition ℋ V 𝒞) ∧
    (∃ (ℋ : Finset (Finset (Fin 2))) (V : Finset (Fin 2)) (𝒞 : Finset (Finset (Fin 2))),
      (∀ S ∈ ℋ, S ⊆ V) ∧
      IsBinaryPartitionVector ℋ V (subfamilyIndicator 𝒞) ∧ ¬ IsWeightedSetPartition ℋ V 𝒞) := by
  constructor
  · let ℋ₁ : Finset (Finset (Fin 2)) := {{0, 1}, {1}}
    refine ⟨ℋ₁, {0}, ℋ₁, by decide, ⟨isBinary_subfamilyIndicator ℋ₁,
      fun S hS ↦ subfamilyIndicator_of_notMem hS, fun v hv ↦ ?_⟩, fun hpart ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hv, sum_filter_subfamilyIndicator ℋ₁ ℋ₁ Finset.Subset.rfl 0]
      have hcard : (ℋ₁.filter fun S ↦ (0 : Fin 2) ∈ S).card = 1 := by decide
      rw [hcard]; norm_num
    · have hdisj : Disjoint ({0, 1} : Finset (Fin 2)) {1} :=
        hpart.pairwiseDisjoint (by decide : ({0, 1} : Finset (Fin 2)) ∈ ℋ₁)
          (by decide : ({1} : Finset (Fin 2)) ∈ ℋ₁) (by decide)
      exact Finset.disjoint_left.mp hdisj
        (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
        (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))
  · let ℋ₂ : Finset (Finset (Fin 2)) := {∅, {0}}
    refine ⟨ℋ₂, {0}, ℋ₂, by decide, ⟨isBinary_subfamilyIndicator ℋ₂,
      fun S hS ↦ subfamilyIndicator_of_notMem hS, fun v hv ↦ ?_⟩, fun hpart ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hv, sum_filter_subfamilyIndicator ℋ₂ ℋ₂ Finset.Subset.rfl 0]
      have hcard : (ℋ₂.filter fun S ↦ (0 : Fin 2) ∈ S).card = 1 := by decide
      rw [hcard]; norm_num
    · exact (hpart.nonempty_mem (by decide : (∅ : Finset (Fin 2)) ∈ ℋ₂)).ne_empty rfl

end Witnesses

end Optimization
