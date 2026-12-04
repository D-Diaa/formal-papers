module

public import TauCeti.Topology.PartitionOfUnity.Gap

import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Countable Pairwise-Disjoint Open Refinements via Partitions of Unity

This module develops the Husemoller / Milnor--Stasheff countable pairwise-disjoint open refinement
construction from a continuous partition of unity `ρ : PartitionOfUnity ι X s`, bridging directly
with `TauCeti.Topology.PartitionOfUnity.Gap`.

For each `F : Finset ι`, `ρ.strictDominanceOpen F` is the set of points where every weight in `F`
is positive and strictly exceeds every weight outside `F`. When `F.Nonempty`, this coincides with
`{x | 0 < ρ.gap F x}`, so openness follows from `PartitionOfUnity.continuous_gap`, distinct finite
sets of equal cardinality have disjoint loci, and subordination to `U` yields
`ρ.strictDominanceOpen F ⊆ U i` for all `i ∈ F`. Stratifying nonempty loci by cardinality `n + 1`
produces the locally finite countable open cover
`ρ.levelOpen n = Function.support (ρ.gapPartition (n + 1))` and its pairwise-disjoint open members
`ρ.levelMember n F` (and bundled `Opens X` counterparts `ρ.levelMemberOpens n F`). On normal
paracompact spaces (in particular paracompact $R_1$ and paracompact Hausdorff spaces),
`PartitionOfUnity.exists_isSubordinate` turns any open cover into a countable family of
pairwise-disjoint open refinements indexed by `ℕ × Finset ι`.

## Main declarations

- `PartitionOfUnity.strictDominanceOpen`, `PartitionOfUnity.strictDominanceOpen_def`,
  `PartitionOfUnity.mem_strictDominanceOpen_iff`,
  `PartitionOfUnity.mem_strictDominanceOpen_iff_gap_pos`,
  `PartitionOfUnity.isOpen_strictDominanceOpen`,
  `PartitionOfUnity.pairwise_disjoint_strictDominanceOpen`,
  `PartitionOfUnity.strictDominanceOpen_subset_support`,
  `PartitionOfUnity.strictDominanceOpen_subset_tsupport`,
  `PartitionOfUnity.strictDominanceOpen_subset_of_isSubordinate`,
  `PartitionOfUnity.exists_mem_strictDominanceOpen`: strict dominance open loci and gap bridge.
- `PartitionOfUnity.levelOpen`, `PartitionOfUnity.levelOpen_def`,
  `PartitionOfUnity.levelOpen_eq_support_gapPartition`, `PartitionOfUnity.isOpen_levelOpen`,
  `PartitionOfUnity.locallyFinite_levelOpen`, `PartitionOfUnity.iUnion_levelOpen_eq_univ`:
  cardinality-stratified envelope levels.
- `PartitionOfUnity.levelMember`, `PartitionOfUnity.levelMember_def`,
  `PartitionOfUnity.isOpen_levelMember`, `PartitionOfUnity.pairwise_disjoint_levelMember`,
  `PartitionOfUnity.locallyFinite_levelMember`,
  `PartitionOfUnity.levelMember_subset_of_isSubordinate`,
  `PartitionOfUnity.iUnion_levelMember_eq_univ`, `PartitionOfUnity.levelMemberOpens`,
  `PartitionOfUnity.pairwise_disjoint_levelMemberOpens`,
  `PartitionOfUnity.iSup_levelMemberOpens_eq_top`: pairwise-disjoint level members.
- `TopologicalSpace.exists_countable_disjoint_refinement_of_isClosed`,
  `TopologicalSpace.exists_countable_disjoint_refinement_of_open_cover`,
  `TopologicalSpace.exists_countable_disjoint_opens_refinement_of_open_cover`,
  `TopologicalSpace.exists_countable_disjoint_refinement_of_open_cover_of_r1`,
  `TopologicalSpace.exists_countable_disjoint_refinement_of_open_cover_of_t2`,
  `TopologicalSpace.exists_countable_disjoint_opens_refinement_of_open_cover_of_t2`:
  Husemoller countable pairwise-disjoint open refinement theorems.
- `TopologicalSpace.exists_countable_disjoint_refinement_real_integerCover`,
  `TopologicalSpace.exists_countable_disjoint_opens_refinement_real_integerCover`,
  `PartitionOfUnity.twoTermRampPartition`,
  `PartitionOfUnity.exists_partitionOfUnity_real_levelOpen_zero_ne_univ_and_one_nonempty`:
  positive and level-sharpness witnesses on $\mathbb{R}$.
-/

@[expose] public section

open Function Set Topology

universe u v

namespace PartitionOfUnity

variable {ι : Type u} {X : Type v} [TopologicalSpace X] {s : Set X}
variable (ρ : PartitionOfUnity ι X s)

/-! ### Strict dominance open loci -/

/-- The strict dominance open locus of `F : Finset ι` for `ρ`: points where every weight in `F` is
strictly positive and strictly exceeds every weight outside `F`. Requiring `0 < ρ i x` for `i ∈ F`
ensures `ρ.strictDominanceOpen F ⊆ support (ρ i)` even when `F` exhausts a finite index type `ι`. -/
def strictDominanceOpen (F : Finset ι) : Set X :=
  {x : X | (∀ i ∈ F, 0 < ρ i x) ∧ ∀ i ∈ F, ∀ j ∉ F, ρ j x < ρ i x}

/-- Defining equation for `PartitionOfUnity.strictDominanceOpen`. -/
theorem strictDominanceOpen_def (F : Finset ι) :
    ρ.strictDominanceOpen F =
      {x : X | (∀ i ∈ F, 0 < ρ i x) ∧ ∀ i ∈ F, ∀ j ∉ F, ρ j x < ρ i x} :=
  rfl

@[simp, grind =]
theorem mem_strictDominanceOpen_iff {F : Finset ι} {x : X} :
    x ∈ ρ.strictDominanceOpen F ↔
      (∀ i ∈ F, 0 < ρ i x) ∧ ∀ i ∈ F, ∀ j ∉ F, ρ j x < ρ i x :=
  Iff.rfl

@[simp]
theorem strictDominanceOpen_empty : ρ.strictDominanceOpen ∅ = Set.univ := by
  ext x; simp

/-- For nonempty `F`, membership in `ρ.strictDominanceOpen F` is equivalent to `0 < ρ.gap F x`. -/
theorem mem_strictDominanceOpen_iff_gap_pos {F : Finset ι} (hF : F.Nonempty) {x : X} :
    x ∈ ρ.strictDominanceOpen F ↔ 0 < ρ.gap F x := by
  rw [ρ.gap_pos_iff, mem_strictDominanceOpen_iff]
  exact (and_iff_right hF).symm

/-- For nonempty `F`, `ρ.strictDominanceOpen F` equals `{x | 0 < ρ.gap F x}`. -/
theorem strictDominanceOpen_eq_setOf_gap_pos {F : Finset ι} (hF : F.Nonempty) :
    ρ.strictDominanceOpen F = {x : X | 0 < ρ.gap F x} :=
  Set.ext fun _ ↦ ρ.mem_strictDominanceOpen_iff_gap_pos hF

/-- Every strict dominance locus `ρ.strictDominanceOpen F` is open. -/
theorem isOpen_strictDominanceOpen (F : Finset ι) : IsOpen (ρ.strictDominanceOpen F) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [strictDominanceOpen_empty, isOpen_univ]
  · rw [ρ.strictDominanceOpen_eq_setOf_gap_pos hF]
    exact isOpen_lt continuous_const (ρ.continuous_gap F)

/-- Two finite index sets whose strict dominance loci overlap at a point are nested. -/
theorem subset_or_subset_of_mem_strictDominanceOpen {F₁ F₂ : Finset ι} {x : X}
    (h₁ : x ∈ ρ.strictDominanceOpen F₁) (h₂ : x ∈ ρ.strictDominanceOpen F₂) :
    F₁ ⊆ F₂ ∨ F₂ ⊆ F₁ := by
  by_contra! h
  obtain ⟨i, hi₁, hi₂⟩ := Finset.not_subset.1 h.1
  obtain ⟨j, hj₂, hj₁⟩ := Finset.not_subset.1 h.2
  exact lt_asymm (h₁.2 i hi₁ j hj₁) (h₂.2 j hj₂ i hi₂)

/-- For any fixed cardinality `n : ℕ`, strict dominance loci of distinct finite sets of size `n`
are pairwise disjoint. -/
theorem pairwise_disjoint_strictDominanceOpen (n : ℕ) {F₁ F₂ : Finset ι}
    (h₁ : F₁.card = n) (h₂ : F₂.card = n) (hne : F₁ ≠ F₂) :
    Disjoint (ρ.strictDominanceOpen F₁) (ρ.strictDominanceOpen F₂) := by
  refine Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ hne ?_
  have hcard : F₁.card = F₂.card := h₁.trans h₂.symm
  rcases ρ.subset_or_subset_of_mem_strictDominanceOpen hx₁ hx₂ with hsub | hsub
  · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

/-- For every `i ∈ F`, `ρ.strictDominanceOpen F` lies in `Function.support (ρ i)`. -/
theorem strictDominanceOpen_subset_support {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.strictDominanceOpen F ⊆ Function.support (ρ i) := fun _ hx ↦
  (hx.1 i hi).ne'

/-- For every `i ∈ F`, `ρ.strictDominanceOpen F` lies in `tsupport (ρ i)`. -/
theorem strictDominanceOpen_subset_tsupport {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.strictDominanceOpen F ⊆ tsupport (ρ i) :=
  (ρ.strictDominanceOpen_subset_support hi).trans subset_closure

/-- If `ρ` is subordinate to `U : ι → Set X`, then `ρ.strictDominanceOpen F ⊆ U i` for `i ∈ F`. -/
theorem strictDominanceOpen_subset_of_isSubordinate {U : ι → Set X}
    (hU : ρ.IsSubordinate U) {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.strictDominanceOpen F ⊆ U i :=
  (ρ.strictDominanceOpen_subset_tsupport hi).trans (hU i)

/-- Every point `x : X` belongs to `ρ.strictDominanceOpen (ρ.finsupport x)`. -/
theorem mem_strictDominanceOpen_finsupport (x : X) :
    x ∈ ρ.strictDominanceOpen (ρ.finsupport x) := by
  refine ⟨fun i hi ↦ (ρ.nonneg i x).lt_of_ne' ((ρ.mem_finsupport x).1 hi), fun i hi j hj ↦ ?_⟩
  have hzero : ρ j x = 0 := by_contra fun hne ↦ hj ((ρ.mem_finsupport x).2 hne)
  rw [hzero]
  exact (ρ.nonneg i x).lt_of_ne' ((ρ.mem_finsupport x).1 hi)

/-- Every point `x ∈ s` lies in `ρ.strictDominanceOpen F` for some nonempty finite `F`. -/
theorem exists_mem_strictDominanceOpen_of_mem {x : X} (hx : x ∈ s) :
    ∃ F : Finset ι, F.Nonempty ∧ x ∈ ρ.strictDominanceOpen F :=
  let ⟨i, hi⟩ := ρ.exists_pos hx
  ⟨ρ.finsupport x, ⟨i, (ρ.mem_finsupport x).2 hi.ne'⟩, ρ.mem_strictDominanceOpen_finsupport x⟩

/-- On `Set.univ`, every point `x : X` lies in `ρ.strictDominanceOpen F` for some nonempty `F`. -/
theorem exists_mem_strictDominanceOpen (ρ : PartitionOfUnity ι X Set.univ) (x : X) :
    ∃ F : Finset ι, F.Nonempty ∧ x ∈ ρ.strictDominanceOpen F :=
  ρ.exists_mem_strictDominanceOpen_of_mem (Set.mem_univ x)

/-! ### Envelope levels and pairwise-disjoint level members -/

/-- The `n`-th envelope level `ρ.levelOpen n`: the union of all strict dominance loci indexed by
finite sets `F : Finset ι` of cardinality `n + 1`. -/
def levelOpen (n : ℕ) : Set X :=
  ⋃ F ∈ {F : Finset ι | F.card = n + 1}, ρ.strictDominanceOpen F

/-- Defining equation for `PartitionOfUnity.levelOpen`. -/
theorem levelOpen_def (n : ℕ) :
    ρ.levelOpen n = ⋃ F ∈ {F : Finset ι | F.card = n + 1}, ρ.strictDominanceOpen F :=
  rfl

theorem mem_levelOpen_iff {n : ℕ} {x : X} :
    x ∈ ρ.levelOpen n ↔ ∃ F : Finset ι, F.card = n + 1 ∧ x ∈ ρ.strictDominanceOpen F := by
  simp only [levelOpen, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- A point lies in `ρ.levelOpen n` iff `0 < ρ.gapPartition (n + 1) x`. -/
theorem mem_levelOpen_iff_gapPartition_pos {n : ℕ} {x : X} :
    x ∈ ρ.levelOpen n ↔ 0 < ρ.gapPartition (n + 1) x := by
  rw [ρ.mem_levelOpen_iff]
  refine ⟨?_, fun hpos ↦ ?_⟩
  · rintro ⟨F, hcard, hx⟩
    have hgap : 0 < ρ.gap F x :=
      (ρ.mem_strictDominanceOpen_iff_gap_pos (Finset.card_pos.1 (by omega))).1 hx
    have hval := ρ.gapPartition_card_eq hgap
    rw [hcard] at hval
    rw [hval]
    exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos n)) hgap
  · obtain ⟨F, hcard, hgap⟩ := ρ.exists_gap_pos_of_gapPartition_pos hpos
    exact ⟨F, hcard,
      (ρ.mem_strictDominanceOpen_iff_gap_pos (Finset.card_pos.1 (by omega))).2 hgap⟩

/-- `ρ.levelOpen n` coincides with `Function.support (ρ.gapPartition (n + 1))`. -/
theorem levelOpen_eq_support_gapPartition (n : ℕ) :
    ρ.levelOpen n = Function.support (ρ.gapPartition (n + 1)) := by
  ext x
  rw [ρ.mem_levelOpen_iff_gapPartition_pos, Function.mem_support]
  exact (ρ.gapPartition.nonneg (n + 1) x).lt_iff_ne'

/-- Every envelope level `ρ.levelOpen n` is open. -/
theorem isOpen_levelOpen (n : ℕ) : IsOpen (ρ.levelOpen n) :=
  isOpen_biUnion fun F _ ↦ ρ.isOpen_strictDominanceOpen F

/-- The countable family `n ↦ ρ.levelOpen n` is locally finite. -/
theorem locallyFinite_levelOpen : LocallyFinite ρ.levelOpen := by
  have hfun : ρ.levelOpen = (fun k : ℕ ↦ Function.support (ρ.gapPartition k)) ∘ Nat.succ :=
    funext fun n ↦ ρ.levelOpen_eq_support_gapPartition n
  rw [hfun]
  exact ρ.gapPartition.locallyFinite.comp_injective Nat.succ_injective

/-- The countable union `⋃ n, ρ.levelOpen n` covers `s`. -/
theorem subset_iUnion_levelOpen : s ⊆ ⋃ n : ℕ, ρ.levelOpen n := by
  intro x hx
  obtain ⟨F, hF, hxF⟩ := ρ.exists_mem_strictDominanceOpen_of_mem hx
  have hpos : 0 < F.card := hF.card_pos
  exact Set.mem_iUnion.2 ⟨F.card - 1, ρ.mem_levelOpen_iff.2 ⟨F, by omega, hxF⟩⟩

/-- On `Set.univ`, the countable union of envelope levels equals `Set.univ`. -/
theorem iUnion_levelOpen_eq_univ (ρ : PartitionOfUnity ι X Set.univ) :
    (⋃ n : ℕ, ρ.levelOpen n) = Set.univ :=
  Set.eq_univ_of_univ_subset ρ.subset_iUnion_levelOpen

/-- The `(n, F)`-th level member: `ρ.strictDominanceOpen F` if `F.card = n + 1`, else `∅`. -/
def levelMember (n : ℕ) (F : Finset ι) : Set X :=
  if F.card = n + 1 then ρ.strictDominanceOpen F else ∅

/-- Defining equation for `PartitionOfUnity.levelMember`. -/
theorem levelMember_def (n : ℕ) (F : Finset ι) :
    ρ.levelMember n F = if F.card = n + 1 then ρ.strictDominanceOpen F else ∅ :=
  rfl

@[simp]
theorem levelMember_of_card_eq {n : ℕ} {F : Finset ι} (h : F.card = n + 1) :
    ρ.levelMember n F = ρ.strictDominanceOpen F := by
  simp [levelMember, h]

@[simp]
theorem levelMember_of_card_ne {n : ℕ} {F : Finset ι} (h : F.card ≠ n + 1) :
    ρ.levelMember n F = ∅ := by
  simp [levelMember, h]

@[simp]
theorem levelMember_empty (n : ℕ) : ρ.levelMember n ∅ = ∅ :=
  ρ.levelMember_of_card_ne (by simp)

theorem mem_levelMember_iff {n : ℕ} {F : Finset ι} {x : X} :
    x ∈ ρ.levelMember n F ↔ F.card = n + 1 ∧ x ∈ ρ.strictDominanceOpen F := by
  by_cases h : F.card = n + 1 <;> simp [levelMember_of_card_eq, levelMember_of_card_ne, h]

/-- If `ρ.levelMember n F` is nonempty, then `F.card = n + 1`. -/
theorem card_eq_of_levelMember_nonempty {n : ℕ} {F : Finset ι}
    (h : (ρ.levelMember n F).Nonempty) : F.card = n + 1 :=
  let ⟨_, hx⟩ := h; (ρ.mem_levelMember_iff.1 hx).1

/-- If `ρ.levelMember n F` is nonempty, then `F` is nonempty. -/
theorem nonempty_of_levelMember_nonempty {n : ℕ} {F : Finset ι}
    (h : (ρ.levelMember n F).Nonempty) : F.Nonempty :=
  Finset.card_pos.1 (by rw [ρ.card_eq_of_levelMember_nonempty h]; exact Nat.succ_pos n)

/-- Every level member `ρ.levelMember n F` is open. -/
theorem isOpen_levelMember (n : ℕ) (F : Finset ι) : IsOpen (ρ.levelMember n F) := by
  by_cases h : F.card = n + 1
  · rw [ρ.levelMember_of_card_eq h]; exact ρ.isOpen_strictDominanceOpen F
  · rw [ρ.levelMember_of_card_ne h]; exact isOpen_empty

/-- At each level `n : ℕ`, the family `F ↦ ρ.levelMember n F` is pairwise disjoint. -/
theorem pairwise_disjoint_levelMember (n : ℕ) :
    Pairwise (Function.onFun Disjoint (ρ.levelMember n)) := by
  intro F₁ F₂ hne
  by_cases h₁ : F₁.card = n + 1
  · by_cases h₂ : F₂.card = n + 1
    · simp only [Function.onFun, ρ.levelMember_of_card_eq h₁, ρ.levelMember_of_card_eq h₂]
      exact ρ.pairwise_disjoint_strictDominanceOpen (n + 1) h₁ h₂ hne
    · simp only [Function.onFun, ρ.levelMember_of_card_ne h₂, Set.disjoint_empty]
  · simp only [Function.onFun, ρ.levelMember_of_card_ne h₁, Set.empty_disjoint]

/-- At each level `n : ℕ`, the family `F ↦ ρ.levelMember n F` is locally finite. -/
theorem locallyFinite_levelMember (n : ℕ) : LocallyFinite (ρ.levelMember n) := by
  classical
  intro x₀
  obtain ⟨I, hI⟩ := ρ.locallyFinite.exists_finset_support x₀
  refine ⟨{x | Function.support (ρ · x) ⊆ I}, hI, I.powerset.finite_toSet.subset ?_⟩
  rintro F ⟨x, hxF, hxI⟩
  have hdom : x ∈ ρ.strictDominanceOpen F := (ρ.mem_levelMember_iff.1 hxF).2
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun i hi ↦ hxI (hdom.1 i hi).ne')

/-- For every `i ∈ F`, `ρ.levelMember n F` lies in `Function.support (ρ i)`. -/
theorem levelMember_subset_support {n : ℕ} {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.levelMember n F ⊆ Function.support (ρ i) := fun _ hx ↦
  ρ.strictDominanceOpen_subset_support hi (ρ.mem_levelMember_iff.1 hx).2

/-- For every `i ∈ F`, `ρ.levelMember n F` lies in `tsupport (ρ i)`. -/
theorem levelMember_subset_tsupport {n : ℕ} {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.levelMember n F ⊆ tsupport (ρ i) :=
  (ρ.levelMember_subset_support hi).trans subset_closure

/-- If `ρ` is subordinate to `U : ι → Set X`, then `ρ.levelMember n F ⊆ U i` for `i ∈ F`. -/
theorem levelMember_subset_of_isSubordinate {U : ι → Set X} (hU : ρ.IsSubordinate U)
    {n : ℕ} {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.levelMember n F ⊆ U i :=
  (ρ.levelMember_subset_tsupport hi).trans (hU i)

/-- The union of `ρ.levelMember n F` over `F : Finset ι` equals `ρ.levelOpen n`. -/
theorem iUnion_levelMember_eq_levelOpen (n : ℕ) :
    (⋃ F : Finset ι, ρ.levelMember n F) = ρ.levelOpen n := by
  ext x; simp only [Set.mem_iUnion, mem_levelMember_iff, mem_levelOpen_iff]

/-- The union of `ρ.levelMember n F` over all `(n, F) : ℕ × Finset ι` covers `s`. -/
theorem subset_iUnion_levelMember : s ⊆ ⋃ n : ℕ, ⋃ F : Finset ι, ρ.levelMember n F := by
  simp_rw [ρ.iUnion_levelMember_eq_levelOpen]; exact ρ.subset_iUnion_levelOpen

/-- On `Set.univ`, the union of `ρ.levelMember n F` over `(n, F)` equals `Set.univ`. -/
theorem iUnion_levelMember_eq_univ (ρ : PartitionOfUnity ι X Set.univ) :
    (⋃ n : ℕ, ⋃ F : Finset ι, ρ.levelMember n F) = Set.univ :=
  Set.eq_univ_of_univ_subset ρ.subset_iUnion_levelMember

/-- Bundled `TopologicalSpace.Opens X` version of `PartitionOfUnity.levelMember`. -/
def levelMemberOpens (n : ℕ) (F : Finset ι) : TopologicalSpace.Opens X :=
  ⟨ρ.levelMember n F, ρ.isOpen_levelMember n F⟩

/-- Defining equation for `PartitionOfUnity.levelMemberOpens`. -/
theorem levelMemberOpens_def (n : ℕ) (F : Finset ι) :
    ρ.levelMemberOpens n F = ⟨ρ.levelMember n F, ρ.isOpen_levelMember n F⟩ :=
  rfl

@[simp, grind =]
theorem coe_levelMemberOpens (n : ℕ) (F : Finset ι) :
    (ρ.levelMemberOpens n F : Set X) = ρ.levelMember n F :=
  rfl

/-- At each level `n : ℕ`, the bundled open sets `F ↦ ρ.levelMemberOpens n F` are pairwise
disjoint. -/
theorem pairwise_disjoint_levelMemberOpens (n : ℕ) :
    Pairwise (Function.onFun Disjoint (ρ.levelMemberOpens n)) := fun _ _ hne ↦
  TopologicalSpace.Opens.coe_disjoint.1 (ρ.pairwise_disjoint_levelMember n hne)

/-- If `ρ` is subordinate to `U : ι → Opens X`, then `ρ.levelMemberOpens n F ≤ U i` for `i ∈ F`. -/
theorem levelMemberOpens_le_of_isSubordinate {U : ι → TopologicalSpace.Opens X}
    (hU : ρ.IsSubordinate fun i ↦ (U i : Set X)) {n : ℕ} {F : Finset ι} {i : ι} (hi : i ∈ F) :
    ρ.levelMemberOpens n F ≤ U i :=
  ρ.levelMember_subset_of_isSubordinate hU hi

/-- On `Set.univ`, the supremum of `ρ.levelMemberOpens n F` over all `(n, F)` is `⊤`. -/
theorem iSup_levelMemberOpens_eq_top (ρ : PartitionOfUnity ι X Set.univ) :
    (⨆ n : ℕ, ⨆ F : Finset ι, ρ.levelMemberOpens n F) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  simp only [TopologicalSpace.Opens.coe_iSup, coe_levelMemberOpens]
  exact ρ.iUnion_levelMember_eq_univ

end PartitionOfUnity

namespace TopologicalSpace

variable {ι : Type u} {X : Type v} [TopologicalSpace X]

/-- **Husemoller countable pairwise-disjoint open refinement (closed-set form with local
finiteness)**: on a normal paracompact space `X`, any open cover `U : ι → Set X` of a closed set
`s` admits a refinement `V : ℕ → Finset ι → Set X` of open sets such that each level `V n` is
pairwise disjoint and locally finite, the level unions `n ↦ ⋃ F, V n F` are locally finite, every
nonempty `V n F` has `F.card = n + 1` (hence `F.Nonempty`), `V n F ⊆ U i` for all `i ∈ F`, and
`s ⊆ ⋃ n, ⋃ F, V n F`. -/
theorem exists_countable_disjoint_refinement_of_isClosed
    [ParacompactSpace X] [NormalSpace X] {s : Set X} (hs : IsClosed s)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : s ⊆ ⋃ i, U i) :
    ∃ V : ℕ → Finset ι → Set X,
      (∀ n F, IsOpen (V n F)) ∧
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n, LocallyFinite (V n)) ∧
      LocallyFinite (fun n ↦ ⋃ F : Finset ι, V n F) ∧
      (∀ n F, (V n F).Nonempty → F.card = n + 1) ∧
      (∀ n F i, i ∈ F → V n F ⊆ U i) ∧
      s ⊆ ⋃ n : ℕ, ⋃ F : Finset ι, V n F := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hs U hU hcov
  refine ⟨ρ.levelMember, ρ.isOpen_levelMember, ρ.pairwise_disjoint_levelMember,
    ρ.locallyFinite_levelMember, ?_, fun _ _ hne ↦ ρ.card_eq_of_levelMember_nonempty hne,
    fun _ _ _ hi ↦ ρ.levelMember_subset_of_isSubordinate hρ hi, ρ.subset_iUnion_levelMember⟩
  simpa only [ρ.iUnion_levelMember_eq_levelOpen] using ρ.locallyFinite_levelOpen

/-- **Husemoller countable pairwise-disjoint open refinement**: on a normal paracompact space `X`,
any open cover `U : ι → Set X` admits a countable family `V : ℕ → Finset ι → Set X` of open sets
such that each level `V n` is pairwise disjoint, every nonempty `V n F` satisfies `F.card = n + 1`
(hence `F.Nonempty`), `V n F ⊆ U i` for every `i ∈ F`, and `⋃ n, ⋃ F, V n F = Set.univ`. -/
theorem exists_countable_disjoint_refinement_of_open_cover
    [ParacompactSpace X] [NormalSpace X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ V : ℕ → Finset ι → Set X,
      (∀ n F, IsOpen (V n F)) ∧
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F).Nonempty → F.card = n + 1) ∧
      (∀ n F i, i ∈ F → V n F ⊆ U i) ∧
      (⋃ n : ℕ, ⋃ F : Finset ι, V n F) = Set.univ := by
  obtain ⟨V, hopen, hdisj, -, -, hcard, hsub, hVcov⟩ :=
    exists_countable_disjoint_refinement_of_isClosed isClosed_univ U hU hcov.symm.subset
  exact ⟨V, hopen, hdisj, hcard, hsub, Set.eq_univ_of_univ_subset hVcov⟩

/-- **Husemoller countable pairwise-disjoint open refinement (`Opens X` form)**: on a normal
paracompact space `X`, any open cover `U : ι → Opens X` with `iSup U = ⊤` admits a countable
family `V : ℕ → Finset ι → Opens X` with each level `V n` pairwise disjoint, every nonempty
`V n F` satisfying `F.card = n + 1` (hence `F.Nonempty`), `V n F ≤ U i` for every `i ∈ F`, and
`⨆ n, ⨆ F, V n F = ⊤`. -/
theorem exists_countable_disjoint_opens_refinement_of_open_cover
    [ParacompactSpace X] [NormalSpace X]
    (U : ι → Opens X) (hcov : iSup U = ⊤) :
    ∃ V : ℕ → Finset ι → Opens X,
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F : Set X).Nonempty → F.card = n + 1) ∧
      (∀ n F i, i ∈ F → V n F ≤ U i) ∧
      (⨆ n : ℕ, ⨆ F : Finset ι, V n F) = ⊤ := by
  have hUcov : (⋃ i, (U i : Set X)) = Set.univ := by rw [← Opens.coe_iSup, hcov, Opens.coe_top]
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hUcov.symm.subset
  exact ⟨ρ.levelMemberOpens, ρ.pairwise_disjoint_levelMemberOpens,
    fun _ _ hne ↦ ρ.card_eq_of_levelMember_nonempty hne,
    fun _ _ _ hi ↦ ρ.levelMemberOpens_le_of_isSubordinate hρ hi,
    ρ.iSup_levelMemberOpens_eq_top⟩

/-- Corollary of `exists_countable_disjoint_refinement_of_open_cover` for paracompact $R_1$ spaces
via `NormalSpace.of_paracompactSpace_r1Space`. -/
theorem exists_countable_disjoint_refinement_of_open_cover_of_r1
    [ParacompactSpace X] [R1Space X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ V : ℕ → Finset ι → Set X,
      (∀ n F, IsOpen (V n F)) ∧
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F).Nonempty → F.card = n + 1) ∧
      (∀ n F i, i ∈ F → V n F ⊆ U i) ∧
      (⋃ n : ℕ, ⋃ F : Finset ι, V n F) = Set.univ :=
  exists_countable_disjoint_refinement_of_open_cover U hU hcov

/-- Corollary of `exists_countable_disjoint_refinement_of_open_cover` for paracompact Hausdorff
spaces. -/
theorem exists_countable_disjoint_refinement_of_open_cover_of_t2
    [ParacompactSpace X] [T2Space X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ V : ℕ → Finset ι → Set X,
      (∀ n F, IsOpen (V n F)) ∧
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F).Nonempty → F.card = n + 1) ∧
      (∀ n F i, i ∈ F → V n F ⊆ U i) ∧
      (⋃ n : ℕ, ⋃ F : Finset ι, V n F) = Set.univ :=
  exists_countable_disjoint_refinement_of_open_cover U hU hcov

/-- Corollary of `exists_countable_disjoint_opens_refinement_of_open_cover` for paracompact
Hausdorff spaces. -/
theorem exists_countable_disjoint_opens_refinement_of_open_cover_of_t2
    [ParacompactSpace X] [T2Space X]
    (U : ι → Opens X) (hcov : iSup U = ⊤) :
    ∃ V : ℕ → Finset ι → Opens X,
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F : Set X).Nonempty → F.card = n + 1) ∧
      (∀ n F i, i ∈ F → V n F ≤ U i) ∧
      (⨆ n : ℕ, ⨆ F : Finset ι, V n F) = ⊤ :=
  exists_countable_disjoint_opens_refinement_of_open_cover U hcov

/-! ### Positive witnesses on `ℝ` -/

private theorem iUnion_real_integerCover_eq_univ :
    (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1)) = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ⟨⌊x⌋, ?_, Int.lt_floor_add_one x⟩
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  linarith

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: the integer open-interval cover
$\{(k - 1, k + 1) \mid k \in \mathbb{Z}\}$ admits a countable pairwise-disjoint open refinement. -/
theorem exists_countable_disjoint_refinement_real_integerCover :
    ∃ V : ℕ → Finset ℤ → Set ℝ,
      (∀ n F, IsOpen (V n F)) ∧
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F).Nonempty → F.card = n + 1) ∧
      (∀ n F (k : ℤ), k ∈ F → V n F ⊆ Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1)) ∧
      (⋃ n : ℕ, ⋃ F : Finset ℤ, V n F) = Set.univ :=
  exists_countable_disjoint_refinement_of_open_cover_of_t2
    (fun k : ℤ ↦ Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1))
    (fun _ ↦ isOpen_Ioo)
    iUnion_real_integerCover_eq_univ

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$ in bundled `Opens ℝ` form for the integer
open-interval cover $\{(k - 1, k + 1) \mid k \in \mathbb{Z}\}$. -/
theorem exists_countable_disjoint_opens_refinement_real_integerCover :
    ∃ V : ℕ → Finset ℤ → Opens ℝ,
      (∀ n, Pairwise (Function.onFun Disjoint (V n))) ∧
      (∀ n F, (V n F : Set ℝ).Nonempty → F.card = n + 1) ∧
      (∀ n F (k : ℤ), k ∈ F → V n F ≤ ⟨Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1), isOpen_Ioo⟩) ∧
      (⨆ n : ℕ, ⨆ F : Finset ℤ, V n F) = ⊤ :=
  exists_countable_disjoint_opens_refinement_of_open_cover_of_t2
    (fun k : ℤ ↦ ⟨Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1), isOpen_Ioo⟩)
    (Opens.ext <| by rw [Opens.coe_iSup, Opens.coe_top]; exact iUnion_real_integerCover_eq_univ)

end TopologicalSpace

namespace PartitionOfUnity

/-! ### Sharpness witness on `ℝ` -/

/-- Explicit two-element continuous partition of unity on $\mathbb{R}$ given by
$\rho_0(x) = \max(0, \min(1, 1 - x))$ and $\rho_1(x) = 1 - \rho_0(x)$. At $x = 1/2$, both
weights equal $1/2$, showing that overlapping supports force level $n = 1$ to be nonempty. -/
noncomputable def twoTermRampPartition : PartitionOfUnity (Fin 2) ℝ Set.univ where
  toFun i :=
    if i = 0 then ⟨fun x ↦ max (0 : ℝ) (min 1 (1 - x)), by fun_prop⟩
    else ⟨fun x ↦ 1 - max (0 : ℝ) (min 1 (1 - x)), by fun_prop⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := by
    fin_cases i
    · exact le_max_left _ _
    · exact sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))
  sum_eq_one' x _ := by
    rw [finsum_eq_sum_of_fintype,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousMap.coe_mk]
    ring
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousMap.coe_mk]
    linarith

@[simp, grind =]
theorem twoTermRampPartition_zero (x : ℝ) :
    twoTermRampPartition 0 x = max (0 : ℝ) (min 1 (1 - x)) := rfl

@[simp, grind =]
theorem twoTermRampPartition_one (x : ℝ) :
    twoTermRampPartition 1 x = 1 - max (0 : ℝ) (min 1 (1 - x)) := rfl

/-- Pointwise evaluation formula for `PartitionOfUnity.twoTermRampPartition`. -/
theorem twoTermRampPartition_apply (i : Fin 2) (x : ℝ) :
    twoTermRampPartition i x =
      if i = 0 then max (0 : ℝ) (min 1 (1 - x)) else 1 - max (0 : ℝ) (min 1 (1 - x)) := by
  fin_cases i <;> rfl

/-- At `x = 0`, `ρ 0 0 = 1` and `ρ 1 0 = 0`, so
`0 ∈ twoTermRampPartition.strictDominanceOpen {0}`. -/
theorem zero_mem_strictDominanceOpen_twoTermRampPartition :
    (0 : ℝ) ∈ twoTermRampPartition.strictDominanceOpen {0} := by
  refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_singleton.1 hi with rfl; norm_num
  · rcases Finset.mem_singleton.1 hi with rfl
    fin_cases j
    · exact (hj (Finset.mem_singleton_self 0)).elim
    · norm_num

/-- Negative membership witness: `0 ∉ twoTermRampPartition.strictDominanceOpen Finset.univ`
because index `1` vanishes at `0`. -/
theorem zero_notMem_strictDominanceOpen_twoTermRampPartition_univ :
    (0 : ℝ) ∉ twoTermRampPartition.strictDominanceOpen Finset.univ := fun h ↦ by
  have hpos := h.1 1 (Finset.mem_univ 1)
  norm_num at hpos

/-- At `x = 1`, `ρ 1 1 = 1` and `ρ 0 1 = 0`, so
`1 ∈ twoTermRampPartition.strictDominanceOpen {1}`. -/
theorem one_mem_strictDominanceOpen_twoTermRampPartition :
    (1 : ℝ) ∈ twoTermRampPartition.strictDominanceOpen {1} := by
  refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_singleton.1 hi with rfl; norm_num
  · rcases Finset.mem_singleton.1 hi with rfl
    fin_cases j
    · norm_num
    · exact (hj (Finset.mem_singleton_self 1)).elim

/-- At `x = 1 / 2`, both weights equal `1 / 2 > 0`, so
`1 / 2 ∈ twoTermRampPartition.strictDominanceOpen Finset.univ`. -/
theorem half_mem_strictDominanceOpen_twoTermRampPartition_univ :
    (1 / 2 : ℝ) ∈ twoTermRampPartition.strictDominanceOpen Finset.univ := by
  refine ⟨fun i _ ↦ ?_, fun _ _ j hj ↦ (hj (Finset.mem_univ j)).elim⟩
  fin_cases i <;> norm_num

/-- At `x = 1 / 2`, the two weights tie at `1 / 2`, so
`1 / 2 ∉ twoTermRampPartition.levelOpen 0`. -/
theorem half_notMem_levelOpen_zero_twoTermRampPartition :
    (1 / 2 : ℝ) ∉ twoTermRampPartition.levelOpen 0 := by
  intro h
  obtain ⟨F, hcard, hdom⟩ := twoTermRampPartition.mem_levelOpen_iff.1 h
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
  fin_cases i
  · have hlt := hdom.2 0 (Finset.mem_singleton_self 0) 1 (by decide); norm_num at hlt
  · have hlt := hdom.2 1 (Finset.mem_singleton_self 1) 0 (by decide); norm_num at hlt

/-- Level `0` of `twoTermRampPartition` is nonempty (containing `0`). -/
theorem levelOpen_zero_nonempty_twoTermRampPartition :
    (twoTermRampPartition.levelOpen 0).Nonempty :=
  ⟨0, twoTermRampPartition.mem_levelOpen_iff.2
    ⟨{0}, Finset.card_singleton 0, zero_mem_strictDominanceOpen_twoTermRampPartition⟩⟩

/-- Level `0` of `twoTermRampPartition` fails to cover `ℝ`. -/
theorem levelOpen_zero_ne_univ_twoTermRampPartition :
    twoTermRampPartition.levelOpen 0 ≠ Set.univ := fun h ↦
  half_notMem_levelOpen_zero_twoTermRampPartition (by rw [h]; trivial)

/-- Level `1` of `twoTermRampPartition` is nonempty (containing `1 / 2`). -/
theorem levelOpen_one_nonempty_twoTermRampPartition :
    (twoTermRampPartition.levelOpen 1).Nonempty :=
  ⟨1 / 2, twoTermRampPartition.mem_levelOpen_iff.2
    ⟨Finset.univ, by decide, half_mem_strictDominanceOpen_twoTermRampPartition_univ⟩⟩

/-- Level `1` of `twoTermRampPartition` is nonempty (`≠ ∅`). -/
theorem levelOpen_one_ne_empty_twoTermRampPartition :
    twoTermRampPartition.levelOpen 1 ≠ ∅ :=
  levelOpen_one_nonempty_twoTermRampPartition.ne_empty

/-- Every level `n ≥ 2` of `twoTermRampPartition` is empty because `Fin 2` has only two indices. -/
theorem levelOpen_eq_empty_of_two_le_twoTermRampPartition {n : ℕ} (hn : 2 ≤ n) :
    twoTermRampPartition.levelOpen n = ∅ := by
  ext x
  simp only [mem_levelOpen_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro F hcard
  have hle : F.card ≤ 2 := F.card_le_univ.trans (by simp)
  omega

/-- Sharpness witness on $\mathbb{R}$: `twoTermRampPartition` has both `levelOpen 0` and
`levelOpen 1` nonempty, with `levelOpen 0 ≠ Set.univ`, showing that levels $n \ge 1$ are genuinely
required when two supports overlap. -/
theorem exists_partitionOfUnity_real_levelOpen_zero_ne_univ_and_one_nonempty :
    ∃ ρ : PartitionOfUnity (Fin 2) ℝ Set.univ,
      (ρ.levelOpen 0).Nonempty ∧ ρ.levelOpen 0 ≠ Set.univ ∧ (ρ.levelOpen 1).Nonempty :=
  ⟨twoTermRampPartition,
    levelOpen_zero_nonempty_twoTermRampPartition,
    levelOpen_zero_ne_univ_twoTermRampPartition,
    levelOpen_one_nonempty_twoTermRampPartition⟩

end PartitionOfUnity
