/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.Combinatorics.BlockDesign.SteinerTriple

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Type Group Divisible Designs, Combinatorial Bridges, and Counting

General pairwise $k$-group divisible designs (`BlockDesign.IsPairwiseGDD`) of arbitrary type
$g_1^{u_1} \cdots g_r^{u_r}$ (`BlockDesign.IsGDDOfType`, `BlockDesign.ExistsGDD`), equivalence
transport, bridges to $(v, k, 1)$-BIBDs (`Finset.IsBIBD`), Steiner triple systems
(`IsSteinerTriple`), and uniform matrix GDDs (`BlockDesign.IsGroupDivisibleDesign`), double-counting
identities, disjoint-pair characterizations, and concrete `[Nontrivial]` positive and negative
witnesses on `Fin 6`.

## Main declarations

- **Group partitions & type multisets (`BlockDesign`)**:
  - `BlockDesign.IsGroupPartition`, `BlockDesign.sameGroup`,
    `BlockDesign.IsGroupPartition.sum_card_eq`,
    `BlockDesign.fibersFinset`, `BlockDesign.isGroupPartition_fibersFinset`,
    `BlockDesign.sameGroup_fibersFinset_iff`, `BlockDesign.gddType`.
- **Pairwise $k$-GDDs & transport (`BlockDesign`)**:
  - `BlockDesign.IsPairwiseGDD`, `BlockDesign.IsGDDOfType`, `BlockDesign.IsGDDOfType.card_points`,
    `BlockDesign.ExistsGDD`, `Equiv.isPairwiseGDD_map_iff`, `Equiv.isGDDOfType_map_iff`,
    `BlockDesign.existsGDD_iff_exists_fin`, `BlockDesign.ExistsGDD.of_isGDDOfType`,
    `BlockDesign.existsGDD_iff_exists_type`.
- **Bridges (`BlockDesign`)**:
  - `BlockDesign.IsGDDOfType.isBIBD_of_replicate_one`,
    `BlockDesign.IsGDDOfType.isSteinerTriple_of_replicate_one`,
    `BlockDesign.isGDDOfType_replicate_one_of_isBIBD`,
    `BlockDesign.IsGDDOfType.toMatrixGDD`.
- **Counting & characterizations (`BlockDesign`)**:
  - `BlockDesign.crossGroupPairs`, `BlockDesign.IsGroupPartition.two_mul_card_crossGroupPairs`,
    `BlockDesign.IsPairwiseGDD.card_filter_mem_mul_eq`,
    `BlockDesign.IsPairwiseGDD.card_blocks_mul_choose_two`,
    `BlockDesign.isPairwiseGDD_of_card_eq`, `BlockDesign.isPairwiseGDD_of_pairMap_inj`.
- **Witnesses (`BlockDesign`)**:
  - `BlockDesign.threeGDDTwoThreeGroups`, `BlockDesign.threeGDDTwoThreeBlocks`,
    `BlockDesign.isGDDOfType_threeGDDTwoThree`, `BlockDesign.not_isPairwiseGDD_empty`,
    `BlockDesign.exists_nontrivial_isGDDOfType`, `BlockDesign.exists_nontrivial_not_isPairwiseGDD`.
-/

@[expose] public section

open Finset

namespace BlockDesign

section GroupPartition

variable {V : Type*}

/-- A finite family `groups : Finset (Finset V)` is a *group partition* of `V` if every group
is nonempty and every point `x : V` lies in a unique group in `groups`. -/
def IsGroupPartition (groups : Finset (Finset V)) : Prop :=
  (∀ H ∈ groups, H.Nonempty) ∧ ∀ x : V, ∃! H, H ∈ groups ∧ x ∈ H

/-- Definitional unfolding of `BlockDesign.IsGroupPartition`. -/
lemma isGroupPartition_def (groups : Finset (Finset V)) :
    IsGroupPartition groups =
      ((∀ H ∈ groups, H.Nonempty) ∧ ∀ x : V, ∃! H, H ∈ groups ∧ x ∈ H) := rfl

/-- Characterization of `BlockDesign.IsGroupPartition`. -/
@[grind =]
lemma isGroupPartition_iff (groups : Finset (Finset V)) :
    IsGroupPartition groups ↔
      (∀ H ∈ groups, H.Nonempty) ∧ ∀ x : V, ∃! H, H ∈ groups ∧ x ∈ H := Iff.rfl

/-- Two points `x, y : V` lie in the *same group* of `groups` when some `H ∈ groups` contains
both `x` and `y`. -/
def sameGroup (groups : Finset (Finset V)) (x y : V) : Prop :=
  ∃ H ∈ groups, x ∈ H ∧ y ∈ H

/-- Definitional unfolding of `BlockDesign.sameGroup`. -/
lemma sameGroup_def (groups : Finset (Finset V)) (x y : V) :
    sameGroup groups x y = (∃ H ∈ groups, x ∈ H ∧ y ∈ H) := rfl

/-- Characterization of `BlockDesign.sameGroup`. -/
@[grind =]
lemma sameGroup_iff (groups : Finset (Finset V)) (x y : V) :
    sameGroup groups x y ↔ ∃ H ∈ groups, x ∈ H ∧ y ∈ H := Iff.rfl

/-- Decidability of `BlockDesign.sameGroup` on types with decidable equality. -/
instance instDecidableRelSameGroup [DecidableEq V] (groups : Finset (Finset V)) :
    DecidableRel (sameGroup groups) :=
  fun x y ↦ decidable_of_iff (∃ H ∈ groups, x ∈ H ∧ y ∈ H) (sameGroup_iff groups x y).symm

lemma sameGroup_symm {groups : Finset (Finset V)} {x y : V}
    (h : sameGroup groups x y) : sameGroup groups y x := by
  rcases h with ⟨H, hH, hx, hy⟩; exact ⟨H, hH, hy, hx⟩

lemma IsGroupPartition.sameGroup_refl {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) (x : V) : sameGroup groups x x := by
  obtain ⟨H, ⟨hH, hx⟩, _⟩ := hp.2 x
  exact ⟨H, hH, hx, hx⟩

lemma IsGroupPartition.sameGroup_trans {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) {x y z : V}
    (hxy : sameGroup groups x y) (hyz : sameGroup groups y z) : sameGroup groups x z := by
  rcases hxy with ⟨H₁, hH₁, hx₁, hy₁⟩
  rcases hyz with ⟨H₂, hH₂, hy₂, hz₂⟩
  have heq : H₁ = H₂ := (hp.2 y).unique ⟨hH₁, hy₁⟩ ⟨hH₂, hy₂⟩
  exact ⟨H₁, hH₁, hx₁, heq ▸ hz₂⟩

lemma IsGroupPartition.eq_of_mem_of_mem {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) {H₁ H₂ : Finset V}
    (hH₁ : H₁ ∈ groups) (hH₂ : H₂ ∈ groups) {x : V} (hx₁ : x ∈ H₁) (hx₂ : x ∈ H₂) :
    H₁ = H₂ :=
  (hp.2 x).unique ⟨hH₁, hx₁⟩ ⟨hH₂, hx₂⟩

lemma IsGroupPartition.disjoint {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) {H₁ H₂ : Finset V}
    (hH₁ : H₁ ∈ groups) (hH₂ : H₂ ∈ groups) (hne : H₁ ≠ H₂) : Disjoint H₁ H₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hp.eq_of_mem_of_mem hH₁ hH₂ hx₁ hx₂)

lemma IsGroupPartition.sum_card_eq [Fintype V] {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) : ∑ H ∈ groups, #H = Fintype.card V := by
  classical
  have hbi : groups.biUnion id = Finset.univ := by
    ext x
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    obtain ⟨H, ⟨hH, hx⟩, _⟩ := hp.2 x
    exact ⟨H, hH, hx⟩
  rw [← card_univ, ← hbi, card_biUnion]
  · simp
  · intro H₁ hH₁ H₂ hH₂ hne
    exact hp.disjoint hH₁ hH₂ hne

lemma IsGroupPartition.sum_map_card_eq [Fintype V] {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) : (groups.val.map Finset.card).sum = Fintype.card V :=
  hp.sum_card_eq

/-- Fibers of a map `f : V → ι` as a finite family of subsets of `V`. -/
def fibersFinset {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι] (f : V → ι) :
    Finset (Finset V) :=
  Finset.univ.image fun i : ι ↦ Finset.univ.filter fun x : V ↦ f x = i

lemma fibersFinset_def {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (f : V → ι) :
    fibersFinset f = Finset.univ.image fun i : ι ↦ Finset.univ.filter fun x : V ↦ f x = i := rfl

@[grind =]
lemma mem_fibersFinset_iff {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {f : V → ι} {H : Finset V} :
    H ∈ fibersFinset f ↔ ∃ i : ι, Finset.univ.filter (fun x : V ↦ f x = i) = H := by
  simp [fibersFinset_def]

lemma isGroupPartition_fibersFinset {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    [DecidableEq ι] {f : V → ι} (hsurj : Function.Surjective f) :
    IsGroupPartition (fibersFinset f) := by
  refine ⟨?_, ?_⟩
  · intro H hH
    obtain ⟨i, rfl⟩ := mem_fibersFinset_iff.mp hH
    obtain ⟨x, hx⟩ := hsurj i
    exact ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
  · intro x
    refine ⟨Finset.univ.filter (fun y ↦ f y = f x),
      ⟨mem_fibersFinset_iff.mpr ⟨f x, rfl⟩, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩, ?_⟩
    rintro H ⟨hH, hxH⟩
    obtain ⟨i, rfl⟩ := mem_fibersFinset_iff.mp hH
    have hi : f x = i := (mem_filter.mp hxH).2
    rw [hi]

@[simp, grind =]
lemma sameGroup_fibersFinset_iff {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {f : V → ι} (x y : V) :
    sameGroup (fibersFinset f) x y ↔ f x = f y := by
  constructor
  · rintro ⟨H, hH, hx, hy⟩
    obtain ⟨i, rfl⟩ := mem_fibersFinset_iff.mp hH
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro hxy
    refine ⟨Finset.univ.filter (fun z ↦ f z = f x),
      mem_fibersFinset_iff.mpr ⟨f x, rfl⟩,
      mem_filter.mpr ⟨mem_univ x, rfl⟩,
      mem_filter.mpr ⟨mem_univ y, hxy.symm⟩⟩

lemma fibersFinset_map_card {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {f : V → ι} (hsurj : Function.Surjective f) :
    (fibersFinset f).val.map Finset.card =
      Finset.univ.val.map fun i : ι ↦ #(Finset.univ.filter fun x : V ↦ f x = i) := by
  have hinj : Function.Injective (fun i : ι ↦ Finset.univ.filter fun x : V ↦ f x = i) := by
    intro i₁ i₂ h
    obtain ⟨x, hx⟩ := hsurj i₁
    have h' : Finset.univ.filter (fun x : V ↦ f x = i₁) =
        Finset.univ.filter (fun x : V ↦ f x = i₂) := h
    have hx₂ : x ∈ Finset.univ.filter (fun y ↦ f y = i₂) :=
      h' ▸ mem_filter.mpr ⟨mem_univ x, hx⟩
    exact hx.symm.trans (mem_filter.mp hx₂).2
  rw [fibersFinset_def, Finset.image_val_of_injOn (fun _ _ _ _ h ↦ hinj h), Multiset.map_map]
  rfl

end GroupPartition

section GDDTypeAndDefs

/-- Type multiset $g_1^{u_1} \cdots g_r^{u_r}$ constructed from a list of `(size, multiplicity)`
pairs. -/
def gddType (spec : List (ℕ × ℕ)) : Multiset ℕ :=
  Multiset.ofList (spec.flatMap fun p ↦ List.replicate p.2 p.1)

lemma gddType_def (spec : List (ℕ × ℕ)) :
    gddType spec = Multiset.ofList (spec.flatMap fun p ↦ List.replicate p.2 p.1) := rfl

@[simp, grind =]
lemma gddType_nil : gddType [] = 0 := rfl

@[simp, grind =]
lemma gddType_cons (g u : ℕ) (rest : List (ℕ × ℕ)) :
    gddType ((g, u) :: rest) = Multiset.replicate u g + gddType rest := by
  rw [gddType_def, List.flatMap_cons, gddType_def, ← Multiset.coe_add, Multiset.coe_replicate]

@[simp, grind =]
lemma gddType_append (s₁ s₂ : List (ℕ × ℕ)) :
    gddType (s₁ ++ s₂) = gddType s₁ + gddType s₂ := by
  simp [gddType_def, List.flatMap_append]

lemma gddType_sum (spec : List (ℕ × ℕ)) :
    (gddType spec).sum = (spec.map fun p ↦ p.1 * p.2).sum := by
  induction spec with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨g, u⟩
    simp [ih, Nat.mul_comm]

/-- A pair `(groups, blocks)` of finite subset families on `V` is a *pairwise $k$-group divisible
design* (`BlockDesign.IsPairwiseGDD`) when `groups` partitions `V`, `blocks` is a nonempty
collection of $k$-subsets of `V`, no pair of distinct points from the same group lies in any block,
and every pair of points from distinct groups lies in a unique block. -/
class IsPairwiseGDD {V : Type*} (k : ℕ) (groups blocks : Finset (Finset V)) : Prop where
  /-- `groups` is a group partition of `V`. -/
  partition : IsGroupPartition groups
  /-- `blocks` is nonempty. -/
  blocks_nonempty : blocks.Nonempty
  /-- Every block has cardinality `k`. -/
  card_block_eq : ∀ B ∈ blocks, #B = k
  /-- No pair of distinct points from the same group lies in any block. -/
  no_sameGroup_pair : ∀ ⦃x y : V⦄, sameGroup groups x y → x ≠ y →
    ∀ B ∈ blocks, ¬ (x ∈ B ∧ y ∈ B)
  /-- Every pair of points from distinct groups lies in a unique block. -/
  existsUnique_block : ∀ ⦃x y : V⦄, ¬ sameGroup groups x y →
    ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- Explicit characterization of `BlockDesign.IsPairwiseGDD`. -/
@[grind =]
lemma isPairwiseGDD_iff {V : Type*} (k : ℕ) (groups blocks : Finset (Finset V)) :
    IsPairwiseGDD k groups blocks ↔
      IsGroupPartition groups ∧ blocks.Nonempty ∧ (∀ B ∈ blocks, #B = k) ∧
        (∀ ⦃x y : V⦄, sameGroup groups x y → x ≠ y → ∀ B ∈ blocks, ¬ (x ∈ B ∧ y ∈ B)) ∧
        (∀ ⦃x y : V⦄, ¬ sameGroup groups x y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) :=
  ⟨fun h ↦ ⟨h.partition, h.blocks_nonempty, h.card_block_eq, h.no_sameGroup_pair,
      h.existsUnique_block⟩,
    fun ⟨hp, hne, hk, hno, hex⟩ ↦ ⟨hp, hne, hk, hno, hex⟩⟩

/-- A `k`-GDD has *type* `groupSizes : Multiset ℕ` when the multiset of group cardinalities
equals `groupSizes`. -/
def IsGDDOfType {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) : Prop :=
  IsPairwiseGDD k groups blocks ∧ groups.val.map Finset.card = groupSizes

lemma isGDDOfType_def {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) :
    IsGDDOfType k groupSizes groups blocks =
      (IsPairwiseGDD k groups blocks ∧ groups.val.map Finset.card = groupSizes) := rfl

@[grind =]
lemma isGDDOfType_iff {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) :
    IsGDDOfType k groupSizes groups blocks ↔
      IsPairwiseGDD k groups blocks ∧ groups.val.map Finset.card = groupSizes := Iff.rfl

lemma IsGDDOfType.card_points {V : Type*} [Fintype V] {k : ℕ} {groupSizes : Multiset ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k groupSizes groups blocks) :
    Fintype.card V = groupSizes.sum := by
  rw [← h.2, h.1.partition.sum_map_card_eq]

/-- Existence of a `k`-GDD of type `groupSizes` on some finite ground set. -/
def ExistsGDD (k : ℕ) (groupSizes : Multiset ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (groups blocks : Finset (Finset V)),
    IsGDDOfType k groupSizes groups blocks

lemma existsGDD_def (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes =
      (∃ (V : Type) (_ : Fintype V) (groups blocks : Finset (Finset V)),
        IsGDDOfType k groupSizes groups blocks) := rfl

lemma existsGDD_iff (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes ↔
      ∃ (V : Type) (_ : Fintype V) (groups blocks : Finset (Finset V)),
        IsGDDOfType k groupSizes groups blocks := Iff.rfl

end GDDTypeAndDefs

end BlockDesign

namespace Equiv

open BlockDesign

section EquivTransport

variable {V W : Type*}

private lemma map_mapEmbedding_symm_map (e : V ≃ W) (S : Finset (Finset V)) :
    (S.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).map
      (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding = S := by
  ext B
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  refine ⟨?_, fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, e.finsetCongr.symm_apply_apply B⟩⟩
  rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hB₀

/-- Transport of a group partition along a bijection `e : V ≃ W`. -/
lemma isGroupPartition_map (e : V ≃ W) {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) :
    IsGroupPartition (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  refine ⟨?_, ?_⟩
  · intro H hH
    rcases mem_map.mp hH with ⟨H₀, hH₀, rfl⟩
    obtain ⟨x, hx⟩ := hp.1 H₀ hH₀
    exact ⟨e x, by simp [hx]⟩
  · intro y
    obtain ⟨H₀, ⟨hH₀, hy₀⟩, huniq⟩ := hp.2 (e.symm y)
    refine ⟨H₀.map e.toEmbedding, ⟨mem_map_of_mem _ hH₀, ?_⟩, ?_⟩
    · simp [hy₀]
    · rintro H ⟨hH, hyH⟩
      rcases mem_map.mp hH with ⟨H₁, hH₁, rfl⟩
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map,
        Equiv.coe_toEmbedding] at hyH
      rcases hyH with ⟨x, hx₁, rfl⟩
      rw [e.symm_apply_apply] at huniq
      rw [huniq H₁ ⟨hH₁, hx₁⟩]; rfl

/-- Transport of `BlockDesign.IsGroupPartition` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem isGroupPartition_map_iff (e : V ≃ W) {groups : Finset (Finset V)} :
    IsGroupPartition (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsGroupPartition groups :=
  ⟨fun h ↦ by simpa [map_mapEmbedding_symm_map] using e.symm.isGroupPartition_map h,
    e.isGroupPartition_map⟩

/-- Transport of `BlockDesign.sameGroup` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem sameGroup_map_iff (e : V ≃ W) {groups : Finset (Finset V)} (x y : V) :
    sameGroup (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) (e x) (e y) ↔
      sameGroup groups x y := by
  simp only [sameGroup_iff, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨H, hH, rfl⟩, hx, hy⟩
    simp only [mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq, exists_eq_right] at hx hy
    exact ⟨H, hH, hx, hy⟩
  · rintro ⟨H, hH, hx, hy⟩
    exact ⟨H.map e.toEmbedding, ⟨H, hH, rfl⟩, by simp [hx], by simp [hy]⟩

/-- Transport of a pairwise `k`-GDD along a bijection `e : V ≃ W`. -/
lemma isPairwiseGDD_map (e : V ≃ W) {k : ℕ} {groups blocks : Finset (Finset V)}
    (h : IsPairwiseGDD k groups blocks) :
    IsPairwiseGDD k
      (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
      (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  refine ⟨e.isGroupPartition_map h.partition, h.blocks_nonempty.map, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    simpa using h.card_block_eq B₀ hB₀
  · intro x y hsg hxy B hB
    rcases mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    have hsg' : sameGroup groups (e.symm x) (e.symm y) := by
      rw [← e.sameGroup_map_iff (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
      exact hsg
    have hne' : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    rintro ⟨hx, hy⟩
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map,
      Equiv.coe_toEmbedding] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    simp only [e.symm_apply_apply] at hsg' hne'
    exact h.no_sameGroup_pair hsg' hne' B₀ hB₀ ⟨hx₀, hy₀⟩
  · intro x y hnsg
    have hnsg' : ¬ sameGroup groups (e.symm x) (e.symm y) := fun hsg ↦
      hnsg (by
        have h1 := (e.sameGroup_map_iff (groups := groups) (e.symm x) (e.symm y)).mpr hsg
        simpa [e.apply_symm_apply] using h1)
    obtain ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, huniq⟩ := h.existsUnique_block hnsg'
    refine ⟨B₀.map e.toEmbedding, ⟨mem_map_of_mem _ hB₀, ?_, ?_⟩, ?_⟩
    · rw [mem_map]
      exact ⟨e.symm x, hx₀, e.apply_symm_apply x⟩
    · rw [mem_map]
      exact ⟨e.symm y, hy₀, e.apply_symm_apply y⟩
    · rintro B ⟨hB, hxB, hyB⟩
      rcases mem_map.mp hB with ⟨B₁, hB₁, rfl⟩
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map,
        Equiv.coe_toEmbedding] at hxB hyB
      rcases hxB with ⟨x₁, hx₁, hx₁e⟩
      rcases hyB with ⟨y₁, hy₁, hy₁e⟩
      have hx_eq : x₁ = e.symm x := e.injective (hx₁e.trans (e.apply_symm_apply x).symm)
      have hy_eq : y₁ = e.symm y := e.injective (hy₁e.trans (e.apply_symm_apply y).symm)
      rw [huniq B₁ ⟨hB₁, hx_eq ▸ hx₁, hy_eq ▸ hy₁⟩]
      rfl

/-- Transport of `BlockDesign.IsPairwiseGDD` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem isPairwiseGDD_map_iff (e : V ≃ W) {k : ℕ}
    {groups blocks : Finset (Finset V)} :
    IsPairwiseGDD k
        (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
        (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsPairwiseGDD k groups blocks :=
  ⟨fun h ↦ by simpa [map_mapEmbedding_symm_map] using e.symm.isPairwiseGDD_map h,
    e.isPairwiseGDD_map⟩

/-- Transport of `BlockDesign.IsGDDOfType` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem isGDDOfType_map_iff (e : V ≃ W) {k : ℕ}
    {groupSizes : Multiset ℕ} {groups blocks : Finset (Finset V)} :
    IsGDDOfType k groupSizes
        (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
        (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsGDDOfType k groupSizes groups blocks := by
  rw [isGDDOfType_iff, isGDDOfType_iff, e.isPairwiseGDD_map_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmap : (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).val.map Finset.card =
      groups.val.map Finset.card := by
    rw [Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun H _ ↦ by simp
  rw [hmap]

end EquivTransport

end Equiv

namespace BlockDesign

section ExistsTransport

/-- Any finite ground set in an arbitrary universe carrying a `k`-GDD of type `groupSizes`
witnesses `BlockDesign.ExistsGDD k groupSizes`. -/
theorem ExistsGDD.of_isGDDOfType {V : Type*} [Finite V] {k : ℕ} {groupSizes : Multiset ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k groupSizes groups blocks) :
    ExistsGDD k groupSizes := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin groupSizes.sum := Fintype.equivFinOfCardEq h.card_points
  exact ⟨Fin groupSizes.sum, inferInstance, _, _, (e.isGDDOfType_map_iff).mpr h⟩

/-- Existence of a `k`-GDD of type `groupSizes` is equivalent to existence on
`Fin groupSizes.sum`. -/
theorem existsGDD_iff_exists_fin (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes ↔
      ∃ (groups blocks : Finset (Finset (Fin groupSizes.sum))),
        IsGDDOfType k groupSizes groups blocks := by
  constructor
  · rintro ⟨V, hFV, groups, blocks, hGDD⟩
    have hcard : Fintype.card V = groupSizes.sum := hGDD.card_points
    let e : V ≃ Fin groupSizes.sum := Fintype.equivFinOfCardEq hcard
    exact ⟨_, _, (e.isGDDOfType_map_iff).mpr hGDD⟩
  · rintro ⟨groups, blocks, hGDD⟩
    exact ⟨Fin groupSizes.sum, inferInstance, groups, blocks, hGDD⟩

/-- Existence of a `k`-GDD of type `groupSizes` is equivalent to existence on a finite ground set
in an arbitrary universe `Type u`. -/
theorem existsGDD_iff_exists_type.{u} (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes ↔
      ∃ (V : Type u) (_ : Fintype V) (groups blocks : Finset (Finset V)),
        IsGDDOfType k groupSizes groups blocks := by
  constructor
  · intro h
    obtain ⟨groups, blocks, hGDD⟩ := (existsGDD_iff_exists_fin k groupSizes).mp h
    let e : Fin groupSizes.sum ≃ ULift.{u} (Fin groupSizes.sum) := Equiv.ulift.symm
    exact ⟨ULift.{u} (Fin groupSizes.sum), inferInstance, _, _,
      (e.isGDDOfType_map_iff).mpr hGDD⟩
  · rintro ⟨V, hFV, groups, blocks, hGDD⟩
    exact ExistsGDD.of_isGDDOfType hGDD

end ExistsTransport

section Bridges

variable {V : Type*}

private lemma sameGroup_iff_eq_of_replicate_one {v : ℕ} {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) (htype : groups.val.map Finset.card = Multiset.replicate v 1)
    (x y : V) : sameGroup groups x y ↔ x = y := by
  constructor
  · rintro ⟨H, hH, hx, hy⟩
    have hcard1 : #H = 1 := by
      have hmem : #H ∈ groups.val.map Finset.card := Multiset.mem_map.mpr ⟨H, hH, rfl⟩
      rw [htype] at hmem
      exact Multiset.eq_of_mem_replicate hmem
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    rw [ha, mem_singleton] at hx hy
    exact hx.trans hy.symm
  · rintro rfl
    exact hp.sameGroup_refl x

/-- A `k`-GDD of type `1^v` is a `(v, k, 1)`-BIBD. -/
theorem IsGDDOfType.isBIBD_of_replicate_one [Fintype V] {v k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k (Multiset.replicate v 1) groups blocks) :
    blocks.IsBIBD v k 1 := by
  classical
  have hv : Fintype.card V = v := by simpa [Multiset.sum_replicate] using h.card_points
  rw [Finset.isBIBD_iff]
  refine ⟨hv, Nat.one_pos, fun B hB ↦ h.1.card_block_eq B hB, fun T hT ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  have hnsg : ¬ sameGroup groups x y := fun hsg ↦
    hxy ((sameGroup_iff_eq_of_replicate_one h.1.partition h.2 x y).mp hsg)
  obtain ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, huniq⟩ := h.1.existsUnique_block hnsg
  refine Finset.card_eq_one.mpr ⟨B₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun B hB ↦ ?_⟩⟩
  · rw [mem_filter, insert_subset_iff, singleton_subset_iff]; exact ⟨hB₀, hx₀, hy₀⟩
  · rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hB
    exact huniq B ⟨hB.1, hB.2.1, hB.2.2⟩

/-- A `3`-GDD of type `1^v` is a Steiner triple system. -/
theorem IsGDDOfType.isSteinerTriple_of_replicate_one [Finite V] {v : ℕ}
    {groups blocks : Finset (Finset V)}
    (h : IsGDDOfType 3 (Multiset.replicate v 1) groups blocks) :
    IsSteinerTriple blocks := by
  let _ : Fintype V := Fintype.ofFinite V
  exact SteinerTriple.ofIsBIBD h.isBIBD_of_replicate_one

/-- Every `(v, k, 1)`-BIBD with `2 ≤ k ≤ v` forms a `k`-GDD of type `1^v` via singleton groups. -/
theorem isGDDOfType_replicate_one_of_isBIBD [Fintype V] [DecidableEq V] {v k : ℕ}
    {blocks : Finset (Finset V)} (hB : blocks.IsBIBD v k 1) (hkv : k ≤ v) (hk : 2 ≤ k) :
    IsGDDOfType k (Multiset.replicate v 1) (Finset.univ.image singleton) blocks := by
  let groups : Finset (Finset V) := Finset.univ.image singleton
  have hpart : IsGroupPartition groups := by
    refine ⟨?_, ?_⟩
    · intro H hH; rcases mem_image.mp hH with ⟨x, _, rfl⟩; exact ⟨x, mem_singleton_self x⟩
    · intro x
      refine ⟨{x}, ⟨mem_image_of_mem _ (mem_univ x), mem_singleton_self x⟩, ?_⟩
      rintro H ⟨hH, hxH⟩
      rcases mem_image.mp hH with ⟨y, _, rfl⟩
      rw [mem_singleton] at hxH; rw [hxH]
  have hsg : ∀ x y : V, sameGroup groups x y ↔ x = y := fun x y ↦ by
    constructor
    · rintro ⟨H, hH, hx, hy⟩
      rcases mem_image.mp hH with ⟨z, _, rfl⟩
      rw [mem_singleton] at hx hy; exact hx.trans hy.symm
    · rintro rfl; exact hpart.sameGroup_refl x
  have hcard : groups.val.map Finset.card = Multiset.replicate v 1 := by
    rw [Finset.image_val_of_injOn (fun x _ y _ hxy ↦ singleton_injective hxy), Multiset.map_map]
    have hmap1 : ((Finset.univ : Finset V).val.map (Finset.card ∘ singleton)) =
        (Finset.univ : Finset V).val.map (fun _ ↦ 1) :=
      Multiset.map_congr rfl fun x _ ↦ by simp
    rw [hmap1, Multiset.map_const', Finset.card_val, Finset.card_univ, hB.card_ground]
  refine ⟨⟨hpart, hB.nonempty (by omega : 2 ≤ v), fun B hBmem ↦ hB.card_block hBmem, ?_, ?_⟩, hcard⟩
  · intro x y hsame hne; exact False.elim (hne ((hsg x y).mp hsame))
  · intro x y hnsg
    have hne : x ≠ y := fun hxy ↦ hnsg ((hsg x y).mpr hxy)
    obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.mp (hB.card_filter_subset_eq (Finset.card_pair hne))
    have hmem : B₀ ∈ blocks.filter ({x, y} ⊆ ·) := hB₀ ▸ mem_singleton_self B₀
    rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hmem
    refine ⟨B₀, ⟨hmem.1, hmem.2.1, hmem.2.2⟩, fun B ⟨hBmem, hxB, hyB⟩ ↦ ?_⟩
    have hBmem' : B ∈ blocks.filter ({x, y} ⊆ ·) := by
      rw [mem_filter, insert_subset_iff, singleton_subset_iff]; exact ⟨hBmem, hxB, hyB⟩
    rwa [hB₀, mem_singleton] at hBmem'

private lemma card_blocks_filter_mem_mul_eq [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks)
    {H : Finset V} (hH : H ∈ groups) {x : V} (hx : x ∈ H) :
    #(blocks.filter (x ∈ ·)) * (k - 1) = Fintype.card V - #H := by
  have hLHS : #((Finset.univ : Finset V) \ H) = Fintype.card V - #H := by
    rw [card_sdiff_of_subset (subset_univ H), card_univ]
  have h1 : ∀ y ∈ (Finset.univ : Finset V) \ H, #(blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)) = 1 := by
    intro y hy
    have hyH : y ∉ H := (mem_sdiff.mp hy).2
    have hnsg : ¬ sameGroup groups x y := by
      rintro ⟨H', hH', hx', hy'⟩
      exact hyH (h.partition.eq_of_mem_of_mem hH hH' hx hx' ▸ hy')
    obtain ⟨B₀, hB₀, huniq⟩ := h.existsUnique_block hnsg
    refine Finset.card_eq_one.mpr ⟨B₀, eq_singleton_iff_unique_mem.mpr ⟨?_, fun B hB ↦ ?_⟩⟩
    · rw [mem_filter]; exact hB₀
    · rw [mem_filter] at hB; exact huniq B hB
  have hcount1 : ∑ y ∈ (Finset.univ : Finset V) \ H,
      #(blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)) = Fintype.card V - #H := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hLHS]
  have hcount2 : ∑ y ∈ (Finset.univ : Finset V) \ H,
      #(blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)) =
      ∑ B ∈ blocks.filter (x ∈ ·), #(B.erase x) := by
    calc
      ∑ y ∈ (Finset.univ : Finset V) \ H, #(blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B))
        = ∑ y ∈ (Finset.univ : Finset V) \ H,
            ∑ B ∈ blocks.filter (x ∈ ·), if y ∈ B then 1 else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.card_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> simp [hxB, hyB]
      _ = ∑ B ∈ blocks.filter (x ∈ ·), ∑ y ∈ (Finset.univ : Finset V) \ H,
            if y ∈ B then 1 else 0 := Finset.sum_comm
      _ = ∑ B ∈ blocks.filter (x ∈ ·), #(B.erase x) := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hxB : x ∈ B := (mem_filter.mp hB).2
          have hBmem : B ∈ blocks := (mem_filter.mp hB).1
          rw [← Finset.card_filter]; congr 1; ext y
          simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_erase, ne_eq]
          constructor
          · rintro ⟨hyH, hyB⟩; exact ⟨fun hyx ↦ hyH (hyx ▸ hx), hyB⟩
          · rintro ⟨hyx, hyB⟩
            exact ⟨fun hyH ↦ h.no_sameGroup_pair ⟨H, hH, hx, hyH⟩ (Ne.symm hyx) B hBmem
              ⟨hxB, hyB⟩, hyB⟩
  have hcard_erase : ∀ B ∈ blocks.filter (x ∈ ·), #(B.erase x) = k - 1 := fun B hB ↦ by
    rw [card_erase_of_mem (mem_filter.mp hB).2, h.card_block_eq _ (mem_filter.mp hB).1]
  rw [hcount1, Finset.sum_congr rfl hcard_erase, Finset.sum_const, smul_eq_mul] at hcount2
  exact hcount2.symm

/-- A uniform `k`-GDD of type `n^m` (`1 ≤ m`, `2 ≤ n`, `2 ≤ k`) induces a uniform matrix
`BlockDesign.IsGroupDivisibleDesign` with parameters `((m - 1) * n / (k - 1), k; 0, 1; m, n)`. -/
theorem IsGDDOfType.toMatrixGDD [Fintype V] [DecidableEq V] {m n k : ℕ}
    {groups blocks : Finset (Finset V)}
    (h : IsGDDOfType k (Multiset.replicate m n) groups blocks)
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    let groupOf : V → groups := fun x ↦
      ⟨Classical.choose (h.1.partition.2 x), (Classical.choose_spec (h.1.partition.2 x)).1.1⟩
    let B : Matrix V blocks ℝ := Matrix.of fun x b ↦ if x ∈ b.1 then 1 else 0
    IsGroupDivisibleDesign groupOf B ((m - 1) * n / (k - 1)) k 0 1 m n := by
  intro groupOf B
  have hcard_H : ∀ H ∈ groups, #H = n := fun H hH ↦ by
    have hmem : #H ∈ groups.val.map Finset.card := Multiset.mem_map.mpr ⟨H, hH, rfl⟩
    rw [h.2] at hmem; exact Multiset.eq_of_mem_replicate hmem
  have hcard_groups : Fintype.card groups = m := by
    have hlen : (groups.val.map Finset.card).card = m := by rw [h.2, Multiset.card_replicate]
    simpa [Multiset.card_map, Finset.card_val] using hlen
  have hV : Fintype.card V = m * n := by
    simpa [Multiset.sum_replicate, smul_eq_mul] using h.card_points
  have hgroupOf_mem : ∀ x : V, x ∈ (groupOf x).1 := fun x ↦
    (Classical.choose_spec (h.1.partition.2 x)).1.2
  have hgroupOf_eq : ∀ x : V, ∀ H ∈ groups, x ∈ H → (groupOf x).1 = H := fun x H hH hx ↦
    h.1.partition.eq_of_mem_of_mem (groupOf x).2 hH (hgroupOf_mem x) hx
  have hsame : ∀ x y : V, sameGroup groups x y ↔ groupOf x = groupOf y := fun x y ↦ by
    constructor
    · rintro ⟨H, hH, hx, hy⟩
      exact Subtype.ext ((hgroupOf_eq x H hH hx).trans (hgroupOf_eq y H hH hy).symm)
    · intro hxy; exact ⟨(groupOf x).1, (groupOf x).2, hgroupOf_mem x, hxy ▸ hgroupOf_mem y⟩
  have hk1 : 0 < k - 1 := by omega
  have hrow_eq : ∀ x : V, #(blocks.filter (x ∈ ·)) = (m - 1) * n / (k - 1) := fun x ↦ by
    have hmul := card_blocks_filter_mem_mul_eq h.1 (groupOf x).2 (hgroupOf_mem x)
    rw [hV, hcard_H _ (groupOf x).2] at hmul
    have hmn_sub : m * n - n = (m - 1) * n := by
      calc m * n - n = (1 + (m - 1)) * n - n := by rw [Nat.add_sub_of_le hm]
        _ = (m - 1) * n := by ring_nf; omega
    rw [hmn_sub] at hmul; rw [← hmul, Nat.mul_div_cancel _ hk1]
  refine ⟨?_, hcard_groups, hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro x b; by_cases hxb : x ∈ b.1 <;> simp [B, hxb]
  · intro H
    have hfilt : (Finset.univ.filter fun x : V ↦ groupOf x = H) = H.1 := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hgx ↦ hgx ▸ hgroupOf_mem x, fun hx ↦ Subtype.ext (hgroupOf_eq x H.1 H.2 hx)⟩
    rw [hfilt, hcard_H H.1 H.2]
  · intro x
    have hsum : ∑ b : blocks, B x b = (#(blocks.filter (x ∈ ·)) : ℝ) := by
      have h1 : ∑ b : blocks, B x b = ∑ b : blocks, if x ∈ b.1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by by_cases hxb : x ∈ b.1 <;> simp [B, hxb]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
      refine Finset.card_bij (fun b _ ↦ b.1) ?_ ?_ ?_
      · intro b hb; rw [mem_filter] at hb ⊢; exact ⟨b.2, hb.2⟩
      · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
      · intro b hb; rw [mem_filter] at hb; exact ⟨⟨b, hb.1⟩, mem_filter.mpr ⟨mem_univ _, hb.2⟩, rfl⟩
    rw [hsum, hrow_eq x]
  · intro b
    have hsum : ∑ x : V, B x b = (#b.1 : ℝ) := by
      have h1 : ∑ x : V, B x b = ∑ x : V, if x ∈ b.1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hxb : x ∈ b.1 <;> simp [B, hxb]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp
    rw [hsum, h.1.card_block_eq b.1 b.2]
  · intro x y hxy hg
    rw [Matrix.mul_apply, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.transpose_apply]
    by_cases hx : x ∈ b.1
    · have hy : y ∉ b.1 := fun hy ↦ h.1.no_sameGroup_pair ((hsame x y).mpr hg) hxy b.1 b.2 ⟨hx, hy⟩
      simp [B, hx, hy]
    · simp [B, hx]
  · intro x y hg
    have hnsg : ¬ sameGroup groups x y := fun hsg ↦ hg ((hsame x y).mp hsg)
    obtain ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, huniq⟩ := h.1.existsUnique_block hnsg
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨B₀, hB₀⟩]
    · simp [B, hx₀, hy₀]
    · intro b _ hbne
      rw [Matrix.transpose_apply]
      by_cases hx : x ∈ b.1
      · by_cases hy : y ∈ b.1
        · exact False.elim (hbne (Subtype.ext (huniq b.1 ⟨b.2, hx, hy⟩)))
        · simp [B, hx, hy]
      · simp [B, hx]
    · intro habs; exact False.elim (habs (mem_univ _))

end Bridges

section CountingAndCharacterizations

variable {V : Type*}

/-- The finite set of $2$-element subsets `{x, y} ⊆ V` whose endpoints lie in distinct groups
of `groups`. -/
def crossGroupPairs [Fintype V] [DecidableEq V] (groups : Finset (Finset V)) :
    Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 2).filter
    fun e ↦ ∀ x ∈ e, ∀ y ∈ e, sameGroup groups x y → x = y

lemma crossGroupPairs_def [Fintype V] [DecidableEq V] (groups : Finset (Finset V)) :
    crossGroupPairs groups =
      ((Finset.univ : Finset V).powersetCard 2).filter
        fun e ↦ ∀ x ∈ e, ∀ y ∈ e, sameGroup groups x y → x = y := rfl

@[simp, grind =]
lemma mem_crossGroupPairs_iff [Fintype V] [DecidableEq V] {groups : Finset (Finset V)}
    {e : Finset V} :
    e ∈ crossGroupPairs groups ↔
      #e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, sameGroup groups x y → x = y := by
  simp [crossGroupPairs_def]

lemma pair_mem_crossGroupPairs_iff [Fintype V] [DecidableEq V] {groups : Finset (Finset V)}
    {x y : V} (hxy : x ≠ y) :
    ({x, y} : Finset V) ∈ crossGroupPairs groups ↔ ¬ sameGroup groups x y := by
  rw [mem_crossGroupPairs_iff]
  refine ⟨fun h hsg ↦ hxy (h.2 x (by simp) y (by simp) hsg), fun hnsg ↦ ?_⟩
  refine ⟨Finset.card_pair hxy, fun a ha b hb hsg ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact False.elim (hnsg hsg)
  · exact False.elim (hnsg (sameGroup_symm hsg))
  · rfl

/-- Twice the number of cross-group pairs of a partition equals `|V|^2 - ∑ H ∈ groups, |H|^2`. -/
lemma IsGroupPartition.two_mul_card_crossGroupPairs [Fintype V] [DecidableEq V]
    {groups : Finset (Finset V)} (hp : IsGroupPartition groups) :
    2 * #(crossGroupPairs groups) = (Fintype.card V) ^ 2 - ∑ H ∈ groups, (#H) ^ 2 := by
  let orderedCross : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ ¬ sameGroup groups p.1 p.2
  have hord_pair : #orderedCross = 2 * #(crossGroupPairs groups) := by
    have hmap : orderedCross = (crossGroupPairs groups).biUnion fun e ↦ e.offDiag := by
      ext ⟨x, y⟩
      simp only [orderedCross, mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag,
        mem_crossGroupPairs_iff]
      constructor
      · intro hnsg
        have hxy : x ≠ y := fun h ↦ hnsg (h ▸ hp.sameGroup_refl x)
        refine ⟨{x, y}, ⟨Finset.card_pair hxy, ?_⟩, by simp, by simp, hxy⟩
        intro a ha b hb hsg
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact False.elim (hnsg hsg)
        · exact False.elim (hnsg (sameGroup_symm hsg))
        · rfl
      · rintro ⟨e, ⟨_, hediff⟩, hx, hy, hxy⟩ hsg; exact hxy (hediff x hx y hy hsg)
    rw [hmap, Finset.card_biUnion]
    · have hterm : ∀ e ∈ crossGroupPairs groups, #(e.offDiag) = 2 := fun e he ↦ by
        rw [Finset.offDiag_card, (mem_crossGroupPairs_iff.mp he).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ hxy₁ hxy₂; simp only [mem_offDiag] at hxy₁ hxy₂
      obtain ⟨a₁, b₁, _, rfl⟩ := Finset.card_eq_two.mp (mem_crossGroupPairs_iff.mp he₁).1
      obtain ⟨a₂, b₂, _, rfl⟩ := Finset.card_eq_two.mp (mem_crossGroupPairs_iff.mp he₂).1
      have h1 : ({x, y} : Finset V) = {a₁, b₁} := by
        ext z; simp only [mem_insert, mem_singleton] at hxy₁ ⊢
        rcases hxy₁ with ⟨rfl | rfl, rfl | rfl, hne1⟩ <;> tauto
      have h2 : ({x, y} : Finset V) = {a₂, b₂} := by
        ext z; simp only [mem_insert, mem_singleton] at hxy₂ ⊢
        rcases hxy₂ with ⟨rfl | rfl, rfl | rfl, hne2⟩ <;> tauto
      exact hne (h1.symm.trans h2)
  have hsame_set : (Finset.univ.filter fun p : V × V ↦ sameGroup groups p.1 p.2) =
      groups.biUnion fun H ↦ H ×ˢ H := by ext ⟨x, y⟩; simp [sameGroup_iff]
  have hsame_card : #(Finset.univ.filter fun p : V × V ↦ sameGroup groups p.1 p.2) =
      ∑ H ∈ groups, (#H) ^ 2 := by
    rw [hsame_set, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun H _ ↦ by rw [Finset.card_product, sq]
    · intro H₁ hH₁ H₂ hH₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2; simp only [mem_product] at h1 h2
      exact hne (hp.eq_of_mem_of_mem hH₁ hH₂ h1.1 h2.1)
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (V × V))) (p := fun p ↦ sameGroup groups p.1 p.2)
  rw [hsame_card, Finset.card_univ, Fintype.card_prod, ← sq] at hcompl
  have hord_eq : #orderedCross =
      #(Finset.univ.filter fun p : V × V ↦ ¬ sameGroup groups p.1 p.2) := rfl
  rw [← hord_eq, hord_pair] at hcompl; omega

/-- Point degree identity: a point `x` in group `H` lies in `(|V| - |H|) / (k - 1)` blocks. -/
theorem IsPairwiseGDD.card_filter_mem_mul_eq [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks)
    {H : Finset V} (hH : H ∈ groups) {x : V} (hx : x ∈ H) :
    #(blocks.filter (x ∈ ·)) * (k - 1) = Fintype.card V - #H :=
  card_blocks_filter_mem_mul_eq h hH hx

/-- Total block-pair identity: `#blocks * k.choose 2 = #(crossGroupPairs groups)`. -/
theorem IsPairwiseGDD.card_blocks_mul_choose_two [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks) :
    #blocks * k.choose 2 = #(crossGroupPairs groups) := by
  have hmap : #(crossGroupPairs groups) = #blocks * k.choose 2 := by
    symm
    have hsum : #blocks * k.choose 2 = ∑ B ∈ blocks, #(B.powersetCard 2) := by
      have hterm : ∀ B ∈ blocks, #(B.powersetCard 2) = k.choose 2 := fun B hB ↦ by
        rw [card_powersetCard, h.card_block_eq B hB]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hsum, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨B, e⟩ hp
      rw [mem_sigma, mem_powersetCard] at hp
      rw [mem_crossGroupPairs_iff]
      refine ⟨hp.2.2, fun x hx y hy hsg ↦ ?_⟩
      by_contra hne
      exact h.no_sameGroup_pair hsg hne B hp.1 ⟨hp.2.1 hx, hp.2.1 hy⟩
    · rintro ⟨B₁, e₁⟩ hp₁ ⟨B₂, e₂⟩ hp₂ heq
      dsimp only at heq; subst heq
      rw [mem_sigma, mem_powersetCard] at hp₁ hp₂
      obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hp₁.2.2
      have hx₁ : x ∈ B₁ := hp₁.2.1 (he ▸ by simp)
      have hy₁ : y ∈ B₁ := hp₁.2.1 (he ▸ by simp)
      have hx₂ : x ∈ B₂ := hp₂.2.1 (he ▸ by simp)
      have hy₂ : y ∈ B₂ := hp₂.2.1 (he ▸ by simp)
      have hnsg : ¬ sameGroup groups x y := fun hsg ↦
        h.no_sameGroup_pair hsg hxy B₁ hp₁.1 ⟨hx₁, hy₁⟩
      have hB : B₁ = B₂ := (h.existsUnique_block hnsg).unique ⟨hp₁.1, hx₁, hy₁⟩ ⟨hp₂.1, hx₂, hy₂⟩
      subst hB; rfl
    · intro e he
      rw [mem_crossGroupPairs_iff] at he
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he.1
      have hnsg : ¬ sameGroup groups x y := fun hsg ↦ hxy (he.2 x (by simp) y (by simp) hsg)
      obtain ⟨B, ⟨hB, hxB, hyB⟩, _⟩ := h.existsUnique_block hnsg
      refine ⟨⟨B, {x, y}⟩, mem_sigma.mpr ⟨hB, mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩⟩, rfl⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  exact hmap.symm

/-- Squared group-size block-pair identity: `2 * (#blocks * k.choose 2) = |V|^2 - ∑ H, |H|^2`. -/
theorem IsPairwiseGDD.two_mul_card_blocks_mul_choose_two [Fintype V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks) :
    2 * (#blocks * k.choose 2) = (Fintype.card V) ^ 2 - ∑ H ∈ groups, (#H) ^ 2 := by
  classical
  rw [h.card_blocks_mul_choose_two, h.partition.two_mul_card_crossGroupPairs]

/-- Disjoint-pair pigeonhole characterization of `BlockDesign.IsPairwiseGDD`: a nonempty family of
`k`-blocks (`k ≥ 2`) with no same-group pair, pairwise intersections of size at most `1`, and total
pair count `#blocks * k.choose 2 = #(crossGroupPairs groups)` is a pairwise `k`-GDD. -/
theorem isPairwiseGDD_of_card_eq [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)}
    (hpart : IsGroupPartition groups) (hne : blocks.Nonempty) (hk : ∀ B ∈ blocks, #B = k)
    (hno : ∀ B ∈ blocks, ∀ x ∈ B, ∀ y ∈ B, sameGroup groups x y → x = y)
    (hinter : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ 1)
    (hcount : #blocks * k.choose 2 = #(crossGroupPairs groups)) :
    IsPairwiseGDD k groups blocks := by
  let dom : Finset (Σ B : blocks, Finset V) :=
    (Finset.univ : Finset blocks).sigma fun B ↦ B.1.powersetCard 2
  have hdom_card : #dom = #blocks * k.choose 2 := by
    rw [Finset.card_sigma]
    have hterm : ∀ B : blocks, #(B.1.powersetCard 2) = k.choose 2 := fun B ↦ by
      rw [card_powersetCard, hk B.1 B.2]
    rw [Finset.sum_congr rfl fun B _ ↦ hterm B, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
  have hmaps : ∀ p ∈ dom, p.2 ∈ crossGroupPairs groups := by
    rintro ⟨⟨B, hB⟩, e⟩ hp
    rw [mem_sigma, mem_powersetCard] at hp; rw [mem_crossGroupPairs_iff]
    exact ⟨hp.2.2, fun x hx y hy hsg ↦ hno B hB x (hp.2.1 hx) y (hp.2.1 hy) hsg⟩
  have hinj : ∀ p₁ ∈ dom, ∀ p₂ ∈ dom, p₁.2 = p₂.2 → p₁ = p₂ := by
    rintro ⟨⟨B₁, hB₁⟩, e₁⟩ hp₁ ⟨⟨B₂, hB₂⟩, e₂⟩ hp₂ heq
    dsimp only at heq; subst heq
    rw [mem_sigma, mem_powersetCard] at hp₁ hp₂
    have hsub : e₁ ⊆ B₁ ∩ B₂ := subset_inter hp₁.2.1 hp₂.2.1
    have hle : 2 ≤ #(B₁ ∩ B₂) := hp₁.2.2 ▸ card_le_card hsub
    have hBeq : B₁ = B₂ := by by_contra hneB; have := hinter B₁ hB₁ B₂ hB₂ hneB; omega
    subst hBeq; rfl
  have himg_eq : dom.image (fun p ↦ p.2) = crossGroupPairs groups := by
    apply eq_of_subset_of_card_le
    · intro e he; rcases mem_image.mp he with ⟨p, hp, rfl⟩; exact hmaps p hp
    · rw [card_image_of_injOn hinj, hdom_card, hcount]
  refine ⟨hpart, hne, hk, ?_, ?_⟩
  · intro x y hsg hxy B hB ⟨hxB, hyB⟩; exact hxy (hno B hB x hxB y hyB hsg)
  · intro x y hnsg
    have hxy : x ≠ y := fun hxy ↦ hnsg (hxy ▸ hpart.sameGroup_refl x)
    have he_mem : ({x, y} : Finset V) ∈ dom.image (fun p ↦ p.2) := by
      rw [himg_eq, pair_mem_crossGroupPairs_iff hxy]; exact hnsg
    rcases mem_image.mp he_mem with ⟨⟨⟨B₀, hB₀⟩, e₀⟩, hp₀, he₀⟩
    dsimp only at he₀; rw [mem_sigma, mem_powersetCard] at hp₀
    have hx₀ : x ∈ B₀ := hp₀.2.1 (he₀ ▸ by simp)
    have hy₀ : y ∈ B₀ := hp₀.2.1 (he₀ ▸ by simp)
    refine ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, fun B ⟨hB, hxB, hyB⟩ ↦ ?_⟩
    have hpB : (⟨⟨B, hB⟩, {x, y}⟩ : Σ B : blocks, Finset V) ∈ dom :=
      mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hxB, singleton_subset_iff.mpr hyB⟩, card_pair hxy⟩⟩
    have hp₀' : (⟨⟨B₀, hB₀⟩, {x, y}⟩ : Σ B : blocks, Finset V) ∈ dom :=
      mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hx₀, singleton_subset_iff.mpr hy₀⟩, card_pair hxy⟩⟩
    exact congrArg (fun p : Σ B : blocks, Finset V ↦ p.1.1) (hinj _ hpB _ hp₀' rfl)

/-- Indexed-block characterization of `BlockDesign.IsPairwiseGDD`: when `mkBlock : ι → Finset V`
produces `k`-blocks (`k ≥ 2`) with no same-group pair, the map `(i, e) ↦ e` on pairs inside
`mkBlock i` is injective, and `Fintype.card ι * k.choose 2 = #(crossGroupPairs groups)`,
`Finset.univ.image mkBlock` is a pairwise `k`-GDD with `Fintype.card ι` distinct blocks. -/
theorem isPairwiseGDD_of_pairMap_inj [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    [Nonempty ι] {k : ℕ} {groups : Finset (Finset V)} (mkBlock : ι → Finset V)
    (hk2 : 2 ≤ k) (hpart : IsGroupPartition groups) (hcard : ∀ i : ι, #(mkBlock i) = k)
    (hno : ∀ i : ι, ∀ x ∈ mkBlock i, ∀ y ∈ mkBlock i, sameGroup groups x y → x = y)
    (hinj : ∀ i₁ i₂ : ι, ∀ e₁ ∈ (mkBlock i₁).powersetCard 2,
      ∀ e₂ ∈ (mkBlock i₂).powersetCard 2, e₁ = e₂ → i₁ = i₂)
    (hcount : Fintype.card ι * k.choose 2 = #(crossGroupPairs groups)) :
    IsPairwiseGDD k groups (Finset.univ.image mkBlock) := by
  have hmk_inj : Function.Injective mkBlock := fun i₁ i₂ heq ↦ by
    have h2 : 2 ≤ #(mkBlock i₁) := by rw [hcard i₁]; exact hk2
    obtain ⟨e, he⟩ := Finset.exists_subset_card_eq h2
    have he₁ : e ∈ (mkBlock i₁).powersetCard 2 := mem_powersetCard.mpr he
    have he₂ : e ∈ (mkBlock i₂).powersetCard 2 := by rw [← heq]; exact he₁
    exact hinj i₁ i₂ e he₁ e he₂ rfl
  have hblocks_card : #(Finset.univ.image mkBlock) = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
  refine isPairwiseGDD_of_card_eq hpart (Finset.univ_nonempty.image mkBlock) ?_ ?_ ?_
    (by rw [hblocks_card, hcount])
  · intro B hB; rcases mem_image.mp hB with ⟨i, _, rfl⟩; exact hcard i
  · intro B hB; rcases mem_image.mp hB with ⟨i, _, rfl⟩; exact hno i
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_image.mp hB₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hB₂ with ⟨i₂, _, rfl⟩
    by_contra hgt
    have h2 : 2 ≤ #(mkBlock i₁ ∩ mkBlock i₂) := by omega
    obtain ⟨e, he⟩ := Finset.exists_subset_card_eq h2
    have he₁ : e ∈ (mkBlock i₁).powersetCard 2 :=
      mem_powersetCard.mpr ⟨(he.1.trans inter_subset_left), he.2⟩
    have he₂ : e ∈ (mkBlock i₂).powersetCard 2 :=
      mem_powersetCard.mpr ⟨(he.1.trans inter_subset_right), he.2⟩
    have hi : i₁ = i₂ := hinj i₁ i₂ e he₁ e he₂ rfl
    exact hne (congrArg mkBlock hi)

end CountingAndCharacterizations

section Witnesses

/-- Group partition of `Fin 6` into three pairs `{0, 1}`, `{2, 3}`, `{4, 5}` (type $2^3$). -/
def threeGDDTwoThreeGroups : Finset (Finset (Fin 6)) :=
  {{0, 1}, {2, 3}, {4, 5}}

/-- The four triples forming a $3$-GDD of type $2^3$ on `Fin 6`. -/
def threeGDDTwoThreeBlocks : Finset (Finset (Fin 6)) :=
  {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}}

lemma threeGDDTwoThreeGroups_def :
    threeGDDTwoThreeGroups = {{0, 1}, {2, 3}, {4, 5}} := rfl

lemma threeGDDTwoThreeBlocks_def :
    threeGDDTwoThreeBlocks = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} := rfl

/-- The explicit $4$-block family on `Fin 6` forms a $3$-GDD of type $2^3$. -/
lemma isGDDOfType_threeGDDTwoThree :
    IsGDDOfType 3 (gddType [(2, 3)]) threeGDDTwoThreeGroups threeGDDTwoThreeBlocks := by
  have hpart : IsGroupPartition threeGDDTwoThreeGroups := by
    refine ⟨by decide, fun x ↦ ?_⟩
    fin_cases x
    · exact ⟨{0, 1}, by decide, by decide⟩
    · exact ⟨{0, 1}, by decide, by decide⟩
    · exact ⟨{2, 3}, by decide, by decide⟩
    · exact ⟨{2, 3}, by decide, by decide⟩
    · exact ⟨{4, 5}, by decide, by decide⟩
    · exact ⟨{4, 5}, by decide, by decide⟩
  have hno : ∀ B ∈ threeGDDTwoThreeBlocks, ∀ x ∈ B, ∀ y ∈ B,
      sameGroup threeGDDTwoThreeGroups x y → x = y := by
    intro B hB x hx y hy hsg
    rcases hsg with ⟨H, hH, hxH, hyH⟩
    revert B hB H hH x hx hxH y hy hyH
    decide
  have hinter : ∀ B₁ ∈ threeGDDTwoThreeBlocks, ∀ B₂ ∈ threeGDDTwoThreeBlocks,
      B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ 1 := by decide
  have hcount : #threeGDDTwoThreeBlocks * Nat.choose 3 2 =
      #(crossGroupPairs threeGDDTwoThreeGroups) := by decide
  refine ⟨isPairwiseGDD_of_card_eq hpart (by decide) (by decide) hno hinter hcount, ?_⟩
  decide

/-- An empty block collection is never a pairwise `k`-GDD. -/
lemma not_isPairwiseGDD_empty {V : Type*} (k : ℕ) (groups : Finset (Finset V)) :
    ¬ IsPairwiseGDD k groups ∅ := fun h ↦
  not_nonempty_empty h.blocks_nonempty

/-- Positive `[Nontrivial]` non-vacuity witness for `BlockDesign.IsGDDOfType` on `Fin 6`. -/
theorem exists_nontrivial_isGDDOfType :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V)
      (groups blocks : Finset (Finset V)),
      IsGDDOfType 3 (gddType [(2, 3)]) groups blocks :=
  ⟨Fin 6, inferInstance, inferInstance, threeGDDTwoThreeGroups, threeGDDTwoThreeBlocks,
    isGDDOfType_threeGDDTwoThree⟩

/-- Negative `[Nontrivial]` witness for `BlockDesign.IsPairwiseGDD` on `Fin 6`. -/
theorem exists_nontrivial_not_isPairwiseGDD :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V)
      (groups blocks : Finset (Finset V)),
      IsGroupPartition groups ∧ ¬ IsPairwiseGDD 3 groups blocks :=
  ⟨Fin 6, inferInstance, inferInstance, threeGDDTwoThreeGroups, ∅,
    isGDDOfType_threeGDDTwoThree.1.partition, not_isPairwiseGDD_empty 3 _⟩

end Witnesses

end BlockDesign
