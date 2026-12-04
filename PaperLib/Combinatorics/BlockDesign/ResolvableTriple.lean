module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import Mathlib.Order.Partition.Finpartition

/-!
# Resolvable Triple Systems and Parallel Classes

Parallel classes (`BlockDesign.IsParallelClass`), simple and multiset resolutions
(`BlockDesign.IsResolution`, `BlockDesign.IsMultisetResolution`), simple and multiset
resolvability (`BlockDesign.IsResolvable`, `BlockDesign.IsMultisetResolvable`), and simple and
multiset triple systems $\mathrm{TS}(v, \lambda)$ (`BlockDesign.IsTripleSystem`,
`BlockDesign.IsMultisetTripleSystem`) without `[DecidableEq]` binders in `Prop` signatures.

We establish bidirectional bridges with `Finpartition`, `Finset.IsBIBD`, and `IsSteinerTriple`,
equivalence transport along `X ≃ Y`, closure under disjoint simple unions and multiset sums,
point-replication, block-count, and parallel-class-count identities, and unconditional `3 ∣ v`
divisibility for all `v lam : ℕ`.

## Main declarations

- `BlockDesign.IsParallelClass`, `BlockDesign.IsParallelClass.toFinpartition`,
  `BlockDesign.isParallelClass_iff_exists_finpartition`, `BlockDesign.Covers`: parallel classes,
  subset coverage, and equivalence with `Finpartition Finset.univ`.
- `BlockDesign.IsResolution`, `BlockDesign.IsResolvable`, `BlockDesign.IsMultisetResolution`,
  `BlockDesign.IsMultisetResolvable`, `BlockDesign.IsResolution.toMultiset`,
  `BlockDesign.IsResolvable.toMultiset`, `BlockDesign.IsResolvable.union`,
  `BlockDesign.IsMultisetResolvable.add`: simple and multiset resolutions and resolvability.
- `BlockDesign.IsTripleSystem`, `BlockDesign.IsMultisetTripleSystem`,
  `BlockDesign.isTripleSystem_and_pos_iff_isBIBD`, `BlockDesign.isTripleSystem_iff_isBIBD`,
  `BlockDesign.isTripleSystem_one_iff_isSteinerTriple`, `BlockDesign.IsTripleSystem.toMultiset`,
  `BlockDesign.IsTripleSystem.union`, `BlockDesign.IsMultisetTripleSystem.add`: simple and multiset
  triple systems, `Finset.IsBIBD` and `IsSteinerTriple` bridges, and index additivity.
- `BlockDesign.IsMultisetTripleSystem.two_mul_card_filter_mem`,
  `BlockDesign.IsMultisetTripleSystem.three_mul_card_blocks`,
  `BlockDesign.IsMultisetTripleSystem.card_classes_eq`,
  `BlockDesign.IsMultisetTripleSystem.three_dvd_of_isMultisetResolvable`,
  `BlockDesign.IsTripleSystem.three_mul_card_blocks`,
  `BlockDesign.IsTripleSystem.card_classes_eq`,
  `BlockDesign.IsTripleSystem.three_dvd_of_isResolvable`: counting and divisibility theorems.
-/

@[expose] public section

open Finset

namespace BlockDesign

/-! ### Section 1: Parallel Classes and Subset Coverage -/

section ParallelClasses

private lemma pairwiseDisjoint_map_finsetCongr {X Y : Type*} (e : X ≃ Y) {P : Finset (Finset X)}
    (h : (P : Set (Finset X)).PairwiseDisjoint id) :
    ((P.map e.finsetCongr.toEmbedding : Finset (Finset Y)) : Set (Finset Y)).PairwiseDisjoint
      id := by
  rw [coe_map]
  intro _ hB₁ _ hB₂ hne
  rcases (Set.mem_image _ _ _).mp hB₁ with ⟨A₁, hA₁, rfl⟩
  rcases (Set.mem_image _ _ _).mp hB₂ with ⟨A₂, hA₂, rfl⟩
  have hd := h hA₁ hA₂ fun heq ↦ hne (congrArg e.finsetCongr.toEmbedding heq)
  rw [Function.onFun, id_eq, disjoint_iff_ne] at hd ⊢
  rintro _ hy₁ _ hy₂
  rcases mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases mem_map.mp hy₂ with ⟨x₂, hx₂, rfl⟩
  exact e.toEmbedding.injective.ne (hd x₁ hx₁ x₂ hx₂)

private lemma map_finsetCongr_symm_map {X Y : Type*} (e : X ≃ Y) (P : Finset (Finset X)) :
    (P.map e.finsetCongr.toEmbedding).map e.symm.finsetCongr.toEmbedding = P := by
  ext B
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, e.finsetCongr.symm_apply_apply B⟩⟩
  rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hB₀

private lemma multiset_map_finsetCongr_symm {X Y : Type*} (e : X ≃ Y) (m : Multiset (Finset X)) :
    (m.map e.finsetCongr).map e.symm.finsetCongr = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, ih, ← Equiv.finsetCongr_symm,
      e.finsetCongr.symm_apply_apply]

/-- A finite block family `P` *covers* `S` (`BlockDesign.Covers`) if `S ⊆ B` for some `B ∈ P`. -/
def Covers {X : Type*} (P : Finset (Finset X)) (S : Finset X) : Prop := ∃ B ∈ P, S ⊆ B

/-- Definitional unfolding of `BlockDesign.Covers`. -/
lemma covers_def {X : Type*} (P : Finset (Finset X)) (S : Finset X) :
    Covers P S ↔ ∃ B ∈ P, S ⊆ B := Iff.rfl

/-- Characterization of `BlockDesign.Covers P S` via existence of `B ∈ P` with `S ⊆ B`. -/
@[simp, grind =]
lemma covers_iff {X : Type*} {P : Finset (Finset X)} {S : Finset X} :
    Covers P S ↔ ∃ B ∈ P, S ⊆ B := Iff.rfl

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.Covers`. -/
@[grind =]
lemma covers_map_iff {X Y : Type*} (e : X ≃ Y) {P : Finset (Finset X)} {S : Finset X} :
    Covers (P.map e.finsetCongr.toEmbedding) (e.finsetCongr S) ↔ Covers P S := by
  simp only [covers_def, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, fun ⟨B, hB, hsub⟩ ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, map_subset_map.mpr hsub⟩⟩
  rintro ⟨_, ⟨B, hB, rfl⟩, hsub⟩
  exact ⟨B, hB, map_subset_map.mp hsub⟩

/-- A finite family `P : Finset (Finset X)` of blocks on `X` is a *parallel class*
(`BlockDesign.IsParallelClass`) if every block in `P` is nonempty, distinct blocks in `P` are
disjoint, and every point `x : X` belongs to at least one block of `P`. -/
def IsParallelClass {X : Type*} (P : Finset (Finset X)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ B ∈ P, x ∈ B

/-- Definitional unfolding of `BlockDesign.IsParallelClass`. -/
lemma isParallelClass_def {X : Type*} (P : Finset (Finset X)) :
    IsParallelClass P ↔
      (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset X)).PairwiseDisjoint id ∧
        ∀ x : X, ∃ B ∈ P, x ∈ B := Iff.rfl

/-- Simp characterization of `BlockDesign.IsParallelClass`. -/
@[simp, grind =]
lemma isParallelClass_iff {X : Type*} {P : Finset (Finset X)} :
    IsParallelClass P ↔
      (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset X)).PairwiseDisjoint id ∧
        ∀ x : X, ∃ B ∈ P, x ∈ B := Iff.rfl

/-- Explicit quantifier characterization of `BlockDesign.IsParallelClass`. -/
lemma isParallelClass_iff_forall {X : Type*} {P : Finset (Finset X)} :
    IsParallelClass P ↔
      (∀ B ∈ P, B.Nonempty) ∧ (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
        ∀ x : X, ∃ B ∈ P, x ∈ B := by
  simp only [isParallelClass_def, Set.PairwiseDisjoint, Set.Pairwise, mem_coe, Function.onFun,
    id_eq]

/-- The empty subset never belongs to a parallel class. -/
lemma IsParallelClass.empty_notMem {X : Type*} {P : Finset (Finset X)} (hP : IsParallelClass P) :
    ∅ ∉ P := fun h ↦ not_nonempty_empty (hP.1 ∅ h)

/-- Any two blocks of a parallel class sharing a point are equal. -/
lemma IsParallelClass.eq_of_mem {X : Type*} {P : Finset (Finset X)} (hP : IsParallelClass P)
    {B₁ B₂ : Finset X} (hB₁ : B₁ ∈ P) (hB₂ : B₂ ∈ P) {x : X} (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) :
    B₁ = B₂ :=
  hP.2.1.elim hB₁ hB₂ (not_disjoint_iff.mpr ⟨x, hx₁, hx₂⟩)

/-- Every point `x : X` belongs to a unique block of a parallel class `P`. -/
lemma IsParallelClass.existsUnique_mem {X : Type*} {P : Finset (Finset X)}
    (hP : IsParallelClass P) (x : X) : ∃! B, B ∈ P ∧ x ∈ B := by
  obtain ⟨B, hB, hxB⟩ := hP.2.2 x
  exact ⟨B, ⟨hB, hxB⟩, fun B' ⟨hB', hxB'⟩ ↦ hP.eq_of_mem hB' hB hxB' hxB⟩

/-- On an empty type `X`, `∅` is a parallel class. -/
lemma isParallelClass_empty_of_isEmpty {X : Type*} [IsEmpty X] :
    IsParallelClass (∅ : Finset (Finset X)) :=
  ⟨fun _ hB ↦ False.elim (notMem_empty _ hB), by simp, isEmptyElim⟩

/-- On an empty type `X`, every parallel class equals `∅`. -/
lemma IsParallelClass.eq_empty_of_isEmpty {X : Type*} [IsEmpty X] {P : Finset (Finset X)}
    (hP : IsParallelClass P) : P = ∅ :=
  eq_empty_of_forall_notMem fun _ hB ↦ isEmptyElim (hP.1 _ hB).choose

/-- On a nonempty finite type `X`, `{Finset.univ}` is a parallel class. -/
lemma isParallelClass_singleton_univ {X : Type*} [Fintype X] [Nonempty X] :
    IsParallelClass ({Finset.univ} : Finset (Finset X)) :=
  ⟨fun B hB ↦ mem_singleton.mp hB ▸ univ_nonempty, by simp,
    fun x ↦ ⟨Finset.univ, mem_singleton_self _, mem_univ x⟩⟩

/-- Convert a parallel class `P` on finite `X` into a `Finpartition` of `Finset.univ`. -/
def IsParallelClass.toFinpartition {X : Type*} [Fintype X] [DecidableEq X] {P : Finset (Finset X)}
    (hP : IsParallelClass P) : Finpartition (Finset.univ : Finset X) where
  parts := P
  supIndep := hP.2.1.supIndep
  sup_parts := by ext x; simp only [mem_sup, id_eq, mem_univ, iff_true]; exact hP.2.2 x
  bot_notMem := hP.empty_notMem

/-- The parts of `hP.toFinpartition` equal `P`. -/
@[simp, grind =]
lemma IsParallelClass.toFinpartition_parts {X : Type*} [Fintype X] [DecidableEq X]
    {P : Finset (Finset X)} (hP : IsParallelClass P) : hP.toFinpartition.parts = P := rfl

/-- The parts of any `Finpartition` of `Finset.univ` form a parallel class on `X`. -/
lemma IsParallelClass.ofFinpartition {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Finpartition (Finset.univ : Finset X)) : IsParallelClass Q.parts :=
  ⟨fun _ hB ↦ Q.nonempty_of_mem_parts hB, Q.supIndep.pairwiseDisjoint,
    fun x ↦ Q.exists_mem (mem_univ x)⟩

/-- Bidirectional characterization of `BlockDesign.IsParallelClass` via `Finpartition`. -/
theorem isParallelClass_iff_exists_finpartition {X : Type*} [Fintype X] [DecidableEq X]
    {P : Finset (Finset X)} :
    IsParallelClass P ↔ ∃ Q : Finpartition (Finset.univ : Finset X), Q.parts = P :=
  ⟨fun hP ↦ ⟨hP.toFinpartition, rfl⟩, fun ⟨Q, hQ⟩ ↦ hQ ▸ IsParallelClass.ofFinpartition Q⟩

/-- The sum of block cardinalities in a parallel class on `X` equals `Fintype.card X`. -/
lemma IsParallelClass.sum_card_eq {X : Type*} [Fintype X] {P : Finset (Finset X)}
    (hP : IsParallelClass P) : ∑ B ∈ P, #B = Fintype.card X := by
  classical simpa using hP.toFinpartition.sum_card_parts

/-- If every block in a parallel class `P` has size `k`, then `Fintype.card X = k * #P`. -/
lemma IsParallelClass.card_ground_eq_mul {X : Type*} [Fintype X] {k : ℕ} {P : Finset (Finset X)}
    (hP : IsParallelClass P) (hk : ∀ B ∈ P, #B = k) : Fintype.card X = k * #P := by
  rw [← hP.sum_card_eq, sum_const_nat hk, Nat.mul_comm]

/-- If every block in a parallel class `P` has size `k`, then `k ∣ Fintype.card X`. -/
lemma IsParallelClass.dvd_card_ground {X : Type*} [Fintype X] {k : ℕ} {P : Finset (Finset X)}
    (hP : IsParallelClass P) (hk : ∀ B ∈ P, #B = k) : k ∣ Fintype.card X :=
  ⟨#P, hP.card_ground_eq_mul hk⟩

/-- Every point `x : X` lies in a unique block of a parallel class `P`. -/
lemma IsParallelClass.card_filter_mem_eq_one {X : Type*} [DecidableEq X] {P : Finset (Finset X)}
    (hP : IsParallelClass P) (x : X) : #(P.filter (x ∈ ·)) = 1 := by
  obtain ⟨B₀, ⟨hB₀, hx₀⟩, huniq⟩ := hP.existsUnique_mem x
  refine card_eq_one.mpr ⟨B₀, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hB₀, hx₀⟩, ?_⟩⟩
  exact fun B hB ↦ huniq B (mem_filter.mp hB)

/-- Transporting a parallel class along `e : X ≃ Y` yields a parallel class. -/
lemma IsParallelClass.map {X Y : Type*} (e : X ≃ Y) {P : Finset (Finset X)}
    (hP : IsParallelClass P) : IsParallelClass (P.map e.finsetCongr.toEmbedding) :=
  ⟨fun _ hB ↦ by rcases mem_map.mp hB with ⟨A, hA, rfl⟩; exact (hP.1 A hA).map,
    pairwiseDisjoint_map_finsetCongr e hP.2.1,
    fun y ↦ by
      obtain ⟨A, hA, hx⟩ := hP.2.2 (e.symm y)
      exact ⟨e.finsetCongr A, mem_map_of_mem e.finsetCongr.toEmbedding hA, by simpa using hx⟩⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsParallelClass`. -/
@[grind =]
theorem isParallelClass_map_iff {X Y : Type*} (e : X ≃ Y) {P : Finset (Finset X)} :
    IsParallelClass (P.map e.finsetCongr.toEmbedding) ↔ IsParallelClass P :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map] using h.map e.symm, fun h ↦ h.map e⟩

end ParallelClasses

/-! ### Section 2: Simple and Multiset Resolutions and Resolvability -/

section Resolutions

/-- A finite family `classes` is a *resolution* (`BlockDesign.IsResolution`) of a simple block
family `blocks` if `classes` is nonempty, every `P ∈ classes` is a parallel class on `X`, distinct
parallel classes in `classes` are disjoint, and `classes.biUnion id = blocks`. -/
def IsResolution {X : Type*} (blocks : Finset (Finset X))
    (classes : Finset (Finset (Finset X))) : Prop :=
  classes.Nonempty ∧ (∀ P ∈ classes, IsParallelClass P) ∧
    (classes : Set (Finset (Finset X))).PairwiseDisjoint id ∧
    (by classical exact classes.biUnion id) = blocks

/-- Definitional unfolding of `BlockDesign.IsResolution` without `[DecidableEq X]`. -/
lemma isResolution_def {X : Type*} (blocks : Finset (Finset X))
    (classes : Finset (Finset (Finset X))) :
    IsResolution blocks classes ↔
      classes.Nonempty ∧ (∀ P ∈ classes, IsParallelClass P) ∧
        (classes : Set (Finset (Finset X))).PairwiseDisjoint id ∧
        (by classical exact classes.biUnion id) = blocks := Iff.rfl

/-- Characterization of `BlockDesign.IsResolution` under `[DecidableEq X]`. -/
@[simp, grind =]
lemma isResolution_iff {X : Type*} [DecidableEq X] {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} :
    IsResolution blocks classes ↔
      classes.Nonempty ∧ (∀ P ∈ classes, IsParallelClass P) ∧
        (classes : Set (Finset (Finset X))).PairwiseDisjoint id ∧
        classes.biUnion id = blocks := by
  rw [isResolution_def]; congr!

/-- Decidability-free membership characterization of `BlockDesign.IsResolution`. -/
lemma isResolution_iff_forall {X : Type*} {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} :
    IsResolution blocks classes ↔
      classes.Nonempty ∧ (∀ P ∈ classes, IsParallelClass P) ∧
        (classes : Set (Finset (Finset X))).PairwiseDisjoint id ∧
        (∀ P ∈ classes, P ⊆ blocks) ∧ ∀ B ∈ blocks, ∃ P ∈ classes, B ∈ P := by
  classical
  rw [isResolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨?_, fun ⟨hsub, hcov⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun P hP B hB ↦ mem_biUnion.mpr ⟨P, hP, hB⟩, fun B hB ↦ mem_biUnion.mp hB⟩
  · ext B; simp only [mem_biUnion, id_eq]
    exact ⟨fun ⟨P, hP, hBP⟩ ↦ hsub P hP hBP, hcov B⟩

/-- A simple block family `blocks` is *resolvable* (`BlockDesign.IsResolvable`) if it admits a
resolution. -/
def IsResolvable {X : Type*} (blocks : Finset (Finset X)) : Prop :=
  ∃ classes : Finset (Finset (Finset X)), IsResolution blocks classes

/-- Definitional unfolding of `BlockDesign.IsResolvable`. -/
lemma isResolvable_def {X : Type*} (blocks : Finset (Finset X)) :
    IsResolvable blocks ↔ ∃ classes : Finset (Finset (Finset X)), IsResolution blocks classes :=
  Iff.rfl

/-- Simp characterization of `BlockDesign.IsResolvable`. -/
@[simp, grind =]
lemma isResolvable_iff {X : Type*} {blocks : Finset (Finset X)} :
    IsResolvable blocks ↔ ∃ classes : Finset (Finset (Finset X)), IsResolution blocks classes :=
  Iff.rfl

/-- A multiset `classes` is a *multiset resolution* (`BlockDesign.IsMultisetResolution`) of
`blocks` if `classes ≠ 0`, every `P ∈ classes` is a parallel class on `X`, and
`classes.bind Finset.val = blocks`. -/
def IsMultisetResolution {X : Type*} (blocks : Multiset (Finset X))
    (classes : Multiset (Finset (Finset X))) : Prop :=
  classes ≠ 0 ∧ (∀ P ∈ classes, IsParallelClass P) ∧ classes.bind Finset.val = blocks

/-- Definitional unfolding of `BlockDesign.IsMultisetResolution`. -/
lemma isMultisetResolution_def {X : Type*} (blocks : Multiset (Finset X))
    (classes : Multiset (Finset (Finset X))) :
    IsMultisetResolution blocks classes ↔
      classes ≠ 0 ∧ (∀ P ∈ classes, IsParallelClass P) ∧ classes.bind Finset.val = blocks :=
  Iff.rfl

/-- Simp characterization of `BlockDesign.IsMultisetResolution`. -/
@[simp, grind =]
lemma isMultisetResolution_iff {X : Type*} {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} :
    IsMultisetResolution blocks classes ↔
      classes ≠ 0 ∧ (∀ P ∈ classes, IsParallelClass P) ∧ classes.bind Finset.val = blocks :=
  Iff.rfl

/-- Every block `B ∈ P` of a parallel class `P ∈ classes` in a multiset resolution belongs to
`blocks`. -/
lemma IsMultisetResolution.mem_blocks_of_mem {X : Type*} {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} (h : IsMultisetResolution blocks classes)
    {P : Finset (Finset X)} (hP : P ∈ classes) {B : Finset X} (hB : B ∈ P) : B ∈ blocks :=
  h.2.2 ▸ Multiset.mem_bind.mpr ⟨P, hP, mem_val.mpr hB⟩

/-- A multiset of blocks `blocks` is *multiset-resolvable* (`BlockDesign.IsMultisetResolvable`) if
it admits a multiset resolution. -/
def IsMultisetResolvable {X : Type*} (blocks : Multiset (Finset X)) : Prop :=
  ∃ classes : Multiset (Finset (Finset X)), IsMultisetResolution blocks classes

/-- Definitional unfolding of `BlockDesign.IsMultisetResolvable`. -/
lemma isMultisetResolvable_def {X : Type*} (blocks : Multiset (Finset X)) :
    IsMultisetResolvable blocks ↔
      ∃ classes : Multiset (Finset (Finset X)), IsMultisetResolution blocks classes := Iff.rfl

/-- Simp characterization of `BlockDesign.IsMultisetResolvable`. -/
@[simp, grind =]
lemma isMultisetResolvable_iff {X : Type*} {blocks : Multiset (Finset X)} :
    IsMultisetResolvable blocks ↔
      ∃ classes : Multiset (Finset (Finset X)), IsMultisetResolution blocks classes := Iff.rfl

/-- Every simple resolution `IsResolution blocks classes` lifts to a multiset resolution
`IsMultisetResolution blocks.val classes.val`. -/
lemma IsResolution.toMultiset {X : Type*} {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} (h : IsResolution blocks classes) :
    IsMultisetResolution blocks.val classes.val := by
  classical
  obtain ⟨hne, hpar, hdisj, hbi⟩ := isResolution_iff.mp h
  exact ⟨by simpa using hne.ne_empty, fun P hP ↦ hpar P (mem_val.mp hP),
    congrArg Finset.val ((disjiUnion_eq_biUnion classes id hdisj).trans hbi)⟩

/-- Every simple resolvable block family `blocks` lifts to `IsMultisetResolvable blocks.val`. -/
lemma IsResolvable.toMultiset {X : Type*} {blocks : Finset (Finset X)} (h : IsResolvable blocks) :
    IsMultisetResolvable blocks.val :=
  let ⟨classes, hres⟩ := h; ⟨classes.val, hres.toMultiset⟩

/-- The union of two disjoint resolvable simple block families is resolvable. -/
theorem IsResolvable.union {X : Type*} [DecidableEq X] {blocks₁ blocks₂ : Finset (Finset X)}
    (hdisj : Disjoint blocks₁ blocks₂) (h₁ : IsResolvable blocks₁) (h₂ : IsResolvable blocks₂) :
    IsResolvable (blocks₁ ∪ blocks₂) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hempty {b : Finset (Finset X)} (hb : IsResolvable b) : b = ∅ := by
      obtain ⟨c, hc⟩ := hb
      refine eq_empty_of_forall_notMem fun B hB ↦ ?_
      obtain ⟨P, hP, hBP⟩ := (isResolution_iff_forall.mp hc).2.2.2.2 B hB
      rw [(hc.2.1 P hP).eq_empty_of_isEmpty] at hBP
      exact notMem_empty B hBP
    rw [hempty h₁, hempty h₂, union_empty]
    exact ⟨{∅}, isResolution_iff.mpr ⟨singleton_nonempty _,
      fun P hP ↦ mem_singleton.mp hP ▸ isParallelClass_empty_of_isEmpty, by simp, by simp⟩⟩
  · obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    have hf₁ := isResolution_iff_forall.mp hc₁
    have hf₂ := isResolution_iff_forall.mp hc₂
    refine ⟨c₁ ∪ c₂, isResolution_iff.mpr ⟨hc₁.1.mono subset_union_left, ?_, ?_, ?_⟩⟩
    · exact fun P hP ↦ (mem_union.mp hP).elim (hc₁.2.1 P) (hc₂.2.1 P)
    · intro P₁ hP₁ P₂ hP₂ hne
      rw [mem_coe, mem_union] at hP₁ hP₂
      rcases hP₁ with hP₁ | hP₁ <;> rcases hP₂ with hP₂ | hP₂
      · exact hc₁.2.2.1 hP₁ hP₂ hne
      · exact hdisj.mono (hf₁.2.2.2.1 P₁ hP₁) (hf₂.2.2.2.1 P₂ hP₂)
      · exact (hdisj.mono (hf₁.2.2.2.1 P₂ hP₂) (hf₂.2.2.2.1 P₁ hP₁)).symm
      · exact hc₂.2.2.1 hP₁ hP₂ hne
    · ext B
      rw [mem_biUnion, mem_union, ← (isResolution_iff.mp hc₁).2.2.2,
        ← (isResolution_iff.mp hc₂).2.2.2, mem_biUnion, mem_biUnion]
      simp only [mem_union, or_and_right, exists_or]

/-- Multiset resolutions add under multiset sum of blocks and parallel-class multisets. -/
lemma IsMultisetResolution.add {X : Type*} {blocks₁ blocks₂ : Multiset (Finset X)}
    {classes₁ classes₂ : Multiset (Finset (Finset X))}
    (h₁ : IsMultisetResolution blocks₁ classes₁) (h₂ : IsMultisetResolution blocks₂ classes₂) :
    IsMultisetResolution (blocks₁ + blocks₂) (classes₁ + classes₂) :=
  ⟨fun h ↦ h₁.1 (add_eq_zero.mp h).1,
    fun P hP ↦ (Multiset.mem_add.mp hP).elim (h₁.2.1 P) (h₂.2.1 P),
    by rw [Multiset.add_bind, h₁.2.2, h₂.2.2]⟩

/-- The multiset sum of two multiset-resolvable block multisets is multiset-resolvable. -/
theorem IsMultisetResolvable.add {X : Type*} {blocks₁ blocks₂ : Multiset (Finset X)}
    (h₁ : IsMultisetResolvable blocks₁) (h₂ : IsMultisetResolvable blocks₂) :
    IsMultisetResolvable (blocks₁ + blocks₂) :=
  let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂; ⟨c₁ + c₂, hc₁.add hc₂⟩

/-- Any nonzero natural-number multiple `k • blocks` of a multiset-resolvable block multiset is
multiset-resolvable. -/
theorem IsMultisetResolvable.nsmul {X : Type*} {k : ℕ} (hk : k ≠ 0)
    {blocks : Multiset (Finset X)} (h : IsMultisetResolvable blocks) :
    IsMultisetResolvable (k • blocks) := by
  induction k with
  | zero => exact absurd rfl hk
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using h
    · rw [succ_nsmul]; exact (ih hn).add h

/-- Transporting a resolution along `e : X ≃ Y` yields a resolution on `Y`. -/
lemma IsResolution.map {X Y : Type*} (e : X ≃ Y) {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} (h : IsResolution blocks classes) :
    IsResolution (blocks.map e.finsetCongr.toEmbedding)
      (classes.map e.finsetCongr.finsetCongr.toEmbedding) := by
  rw [isResolution_iff_forall] at h ⊢
  obtain ⟨hne, hpar, hdisj, hsub, hcov⟩ := h
  refine ⟨hne.map, fun _ hQ ↦ ?_, pairwiseDisjoint_map_finsetCongr e.finsetCongr hdisj,
    fun _ hQ ↦ ?_, fun _ hB ↦ ?_⟩
  · rcases mem_map.mp hQ with ⟨P, hP, rfl⟩; exact (hpar P hP).map e
  · rcases mem_map.mp hQ with ⟨P, hP, rfl⟩; exact map_subset_map.mpr (hsub P hP)
  · rcases mem_map.mp hB with ⟨A, hA, rfl⟩
    obtain ⟨P, hP, hAP⟩ := hcov A hA
    exact ⟨e.finsetCongr.finsetCongr P,
      mem_map_of_mem e.finsetCongr.finsetCongr.toEmbedding hP,
      mem_map_of_mem e.finsetCongr.toEmbedding hAP⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsResolution`. -/
@[simp, grind =]
theorem isResolution_map_iff {X Y : Type*} (e : X ≃ Y) {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} :
    IsResolution (blocks.map e.finsetCongr.toEmbedding)
      (classes.map e.finsetCongr.finsetCongr.toEmbedding) ↔ IsResolution blocks classes := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  have hsymm := h.map e.symm
  have he : e.symm.finsetCongr = e.finsetCongr.symm := rfl
  have hc := map_finsetCongr_symm_map e.finsetCongr classes
  rwa [map_finsetCongr_symm_map, he, hc] at hsymm

/-- Transporting a resolvable block family along `e : X ≃ Y` yields a resolvable block family. -/
lemma IsResolvable.map {X Y : Type*} (e : X ≃ Y) {blocks : Finset (Finset X)}
    (h : IsResolvable blocks) : IsResolvable (blocks.map e.finsetCongr.toEmbedding) :=
  let ⟨classes, hres⟩ := h; ⟨classes.map e.finsetCongr.finsetCongr.toEmbedding, hres.map e⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsResolvable`. -/
@[grind =]
theorem isResolvable_map_iff {X Y : Type*} (e : X ≃ Y) {blocks : Finset (Finset X)} :
    IsResolvable (blocks.map e.finsetCongr.toEmbedding) ↔ IsResolvable blocks :=
  ⟨fun h ↦ by have hs := h.map e.symm; rwa [map_finsetCongr_symm_map] at hs, fun h ↦ h.map e⟩

/-- Transporting a multiset resolution along `e : X ≃ Y` yields a multiset resolution on `Y`. -/
lemma IsMultisetResolution.map {X Y : Type*} (e : X ≃ Y) {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} (h : IsMultisetResolution blocks classes) :
    IsMultisetResolution (blocks.map e.finsetCongr) (classes.map e.finsetCongr.finsetCongr) := by
  obtain ⟨hne, hpar, hbind⟩ := h
  refine ⟨by simpa using hne, fun Q hQ ↦ ?_, ?_⟩
  · rcases Multiset.mem_map.mp hQ with ⟨P, hP, rfl⟩; exact (hpar P hP).map e
  · rw [Multiset.bind_map]
    have hval : (fun P : Finset (Finset X) ↦ (e.finsetCongr.finsetCongr P).val) =
        fun P ↦ P.val.map e.finsetCongr := funext fun _ ↦ rfl
    rw [hval, ← Multiset.map_bind, hbind]

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsMultisetResolution`. -/
@[grind =]
theorem isMultisetResolution_map_iff {X Y : Type*} (e : X ≃ Y) {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} :
    IsMultisetResolution (blocks.map e.finsetCongr) (classes.map e.finsetCongr.finsetCongr) ↔
      IsMultisetResolution blocks classes := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  have hsymm := h.map e.symm
  have he : e.symm.finsetCongr = e.finsetCongr.symm := rfl
  have hc := multiset_map_finsetCongr_symm e.finsetCongr classes
  rwa [multiset_map_finsetCongr_symm, he, hc] at hsymm

/-- Transporting a multiset-resolvable block multiset along `e : X ≃ Y` yields a
multiset-resolvable block multiset. -/
lemma IsMultisetResolvable.map {X Y : Type*} (e : X ≃ Y) {blocks : Multiset (Finset X)}
    (h : IsMultisetResolvable blocks) : IsMultisetResolvable (blocks.map e.finsetCongr) :=
  let ⟨classes, hres⟩ := h; ⟨classes.map e.finsetCongr.finsetCongr, hres.map e⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsMultisetResolvable`. -/
@[grind =]
theorem isMultisetResolvable_map_iff {X Y : Type*} (e : X ≃ Y) {blocks : Multiset (Finset X)} :
    IsMultisetResolvable (blocks.map e.finsetCongr) ↔ IsMultisetResolvable blocks :=
  ⟨fun h ↦ by have hs := h.map e.symm; rwa [multiset_map_finsetCongr_symm] at hs, fun h ↦ h.map e⟩

end Resolutions

/-! ### Section 3: Simple and Multiset Triple Systems, Counting, and Divisibility -/

section TripleSystemsAndCounting

private lemma multiset_sum_map_const {α : Type*} (m : Multiset α) {c : ℕ} {f : α → ℕ}
    (hf : ∀ x ∈ m, f x = c) : (m.map f).sum = c * m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, hf a (Multiset.mem_cons_self a s),
      ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)]
    ring

private lemma multiset_sum_map_ite {α : Type*} (m : Multiset α) (p : α → Prop) [DecidablePred p]
    (c : ℕ) : (m.map (fun a ↦ if p a then c else 0)).sum = c * (m.filter p).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    split_ifs with ha
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.card_cons]; ring
    · rw [Multiset.filter_cons_of_neg s ha, zero_add]

private lemma multiset_sum_map_sum_ite {α β : Type*} (m : Multiset α) (s : Finset β)
    (p : β → α → Prop) [∀ b a, Decidable (p b a)] :
    (m.map (fun a ↦ ∑ b ∈ s, (if p b a then 1 else 0))).sum =
      ∑ b ∈ s, (m.filter (p b)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs with hba
    · rw [Multiset.filter_cons_of_pos _ hba, Multiset.card_cons, Nat.add_comm]
    · rw [Multiset.filter_cons_of_neg _ hba, zero_add]

variable {X : Type*} [Fintype X]

/-- A finite block family `blocks` on `X` is a *simple triple system* $\mathrm{TS}(v, \lambda)$
(`BlockDesign.IsTripleSystem`) if `Fintype.card X = v`, every `B ∈ blocks` has `#B = 3`, and every
`2`-subset `S ⊆ X` lies in `lam` blocks of `blocks`. -/
def IsTripleSystem (v lam : ℕ) (blocks : Finset (Finset X)) : Prop :=
  Fintype.card X = v ∧ (∀ B ∈ blocks, #B = 3) ∧
    ∀ S : Finset X, #S = 2 → (by classical exact #(blocks.filter (S ⊆ ·))) = lam

/-- Definitional unfolding of `BlockDesign.IsTripleSystem` without `[DecidableEq X]`. -/
lemma isTripleSystem_def (v lam : ℕ) (blocks : Finset (Finset X)) :
    IsTripleSystem v lam blocks ↔
      Fintype.card X = v ∧ (∀ B ∈ blocks, #B = 3) ∧
        ∀ S : Finset X, #S = 2 → (by classical exact #(blocks.filter (S ⊆ ·))) = lam := Iff.rfl

/-- Characterization of `BlockDesign.IsTripleSystem` under `[DecidableEq X]`. -/
@[simp, grind =]
lemma isTripleSystem_iff [DecidableEq X] {v lam : ℕ} {blocks : Finset (Finset X)} :
    IsTripleSystem v lam blocks ↔
      Fintype.card X = v ∧ (∀ B ∈ blocks, #B = 3) ∧
        ∀ S : Finset X, #S = 2 → #(blocks.filter (S ⊆ ·)) = lam := by
  rw [isTripleSystem_def]; congr!

/-- A block multiset `blocks` on `X` is a *multiset triple system* $\mathrm{TS}(v, \lambda)$
(`BlockDesign.IsMultisetTripleSystem`) if `Fintype.card X = v`, every `B ∈ blocks` has `#B = 3`,
and every `2`-subset `S ⊆ X` lies in `lam` blocks counted with multiplicity. -/
def IsMultisetTripleSystem (v lam : ℕ) (blocks : Multiset (Finset X)) : Prop :=
  Fintype.card X = v ∧ (∀ B ∈ blocks, #B = 3) ∧
    ∀ S : Finset X, #S = 2 → (by classical exact (blocks.filter (S ⊆ ·)).card) = lam

/-- Definitional unfolding of `BlockDesign.IsMultisetTripleSystem` without `[DecidableEq X]`. -/
lemma isMultisetTripleSystem_def (v lam : ℕ) (blocks : Multiset (Finset X)) :
    IsMultisetTripleSystem v lam blocks ↔
      Fintype.card X = v ∧ (∀ B ∈ blocks, #B = 3) ∧
        ∀ S : Finset X, #S = 2 → (by classical exact (blocks.filter (S ⊆ ·)).card) = lam :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsMultisetTripleSystem` under `[DecidableEq X]`. -/
@[simp, grind =]
lemma isMultisetTripleSystem_iff [DecidableEq X] {v lam : ℕ} {blocks : Multiset (Finset X)} :
    IsMultisetTripleSystem v lam blocks ↔
      Fintype.card X = v ∧ (∀ B ∈ blocks, #B = 3) ∧
        ∀ S : Finset X, #S = 2 → (blocks.filter (S ⊆ ·)).card = lam := by
  rw [isMultisetTripleSystem_def]; congr!

/-- Canonical lift of `IsTripleSystem v lam blocks` to `IsMultisetTripleSystem v lam blocks.val`. -/
lemma IsTripleSystem.toMultiset {v lam : ℕ} {blocks : Finset (Finset X)}
    (h : IsTripleSystem v lam blocks) : IsMultisetTripleSystem v lam blocks.val := by
  classical
  rw [isTripleSystem_iff] at h
  exact isMultisetTripleSystem_iff.mpr ⟨h.1, fun B hB ↦ h.2.1 B (mem_val.mp hB), h.2.2⟩

/-- Bidirectional bridge between `BlockDesign.IsTripleSystem` with `0 < lam` and `Finset.IsBIBD`. -/
theorem isTripleSystem_and_pos_iff_isBIBD {v lam : ℕ} {blocks : Finset (Finset X)} :
    IsTripleSystem v lam blocks ∧ 0 < lam ↔ blocks.IsBIBD v 3 lam := by
  classical rw [isTripleSystem_iff, Finset.isBIBD_iff]; tauto

/-- When `0 < lam`, `BlockDesign.IsTripleSystem v lam blocks` is equivalent to
`Finset.IsBIBD v 3 lam blocks`. -/
theorem isTripleSystem_iff_isBIBD {v lam : ℕ} (hlam : 0 < lam) {blocks : Finset (Finset X)} :
    IsTripleSystem v lam blocks ↔ blocks.IsBIBD v 3 lam :=
  ⟨fun h ↦ isTripleSystem_and_pos_iff_isBIBD.mp ⟨h, hlam⟩,
    fun h ↦ (isTripleSystem_and_pos_iff_isBIBD.mpr h).1⟩

/-- Bidirectional bridge between `BlockDesign.IsTripleSystem v 1` and `IsSteinerTriple` for all
`v : ℕ`. -/
theorem isTripleSystem_one_iff_isSteinerTriple {v : ℕ} {blocks : Finset (Finset X)} :
    IsTripleSystem v 1 blocks ↔ IsSteinerTriple blocks ∧ Fintype.card X = v := by
  rw [isTripleSystem_iff_isBIBD Nat.one_pos, ← SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD]

/-- `blocks` on `X` is a simple $\mathrm{TS}(|X|, 1)$ iff `IsSteinerTriple blocks`. -/
theorem isTripleSystem_card_one_iff_isSteinerTriple {blocks : Finset (Finset X)} :
    IsTripleSystem (Fintype.card X) 1 blocks ↔ IsSteinerTriple blocks := by
  rw [isTripleSystem_one_iff_isSteinerTriple, and_iff_left rfl]

/-- Disjoint union of simple triple systems of indices `lam₁` and `lam₂` has index `lam₁ + lam₂`. -/
theorem IsTripleSystem.union [DecidableEq X] {v lam₁ lam₂ : ℕ}
    {blocks₁ blocks₂ : Finset (Finset X)} (hdisj : Disjoint blocks₁ blocks₂)
    (h₁ : IsTripleSystem v lam₁ blocks₁) (h₂ : IsTripleSystem v lam₂ blocks₂) :
    IsTripleSystem v (lam₁ + lam₂) (blocks₁ ∪ blocks₂) := by
  rw [isTripleSystem_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun B hB ↦ (mem_union.mp hB).elim (h₁.2.1 B) (h₂.2.1 B), fun S hS ↦ ?_⟩
  rw [filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
    h₁.2.2 S hS, h₂.2.2 S hS]

/-- Multiset sum of multiset triple systems of indices `lam₁` and `lam₂` has index `lam₁ + lam₂`. -/
theorem IsMultisetTripleSystem.add {v lam₁ lam₂ : ℕ} {blocks₁ blocks₂ : Multiset (Finset X)}
    (h₁ : IsMultisetTripleSystem v lam₁ blocks₁) (h₂ : IsMultisetTripleSystem v lam₂ blocks₂) :
    IsMultisetTripleSystem v (lam₁ + lam₂) (blocks₁ + blocks₂) := by
  classical
  rw [isMultisetTripleSystem_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun B hB ↦ (Multiset.mem_add.mp hB).elim (h₁.2.1 B) (h₂.2.1 B), fun S hS ↦ ?_⟩
  rw [Multiset.filter_add, Multiset.card_add, h₁.2.2 S hS, h₂.2.2 S hS]

/-- Scalar multiplication `k • blocks` scales the index of a multiset triple system by `k`. -/
theorem IsMultisetTripleSystem.nsmul (k : ℕ) {v lam : ℕ} {blocks : Multiset (Finset X)}
    (h : IsMultisetTripleSystem v lam blocks) :
    IsMultisetTripleSystem v (k * lam) (k • blocks) := by
  induction k with
  | zero =>
    classical
    rw [zero_nsmul, Nat.zero_mul, isMultisetTripleSystem_iff]
    exact ⟨h.1, fun _ hB ↦ False.elim (Multiset.notMem_zero _ hB), fun _ _ ↦ by simp⟩
  | succ k ih => rw [succ_nsmul, Nat.succ_mul]; exact ih.add h

/-- Point-replication identity `2 * (blocks.filter (x ∈ ·)).card = lam * (v - 1)` for a multiset
triple system. -/
theorem IsMultisetTripleSystem.two_mul_card_filter_mem [DecidableEq X] {v lam : ℕ}
    {blocks : Multiset (Finset X)} (h : IsMultisetTripleSystem v lam blocks) (x : X) :
    2 * (blocks.filter (x ∈ ·)).card = lam * (v - 1) := by
  have hm := isMultisetTripleSystem_iff.mp h
  have hB_sum (B : Finset X) (hB : B ∈ blocks) :
      ∑ y ∈ (univ : Finset X).erase x, (if x ∈ B ∧ y ∈ B then 1 else 0) =
        if x ∈ B then 2 else 0 := by
    split_ifs with hxB
    · have hcongr : ∑ y ∈ (univ : Finset X).erase x, (if x ∈ B ∧ y ∈ B then 1 else 0) =
          ∑ y ∈ (univ : Finset X).erase x, (if y ∈ B then 1 else 0) :=
        sum_congr rfl fun y _ ↦ by simp [hxB]
      rw [hcongr, ← card_filter]
      have hfeq : ((univ : Finset X).erase x).filter (· ∈ B) = B.erase x := by
        ext y; simp [mem_erase, and_comm]
      rw [hfeq, card_erase_of_mem hxB, hm.2.1 B hB]
    · exact sum_eq_zero fun y _ ↦ by simp [hxB]
  have lhs_eq : (blocks.map (fun B ↦
      ∑ y ∈ (univ : Finset X).erase x, (if x ∈ B ∧ y ∈ B then 1 else 0))).sum =
      2 * (blocks.filter (x ∈ ·)).card :=
    (congrArg Multiset.sum (Multiset.map_congr rfl hB_sum)).trans
      (multiset_sum_map_ite blocks (x ∈ ·) 2)
  have rhs_eq : ∑ y ∈ (univ : Finset X).erase x, (blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)).card =
      lam * (v - 1) := by
    have hy (y : X) (hy : y ∈ (univ : Finset X).erase x) :
        (blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)).card = lam := by
      have hfc : blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B) = blocks.filter ({x, y} ⊆ ·) :=
        Multiset.filter_congr fun B _ ↦ by simp [insert_subset_iff]
      rw [hfc]
      exact hm.2.2 {x, y} (card_pair (mem_erase.mp hy).1.symm)
    rw [sum_const_nat hy, card_erase_of_mem (mem_univ x), card_univ, hm.1, Nat.mul_comm]
  exact lhs_eq.symm.trans
    ((multiset_sum_map_sum_ite blocks ((univ : Finset X).erase x) fun y B ↦ x ∈ B ∧ y ∈ B).trans
      rhs_eq)

/-- Total block-count identity `3 * blocks.card = lam * v.choose 2` for a multiset triple system
for all `v lam : ℕ`. -/
theorem IsMultisetTripleSystem.three_mul_card_blocks {v lam : ℕ} {blocks : Multiset (Finset X)}
    (h : IsMultisetTripleSystem v lam blocks) : 3 * blocks.card = lam * v.choose 2 := by
  classical
  have hm := isMultisetTripleSystem_iff.mp h
  let P2 : Finset (Finset X) := (univ : Finset X).powersetCard 2
  have hB_pairs (B : Finset X) (hB : B ∈ blocks) :
      ∑ S ∈ P2, (if S ⊆ B then 1 else 0) = 3 := by
    rw [← card_filter]
    have hfeq : P2.filter (· ⊆ B) = B.powersetCard 2 := by
      ext S; simp [P2, mem_powersetCard, and_comm]
    rw [hfeq, card_powersetCard, hm.2.1 B hB]; decide
  have lhs_eq := multiset_sum_map_const blocks hB_pairs
  have rhs_eq : ∑ S ∈ P2, (blocks.filter (S ⊆ ·)).card = lam * v.choose 2 := by
    rw [sum_const_nat fun S hS ↦ hm.2.2 S (mem_powersetCard.mp hS).2]
    simp [card_powersetCard, hm.1, Nat.mul_comm]
  exact lhs_eq.symm.trans ((multiset_sum_map_sum_ite blocks P2 (· ⊆ ·)).trans rhs_eq)

/-- Explicit block count `blocks.card = lam * v.choose 2 / 3` for a multiset triple system. -/
theorem IsMultisetTripleSystem.card_blocks_eq {v lam : ℕ} {blocks : Multiset (Finset X)}
    (h : IsMultisetTripleSystem v lam blocks) : blocks.card = lam * v.choose 2 / 3 := by
  have hm := h.three_mul_card_blocks; omega

/-- Point-replication identity `2 * #(blocks.filter (x ∈ ·)) = lam * (v - 1)` for a simple triple
system. -/
theorem IsTripleSystem.two_mul_card_filter_mem [DecidableEq X] {v lam : ℕ}
    {blocks : Finset (Finset X)} (h : IsTripleSystem v lam blocks) (x : X) :
    2 * #(blocks.filter (x ∈ ·)) = lam * (v - 1) :=
  h.toMultiset.two_mul_card_filter_mem x

/-- Total block-count identity `3 * #blocks = lam * v.choose 2` for a simple triple system for all
`v lam : ℕ`. -/
theorem IsTripleSystem.three_mul_card_blocks {v lam : ℕ} {blocks : Finset (Finset X)}
    (h : IsTripleSystem v lam blocks) : 3 * #blocks = lam * v.choose 2 :=
  h.toMultiset.three_mul_card_blocks

/-- Explicit block count `#blocks = lam * v.choose 2 / 3` for a simple triple system. -/
theorem IsTripleSystem.card_blocks_eq {v lam : ℕ} {blocks : Finset (Finset X)}
    (h : IsTripleSystem v lam blocks) : #blocks = lam * v.choose 2 / 3 :=
  h.toMultiset.card_blocks_eq

/-- Parallel-class double-counting identity `2 * classes.card = lam * (v - 1)` for a multiset
resolution of a multiset $\mathrm{TS}(v, \lambda)$ when `1 ≤ v`. -/
theorem IsMultisetTripleSystem.two_mul_card_classes {v lam : ℕ} {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} (h : IsMultisetTripleSystem v lam blocks)
    (hres : IsMultisetResolution blocks classes) (hv : 1 ≤ v) :
    2 * classes.card = lam * (v - 1) := by
  classical
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.1 ▸ hv)
  have hmem_count : (blocks.filter (x ∈ ·)).card = classes.card := by
    rw [← hres.2.2, Multiset.filter_bind, Multiset.card_bind]
    have hc := multiset_sum_map_const classes
      (f := Multiset.card ∘ fun P : Finset (Finset X) ↦ P.val.filter (x ∈ ·)) (c := 1)
      fun P hP ↦ (hres.2.1 P hP).card_filter_mem_eq_one x
    simpa using hc
  rw [← hmem_count]
  exact h.two_mul_card_filter_mem x

/-- Parallel-class count `classes.card = lam * (v - 1) / 2` for a multiset resolution when `1 ≤ v`.
-/
theorem IsMultisetTripleSystem.card_classes_eq {v lam : ℕ} {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} (h : IsMultisetTripleSystem v lam blocks)
    (hres : IsMultisetResolution blocks classes) (hv : 1 ≤ v) :
    classes.card = lam * (v - 1) / 2 := by
  have hm := h.two_mul_card_classes hres hv; omega

/-- Every multiset resolution of a multiset $\mathrm{TS}(v, 2)$ with `1 ≤ v` has `v - 1` parallel
classes. -/
theorem IsMultisetTripleSystem.card_classes_eq_sub_one_of_two {v : ℕ} {blocks : Multiset (Finset X)}
    {classes : Multiset (Finset (Finset X))} (h : IsMultisetTripleSystem v 2 blocks)
    (hres : IsMultisetResolution blocks classes) (hv : 1 ≤ v) : classes.card = v - 1 := by
  have hm := h.two_mul_card_classes hres hv; omega

/-- Parallel-class double-counting identity `2 * #classes = lam * (v - 1)` for a simple resolution
when `1 ≤ v`. -/
theorem IsTripleSystem.two_mul_card_classes {v lam : ℕ} {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} (h : IsTripleSystem v lam blocks)
    (hres : IsResolution blocks classes) (hv : 1 ≤ v) : 2 * #classes = lam * (v - 1) :=
  h.toMultiset.two_mul_card_classes hres.toMultiset hv

/-- Parallel-class count `#classes = lam * (v - 1) / 2` for a simple resolution when `1 ≤ v`. -/
theorem IsTripleSystem.card_classes_eq {v lam : ℕ} {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} (h : IsTripleSystem v lam blocks)
    (hres : IsResolution blocks classes) (hv : 1 ≤ v) : #classes = lam * (v - 1) / 2 :=
  h.toMultiset.card_classes_eq hres.toMultiset hv

/-- Every simple resolution of a simple $\mathrm{TS}(v, 2)$ with `1 ≤ v` has `v - 1` parallel
classes. -/
theorem IsTripleSystem.card_classes_eq_sub_one_of_two {v : ℕ} {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} (h : IsTripleSystem v 2 blocks)
    (hres : IsResolution blocks classes) (hv : 1 ≤ v) : #classes = v - 1 :=
  h.toMultiset.card_classes_eq_sub_one_of_two hres.toMultiset hv

/-- Unconditional order divisibility `3 ∣ v` for any multiset-resolvable multiset triple system
$\mathrm{TS}(v, \lambda)$ (valid for all `v lam : ℕ`). -/
theorem IsMultisetTripleSystem.three_dvd_of_isMultisetResolvable {v lam : ℕ}
    {blocks : Multiset (Finset X)} (h : IsMultisetTripleSystem v lam blocks)
    (hres : IsMultisetResolvable blocks) : 3 ∣ v := by
  obtain ⟨classes, hc⟩ := hres
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hc.1
  refine ⟨#P, h.1.symm.trans ?_⟩
  exact (hc.2.1 P hP).card_ground_eq_mul fun B hB ↦ h.2.1 B (hc.mem_blocks_of_mem hP hB)

/-- Unconditional order divisibility `3 ∣ v` for any simple resolvable triple system
$\mathrm{TS}(v, \lambda)$ (valid for all `v lam : ℕ`). -/
theorem IsTripleSystem.three_dvd_of_isResolvable {v lam : ℕ} {blocks : Finset (Finset X)}
    (h : IsTripleSystem v lam blocks) (hres : IsResolvable blocks) : 3 ∣ v :=
  h.toMultiset.three_dvd_of_isMultisetResolvable hres.toMultiset

end TripleSystemsAndCounting

section EquivTripleSystems

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Transporting a simple triple system along `e : X ≃ Y` yields a simple triple system on `Y`. -/
lemma IsTripleSystem.map (e : X ≃ Y) {v lam : ℕ} {blocks : Finset (Finset X)}
    (h : IsTripleSystem v lam blocks) :
    IsTripleSystem v lam (blocks.map e.finsetCongr.toEmbedding) := by
  classical
  rw [isTripleSystem_iff] at h ⊢
  refine ⟨(Fintype.card_congr e.symm).trans h.1, fun _ hB ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_map.mp hB with ⟨A, hA, rfl⟩; simpa using h.2.1 A hA
  · rw [filter_map, card_map]
    have hfilt : blocks.filter ((fun B ↦ T ⊆ B) ∘ e.finsetCongr.toEmbedding) =
        blocks.filter (e.symm.finsetCongr T ⊆ ·) := by
      refine filter_congr fun A _ ↦ ?_
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, subset_iff]
      refine ⟨fun hsub x hx ↦ ?_, fun hsub y hy ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨z, hz, rfl⟩
        simpa using mem_map_of_mem e.symm.toEmbedding (hsub hz)
      · simpa using mem_map_of_mem e.toEmbedding (hsub (mem_map_of_mem e.symm.toEmbedding hy))
    rw [hfilt]
    exact h.2.2 (e.symm.finsetCongr T) (by simpa using hT)

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsTripleSystem`. -/
@[simp, grind =]
theorem isTripleSystem_map_iff (e : X ≃ Y) {v lam : ℕ} {blocks : Finset (Finset X)} :
    IsTripleSystem v lam (blocks.map e.finsetCongr.toEmbedding) ↔ IsTripleSystem v lam blocks :=
  ⟨fun h ↦ by have hs := h.map e.symm; rwa [map_finsetCongr_symm_map] at hs, fun h ↦ h.map e⟩

/-- Transporting a multiset triple system along `e : X ≃ Y` yields a multiset triple system on
`Y`. -/
lemma IsMultisetTripleSystem.map (e : X ≃ Y) {v lam : ℕ} {blocks : Multiset (Finset X)}
    (h : IsMultisetTripleSystem v lam blocks) :
    IsMultisetTripleSystem v lam (blocks.map e.finsetCongr) := by
  classical
  rw [isMultisetTripleSystem_iff] at h ⊢
  refine ⟨(Fintype.card_congr e.symm).trans h.1, fun _ hB ↦ ?_, fun T hT ↦ ?_⟩
  · rcases Multiset.mem_map.mp hB with ⟨A, hA, rfl⟩; simpa using h.2.1 A hA
  · rw [Multiset.filter_map, Multiset.card_map]
    have hfilt : blocks.filter ((fun B ↦ T ⊆ B) ∘ ⇑e.finsetCongr) =
        blocks.filter (e.symm.finsetCongr T ⊆ ·) := by
      refine Multiset.filter_congr fun A _ ↦ ?_
      simp only [Function.comp_apply, Equiv.finsetCongr_apply, subset_iff]
      refine ⟨fun hsub x hx ↦ ?_, fun hsub y hy ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨z, hz, rfl⟩
        simpa using mem_map_of_mem e.symm.toEmbedding (hsub hz)
      · simpa using mem_map_of_mem e.toEmbedding (hsub (mem_map_of_mem e.symm.toEmbedding hy))
    rw [hfilt]
    exact h.2.2 (e.symm.finsetCongr T) (by simpa using hT)

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsMultisetTripleSystem`. -/
@[simp, grind =]
theorem isMultisetTripleSystem_map_iff (e : X ≃ Y) {v lam : ℕ} {blocks : Multiset (Finset X)} :
    IsMultisetTripleSystem v lam (blocks.map e.finsetCongr) ↔
      IsMultisetTripleSystem v lam blocks :=
  ⟨fun h ↦ by have hs := h.map e.symm; rwa [multiset_map_finsetCongr_symm] at hs, fun h ↦ h.map e⟩

end EquivTripleSystems

end BlockDesign
