/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.PartitionAlgebra.Basic

import PaperLib.GroupTheory.Semigroup.PartitionIdempotent

/-!
# Set Compositions, Diagram Stretching, Stretched Identities, and Stretch Morphisms

This module develops Campbell's diagram-stretching operation on `Semigroup.PartitionDiagram` and its
algebraic lift to `PaperLib.PartitionAlgebra`, proved under standard Lean axioms:

1. **Set compositions (`PaperLib.PartitionDiagram.SetComposition`)**:
   ordered lists `α.parts : List (Finset Y)` of pairwise disjoint nonempty finite subsets of `Y`,
   with `length`, `get`, and disjoint-union `support`.
2. **Diagram stretching (`PaperLib.PartitionDiagram.stretch`)**:
   inflating a diagram `d : PartitionDiagram (Fin α.length)` to `PartitionDiagram Y` by replacing
   each vertex `i` with the block `α.get i` and extending `Y \ α.support` by identity pairs
   `{y, y'}`. We prove preservation of composition (`stretch_mul`), reflection (`stretch_star`),
   injectivity (`stretch_injective`), exact preservation of floating-component counts
   (`floatingCount_stretch`), and the unit criterion (`stretch_one_eq_one_iff`).
3. **Stretched identities (`PaperLib.PartitionDiagram.IsStretchedIdentity`)**:
   diagrams of the form `stretch α (1 : PartitionDiagram (Fin α.length))`, characterized on finite
   types as those diagrams whose every block has equal upper and lower node sets
   (`isStretchedIdentity_iff_forall_blocks`), or equivalently where every `y` connects to `y'`
   (`isStretchedIdentity_iff_rel_inl_inr`).
4. **Algebraic stretch morphisms (`PaperLib.PartitionAlgebra.stretchNonUnitalAlgHom` and
   `PaperLib.PartitionAlgebra.stretchAlgHom`)**:
   injective `*`-preserving non-unital `R`-algebra embeddings
   `PartitionAlgebra R ξ (Fin α.length) →ₙₐ[R] PartitionAlgebra R ξ Y` (unital iff every part of
   `α` has cardinality `1`), together with concrete non-unital, unital, and stretched-identity
   witnesses on `Fin 3`.

## Main definitions

* `PaperLib.PartitionDiagram.SetComposition`,
  `PaperLib.PartitionDiagram.SetComposition.length`,
  `PaperLib.PartitionDiagram.SetComposition.get`,
  `PaperLib.PartitionDiagram.SetComposition.support`,
  `PaperLib.PartitionDiagram.SetComposition.empty`: ordered set compositions on `Y` and their
  indexing and disjoint-union support.
* `PaperLib.PartitionDiagram.stretch`: diagram stretching sending
  `d : PartitionDiagram (Fin α.length)` to `PartitionDiagram Y`.
* `PaperLib.PartitionDiagram.IsStretchedIdentity`: predicate identifying stretched identity
  diagrams.
* `PaperLib.PartitionAlgebra.stretchNonUnitalAlgHom`,
  `PaperLib.PartitionAlgebra.stretchAlgHom`: non-unital and unital stretch algebra embeddings on
  `PaperLib.PartitionAlgebra`.

## Main results

* `PaperLib.PartitionDiagram.stretch_mul`, `PaperLib.PartitionDiagram.stretch_star`,
  `PaperLib.PartitionDiagram.stretch_injective`,
  `PaperLib.PartitionDiagram.floatingCount_stretch`,
  `PaperLib.PartitionDiagram.stretch_one_eq_one_iff`: multiplicativity, involution
  compatibility, injectivity, floating-component preservation, and unit criterion for `stretch`.
* `PaperLib.PartitionDiagram.isStretchedIdentity_one`,
  `PaperLib.PartitionDiagram.isStretchedIdentity_isProjection`,
  `PaperLib.PartitionDiagram.isStretchedIdentity_isIdempotentElem`,
  `PaperLib.PartitionDiagram.isStretchedIdentity_iff_rel_inl_inr`,
  `PaperLib.PartitionDiagram.isStretchedIdentity_iff_forall_blocks`: projection property and
  finite characterizations of stretched identities.
* `PaperLib.PartitionAlgebra.stretchNonUnitalAlgHom_injective`,
  `PaperLib.PartitionAlgebra.stretchNonUnitalAlgHom_star`,
  `PaperLib.PartitionAlgebra.stretchNonUnitalAlgHom_one_eq_one_iff`,
  `PaperLib.PartitionAlgebra.stretchNonUnitalAlgHom_one_isIdempotentElem`,
  `PaperLib.PartitionAlgebra.stretchAlgHom_injective`,
  `PaperLib.PartitionAlgebra.stretchAlgHom_star`: injectivity, star-equivariance, and unitality
  criteria for algebraic stretch embeddings.
* `PaperLib.PartitionAlgebra.exists_nonunital_stretch_witness_fin3`,
  `PaperLib.PartitionAlgebra.exists_unital_stretch_witness_fin3`,
  `PaperLib.PartitionAlgebra.exists_stretchedIdentity_separation_fin3`: concrete non-unital,
  unital, and stretched-identity separation witnesses on `Fin 3`.

## References

* T. Halverson and A. Ram, *Partition algebras*, European J. Combin. 26 (2005), 869–921,
  `doi:10.1016/j.ejc.2004.06.005`.
* J. East, *Generators and relations for partition monoids and algebras*, J. Algebra (2011),
  `doi:10.1016/j.jalgebra.2011.04.008`.
-/

public section

namespace PaperLib

open Semigroup

namespace PartitionDiagram

open Semigroup.PartitionDiagram

/-! ### 1. Set Compositions -/

section SetCompositions

/-- A *set composition* on `Y`: an ordered list of nonempty, pairwise disjoint finite subsets of
`Y`. -/
@[ext]
structure SetComposition (Y : Type*) where
  /-- The ordered list of disjoint nonempty parts. -/
  parts : List (Finset Y)
  /-- Every part in `parts` is nonempty. -/
  nonempty_mem : ∀ s ∈ parts, s.Nonempty
  /-- Distinct entries of `parts` are pairwise disjoint. -/
  pairwise_disjoint : parts.Pairwise Disjoint

namespace SetComposition

section Basic

variable {Y : Type*}

/-- The number of parts of a set composition `α`. -/
@[expose] def length (α : SetComposition Y) : ℕ := α.parts.length

/-- Definitional unfolding of `SetComposition.length`. -/
lemma length_def (α : SetComposition Y) : α.length = α.parts.length := rfl

/-- The `i`-th part of a set composition `α`. -/
def get (α : SetComposition Y) (i : Fin α.length) : Finset Y := α.parts[i]

/-- Definitional unfolding of `SetComposition.get`. -/
lemma get_def (α : SetComposition Y) (i : Fin α.length) : α.get i = α.parts[i] := by rfl

@[simp] theorem get_mem (α : SetComposition Y) (i : Fin α.length) : α.get i ∈ α.parts :=
  List.getElem_mem i.isLt

/-- Every indexed part `α.get i` is nonempty. -/
theorem get_nonempty (α : SetComposition Y) (i : Fin α.length) : (α.get i).Nonempty :=
  α.nonempty_mem _ (α.get_mem i)

/-- Distinct indices in `Fin α.length` label disjoint parts. -/
theorem disjoint_get {α : SetComposition Y} {i j : Fin α.length} (hij : i ≠ j) :
    Disjoint (α.get i) (α.get j) := by
  have hpair := List.pairwise_iff_getElem.mp α.pairwise_disjoint
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hpair i.1 j.1 i.isLt j.isLt hlt
  · exact absurd (Fin.ext heq) hij
  · exact (hpair j.1 i.1 j.isLt i.isLt hgt).symm

/-- Two parts `α.get i` and `α.get j` containing a common element `y` must have `i = j`. -/
theorem eq_of_mem_get {α : SetComposition Y} {i j : Fin α.length} {y : Y}
    (hi : y ∈ α.get i) (hj : y ∈ α.get j) : i = j := by
  by_contra hij
  exact (Finset.disjoint_left.mp (α.disjoint_get hij)) hi hj

/-- The union of all parts of `α`, formed as a disjoint union over `Fin α.length`. -/
def support (α : SetComposition Y) : Finset Y :=
  (Finset.univ : Finset (Fin α.length)).disjiUnion α.get
    (show ((Finset.univ : Finset (Fin α.length)) : Set (Fin α.length)).PairwiseDisjoint α.get
      from fun _ _ _ _ hij ↦ α.disjoint_get hij)

/-- Membership in `α.support` means membership in `α.get i` for some `i : Fin α.length`. -/
@[grind =] theorem mem_support_iff {α : SetComposition Y} {y : Y} :
    y ∈ α.support ↔ ∃ i : Fin α.length, y ∈ α.get i := by
  simp [support]

/-- Alternative characterization of `α.support` in terms of `α.parts`. -/
theorem mem_support_iff_exists_mem_parts {α : SetComposition Y} {y : Y} :
    y ∈ α.support ↔ ∃ s ∈ α.parts, y ∈ s := by
  rw [mem_support_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨α.get i, α.get_mem i, hi⟩, fun ⟨s, hs, hy⟩ ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  exact ⟨⟨i, hi⟩, hy⟩

/-- The cardinality of `α.support` is the sum of the cardinalities of its parts. -/
theorem card_support (α : SetComposition Y) :
    α.support.card = ∑ i : Fin α.length, (α.get i).card :=
  Finset.card_disjiUnion _ _ _

/-- The empty set composition on `Y`, with `length = 0` and `support = ∅`. -/
def empty (Y : Type*) : SetComposition Y where
  parts := []
  nonempty_mem := by simp
  pairwise_disjoint := by simp

@[simp] theorem empty_parts (Y : Type*) : (empty Y).parts = [] := by rfl

@[simp] theorem empty_length (Y : Type*) : (empty Y).length = 0 := by rfl

@[simp] theorem empty_support (Y : Type*) : (empty Y).support = ∅ := by
  ext; simp [mem_support_iff]

end Basic

end SetComposition

end SetCompositions

/-! ### 2. Diagram Stretching and Combinatorial Properties -/

section StretchDiagrams

variable {Y : Type*}

private noncomputable def stretchPartIdx {α : SetComposition Y} {y : Y} (hy : y ∈ α.support) :
    Fin α.length :=
  Classical.choose (SetComposition.mem_support_iff.mp hy)

private lemma mem_get_stretchPartIdx {α : SetComposition Y} {y : Y} (hy : y ∈ α.support) :
    y ∈ α.get (stretchPartIdx hy) :=
  Classical.choose_spec (SetComposition.mem_support_iff.mp hy)

private lemma stretchPartIdx_eq_of_mem_get {α : SetComposition Y} {i : Fin α.length} {y : Y}
    (hy : y ∈ α.get i) (hyS : y ∈ α.support := SetComposition.mem_support_iff.mpr ⟨i, hy⟩) :
    stretchPartIdx hyS = i :=
  α.eq_of_mem_get (mem_get_stretchPartIdx hyS) hy

/-- **Diagram stretching**: inflate `d : PartitionDiagram (Fin α.length)` to `PartitionDiagram Y`
by expanding each vertex `i : Fin α.length` into the block `α.get i` and attaching `{y, y'}` for
all `y ∉ α.support`. -/
def stretch (α : SetComposition Y) (d : PartitionDiagram (Fin α.length)) :
    PartitionDiagram Y where
  toSetoid :=
    { r u v :=
        (∃ i j : Fin α.length, Sum.elim id id u ∈ α.get i ∧ Sum.elim id id v ∈ α.get j ∧
          d.Rel (Sum.map (fun _ ↦ i) (fun _ ↦ i) u) (Sum.map (fun _ ↦ j) (fun _ ↦ j) v)) ∨
        (Sum.elim id id u ∉ α.support ∧ Sum.elim id id v ∉ α.support ∧
          Sum.elim id id u = Sum.elim id id v)
      iseqv :=
        { refl := fun u ↦ by
            by_cases hu : Sum.elim id id u ∈ α.support
            · obtain ⟨i, hi⟩ := SetComposition.mem_support_iff.mp hu
              exact Or.inl ⟨i, i, hi, hi, d.rel_refl _⟩
            · exact Or.inr ⟨hu, hu, rfl⟩
          symm := by
            rintro u v (⟨i, j, hi, hj, hrel⟩ | ⟨hu, hv, heq⟩)
            · exact Or.inl ⟨j, i, hj, hi, d.rel_symm hrel⟩
            · exact Or.inr ⟨hv, hu, heq.symm⟩
          trans := by
            rintro u v w (⟨i, j, hi, hj, h1⟩ | ⟨hu, hv, heq1⟩)
              (⟨j', k, hj', hk, h2⟩ | ⟨hv', hw, heq2⟩)
            · obtain rfl : j = j' := α.eq_of_mem_get hj hj'
              exact Or.inl ⟨i, k, hi, hk, d.rel_trans h1 h2⟩
            · exact absurd (SetComposition.mem_support_iff.mpr ⟨j, hj⟩) hv'
            · exact absurd (SetComposition.mem_support_iff.mpr ⟨j', hj'⟩) hv
            · exact Or.inr ⟨hu, hw, heq1.trans heq2⟩ } }

private lemma stretch_rel_iff_of_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {u v : Y ⊕ Y} {i j : Fin α.length}
    (hu : Sum.elim id id u ∈ α.get i) (hv : Sum.elim id id v ∈ α.get j) :
    (stretch α d).Rel u v ↔
      d.Rel (Sum.map (fun _ ↦ i) (fun _ ↦ i) u) (Sum.map (fun _ ↦ j) (fun _ ↦ j) v) := by
  rw [rel_def]
  change (∃ i' j', _) ∨ _ ↔ _
  refine ⟨?_, fun h ↦ Or.inl ⟨i, j, hu, hv, h⟩⟩
  rintro (⟨i', j', hi', hj', hrel⟩ | ⟨hu', _, _⟩)
  · obtain rfl : i' = i := α.eq_of_mem_get hi' hu
    obtain rfl : j' = j := α.eq_of_mem_get hj' hv
    exact hrel
  · exact absurd (SetComposition.mem_support_iff.mpr ⟨i, hu⟩) hu'

/-- Upper-upper relation in `stretch α d` for vertices in parts `α.get i₁` and `α.get i₂`. -/
theorem stretch_rel_inl_inl_of_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {i₁ i₂ : Fin α.length} {y₁ y₂ : Y}
    (h₁ : y₁ ∈ α.get i₁) (h₂ : y₂ ∈ α.get i₂) :
    (stretch α d).Rel (Sum.inl y₁) (Sum.inl y₂) ↔ d.Rel (Sum.inl i₁) (Sum.inl i₂) :=
  stretch_rel_iff_of_mem h₁ h₂

/-- Upper-lower relation in `stretch α d` for vertices in parts `α.get i₁` and `α.get i₂`. -/
theorem stretch_rel_inl_inr_of_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {i₁ i₂ : Fin α.length} {y₁ y₂ : Y}
    (h₁ : y₁ ∈ α.get i₁) (h₂ : y₂ ∈ α.get i₂) :
    (stretch α d).Rel (Sum.inl y₁) (Sum.inr y₂) ↔ d.Rel (Sum.inl i₁) (Sum.inr i₂) :=
  stretch_rel_iff_of_mem h₁ h₂

/-- Lower-lower relation in `stretch α d` for vertices in parts `α.get i₁` and `α.get i₂`. -/
theorem stretch_rel_inr_inr_of_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {i₁ i₂ : Fin α.length} {y₁ y₂ : Y}
    (h₁ : y₁ ∈ α.get i₁) (h₂ : y₂ ∈ α.get i₂) :
    (stretch α d).Rel (Sum.inr y₁) (Sum.inr y₂) ↔ d.Rel (Sum.inr i₁) (Sum.inr i₂) :=
  stretch_rel_iff_of_mem h₁ h₂

/-- No vertex inside `α.support` is related in `stretch α d` to a vertex outside `α.support`. -/
theorem not_stretch_rel_of_mem_of_not_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {u v : Y ⊕ Y}
    (hu : Sum.elim id id u ∈ α.support) (hv : Sum.elim id id v ∉ α.support) :
    ¬ (stretch α d).Rel u v := by
  intro h
  rw [rel_def] at h
  change (∃ i j, _) ∨ _ at h
  rcases h with ⟨_, j, _, hj, _⟩ | ⟨hu', _, _⟩
  · exact hv (SetComposition.mem_support_iff.mpr ⟨j, hj⟩)
  · exact hu' hu

/-- Outside `α.support`, `stretch α d` restricts to identity pairs `{y, y'}`. -/
theorem stretch_rel_of_not_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {u v : Y ⊕ Y}
    (hu : Sum.elim id id u ∉ α.support) (hv : Sum.elim id id v ∉ α.support) :
    (stretch α d).Rel u v ↔ Sum.elim id id u = Sum.elim id id v := by
  rw [rel_def]
  change (∃ i j, _) ∨ _ ↔ _
  refine ⟨?_, fun heq ↦ Or.inr ⟨hu, hv, heq⟩⟩
  rintro (⟨i, _, hi, _, _⟩ | ⟨_, _, heq⟩)
  · exact absurd (SetComposition.mem_support_iff.mpr ⟨i, hi⟩) hu
  · exact heq

/-- Diagram stretching commutes with the reflection involution `star`. -/
@[simp] theorem stretch_star (α : SetComposition Y) (d : PartitionDiagram (Fin α.length)) :
    stretch α (star d) = star (stretch α d) := by
  refine ext_rel_iff.mpr fun u v ↦ ?_
  rw [star_rel_iff]
  by_cases hu : Sum.elim id id u ∈ α.support <;> by_cases hv : Sum.elim id id v ∈ α.support
  · obtain ⟨i, hi⟩ := SetComposition.mem_support_iff.mp hu
    obtain ⟨j, hj⟩ := SetComposition.mem_support_iff.mp hv
    have hu' : Sum.elim id id u.swap ∈ α.get i := by rcases u with x | x <;> exact hi
    have hv' : Sum.elim id id v.swap ∈ α.get j := by rcases v with y | y <;> exact hj
    rw [stretch_rel_iff_of_mem hi hj, stretch_rel_iff_of_mem hu' hv', star_rel_iff]
    have hsw : ∀ (k : Fin α.length) (w : Y ⊕ Y),
        (Sum.map (fun _ ↦ k) (fun _ ↦ k) w).swap = Sum.map (fun _ ↦ k) (fun _ ↦ k) w.swap := by
      intro k w; rcases w with z | z <;> rfl
    rw [hsw, hsw]
  · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem hu hv), fun h ↦ ?_⟩
    have hu' : Sum.elim id id u.swap ∈ α.support := by rcases u with x | x <;> exact hu
    have hv' : Sum.elim id id v.swap ∉ α.support := by rcases v with y | y <;> exact hv
    exact absurd h (not_stretch_rel_of_mem_of_not_mem hu' hv')
  · refine ⟨fun h ↦ absurd ((stretch α (star d)).rel_symm h)
        (not_stretch_rel_of_mem_of_not_mem hv hu), fun h ↦ ?_⟩
    have hu' : Sum.elim id id u.swap ∉ α.support := by rcases u with x | x <;> exact hu
    have hv' : Sum.elim id id v.swap ∈ α.support := by rcases v with y | y <;> exact hv
    exact absurd ((stretch α d).rel_symm h) (not_stretch_rel_of_mem_of_not_mem hv' hu')
  · have hu' : Sum.elim id id u.swap ∉ α.support := by rcases u with x | x <;> exact hu
    have hv' : Sum.elim id id v.swap ∉ α.support := by rcases v with y | y <;> exact hv
    rw [stretch_rel_of_not_mem hu hv, stretch_rel_of_not_mem hu' hv']
    rcases u with x | x <;> rcases v with y | y <;> rfl

/-- Stretching is injective on partition diagrams because every part of `α` is nonempty. -/
theorem stretch_injective (α : SetComposition Y) :
    Function.Injective (stretch α) := by
  intro d₁ d₂ h
  refine ext_rel_iff.mpr fun u v ↦ ?_
  rcases u with i | i <;> rcases v with j | j <;>
    obtain ⟨x, hx⟩ := α.get_nonempty i <;> obtain ⟨y, hy⟩ := α.get_nonempty j
  · rw [← stretch_rel_inl_inl_of_mem (d := d₁) hx hy,
      ← stretch_rel_inl_inl_of_mem (d := d₂) hx hy, h]
  · rw [← stretch_rel_inl_inr_of_mem (d := d₁) hx hy,
      ← stretch_rel_inl_inr_of_mem (d := d₂) hx hy, h]
  · refine ⟨fun hrel ↦ ?_, fun hrel ↦ ?_⟩
    · have h' : (stretch α d₁).Rel (Sum.inl y) (Sum.inr x) :=
        (stretch_rel_inl_inr_of_mem (d := d₁) hy hx).mpr (d₁.rel_symm hrel)
      rw [h] at h'
      exact d₂.rel_symm ((stretch_rel_inl_inr_of_mem (d := d₂) hy hx).mp h')
    · have h' : (stretch α d₂).Rel (Sum.inl y) (Sum.inr x) :=
        (stretch_rel_inl_inr_of_mem (d := d₂) hy hx).mpr (d₂.rel_symm hrel)
      rw [← h] at h'
      exact d₁.rel_symm ((stretch_rel_inl_inr_of_mem (d := d₁) hy hx).mp h')
  · rw [← stretch_rel_inr_inr_of_mem (d := d₁) hx hy,
      ← stretch_rel_inr_inr_of_mem (d := d₂) hx hy, h]

private lemma stretch_dom_mem_iff {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {i : Fin α.length} {y : Y} (hy : y ∈ α.get i) :
    y ∈ (stretch α d).dom ↔ i ∈ d.dom := by
  constructor
  · rintro ⟨z, hz⟩
    by_cases hzS : z ∈ α.support
    · obtain ⟨j, hj⟩ := SetComposition.mem_support_iff.mp hzS
      exact ⟨j, (stretch_rel_inl_inr_of_mem hy hj).mp hz⟩
    · exact absurd hz (not_stretch_rel_of_mem_of_not_mem
        (SetComposition.mem_support_iff.mpr ⟨i, hy⟩) hzS)
  · rintro ⟨j, hj⟩
    obtain ⟨z, hz⟩ := α.get_nonempty j
    exact ⟨z, (stretch_rel_inl_inr_of_mem hy hz).mpr hj⟩

private lemma stretch_dom_of_not_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {y : Y} (hy : y ∉ α.support) :
    y ∈ (stretch α d).dom :=
  ⟨y, (stretch_rel_of_not_mem (u := Sum.inl y) (v := Sum.inr y) hy hy).mpr rfl⟩

private lemma stretch_codom_mem_iff {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {i : Fin α.length} {y : Y} (hy : y ∈ α.get i) :
    y ∈ (stretch α d).codom ↔ i ∈ d.codom := by
  have h := stretch_dom_mem_iff (d := star d) hy
  simpa only [stretch_star, dom_star] using h

private lemma stretch_codom_of_not_mem {α : SetComposition Y}
    {d : PartitionDiagram (Fin α.length)} {y : Y} (hy : y ∉ α.support) :
    y ∈ (stretch α d).codom :=
  ⟨y, (stretch_rel_of_not_mem (u := Sum.inl y) (v := Sum.inr y) hy hy).mpr rfl⟩

private noncomputable def stretchMidLabel (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) : Y → Quotient (d₁.coker ⊔ d₂.ker) ⊕ Y :=
  let _ := Classical.decPred (· ∈ α.support)
  fun y ↦ if hy : y ∈ α.support then
      Sum.inl (Quotient.mk (d₁.coker ⊔ d₂.ker) (stretchPartIdx hy))
    else Sum.inr y

private lemma stretchMidLabel_of_mem {α : SetComposition Y}
    (d₁ d₂ : PartitionDiagram (Fin α.length)) {i : Fin α.length} {y : Y} (hy : y ∈ α.get i) :
    stretchMidLabel α d₁ d₂ y = Sum.inl (Quotient.mk (d₁.coker ⊔ d₂.ker) i) := by
  classical
  have hyS : y ∈ α.support := SetComposition.mem_support_iff.mpr ⟨i, hy⟩
  simp only [stretchMidLabel, hyS, ↓reduceDIte, stretchPartIdx_eq_of_mem_get hy hyS]

private lemma stretchMidLabel_of_not_mem {α : SetComposition Y}
    (d₁ d₂ : PartitionDiagram (Fin α.length)) {y : Y} (hy : y ∉ α.support) :
    stretchMidLabel α d₁ d₂ y = Sum.inr y := by
  classical
  simp only [stretchMidLabel, hy, ↓reduceDIte]

private lemma stretch_mid_sup_le_ker (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) :
    (stretch α d₁).coker ⊔ (stretch α d₂).ker ≤ Setoid.ker (stretchMidLabel α d₁ d₂) := by
  refine sup_le ?_ ?_ <;> intro y₁ y₂ h
  · change stretchMidLabel α d₁ d₂ y₁ = stretchMidLabel α d₁ d₂ y₂
    by_cases h₁ : y₁ ∈ α.support <;> by_cases h₂ : y₂ ∈ α.support
    · obtain ⟨i₁, hi₁⟩ := SetComposition.mem_support_iff.mp h₁
      obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp h₂
      rw [stretchMidLabel_of_mem d₁ d₂ hi₁, stretchMidLabel_of_mem d₁ d₂ hi₂]
      have hrel : d₁.coker i₁ i₂ := (stretch_rel_inr_inr_of_mem hi₁ hi₂).mp h
      exact congrArg Sum.inl (Quotient.sound ((le_sup_left : d₁.coker ≤ d₁.coker ⊔ d₂.ker) hrel))
    · exact absurd h (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr y₁) (v := Sum.inr y₂) h₁ h₂)
    · exact absurd ((stretch α d₁).rel_symm h)
        (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr y₂) (v := Sum.inr y₁) h₂ h₁)
    · have heq : y₁ = y₂ :=
        (stretch_rel_of_not_mem (u := Sum.inr y₁) (v := Sum.inr y₂) h₁ h₂).mp h
      subst heq; rfl
  · change stretchMidLabel α d₁ d₂ y₁ = stretchMidLabel α d₁ d₂ y₂
    by_cases h₁ : y₁ ∈ α.support <;> by_cases h₂ : y₂ ∈ α.support
    · obtain ⟨i₁, hi₁⟩ := SetComposition.mem_support_iff.mp h₁
      obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp h₂
      rw [stretchMidLabel_of_mem d₁ d₂ hi₁, stretchMidLabel_of_mem d₁ d₂ hi₂]
      have hrel : d₂.ker i₁ i₂ := (stretch_rel_inl_inl_of_mem hi₁ hi₂).mp h
      exact congrArg Sum.inl (Quotient.sound ((le_sup_right : d₂.ker ≤ d₁.coker ⊔ d₂.ker) hrel))
    · exact absurd h (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₁) (v := Sum.inl y₂) h₁ h₂)
    · exact absurd ((stretch α d₂).rel_symm h)
        (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₂) (v := Sum.inl y₁) h₂ h₁)
    · have heq : y₁ = y₂ :=
        (stretch_rel_of_not_mem (u := Sum.inl y₁) (v := Sum.inl y₂) h₁ h₂).mp h
      subst heq; rfl

private lemma stretch_mid_sup_iff {α : SetComposition Y}
    {d₁ d₂ : PartitionDiagram (Fin α.length)} {i₁ i₂ : Fin α.length} {y₁ y₂ : Y}
    (h₁ : y₁ ∈ α.get i₁) (h₂ : y₂ ∈ α.get i₂) :
    ((stretch α d₁).coker ⊔ (stretch α d₂).ker) y₁ y₂ ↔ (d₁.coker ⊔ d₂.ker) i₁ i₂ := by
  constructor
  · intro h
    have hker := stretch_mid_sup_le_ker α d₁ d₂ h
    change stretchMidLabel α d₁ d₂ y₁ = stretchMidLabel α d₁ d₂ y₂ at hker
    rw [stretchMidLabel_of_mem d₁ d₂ h₁, stretchMidLabel_of_mem d₁ d₂ h₂] at hker
    exact Quotient.exact (Sum.inl.inj hker)
  · intro h
    let S : Setoid (Fin α.length) :=
      { r a b := ∀ u ∈ α.get a, ∀ v ∈ α.get b,
          ((stretch α d₁).coker ⊔ (stretch α d₂).ker) u v
        iseqv :=
          ⟨fun a u hu v hv ↦
            (le_sup_left : (stretch α d₁).coker ≤ (stretch α d₁).coker ⊔ (stretch α d₂).ker)
              ((stretch_rel_inr_inr_of_mem hu hv).mpr (d₁.rel_refl _)),
           fun hab u hu v hv ↦ ((stretch α d₁).coker ⊔ (stretch α d₂).ker).symm' (hab v hv u hu),
           fun hab hbc u hu w hw ↦ by
             obtain ⟨v, hv⟩ := α.get_nonempty _
             exact ((stretch α d₁).coker ⊔ (stretch α d₂).ker).trans'
               (hab u hu v hv) (hbc v hv w hw)⟩ }
    have hle : d₁.coker ⊔ d₂.ker ≤ S := by
      refine sup_le ?_ ?_ <;> intro a b hab u hu v hv
      · exact (le_sup_left : (stretch α d₁).coker ≤ (stretch α d₁).coker ⊔ (stretch α d₂).ker)
          ((stretch_rel_inr_inr_of_mem hu hv).mpr hab)
      · exact (le_sup_right : (stretch α d₂).ker ≤ (stretch α d₁).coker ⊔ (stretch α d₂).ker)
          ((stretch_rel_inl_inl_of_mem hu hv).mpr hab)
    exact hle h y₁ h₁ y₂ h₂

private lemma stretch_mid_sup_not_mem_left {α : SetComposition Y}
    {d₁ d₂ : PartitionDiagram (Fin α.length)} {y₁ y₂ : Y}
    (h₁ : y₁ ∉ α.support) (h : ((stretch α d₁).coker ⊔ (stretch α d₂).ker) y₁ y₂) :
    y₁ = y₂ := by
  have hker := stretch_mid_sup_le_ker α d₁ d₂ h
  change stretchMidLabel α d₁ d₂ y₁ = stretchMidLabel α d₁ d₂ y₂ at hker
  rw [stretchMidLabel_of_not_mem d₁ d₂ h₁] at hker
  by_cases h₂ : y₂ ∈ α.support
  · obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp h₂
    rw [stretchMidLabel_of_mem d₁ d₂ hi₂] at hker
    cases hker
  · rw [stretchMidLabel_of_not_mem d₁ d₂ h₂] at hker
    exact Sum.inr.inj hker

private lemma stretch_mul_inl_inl (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) (x₁ x₂ : Y) :
    (stretch α (d₁ * d₂)).Rel (Sum.inl x₁) (Sum.inl x₂) ↔
      (stretch α d₁ * stretch α d₂).Rel (Sum.inl x₁) (Sum.inl x₂) := by
  by_cases h₁ : x₁ ∈ α.support <;> by_cases h₂ : x₂ ∈ α.support
  · obtain ⟨i₁, hi₁⟩ := SetComposition.mem_support_iff.mp h₁
    obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp h₂
    rw [stretch_rel_inl_inl_of_mem hi₁ hi₂, mul_rel_inl_inl_iff, mul_rel_inl_inl_iff,
      ker_rel_iff, ker_rel_iff, stretch_rel_inl_inl_of_mem hi₁ hi₂]
    refine or_congr Iff.rfl ⟨fun ⟨j₁, j₂, h1, h2, hj⟩ ↦ ?_, fun ⟨y₁, y₂, h1, h2, hy⟩ ↦ ?_⟩
    · obtain ⟨y₁, hy₁⟩ := α.get_nonempty j₁
      obtain ⟨y₂, hy₂⟩ := α.get_nonempty j₂
      exact ⟨y₁, y₂, (stretch_rel_inl_inr_of_mem hi₁ hy₁).mpr h1,
        (stretch_rel_inl_inr_of_mem hi₂ hy₂).mpr h2, (stretch_mid_sup_iff hy₁ hy₂).mpr hj⟩
    · by_cases hy₁ : y₁ ∈ α.support <;> by_cases hy₂ : y₂ ∈ α.support
      · obtain ⟨j₁, hj₁⟩ := SetComposition.mem_support_iff.mp hy₁
        obtain ⟨j₂, hj₂⟩ := SetComposition.mem_support_iff.mp hy₂
        exact ⟨j₁, j₂, (stretch_rel_inl_inr_of_mem hi₁ hj₁).mp h1,
          (stretch_rel_inl_inr_of_mem hi₂ hj₂).mp h2, (stretch_mid_sup_iff hj₁ hj₂).mp hy⟩
      · exact absurd h2 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x₂) (v := Sum.inr y₂)
          h₂ hy₂)
      · exact absurd h1 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x₁) (v := Sum.inr y₁)
          h₁ hy₁)
      · exact absurd h1 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x₁) (v := Sum.inr y₁)
          h₁ hy₁)
  · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inl x₁) (v := Sum.inl x₂) h₁ h₂), fun h ↦ ?_⟩
    rw [mul_rel_inl_inl_iff, ker_rel_iff] at h
    rcases h with h | ⟨y₁, y₂, h1, h2, hy⟩
    · exact absurd h (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inl x₁) (v := Sum.inl x₂) h₁ h₂)
    · by_cases hy₂ : y₂ ∈ α.support
      · exact absurd ((stretch α d₁).rel_symm h2) (not_stretch_rel_of_mem_of_not_mem
          (u := Sum.inr y₂) (v := Sum.inl x₂) hy₂ h₂)
      · have heq := stretch_mid_sup_not_mem_left hy₂ (Setoid.symm' _ hy)
        subst heq
        exact absurd h1 (not_stretch_rel_of_mem_of_not_mem
          (u := Sum.inl x₁) (v := Sum.inr y₂) h₁ hy₂)
  · refine ⟨fun h ↦ absurd ((stretch α (d₁ * d₂)).rel_symm h)
        (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x₂) (v := Sum.inl x₁) h₂ h₁),
      fun h ↦ ?_⟩
    rw [mul_rel_inl_inl_iff, ker_rel_iff] at h
    rcases h with h | ⟨y₁, y₂, h1, h2, hy⟩
    · exact absurd ((stretch α d₁).rel_symm h) (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inl x₂) (v := Sum.inl x₁) h₂ h₁)
    · by_cases hy₁ : y₁ ∈ α.support
      · exact absurd ((stretch α d₁).rel_symm h1) (not_stretch_rel_of_mem_of_not_mem
          (u := Sum.inr y₁) (v := Sum.inl x₁) hy₁ h₁)
      · have heq := stretch_mid_sup_not_mem_left hy₁ hy
        subst heq
        exact absurd h2 (not_stretch_rel_of_mem_of_not_mem
          (u := Sum.inl x₂) (v := Sum.inr y₁) h₂ hy₁)
  · rw [stretch_rel_of_not_mem (u := Sum.inl x₁) (v := Sum.inl x₂) h₁ h₂, mul_rel_inl_inl_iff,
      ker_rel_iff, stretch_rel_of_not_mem (u := Sum.inl x₁) (v := Sum.inl x₂) h₁ h₂]
    refine ⟨fun heq ↦ Or.inl heq, fun h ↦ ?_⟩
    rcases h with h | ⟨y₁, y₂, h1, h2, hy⟩
    · exact h
    · have hy₁ : y₁ ∉ α.support := fun hS ↦
        not_stretch_rel_of_mem_of_not_mem (u := Sum.inr y₁) (v := Sum.inl x₁) hS h₁
          ((stretch α d₁).rel_symm h1)
      have hy₂ : y₂ ∉ α.support := fun hS ↦
        not_stretch_rel_of_mem_of_not_mem (u := Sum.inr y₂) (v := Sum.inl x₂) hS h₂
          ((stretch α d₁).rel_symm h2)
      have hx1y1 : x₁ = y₁ := (stretch_rel_of_not_mem (u := Sum.inl x₁) (v := Sum.inr y₁)
        h₁ hy₁).mp h1
      have hx2y2 : x₂ = y₂ := (stretch_rel_of_not_mem (u := Sum.inl x₂) (v := Sum.inr y₂)
        h₂ hy₂).mp h2
      exact hx1y1.trans ((stretch_mid_sup_not_mem_left hy₁ hy).trans hx2y2.symm)

private lemma stretch_mul_inl_inr (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) (x z : Y) :
    (stretch α (d₁ * d₂)).Rel (Sum.inl x) (Sum.inr z) ↔
      (stretch α d₁ * stretch α d₂).Rel (Sum.inl x) (Sum.inr z) := by
  by_cases hx : x ∈ α.support <;> by_cases hz : z ∈ α.support
  · obtain ⟨i, hi⟩ := SetComposition.mem_support_iff.mp hx
    obtain ⟨k, hk⟩ := SetComposition.mem_support_iff.mp hz
    rw [stretch_rel_inl_inr_of_mem hi hk, mul_rel_inl_inr_iff, mul_rel_inl_inr_iff]
    refine ⟨fun ⟨j₁, j₂, h1, h2, hj⟩ ↦ ?_, fun ⟨y₁, y₂, h1, h2, hy⟩ ↦ ?_⟩
    · obtain ⟨y₁, hy₁⟩ := α.get_nonempty j₁
      obtain ⟨y₂, hy₂⟩ := α.get_nonempty j₂
      exact ⟨y₁, y₂, (stretch_rel_inl_inr_of_mem hi hy₁).mpr h1,
        (stretch_rel_inl_inr_of_mem hy₂ hk).mpr h2, (stretch_mid_sup_iff hy₁ hy₂).mpr hj⟩
    · by_cases hy₁ : y₁ ∈ α.support <;> by_cases hy₂ : y₂ ∈ α.support
      · obtain ⟨j₁, hj₁⟩ := SetComposition.mem_support_iff.mp hy₁
        obtain ⟨j₂, hj₂⟩ := SetComposition.mem_support_iff.mp hy₂
        exact ⟨j₁, j₂, (stretch_rel_inl_inr_of_mem hi hj₁).mp h1,
          (stretch_rel_inl_inr_of_mem hj₂ hk).mp h2, (stretch_mid_sup_iff hj₁ hj₂).mp hy⟩
      · exact absurd ((stretch α d₂).rel_symm h2)
          (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z) (v := Sum.inl y₂) hz hy₂)
      · exact absurd h1 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x) (v := Sum.inr y₁)
          hx hy₁)
      · exact absurd h1 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x) (v := Sum.inr y₁)
          hx hy₁)
  · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inl x) (v := Sum.inr z) hx hz), fun h ↦ ?_⟩
    rw [mul_rel_inl_inr_iff] at h
    obtain ⟨y₁, y₂, h1, h2, hy⟩ := h
    by_cases hy₂ : y₂ ∈ α.support
    · exact absurd h2 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₂) (v := Sum.inr z)
        hy₂ hz)
    · have heq := stretch_mid_sup_not_mem_left hy₂ (Setoid.symm' _ hy)
      subst heq
      exact absurd h1 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x) (v := Sum.inr y₂)
        hx hy₂)
  · refine ⟨fun h ↦ absurd ((stretch α (d₁ * d₂)).rel_symm h)
        (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z) (v := Sum.inl x) hz hx), fun h ↦ ?_⟩
    rw [mul_rel_inl_inr_iff] at h
    obtain ⟨y₁, y₂, h1, h2, hy⟩ := h
    by_cases hy₁ : y₁ ∈ α.support
    · exact absurd ((stretch α d₁).rel_symm h1) (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inr y₁) (v := Sum.inl x) hy₁ hx)
    · have heq := stretch_mid_sup_not_mem_left hy₁ hy
      subst heq
      exact absurd ((stretch α d₂).rel_symm h2) (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inr z) (v := Sum.inl y₁) hz hy₁)
  · rw [stretch_rel_of_not_mem (u := Sum.inl x) (v := Sum.inr z) hx hz, mul_rel_inl_inr_iff]
    refine ⟨fun heq ↦ ?_, fun ⟨y₁, y₂, h1, h2, hy⟩ ↦ ?_⟩
    · subst heq
      exact ⟨x, x, (stretch_rel_of_not_mem (u := Sum.inl x) (v := Sum.inr x) hx hx).mpr rfl,
        (stretch_rel_of_not_mem (u := Sum.inl x) (v := Sum.inr x) hx hx).mpr rfl,
        ((stretch α d₁).coker ⊔ (stretch α d₂).ker).refl' x⟩
    · have hy₁ : y₁ ∉ α.support := fun hS ↦
        not_stretch_rel_of_mem_of_not_mem (u := Sum.inr y₁) (v := Sum.inl x) hS hx
          ((stretch α d₁).rel_symm h1)
      have hy₂ : y₂ ∉ α.support := fun hS ↦
        not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₂) (v := Sum.inr z) hS hz h2
      have hxy1 : x = y₁ := (stretch_rel_of_not_mem (u := Sum.inl x) (v := Sum.inr y₁)
        hx hy₁).mp h1
      have hy2z : y₂ = z := (stretch_rel_of_not_mem (u := Sum.inl y₂) (v := Sum.inr z)
        hy₂ hz).mp h2
      exact hxy1.trans ((stretch_mid_sup_not_mem_left hy₁ hy).trans hy2z)

private lemma stretch_mul_inr_inr (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) (z₁ z₂ : Y) :
    (stretch α (d₁ * d₂)).Rel (Sum.inr z₁) (Sum.inr z₂) ↔
      (stretch α d₁ * stretch α d₂).Rel (Sum.inr z₁) (Sum.inr z₂) := by
  by_cases h₁ : z₁ ∈ α.support <;> by_cases h₂ : z₂ ∈ α.support
  · obtain ⟨k₁, hk₁⟩ := SetComposition.mem_support_iff.mp h₁
    obtain ⟨k₂, hk₂⟩ := SetComposition.mem_support_iff.mp h₂
    rw [stretch_rel_inr_inr_of_mem hk₁ hk₂, mul_rel_inr_inr_iff, mul_rel_inr_inr_iff,
      coker_rel_iff, coker_rel_iff, stretch_rel_inr_inr_of_mem hk₁ hk₂]
    refine or_congr Iff.rfl ⟨fun ⟨j₁, j₂, h1, h2, hj⟩ ↦ ?_, fun ⟨y₁, y₂, h1, h2, hy⟩ ↦ ?_⟩
    · obtain ⟨y₁, hy₁⟩ := α.get_nonempty j₁
      obtain ⟨y₂, hy₂⟩ := α.get_nonempty j₂
      exact ⟨y₁, y₂, (stretch_rel_inl_inr_of_mem hy₁ hk₁).mpr h1,
        (stretch_rel_inl_inr_of_mem hy₂ hk₂).mpr h2, (stretch_mid_sup_iff hy₁ hy₂).mpr hj⟩
    · by_cases hy₁ : y₁ ∈ α.support <;> by_cases hy₂ : y₂ ∈ α.support
      · obtain ⟨j₁, hj₁⟩ := SetComposition.mem_support_iff.mp hy₁
        obtain ⟨j₂, hj₂⟩ := SetComposition.mem_support_iff.mp hy₂
        exact ⟨j₁, j₂, (stretch_rel_inl_inr_of_mem hj₁ hk₁).mp h1,
          (stretch_rel_inl_inr_of_mem hj₂ hk₂).mp h2, (stretch_mid_sup_iff hj₁ hj₂).mp hy⟩
      · exact absurd ((stretch α d₂).rel_symm h2)
          (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z₂) (v := Sum.inl y₂) h₂ hy₂)
      · exact absurd ((stretch α d₂).rel_symm h1)
          (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z₁) (v := Sum.inl y₁) h₁ hy₁)
      · exact absurd ((stretch α d₂).rel_symm h1)
          (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z₁) (v := Sum.inl y₁) h₁ hy₁)
  · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inr z₁) (v := Sum.inr z₂) h₁ h₂), fun h ↦ ?_⟩
    rw [mul_rel_inr_inr_iff, coker_rel_iff] at h
    rcases h with h | ⟨y₁, y₂, h1, h2, hy⟩
    · exact absurd h (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inr z₁) (v := Sum.inr z₂) h₁ h₂)
    · by_cases hy₂ : y₂ ∈ α.support
      · exact absurd h2 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₂) (v := Sum.inr z₂)
          hy₂ h₂)
      · have heq := stretch_mid_sup_not_mem_left hy₂ (Setoid.symm' _ hy)
        subst heq
        exact absurd ((stretch α d₂).rel_symm h1) (not_stretch_rel_of_mem_of_not_mem
          (u := Sum.inr z₁) (v := Sum.inl y₂) h₁ hy₂)
  · refine ⟨fun h ↦ absurd ((stretch α (d₁ * d₂)).rel_symm h)
        (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z₂) (v := Sum.inr z₁) h₂ h₁),
      fun h ↦ ?_⟩
    rw [mul_rel_inr_inr_iff, coker_rel_iff] at h
    rcases h with h | ⟨y₁, y₂, h1, h2, hy⟩
    · exact absurd ((stretch α d₂).rel_symm h) (not_stretch_rel_of_mem_of_not_mem
        (u := Sum.inr z₂) (v := Sum.inr z₁) h₂ h₁)
    · by_cases hy₁ : y₁ ∈ α.support
      · exact absurd h1 (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₁) (v := Sum.inr z₁)
          hy₁ h₁)
      · have heq := stretch_mid_sup_not_mem_left hy₁ hy
        subst heq
        exact absurd ((stretch α d₂).rel_symm h2) (not_stretch_rel_of_mem_of_not_mem
          (u := Sum.inr z₂) (v := Sum.inl y₁) h₂ hy₁)
  · rw [stretch_rel_of_not_mem (u := Sum.inr z₁) (v := Sum.inr z₂) h₁ h₂, mul_rel_inr_inr_iff,
      coker_rel_iff, stretch_rel_of_not_mem (u := Sum.inr z₁) (v := Sum.inr z₂) h₁ h₂]
    refine ⟨fun heq ↦ Or.inl heq, fun h ↦ ?_⟩
    rcases h with h | ⟨y₁, y₂, h1, h2, hy⟩
    · exact h
    · have hy₁ : y₁ ∉ α.support := fun hS ↦
        not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₁) (v := Sum.inr z₁) hS h₁ h1
      have hy₂ : y₂ ∉ α.support := fun hS ↦
        not_stretch_rel_of_mem_of_not_mem (u := Sum.inl y₂) (v := Sum.inr z₂) hS h₂ h2
      have hy1z1 : y₁ = z₁ := (stretch_rel_of_not_mem (u := Sum.inl y₁) (v := Sum.inr z₁)
        hy₁ h₁).mp h1
      have hy2z2 : y₂ = z₂ := (stretch_rel_of_not_mem (u := Sum.inl y₂) (v := Sum.inr z₂)
        hy₂ h₂).mp h2
      exact hy1z1.symm.trans ((stretch_mid_sup_not_mem_left hy₁ hy).trans hy2z2)

/-- Diagram stretching preserves diagram multiplication:
`stretch α (d₁ * d₂) = stretch α d₁ * stretch α d₂`. -/
@[simp] theorem stretch_mul (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) :
    stretch α (d₁ * d₂) = stretch α d₁ * stretch α d₂ := by
  refine ext_rel_three (stretch_mul_inl_inl α d₁ d₂)
    (stretch_mul_inl_inr α d₁ d₂) (stretch_mul_inr_inr α d₁ d₂)

/-- Diagram stretching preserves the floating-component count:
`floatingCount (stretch α d₁) (stretch α d₂) = floatingCount d₁ d₂`. -/
@[simp] theorem floatingCount_stretch (α : SetComposition Y)
    (d₁ d₂ : PartitionDiagram (Fin α.length)) :
    floatingCount (stretch α d₁) (stretch α d₂) = floatingCount d₁ d₂ := by
  rw [floatingCount_def, floatingCount_def,
    ← Nat.card_congr (middleFloatEquiv (stretch α d₁) (stretch α d₂)),
    ← Nat.card_congr (middleFloatEquiv d₁ d₂)]
  have hmem_flt : ∀ {i : Fin α.length} {y : Y}, y ∈ α.get i →
      (y ∈ middleFloatSet (stretch α d₁) (stretch α d₂) ↔ i ∈ middleFloatSet d₁ d₂) := by
    intro i y hy
    simp only [mem_middleFloatSet_iff]
    constructor
    · intro h j hij
      obtain ⟨z, hz⟩ := α.get_nonempty j
      obtain ⟨hcod, hdom⟩ := h z ((stretch_mid_sup_iff hy hz).mpr hij)
      exact ⟨fun hj ↦ hcod ((stretch_codom_mem_iff hz).mpr hj),
        fun hj ↦ hdom ((stretch_dom_mem_iff hz).mpr hj)⟩
    · intro h z hyz
      by_cases hz : z ∈ α.support
      · obtain ⟨j, hj⟩ := SetComposition.mem_support_iff.mp hz
        obtain ⟨hcod, hdom⟩ := h j ((stretch_mid_sup_iff hy hj).mp hyz)
        exact ⟨fun h' ↦ hcod ((stretch_codom_mem_iff hj).mp h'),
          fun h' ↦ hdom ((stretch_dom_mem_iff hj).mp h')⟩
      · have hyS : y ∈ α.support := SetComposition.mem_support_iff.mpr ⟨i, hy⟩
        have heq := stretch_mid_sup_not_mem_left hz (Setoid.symm' _ hyz)
        exact absurd (heq ▸ hyS) hz
  have hflt_sub : ∀ y ∈ middleFloatSet (stretch α d₁) (stretch α d₂), y ∈ α.support := by
    intro y hy
    by_contra hyS
    exact ((mem_middleFloatSet_iff.mp hy) y
      (((stretch α d₁).coker ⊔ (stretch α d₂).ker).refl' y)).1
      (stretch_codom_of_not_mem hyS)
  let Q₁ := Quotient (((stretch α d₁).coker ⊔ (stretch α d₂).ker).comap
    (Subtype.val : middleFloatSet (stretch α d₁) (stretch α d₂) → Y))
  let Q₂ := Quotient ((d₁.coker ⊔ d₂.ker).comap (Subtype.val : middleFloatSet d₁ d₂ → Fin α.length))
  let fwd : Q₁ → Q₂ := Quotient.lift (fun y ↦
    let hyS := hflt_sub y.1 y.2
    Quotient.mk _ ⟨stretchPartIdx hyS,
      (hmem_flt (mem_get_stretchPartIdx hyS)).mp y.2⟩) fun y₁ y₂ hy ↦ by
    have h1 := mem_get_stretchPartIdx (hflt_sub y₁.1 y₁.2)
    have h2 := mem_get_stretchPartIdx (hflt_sub y₂.1 y₂.2)
    exact Quotient.sound ((stretch_mid_sup_iff h1 h2).mp hy)
  let bwd : Q₂ → Q₁ := Quotient.lift (fun i ↦
    let y := Classical.choose (α.get_nonempty i.1)
    have hy : y ∈ α.get i.1 := Classical.choose_spec (α.get_nonempty i.1)
    Quotient.mk _ ⟨y, (hmem_flt hy).mpr i.2⟩) fun i₁ i₂ hi ↦ by
    have h1 := Classical.choose_spec (α.get_nonempty i₁.1)
    have h2 := Classical.choose_spec (α.get_nonempty i₂.1)
    exact Quotient.sound ((stretch_mid_sup_iff h1 h2).mpr hi)
  refine Nat.card_congr
    { toFun := fwd
      invFun := bwd
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ y =>
        dsimp only [fwd, bwd]
        set hyS := hflt_sub y.1 y.2
        set i := stretchPartIdx hyS
        have hi : y.1 ∈ α.get i := mem_get_stretchPartIdx hyS
        have hch : Classical.choose (α.get_nonempty i) ∈ α.get i :=
          Classical.choose_spec (α.get_nonempty i)
        exact Quotient.sound ((stretch_mid_sup_iff hch hi).mpr ((d₁.coker ⊔ d₂.ker).refl' i))
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ i =>
        dsimp only [fwd, bwd]
        set y := Classical.choose (α.get_nonempty i.1)
        have hy : y ∈ α.get i.1 := Classical.choose_spec (α.get_nonempty i.1)
        have hidx : stretchPartIdx (hflt_sub y ((hmem_flt hy).mpr i.2)) = i.1 :=
          stretchPartIdx_eq_of_mem_get hy _
        refine Quotient.sound ?_
        change (d₁.coker ⊔ d₂.ker) (stretchPartIdx (hflt_sub y ((hmem_flt hy).mpr i.2))) i.1
        rw [hidx] }

/-- Stretching the identity diagram `(1 : PartitionDiagram (Fin α.length))` yields `1` on `Y`
if and only if every part of `α` is a singleton. -/
theorem stretch_one_eq_one_iff (α : SetComposition Y) :
    stretch α (1 : PartitionDiagram (Fin α.length)) = 1 ↔ ∀ s ∈ α.parts, s.card = 1 := by
  constructor
  · intro h s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    refine Finset.card_eq_one.mpr ?_
    obtain ⟨y₀, hy₀⟩ := α.get_nonempty ⟨i, hi⟩
    refine ⟨y₀, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
    · have hrel : (stretch α (1 : PartitionDiagram (Fin α.length))).Rel
          (Sum.inl y) (Sum.inl y₀) :=
        (stretch_rel_inl_inl_of_mem (i₁ := ⟨i, hi⟩) (i₂ := ⟨i, hi⟩) hy hy₀).mpr
          ((1 : PartitionDiagram (Fin α.length)).rel_refl _)
      rw [h, one_rel_iff] at hrel
      exact Finset.mem_singleton.mpr hrel
    · rw [Finset.mem_singleton.mp hy]
      exact hy₀
  · intro hcard
    refine ext_rel_three ?_ ?_ ?_
    · intro x₁ x₂
      simp only [one_rel_iff, Sum.elim_inl, id_eq]
      by_cases h₁ : x₁ ∈ α.support <;> by_cases h₂ : x₂ ∈ α.support
      · obtain ⟨i₁, hi₁⟩ := SetComposition.mem_support_iff.mp h₁
        obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp h₂
        simp only [stretch_rel_inl_inl_of_mem hi₁ hi₂, one_rel_iff, Sum.elim_inl, id_eq]
        refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; exact α.eq_of_mem_get hi₁ hi₂⟩
        subst heq
        exact Finset.card_le_one.mp (hcard _ (α.get_mem i₁)).le x₁ hi₁ x₂ hi₂
      · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem
            (u := Sum.inl x₁) (v := Sum.inl x₂) h₁ h₂), fun heq ↦ ?_⟩
        subst heq
        exact absurd h₁ h₂
      · refine ⟨fun h ↦ absurd ((stretch α (1 : PartitionDiagram (Fin α.length))).rel_symm h)
            (not_stretch_rel_of_mem_of_not_mem (u := Sum.inl x₂) (v := Sum.inl x₁) h₂ h₁),
          fun heq ↦ ?_⟩
        subst heq
        exact absurd h₂ h₁
      · exact stretch_rel_of_not_mem (u := Sum.inl x₁) (v := Sum.inl x₂) h₁ h₂
    · intro x z
      simp only [one_rel_iff, Sum.elim_inl, Sum.elim_inr, id_eq]
      by_cases hx : x ∈ α.support <;> by_cases hz : z ∈ α.support
      · obtain ⟨i₁, hi₁⟩ := SetComposition.mem_support_iff.mp hx
        obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp hz
        simp only [stretch_rel_inl_inr_of_mem hi₁ hi₂, one_rel_iff, Sum.elim_inl, Sum.elim_inr,
          id_eq]
        refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; exact α.eq_of_mem_get hi₁ hi₂⟩
        subst heq
        exact Finset.card_le_one.mp (hcard _ (α.get_mem i₁)).le x hi₁ z hi₂
      · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem
            (u := Sum.inl x) (v := Sum.inr z) hx hz), fun heq ↦ ?_⟩
        subst heq
        exact absurd hx hz
      · refine ⟨fun h ↦ absurd ((stretch α (1 : PartitionDiagram (Fin α.length))).rel_symm h)
            (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z) (v := Sum.inl x) hz hx),
          fun heq ↦ ?_⟩
        subst heq
        exact absurd hz hx
      · exact stretch_rel_of_not_mem (u := Sum.inl x) (v := Sum.inr z) hx hz
    · intro z₁ z₂
      simp only [one_rel_iff, Sum.elim_inr, id_eq]
      by_cases h₁ : z₁ ∈ α.support <;> by_cases h₂ : z₂ ∈ α.support
      · obtain ⟨i₁, hi₁⟩ := SetComposition.mem_support_iff.mp h₁
        obtain ⟨i₂, hi₂⟩ := SetComposition.mem_support_iff.mp h₂
        simp only [stretch_rel_inr_inr_of_mem hi₁ hi₂, one_rel_iff, Sum.elim_inr, id_eq]
        refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; exact α.eq_of_mem_get hi₁ hi₂⟩
        subst heq
        exact Finset.card_le_one.mp (hcard _ (α.get_mem i₁)).le z₁ hi₁ z₂ hi₂
      · refine ⟨fun h ↦ absurd h (not_stretch_rel_of_mem_of_not_mem
            (u := Sum.inr z₁) (v := Sum.inr z₂) h₁ h₂), fun heq ↦ ?_⟩
        subst heq
        exact absurd h₁ h₂
      · refine ⟨fun h ↦ absurd ((stretch α (1 : PartitionDiagram (Fin α.length))).rel_symm h)
            (not_stretch_rel_of_mem_of_not_mem (u := Sum.inr z₂) (v := Sum.inr z₁) h₂ h₁),
          fun heq ↦ ?_⟩
        subst heq
        exact absurd h₂ h₁
      · exact stretch_rel_of_not_mem (u := Sum.inr z₁) (v := Sum.inr z₂) h₁ h₂

end StretchDiagrams

/-! ### 3. Stretched Identities -/

section StretchedIdentity

variable {Y : Type*}

/-- A partition diagram `d : PartitionDiagram Y` is a *stretched identity* if it equals
`stretch α (1 : PartitionDiagram (Fin α.length))` for some set composition `α` on `Y`. -/
def IsStretchedIdentity (d : PartitionDiagram Y) : Prop :=
  ∃ α : SetComposition Y, d = stretch α (1 : PartitionDiagram (Fin α.length))

/-- Definitional unfolding of `PaperLib.PartitionDiagram.IsStretchedIdentity`. -/
lemma isStretchedIdentity_def (d : PartitionDiagram Y) :
    IsStretchedIdentity d =
      ∃ α : SetComposition Y, d = stretch α (1 : PartitionDiagram (Fin α.length)) := by rfl

/-- Characterization of `PaperLib.PartitionDiagram.IsStretchedIdentity`. -/
@[grind =] theorem isStretchedIdentity_iff {d : PartitionDiagram Y} :
    IsStretchedIdentity d ↔
      ∃ α : SetComposition Y, d = stretch α (1 : PartitionDiagram (Fin α.length)) := Iff.rfl

/-- The identity diagram `1` is a stretched identity (via `SetComposition.empty Y`). -/
theorem isStretchedIdentity_one : IsStretchedIdentity (1 : PartitionDiagram Y) :=
  ⟨SetComposition.empty Y, ((stretch_one_eq_one_iff (SetComposition.empty Y)).mpr (by simp)).symm⟩

/-- Every stretched identity diagram is a projection in `PartitionDiagram Y`. -/
theorem isStretchedIdentity_isProjection {d : PartitionDiagram Y} (hd : IsStretchedIdentity d) :
    d ∈ RegularStarSemigroup.projections (PartitionDiagram Y) := by
  obtain ⟨α, rfl⟩ := hd
  refine RegularStarSemigroup.mem_projections_iff.mpr ⟨?_, ?_⟩
  · rw [← stretch_mul, one_mul]
  · rw [← stretch_star, star_one]

/-- Every stretched identity diagram is an idempotent element of `PartitionDiagram Y`. -/
theorem isStretchedIdentity_isIdempotentElem {d : PartitionDiagram Y}
    (hd : IsStretchedIdentity d) : IsIdempotentElem d :=
  (isStretchedIdentity_isProjection hd).isIdempotentElem

private lemma rel_iff_idx_eq_of_nodup_blocks [Fintype Y] {d : PartitionDiagram Y}
    {l : List (Finset (Y ⊕ Y))} (hl_nodup : l.Nodup) (hmem_l : ∀ b ∈ l, b ∈ blocks d)
    {n : ℕ} (hn : n = l.length) {i₁ i₂ : Fin n} {u₁ u₂ : Y ⊕ Y}
    (hu₁ : u₁ ∈ l[i₁.1]'(hn ▸ i₁.isLt)) (hu₂ : u₂ ∈ l[i₂.1]'(hn ▸ i₂.isLt)) :
    d.Rel u₁ u₂ ↔ i₁ = i₂ := by
  have hb₁ : l[i₁.1]'(hn ▸ i₁.isLt) ∈ blocks d := hmem_l _ (List.getElem_mem _)
  have hb₂ : l[i₂.1]'(hn ▸ i₂.isLt) ∈ blocks d := hmem_l _ (List.getElem_mem _)
  constructor
  · intro h
    have heq := eq_of_mem_blocks_of_mem hb₁ hb₂ hu₁
      ((rel_iff_of_mem_blocks hb₂ hu₂).mpr (d.rel_symm h))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).mp heq)
  · intro heq
    subst heq
    exact (rel_iff_of_mem_blocks hb₁ hu₁).mp hu₂

/-- Relational characterization of stretched identities on a finite type: `IsStretchedIdentity d`
iff every `y : Y` connects its upper and lower vertices `Sum.inl y` and `Sum.inr y`. -/
theorem isStretchedIdentity_iff_rel_inl_inr [Finite Y] {d : PartitionDiagram Y} :
    IsStretchedIdentity d ↔ ∀ y : Y, d.Rel (Sum.inl y) (Sum.inr y) := by
  let _ := Fintype.ofFinite Y
  constructor
  · rintro ⟨α, rfl⟩ y
    by_cases hy : y ∈ α.support
    · obtain ⟨i, hi⟩ := SetComposition.mem_support_iff.mp hy
      exact (stretch_rel_inl_inr_of_mem hi hi).mpr ((1 : PartitionDiagram _).rel_refl _)
    · exact (stretch_rel_of_not_mem (u := Sum.inl y) (v := Sum.inr y) hy hy).mpr rfl
  · intro hdiag
    let l : List (Finset (Y ⊕ Y)) := Quot.out (blocks d).1
    have hl_eq : (l : Multiset (Finset (Y ⊕ Y))) = (blocks d).1 := Quot.out_eq (blocks d).1
    have hl_nodup : l.Nodup := by
      rw [← Multiset.coe_nodup, hl_eq]
      exact (blocks d).nodup
    have hmem_l : ∀ b, b ∈ l ↔ b ∈ blocks d := fun b ↦ by
      rw [← Multiset.mem_coe, hl_eq]; rfl
    have htop_eq_bot : ∀ b ∈ blocks d, topNodes b = botNodes b := by
      intro b hb
      obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hb
      ext x
      rw [mem_topNodes_iff, mem_botNodes_iff, rel_iff_of_mem_blocks hb hu,
        rel_iff_of_mem_blocks hb hu]
      exact ⟨fun hx ↦ d.rel_trans hx (hdiag x),
        fun hx ↦ d.rel_trans hx (d.rel_symm (hdiag x))⟩
    let α : SetComposition Y :=
      { parts := l.map topNodes
        nonempty_mem := by
          intro s hs
          obtain ⟨b, hbl, rfl⟩ := List.mem_map.mp hs
          have hb : b ∈ blocks d := (hmem_l b).mp hbl
          obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hb
          rcases u with x | y
          · exact ⟨x, mem_topNodes_iff.mpr hu⟩
          · exact ⟨y, (htop_eq_bot b hb).symm ▸ mem_botNodes_iff.mpr hu⟩
        pairwise_disjoint := by
          rw [List.pairwise_map]
          exact hl_nodup.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hne ↦ by
            have hd₁ := (hmem_l b₁).mp hb₁
            have hd₂ := (hmem_l b₂).mp hb₂
            refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
            exact Finset.disjoint_left.mp (disjoint_of_mem_blocks hd₁ hd₂ hne)
              (mem_topNodes_iff.mp hx₁) (mem_topNodes_iff.mp hx₂) }
    have hlen : α.length = l.length := by simp [α, SetComposition.length]
    have hget : ∀ i : Fin α.length, α.get i = topNodes (l[i.1]'(hlen ▸ i.isLt)) := fun i ↦ by
      simp [α, SetComposition.get]
    have hy_idx : ∀ y : Y, ∃ i : Fin α.length, y ∈ α.get i := by
      intro y
      obtain ⟨b, hb, hyb⟩ := exists_block_mem d (Sum.inl y)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem_l b).mpr hb)
      refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
      rw [hget]
      exact mem_topNodes_iff.mpr hyb
    have hmem_inl : ∀ {y : Y} {i : Fin α.length},
        y ∈ α.get i → Sum.inl y ∈ l[i.1]'(hlen ▸ i.isLt) := fun hi ↦
      mem_topNodes_iff.mp (hget _ ▸ hi)
    have hmem_inr : ∀ {y : Y} {i : Fin α.length},
        y ∈ α.get i → Sum.inr y ∈ l[i.1]'(hlen ▸ i.isLt) := fun {y i} hi ↦
      mem_botNodes_iff.mp ((htop_eq_bot _ ((hmem_l _).mp (List.getElem_mem _))) ▸ (hget i ▸ hi))
    have hidx_rel : ∀ {i₁ i₂ : Fin α.length} {u₁ u₂ : Y ⊕ Y},
        u₁ ∈ l[i₁.1]'(hlen ▸ i₁.isLt) → u₂ ∈ l[i₂.1]'(hlen ▸ i₂.isLt) →
          (d.Rel u₁ u₂ ↔ i₁ = i₂) := fun hu₁ hu₂ ↦
      rel_iff_idx_eq_of_nodup_blocks hl_nodup (fun b hb ↦ (hmem_l b).mp hb) hlen hu₁ hu₂
    refine ⟨α, ext_rel_three ?_ ?_ ?_⟩
    · intro y₁ y₂
      obtain ⟨i₁, hi₁⟩ := hy_idx y₁
      obtain ⟨i₂, hi₂⟩ := hy_idx y₂
      rw [stretch_rel_inl_inl_of_mem hi₁ hi₂, one_rel_iff, Sum.elim_inl, Sum.elim_inl, id_eq]
      exact hidx_rel (hmem_inl hi₁) (hmem_inl hi₂)
    · intro y₁ y₂
      obtain ⟨i₁, hi₁⟩ := hy_idx y₁
      obtain ⟨i₂, hi₂⟩ := hy_idx y₂
      rw [stretch_rel_inl_inr_of_mem hi₁ hi₂, one_rel_iff, Sum.elim_inl, Sum.elim_inr, id_eq]
      exact hidx_rel (hmem_inl hi₁) (hmem_inr hi₂)
    · intro y₁ y₂
      obtain ⟨i₁, hi₁⟩ := hy_idx y₁
      obtain ⟨i₂, hi₂⟩ := hy_idx y₂
      rw [stretch_rel_inr_inr_of_mem hi₁ hi₂, one_rel_iff, Sum.elim_inr, Sum.elim_inr, id_eq]
      exact hidx_rel (hmem_inr hi₁) (hmem_inr hi₂)

/-- **Block characterization of stretched identities**: on a finite type `Y`, a partition diagram
`d` is a stretched identity iff every block of `d` has identical upper and lower node sets. -/
theorem isStretchedIdentity_iff_forall_blocks [Fintype Y] {d : PartitionDiagram Y} :
    IsStretchedIdentity d ↔ ∀ b ∈ blocks d, topNodes b = botNodes b := by
  rw [isStretchedIdentity_iff_rel_inl_inr]
  constructor
  · intro hdiag b hb
    obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hb
    ext x
    rw [mem_topNodes_iff, mem_botNodes_iff, rel_iff_of_mem_blocks hb hu,
      rel_iff_of_mem_blocks hb hu]
    exact ⟨fun hx ↦ d.rel_trans hx (hdiag x), fun hx ↦ d.rel_trans hx (d.rel_symm (hdiag x))⟩
  · intro hblocks y
    obtain ⟨b, hb, hy⟩ := exists_block_mem d (Sum.inl y)
    have hy_bot : Sum.inr y ∈ b := mem_botNodes_iff.mp ((hblocks b hb) ▸ mem_topNodes_iff.mpr hy)
    exact (rel_iff_of_mem_blocks hb hy).mp hy_bot

end StretchedIdentity

end PartitionDiagram

/-! ### 4. Algebraic Stretch Morphisms and Witnesses -/

namespace PartitionAlgebra

open PaperLib.PartitionDiagram

section StretchMorphisms

variable (R : Type*) [CommSemiring R] (ξ : R) {Y : Type*} [Finite Y]
variable (α : SetComposition Y)

/-- **Campbell's stretch morphism**: the canonical non-unital `R`-algebra embedding
`PartitionAlgebra R ξ (Fin α.length) →ₙₐ[R] PartitionAlgebra R ξ Y` extending
`of d ↦ of (stretch α d)`. It is unital iff every part of `α` has cardinality `1`
(`stretchNonUnitalAlgHom_one_eq_one_iff`). -/
noncomputable def stretchNonUnitalAlgHom :
    PartitionAlgebra R ξ (Fin α.length) →ₙₐ[R] PartitionAlgebra R ξ Y :=
  let L : PartitionAlgebra R ξ (Fin α.length) →ₗ[R] PartitionAlgebra R ξ Y :=
    (basis R ξ (Fin α.length)).constr R fun d ↦ of (stretch α d)
  { toFun := L
    map_zero' := map_zero L
    map_add' := map_add L
    map_smul' := map_smul L
    map_mul' := fun x y ↦ by
      have hL (d : PartitionDiagram (Fin α.length)) : L (of d) = of (stretch α d) := by
        rw [← basis_apply (R := R) (ξ := ξ) (X := Fin α.length)]
        exact (basis R ξ (Fin α.length)).constr_basis R (fun d ↦ of (stretch α d)) d
      obtain ⟨fx, rfl⟩ := (coeffLinearEquiv R ξ (Fin α.length)).symm.surjective x
      obtain ⟨fy, rfl⟩ := (coeffLinearEquiv R ξ (Fin α.length)).symm.surjective y
      induction fx using Finsupp.induction_linear with
      | zero =>
        rw [coeffLinearEquiv_symm_apply, ofCoeff_zero]
        simp only [zero_mul, map_zero]
      | add f₁ f₂ ih₁ ih₂ =>
        simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
        rw [ofCoeff_add, add_mul, map_add, map_add, add_mul, ih₁, ih₂]
      | single d₁ a =>
        induction fy using Finsupp.induction_linear with
        | zero =>
          simp only [map_zero, mul_zero]
        | add g₁ g₂ ih₁ ih₂ =>
          simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
          rw [ofCoeff_add, mul_add, map_add, map_add, mul_add, ih₁, ih₂]
        | single d₂ b =>
          simp only [coeffLinearEquiv_symm_apply, ofCoeff_single, map_smul,
            smul_mul_assoc, mul_smul_comm, hL, of_mul_of,
            floatingCount_stretch, stretch_mul] }

@[simp] theorem stretchNonUnitalAlgHom_of (d : PartitionDiagram (Fin α.length)) :
    stretchNonUnitalAlgHom R ξ α (of d) = of (stretch α d) := by
  change ((basis R ξ (Fin α.length)).constr R fun d ↦ of (stretch α d)) (of d) = _
  rw [← basis_apply (R := R) (ξ := ξ) (X := Fin α.length)]
  exact (basis R ξ (Fin α.length)).constr_basis R (fun d ↦ of (stretch α d)) d

/-- Diagram coefficients of the image `stretchNonUnitalAlgHom R ξ α x` under diagram
stretching. -/
theorem coeff_stretchNonUnitalAlgHom (x : PartitionAlgebra R ξ (Fin α.length)) :
    (stretchNonUnitalAlgHom R ξ α x).coeff =
      Finsupp.mapDomain (stretch α) x.coeff := by
  obtain ⟨c, rfl⟩ := (coeffLinearEquiv R ξ (Fin α.length)).symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [coeffLinearEquiv_symm_apply, ofCoeff_zero, map_zero, coeff_zero, coeff_zero,
      Finsupp.mapDomain_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
    rw [ofCoeff_add, map_add, coeff_add, ih₁, ih₂, Finsupp.mapDomain_add]
  | single d r =>
    simp [Finsupp.smul_single]

/-- Every stretch morphism `stretchNonUnitalAlgHom R ξ α` is injective. -/
theorem stretchNonUnitalAlgHom_injective :
    Function.Injective (stretchNonUnitalAlgHom R ξ α) := fun _ _ h ↦ by
  have hcoeff := congrArg coeff h
  rw [coeff_stretchNonUnitalAlgHom, coeff_stretchNonUnitalAlgHom] at hcoeff
  exact ext (Finsupp.mapDomain_injective (stretch_injective α) hcoeff)

/-- Every stretch morphism commutes with the diagram-reflection involution `star`. -/
@[simp] theorem stretchNonUnitalAlgHom_star (x : PartitionAlgebra R ξ (Fin α.length)) :
    stretchNonUnitalAlgHom R ξ α (star x) = star (stretchNonUnitalAlgHom R ξ α x) := by
  obtain ⟨c, rfl⟩ := (coeffLinearEquiv R ξ (Fin α.length)).symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [coeffLinearEquiv_symm_apply, ofCoeff_zero, star_zero, map_zero, star_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
    rw [ofCoeff_add, star_add, map_add, map_add, star_add, ih₁, ih₂]
  | single d r =>
    simp

/-- Image of the multiplicative identity `1` under `stretchNonUnitalAlgHom R ξ α`. -/
theorem stretchNonUnitalAlgHom_one :
    stretchNonUnitalAlgHom R ξ α 1 =
      of (stretch α (1 : PartitionDiagram (Fin α.length))) := by
  rw [one_def, stretchNonUnitalAlgHom_of]

/-- For nontrivial `R`, `stretchNonUnitalAlgHom R ξ α` preserves `1` iff every part of `α` has
cardinality `1`. -/
theorem stretchNonUnitalAlgHom_one_eq_one_iff [Nontrivial R] :
    stretchNonUnitalAlgHom R ξ α 1 = 1 ↔ ∀ s ∈ α.parts, s.card = 1 := by
  rw [stretchNonUnitalAlgHom_one, one_def]
  constructor
  · intro h
    have hcoeff := congrArg (fun z : PartitionAlgebra R ξ Y ↦
      z.coeff (stretch α (1 : PartitionDiagram (Fin α.length)))) h
    simp only [coeff_of, Finsupp.single_apply, ite_true] at hcoeff
    by_contra hne
    have heq : stretch α (1 : PartitionDiagram (Fin α.length)) = 1 := by
      by_contra hdiag
      simp [Ne.symm hdiag] at hcoeff
    exact hne ((stretch_one_eq_one_iff α).mp heq)
  · intro h
    rw [(stretch_one_eq_one_iff α).mpr h]

/-- The image `stretchNonUnitalAlgHom R ξ α 1` is always an idempotent projection in
`PartitionAlgebra R ξ Y`. -/
theorem stretchNonUnitalAlgHom_one_isIdempotentElem :
    IsIdempotentElem (stretchNonUnitalAlgHom R ξ α 1) := by
  change stretchNonUnitalAlgHom R ξ α 1 * stretchNonUnitalAlgHom R ξ α 1 =
    stretchNonUnitalAlgHom R ξ α 1
  rw [← map_mul, mul_one]

/-- When every part of `α` has cardinality `1`, `stretchNonUnitalAlgHom R ξ α` promotes to a
unital `R`-algebra homomorphism `PartitionAlgebra R ξ (Fin α.length) →ₐ[R] PartitionAlgebra R ξ Y`.
-/
noncomputable def stretchAlgHom (h : ∀ s ∈ α.parts, s.card = 1) :
    PartitionAlgebra R ξ (Fin α.length) →ₐ[R] PartitionAlgebra R ξ Y where
  toFun := stretchNonUnitalAlgHom R ξ α
  map_one' := by
    rw [stretchNonUnitalAlgHom_one, (stretch_one_eq_one_iff α).mpr h, one_def]
  map_mul' := map_mul (stretchNonUnitalAlgHom R ξ α)
  map_zero' := map_zero (stretchNonUnitalAlgHom R ξ α)
  map_add' := map_add (stretchNonUnitalAlgHom R ξ α)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      stretchNonUnitalAlgHom_one, (stretch_one_eq_one_iff α).mpr h, one_def]

theorem stretchAlgHom_apply (h : ∀ s ∈ α.parts, s.card = 1)
    (x : PartitionAlgebra R ξ (Fin α.length)) :
    stretchAlgHom R ξ α h x = stretchNonUnitalAlgHom R ξ α x := by rfl

@[simp] theorem stretchAlgHom_of (h : ∀ s ∈ α.parts, s.card = 1)
    (d : PartitionDiagram (Fin α.length)) :
    stretchAlgHom R ξ α h (of d) = of (stretch α d) :=
  stretchNonUnitalAlgHom_of R ξ α d

/-- Every unital stretch morphism `stretchAlgHom R ξ α h` is injective. -/
theorem stretchAlgHom_injective (h : ∀ s ∈ α.parts, s.card = 1) :
    Function.Injective (stretchAlgHom R ξ α h) :=
  stretchNonUnitalAlgHom_injective R ξ α

@[simp] theorem stretchAlgHom_star (h : ∀ s ∈ α.parts, s.card = 1)
    (x : PartitionAlgebra R ξ (Fin α.length)) :
    stretchAlgHom R ξ α h (star x) = star (stretchAlgHom R ξ α h x) :=
  stretchNonUnitalAlgHom_star R ξ α x

end StretchMorphisms

/-! ### 5. Nontrivial Non-Unital, Unital, and Stretched-Identity Witnesses on `Fin 3` -/

section StretchWitnesses

open Semigroup.PartitionDiagram

/-- Non-unital stretch embedding witness on `Fin 3`: choosing `α = [{0, 1}, {2}]` yields an
injective non-unital `ℤ`-algebra homomorphism `f : PartitionAlgebra ℤ 1 (Fin 2) →ₙₐ[ℤ]
PartitionAlgebra ℤ 1 (Fin 3)` such that `f 1 ≠ 1` and `IsIdempotentElem (f 1)`. -/
theorem exists_nonunital_stretch_witness_fin3 :
    ∃ (α : SetComposition (Fin 3))
      (f : PartitionAlgebra ℤ 1 (Fin α.length) →ₙₐ[ℤ] PartitionAlgebra ℤ 1 (Fin 3)),
      α.length = 2 ∧ Function.Injective f ∧ f 1 ≠ 1 ∧ IsIdempotentElem (f 1) := by
  let s₀ : Finset (Fin 3) := {0, 1}
  let s₁ : Finset (Fin 3) := {2}
  let α : SetComposition (Fin 3) :=
    { parts := [s₀, s₁]
      nonempty_mem := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨0, by simp [s₀]⟩
        · exact ⟨2, by simp [s₁]⟩
      pairwise_disjoint := by
        simp [s₀, s₁, Finset.disjoint_left] }
  refine ⟨α, stretchNonUnitalAlgHom ℤ 1 α, rfl, stretchNonUnitalAlgHom_injective ℤ 1 α, ?_,
    stretchNonUnitalAlgHom_one_isIdempotentElem ℤ 1 α⟩
  intro h1
  have hcard := (stretchNonUnitalAlgHom_one_eq_one_iff ℤ 1 α).mp h1 s₀ (by simp [α])
  have hc2 : s₀.card = 2 := by decide
  omega

/-- Unital singleton-part stretch embedding witness on `Fin 3`: choosing `α = [{0}, {2}]`
yields a unital injective `ℤ`-algebra homomorphism `f : PartitionAlgebra ℤ 1 (Fin 2) →ₐ[ℤ]
PartitionAlgebra ℤ 1 (Fin 3)` with `f 1 = 1`. -/
theorem exists_unital_stretch_witness_fin3 :
    ∃ (α : SetComposition (Fin 3))
      (f : PartitionAlgebra ℤ 1 (Fin α.length) →ₐ[ℤ] PartitionAlgebra ℤ 1 (Fin 3)),
      α.length = 2 ∧ Function.Injective f ∧ f 1 = 1 := by
  let s₀ : Finset (Fin 3) := {0}
  let s₁ : Finset (Fin 3) := {2}
  let α : SetComposition (Fin 3) :=
    { parts := [s₀, s₁]
      nonempty_mem := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨0, by simp [s₀]⟩
        · exact ⟨2, by simp [s₁]⟩
      pairwise_disjoint := by
        simp [s₀, s₁] }
  have hcard : ∀ s ∈ α.parts, s.card = 1 := by
    intro s hs
    simp only [α, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [s₀, s₁]
  exact ⟨α, stretchAlgHom ℤ 1 α hcard, rfl, stretchAlgHom_injective ℤ 1 α hcard, map_one _⟩

/-- Stretched-identity separation witness on `Fin 3`: there exists a non-identity stretched
identity `d₁` (`IsStretchedIdentity d₁ ∧ d₁ ≠ 1`), as well as a projection `d₀ = rankZero ⊤ ⊤`
that is not a stretched identity (`¬ IsStretchedIdentity d₀`). -/
theorem exists_stretchedIdentity_separation_fin3 :
    (∃ d : PartitionDiagram (Fin 3), IsStretchedIdentity d ∧ d ≠ 1) ∧
      (∃ d : PartitionDiagram (Fin 3),
        d ∈ RegularStarSemigroup.projections (PartitionDiagram (Fin 3)) ∧
          ¬ IsStretchedIdentity d) := by
  let s₀ : Finset (Fin 3) := {0, 1}
  let α : SetComposition (Fin 3) :=
    { parts := [s₀]
      nonempty_mem := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs
        exact ⟨0, by simp [s₀]⟩
      pairwise_disjoint := by simp }
  let d₁ : PartitionDiagram (Fin 3) := stretch α (1 : PartitionDiagram (Fin α.length))
  have hd₁_ne : d₁ ≠ 1 := by
    intro h
    have hcard := (stretch_one_eq_one_iff α).mp h s₀ (by simp [α])
    have hc2 : s₀.card = 2 := by decide
    omega
  let d₀ : PartitionDiagram (Fin 3) := rankZero ⊤ ⊤
  have hd₀_proj : d₀ ∈ RegularStarSemigroup.projections (PartitionDiagram (Fin 3)) := by
    refine RegularStarSemigroup.mem_projections_iff.mpr ⟨?_, ?_⟩
    · exact (isIdempotentElem_rankZero ⊤ ⊤).eq
    · refine ext_rel_three ?_ ?_ ?_ <;> intro x y
      · rw [star_rel_iff, Sum.swap_inl, Sum.swap_inl]
        have h1 : d₀.coker x y :=
          (Setoid.ext_iff.mp (rankZero_coker (X := Fin 3) ⊤ ⊤) x y).mpr trivial
        have h2 : d₀.ker x y :=
          (Setoid.ext_iff.mp (rankZero_ker (X := Fin 3) ⊤ ⊤) x y).mpr trivial
        exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · rw [star_rel_iff, Sum.swap_inl, Sum.swap_inr]
        exact ⟨fun h ↦ False.elim (rankZero_rel_inl_inr ⊤ ⊤ y x (d₀.rel_symm h)),
          fun h ↦ False.elim (rankZero_rel_inl_inr ⊤ ⊤ x y h)⟩
      · rw [star_rel_iff, Sum.swap_inr, Sum.swap_inr]
        have h1 : d₀.ker x y :=
          (Setoid.ext_iff.mp (rankZero_ker (X := Fin 3) ⊤ ⊤) x y).mpr trivial
        have h2 : d₀.coker x y :=
          (Setoid.ext_iff.mp (rankZero_coker (X := Fin 3) ⊤ ⊤) x y).mpr trivial
        exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  have hd₀_not : ¬ IsStretchedIdentity d₀ := by
    intro h
    have hrel := (isStretchedIdentity_iff_rel_inl_inr.mp h) 0
    exact rankZero_rel_inl_inr ⊤ ⊤ 0 0 hrel
  exact ⟨⟨d₁, ⟨α, rfl⟩, hd₁_ne⟩, ⟨d₀, hd₀_proj, hd₀_not⟩⟩

end StretchWitnesses

end PartitionAlgebra

end PaperLib
