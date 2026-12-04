/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.BackAndForth.PotentialIso

import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Encodable
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.Order

/-!
# Forth Families, Extension Families, and Potential Embeddings

This module develops the algebraic and order-theoretic calculus of one-sided forth families, back
families, two-sided back-and-forth extension families of finitely generated partial isomorphisms
(`FirstOrder.Language.FGEquiv`), canonical maximal families, and potential embeddings between
first-order structures across independent universes and arbitrary signatures (permitting empty
carriers and nullary relation symbols). It establishes closure under inversion, nonempty unions,
downward restriction, and compatible composition, proves the countably-generated Cantor embedding
upgrade and forward/backward preservation of existential and universal formulas, and constructs
explicit ordered witnesses separating mutual potential embeddability from potential isomorphism.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FirstOrder.Language.IsForthFamily`, `PaperLib.FirstOrder.Language.IsBackFamily`,
  `PaperLib.FirstOrder.Language.IsExtensionFamily`: predicates characterizing nonempty sets of
  finitely generated partial equivalences closed under forth extensions, back extensions, or both.
* `PaperLib.FirstOrder.Language.maxForthFamily`,
  `PaperLib.FirstOrder.Language.maxExtensionFamily`: the canonical maximal forth family and
  maximal extension family obtained by taking the union of all witnessing families.
* `PaperLib.FirstOrder.Language.PotentialEmbedding`: potential embeddability via forth families.
* `PaperLib.FirstOrder.Language.FGEquiv.downClosure`,
  `PaperLib.FirstOrder.Language.FGEquiv.compFamily`: downward restriction closure and compatible
  relational composition of families of finitely generated partial equivalences.
* `PaperLib.FirstOrder.Language.hasTopElementOrderSentence`: the `∃∀`-sentence asserting a
  greatest element in `Language.order`.

## Main results

* `PaperLib.FirstOrder.Language.potentialIso_iff_exists_isExtensionFamily`,
  `PaperLib.FirstOrder.Language.isBackFamily_iff_isForthFamily_image_symm`,
  `PaperLib.FirstOrder.Language.IsForthFamily.sUnion`,
  `PaperLib.FirstOrder.Language.IsExtensionFamily.sUnion`,
  `PaperLib.FirstOrder.Language.potentialEmbedding_iff_isForthFamily_maxForthFamily`: inversion
  duality, arbitrary nonempty union closure, maximal-family characterizations, and the bridge
  identifying `TauCeti.PotentialIso` with existence of an extension family.
* `PaperLib.FirstOrder.Language.IsForthFamily.downClosure`,
  `PaperLib.FirstOrder.Language.IsForthFamily.compFamily`,
  `PaperLib.FirstOrder.Language.IsExtensionFamily.compFamily`,
  `PaperLib.FirstOrder.Language.Embedding.potentialEmbedding`,
  `PaperLib.FirstOrder.Language.PotentialEmbedding.refl`,
  `PaperLib.FirstOrder.Language.PotentialEmbedding.trans`,
  `PaperLib.FirstOrder.Language.PotentialEmbedding.of_potentialIso`: closure under downward
  restriction and composition, preorder laws, and bridges from embeddings, extension pairs, and
  potential isomorphisms.
* `PaperLib.FirstOrder.Language.IsForthFamily.exists_le_embedding_of_cg`,
  `PaperLib.FirstOrder.Language.cg_potentialEmbedding_iff_nonempty_embedding`,
  `PaperLib.FirstOrder.Language.countable_potentialEmbedding_iff_nonempty_embedding`:
  countable-generation upgrade extending any member of a forth family to a global embedding.
* `PaperLib.FirstOrder.Language.PartialEquiv.realize_iff_of_isQF`,
  `PaperLib.FirstOrder.Language.IsForthFamily.realize_of_isExistential`,
  `PaperLib.FirstOrder.Language.IsForthFamily.realize_of_isUniversal`,
  `PaperLib.FirstOrder.Language.PotentialEmbedding.realize_sentence_of_isExistential`,
  `PaperLib.FirstOrder.Language.PotentialEmbedding.realize_sentence_of_isUniversal`: syntactic
  preservation of quantifier-free, existential, and universal formulas and sentences.
* `PaperLib.FirstOrder.Language.potentialEmbedding_rat_withTopRat`,
  `PaperLib.FirstOrder.Language.potentialEmbedding_withTopRat_rat`,
  `PaperLib.FirstOrder.Language.not_elementarilyEquivalent_rat_withTopRat`,
  `PaperLib.FirstOrder.Language.not_potentialIso_rat_withTopRat`,
  `PaperLib.FirstOrder.Language.not_potentialEmbedding_rat_int`: explicit ordered counterexamples
  and nontrivial witnesses over `Language.order` separating mutual potential embeddability from
  potential isomorphism.

## References

* [W. Hodges, *Model Theory*][hodges_1993_model_theory] (1993), Cambridge University Press,
  Chapter 3, ISBN 978-0-521-30442-9, doi:10.1017/CBO9780511551574.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press,
  Chapter 3, ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, Chapter 2, doi:10.1017/CBO9781139015417.

## Tags

model theory, back-and-forth, forth family, extension family, potential embedding
-/

public section

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

open Structure Substructure

universe u v w w' w''

section Definitions

variable (L : Language.{u, v}) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- A set `S` of finitely generated partial equivalences from `M` to `N` is a *forth family* if `S`
is nonempty and every member extends within `S` to cover any given element of `M`. -/
def IsForthFamily (S : Set (L.FGEquiv M N)) : Prop :=
  S.Nonempty ∧ ∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g

/-- Definitional unfolding of `IsForthFamily`. -/
theorem isForthFamily_def {S : Set (L.FGEquiv M N)} :
    IsForthFamily L S = (S.Nonempty ∧ ∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g) := by
  rfl

/-- Unfolding characterization of `PaperLib.FirstOrder.Language.IsForthFamily`. -/
@[grind =]
theorem isForthFamily_iff {S : Set (L.FGEquiv M N)} :
    IsForthFamily L S ↔ S.Nonempty ∧ ∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g := by
  rfl

variable {L} in
/-- Every forth family is nonempty. -/
theorem IsForthFamily.nonempty {S : Set (L.FGEquiv M N)}
    (hS : IsForthFamily L S) : S.Nonempty :=
  hS.1

variable {L} in
/-- Every member of a forth family extends within the family to cover any element of `M`. -/
theorem IsForthFamily.exists_mem_dom {S : Set (L.FGEquiv M N)}
    (hS : IsForthFamily L S) {f : L.FGEquiv M N} (hf : f ∈ S) (m : M) :
    ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g :=
  hS.2 f hf m

/-- A set `S` of finitely generated partial equivalences from `M` to `N` is a *back family* if `S`
is nonempty and every member extends within `S` to cover any given element of `N` in its
codomain. -/
def IsBackFamily (S : Set (L.FGEquiv M N)) : Prop :=
  S.Nonempty ∧ ∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g

/-- Definitional unfolding of `IsBackFamily`. -/
theorem isBackFamily_def {S : Set (L.FGEquiv M N)} :
    IsBackFamily L S = (S.Nonempty ∧ ∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g) := by
  rfl

/-- Unfolding characterization of `PaperLib.FirstOrder.Language.IsBackFamily`. -/
@[grind =]
theorem isBackFamily_iff {S : Set (L.FGEquiv M N)} :
    IsBackFamily L S ↔ S.Nonempty ∧ ∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g := by
  rfl

variable {L} in
/-- Every back family is nonempty. -/
theorem IsBackFamily.nonempty {S : Set (L.FGEquiv M N)}
    (hS : IsBackFamily L S) : S.Nonempty :=
  hS.1

variable {L} in
/-- Every member of a back family extends within the family to cover any element of `N` in its
codomain. -/
theorem IsBackFamily.exists_mem_cod {S : Set (L.FGEquiv M N)}
    (hS : IsBackFamily L S) {f : L.FGEquiv M N} (hf : f ∈ S) (n : N) :
    ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g :=
  hS.2 f hf n

/-- A set `S` of finitely generated partial equivalences from `M` to `N` is a *back-and-forth
extension family* if `S` is nonempty and satisfies both the forth and back extension clauses. -/
def IsExtensionFamily (S : Set (L.FGEquiv M N)) : Prop :=
  S.Nonempty ∧
    (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g) ∧
    (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g)

/-- Definitional unfolding of `IsExtensionFamily`. -/
theorem isExtensionFamily_def {S : Set (L.FGEquiv M N)} :
    IsExtensionFamily L S =
      (S.Nonempty ∧
        (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g) ∧
        (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g)) := by
  rfl

/-- Unfolding characterization of `PaperLib.FirstOrder.Language.IsExtensionFamily`. -/
@[grind =]
theorem isExtensionFamily_iff {S : Set (L.FGEquiv M N)} :
    IsExtensionFamily L S ↔
      S.Nonempty ∧
        (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g) ∧
        (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g) := by
  rfl

variable {L} in
/-- A set of finitely generated partial equivalences is an extension family if and only if it is
simultaneously a forth family and a back family. -/
theorem isExtensionFamily_iff_isForthFamily_and_isBackFamily {S : Set (L.FGEquiv M N)} :
    IsExtensionFamily L S ↔ IsForthFamily L S ∧ IsBackFamily L S :=
  ⟨fun ⟨hne, hf, hb⟩ ↦ ⟨⟨hne, hf⟩, ⟨hne, hb⟩⟩, fun ⟨⟨hne, hf⟩, ⟨_, hb⟩⟩ ↦ ⟨hne, hf, hb⟩⟩

variable {L} in
/-- Every extension family is a forth family. -/
theorem IsExtensionFamily.isForthFamily {S : Set (L.FGEquiv M N)} (h : IsExtensionFamily L S) :
    IsForthFamily L S :=
  (isExtensionFamily_iff_isForthFamily_and_isBackFamily.mp h).1

variable {L} in
/-- Every extension family is a back family. -/
theorem IsExtensionFamily.isBackFamily {S : Set (L.FGEquiv M N)} (h : IsExtensionFamily L S) :
    IsBackFamily L S :=
  (isExtensionFamily_iff_isForthFamily_and_isBackFamily.mp h).2

variable {L} in
/-- Every extension family is nonempty. -/
theorem IsExtensionFamily.nonempty {S : Set (L.FGEquiv M N)} (hS : IsExtensionFamily L S) :
    S.Nonempty :=
  hS.isForthFamily.nonempty

variable {L} in
/-- Every member of an extension family extends within the family to cover any element of `M`. -/
theorem IsExtensionFamily.exists_mem_dom {S : Set (L.FGEquiv M N)} (hS : IsExtensionFamily L S)
    {f : L.FGEquiv M N} (hf : f ∈ S) (m : M) :
    ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g :=
  hS.isForthFamily.exists_mem_dom hf m

variable {L} in
/-- Every member of an extension family extends within the family to cover any element of `N` in
its codomain. -/
theorem IsExtensionFamily.exists_mem_cod {S : Set (L.FGEquiv M N)} (hS : IsExtensionFamily L S)
    {f : L.FGEquiv M N} (hf : f ∈ S) (n : N) :
    ∃ g ∈ S, n ∈ g.1.cod ∧ f ≤ g :=
  hS.isBackFamily.exists_mem_cod hf n

variable (M N) in
/-- The *maximal forth family* from `M` to `N` is the union of all forth families of finitely
generated partial equivalences from `M` to `N`. -/
def maxForthFamily : Set (L.FGEquiv M N) :=
  ⋃₀ {S | IsForthFamily L S}

variable (M N) in
/-- Definitional unfolding of `maxForthFamily`. -/
theorem maxForthFamily_def : maxForthFamily L M N = ⋃₀ {S | IsForthFamily L S} := by
  rfl

/-- Membership in `maxForthFamily` means membership in some forth family. -/
@[grind =]
theorem mem_maxForthFamily_iff {f : L.FGEquiv M N} :
    f ∈ maxForthFamily L M N ↔ ∃ S : Set (L.FGEquiv M N), IsForthFamily L S ∧ f ∈ S :=
  Set.mem_sUnion

variable (M N) in
/-- The *maximal extension family* from `M` to `N` is the union of all back-and-forth extension
families of finitely generated partial equivalences from `M` to `N`. -/
def maxExtensionFamily : Set (L.FGEquiv M N) :=
  ⋃₀ {S | IsExtensionFamily L S}

variable (M N) in
/-- Definitional unfolding of `maxExtensionFamily`. -/
theorem maxExtensionFamily_def :
    maxExtensionFamily L M N = ⋃₀ {S | IsExtensionFamily L S} := by
  rfl

/-- Membership in `maxExtensionFamily` means membership in some back-and-forth extension
family. -/
@[grind =]
theorem mem_maxExtensionFamily_iff {f : L.FGEquiv M N} :
    f ∈ maxExtensionFamily L M N ↔
      ∃ S : Set (L.FGEquiv M N), IsExtensionFamily L S ∧ f ∈ S :=
  Set.mem_sUnion

variable (M N) in
/-- A structure `M` *potentially embeds* into `N` if there exists a forth family of finitely
generated partial equivalences from `M` to `N`. -/
def PotentialEmbedding : Prop :=
  ∃ S : Set (L.FGEquiv M N), IsForthFamily L S

variable (M N) in
/-- Definitional unfolding of `PotentialEmbedding`. -/
theorem potentialEmbedding_def :
    PotentialEmbedding L M N = ∃ S : Set (L.FGEquiv M N), IsForthFamily L S := by
  rfl

/-- Unfolding characterization of `PaperLib.FirstOrder.Language.PotentialEmbedding`. -/
@[grind =]
theorem potentialEmbedding_iff :
    PotentialEmbedding L M N ↔ ∃ S : Set (L.FGEquiv M N), IsForthFamily L S := by
  rfl

variable {L} in
/-- Two structures are potentially isomorphic (`TauCeti.PotentialIso`) if and only if there exists
a back-and-forth extension family of finitely generated partial equivalences between them. -/
theorem potentialIso_iff_exists_isExtensionFamily :
    TauCeti.PotentialIso (L := L) M N ↔ ∃ S : Set (L.FGEquiv M N), IsExtensionFamily L S :=
  TauCeti.potentialIso_def

end Definitions

section Closures

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Inversion on finitely generated partial equivalences preserves and reflects the extension
order. -/
@[scoped simp, scoped grind =]
theorem FGEquiv.symm_le_symm_iff {f g : L.FGEquiv M N} :
    f.symm ≤ g.symm ↔ f ≤ g :=
  ⟨fun h ↦ by
      have h' : f.1.symm.symm ≤ g.1.symm.symm := PartialEquiv.monotone_symm h
      rwa [PartialEquiv.symm_symm, PartialEquiv.symm_symm] at h',
    fun h ↦ PartialEquiv.monotone_symm h⟩

/-- Inversion `f ↦ f.symm` as an order isomorphism `L.FGEquiv M N ≃o L.FGEquiv N M`. -/
def FGEquiv.symmOrderIso : L.FGEquiv M N ≃o L.FGEquiv N M where
  toFun := _root_.FirstOrder.Language.FGEquiv.symm
  invFun := _root_.FirstOrder.Language.FGEquiv.symm
  left_inv := _root_.FirstOrder.Language.FGEquiv.symm_symm
  right_inv := _root_.FirstOrder.Language.FGEquiv.symm_symm
  map_rel_iff' := FGEquiv.symm_le_symm_iff

/-- Applying `FGEquiv.symmOrderIso` sends `f` to `f.symm`. -/
@[simp, grind =]
theorem FGEquiv.symmOrderIso_apply (f : L.FGEquiv M N) :
    (FGEquiv.symmOrderIso : L.FGEquiv M N ≃o L.FGEquiv N M) f = f.symm := by
  rfl

/-- Applying the inverse of `FGEquiv.symmOrderIso` sends `g` to `g.symm`. -/
@[simp, grind =]
theorem FGEquiv.symmOrderIso_symm_apply (g : L.FGEquiv N M) :
    (FGEquiv.symmOrderIso : L.FGEquiv M N ≃o L.FGEquiv N M).symm g = g.symm := by
  rfl

private lemma image_symm_image_symm (S : Set (L.FGEquiv M N)) :
    _root_.FirstOrder.Language.FGEquiv.symm ''
      (_root_.FirstOrder.Language.FGEquiv.symm '' S) = S := by
  simp only [Set.image_image, _root_.FirstOrder.Language.FGEquiv.symm_symm]
  exact Set.image_id' S

/-- Inverting every member of a forth family produces a back family in the opposite direction. -/
theorem IsForthFamily.image_symm {S : Set (L.FGEquiv M N)} (hS : IsForthFamily L S) :
    IsBackFamily L (_root_.FirstOrder.Language.FGEquiv.symm '' S) := by
  obtain ⟨f₀, hf₀⟩ := hS.nonempty
  refine ⟨⟨f₀.symm, f₀, hf₀, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ m
  obtain ⟨g, hg, hm, hfg⟩ := hS.exists_mem_dom hf m
  exact ⟨g.symm, ⟨g, hg, rfl⟩, hm, PartialEquiv.monotone_symm hfg⟩

/-- Inverting every member of a back family produces a forth family in the opposite direction. -/
theorem IsBackFamily.image_symm {S : Set (L.FGEquiv M N)} (hS : IsBackFamily L S) :
    IsForthFamily L (_root_.FirstOrder.Language.FGEquiv.symm '' S) := by
  obtain ⟨f₀, hf₀⟩ := hS.nonempty
  refine ⟨⟨f₀.symm, f₀, hf₀, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ n
  obtain ⟨g, hg, hn, hfg⟩ := hS.exists_mem_cod hf n
  exact ⟨g.symm, ⟨g, hg, rfl⟩, hn, PartialEquiv.monotone_symm hfg⟩

/-- A set of finitely generated partial equivalences is a back family if and only if its elementwise
inverse image under `FGEquiv.symm` is a forth family. -/
theorem isBackFamily_iff_isForthFamily_image_symm {S : Set (L.FGEquiv M N)} :
    IsBackFamily L S ↔
      IsForthFamily L (_root_.FirstOrder.Language.FGEquiv.symm '' S) := by
  refine ⟨IsBackFamily.image_symm, fun h ↦ ?_⟩
  have hb := h.image_symm
  rwa [image_symm_image_symm] at hb

/-- Inverting every member of an extension family produces an extension family in the opposite
direction. -/
theorem IsExtensionFamily.image_symm {S : Set (L.FGEquiv M N)} (hS : IsExtensionFamily L S) :
    IsExtensionFamily L (_root_.FirstOrder.Language.FGEquiv.symm '' S) :=
  isExtensionFamily_iff_isForthFamily_and_isBackFamily.mpr
    ⟨hS.isBackFamily.image_symm, hS.isForthFamily.image_symm⟩

/-- Elementwise inversion preserves and reflects back-and-forth extension families. -/
theorem isExtensionFamily_image_symm_iff {S : Set (L.FGEquiv M N)} :
    IsExtensionFamily L (_root_.FirstOrder.Language.FGEquiv.symm '' S) ↔
      IsExtensionFamily L S := by
  refine ⟨fun h ↦ ?_, IsExtensionFamily.image_symm⟩
  have h' := h.image_symm
  rwa [image_symm_image_symm] at h'

/-- The union of a nonempty indexed collection of forth families is a forth family. -/
theorem IsForthFamily.iUnion {ι : Sort*} [Nonempty ι] {S : ι → Set (L.FGEquiv M N)}
    (hS : ∀ i, IsForthFamily L (S i)) : IsForthFamily L (⋃ i, S i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨f₀, hf₀⟩ := (hS i₀).nonempty
  refine ⟨⟨f₀, Set.mem_iUnion.mpr ⟨i₀, hf₀⟩⟩, ?_⟩
  intro f hf m
  obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
  obtain ⟨g, hgi, hm, hfg⟩ := (hS i).exists_mem_dom hfi m
  exact ⟨g, Set.mem_iUnion.mpr ⟨i, hgi⟩, hm, hfg⟩

/-- The union of a nonempty indexed collection of back families is a back family. -/
theorem IsBackFamily.iUnion {ι : Sort*} [Nonempty ι] {S : ι → Set (L.FGEquiv M N)}
    (hS : ∀ i, IsBackFamily L (S i)) : IsBackFamily L (⋃ i, S i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨f₀, hf₀⟩ := (hS i₀).nonempty
  refine ⟨⟨f₀, Set.mem_iUnion.mpr ⟨i₀, hf₀⟩⟩, ?_⟩
  intro f hf n
  obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
  obtain ⟨g, hgi, hn, hfg⟩ := (hS i).exists_mem_cod hfi n
  exact ⟨g, Set.mem_iUnion.mpr ⟨i, hgi⟩, hn, hfg⟩

/-- The union of a nonempty indexed collection of extension families is an extension family. -/
theorem IsExtensionFamily.iUnion {ι : Sort*} [Nonempty ι] {S : ι → Set (L.FGEquiv M N)}
    (hS : ∀ i, IsExtensionFamily L (S i)) : IsExtensionFamily L (⋃ i, S i) :=
  isExtensionFamily_iff_isForthFamily_and_isBackFamily.mpr
    ⟨IsForthFamily.iUnion fun i ↦ (hS i).isForthFamily,
      IsBackFamily.iUnion fun i ↦ (hS i).isBackFamily⟩

/-- The union of a nonempty set of forth families is a forth family. -/
theorem IsForthFamily.sUnion {𝒜 : Set (Set (L.FGEquiv M N))} (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ S ∈ 𝒜, IsForthFamily L S) : IsForthFamily L (⋃₀ 𝒜) := by
  have : Nonempty 𝒜 := hne.to_subtype
  rw [Set.sUnion_eq_iUnion]
  exact IsForthFamily.iUnion fun S ↦ h𝒜 S.1 S.2

/-- The union of a nonempty set of back families is a back family. -/
theorem IsBackFamily.sUnion {𝒜 : Set (Set (L.FGEquiv M N))} (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ S ∈ 𝒜, IsBackFamily L S) : IsBackFamily L (⋃₀ 𝒜) := by
  have : Nonempty 𝒜 := hne.to_subtype
  rw [Set.sUnion_eq_iUnion]
  exact IsBackFamily.iUnion fun S ↦ h𝒜 S.1 S.2

/-- The union of a nonempty set of extension families is an extension family. -/
theorem IsExtensionFamily.sUnion {𝒜 : Set (Set (L.FGEquiv M N))} (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ S ∈ 𝒜, IsExtensionFamily L S) : IsExtensionFamily L (⋃₀ 𝒜) := by
  have : Nonempty 𝒜 := hne.to_subtype
  rw [Set.sUnion_eq_iUnion]
  exact IsExtensionFamily.iUnion fun S ↦ h𝒜 S.1 S.2

/-- Every forth family is contained in the maximal forth family. -/
theorem subset_maxForthFamily {S : Set (L.FGEquiv M N)} (hS : IsForthFamily L S) :
    S ⊆ maxForthFamily L M N :=
  Set.subset_sUnion_of_mem hS

/-- Every extension family is contained in the maximal extension family. -/
theorem subset_maxExtensionFamily {S : Set (L.FGEquiv M N)} (hS : IsExtensionFamily L S) :
    S ⊆ maxExtensionFamily L M N :=
  Set.subset_sUnion_of_mem hS

/-- `M` potentially embeds into `N` if and only if `maxForthFamily L M N` is a forth family. -/
theorem potentialEmbedding_iff_isForthFamily_maxForthFamily :
    PotentialEmbedding L M N ↔ IsForthFamily L (maxForthFamily L M N) :=
  ⟨fun ⟨S, hS⟩ ↦ IsForthFamily.sUnion ⟨S, hS⟩ fun _ hT ↦ hT,
    fun hmax ↦ ⟨maxForthFamily L M N, hmax⟩⟩

/-- `M` and `N` are potentially isomorphic if and only if `maxExtensionFamily L M N` is an
extension family. -/
theorem potentialIso_iff_isExtensionFamily_maxExtensionFamily :
    TauCeti.PotentialIso (L := L) M N ↔ IsExtensionFamily L (maxExtensionFamily L M N) := by
  rw [potentialIso_iff_exists_isExtensionFamily]
  exact ⟨fun ⟨S, hS⟩ ↦ IsExtensionFamily.sUnion ⟨S, hS⟩ fun _ hT ↦ hT,
    fun hmax ↦ ⟨maxExtensionFamily L M N, hmax⟩⟩

/-- The downward closure `S^{\downarrow}` of a set `S` of finitely generated partial equivalences,
consisting of all finitely generated restrictions of members of `S`. -/
def FGEquiv.downClosure (S : Set (L.FGEquiv M N)) : Set (L.FGEquiv M N) :=
  {f | ∃ g ∈ S, f ≤ g}

/-- Definitional unfolding of `FGEquiv.downClosure`. -/
theorem FGEquiv.downClosure_def (S : Set (L.FGEquiv M N)) :
    FGEquiv.downClosure S = {f | ∃ g ∈ S, f ≤ g} := by
  rfl

/-- Membership in `FGEquiv.downClosure S` means lying below some member of `S`. -/
@[grind =]
theorem FGEquiv.mem_downClosure_iff {S : Set (L.FGEquiv M N)} {f : L.FGEquiv M N} :
    f ∈ FGEquiv.downClosure S ↔ ∃ g ∈ S, f ≤ g := by
  rfl

/-- Every set of finitely generated partial equivalences is contained in its downward closure. -/
theorem FGEquiv.subset_downClosure (S : Set (L.FGEquiv M N)) :
    S ⊆ FGEquiv.downClosure S :=
  fun f hf ↦ ⟨f, hf, le_rfl⟩

/-- Downward closure is monotone with respect to set inclusion. -/
@[gcongr]
theorem FGEquiv.downClosure_mono {S T : Set (L.FGEquiv M N)} (hST : S ⊆ T) :
    FGEquiv.downClosure S ⊆ FGEquiv.downClosure T :=
  fun _ ⟨g, hg, hfg⟩ ↦ ⟨g, hST hg, hfg⟩

/-- Taking the downward closure twice is idempotent. -/
@[simp]
theorem FGEquiv.downClosure_downClosure (S : Set (L.FGEquiv M N)) :
    FGEquiv.downClosure (FGEquiv.downClosure S) = FGEquiv.downClosure S := by
  ext f
  simp only [FGEquiv.mem_downClosure_iff]
  exact ⟨fun ⟨_, ⟨h, hh, hgh⟩, hfg⟩ ↦ ⟨h, hh, hfg.trans hgh⟩,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, ⟨g, hg, le_rfl⟩, hfg⟩⟩

/-- The downward closure of a forth family is a forth family. -/
theorem IsForthFamily.downClosure {S : Set (L.FGEquiv M N)} (hS : IsForthFamily L S) :
    IsForthFamily L (FGEquiv.downClosure S) := by
  obtain ⟨f₀, hf₀⟩ := hS.nonempty
  refine ⟨⟨f₀, FGEquiv.subset_downClosure S hf₀⟩, ?_⟩
  rintro f ⟨g₀, hg₀, hfg₀⟩ m
  obtain ⟨g, hg, hm, hg₀g⟩ := hS.exists_mem_dom hg₀ m
  exact ⟨g, FGEquiv.subset_downClosure S hg, hm, hfg₀.trans hg₀g⟩

/-- The downward closure of a back family is a back family. -/
theorem IsBackFamily.downClosure {S : Set (L.FGEquiv M N)} (hS : IsBackFamily L S) :
    IsBackFamily L (FGEquiv.downClosure S) := by
  obtain ⟨f₀, hf₀⟩ := hS.nonempty
  refine ⟨⟨f₀, FGEquiv.subset_downClosure S hf₀⟩, ?_⟩
  rintro f ⟨g₀, hg₀, hfg₀⟩ n
  obtain ⟨g, hg, hn, hg₀g⟩ := hS.exists_mem_cod hg₀ n
  exact ⟨g, FGEquiv.subset_downClosure S hg, hn, hfg₀.trans hg₀g⟩

/-- The downward closure of an extension family is an extension family. -/
theorem IsExtensionFamily.downClosure {S : Set (L.FGEquiv M N)} (hS : IsExtensionFamily L S) :
    IsExtensionFamily L (FGEquiv.downClosure S) :=
  isExtensionFamily_iff_isForthFamily_and_isBackFamily.mpr
    ⟨hS.isForthFamily.downClosure, hS.isBackFamily.downClosure⟩

/-- Compatible relational composition `T ∘ S` of two sets of finitely generated partial
equivalences `S ⊆ FG(M, N)` and `T ⊆ FG(N, P)`. -/
def FGEquiv.compFamily (S : Set (L.FGEquiv M N)) (T : Set (L.FGEquiv N P)) :
    Set (L.FGEquiv M P) :=
  {k | ∃ f ∈ S, ∃ g ∈ T, ∃ h : f.1.cod ≤ g.1.dom,
    k = ⟨g.1.comp f.1 h, PartialEquiv.dom_comp g.1 f.1 h ▸ f.2⟩}

/-- Definitional unfolding of `FGEquiv.compFamily`. -/
theorem FGEquiv.compFamily_def (S : Set (L.FGEquiv M N)) (T : Set (L.FGEquiv N P)) :
    FGEquiv.compFamily S T =
      {k | ∃ f ∈ S, ∃ g ∈ T, ∃ h : f.1.cod ≤ g.1.dom,
        k = ⟨g.1.comp f.1 h, PartialEquiv.dom_comp g.1 f.1 h ▸ f.2⟩} := by
  rfl

/-- Membership in `FGEquiv.compFamily S T` means factoring as a compatible composite of a member of
`S` followed by a member of `T`. -/
@[grind =]
theorem FGEquiv.mem_compFamily_iff {S : Set (L.FGEquiv M N)} {T : Set (L.FGEquiv N P)}
    {k : L.FGEquiv M P} :
    k ∈ FGEquiv.compFamily S T ↔
      ∃ f ∈ S, ∃ g ∈ T, ∃ h : f.1.cod ≤ g.1.dom,
        k = ⟨g.1.comp f.1 h, PartialEquiv.dom_comp g.1 f.1 h ▸ f.2⟩ := by
  rfl

/-- In a forth family, every member extends within the family to cover any finitely generated
substructure. -/
theorem IsForthFamily.exists_le_and_le_dom_of_fg {T : Set (L.FGEquiv M N)}
    (hT : IsForthFamily L T) {g : L.FGEquiv M N} (hg : g ∈ T)
    {A : L.Substructure M} (hA : A.FG) : ∃ g' ∈ T, A ≤ g'.1.dom ∧ g ≤ g' :=
  _root_.FirstOrder.Language.FGEquiv.exists_le_and_le_dom_of_fg
    (fun _ hf m ↦ hT.exists_mem_dom hf m) hg hA

/-- The compatible composite of two forth families is a forth family. -/
theorem IsForthFamily.compFamily {S : Set (L.FGEquiv M N)} {T : Set (L.FGEquiv N P)}
    (hS : IsForthFamily L S) (hT : IsForthFamily L T) :
    IsForthFamily L (FGEquiv.compFamily S T) := by
  -- Step 1: Extend an initial member of `T` over `f₀.cod` to show `compFamily S T` is nonempty.
  obtain ⟨f₀, hf₀⟩ := hS.nonempty
  obtain ⟨g₀, hg₀⟩ := hT.nonempty
  refine ⟨?_, ?_⟩
  · obtain ⟨g₁, hg₁, hcod, -⟩ :=
      hT.exists_le_and_le_dom_of_fg hg₀ (f₀.1.dom_fg_iff_cod_fg.mp f₀.2)
    exact ⟨⟨g₁.1.comp f₀.1 hcod, PartialEquiv.dom_comp g₁.1 f₀.1 hcod ▸ f₀.2⟩,
      f₀, hf₀, g₁, hg₁, hcod, rfl⟩
  -- Step 2: Given `g ∘ f` and `m : M`, extend `f` to cover `m` and then `g` over `f'.cod`.
  · rintro _ ⟨f, hf, g, hg, h, rfl⟩ m
    obtain ⟨f', hf', hm, hff'⟩ := hS.exists_mem_dom hf m
    obtain ⟨g', hg', h', hgg'⟩ :=
      hT.exists_le_and_le_dom_of_fg hg (f'.1.dom_fg_iff_cod_fg.mp f'.2)
    refine ⟨⟨g'.1.comp f'.1 h', PartialEquiv.dom_comp g'.1 f'.1 h' ▸ f'.2⟩,
      ⟨f', hf', g', hg', h', rfl⟩, ?_, PartialEquiv.comp_le_comp hff' hgg' h h'⟩
    rwa [PartialEquiv.dom_comp]

/-- The compatible composite of two back-and-forth extension families is an extension family. -/
theorem IsExtensionFamily.compFamily {S : Set (L.FGEquiv M N)} {T : Set (L.FGEquiv N P)}
    (hS : IsExtensionFamily L S) (hT : IsExtensionFamily L T) :
    IsExtensionFamily L (FGEquiv.compFamily S T) := by
  have hforth : IsForthFamily L (FGEquiv.compFamily S T) :=
    hS.isForthFamily.compFamily hT.isForthFamily
  refine isExtensionFamily_iff_isForthFamily_and_isBackFamily.mpr ⟨hforth, hforth.nonempty, ?_⟩
  -- Step: Pull `p : P` back along a `T`-extension `g₁`, cover it in `S`, then realign `T`.
  rintro _ ⟨f, hf, g, hg, h, rfl⟩ p
  obtain ⟨g₁, hg₁, hp, hgg₁⟩ := hT.exists_mem_cod hg p
  let y := g₁.1.toEquiv.symm ⟨p, hp⟩
  obtain ⟨f', hf', hy, hff'⟩ := hS.exists_mem_cod hf y
  obtain ⟨g', hg', h', hg₁g'⟩ :=
    hT.isForthFamily.exists_le_and_le_dom_of_fg hg₁ (f'.1.dom_fg_iff_cod_fg.mp f'.2)
  refine ⟨⟨g'.1.comp f'.1 h', PartialEquiv.dom_comp g'.1 f'.1 h' ▸ f'.2⟩,
    ⟨f', hf', g', hg', h', rfl⟩, (PartialEquiv.mem_cod_comp g'.1 f'.1 h').mpr ⟨⟨y, hy⟩, ?_⟩,
    PartialEquiv.comp_le_comp hff' (hgg₁.trans hg₁g') h h'⟩
  exact (PartialEquiv.toEquiv_apply_of_le hg₁g' y.2).trans (by simp [y])

/-- Every first-order embedding `e : M ↪[L] N` induces a canonical forth family consisting of all
finitely generated partial equivalences bounded above by `e.toPartialEquiv`. -/
theorem Embedding.isForthFamily_le (e : M ↪[L] N) :
    IsForthFamily L {f : L.FGEquiv M N | f.1 ≤ e.toPartialEquiv} := by
  let F : M ≃ₚ[L] N := e.toPartialEquiv
  refine ⟨?_, ?_⟩
  · have hbot : (⊥ : L.Substructure M) ≤ F.dom := bot_le
    exact ⟨⟨F.domRestrict hbot, Substructure.fg_bot⟩, F.domRestrict_le hbot⟩
  · intro f hf m
    let A : L.Substructure M := Substructure.closure L {m} ⊔ f.1.dom
    have hA : A ≤ F.dom := le_top
    let g : L.FGEquiv M N := ⟨F.domRestrict hA, (Substructure.fg_closure_singleton m).sup f.2⟩
    refine ⟨g, F.domRestrict_le hA, ?_, PartialEquiv.le_domRestrict f.1 F le_sup_right hA hf⟩
    exact mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton m))

/-- Every first-order embedding `e : M ↪[L] N` witnesses a potential embedding of `M` into `N`. -/
theorem Embedding.potentialEmbedding (e : M ↪[L] N) : PotentialEmbedding L M N :=
  ⟨{f | f.1 ≤ e.toPartialEquiv}, Embedding.isForthFamily_le e⟩

variable (L M) in
/-- Potential embeddability is reflexive. -/
@[refl]
theorem PotentialEmbedding.refl : PotentialEmbedding L M M :=
  Embedding.potentialEmbedding (Embedding.refl L M)

/-- Potential embeddability is transitive across arbitrary structure universes. -/
@[trans]
theorem PotentialEmbedding.trans (h₁ : PotentialEmbedding L M N) (h₂ : PotentialEmbedding L N P) :
    PotentialEmbedding L M P := by
  rcases h₁ with ⟨S, hS⟩
  rcases h₂ with ⟨T, hT⟩
  exact ⟨FGEquiv.compFamily S T, hS.compFamily hT⟩

/-- Every global one-sided extension pair `(M, N)` possessing at least one finitely generated
partial equivalence satisfies `PotentialEmbedding L M N`. -/
theorem IsExtensionPair.potentialEmbedding (h : L.IsExtensionPair M N)
    (hne : Nonempty (L.FGEquiv M N)) : PotentialEmbedding L M N := by
  refine ⟨Set.univ, hne.elim fun f ↦ ⟨f, Set.mem_univ f⟩, ?_⟩
  intro f _ m
  obtain ⟨g, hm, hfg⟩ := h f m
  exact ⟨g, Set.mem_univ g, hm, hfg⟩

/-- Every potential isomorphism implies potential embeddability in the forward direction. -/
theorem PotentialEmbedding.of_potentialIso (h : TauCeti.PotentialIso (L := L) M N) :
    PotentialEmbedding L M N := by
  obtain ⟨S, hS⟩ := potentialIso_iff_exists_isExtensionFamily.mp h
  exact ⟨S, hS.isForthFamily⟩

/-- Every potential isomorphism implies potential embeddability in the reverse direction. -/
theorem PotentialEmbedding.of_potentialIso_symm (h : TauCeti.PotentialIso (L := L) M N) :
    PotentialEmbedding L N M :=
  PotentialEmbedding.of_potentialIso h.symm

end Closures

section CountableAndPreservation

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- When `M` is countably generated, every member `g` of a forth family `S` from `M` to `N`
extends to a global first-order embedding `e : M ↪[L] N` satisfying `g.1 ≤ e.toPartialEquiv`. -/
theorem IsForthFamily.exists_le_embedding_of_cg {S : Set (L.FGEquiv M N)}
    (hS : IsForthFamily L S) {g : L.FGEquiv M N} (hg : g ∈ S) (hM : Structure.CG L M) :
    ∃ e : M ↪[L] N, g.1 ≤ e.toPartialEquiv := by
  classical
  -- Step 1: Enumerate a countable generating set `X` of `M` and build cofinal conditions in `S`.
  obtain ⟨X, hX, hXgen⟩ := Structure.cg_iff.mp hM
  have _ : Countable X := hX.to_subtype
  let _ : Encodable X := Encodable.ofCountable X
  let D : X → Order.Cofinal S := fun x ↦
    { carrier := {f | x.1 ∈ f.1.1.dom}
      isCofinal := fun f ↦ by
        obtain ⟨k, hk, hx, hfk⟩ := hS.exists_mem_dom f.2 x.1
        exact ⟨⟨k, hk⟩, hx, hfk⟩ }
  -- Step 2: Form the increasing chain of partial equivalences and take its directed limit.
  let C : ℕ →o M ≃ₚ[L] N :=
    ⟨fun n ↦ (Order.sequenceOfCofinals (⟨g, hg⟩ : S) D n).1.1,
      fun _ _ hij ↦ Order.sequenceOfCofinals.monotone (⟨g, hg⟩ : S) D hij⟩
  let F := DirectLimit.partialEquivLimit C
  have hXdom : X ⊆ F.dom := by
    intro x hx
    have hxmem := Order.sequenceOfCofinals.encode_mem (⟨g, hg⟩ : S) D (⟨x, hx⟩ : X)
    exact PartialEquiv.dom_le_dom
      (DirectLimit.le_partialEquivLimit C (Encodable.encode (⟨x, hx⟩ : X) + 1)) hxmem
  have hdom : F.dom = ⊤ := by
    rwa [← top_le_iff, ← hXgen, Substructure.closure_le]
  -- Step 3: Package `F` as a total embedding extending `g`.
  refine ⟨PartialEquiv.toEmbeddingOfEqTop hdom, ?_⟩
  have hC0 : C 0 = g.1 := rfl
  rw [Embedding.toPartialEquiv_toEmbedding hdom]
  exact hC0 ▸ DirectLimit.le_partialEquivLimit C 0

/-- Potential embeddability of a countably generated structure `M` into `N` yields a global
first-order embedding `M ↪[L] N`. -/
theorem PotentialEmbedding.nonempty_embedding_of_cg (h : PotentialEmbedding L M N)
    (hM : Structure.CG L M) : Nonempty (M ↪[L] N) := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨g, hg⟩ := hS.nonempty
  exact ⟨(hS.exists_le_embedding_of_cg hg hM).choose⟩

/-- For a countably generated structure `M`, potential embeddability into `N` is equivalent to the
existence of a first-order embedding `M ↪[L] N`. -/
theorem cg_potentialEmbedding_iff_nonempty_embedding (hM : Structure.CG L M) :
    PotentialEmbedding L M N ↔ Nonempty (M ↪[L] N) :=
  ⟨fun h ↦ h.nonempty_embedding_of_cg hM, fun ⟨e⟩ ↦ Embedding.potentialEmbedding e⟩

/-- For a countable structure `M`, potential embeddability into `N` is equivalent to the existence
of a first-order embedding `M ↪[L] N`. -/
theorem countable_potentialEmbedding_iff_nonempty_embedding [Countable M] :
    PotentialEmbedding L M N ↔ Nonempty (M ↪[L] N) :=
  cg_potentialEmbedding_iff_nonempty_embedding Structure.cg_of_countable

/-- Every partial equivalence `f : M ≃ₚ[L] N` preserves and reflects quantifier-free formulas on
tuples drawn from `f.dom` (with empty carriers and nullary relations permitted). -/
theorem PartialEquiv.realize_iff_of_isQF (f : M ≃ₚ[L] N) {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsQF) (a : Fin n → f.dom) :
    φ.Realize Empty.elim (fun i ↦ (a i : M)) ↔ φ.Realize Empty.elim (f.toEmbedding ∘ a) := by
  have hdom : φ.Realize Empty.elim (fun i ↦ (a i : M)) ↔ φ.Realize Empty.elim a := by
    have h := hφ.realize_embedding f.dom.subtype (v := Empty.elim) (xs := a)
    rwa [Subsingleton.elim (f.dom.subtype ∘ Empty.elim) Empty.elim] at h
  have hcod : φ.Realize Empty.elim (f.toEmbedding ∘ a) ↔ φ.Realize Empty.elim a := by
    have h := hφ.realize_embedding f.toEmbedding (v := Empty.elim) (xs := a)
    rwa [Subsingleton.elim (f.toEmbedding ∘ Empty.elim) Empty.elim] at h
  exact hdom.trans hcod.symm

private noncomputable def snocDomTuple {f g : L.FGEquiv M N} (hfg : f ≤ g) {k : ℕ}
    (a : Fin k → f.1.dom) {m : M} (hm : m ∈ g.1.dom) : Fin (k + 1) → g.1.dom :=
  Fin.snoc (Substructure.inclusion (PartialEquiv.dom_le_dom hfg) ∘ a) ⟨m, hm⟩

private lemma coe_snocDomTuple {f g : L.FGEquiv M N} (hfg : f ≤ g) {k : ℕ}
    (a : Fin k → f.1.dom) {m : M} (hm : m ∈ g.1.dom) :
    (fun i ↦ (snocDomTuple hfg a hm i : M)) = Fin.snoc (fun i ↦ (a i : M)) m := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocDomTuple]

private lemma toEmbedding_snocDomTuple {f g : L.FGEquiv M N} (hfg : f ≤ g) {k : ℕ}
    (a : Fin k → f.1.dom) {m : M} (hm : m ∈ g.1.dom) :
    g.1.toEmbedding ∘ snocDomTuple hfg a hm =
      Fin.snoc (f.1.toEmbedding ∘ a) (g.1.toEmbedding ⟨m, hm⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [snocDomTuple]
  · simp only [snocDomTuple, Function.comp_apply, Fin.snoc_castSucc, PartialEquiv.toEmbedding_apply]
    exact PartialEquiv.toEquiv_apply_of_le hfg (a j).2

/-- Every member of a forth family preserves existential formulas forward along tuples in its
domain. -/
theorem IsForthFamily.realize_of_isExistential {S : Set (L.FGEquiv M N)}
    (hS : IsForthFamily L S) {f : L.FGEquiv M N} (hf : f ∈ S) {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsExistential) (a : Fin n → f.1.dom) :
    φ.Realize Empty.elim (fun i ↦ (a i : M)) →
      φ.Realize Empty.elim (f.1.toEmbedding ∘ a) := by
  induction hφ generalizing f with
  | of_isQF hQF => exact (PartialEquiv.realize_iff_of_isQF f.1 hQF a).mp
  | @ex k θ _ ih =>
    rw [BoundedFormula.realize_ex, BoundedFormula.realize_ex]
    rintro ⟨m, hm⟩
    obtain ⟨g, hg, hm_dom, hfg⟩ := hS.exists_mem_dom hf m
    refine ⟨g.1.toEmbedding ⟨m, hm_dom⟩, ?_⟩
    rw [← toEmbedding_snocDomTuple hfg a hm_dom]
    exact ih hg (snocDomTuple hfg a hm_dom) (coe_snocDomTuple hfg a hm_dom ▸ hm)

/-- Every member of a forth family reflects universal formulas backward from `N` to `M` along
tuples in its domain. -/
theorem IsForthFamily.realize_of_isUniversal {S : Set (L.FGEquiv M N)}
    (hS : IsForthFamily L S) {f : L.FGEquiv M N} (hf : f ∈ S) {n : ℕ}
    {ψ : L.BoundedFormula Empty n} (hψ : ψ.IsUniversal) (a : Fin n → f.1.dom) :
    ψ.Realize Empty.elim (f.1.toEmbedding ∘ a) →
      ψ.Realize Empty.elim (fun i ↦ (a i : M)) := by
  induction hψ generalizing f with
  | of_isQF hQF => exact (PartialEquiv.realize_iff_of_isQF f.1 hQF a).mpr
  | @all k η _ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    intro h m
    obtain ⟨g, hg, hm_dom, hfg⟩ := hS.exists_mem_dom hf m
    have hN : η.Realize Empty.elim (g.1.toEmbedding ∘ snocDomTuple hfg a hm_dom) := by
      rw [toEmbedding_snocDomTuple hfg a hm_dom]
      exact h (g.1.toEmbedding ⟨m, hm_dom⟩)
    exact coe_snocDomTuple hfg a hm_dom ▸ ih hg (snocDomTuple hfg a hm_dom) hN

private lemma sentence_realize_iff_finZero {P : Type*} [L.Structure P]
    (φ : L.Sentence) (xs : Fin 0 → P) :
    P ⊨ φ ↔ BoundedFormula.Realize φ Empty.elim xs := by
  change BoundedFormula.Realize φ (default : Empty → P) (default : Fin 0 → P) ↔ _
  rw [Subsingleton.elim (default : Empty → P) Empty.elim,
    Subsingleton.elim (default : Fin 0 → P) xs]

/-- Potential embeddability `PotentialEmbedding L M N` transfers existential sentences forward
from `M` to `N`. -/
theorem PotentialEmbedding.realize_sentence_of_isExistential (h : PotentialEmbedding L M N)
    {φ : L.Sentence} (hφ : φ.IsExistential) (hM : M ⊨ φ) : N ⊨ φ := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨f, hf⟩ := hS.nonempty
  let a₀ : Fin 0 → f.1.dom := Fin.elim0
  have hM' := (sentence_realize_iff_finZero φ (fun i ↦ (a₀ i : M))).mp hM
  exact (sentence_realize_iff_finZero φ (f.1.toEmbedding ∘ a₀)).mpr
    (hS.realize_of_isExistential hf hφ a₀ hM')

/-- Potential embeddability `PotentialEmbedding L M N` reflects universal sentences backward from
`N` to `M`. -/
theorem PotentialEmbedding.realize_sentence_of_isUniversal (h : PotentialEmbedding L M N)
    {ψ : L.Sentence} (hψ : ψ.IsUniversal) (hN : N ⊨ ψ) : M ⊨ ψ := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨f, hf⟩ := hS.nonempty
  let a₀ : Fin 0 → f.1.dom := Fin.elim0
  have hN' := (sentence_realize_iff_finZero ψ (f.1.toEmbedding ∘ a₀)).mp hN
  exact (sentence_realize_iff_finZero ψ (fun i ↦ (a₀ i : M))).mpr
    (hS.realize_of_isUniversal hf hψ a₀ hN')

end CountableAndPreservation

section OrderWitnesses

attribute [local instance] Language.orderStructure

/-- Explicit order embedding `(ℚ, ≤) ↪o (WithTop ℚ, ≤)` given by canonical coercion `q ↦ ↑q`. -/
def ratToWithTopOrderEmbedding : ℚ ↪o WithTop ℚ where
  toFun q := (q : WithTop ℚ)
  inj' _ _ := WithTop.coe_inj.mp
  map_rel_iff' := WithTop.coe_le_coe

/-- Evaluating `ratToWithTopOrderEmbedding` at `q : ℚ` yields `(q : WithTop ℚ)`. -/
@[simp, grind =]
theorem ratToWithTopOrderEmbedding_apply (q : ℚ) :
    ratToWithTopOrderEmbedding q = (q : WithTop ℚ) := by
  rfl

/-- Explicit `Language.order`-embedding `ℚ ↪[Language.order] WithTop ℚ` induced by coercion. -/
def ratToWithTopEmbedding : ℚ ↪[Language.order] WithTop ℚ :=
  StrongHomClass.toEmbedding ratToWithTopOrderEmbedding

/-- Evaluating `ratToWithTopEmbedding` at `q : ℚ` yields `(q : WithTop ℚ)`. -/
@[simp, grind =]
theorem ratToWithTopEmbedding_apply (q : ℚ) :
    ratToWithTopEmbedding q = (q : WithTop ℚ) := by
  rfl

/-- Explicit piecewise map `WithTop ℚ → ℚ` sending `q < 0` to `q - 1`, `0 ≤ q` to `-1 / (q + 1)`,
and `⊤` to `0`. -/
def withTopRatToRatFun : WithTop ℚ → ℚ
  | ⊤ => 0
  | (q : ℚ) => if q < 0 then q - 1 else -(1 / (q + 1))

/-- `withTopRatToRatFun` sends `⊤` to `0`. -/
@[simp, grind =]
theorem withTopRatToRatFun_top : withTopRatToRatFun ⊤ = 0 := by
  rfl

/-- `withTopRatToRatFun` evaluates on a rational `q : ℚ` by its piecewise formula. -/
@[simp, grind =]
theorem withTopRatToRatFun_coe (q : ℚ) :
    withTopRatToRatFun (q : WithTop ℚ) = if q < 0 then q - 1 else -(1 / (q + 1)) := by
  rfl

/-- The explicit piecewise map `withTopRatToRatFun : WithTop ℚ → ℚ` is strictly monotone. -/
theorem strictMono_withTopRatToRatFun : StrictMono withTopRatToRatFun := by
  intro x y hxy
  cases x with
  | top => exact absurd hxy (not_lt_of_ge le_top)
  | coe a =>
    cases y with
    | top =>
      rw [withTopRatToRatFun_coe, withTopRatToRatFun_top]
      split_ifs with ha
      · linarith
      · have hpos : 0 < a + 1 := by linarith [not_lt.mp ha]
        have hdiv : 0 < 1 / (a + 1) := one_div_pos.mpr hpos
        linarith
    | coe b =>
      have hab : a < b := WithTop.coe_lt_coe.mp hxy
      rw [withTopRatToRatFun_coe, withTopRatToRatFun_coe]
      by_cases ha : a < 0
      · by_cases hb : b < 0
        · simp only [ha, hb, ↓reduceIte]
          linarith
        · simp only [ha, hb, ↓reduceIte]
          have hbpos : 0 < b + 1 := by linarith [not_lt.mp hb]
          have hdiv : 1 / (b + 1) ≤ 1 := (div_le_one hbpos).mpr (by linarith)
          linarith
      · have hb : ¬ b < 0 := fun hblt ↦ ha (hab.trans hblt)
        simp only [ha, hb, ↓reduceIte]
        have hapos : 0 < a + 1 := by linarith [not_lt.mp ha]
        have hlt : 1 / (b + 1) < 1 / (a + 1) :=
          one_div_lt_one_div_of_lt hapos (by linarith)
        linarith

/-- Explicit order embedding `(WithTop ℚ, ≤) ↪o (ℚ, ≤)`. -/
def withTopRatToRatOrderEmbedding : WithTop ℚ ↪o ℚ :=
  OrderEmbedding.ofStrictMono withTopRatToRatFun strictMono_withTopRatToRatFun

/-- `withTopRatToRatOrderEmbedding` sends `⊤` to `0`. -/
@[simp, grind =]
theorem withTopRatToRatOrderEmbedding_top : withTopRatToRatOrderEmbedding ⊤ = 0 := by
  rfl

/-- `withTopRatToRatOrderEmbedding` evaluates on a rational `q : ℚ` by its piecewise formula. -/
@[simp, grind =]
theorem withTopRatToRatOrderEmbedding_coe (q : ℚ) :
    withTopRatToRatOrderEmbedding (q : WithTop ℚ) = if q < 0 then q - 1 else -(1 / (q + 1)) := by
  rfl

/-- Explicit `Language.order`-embedding `WithTop ℚ ↪[Language.order] ℚ`. -/
def withTopRatToRatEmbedding : WithTop ℚ ↪[Language.order] ℚ :=
  StrongHomClass.toEmbedding withTopRatToRatOrderEmbedding

/-- `withTopRatToRatEmbedding` sends `⊤` to `0`. -/
@[simp, grind =]
theorem withTopRatToRatEmbedding_top : withTopRatToRatEmbedding ⊤ = 0 := by
  rfl

/-- `withTopRatToRatEmbedding` evaluates on a rational `q : ℚ` by its piecewise formula. -/
@[simp, grind =]
theorem withTopRatToRatEmbedding_coe (q : ℚ) :
    withTopRatToRatEmbedding (q : WithTop ℚ) = if q < 0 then q - 1 else -(1 / (q + 1)) := by
  rfl

/-- `(ℚ, ≤)` potentially embeds into `(WithTop ℚ, ≤)` over `Language.order`. -/
theorem potentialEmbedding_rat_withTopRat :
    PotentialEmbedding Language.order ℚ (WithTop ℚ) :=
  Embedding.potentialEmbedding ratToWithTopEmbedding

/-- `(WithTop ℚ, ≤)` potentially embeds into `(ℚ, ≤)` over `Language.order`. -/
theorem potentialEmbedding_withTopRat_rat :
    PotentialEmbedding Language.order (WithTop ℚ) ℚ :=
  Embedding.potentialEmbedding withTopRatToRatEmbedding

/-- Because `(ℚ, ≤)` and `(WithTop ℚ, ≤)` mutually potentially embed into one another, they realize
the exact same existential `Language.order`-sentences. -/
theorem realize_rat_iff_withTopRat_of_isExistential {φ : Language.order.Sentence}
    (hφ : φ.IsExistential) : ℚ ⊨ φ ↔ WithTop ℚ ⊨ φ :=
  ⟨potentialEmbedding_rat_withTopRat.realize_sentence_of_isExistential hφ,
    potentialEmbedding_withTopRat_rat.realize_sentence_of_isExistential hφ⟩

/-- Because `(ℚ, ≤)` and `(WithTop ℚ, ≤)` mutually potentially embed into one another, they realize
the exact same universal `Language.order`-sentences. -/
theorem realize_rat_iff_withTopRat_of_isUniversal {ψ : Language.order.Sentence}
    (hψ : ψ.IsUniversal) : ℚ ⊨ ψ ↔ WithTop ℚ ⊨ ψ :=
  ⟨potentialEmbedding_withTopRat_rat.realize_sentence_of_isUniversal hψ,
    potentialEmbedding_rat_withTopRat.realize_sentence_of_isUniversal hψ⟩

/-- The `∃∀`-sentence `∃ x, ∀ y, y ≤ x` asserting the existence of a greatest element in an ordered
structure. -/
def hasTopElementOrderSentence : Language.order.Sentence :=
  ∃' ∀' ((&1).le &0)

/-- Definitional unfolding of `hasTopElementOrderSentence`. -/
theorem hasTopElementOrderSentence_def :
    hasTopElementOrderSentence = (∃' ∀' ((&1).le &0) : Language.order.Sentence) := by
  rfl

/-- An ordered structure models `hasTopElementOrderSentence` if and only if it has a greatest
element. -/
@[grind =]
theorem realize_hasTopElementOrderSentence_iff {α : Type*} [LE α]
    [Language.order.Structure α] [Language.order.OrderedStructure α] :
    α ⊨ hasTopElementOrderSentence ↔ ∃ x : α, ∀ y : α, y ≤ x := by
  simp only [hasTopElementOrderSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, Term.realize_le]
  rfl

/-- `(ℚ, ≤)` and `(WithTop ℚ, ≤)` are not elementarily equivalent over `Language.order`: the `∃∀`
sentence `∃ x, ∀ y, y ≤ x` holds in `WithTop ℚ` (witnessed by `⊤`) and fails in `ℚ`. -/
theorem not_elementarilyEquivalent_rat_withTopRat :
    ¬ (ℚ ≅[Language.order] WithTop ℚ) := by
  intro hee
  have htop : WithTop ℚ ⊨ hasTopElementOrderSentence := by
    rw [realize_hasTopElementOrderSentence_iff]
    exact ⟨⊤, fun _ ↦ le_top⟩
  have hrat : ℚ ⊨ hasTopElementOrderSentence :=
    (elementarilyEquivalent_iff.mp hee hasTopElementOrderSentence).mpr htop
  rw [realize_hasTopElementOrderSentence_iff] at hrat
  obtain ⟨q, hq⟩ := hrat
  have hle : q + 1 ≤ q := hq (q + 1)
  linarith

/-- `(ℚ, ≤)` and `(WithTop ℚ, ≤)` are not potentially isomorphic over `Language.order`, separating
mutual potential embeddability from potential isomorphism. -/
theorem not_potentialIso_rat_withTopRat :
    ¬ TauCeti.PotentialIso (L := Language.order) ℚ (WithTop ℚ) := by
  intro hpi
  obtain ⟨e⟩ := TauCeti.countable_potentialIso_iff_iso.mp hpi
  exact not_elementarilyEquivalent_rat_withTopRat (StrongHomClass.elementarilyEquivalent e)

/-- `(ℚ, ≤)` does not potentially embed into `(ℤ, ≤)` over `Language.order`. -/
theorem not_potentialEmbedding_rat_int :
    ¬ PotentialEmbedding Language.order ℚ ℤ := by
  intro hpe
  obtain ⟨e⟩ := countable_potentialEmbedding_iff_nonempty_embedding.mp hpe
  have hmono : StrictMono e := HomClass.strictMono e
  have hfin : (Set.Icc (e 0) (e 1) : Set ℤ).Finite := Set.finite_Icc (e 0) (e 1)
  let seq : ℕ → ℚ := fun k ↦ 1 / ((k : ℚ) + 2)
  have hseq_inj : Function.Injective (fun k : ℕ ↦ e (seq k)) := by
    intro k l hkl
    have hq : seq k = seq l := e.injective hkl
    have hinv : ((k : ℚ) + 2)⁻¹ = ((l : ℚ) + 2)⁻¹ := by simpa only [seq, one_div] using hq
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp hinv))
  have hseq_mem : ∀ k : ℕ, e (seq k) ∈ Set.Icc (e 0) (e 1) := by
    intro k
    have hkpos : (0 : ℚ) < (k : ℚ) + 2 := by linarith [Nat.cast_nonneg (α := ℚ) k]
    have h0 : (0 : ℚ) ≤ seq k := le_of_lt (one_div_pos.mpr hkpos)
    have h1 : seq k ≤ 1 := (div_le_one hkpos).mpr (by linarith)
    exact ⟨hmono.monotone h0, hmono.monotone h1⟩
  exact Set.infinite_of_injective_forall_mem hseq_inj hseq_mem hfin

/-- Positive non-vacuity witness for `IsForthFamily` on nontrivial `ℚ` and `WithTop ℚ`. -/
theorem exists_isForthFamily_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N)
      (S : Set (Language.order.FGEquiv M N)), IsForthFamily Language.order S :=
  ⟨ℚ, WithTop ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    {f | f.1 ≤ ratToWithTopEmbedding.toPartialEquiv},
    Embedding.isForthFamily_le ratToWithTopEmbedding⟩

/-- Negative non-tautology witness for `IsForthFamily` on nontrivial carriers `ℚ` and `ℤ`: no set
of finitely generated partial equivalences from `ℚ` to `ℤ` is a forth family. -/
theorem exists_not_isForthFamily_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N)
      (S : Set (Language.order.FGEquiv M N)), ¬ IsForthFamily Language.order S :=
  ⟨ℚ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ,
    fun hS ↦ not_potentialEmbedding_rat_int ⟨Set.univ, hS⟩⟩

/-- Positive non-vacuity witness for `IsBackFamily` on nontrivial `WithTop ℚ` and `ℚ`. -/
theorem exists_isBackFamily_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N)
      (S : Set (Language.order.FGEquiv M N)), IsBackFamily Language.order S :=
  ⟨WithTop ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    _root_.FirstOrder.Language.FGEquiv.symm '' {f | f.1 ≤ ratToWithTopEmbedding.toPartialEquiv},
    (Embedding.isForthFamily_le ratToWithTopEmbedding).image_symm⟩

/-- Negative non-tautology witness for `IsBackFamily` on nontrivial carriers `ℤ` and `ℚ`. -/
theorem exists_not_isBackFamily_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N)
      (S : Set (Language.order.FGEquiv M N)), ¬ IsBackFamily Language.order S :=
  ⟨ℤ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ,
    fun hS ↦ not_potentialEmbedding_rat_int
      ⟨_root_.FirstOrder.Language.FGEquiv.symm '' Set.univ, hS.image_symm⟩⟩

/-- Positive non-vacuity witness for `IsExtensionFamily` on the nontrivial carrier `ℚ`. -/
theorem exists_isExtensionFamily_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N)
      (S : Set (Language.order.FGEquiv M N)), IsExtensionFamily Language.order S := by
  obtain ⟨S, hS⟩ :=
    potentialIso_iff_exists_isExtensionFamily.mp (Language.Equiv.refl Language.order ℚ).potentialIso
  exact ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, S, hS⟩

/-- Negative non-tautology witness for `IsExtensionFamily` on nontrivial `ℚ` and `WithTop ℚ`. -/
theorem exists_not_isExtensionFamily_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N)
      (S : Set (Language.order.FGEquiv M N)), ¬ IsExtensionFamily Language.order S :=
  ⟨ℚ, WithTop ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    {f | f.1 ≤ ratToWithTopEmbedding.toPartialEquiv},
    fun hS ↦ not_potentialIso_rat_withTopRat
      (potentialIso_iff_exists_isExtensionFamily.mpr ⟨_, hS⟩)⟩

/-- Positive non-vacuity witness for `PotentialEmbedding` on nontrivial `ℚ` and `WithTop ℚ`. -/
theorem exists_potentialEmbedding_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N),
      PotentialEmbedding Language.order M N :=
  ⟨ℚ, WithTop ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    potentialEmbedding_rat_withTopRat⟩

/-- Negative non-tautology witness for `PotentialEmbedding` on nontrivial carriers `ℚ` and `ℤ`. -/
theorem exists_not_potentialEmbedding_order :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.order.Structure M) (_ : Language.order.Structure N),
      ¬ PotentialEmbedding Language.order M N :=
  ⟨ℚ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_potentialEmbedding_rat_int⟩

end OrderWitnesses

end PaperLib.FirstOrder.Language
