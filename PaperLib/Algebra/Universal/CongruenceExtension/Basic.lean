/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.CongruenceIntersection

/-!
# Semisimple Varieties and the Congruence Extension Property

This module develops semisimple first-order structures (`IsSemisimpleStructure`) and semisimple
equational varieties (`IsSemisimpleVariety`), establishes the subdirectly-irreducible simplicity
criterion, simple generation (`eq_classHSP_simple`), and generating-class criteria for
discriminator varieties, introduces the congruence extension property (`HasCongruenceExtensionOn`,
`HasCongruenceExtensionProperty`) with its pushforward-pullback and embedding characterizations,
constructs `(2k + 1)`-ary iterated discriminator terms (`iteratedDiscriminatorTerm`) defining
finite joins of principal congruences by a single equation, proves the
Burris–Sankappanavar–Werner Congruence Extension Theorem for discriminator varieties, and exhibits
positive and negative separation witnesses (`classHSP {ZMod 2}`, `ZMod 4`, `commRingClass`,
`ringClass`, and `NonCEPAlgebra`) under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.IsSemisimpleStructure`,
  `PaperLib.FirstOrder.Language.IsSemisimpleVariety`: semisimple `L`-structures (subdirect
  products of simple structures) and semisimple equational varieties.
- `PaperLib.FirstOrder.Language.HasCongruenceExtensionOn`,
  `PaperLib.FirstOrder.Language.HasCongruenceExtensionProperty`: congruence extension property
  for an `L`-structure and for a class of bundled `L`-structures.
- `PaperLib.FirstOrder.Language.iteratedDiscriminatorTerm`: recursive `(2k + 1)`-ary iterated
  discriminator term associated with a ternary term `t : L.Term (Fin 3)`.
- `PaperLib.FirstOrder.Language.NonCEPAlgebra`,
  `PaperLib.FirstOrder.Language.nonCEPSubstructure`,
  `PaperLib.FirstOrder.Language.nonCEPSubCongruence`: four-element countermodel over
  `binLanguage` witnessing failure of the congruence extension property.

## Main results

- `PaperLib.FirstOrder.Language.{IsSimpleStructure.isSemisimpleStructure,`
  `isSemisimpleStructure_of_subsingleton, Equiv.isSemisimpleStructure_iff,`
  `IsSemisimpleStructure.isSimpleStructure_of_isSubdirectlyIrreducible,`
  `isSemisimpleVariety_iff_forall_si_simple, IsSemisimpleVariety.eq_classHSP_simple,`
  `IsSemisimpleVariety.classHSP_eq_of_forall_simple_equiv,`
  `IsSemisimpleVariety.classHSP_eq_of_simple_subset}`:
  closure properties, subdirectly-irreducible characterization, and simple generation of
  semisimple varieties.
- `PaperLib.FirstOrder.Language.{IsDiscriminatorVariety.isSemisimpleVariety,`
  `IsDualDiscriminatorVariety.isSemisimpleVariety, IsFiltralVariety.isSemisimpleVariety,`
  `Embedding.isDiscriminatorTermOn, Equiv.isDiscriminatorTermOn_iff,`
  `isDiscriminatorVariety_of_forall_si_mem, isDiscriminatorVariety_of_forall_si_equiv,`
  `isDiscriminatorVariety_of_forall_si_mem_classS,`
  `IsSemisimpleVariety.isDiscriminatorVariety_of_forall_simple_equiv,`
  `IsSemisimpleVariety.isDiscriminatorVariety_of_forall_simple_mem}`:
  semisimplicity of discriminator, dual discriminator, and filtral varieties, and generating-class
  criteria for discriminator varieties.
- `PaperLib.FirstOrder.Language.{hasCongruenceExtensionOn_iff_comap_map,`
  `hasCongruenceExtensionProperty_iff_forall_embedding_of_classS_subset,`
  `IsEquationalVariety.hasCongruenceExtensionProperty_iff_forall_embedding,`
  `IsDiscriminatorVariety.exists_sup_principal_rel_iff,`
  `IsDiscriminatorVariety.exists_iteratedDiscriminatorTerm_iSup_principal,`
  `IsDiscriminatorVariety.hasCongruenceExtensionProperty}`:
  pushforward-pullback and embedding characterizations of CEP, single-equation definability of
  finite principal congruence joins, and the Burris–Sankappanavar–Werner theorem.
- `PaperLib.FirstOrder.Language.{isSemisimpleVariety_classHSP_zmod2,`
  `hasCongruenceExtensionProperty_classHSP_zmod2, not_isSemisimpleStructure_zmod4,`
  `not_isSemisimpleVariety_commRingClass, not_isSemisimpleVariety_ringClass,`
  `not_hasCongruenceExtensionOn_nonCEPAlgebra,`
  `not_hasCongruenceExtensionProperty_classHSP_nonCEPAlgebra,`
  `not_isDiscriminatorVariety_classHSP_nonCEPAlgebra}`:
  positive and negative separation witnesses.

## References

- A. Day, *A note on the congruence extension property*, Algebra Universalis **1** (1971),
  234–235, `doi:10.1007/bf02944983`.
- H. Werner, *Discriminator-Algebras: Algebraic Representation and Model Theoretic Properties*,
  Studien zur Algebra und ihre Anwendungen **6**, Akademie-Verlag, Berlin, 1978.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics **78**, Springer, 1981, `doi:10.1007/978-1-4613-8130-3`.
- W. J. Blok and D. Pigozzi, *On the congruence extension property*, Algebra Universalis **38**
  (1997), 391–394, `doi:10.1007/s000120050060`.

## Tags

universal algebra, semisimple variety, discriminator variety, congruence extension property
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Semisimple Structures, Semisimple Varieties, and Discriminator Generation -/

section Semisimple

/-- An `L`-structure `M` in universe `w` is *semisimple* if `M` embeds subdirectly into an indexed
direct product `∀ i : ι, N i` of simple `L`-structures `N i` in universe `w`. -/
@[expose] def IsSemisimpleStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ (ι : Type w) (N : ι → Type w) (_ : ∀ i, L.Structure (N i))
    (_ : ∀ i, IsSimpleStructure L (N i)) (e : M ↪[L] ∀ i, N i), e.IsSubdirect

/-- Definitional unfolding of `IsSemisimpleStructure L M`. -/
theorem isSemisimpleStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsSemisimpleStructure L M =
      (∃ (ι : Type w) (N : ι → Type w) (_ : ∀ i, L.Structure (N i))
        (_ : ∀ i, IsSimpleStructure L (N i)) (e : M ↪[L] ∀ i, N i), e.IsSubdirect) := rfl

/-- Existential characterization of `IsSemisimpleStructure L M`. -/
@[grind =] theorem isSemisimpleStructure_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsSemisimpleStructure L M ↔
      ∃ (ι : Type w) (N : ι → Type w) (_ : ∀ i, L.Structure (N i))
        (_ : ∀ i, IsSimpleStructure L (N i)) (e : M ↪[L] ∀ i, N i), e.IsSubdirect := Iff.rfl

/-- Characterization of `IsSemisimpleStructure L M` via bundled simple factors in `Type w`. -/
theorem isSemisimpleStructure_iff_bundled {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsSemisimpleStructure L M ↔
      ∃ (ι : Type w) (N : ι → Bundled.{w} L.Structure),
        (∀ i, IsSimpleStructure L (N i)) ∧ ∃ e : M ↪[L] ∀ i, N i, e.IsSubdirect :=
  ⟨fun ⟨ι, N, instN, hsimp, e, he⟩ ↦
    ⟨ι, fun i ↦ @Bundled.of L.Structure (N i) (instN i), hsimp, e, he⟩,
   fun ⟨ι, N, hsimp, e, he⟩ ↦ ⟨ι, fun i ↦ N i, fun i ↦ (N i).str, hsimp, e, he⟩⟩

/-- Every simple `L`-structure is semisimple via the `PUnit`-indexed diagonal embedding. -/
theorem IsSimpleStructure.isSemisimpleStructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsSimpleStructure L M) : IsSemisimpleStructure L M :=
  ⟨PUnit.{w + 1}, fun _ ↦ M, fun _ ↦ inferInstance, fun _ ↦ h,
    _root_.FirstOrder.Language.Embedding.piDiag L PUnit.{w + 1} M,
    _root_.FirstOrder.Language.Embedding.isSubdirect_piDiag L PUnit.{w + 1} M⟩

/-- Over an algebraic language `L`, every subsingleton `L`-structure is semisimple via the empty
direct product indexed by `PEmpty`. -/
theorem isSemisimpleStructure_of_subsingleton {L : Language.{u, v}} [L.IsAlgebraic] {M : Type w}
    [L.Structure M] [Subsingleton M] : IsSemisimpleStructure L M := by
  let N : PEmpty.{w + 1} → Type w := PEmpty.elim
  let instN : ∀ i : PEmpty.{w + 1}, L.Structure (N i) := fun i ↦ PEmpty.elim i
  let e : M ↪[L] ∀ i : PEmpty.{w + 1}, N i :=
    { toEmbedding := ⟨fun _ i ↦ PEmpty.elim i, fun x y _ ↦ Subsingleton.elim x y⟩
      map_fun' := fun {_} _ _ ↦ funext fun i ↦ PEmpty.elim i
      map_rel' := fun {_} r ↦ isEmptyElim r }
  exact ⟨PEmpty.{w + 1}, N, instN, fun i ↦ PEmpty.elim i, e, fun i ↦ PEmpty.elim i⟩

private lemma isSemisimpleStructure_of_equiv {L : Language.{u, v}} {M M' : Type w}
    [L.Structure M] [L.Structure M'] (e : M ≃[L] M') (h : IsSemisimpleStructure L M) :
    IsSemisimpleStructure L M' := by
  obtain ⟨ι, N, instN, hsimp, f, hf⟩ := h
  refine ⟨ι, N, instN, hsimp, f.comp e.symm.toEmbedding, ?_⟩
  rw [_root_.FirstOrder.Language.Embedding.isSubdirect_iff_surjective_eval] at hf ⊢
  exact fun i ↦ (hf i).comp e.symm.surjective

/-- Semisimplicity of `L`-structures in universe `w` is invariant under `L`-isomorphism. -/
theorem Equiv.isSemisimpleStructure_iff {L : Language.{u, v}} {M M' : Type w}
    [L.Structure M] [L.Structure M'] (e : M ≃[L] M') :
    IsSemisimpleStructure L M ↔ IsSemisimpleStructure L M' :=
  ⟨isSemisimpleStructure_of_equiv e, isSemisimpleStructure_of_equiv e.symm⟩

/-- Over an algebraic language `L`, every subdirectly irreducible semisimple `L`-structure is
simple. -/
theorem IsSemisimpleStructure.isSimpleStructure_of_isSubdirectlyIrreducible {L : Language.{u, v}}
    [L.IsAlgebraic] {M : Type w} [L.Structure M] (hM : IsSemisimpleStructure L M)
    (hSI : IsSubdirectlyIrreducible L M) : IsSimpleStructure L M := by
  obtain ⟨ι, N, _, hsimp, e, he⟩ := hM
  obtain ⟨i, ⟨φ⟩⟩ := hSI.exists_equiv_of_isSubdirect he
  exact φ.isSimpleStructure_iff.mpr (hsimp i)

/-- A class `V` of bundled `L`-structures is a *semisimple variety* if `V` is an equational variety
and every member `M ∈ V` is semisimple. -/
@[expose] def IsSemisimpleVariety {L : Language.{u, v}}
    (V : Set (Bundled.{w} L.Structure)) : Prop :=
  IsEquationalVariety V ∧ ∀ M ∈ V, IsSemisimpleStructure L M

/-- Definitional unfolding of `IsSemisimpleVariety V`. -/
theorem isSemisimpleVariety_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    IsSemisimpleVariety V = (IsEquationalVariety V ∧ ∀ M ∈ V, IsSemisimpleStructure L M) := rfl

/-- Conjunction characterization of `IsSemisimpleVariety V`. -/
@[grind =] theorem isSemisimpleVariety_iff {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} :
    IsSemisimpleVariety V ↔ IsEquationalVariety V ∧ ∀ M ∈ V, IsSemisimpleStructure L M := Iff.rfl

namespace IsSemisimpleVariety
variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)}

/-- Every semisimple variety is an equational variety. -/
theorem isEquationalVariety (hV : IsSemisimpleVariety V) : IsEquationalVariety V := hV.1

/-- Every member of a semisimple variety is a semisimple structure. -/
theorem isSemisimpleStructure (hV : IsSemisimpleVariety V) {M : Bundled.{w} L.Structure}
    (hM : M ∈ V) : IsSemisimpleStructure L M := hV.2 M hM

/-- Over an algebraic language `L`, every subdirectly irreducible member of a semisimple variety is
simple. -/
theorem isSimple_of_isSubdirectlyIrreducible [L.IsAlgebraic] (hV : IsSemisimpleVariety V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (hSI : IsSubdirectlyIrreducible L M) :
    IsSimpleStructure L M :=
  (hV.2 M hM).isSimpleStructure_of_isSubdirectlyIrreducible hSI

end IsSemisimpleVariety

/-- **Subdirectly Irreducible Characterization of Semisimple Varieties**: over an algebraic
language `L`, an equational variety `V` is semisimple if and only if every subdirectly irreducible
member of `V` is simple. -/
theorem isSemisimpleVariety_iff_forall_si_simple {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    IsSemisimpleVariety V ↔ ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsSimpleStructure L M :=
  ⟨fun h _ hM hSI ↦ h.isSimple_of_isSubdirectlyIrreducible hM hSI,
   fun h ↦ ⟨hV, fun M hM ↦ ⟨BirkhoffIdx L M, fun i ↦ i.1.Quotient, fun _ ↦ inferInstance,
     fun i ↦ h (Bundled.of (c := L.Structure) i.1.Quotient) (hV.quotient_mem hM i.1)
       (isSubdirectlyIrreducible_birkhoffQuotient i),
     birkhoffSubdirectEmbedding L M, birkhoffSubdirectEmbedding_isSubdirect M⟩⟩⟩

private lemma classHSP_subset_of_isEquationalVariety {L : Language.{u, v}}
    {K V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (hKV : K ⊆ V) :
    classHSP K ⊆ V := by
  obtain ⟨E, rfl⟩ := isEquationalVariety_iff.mp hV
  exact classHSP_subset_modelsFinEquations hKV

namespace IsSemisimpleVariety

variable {L : Language.{u, v}} [L.IsAlgebraic] {V K : Set (Bundled.{w} L.Structure)}

/-- Over an algebraic language `L`, every member of a semisimple variety `V` embeds into a direct
product of simple members of `V`: `V ⊆ classS (classP {M ∈ V | IsSimpleStructure L M})`. -/
theorem subset_classS_classP_simple (hV : IsSemisimpleVariety V) :
    V ⊆ classS (classP {M ∈ V | IsSimpleStructure L M}) := fun M hM ↦ by
  let fam : BirkhoffIdx L M → Bundled.{w} L.Structure :=
    fun i ↦ Bundled.of (c := L.Structure) i.1.Quotient
  have hfam : ∀ i, fam i ∈ {A ∈ V | IsSimpleStructure L A} := fun i ↦
    ⟨hV.1.quotient_mem hM i.1,
      hV.isSimple_of_isSubdirectlyIrreducible (hV.1.quotient_mem hM i.1)
        (isSubdirectlyIrreducible_birkhoffQuotient i)⟩
  exact mem_classS_of_embedding (pi_mem_classP hfam) (birkhoffSubdirectEmbedding L M)

/-- **Simple Generation of Semisimple Varieties**: over an algebraic language `L`, every semisimple
variety `V` equals `classHSP {M ∈ V | IsSimpleStructure L M}`. -/
theorem eq_classHSP_simple (hV : IsSemisimpleVariety V) :
    V = classHSP {M ∈ V | IsSimpleStructure L M} :=
  Set.Subset.antisymm
    (hV.subset_classS_classP_simple.trans
      ((subset_classH _).trans (classHSP_def {M ∈ V | IsSimpleStructure L M}).symm.subset))
    (classHSP_subset_of_isEquationalVariety hV.1 fun _ h ↦ h.1)

/-- If `K ⊆ V` meets every `L`-isomorphism class of simple members of a semisimple variety `V`
over an algebraic language `L`, then `classHSP K = V`. -/
theorem classHSP_eq_of_forall_simple_equiv (hV : IsSemisimpleVariety V) (hKV : K ⊆ V)
    (hsimp : ∀ M ∈ V, IsSimpleStructure L M → ∃ N ∈ K, Nonempty (M ≃[L] N)) :
    classHSP K = V := by
  refine Set.Subset.antisymm (classHSP_subset_of_isEquationalVariety hV.1 hKV) ?_
  have hsub : {M ∈ V | IsSimpleStructure L M} ⊆ classHSP K := fun M ⟨hM, hMs⟩ ↦ by
    obtain ⟨N, hNK, ⟨e⟩⟩ := hsimp M hM hMs
    exact mem_classHSP_of_equiv (subset_classHSP K hNK) e.symm
  calc
    V = classHSP {M ∈ V | IsSimpleStructure L M} := hV.eq_classHSP_simple
    _ ⊆ classHSP (classHSP K) := classHSP_mono hsub
    _ = classHSP K := classHSP_idem K

/-- If `K ⊆ V` contains all simple members of a semisimple variety `V` over an algebraic language
`L`, then `classHSP K = V`. -/
theorem classHSP_eq_of_simple_subset (hV : IsSemisimpleVariety V) (hKV : K ⊆ V)
    (hsimp : {M ∈ V | IsSimpleStructure L M} ⊆ K) : classHSP K = V :=
  hV.classHSP_eq_of_forall_simple_equiv hKV fun M hM hMs ↦
    ⟨M, hsimp ⟨hM, hMs⟩, ⟨_root_.FirstOrder.Language.Equiv.refl L M⟩⟩

end IsSemisimpleVariety

/-- Every discriminator variety over an algebraic language is a semisimple variety. -/
theorem IsDiscriminatorVariety.isSemisimpleVariety {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsDiscriminatorVariety V) :
    IsSemisimpleVariety V :=
  (isSemisimpleVariety_iff_forall_si_simple (isDiscriminatorVariety_iff.mp hV).1).mpr
    fun _ hM hSI ↦ hV.isSimple_of_isSubdirectlyIrreducible hM hSI

/-- Every dual discriminator variety over an algebraic language is a semisimple variety. -/
theorem IsDualDiscriminatorVariety.isSemisimpleVariety {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsDualDiscriminatorVariety V) :
    IsSemisimpleVariety V :=
  (isSemisimpleVariety_iff_forall_si_simple (isDualDiscriminatorVariety_iff.mp hV).1).mpr
    fun _ hM hSI ↦ hV.isSimple_of_isSubdirectlyIrreducible hM hSI

/-- Every filtral variety over an algebraic language is a semisimple variety. -/
theorem IsFiltralVariety.isSemisimpleVariety {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsFiltralVariety V) :
    IsSemisimpleVariety V :=
  (isSemisimpleVariety_iff_forall_si_simple (isFiltralVariety_iff.mp hV).1).mpr
    fun _ hM hSI ↦ hV.isSimple_of_isSubdirectlyIrreducible hM hSI

/-- Discriminator terms pull back along any `L`-embedding `e : M ↪[L] N`. -/
theorem Embedding.isDiscriminatorTermOn {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ↪[L] N) {t : L.Term (Fin 3)}
    (ht : IsDiscriminatorTermOn L N t) : IsDiscriminatorTermOn L M t := by
  obtain ⟨ht1, ht2⟩ := isDiscriminatorTermOn_iff.mp ht
  have hreal : ∀ a b c : M, e (t.realize ![a, b, c]) = t.realize ![e a, e b, e c] :=
    fun a b c ↦ by
      have hcomp : (![e a, e b, e c] : Fin 3 → N) = e ∘ ![a, b, c] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hcomp, HomClass.realize_term]
  exact isDiscriminatorTermOn_iff.mpr
    ⟨fun a c ↦ e.injective ((hreal a a c).trans (ht1 (e a) (e c))),
     fun a b c hab ↦ e.injective ((hreal a b c).trans (ht2 (e a) (e b) (e c) (e.injective.ne hab)))⟩

/-- `IsDiscriminatorTermOn` is invariant under `L`-isomorphism across arbitrary universes. -/
theorem Equiv.isDiscriminatorTermOn_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {t : L.Term (Fin 3)} :
    IsDiscriminatorTermOn L M t ↔ IsDiscriminatorTermOn L N t :=
  ⟨Embedding.isDiscriminatorTermOn e.symm.toEmbedding,
   Embedding.isDiscriminatorTermOn e.toEmbedding⟩

/-- If `V` is an equational variety, `t` is a discriminator term on every `N ∈ K`, and every
subdirectly irreducible member of `V` embeds into some member of `K` (`M ∈ classS K`), then `V` is
a discriminator variety. -/
theorem isDiscriminatorVariety_of_forall_si_mem_classS {L : Language.{u, v}}
    {V K : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {t : L.Term (Fin 3)}
    (hSI : ∀ M ∈ V, IsSubdirectlyIrreducible L M → M ∈ classS K)
    (ht : ∀ N ∈ K, IsDiscriminatorTermOn L N t) : IsDiscriminatorVariety V :=
  isDiscriminatorVariety_iff.mpr ⟨hV, t, fun M hM hMSI ↦ by
    obtain ⟨N, hNK, ⟨e⟩⟩ := mem_classS_iff.mp (hSI M hM hMSI)
    exact Embedding.isDiscriminatorTermOn e (ht N hNK)⟩

/-- If `V` is an equational variety, `t` is a discriminator term on every `N ∈ K`, and every
subdirectly irreducible member of `V` is `L`-isomorphic to some `N ∈ K`, then `V` is a
discriminator variety. -/
theorem isDiscriminatorVariety_of_forall_si_equiv {L : Language.{u, v}}
    {V K : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {t : L.Term (Fin 3)}
    (hSI : ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∃ N ∈ K, Nonempty (M ≃[L] N))
    (ht : ∀ N ∈ K, IsDiscriminatorTermOn L N t) : IsDiscriminatorVariety V :=
  isDiscriminatorVariety_of_forall_si_mem_classS hV
    (fun M hM hMSI ↦
      let ⟨_, hNK, ⟨e⟩⟩ := hSI M hM hMSI
      mem_classS_of_embedding hNK e.toEmbedding) ht

/-- If `V` is an equational variety, every subdirectly irreducible member of `V` belongs to `K`,
and `t` is a discriminator term on every `M ∈ K`, then `V` is a discriminator variety. -/
theorem isDiscriminatorVariety_of_forall_si_mem {L : Language.{u, v}}
    {V K : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {t : L.Term (Fin 3)}
    (hSI : ∀ M ∈ V, IsSubdirectlyIrreducible L M → M ∈ K)
    (ht : ∀ M ∈ K, IsDiscriminatorTermOn L M t) : IsDiscriminatorVariety V :=
  isDiscriminatorVariety_of_forall_si_equiv hV
    (fun M hM hMSI ↦ ⟨M, hSI M hM hMSI, ⟨_root_.FirstOrder.Language.Equiv.refl L M⟩⟩) ht

/-- In a semisimple variety `V` over an algebraic language `L`, if `t` acts as the discriminator on
every `N ∈ K` and every simple member of `V` is `L`-isomorphic to some `N ∈ K`, then `V` is a
discriminator variety. -/
theorem IsSemisimpleVariety.isDiscriminatorVariety_of_forall_simple_equiv {L : Language.{u, v}}
    [L.IsAlgebraic] {V K : Set (Bundled.{w} L.Structure)} (hV : IsSemisimpleVariety V)
    {t : L.Term (Fin 3)}
    (hsimp : ∀ M ∈ V, IsSimpleStructure L M → ∃ N ∈ K, Nonempty (M ≃[L] N))
    (ht : ∀ N ∈ K, IsDiscriminatorTermOn L N t) : IsDiscriminatorVariety V :=
  isDiscriminatorVariety_of_forall_si_equiv hV.isEquationalVariety
    (fun M hM hMSI ↦ hsimp M hM (hV.isSimple_of_isSubdirectlyIrreducible hM hMSI)) ht

/-- In a semisimple variety `V` over an algebraic language `L`, if every simple member of `V` lies
in `K` and `t` acts as the discriminator on every `M ∈ K`, then `V` is a discriminator variety. -/
theorem IsSemisimpleVariety.isDiscriminatorVariety_of_forall_simple_mem {L : Language.{u, v}}
    [L.IsAlgebraic] {V K : Set (Bundled.{w} L.Structure)} (hV : IsSemisimpleVariety V)
    {t : L.Term (Fin 3)} (hsimp : ∀ M ∈ V, IsSimpleStructure L M → M ∈ K)
    (ht : ∀ M ∈ K, IsDiscriminatorTermOn L M t) : IsDiscriminatorVariety V :=
  hV.isDiscriminatorVariety_of_forall_simple_equiv
    (fun M hM hMs ↦ ⟨M, hsimp M hM hMs, ⟨_root_.FirstOrder.Language.Equiv.refl L M⟩⟩) ht

end Semisimple

/-! ### Congruence Extension Property, Iterated Discriminator Terms, and CEP Theorem -/

section CongruenceExtension

/-- An `L`-structure `B` has the *congruence extension property* (`HasCongruenceExtensionOn L B`) if
for every substructure `S : L.Substructure B` and every congruence `δ : L.Congruence S`, there
exists `θ : L.Congruence B` such that `θ.comap S.subtype.toHom = δ`. -/
@[expose] def HasCongruenceExtensionOn (L : Language.{u, v}) (B : Type w) [L.Structure B] : Prop :=
  ∀ (S : L.Substructure B) (δ : L.Congruence S),
    ∃ θ : L.Congruence B, θ.comap S.subtype.toHom = δ

/-- Definitional unfolding of `HasCongruenceExtensionOn L B`. -/
theorem hasCongruenceExtensionOn_def (L : Language.{u, v}) (B : Type w) [L.Structure B] :
    HasCongruenceExtensionOn L B =
      (∀ (S : L.Substructure B) (δ : L.Congruence S),
        ∃ θ : L.Congruence B, θ.comap S.subtype.toHom = δ) := rfl

/-- Pointwise characterization of `HasCongruenceExtensionOn L B`. -/
@[grind =] theorem hasCongruenceExtensionOn_iff {L : Language.{u, v}} {B : Type w}
    [L.Structure B] :
    HasCongruenceExtensionOn L B ↔
      ∀ (S : L.Substructure B) (δ : L.Congruence S),
        ∃ θ : L.Congruence B, θ.comap S.subtype.toHom = δ := Iff.rfl

/-- Characterization of `HasCongruenceExtensionOn L B` in terms of `Congruence.restrict`. -/
theorem hasCongruenceExtensionOn_iff_restrict {L : Language.{u, v}} {B : Type w} [L.Structure B] :
    HasCongruenceExtensionOn L B ↔
      ∀ (S : L.Substructure B) (δ : L.Congruence S),
        ∃ θ : L.Congruence B, θ.restrict S = δ :=
  forall₂_congr fun S δ ↦ exists_congr fun θ ↦ by rw [Congruence.restrict_def]

/-- **Pushforward-Pullback Characterization of CEP**: `B` satisfies `HasCongruenceExtensionOn L B`
if and only if `(δ.map S.subtype.toHom).comap S.subtype.toHom = δ` for every substructure `S` of `B`
and every congruence `δ` on `S`. -/
theorem hasCongruenceExtensionOn_iff_comap_map {L : Language.{u, v}} {B : Type w} [L.Structure B] :
    HasCongruenceExtensionOn L B ↔
      ∀ (S : L.Substructure B) (δ : L.Congruence S),
        (δ.map S.subtype.toHom).comap S.subtype.toHom = δ := by
  refine ⟨fun h S δ ↦ ?_, fun h S δ ↦ ⟨δ.map S.subtype.toHom, h S δ⟩⟩
  obtain ⟨θ, hθ⟩ := h S δ
  refine le_antisymm ?_ ((Congruence.gc_map_comap S.subtype.toHom).le_u_l δ)
  calc
    (δ.map S.subtype.toHom).comap S.subtype.toHom ≤ θ.comap S.subtype.toHom :=
      Congruence.comap_mono S.subtype.toHom (Congruence.map_le_iff.mpr hθ.symm.le)
    _ = δ := hθ

/-- Inequality form of the pushforward-pullback characterization of `HasCongruenceExtensionOn`. -/
theorem hasCongruenceExtensionOn_iff_comap_map_le {L : Language.{u, v}} {B : Type w}
    [L.Structure B] :
    HasCongruenceExtensionOn L B ↔
      ∀ (S : L.Substructure B) (δ : L.Congruence S),
        (δ.map S.subtype.toHom).comap S.subtype.toHom ≤ δ := by
  rw [hasCongruenceExtensionOn_iff_comap_map]
  exact forall₂_congr fun S δ ↦
    ⟨le_of_eq, fun h ↦ le_antisymm h ((Congruence.gc_map_comap S.subtype.toHom).le_u_l δ)⟩

/-- If `B` has `HasCongruenceExtensionOn L B`, then every congruence `δ` along an arbitrary
`L`-embedding `e : A ↪[L] B` satisfies `(δ.map e.toHom).comap e.toHom = δ`. -/
theorem HasCongruenceExtensionOn.comap_map_of_embedding {L : Language.{u, v}} {A : Type w'}
    {B : Type w} [L.Structure A] [L.Structure B] (hB : HasCongruenceExtensionOn L B)
    (e : A ↪[L] B) (δ : L.Congruence A) : (δ.map e.toHom).comap e.toHom = δ := by
  let S : L.Substructure B := e.toHom.range
  have hfac : e.toHom = S.subtype.toHom.comp e.equivRange.toHom := by ext; rfl
  have hS := hasCongruenceExtensionOn_iff_comap_map.mp hB S (δ.map e.equivRange.toHom)
  rw [hfac, Congruence.map_comp, Congruence.comap_comp, hS,
    Congruence.map_equiv_toHom]
  ext x y
  rw [Congruence.comap_rel, _root_.FirstOrder.Language.Equiv.congruenceOrderIso_apply_rel]
  change δ (e.equivRange.symm (e.equivRange x)) (e.equivRange.symm (e.equivRange y)) ↔ δ x y
  rw [e.equivRange.symm_apply_apply, e.equivRange.symm_apply_apply]

/-- If `B` has `HasCongruenceExtensionOn L B`, then every congruence `δ` on `A` extends along any
`L`-embedding `e : A ↪[L] B` to a congruence `θ` on `B` with `θ.comap e.toHom = δ`. -/
theorem HasCongruenceExtensionOn.exists_comap_eq_of_embedding {L : Language.{u, v}} {A : Type w'}
    {B : Type w} [L.Structure A] [L.Structure B] (hB : HasCongruenceExtensionOn L B)
    (e : A ↪[L] B) (δ : L.Congruence A) : ∃ θ : L.Congruence B, θ.comap e.toHom = δ :=
  ⟨δ.map e.toHom, hB.comap_map_of_embedding e δ⟩

/-- `HasCongruenceExtensionOn` descends along any `L`-embedding `e : A ↪[L] B`. -/
theorem HasCongruenceExtensionOn.of_embedding {L : Language.{u, v}} {A : Type w'} {B : Type w}
    [L.Structure A] [L.Structure B] (hB : HasCongruenceExtensionOn L B) (e : A ↪[L] B) :
    HasCongruenceExtensionOn L A := fun T δ ↦ by
  obtain ⟨θ, hθ⟩ := hB.exists_comap_eq_of_embedding (e.comp T.subtype) δ
  exact ⟨θ.comap e.toHom, by rw [← Congruence.comap_comp]; exact hθ⟩

/-- Every substructure `S : L.Substructure B` of an algebra with `HasCongruenceExtensionOn`
inherits `HasCongruenceExtensionOn`. -/
theorem HasCongruenceExtensionOn.substructure {L : Language.{u, v}} {B : Type w} [L.Structure B]
    (hB : HasCongruenceExtensionOn L B) (S : L.Substructure B) : HasCongruenceExtensionOn L S :=
  hB.of_embedding S.subtype

/-- `HasCongruenceExtensionOn` is invariant under `L`-isomorphism across arbitrary universes. -/
theorem Equiv.hasCongruenceExtensionOn_iff {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    HasCongruenceExtensionOn L A ↔ HasCongruenceExtensionOn L B :=
  ⟨fun hA ↦ hA.of_embedding e.symm.toEmbedding, fun hB ↦ hB.of_embedding e.toEmbedding⟩

/-- A class `K` of bundled `L`-structures has the *congruence extension property*
(`HasCongruenceExtensionProperty K`) if every `B ∈ K` satisfies `HasCongruenceExtensionOn L B`. -/
@[expose] def HasCongruenceExtensionProperty {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ B ∈ K, HasCongruenceExtensionOn L B

/-- Definitional unfolding of `HasCongruenceExtensionProperty K`. -/
theorem hasCongruenceExtensionProperty_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    HasCongruenceExtensionProperty K = ∀ B ∈ K, HasCongruenceExtensionOn L B := rfl

/-- Pointwise characterization of `HasCongruenceExtensionProperty K` across `B ∈ K`. -/
@[grind =] theorem hasCongruenceExtensionProperty_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    HasCongruenceExtensionProperty K ↔ ∀ B ∈ K, HasCongruenceExtensionOn L B := Iff.rfl

/-- `HasCongruenceExtensionProperty` reverses class inclusion `K₁ ⊆ K₂`. -/
theorem HasCongruenceExtensionProperty.anti {L : Language.{u, v}}
    {K₁ K₂ : Set (Bundled.{w} L.Structure)} (hK : K₁ ⊆ K₂)
    (h : HasCongruenceExtensionProperty K₂) : HasCongruenceExtensionProperty K₁ :=
  fun B hB ↦ h B (hK hB)

/-- `HasCongruenceExtensionProperty` is preserved by substructure closure `classS`. -/
theorem HasCongruenceExtensionProperty.classS {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (h : HasCongruenceExtensionProperty K) :
    HasCongruenceExtensionProperty (Language.classS K) := fun A hA ↦ by
  obtain ⟨B, hB, ⟨e⟩⟩ := mem_classS_iff.mp hA
  exact (h B hB).of_embedding e

/-- Pushforward-pullback characterization of `HasCongruenceExtensionProperty K`. -/
theorem hasCongruenceExtensionProperty_iff_comap_map {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    HasCongruenceExtensionProperty K ↔
      ∀ B ∈ K, ∀ (S : L.Substructure B) (δ : L.Congruence S),
        (δ.map S.subtype.toHom).comap S.subtype.toHom = δ :=
  forall₂_congr fun _ _ ↦ hasCongruenceExtensionOn_iff_comap_map

/-- **Embedding Characterization of CEP on `S`-Closed Classes**: if `classS K ⊆ K`, then
`HasCongruenceExtensionProperty K` holds if and only if congruences extend along every
`L`-embedding `e : A ↪[L] B` between members `A, B ∈ K`. -/
theorem hasCongruenceExtensionProperty_iff_forall_embedding_of_classS_subset {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hS : classS K ⊆ K) :
    HasCongruenceExtensionProperty K ↔
      ∀ A ∈ K, ∀ B ∈ K, ∀ (e : A ↪[L] B) (δ : L.Congruence A),
        ∃ θ : L.Congruence B, θ.comap e.toHom = δ :=
  ⟨fun h _ _ B hB e δ ↦ (h B hB).exists_comap_eq_of_embedding e δ,
   fun h B hB S δ ↦
     h (Bundled.of (c := L.Structure) S) (hS (mem_classS_of_embedding hB S.subtype)) B hB
       S.subtype δ⟩

/-- **Embedding Characterization of CEP on Equational Varieties**: for an equational variety `V`,
`HasCongruenceExtensionProperty V` holds if and only if congruences extend along every `L`-embedding
`e : A ↪[L] B` between members `A, B ∈ V`. -/
theorem IsEquationalVariety.hasCongruenceExtensionProperty_iff_forall_embedding
    {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    HasCongruenceExtensionProperty V ↔
      ∀ A ∈ V, ∀ B ∈ V, ∀ (e : A ↪[L] B) (δ : L.Congruence A),
        ∃ θ : L.Congruence B, θ.comap e.toHom = δ :=
  ⟨fun h _ _ B hB e δ ↦ (h B hB).exists_comap_eq_of_embedding e δ,
   fun h B hB S δ ↦ h (Bundled.of (c := L.Structure) S) (hV.substructure_mem hB S) B hB
     S.subtype δ⟩

/-- `(2k + 1)`-ary *iterated discriminator term* `iteratedDiscriminatorTerm t k` over
`Fin k ⊕ Fin k ⊕ Unit` associated to a ternary term `t : L.Term (Fin 3)`. -/
@[expose] def iteratedDiscriminatorTerm {L : Language.{u, v}} (t : L.Term (Fin 3)) :
    (k : ℕ) → L.Term (Fin k ⊕ Fin k ⊕ Unit)
  | 0 => Term.var (Sum.inr (Sum.inr ()))
  | k + 1 =>
    t.subst ![Term.var (Sum.inl 0), Term.var (Sum.inr (Sum.inl 0)),
      (iteratedDiscriminatorTerm t k).relabel (Sum.map Fin.succ (Sum.map Fin.succ id))]

/-- Zero-step unfolding of `iteratedDiscriminatorTerm t 0`. -/
@[simp, grind =] theorem iteratedDiscriminatorTerm_zero {L : Language.{u, v}}
    (t : L.Term (Fin 3)) :
    iteratedDiscriminatorTerm t 0 = Term.var (Sum.inr (Sum.inr ())) := rfl

/-- Recursive step unfolding of `iteratedDiscriminatorTerm t (k + 1)`. -/
theorem iteratedDiscriminatorTerm_succ {L : Language.{u, v}} (t : L.Term (Fin 3)) (k : ℕ) :
    iteratedDiscriminatorTerm t (k + 1) =
      t.subst ![Term.var (Sum.inl 0), Term.var (Sum.inr (Sum.inl 0)),
        (iteratedDiscriminatorTerm t k).relabel (Sum.map Fin.succ (Sum.map Fin.succ id))] := rfl

/-- Evaluating `iteratedDiscriminatorTerm t 0` at `(x, y, z)` returns `z ()`. -/
@[simp, grind =] theorem realize_iteratedDiscriminatorTerm_zero {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (t : L.Term (Fin 3)) (x y : Fin 0 → M) (z : Unit → M) :
    (iteratedDiscriminatorTerm t 0).realize (Sum.elim x (Sum.elim y z)) = z () := rfl

/-- Recursive evaluation of `iteratedDiscriminatorTerm t (k + 1)` at `(x, y, z)`. -/
@[simp, grind =] theorem realize_iteratedDiscriminatorTerm_succ {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (t : L.Term (Fin 3)) (k : ℕ) (x y : Fin (k + 1) → M)
    (z : Unit → M) :
    (iteratedDiscriminatorTerm t (k + 1)).realize (Sum.elim x (Sum.elim y z)) =
      t.realize ![x 0, y 0, (iteratedDiscriminatorTerm t k).realize
        (Sum.elim (x ∘ Fin.succ) (Sum.elim (y ∘ Fin.succ) z))] := by
  rw [iteratedDiscriminatorTerm_succ, Term.realize_subst]
  refine congrArg t.realize (funext fun r ↦ ?_)
  fin_cases r
  · rfl
  · rfl
  · change ((iteratedDiscriminatorTerm t k).relabel
        (Sum.map Fin.succ (Sum.map Fin.succ id))).realize (Sum.elim x (Sum.elim y z)) = _
    rw [Term.realize_relabel]
    exact congrArg (iteratedDiscriminatorTerm t k).realize
      (funext fun s ↦ by rcases s with j | j | ⟨⟩ <;> rfl)

private lemma discriminator_principal_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hEq : IsEquationalVariety V) {t : L.Term (Fin 3)}
    (ht : ∀ S ∈ V, IsSubdirectlyIrreducible L S → IsDiscriminatorTermOn L S t)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (a b u v : M) :
    Congruence.principal (L := L) a b u v ↔ t.realize ![a, b, u] = t.realize ![a, b, v] := by
  let p : Fin 1 → L.Term (Fin 4) := fun _ ↦ t.subst ![Term.var 0, Term.var 1, Term.var 2]
  let q : Fin 1 → L.Term (Fin 4) := fun _ ↦ t.subst ![Term.var 0, Term.var 1, Term.var 3]
  have hp : ∀ {N : Type w} [L.Structure N] (x y z₁ z₂ : N),
      (p 0).realize ![x, y, z₁, z₂] = t.realize ![x, y, z₁] := fun x y z₁ z₂ ↦ by
    rw [Term.realize_subst]; exact congrArg t.realize (funext fun i ↦ by fin_cases i <;> rfl)
  have hq : ∀ {N : Type w} [L.Structure N] (x y z₁ z₂ : N),
      (q 0).realize ![x, y, z₁, z₂] = t.realize ![x, y, z₂] := fun x y z₁ z₂ ↦ by
    rw [Term.realize_subst]; exact congrArg t.realize (funext fun i ↦ by fin_cases i <;> rfl)
  have hdef : DefinesPrincipalCongruences V p q :=
    hEq.definesPrincipalCongruences_of_forall_isSubdirectlyIrreducible fun S hS hSI x y z₁ z₂ ↦ by
      have hsimp : IsSimpleStructure L S :=
        _root_.FirstOrder.Language.IsDiscriminatorVariety.isSimple_of_isSubdirectlyIrreducible
          (isDiscriminatorVariety_iff.mpr ⟨hEq, t, ht⟩) hS hSI
      obtain ⟨ht1, ht2⟩ := isDiscriminatorTermOn_iff.mp (ht S hS hSI)
      rw [Fin.forall_fin_one, hp, hq]
      by_cases hxy : x = y
      · subst hxy; rw [Congruence.principal_self, Congruence.bot_rel, ht1 x z₁, ht1 x z₂]
      · have htop : Congruence.principal (L := L) x y = ⊤ :=
          (hsimp.eq_bot_or_eq_top _).resolve_left fun hbot ↦
            hxy (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal x y))
        rw [htop, ht2 x y z₁ hxy, ht2 x y z₂ hxy]
        exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  have hMdef := (definesPrincipalCongruencesOn_iff.mp (hdef M hM) a b u v)
  rwa [Fin.forall_fin_one, hp, hq] at hMdef

private lemma discriminator_sup_principal_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hEq : IsEquationalVariety V) {t : L.Term (Fin 3)}
    (ht : ∀ S ∈ V, IsSubdirectlyIrreducible L S → IsDiscriminatorTermOn L S t)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (η : L.Congruence M) (a b u v : M) :
    (η ⊔ Congruence.principal (L := L) a b) u v ↔
      η (t.realize ![a, b, u]) (t.realize ![a, b, v]) := by
  let Q : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) η.Quotient
  have hQ : Q ∈ V := hEq.quotient_mem hM η
  have hterm : ∀ w : M,
      η.quotMk (t.realize ![a, b, w]) = t.realize ![η.quotMk a, η.quotMk b, η.quotMk w] :=
    fun w ↦ by
      have hcomp : (![η.quotMk a, η.quotMk b, η.quotMk w] : Fin 3 → Q) = η.quotMk ∘ ![a, b, w] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hcomp, HomClass.realize_term]
  rw [← η.quotMk_eq_iff, hterm u, hterm v,
    ← discriminator_principal_iff hEq ht hQ (η.quotMk a) (η.quotMk b) (η.quotMk u) (η.quotMk v),
    ← Congruence.map_principal η.quotMk a b, ← Congruence.comap_rel η.quotMk,
    Congruence.comap_map_of_surjective η.quotMk_surjective, η.ker_quotMk, sup_comm]

private lemma discriminator_iSup_principal_iff_iterated {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hEq : IsEquationalVariety V) {t : L.Term (Fin 3)}
    (ht : ∀ S ∈ V, IsSubdirectlyIrreducible L S → IsDiscriminatorTermOn L S t) :
    ∀ (k : ℕ) {M : Bundled.{w} L.Structure}, M ∈ V →
      ∀ (x y : Fin k → M) (u v : M),
        (⨆ i : Fin k, Congruence.principal (L := L) (x i) (y i)) u v ↔
          (iteratedDiscriminatorTerm t k).realize (Sum.elim x (Sum.elim y (fun _ ↦ u))) =
            (iteratedDiscriminatorTerm t k).realize (Sum.elim x (Sum.elim y (fun _ ↦ v)))
  | 0, M, _, x, y, u, v => by
    rw [iSup_of_empty, Congruence.bot_rel, realize_iteratedDiscriminatorTerm_zero,
      realize_iteratedDiscriminatorTerm_zero]
  | k + 1, M, hM, x, y, u, v => by
    let θ₀ : L.Congruence M := Congruence.principal (L := L) (x 0) (y 0)
    let Q : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) θ₀.Quotient
    have hQ : Q ∈ V := hEq.quotient_mem hM θ₀
    let x' : Fin k → M := x ∘ Fin.succ
    let y' : Fin k → M := y ∘ Fin.succ
    let η' : L.Congruence M := ⨆ j : Fin k, Congruence.principal (L := L) (x' j) (y' j)
    have hsplit : (⨆ i : Fin (k + 1), Congruence.principal (L := L) (x i) (y i)) = η' ⊔ θ₀ :=
      le_antisymm
        (iSup_le fun i ↦ Fin.cases le_sup_right
          (fun j ↦ le_sup_of_le_left
            (le_iSup (fun r : Fin k ↦ Congruence.principal (L := L) (x' r) (y' r)) j)) i)
        (sup_le (iSup_le fun j ↦ le_iSup
          (fun i : Fin (k + 1) ↦ Congruence.principal (L := L) (x i) (y i)) j.succ)
          (le_iSup (fun i : Fin (k + 1) ↦ Congruence.principal (L := L) (x i) (y i)) 0))
    have hpush : ∀ w : M,
        θ₀.quotMk ((iteratedDiscriminatorTerm t k).realize
          (Sum.elim x' (Sum.elim y' (fun _ ↦ w)))) =
        (iteratedDiscriminatorTerm t k).realize
          (Sum.elim (θ₀.quotMk ∘ x') (Sum.elim (θ₀.quotMk ∘ y') (fun _ ↦ θ₀.quotMk w))) :=
      fun w ↦ by
        rw [← HomClass.realize_term θ₀.quotMk]
        exact congrArg (iteratedDiscriminatorTerm t k).realize
          (funext fun s ↦ by rcases s with j | j | ⟨⟩ <;> rfl)
    have hmap : η'.map θ₀.quotMk =
        ⨆ j : Fin k, Congruence.principal (L := L)
          ((θ₀.quotMk ∘ x') j) ((θ₀.quotMk ∘ y') j) := by
      rw [Congruence.map_iSup]
      exact iSup_congr fun j ↦ Congruence.map_principal θ₀.quotMk (x' j) (y' j)
    rw [realize_iteratedDiscriminatorTerm_succ, realize_iteratedDiscriminatorTerm_succ,
      ← discriminator_principal_iff hEq ht hM (x 0) (y 0), ← θ₀.quotMk_eq_iff, hpush u, hpush v,
      ← discriminator_iSup_principal_iff_iterated hEq ht k hQ (θ₀.quotMk ∘ x') (θ₀.quotMk ∘ y'),
      ← hmap, ← Congruence.comap_rel θ₀.quotMk,
      Congruence.comap_map_of_surjective θ₀.quotMk_surjective η', θ₀.ker_quotMk, hsplit]

namespace IsDiscriminatorVariety

variable {L : Language.{u, v}} [L.IsAlgebraic] {V : Set (Bundled.{w} L.Structure)}

/-- **Principal Join Shift Formula**: in any discriminator variety `V` over an algebraic language
`L`, there exists a ternary discriminator term `t` such that
`(η ⊔ Congruence.principal a b) u v ↔ η (t.realize ![a, b, u]) (t.realize ![a, b, v])`
across all `M ∈ V` and `η : L.Congruence M`. -/
theorem exists_sup_principal_rel_iff (hV : IsDiscriminatorVariety V) :
    ∃ t : L.Term (Fin 3),
      (∀ S ∈ V, IsSubdirectlyIrreducible L S → IsDiscriminatorTermOn L S t) ∧
      ∀ M ∈ V, ∀ (η : L.Congruence M) (a b u v : M),
        (η ⊔ Congruence.principal (L := L) a b) u v ↔
          η (t.realize ![a, b, u]) (t.realize ![a, b, v]) := by
  obtain ⟨hEq, t, ht⟩ := isDiscriminatorVariety_iff.mp hV
  exact ⟨t, ht, fun _ hM η a b u v ↦ discriminator_sup_principal_iff hEq ht hM η a b u v⟩

/-- **Single-Equation Definability of Finite Principal Joins**: in any discriminator variety `V`
over an algebraic language `L`, there exists a ternary discriminator term `t` whose iterated terms
`iteratedDiscriminatorTerm t k` define `k`-fold joins of principal congruences by a single equation
across all `M ∈ V`. -/
theorem exists_iteratedDiscriminatorTerm_iSup_principal (hV : IsDiscriminatorVariety V) :
    ∃ t : L.Term (Fin 3),
      (∀ S ∈ V, IsSubdirectlyIrreducible L S → IsDiscriminatorTermOn L S t) ∧
      ∀ M ∈ V, ∀ (k : ℕ) (x y : Fin k → M) (u v : M),
        (⨆ i : Fin k, Congruence.principal (L := L) (x i) (y i)) u v ↔
          (iteratedDiscriminatorTerm t k).realize (Sum.elim x (Sum.elim y (fun _ ↦ u))) =
            (iteratedDiscriminatorTerm t k).realize (Sum.elim x (Sum.elim y (fun _ ↦ v))) := by
  obtain ⟨hEq, t, ht⟩ := isDiscriminatorVariety_iff.mp hV
  exact ⟨t, ht, fun _ hM k x y u v ↦
    discriminator_iSup_principal_iff_iterated hEq ht k hM x y u v⟩

/-- **Burris–Sankappanavar–Werner Congruence Extension Theorem**: every discriminator variety over
an algebraic language has the congruence extension property (`HasCongruenceExtensionProperty V`). -/
theorem hasCongruenceExtensionProperty (hV : IsDiscriminatorVariety V) :
    HasCongruenceExtensionProperty V := by
  obtain ⟨hEq, t, ht⟩ := isDiscriminatorVariety_iff.mp hV
  intro B hB
  rw [hasCongruenceExtensionOn_iff_comap_map_le]
  intro S δ u v huv
  classical
  let e : S →[L] B := S.subtype.toHom
  have hS_mem : Bundled.of (c := L.Structure) S ∈ V := hEq.substructure_mem hB S
  have hδ_eq : δ =
      ⨆ p : {p : S × S // δ p.1 p.2}, Congruence.principal (L := L) p.1.1 p.1.2 :=
    le_antisymm
      (fun x y hxy ↦ le_iSup
        (fun p : {p : S × S // δ p.1 p.2} ↦ Congruence.principal (L := L) p.1.1 p.1.2)
        ⟨(x, y), hxy⟩ (Congruence.self_principal x y))
      (iSup_le fun p ↦ Congruence.principal_le_iff.mpr p.2)
  have hmap_eq : δ.map e =
      ⨆ p : {p : S × S // δ p.1 p.2}, Congruence.principal (L := L) (e p.1.1) (e p.1.2) := by
    conv_lhs => rw [hδ_eq]
    rw [Congruence.map_iSup]
    exact iSup_congr fun p ↦ Congruence.map_principal e p.1.1 p.1.2
  have hle_iSup : Congruence.principal (L := L) (e u) (e v) ≤
      ⨆ p : {p : S × S // δ p.1 p.2}, Congruence.principal (L := L) (e p.1.1) (e p.1.2) := by
    rw [← hmap_eq]; exact Congruence.principal_le_iff.mpr huv
  obtain ⟨F, hF⟩ :=
    (Congruence.isCompactElement_principal (L := L) (e u) (e v)).exists_finset_of_le_iSup
      (fun p : {p : S × S // δ p.1 p.2} ↦ Congruence.principal (L := L) (e p.1.1) (e p.1.2))
      hle_iSup
  let eqF : Fin F.card ≃ F := F.equivFin.symm
  let x : Fin F.card → S := fun i ↦ (eqF i).1.1.1
  let y : Fin F.card → S := fun i ↦ (eqF i).1.1.2
  have hB_join :
      (⨆ i : Fin F.card, Congruence.principal (L := L) (e (x i)) (e (y i))) (e u) (e v) := by
    have hbiSup_le : (⨆ p ∈ F, Congruence.principal (L := L) (e p.1.1) (e p.1.2)) ≤
        ⨆ i : Fin F.card, Congruence.principal (L := L) (e (x i)) (e (y i)) :=
      iSup₂_le fun p hp ↦ by
        let i : Fin F.card := eqF.symm ⟨p, hp⟩
        have hi : (eqF i).1 = p := congrArg Subtype.val (eqF.apply_symm_apply ⟨p, hp⟩)
        simpa only [x, y, hi] using le_iSup
          (fun j : Fin F.card ↦ Congruence.principal (L := L) (e (x j)) (e (y j))) i
    exact hbiSup_le (hF (Congruence.self_principal (e u) (e v)))
  have hB_eq :
      (iteratedDiscriminatorTerm t F.card).realize
        (Sum.elim (e ∘ x) (Sum.elim (e ∘ y) (fun _ ↦ e u))) =
      (iteratedDiscriminatorTerm t F.card).realize
        (Sum.elim (e ∘ x) (Sum.elim (e ∘ y) (fun _ ↦ e v))) :=
    (discriminator_iSup_principal_iff_iterated
      hEq ht F.card hB (e ∘ x) (e ∘ y) (e u) (e v)).mp hB_join
  have hhom : ∀ w : S,
      (iteratedDiscriminatorTerm t F.card).realize
        (Sum.elim (e ∘ x) (Sum.elim (e ∘ y) (fun _ ↦ e w))) =
      e ((iteratedDiscriminatorTerm t F.card).realize
        (Sum.elim x (Sum.elim y (fun _ ↦ w)))) := fun w ↦ by
    rw [← HomClass.realize_term e]
    exact congrArg (iteratedDiscriminatorTerm t F.card).realize
      (funext fun s ↦ by rcases s with j | j | ⟨⟩ <;> rfl)
  rw [hhom u, hhom v] at hB_eq
  have hS_join : (⨆ i : Fin F.card, Congruence.principal (L := L) (x i) (y i)) u v :=
    (discriminator_iSup_principal_iff_iterated hEq ht F.card hS_mem x y u v).mpr
      (S.subtype.injective hB_eq)
  have hle_δ : (⨆ i : Fin F.card, Congruence.principal (L := L) (x i) (y i)) ≤ δ :=
    iSup_le fun i ↦ Congruence.principal_le_iff.mpr (eqF i).1.2
  exact hle_δ hS_join

end IsDiscriminatorVariety

end CongruenceExtension

/-! ### Domain-Authentic Positive and Negative Separation Witnesses -/

section SeparationWitnesses

/-- Local `CompatibleRing` instance equipping `ZMod n` with its canonical `Language.ring`
structure. -/
@[instance_reducible] local instance instCompatibleRingZModCE (n : ℕ) :
    Ring.CompatibleRing (ZMod n) := Ring.compatibleRingOfRing (ZMod n)

/-- Local `CompatibleRing` instance equipping `ULift.{w} (ZMod n)` with its canonical
`Language.ring` structure. -/
@[instance_reducible] local instance instCompatibleRingULiftZModCE (n : ℕ) :
    Ring.CompatibleRing (ULift.{w} (ZMod n)) := Ring.compatibleRingOfRing (ULift.{w} (ZMod n))

/-- Positive witness: the Boolean-ring variety `classHSP {ZMod 2}` over `Language.ring` is a
semisimple variety. -/
theorem isSemisimpleVariety_classHSP_zmod2 :
    IsSemisimpleVariety (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  IsDiscriminatorVariety.isSemisimpleVariety isDiscriminatorVariety_classHSP_zmod2

/-- Positive witness: the Boolean-ring variety `classHSP {ZMod 2}` over `Language.ring` has the
congruence extension property. -/
theorem hasCongruenceExtensionProperty_classHSP_zmod2 :
    HasCongruenceExtensionProperty
      (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  IsDiscriminatorVariety.hasCongruenceExtensionProperty isDiscriminatorVariety_classHSP_zmod2

/-- Negative witness: `ZMod 4` over `Language.ring` is not a semisimple structure because it is
subdirectly irreducible yet not simple. -/
theorem not_isSemisimpleStructure_zmod4 : ¬ IsSemisimpleStructure Language.ring (ZMod 4) :=
  fun h ↦ not_zmod4_isSimpleStructure
    (h.isSimpleStructure_of_isSubdirectlyIrreducible zmod4_isSubdirectlyIrreducible)

private theorem not_isSemisimpleStructure_ulift_zmod4 :
    ¬ IsSemisimpleStructure Language.ring (ULift.{w} (ZMod 4)) := by
  intro h
  let e : ZMod 4 ≃[Language.ring] ULift.{w} (ZMod 4) :=
    { toEquiv := _root_.Equiv.ulift.symm
      map_fun' := fun {n} op v ↦ by cases op <;> rfl
      map_rel' := fun {_} r ↦ Empty.elim r }
  have hSI : IsSubdirectlyIrreducible Language.ring (ULift.{w} (ZMod 4)) :=
    e.isSubdirectlyIrreducible_iff.mp zmod4_isSubdirectlyIrreducible
  exact not_zmod4_isSimpleStructure
    (e.isSimpleStructure_iff.mpr (h.isSimpleStructure_of_isSubdirectlyIrreducible hSI))

/-- Negative witness: the variety `commRingClass` of commutative rings over `Language.ring` is not
semisimple in any universe `w`. -/
theorem not_isSemisimpleVariety_commRingClass : ¬ IsSemisimpleVariety commRingClass.{w} :=
  fun h ↦ not_isSemisimpleStructure_ulift_zmod4.{w} <|
    h.isSemisimpleStructure
      (M := Bundled.of (c := Language.ring.Structure) (ULift.{w} (ZMod 4)))
      (mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ULift.{w} (ZMod 4))), rfl⟩)

/-- Negative witness: the variety `ringClass` of associative unital rings over `Language.ring` is
not semisimple in any universe `w`. -/
theorem not_isSemisimpleVariety_ringClass : ¬ IsSemisimpleVariety ringClass.{w} :=
  fun h ↦ not_isSemisimpleStructure_ulift_zmod4.{w} <|
    h.isSemisimpleStructure
      (M := Bundled.of (c := Language.ring.Structure) (ULift.{w} (ZMod 4))) <|
      commRingClass_subset_ringClass <|
        mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ULift.{w} (ZMod 4))), rfl⟩

/-- Four-element carrier equipping `Fin 4` with the binary operation `3 * 2 = 1` and `x * y = 0`
otherwise over `binLanguage`, witnessing failure of the congruence extension property. -/
@[ext] structure NonCEPAlgebra : Type where
  /-- Construct an element of `NonCEPAlgebra` from `Fin 4`. -/
  mk ::
  /-- Underlying `Fin 4` value of `NonCEPAlgebra`. -/
  val : Fin 4

namespace NonCEPAlgebra

/-- Decidable equality on `NonCEPAlgebra`. -/
instance instDecidableEq : DecidableEq NonCEPAlgebra :=
  fun a b ↦ decidable_of_iff (a.val = b.val) NonCEPAlgebra.ext_iff.symm

/-- Explicit four-element `Fintype` instance on `NonCEPAlgebra`. -/
instance instFintype : Fintype NonCEPAlgebra :=
  Fintype.ofEquiv (Fin 4) ⟨NonCEPAlgebra.mk, NonCEPAlgebra.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `NonCEPAlgebra` has distinct elements `⟨0⟩` and `⟨1⟩`. -/
instance instNontrivial : Nontrivial NonCEPAlgebra :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩

/-- `binLanguage`-structure on `NonCEPAlgebra` setting `3 * 2 = 1` and `x * y = 0` for all
`(x, y) ≠ (3, 2)`. -/
instance instStructure : binLanguage.Structure NonCEPAlgebra where
  funMap {n} f x := match n, f with
    | 2, PUnit.unit => ⟨if (x 0).val = 3 ∧ (x 1).val = 2 then 1 else 0⟩
  RelMap {_} r _ := Empty.elim r

/-- Pointwise evaluation of `binOp` on `NonCEPAlgebra`. -/
@[simp, grind =] theorem funMap_binOp (x : Fin 2 → NonCEPAlgebra) :
    Structure.funMap binOp x = ⟨if (x 0).val = 3 ∧ (x 1).val = 2 then 1 else 0⟩ := rfl

end NonCEPAlgebra

/-- Three-element substructure `{0, 1, 2}` of `NonCEPAlgebra` over `binLanguage`. -/
@[expose] def nonCEPSubstructure : binLanguage.Substructure NonCEPAlgebra where
  carrier := {x : NonCEPAlgebra | x.val ≠ 3}
  fun_mem {n} f xs _ := match n, f with
    | 2, PUnit.unit => by
      change (if (xs 0).val = 3 ∧ (xs 1).val = 2 then (1 : Fin 4) else 0) ≠ 3
      split_ifs <;> decide

/-- Equivalence relation on `nonCEPSubstructure` relating `{1, 2}` and isolating `0`, which forms
a congruence on `nonCEPSubstructure` because `binOp` vanishes identically on `{0, 1, 2}`. -/
@[expose] def nonCEPSubCongruence : binLanguage.Congruence nonCEPSubstructure where
  toSetoid := ⟨fun u v ↦ u.1.val = 0 ↔ v.1.val = 0, ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩⟩
  fun_equiv' {n} f {xs ys} _ := match n, f with
    | 2, PUnit.unit => by
      have hx : ¬ ((xs 0).1.val = 3 ∧ (xs 1).1.val = 2) := fun h ↦ (xs 0).2 h.1
      have hy : ¬ ((ys 0).1.val = 3 ∧ (ys 1).1.val = 2) := fun h ↦ (ys 0).2 h.1
      change (if (xs 0).1.val = 3 ∧ (xs 1).1.val = 2 then (1 : Fin 4) else 0) = 0 ↔
        (if (ys 0).1.val = 3 ∧ (ys 1).1.val = 2 then (1 : Fin 4) else 0) = 0
      simp [hx, hy]

/-- Negative witness: `NonCEPAlgebra` over `binLanguage` violates `HasCongruenceExtensionOn`. -/
theorem not_hasCongruenceExtensionOn_nonCEPAlgebra :
    ¬ HasCongruenceExtensionOn binLanguage NonCEPAlgebra := by
  intro hcep
  obtain ⟨θ, hθ⟩ := hcep nonCEPSubstructure nonCEPSubCongruence
  let s0 : nonCEPSubstructure := ⟨⟨0⟩, show (0 : Fin 4) ≠ 3 by decide⟩
  let s1 : nonCEPSubstructure := ⟨⟨1⟩, show (1 : Fin 4) ≠ 3 by decide⟩
  let s2 : nonCEPSubstructure := ⟨⟨2⟩, show (2 : Fin 4) ≠ 3 by decide⟩
  have h12_sub : nonCEPSubCongruence s1 s2 := by
    change ((1 : Fin 4) = 0 ↔ (2 : Fin 4) = 0); decide
  have h12 : θ ⟨1⟩ ⟨2⟩ := by
    have h := h12_sub; rw [← hθ, Congruence.comap_rel] at h; exact h
  have hmul : θ (Structure.funMap binOp ![⟨3⟩, ⟨1⟩]) (Structure.funMap binOp ![⟨3⟩, ⟨2⟩]) :=
    θ.fun_equiv binOp fun i ↦ by fin_cases i; exacts [θ.refl ⟨3⟩, h12]
  have h31 : Structure.funMap binOp (![⟨3⟩, ⟨1⟩] : Fin 2 → NonCEPAlgebra) = ⟨0⟩ := by
    rw [NonCEPAlgebra.funMap_binOp]; decide
  have h32 : Structure.funMap binOp (![⟨3⟩, ⟨2⟩] : Fin 2 → NonCEPAlgebra) = ⟨1⟩ := by
    rw [NonCEPAlgebra.funMap_binOp]; decide
  rw [h31, h32] at hmul
  have h01_sub : nonCEPSubCongruence s0 s1 := by
    rw [← hθ, Congruence.comap_rel]; exact hmul
  change ((0 : Fin 4) = 0 ↔ (1 : Fin 4) = 0) at h01_sub
  revert h01_sub; decide

/-- Negative witness: the variety `classHSP {NonCEPAlgebra}` over `binLanguage` fails the
congruence extension property. -/
theorem not_hasCongruenceExtensionProperty_classHSP_nonCEPAlgebra :
    ¬ HasCongruenceExtensionProperty
      (classHSP {Bundled.of (c := binLanguage.Structure) NonCEPAlgebra}) :=
  fun h ↦ not_hasCongruenceExtensionOn_nonCEPAlgebra <|
    h (Bundled.of (c := binLanguage.Structure) NonCEPAlgebra)
      (subset_classHSP _ (Set.mem_singleton _))

/-- Negative witness: `classHSP {NonCEPAlgebra}` over `binLanguage` is not a discriminator
variety. -/
theorem not_isDiscriminatorVariety_classHSP_nonCEPAlgebra :
    ¬ IsDiscriminatorVariety
      (classHSP {Bundled.of (c := binLanguage.Structure) NonCEPAlgebra}) :=
  fun h ↦ not_hasCongruenceExtensionProperty_classHSP_nonCEPAlgebra
    (IsDiscriminatorVariety.hasCongruenceExtensionProperty h)

end SeparationWitnesses

end PaperLib.FirstOrder.Language
