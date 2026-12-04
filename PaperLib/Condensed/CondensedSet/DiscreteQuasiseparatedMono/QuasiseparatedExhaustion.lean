/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Condensed.Discrete.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Functors
public import Mathlib.Condensed.TopCatAdjunction
public import Mathlib.Topology.UnitInterval
public import TauCeti.CategoryTheory.Topos.Quasicompact

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Skeletal
import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
import Mathlib.CategoryTheory.Sites.Coherent.LocallySurjective
import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Condensed.Discrete.Colimit
import Mathlib.Condensed.Discrete.LocallyConstant
import Mathlib.Condensed.EffectiveEpi
import Mathlib.Condensed.Epi
import Mathlib.Condensed.Explicit
import Mathlib.Condensed.Limits
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Category.CompHaus.EffectiveEpi
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Separation.SeparatedNhds

/-!
# Quasicompact and Quasiseparated Condensed Sets, QCQS-CompHaus Equivalence, and Exhaustion

This module develops quasicompact and quasiseparated objects in `CondensedSet.{u}`, proves
`QcqsCondensedSet.{u} ≌ CompHaus.{u}`, establishes filtered-colimit stability and exhaustion by
`qcqs` subobjects, and constructs concrete separation examples.

## Main definitions

* `PaperLib.Condensed.QcqsLightPyknotic.IsClosedCondensedImmersion`: closed immersions of
  condensed sets via pullback to compact Hausdorff spaces.
* `PaperLib.Condensed.QcqsLightPyknotic.IsQcqs`,
  `PaperLib.Condensed.QcqsLightPyknotic.QcqsCondensedSet`: quasicompact quasiseparated condensed
  sets and their full subcategory.
* `PaperLib.Condensed.QcqsLightPyknotic.qcqsCondensedSetEquivCompHaus`: the categorical
  equivalence `QcqsCondensedSet.{u} ≌ CompHaus.{u}`.
* `PaperLib.Condensed.QcqsLightPyknotic.QcqsSubobject`,
  `PaperLib.Condensed.QcqsLightPyknotic.qcqsSubobjectDiagram`,
  `PaperLib.Condensed.QcqsLightPyknotic.qcqsSubobjectCocone`: the poset, diagram, and canonical
  cocone of `qcqs` subobjects of a condensed set.

## Main results

* `PaperLib.Condensed.QcqsLightPyknotic.isClosedCondensedImmersion_iff_mono_quasicompact`:
  a morphism of condensed sets is a closed immersion iff it is a quasicompact monomorphism.
* `PaperLib.Condensed.QcqsLightPyknotic.qcqsCondensedSet_equivCompactHausdorffSpace`:
  equivalence between `QcqsCondensedSet.{u}` and `CompHaus.{u}`.
* `PaperLib.Condensed.QcqsLightPyknotic.isQuasiseparated_filteredColimit_mono`,
  `PaperLib.Condensed.QcqsLightPyknotic.quasiseparated_filteredColimit_closedSubobjects`:
  stability of quasiseparatedness under filtered colimits along monomorphisms and closed
  subobject exhaustions.
* `PaperLib.Condensed.QcqsLightPyknotic.isQuasiseparated_exhaustion_qcqsSubobjects`: every
  quasiseparated condensed set is the filtered colimit of its `qcqs` subobjects.

## References

* P. Scholze, *Lectures on Condensed Mathematics*, 2019, Lecture 1.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, Chapter 3,
  `ISBN 3-88538-006-4`.
-/

public section

universe u v w w'

open CategoryTheory Limits Opposite

namespace PaperLib.Condensed.QcqsLightPyknotic

/-! ### Quasicompact condensed sets and epimorphisms from compact Hausdorff spaces -/

private abbrev toPresheaf : CondensedSet.{u} ⥤ CompHaus.{u}ᵒᵖ ⥤ Type (u + 1) :=
  sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1))

private instance compHausToCondensedPreservesFiniteLimits :
    PreservesFiniteLimits compHausToCondensed.{u} where
  preservesFiniteLimits _J _ _ := ⟨fun {_K} ↦ ⟨fun {_c} hc ↦
    ⟨isLimitOfReflects toPresheaf (evaluationJointlyReflectsLimits _ fun S ↦ isLimitOfPreserves
      uliftFunctor.{u + 1, u} (isLimitOfPreserves ((evaluation CompHaus.{u}ᵒᵖ (Type u)).obj S)
        (isLimitOfPreserves CategoryTheory.yoneda hc)))⟩⟩⟩

private noncomputable def compHausYonedaEquiv {S : CompHaus.{u}} {F : CondensedSet.{u}} :
    (S.toCondensed ⟶ F) ≃ F.obj.obj ⟨S⟩ := (coherentTopology CompHaus.{u}).uliftYonedaEquiv

private lemma compHausYonedaEquiv_apply {S : CompHaus.{u}} {F : CondensedSet.{u}}
    (f : S.toCondensed ⟶ F) : compHausYonedaEquiv f = f.hom.app ⟨S⟩ ⟨𝟙 S⟩ := rfl

private lemma compHausYonedaEquiv_comp {S : CompHaus.{u}} {F G : CondensedSet.{u}}
    (f : S.toCondensed ⟶ F) (g : F ⟶ G) :
    compHausYonedaEquiv (f ≫ g) = g.hom.app ⟨S⟩ (compHausYonedaEquiv f) := rfl

private lemma compHausYonedaEquiv_naturality {S T : CompHaus.{u}} {F : CondensedSet.{u}}
    (f : S.toCondensed ⟶ F) (g : T ⟶ S) :
    F.obj.map g.op (compHausYonedaEquiv f) = compHausYonedaEquiv (compHausToCondensed.map g ≫ f) :=
  (coherentTopology CompHaus.{u}).uliftYonedaEquiv_naturality f g

private lemma compHausYonedaEquiv_symm_comp_left {S T : CompHaus.{u}} (g : T ⟶ S)
    {F : CondensedSet.{u}} (x : F.obj.obj ⟨S⟩) : compHausToCondensed.map g ≫
      compHausYonedaEquiv.symm x = compHausYonedaEquiv.symm (F.obj.map g.op x) :=
  (coherentTopology CompHaus.{u}).uliftYonedaEquiv_symm_naturality_left g F x

private lemma map_compHausYonedaEquiv {S T : CompHaus.{u}} {F : CondensedSet.{u}}
    (f : S.toCondensed ⟶ F) (g : T ⟶ S) :
    F.obj.map g.op (compHausYonedaEquiv f) = f.hom.app ⟨T⟩ ⟨g⟩ :=
  (coherentTopology CompHaus.{u}).map_uliftYonedaEquiv f g

private lemma compHausHom_ext {P Q : CondensedSet.{u}} {f g : P ⟶ Q}
    (h : ∀ (U : CompHaus.{u}) (q : U.toCondensed ⟶ P), q ≫ f = q ≫ g) : f = g :=
  (coherentTopology CompHaus.{u}).hom_ext_uliftYoneda h

private lemma compHaus_map_comp_eq_iff {U S T : CompHaus.{u}} {X : CondensedSet.{u}}
    {f : S.toCondensed ⟶ X} {g : T.toCondensed ⟶ X} (a : U ⟶ S) (b : U ⟶ T) :
    compHausToCondensed.map a ≫ f = compHausToCondensed.map b ≫ g ↔
      f.hom.app ⟨U⟩ ⟨a⟩ = g.hom.app ⟨U⟩ ⟨b⟩ := by
  rw [← compHausYonedaEquiv.injective.eq_iff, ← compHausYonedaEquiv_naturality,
    ← compHausYonedaEquiv_naturality, map_compHausYonedaEquiv, map_compHausYonedaEquiv]

private lemma comp_inv_proj {P : CondensedSet.{u}} {A C U : CompHaus.{u}}
    (e : P ≅ C.toCondensed) {π : P ⟶ A.toCondensed} {ι : C ⟶ A}
    (hπ : e.hom ≫ compHausToCondensed.map ι = π) (k : U ⟶ C) :
    (compHausToCondensed.map k ≫ e.inv) ≫ π = compHausToCondensed.map (k ≫ ι) := by
  rw [Category.assoc, ← hπ, ← Category.assoc e.inv e.hom, Iso.inv_hom_id, Category.id_comp,
    ← compHausToCondensed.map_comp]

private lemma epi_of_isPullback_of_epi {A B C P : CondensedSet.{u}} {f : A ⟶ B} {g : C ⟶ B}
    {fst : P ⟶ A} {snd : P ⟶ C} (sq : IsPullback fst snd f g) [Epi g] : Epi fst := by
  rw [CondensedSet.epi_iff_locallySurjective_on_compHaus]; intro S a
  obtain ⟨S', φ, hφ, c, hc⟩ :=
    (CondensedSet.epi_iff_locallySurjective_on_compHaus g).mp ‹Epi g› S (f.hom.app ⟨S⟩ a)
  have hsq := sq.map (toPresheaf ⋙ (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj ⟨S'⟩)
  exact ⟨S', φ, hφ, (hsq.lift (TypeCat.ofHom (X := PUnit.{u + 2}) fun _ ↦ A.obj.map φ.op a)
    (TypeCat.ofHom (X := PUnit.{u + 2}) fun _ ↦ c) (by
      ext _; change f.hom.app ⟨S'⟩ (A.obj.map φ.op a) = g.hom.app ⟨S'⟩ c
      rw [hc]; exact NatTrans.naturality_apply f.hom φ.op a)) PUnit.unit,
    congrArg (fun h : PUnit.{u + 2} ⟶ A.obj.obj ⟨S'⟩ ↦ h PUnit.unit) (hsq.lift_fst _ _ _)⟩

private lemma map_comp_op {P : CompHaus.{u}ᵒᵖ ⥤ Type (u + 1)} {A B C : CompHaus.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (x : P.obj ⟨C⟩) :
    P.map f.op (P.map g.op x) = P.map (f ≫ g).op x := by rw [← Functor.map_comp_apply, ← op_comp]

private def familyImageSieve {X : CondensedSet.{u}} {ι : Type*} {Y : ι → CondensedSet.{u}}
    (π : (i : ι) → Y i ⟶ X) {S : CompHaus.{u}} (x : X.obj.obj ⟨S⟩) : Sieve S where
  arrows T f := ∃ (i : ι) (y : (Y i).obj.obj ⟨T⟩), (π i).hom.app ⟨T⟩ y = X.obj.map f.op x
  downward_closed := by
    rintro T T' f ⟨i, y, hy⟩ g; refine ⟨i, (Y i).obj.map g.op y, ?_⟩
    rw [NatTrans.naturality_apply (π i).hom g.op y, hy]; exact map_comp_op g f x

private lemma familyImageSieve_pullback {X : CondensedSet.{u}} {ι : Type*}
    {Y : ι → CondensedSet.{u}} (π : (i : ι) → Y i ⟶ X) {S S' : CompHaus.{u}} (u : S' ⟶ S)
    (x : X.obj.obj ⟨S⟩) : (familyImageSieve π x).pullback u =
      familyImageSieve π (X.obj.map u.op x) := by
  ext T f; simp only [Sieve.pullback_apply, familyImageSieve, op_comp, Functor.map_comp_apply]

private lemma eq_of_π_eq {X W : CondensedSet.{u}} {ι : Type*} {Y : ι → CondensedSet.{u}}
    {π : (i : ι) → Y i ⟶ X} {e : (i : ι) → Y i ⟶ W}
    (h : ∀ {Z : CondensedSet.{u}} (a₁ a₂ : ι) (g₁ : Z ⟶ Y a₁) (g₂ : Z ⟶ Y a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂)
    {T : CompHaus.{u}} {i₁ i₂ : ι} {y₁ : (Y i₁).obj.obj ⟨T⟩} {y₂ : (Y i₂).obj.obj ⟨T⟩}
    (hy : (π i₁).hom.app ⟨T⟩ y₁ = (π i₂).hom.app ⟨T⟩ y₂) :
    (e i₁).hom.app ⟨T⟩ y₁ = (e i₂).hom.app ⟨T⟩ y₂ :=
  have hcomp : compHausYonedaEquiv.symm y₁ ≫ π i₁ = compHausYonedaEquiv.symm y₂ ≫ π i₂ :=
    compHausYonedaEquiv.injective (by simpa [compHausYonedaEquiv_comp] using hy)
  by simpa [compHausYonedaEquiv_comp] using congrArg compHausYonedaEquiv (h i₁ i₂ _ _ hcomp)

private lemma familyImageSieve_compatible {X W : CondensedSet.{u}} {ι : Type*}
    {Y : ι → CondensedSet.{u}} {π : (i : ι) → Y i ⟶ X} {e : (i : ι) → Y i ⟶ W}
    (h : ∀ {Z : CondensedSet.{u}} (a₁ a₂ : ι) (g₁ : Z ⟶ Y a₁) (g₂ : Z ⟶ Y a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂) {S : CompHaus.{u}} (x : X.obj.obj ⟨S⟩) :
    Presieve.FamilyOfElements.Compatible (P := W.obj) (R := (familyImageSieve π x).arrows)
      (fun {T} _ hf ↦ (e hf.choose).hom.app ⟨T⟩ hf.choose_spec.choose) := by
  intro T₁ T₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hg
  change W.obj.map g₁.op ((e hf₁.choose).hom.app ⟨T₁⟩ hf₁.choose_spec.choose) =
    W.obj.map g₂.op ((e hf₂.choose).hom.app ⟨T₂⟩ hf₂.choose_spec.choose)
  rw [← NatTrans.naturality_apply (e _).hom g₁.op, ← NatTrans.naturality_apply (e _).hom g₂.op]
  refine eq_of_π_eq h ?_
  rw [NatTrans.naturality_apply (π _).hom g₁.op, NatTrans.naturality_apply (π _).hom g₂.op,
    hf₁.choose_spec.choose_spec, hf₂.choose_spec.choose_spec]
  change X.obj.map g₁.op (X.obj.map f₁.op x) = X.obj.map g₂.op (X.obj.map f₂.op x)
  rw [map_comp_op, map_comp_op, hg]

private lemma effectiveEpiFamily_of_locallySurjective {X : CondensedSet.{u}} {ι : Type*}
    {Y : ι → CondensedSet.{u}} (π : (i : ι) → Y i ⟶ X)
    (hπ : ∀ (S : CompHaus.{u}) (x : X.obj.obj ⟨S⟩),
      familyImageSieve π x ∈ coherentTopology CompHaus.{u} S) : EffectiveEpiFamily Y π := by
  classical
  let descApp {W : CondensedSet.{u}} (e : (i : ι) → Y i ⟶ W)
      (h : ∀ {Z : CondensedSet.{u}} (a₁ a₂ : ι) (g₁ : Z ⟶ Y a₁) (g₂ : Z ⟶ Y a₂),
        g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂)
      (S : CompHaus.{u}) (x : X.obj.obj ⟨S⟩) : W.obj.obj ⟨S⟩ :=
    (W.property.isSheafFor _ (hπ S x)).amalgamate _ (familyImageSieve_compatible h x)
  refine ⟨⟨{
    desc := fun {W} e h ↦ ⟨{
      app := fun ⟨S⟩ ↦ TypeCat.ofHom fun x ↦ descApp e h S x
      naturality := fun ⟨S⟩ ⟨S'⟩ u ↦ by
        ext x; dsimp; have hS := W.property.isSheafFor _ (hπ S x)
        have hS' := W.property.isSheafFor _ (hπ S' (X.obj.map u x))
        apply hS'.isSeparatedFor.ext; intro T f hf
        have hf' : (familyImageSieve π x).arrows (f ≫ u.unop) := by
          have : (familyImageSieve π (X.obj.map u.unop.op x)).arrows f := hf
          rwa [← familyImageSieve_pullback] at this
        have h1 := hS'.isAmalgamation (familyImageSieve_compatible h (X.obj.map u x)) f hf
        have h2 := hS.isAmalgamation (familyImageSieve_compatible h x) (f ≫ u.unop) hf'
        change W.obj.map f.op (descApp e h S' (X.obj.map u x)) =
          W.obj.map f.op (W.obj.map u.unop.op (descApp e h S x))
        rw [h1, map_comp_op f u.unop, h2]; refine eq_of_π_eq h ?_
        rw [hf.choose_spec.choose_spec,
          hf'.choose_spec.choose_spec]; exact map_comp_op f u.unop x }⟩
    fac := fun {W} e h a ↦ by
      ext ⟨S⟩ y; dsimp; let x := (π a).hom.app ⟨S⟩ y
      have hf₀ : (familyImageSieve π x).arrows (𝟙 S) := ⟨a, y, by simp [x]⟩
      have ham := (W.property.isSheafFor _ (hπ S x)).isAmalgamation
        (familyImageSieve_compatible h x) (𝟙 S) hf₀
      change descApp e h S x = (e a).hom.app ⟨S⟩ y
      change W.obj.map (𝟙 S).op (descApp e h S x) = _ at ham
      rw [← show W.obj.map (𝟙 S).op (descApp e h S x) = descApp e h S x by simp, ham]
      exact eq_of_π_eq h (by simpa [x] using hf₀.choose_spec.choose_spec)
    uniq := fun {W} e h m hm ↦ by
      ext ⟨S⟩ x; dsimp; have hS := W.property.isSheafFor _ (hπ S x)
      apply hS.isSeparatedFor.ext; intro T f hf
      have ham := hS.isAmalgamation (familyImageSieve_compatible h x) f hf
      have hm_eq := congrArg (fun k : Y hf.choose ⟶ W ↦ k.hom.app ⟨T⟩ hf.choose_spec.choose)
        (hm hf.choose)
      change W.obj.map f.op (m.hom.app ⟨S⟩ x) = W.obj.map f.op (descApp e h S x)
      rw [← NatTrans.naturality_apply m.hom, ← hf.choose_spec.choose_spec]
      exact hm_eq.trans ham.symm }⟩⟩

private lemma locallySurjective_of_effectiveEpiFamily {X : CondensedSet.{u}} {ι : Type*}
    {Y : ι → CondensedSet.{u}} (π : (i : ι) → Y i ⟶ X) [EffectiveEpiFamily Y π]
    (S : CompHaus.{u}) (x : X.obj.obj ⟨S⟩) :
    familyImageSieve π x ∈ coherentTopology CompHaus.{u} S := by
  let J := coherentTopology CompHaus.{u}; let I₀ : Subfunctor X.obj :=
    { obj := fun T ↦ { y : X.obj.obj T | familyImageSieve π y ∈ J T.unop }
      map := fun {T T'} u y hy ↦ by
        change familyImageSieve π (X.obj.map u y) ∈ J T'.unop
        rw [← show (familyImageSieve π y).pullback u.unop =
          familyImageSieve π (X.obj.map u y) from familyImageSieve_pullback π u.unop y]
        exact J.pullback_stable u.unop hy }
  let I : CondensedSet.{u} := ⟨I₀.toFunctor, (isSheaf_iff_isSheaf_of_type J I₀.toFunctor).mpr (by
    rw [I₀.isSheaf_iff ((isSheaf_iff_isSheaf_of_type J X.obj).mp X.property)]
    intro ⟨T⟩ s hs; exact J.transitive hs _ fun U f hf ↦ by rwa [familyImageSieve_pullback])⟩
  let ιI : I ⟶ X := ⟨I₀.ι⟩; have : Mono ιI := ⟨fun {Z} a b hab ↦ by
    ext ⟨U⟩ z; exact Subtype.ext (congrArg (fun k : Z ⟶ X ↦ k.hom.app ⟨U⟩ z) hab)⟩
  let p (i : ι) : Y i ⟶ I := ⟨{
    app := fun ⟨T⟩ ↦ TypeCat.ofHom fun y ↦ ⟨(π i).hom.app ⟨T⟩ y, by
      have hx0 : (familyImageSieve π ((π i).hom.app ⟨T⟩ y)).arrows (𝟙 T) := ⟨i, y, by simp⟩
      have hcov : (⊤ : Sieve T) ≤ familyImageSieve π ((π i).hom.app ⟨T⟩ y) := fun U f _ ↦ by
        rw [← Category.comp_id f]; exact (familyImageSieve π _).downward_closed hx0 f
      exact J.superset_covering hcov (J.top_mem T)⟩
    naturality := fun ⟨T⟩ ⟨T'⟩ u ↦ by
      ext y; dsimp; exact Subtype.ext (NatTrans.naturality_apply (π i).hom u y) }⟩
  let s : X ⟶ I := EffectiveEpiFamily.desc Y π p fun a₁ a₂ g₁ g₂ hg ↦
    (cancel_mono ιI).mp (by change g₁ ≫ π a₁ = g₂ ≫ π a₂; exact hg)
  have hsι : s ≫ ιI = 𝟙 X := EffectiveEpiFamily.hom_ext Y π _ _ fun i ↦ by
    rw [← Category.assoc, EffectiveEpiFamily.fac, Category.comp_id]; rfl
  have hx : (s.hom.app ⟨S⟩ x).1 = x := congrArg (fun k : X ⟶ X ↦ k.hom.app ⟨S⟩ x) hsι
  rw [← hx]; exact (s.hom.app ⟨S⟩ x).2

private noncomputable def finiteCoproductYonedaCone {X : CondensedSet.{u}} {n : ℕ}
    (Sfn : Fin n → CompHaus.{u}) (f : ∀ k, (Sfn k).toCondensed ⟶ X) :
    Cone ((Discrete.functor Sfn).op ⋙ X.obj) where
  pt := PUnit.{u + 2}
  π := { app := fun k ↦ TypeCat.ofHom fun _ ↦ compHausYonedaEquiv (f k.unop.as)
         naturality := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ g ↦ by
           obtain rfl : b = a := Discrete.eq_of_hom g.unop
           obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _; ext _; simp }

private noncomputable def finiteCoproductYoneda {X : CondensedSet.{u}} {n : ℕ}
    (Sfn : Fin n → CompHaus.{u}) (f : ∀ k, (Sfn k).toCondensed ⟶ X) :
    CompHaus.toCondensed (CompHausLike.finiteCoproduct Sfn) ⟶ X :=
  compHausYonedaEquiv.symm (((isLimitOfPreserves X.obj
    (CompHausLike.finiteCoproduct.isColimit Sfn).op).lift (finiteCoproductYonedaCone Sfn f))
      PUnit.unit)

private lemma finiteCoproductYoneda_comp {X : CondensedSet.{u}} {n : ℕ}
    (Sfn : Fin n → CompHaus.{u}) (f : ∀ k, (Sfn k).toCondensed ⟶ X) (k : Fin n) :
    compHausToCondensed.map (CompHausLike.finiteCoproduct.ι Sfn k) ≫
      finiteCoproductYoneda Sfn f = f k := by
  apply compHausYonedaEquiv.injective; dsimp [finiteCoproductYoneda]
  rw [← compHausYonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg (fun φ : PUnit.{u + 2} ⟶ X.obj.obj ⟨Sfn k⟩ ↦ φ PUnit.unit)
    ((isLimitOfPreserves X.obj (CompHausLike.finiteCoproduct.isColimit Sfn).op).fac
      (finiteCoproductYonedaCone Sfn f) ⟨⟨k⟩⟩)

/-- A condensed set `X` is quasicompact iff it admits an epimorphism from `S.toCondensed` for
some `S : CompHaus.{u}`. -/
theorem isQuasicompact_iff_exists_compHaus_epi (X : CondensedSet.{u}) :
    TauCeti.Topos.IsQuasicompact X ↔ ∃ (S : CompHaus.{u}) (p : S.toCondensed ⟶ X), Epi p := by
  constructor
  · intro hX; rw [TauCeti.Topos.isQuasicompact_iff] at hX
    let ι : Type (u + 1) := Σ S : CompHaus.{u}, X.obj.obj ⟨S⟩
    let π : (i : ι) → i.1.toCondensed ⟶ X := fun i ↦ compHausYonedaEquiv.symm i.2
    have hfam : EffectiveEpiFamily (fun i : ι ↦ i.1.toCondensed) π :=
      effectiveEpiFamily_of_locallySurjective π fun S x ↦
        (coherentTopology CompHaus.{u}).superset_covering (fun T f _ ↦ by
          rw [← Category.comp_id f]; refine (familyImageSieve π x).downward_closed ⟨⟨S, x⟩, ⟨𝟙 S⟩,
            by dsimp [π]; rw [← compHausYonedaEquiv_apply, Equiv.apply_symm_apply]; simp⟩ f)
          ((coherentTopology CompHaus.{u}).top_mem S)
    obtain ⟨s, _⟩ := hX _ π hfam; classical
    have : Fintype s := Finset.fintypeCoeSort s; let e := (Fintype.equivFin s).symm
    let Sfn : Fin (Fintype.card s) → CompHaus.{u} := fun k ↦ (e k).1.1
    let S₀ : CompHaus.{u} := CompHausLike.finiteCoproduct Sfn
    let p : S₀.toCondensed ⟶ X := finiteCoproductYoneda Sfn fun k ↦ π (e k)
    have : EffectiveEpiFamily (fun _ : Unit ↦ S₀.toCondensed) (fun _ : Unit ↦ p) :=
      effectiveEpiFamily_of_locallySurjective _ fun T z ↦
        (coherentTopology CompHaus.{u}).superset_covering (by
          rintro U f ⟨i, y, hy⟩; obtain ⟨k, rfl⟩ := e.surjective i
          exact ⟨(), (compHausToCondensed.map (CompHausLike.finiteCoproduct.ι Sfn k)).hom.app ⟨U⟩
            y, (congrArg (fun m : (Sfn k).toCondensed ⟶ X ↦ m.hom.app ⟨U⟩ y)
              (finiteCoproductYoneda_comp Sfn (fun k ↦ π (e k)) k)).trans hy⟩)
          (locallySurjective_of_effectiveEpiFamily (fun i : s ↦ π i) T z)
    exact ⟨S₀, p, inferInstance⟩
  · rintro ⟨S, p, hp⟩; rw [TauCeti.Topos.isQuasicompact_iff]; intro ι Y π hfam
    have hcov := locallySurjective_of_effectiveEpiFamily π S (compHausYonedaEquiv p)
    rw [coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily] at hcov
    obtain ⟨α, hα, T, φ, hTφ, hmem⟩ := hcov; choose i y hy using hmem; classical
    have : Fintype α := Fintype.ofFinite α
    refine ⟨Finset.univ.image i, effectiveEpiFamily_of_locallySurjective _ fun U z ↦ ?_⟩
    obtain ⟨U', ψ, hψ, g, hg⟩ := (CondensedSet.epi_iff_locallySurjective_on_compHaus p).mp hp U z
    let g₀ : U' ⟶ S := g.down
    obtain ⟨β, hβ, W, π₂, hW, idx, ι', hcomm⟩ := Precoherent.pullback g₀ α T φ hTφ
    have hsurj : ∀ u' : U', ∃ (b : β) (w : W b), π₂ b w = u' :=
      ((CompHaus.effectiveEpiFamily_tfae W π₂).out 1 3).mp hW
    refine coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
      ⟨β, hβ, W, fun b ↦ π₂ b ≫ ψ, CompHaus.effectiveEpiFamily_of_jointly_surjective W _ fun u ↦ by
          obtain ⟨u', rfl⟩ := hψ u; obtain ⟨b, w, hw⟩ := hsurj u'; exact ⟨b, w, by simp [hw]⟩,
        fun b ↦ ⟨⟨i (idx b), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
          (Y (i (idx b))).obj.map (ι' b).op (y (idx b)), by
            dsimp; rw [NatTrans.naturality_apply (π (i (idx b))).hom, hy _, map_comp_op, hcomm b,
              ← map_comp_op, show X.obj.map g₀.op (compHausYonedaEquiv p) = p.hom.app ⟨U'⟩ g by
                cases g; simpa [g₀] using map_compHausYonedaEquiv p g₀, hg]
            exact map_comp_op (π₂ b) ψ z⟩⟩

/-- Any quotient (epimorphic image) of a quasicompact condensed set is quasicompact. -/
theorem isQuasicompact_of_epi {X Y : CondensedSet.{u}} (f : X ⟶ Y) [Epi f]
    (hX : TauCeti.Topos.IsQuasicompact X) : TauCeti.Topos.IsQuasicompact Y := by
  rw [isQuasicompact_iff_exists_compHaus_epi] at hX ⊢
  obtain ⟨S, p, _⟩ := hX; exact ⟨S, p ≫ f, inferInstance⟩

/-- Every condensed set represented by a compact Hausdorff space is quasicompact. -/
theorem isQuasicompact_compHaus (S : CompHaus.{u}) : TauCeti.Topos.IsQuasicompact S.toCondensed :=
  (isQuasicompact_iff_exists_compHaus_epi _).mpr ⟨S, 𝟙 S.toCondensed, inferInstance⟩

/-- A monomorphism into `S.toCondensed` has quasicompact source iff it is isomorphic over
`S.toCondensed` to `(CompHaus.of C).toCondensed` for closed `C ⊆ S`. -/
theorem isQuasicompact_mono_compHaus_iff_closed {S : CompHaus.{u}} {X : CondensedSet.{u}}
    (m : X ⟶ S.toCondensed) [Mono m] :
    TauCeti.Topos.IsQuasicompact X ↔
      ∃ (C : Set S) (hC : IsClosed C),
        have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
        ∃ e : X ≅ (CompHaus.of C).toCondensed, e.hom ≫ compHausToCondensed.map
          (CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩) = m := by
  constructor
  · intro hX; obtain ⟨T, p, _⟩ := (isQuasicompact_iff_exists_compHaus_epi X).mp hX
    let f : T ⟶ S := compHausToCondensed.preimage (p ≫ m); let C : Set S := Set.range f
    have hC : IsClosed C := (isCompact_range f.hom.hom.continuous).isClosed
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    let q : T ⟶ CompHaus.of C :=
      CompHausLike.ofHom _ ⟨Set.rangeFactorization f, f.hom.hom.continuous.subtype_mk _⟩
    let ιC : CompHaus.of C ⟶ S := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
    have := (CompHausLike.mono_iff_injective ιC).mpr Subtype.val_injective
    have := (CompHaus.epi_iff_surjective q).mpr Set.rangeFactorization_surjective
    have := strongEpi_of_epi p
    have hsq : CommSq (compHausToCondensed.map q) p (compHausToCondensed.map ιC) m :=
      ⟨by rw [← compHausToCondensed.map_comp, ← compHausToCondensed.map_preimage (p ≫ m)]; rfl⟩
    have := mono_of_mono_fac hsq.fac_right; have := epi_of_epi_fac hsq.fac_left
    have := isIso_of_mono_of_epi hsq.lift; exact ⟨C, hC, asIso hsq.lift, hsq.fac_right⟩
  · rintro ⟨C, hC, e, _⟩; have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    exact (TauCeti.Topos.isQuasicompact_iff_of_iso e.symm).mp (isQuasicompact_compHaus _)

/-- A morphism `i : X ⟶ Y` in `CondensedSet.{u}` is a *closed immersion* if its pullback along
every `S.toCondensed ⟶ Y` is represented over `S.toCondensed` by a closed subset of `S`. -/
def IsClosedCondensedImmersion {X Y : CondensedSet.{u}} (i : X ⟶ Y) : Prop :=
  ∀ (S : CompHaus.{u}) (f : S.toCondensed ⟶ Y), ∃ (C : Set S) (hC : IsClosed C),
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    ∃ e : Limits.pullback f i ≅ (CompHaus.of C).toCondensed, e.hom ≫ compHausToCondensed.map
      (CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩) = Limits.pullback.fst f i

theorem isClosedCondensedImmersion_iff {X Y : CondensedSet.{u}} (i : X ⟶ Y) :
    IsClosedCondensedImmersion i ↔ ∀ (S : CompHaus.{u}) (f : S.toCondensed ⟶ Y),
      ∃ (C : Set S) (hC : IsClosed C),
        have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
        ∃ e : Limits.pullback f i ≅ (CompHaus.of C).toCondensed, e.hom ≫ compHausToCondensed.map
          (CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩) =
            Limits.pullback.fst f i := Iff.rfl

/-- Every closed immersion in `CondensedSet.{u}` is a monomorphism. -/
theorem IsClosedCondensedImmersion.mono {X Y : CondensedSet.{u}} {i : X ⟶ Y}
    (hi : IsClosedCondensedImmersion i) : Mono i := by
  refine ⟨fun {Z} a b hab ↦ compHausHom_ext fun S g ↦ ?_⟩
  let f : S.toCondensed ⟶ Y := g ≫ a ≫ i; obtain ⟨C, hC, _, he⟩ := hi S f
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have : Mono (CompHausLike.ofHom (P := fun _ ↦ True)
      ⟨Subtype.val, continuous_subtype_val⟩ : CompHaus.of C ⟶ S) :=
    (CompHausLike.mono_iff_injective _).mpr Subtype.val_injective
  have : Mono (Limits.pullback.fst f i) := by rw [← he]; exact inferInstance
  let l₁ : S.toCondensed ⟶ Limits.pullback f i :=
    Limits.pullback.lift (𝟙 S.toCondensed) (g ≫ a) (Category.id_comp f)
  let l₂ : S.toCondensed ⟶ Limits.pullback f i := Limits.pullback.lift (𝟙 S.toCondensed)
    (g ≫ b) (by simp only [f, Category.id_comp, Category.assoc, hab])
  have hl : l₁ = l₂ := (cancel_mono (Limits.pullback.fst f i)).mp (by simp [l₁, l₂])
  change g ≫ a = g ≫ b; simpa [l₁, l₂] using congrArg (· ≫ Limits.pullback.snd f i) hl

/-- A morphism in `CondensedSet.{u}` is a closed immersion iff it is a quasicompact mono. -/
theorem isClosedCondensedImmersion_iff_mono_quasicompact {X Y : CondensedSet.{u}} (i : X ⟶ Y) :
    IsClosedCondensedImmersion i ↔ Mono i ∧ TauCeti.Topos.quasicompact i := by
  constructor
  · intro hi; refine ⟨hi.mono, ?_⟩; rw [TauCeti.Topos.quasicompact_iff]
    intro Z W g fst snd sq hZ; obtain ⟨S, p, _⟩ := (isQuasicompact_iff_exists_compHaus_epi Z).mp hZ
    obtain ⟨C, hC, e, _⟩ := hi S (p ≫ g)
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    let q : Limits.pullback (p ≫ g) i ⟶ W := sq.lift (Limits.pullback.fst (p ≫ g) i ≫ p)
      (Limits.pullback.snd (p ≫ g) i) (by simpa [Category.assoc] using Limits.pullback.condition)
    have : Epi q := epi_of_isPullback_of_epi (IsPullback.of_bot
      (by simpa [q] using IsPullback.of_hasPullback (p ≫ g) i) (by simp [q]) sq).flip
    exact isQuasicompact_of_epi q ((TauCeti.Topos.isQuasicompact_iff_of_iso e.symm).mp
      (isQuasicompact_compHaus (CompHaus.of C)))
  · rintro ⟨_, hqc⟩ S f; rw [TauCeti.Topos.quasicompact_iff] at hqc
    exact (isQuasicompact_mono_compHaus_iff_closed (Limits.pullback.fst f i)).mp
      (hqc f _ _ (IsPullback.of_hasPullback f i) (isQuasicompact_compHaus S))

/-- Every isomorphism in `CondensedSet.{u}` is a closed immersion. -/
theorem IsClosedCondensedImmersion.of_isIso {X Y : CondensedSet.{u}} (i : X ⟶ Y) [IsIso i] :
    IsClosedCondensedImmersion i := (isClosedCondensedImmersion_iff_mono_quasicompact i).mpr
  ⟨inferInstance, MorphismProperty.of_isIso _ i⟩

/-- Closed immersions in `CondensedSet.{u}` are stable under base change. -/
theorem IsClosedCondensedImmersion.baseChange {X Y Z W : CondensedSet.{u}}
    {fst : W ⟶ Z} {snd : W ⟶ X} {f : Z ⟶ Y} {i : X ⟶ Y}
    (sq : IsPullback fst snd f i) (hi : IsClosedCondensedImmersion i) :
    IsClosedCondensedImmersion fst := by
  rw [isClosedCondensedImmersion_iff_mono_quasicompact] at hi ⊢; have := hi.1
  exact ⟨sq.mono_fst_of_mono,
    (TauCeti.Topos.quasicompact : MorphismProperty CondensedSet.{u}).of_isPullback sq.flip hi.2⟩

/-- Closed immersions in `CondensedSet.{u}` are stable under composition. -/
theorem IsClosedCondensedImmersion.comp {X Y Z : CondensedSet.{u}} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : IsClosedCondensedImmersion i) (hj : IsClosedCondensedImmersion j) :
    IsClosedCondensedImmersion (i ≫ j) := by
  rw [isClosedCondensedImmersion_iff_mono_quasicompact] at hi hj ⊢; have := hi.1; have := hj.1
  exact ⟨mono_comp i j,
    (TauCeti.Topos.quasicompact : MorphismProperty CondensedSet.{u}).comp_mem i j hi.2 hj.2⟩

/-- The image under `compHausToCondensed` of a monomorphism in `CompHaus.{u}` is a closed
immersion. -/
theorem IsClosedCondensedImmersion.of_compHaus_mono {T S : CompHaus.{u}} (f : T ⟶ S) [Mono f] :
    IsClosedCondensedImmersion (compHausToCondensed.map f) := by
  intro U g; let g₀ : U ⟶ S := compHausToCondensed.preimage g
  have hg₀ : compHausToCondensed.map g₀ = g := compHausToCondensed.map_preimage g
  have hpb : IsPullback (compHausToCondensed.map (Limits.pullback.fst g₀ f))
      (compHausToCondensed.map (Limits.pullback.snd g₀ f)) g (compHausToCondensed.map f) := by
    simpa only [hg₀] using compHausToCondensed.map_isPullback (IsPullback.of_hasPullback g₀ f)
  let iso := (IsPullback.of_hasPullback g (compHausToCondensed.map f)).isoIsPullback _ _ hpb
  let C : Set U := Set.range (Limits.pullback.fst g₀ f)
  have hC : IsClosed C := (isCompact_range (Limits.pullback.fst g₀ f).hom.hom.continuous).isClosed
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let q : Limits.pullback g₀ f ⟶ CompHaus.of C := CompHausLike.ofHom _
    ⟨Set.rangeFactorization (Limits.pullback.fst g₀ f),
      (Limits.pullback.fst g₀ f).hom.hom.continuous.subtype_mk _⟩
  have := CompHausLike.isIso_of_bijective q ⟨fun x y hxy ↦
      (CompHausLike.mono_iff_injective _).mp inferInstance (congrArg Subtype.val hxy),
    Set.rangeFactorization_surjective⟩
  refine ⟨C, hC, iso ≪≫ compHausToCondensed.mapIso (asIso q), ?_⟩
  rw [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, ← compHausToCondensed.map_comp]
  exact show iso.hom ≫ compHausToCondensed.map (Limits.pullback.fst g₀ f) =
    Limits.pullback.fst g (compHausToCondensed.map f) by simp [iso]

/-! ### Quasiseparatedness, closed pullbacks, and stability -/

private noncomputable def compHausProdCondensedIsLimit (S T : CompHaus.{u}) :
    IsLimit (BinaryFan.mk
      (compHausToCondensed.map (CompHausLike.ofHom (P := fun _ ↦ True)
        ⟨Prod.fst, continuous_fst⟩ : CompHaus.of (S × T) ⟶ S))
      (compHausToCondensed.map (CompHausLike.ofHom (P := fun _ ↦ True)
        ⟨Prod.snd, continuous_snd⟩ : CompHaus.of (S × T) ⟶ T))) :=
  let hc : IsLimit (BinaryFan.mk
      (CompHausLike.ofHom (P := fun _ ↦ True) ⟨Prod.fst, continuous_fst⟩ : CompHaus.of (S × T) ⟶ S)
      (CompHausLike.ofHom (P := fun _ ↦ True)
        ⟨Prod.snd, continuous_snd⟩ : CompHaus.of (S × T) ⟶ T)) :=
    BinaryFan.IsLimit.mk _ (fun {W} f g ↦ CompHausLike.ofHom _ ⟨fun w ↦ (f w, g w),
      f.hom.hom.continuous.prodMk g.hom.hom.continuous⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ m hm₁ hm₂ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Prod.ext
        (by simpa using ConcreteCategory.congr_hom hm₁ w)
        (by simpa using ConcreteCategory.congr_hom hm₂ w))
  let hlim := isLimitOfPreserves compHausToCondensed hc
  let cone {W : CondensedSet.{u}} (f : W ⟶ S.toCondensed) (g : W ⟶ T.toCondensed) :
      Cone (pair S T ⋙ compHausToCondensed) :=
    ⟨W, Discrete.natTrans fun | ⟨.left⟩ => f | ⟨.right⟩ => g⟩
  BinaryFan.IsLimit.mk _ (fun f g ↦ hlim.lift (cone f g))
    (fun _ _ ↦ hlim.fac _ ⟨.left⟩) (fun _ _ ↦ hlim.fac _ ⟨.right⟩)
    (fun f g m hm₁ hm₂ ↦ hlim.uniq (cone f g) m fun | ⟨.left⟩ => hm₁ | ⟨.right⟩ => hm₂)

/-- A condensed set `X` is quasiseparated iff for all `S, T : CompHaus.{u}` and
`f : S.toCondensed ⟶ X`, `g : T.toCondensed ⟶ X`, `Limits.pullback f g` is represented over
`S × T` by a closed subset `C ⊆ S × T`. -/
theorem isQuasiseparated_pullbackClosed_compHausiff (X : CondensedSet.{u}) :
    TauCeti.Topos.IsQuasiseparated X ↔
      ∀ (S T : CompHaus.{u}) (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X),
        ∃ (C : Set (S × T)) (hC : IsClosed C),
          have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
          ∃ e : Limits.pullback f g ≅ (CompHaus.of C).toCondensed,
            e.hom ≫ compHausToCondensed.map (CompHausLike.ofHom _ ⟨Prod.fst ∘ Subtype.val,
              continuous_fst.comp continuous_subtype_val⟩) = Limits.pullback.fst f g ∧
            e.hom ≫ compHausToCondensed.map (CompHausLike.ofHom _ ⟨Prod.snd ∘ Subtype.val,
              continuous_snd.comp continuous_subtype_val⟩) = Limits.pullback.snd f g := by
  constructor
  · intro hX S T f g; rw [TauCeti.Topos.isQuasiseparated_iff] at hX
    have hqc := hX f g _ _ (IsPullback.of_hasPullback f g)
      (isQuasicompact_compHaus S) (isQuasicompact_compHaus T)
    let hc := compHausProdCondensedIsLimit S T
    let p₁ : CompHaus.of (S × T) ⟶ S := CompHausLike.ofHom _ ⟨Prod.fst, continuous_fst⟩
    let p₂ : CompHaus.of (S × T) ⟶ T := CompHausLike.ofHom _ ⟨Prod.snd, continuous_snd⟩
    let m := BinaryFan.IsLimit.lift hc (Limits.pullback.fst f g) (Limits.pullback.snd f g)
    have hm₁ : m ≫ compHausToCondensed.map p₁ = Limits.pullback.fst f g :=
      BinaryFan.IsLimit.lift_fst hc _ _
    have hm₂ : m ≫ compHausToCondensed.map p₂ = Limits.pullback.snd f g :=
      BinaryFan.IsLimit.lift_snd hc _ _
    have : Mono m := ⟨fun {Z} a b hab ↦ Limits.pullback.hom_ext
      (by simpa only [Category.assoc, hm₁] using congrArg (· ≫ compHausToCondensed.map p₁) hab)
      (by simpa only [Category.assoc, hm₂] using congrArg (· ≫ compHausToCondensed.map p₂) hab)⟩
    obtain ⟨C, hC, e, he⟩ := (isQuasicompact_mono_compHaus_iff_closed m).mp hqc
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    let ιC : CompHaus.of C ⟶ CompHaus.of (S × T) :=
      CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨C, hC, e, by change e.hom ≫ compHausToCondensed.map (ιC ≫ p₁) = _
                         rw [compHausToCondensed.map_comp, ← Category.assoc, he, hm₁],
      by change e.hom ≫ compHausToCondensed.map (ιC ≫ p₂) = _
         rw [compHausToCondensed.map_comp, ← Category.assoc, he, hm₂]⟩
  · intro h; rw [TauCeti.Topos.isQuasiseparated_iff]; intro Y Z W f g fst snd sq hY hZ
    obtain ⟨S, pY, _⟩ := (isQuasicompact_iff_exists_compHaus_epi Y).mp hY
    obtain ⟨T, pZ, _⟩ := (isQuasicompact_iff_exists_compHaus_epi Z).mp hZ
    obtain ⟨C, hC, e, _⟩ := h S T (pY ≫ f) (pZ ≫ g)
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
    let M := Limits.pullback f (pZ ≫ g)
    let q₁ : Limits.pullback (pY ≫ f) (pZ ≫ g) ⟶ M := Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ pY) (Limits.pullback.snd _ _)
      (by simpa [Category.assoc] using Limits.pullback.condition)
    let q₂ : M ⟶ W := sq.lift (Limits.pullback.fst f (pZ ≫ g))
      (Limits.pullback.snd f (pZ ≫ g) ≫ pZ)
      (by simpa [Category.assoc] using Limits.pullback.condition)
    have : Epi q₁ := epi_of_isPullback_of_epi (IsPullback.of_bot
      (by simpa [q₁] using IsPullback.of_hasPullback (pY ≫ f) (pZ ≫ g))
      (by simp [q₁]) (IsPullback.of_hasPullback f (pZ ≫ g))).flip
    have : Epi q₂ := epi_of_isPullback_of_epi (IsPullback.of_right
      (by simpa [q₂] using IsPullback.of_hasPullback f (pZ ≫ g)) (by simp [q₂]) sq)
    exact isQuasicompact_of_epi (q₁ ≫ q₂) ((TauCeti.Topos.isQuasicompact_iff_of_iso e.symm).mp
      (isQuasicompact_compHaus (CompHaus.of C)))

private abbrev PullbackClosedRepr {X : CondensedSet.{u}} {S T : CompHaus.{u}}
    (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X) (C : Set (S × T)) (hC : IsClosed C) : Prop :=
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let π₁ : CompHaus.of C ⟶ S :=
    CompHausLike.ofHom _ ⟨Prod.fst ∘ Subtype.val, continuous_fst.comp continuous_subtype_val⟩
  let π₂ : CompHaus.of C ⟶ T :=
    CompHausLike.ofHom _ ⟨Prod.snd ∘ Subtype.val, continuous_snd.comp continuous_subtype_val⟩
  ∃ e : Limits.pullback f g ≅ (CompHaus.of C).toCondensed,
    e.hom ≫ compHausToCondensed.map π₁ = Limits.pullback.fst f g ∧
    e.hom ≫ compHausToCondensed.map π₂ = Limits.pullback.snd f g

private lemma pullback_pUnitFiber_eq {X : CondensedSet.{u}} (hX : TauCeti.Topos.IsQuasiseparated X)
    {S T : CompHaus.{u}} (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X) :
    ∃ (C : Set (S × T)) (hC : IsClosed C), C = {p : S × T |
      f.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const p.1⟩ =
      g.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const p.2⟩} ∧
      PullbackClosedRepr f g C hC := by
  obtain ⟨C, hC, e, he₁, he₂⟩ := (isQuasiseparated_pullbackClosed_compHausiff X).mp hX S T f g
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  refine ⟨C, hC, ?_, e, he₁, he₂⟩; ext ⟨s, t⟩; simp only [Set.mem_ofPred_eq]; constructor
  · intro hst; let k : CompHaus.of PUnit.{u + 1} ⟶ CompHaus.of C :=
      CompHausLike.ofHom _ ⟨fun _ ↦ ⟨(s, t), hst⟩, continuous_const⟩
    have h1 : (compHausToCondensed.map k ≫ e.inv) ≫ Limits.pullback.fst f g =
        compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const s) := comp_inv_proj e he₁ k
    have h2 : (compHausToCondensed.map k ≫ e.inv) ≫ Limits.pullback.snd f g =
        compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const t) := comp_inv_proj e he₂ k
    exact (compHaus_map_comp_eq_iff _ _).mp
      (by rw [← h1, Category.assoc, Limits.pullback.condition, ← Category.assoc, h2])
  · intro hst
    let l := Limits.pullback.lift (compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const s))
      (compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const t))
      ((compHaus_map_comp_eq_iff _ _).mpr hst)
    let k : CompHaus.of PUnit.{u + 1} ⟶ CompHaus.of C := compHausToCondensed.preimage (l ≫ e.hom)
    have hk := compHausToCondensed.map_preimage (l ≫ e.hom)
    have proj {A : CompHaus.{u}} {π : CompHaus.of C ⟶ A} {p : Limits.pullback f g ⟶ A.toCondensed}
        (hπ : e.hom ≫ compHausToCondensed.map π = p) {c : CompHaus.of PUnit.{u + 1} ⟶ A}
        (hl : l ≫ p = compHausToCondensed.map c) : k ≫ π = c :=
      compHausToCondensed.map_injective
        (by rw [compHausToCondensed.map_comp, hk, Category.assoc, hπ, hl])
    rw [show (s, t) = (k PUnit.unit).1 from Prod.ext
      (congrArg (fun φ : CompHaus.of PUnit.{u + 1} ⟶ S ↦ φ PUnit.unit)
        (proj he₁ (Limits.pullback.lift_fst _ _ _))).symm
      (congrArg (fun φ : CompHaus.of PUnit.{u + 1} ⟶ T ↦ φ PUnit.unit)
        (proj he₂ (Limits.pullback.lift_snd _ _ _))).symm]
    exact (k PUnit.unit).2

private lemma eq_of_pUnit_eq {X : CondensedSet.{u}} (hX : TauCeti.Topos.IsQuasiseparated X)
    {S T U : CompHaus.{u}} {f : S.toCondensed ⟶ X} {g : T.toCondensed ⟶ X} (a : U ⟶ S) (b : U ⟶ T)
    (hpt : ∀ u : U,
      f.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const (a u)⟩ =
      g.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const (b u)⟩) :
    compHausToCondensed.map a ≫ f = compHausToCondensed.map b ≫ g := by
  obtain ⟨C, hC, heq, e, he₁, he₂⟩ := pullback_pUnitFiber_eq hX f g
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hsub : ∀ u : U, (a u, b u) ∈ C := fun u ↦ by rw [heq]; exact hpt u
  let k : U ⟶ CompHaus.of C := CompHausLike.ofHom _ ⟨fun u ↦ ⟨(a u, b u), hsub u⟩,
    (a.hom.hom.continuous.prodMk b.hom.hom.continuous).subtype_mk hsub⟩
  have hl₁ : (compHausToCondensed.map k ≫ e.inv) ≫ Limits.pullback.fst f g =
      compHausToCondensed.map a := comp_inv_proj e he₁ k
  have hl₂ : (compHausToCondensed.map k ≫ e.inv) ≫ Limits.pullback.snd f g =
      compHausToCondensed.map b := comp_inv_proj e he₂ k
  rw [← hl₁, Category.assoc, Limits.pullback.condition, ← Category.assoc, hl₂]

/-- For quasiseparated `X`, the `PUnit`-fiber locus of `(f, g)` is closed in `S × T`. -/
theorem isClosed_pUnitFiber_of_isQuasiseparated {X : CondensedSet.{u}}
    (hX : TauCeti.Topos.IsQuasiseparated X) {S T : CompHaus.{u}}
    (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X) : IsClosed {p : S × T |
      f.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const p.1⟩ =
      g.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const p.2⟩} := by
  obtain ⟨C, hC, heq, _⟩ := pullback_pUnitFiber_eq hX f g; rwa [← heq]

/-- For every quasiseparated condensed set `X`, `CondensedSet.topCatAdjunctionUnit X` is a mono. -/
theorem mono_topCatAdjunctionUnit_of_isQuasiseparated {X : CondensedSet.{u}}
    (hX : TauCeti.Topos.IsQuasiseparated X) : Mono (CondensedSet.topCatAdjunctionUnit X) := by
  have hmono_app : ∀ S : CompHaus.{u}ᵒᵖ,
      Mono ((CondensedSet.topCatAdjunctionUnit X).hom.app S) := fun ⟨S⟩ ↦ by
    rw [mono_iff_injective]; intro x₁ x₂ hx
    have hpt : ∀ s : S, X.obj.map ((CompHaus.of PUnit.{u + 1}).const s).op x₁ =
        X.obj.map ((CompHaus.of PUnit.{u + 1}).const s).op x₂ := fun s ↦
      congrArg (fun (φ : @ContinuousMap S.toTop (X.toTopCat : Type _) _ X.toTopCat.str) ↦
        @ContinuousMap.toFun _ _ _ X.toTopCat.str φ s) hx
    exact compHausYonedaEquiv.symm.injective (by
      simpa using eq_of_pUnit_eq hX (f := compHausYonedaEquiv.symm x₁)
        (g := compHausYonedaEquiv.symm x₂) (𝟙 S) (𝟙 S) fun s ↦ by
          rw [← map_compHausYonedaEquiv _, ← map_compHausYonedaEquiv _,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]; simpa using hpt s)
  have : Mono (CondensedSet.topCatAdjunctionUnit X).hom := NatTrans.mono_of_mono_app _
  exact toPresheaf.mono_of_mono_map this

/-- Any subobject (domain of a monomorphism) of a quasiseparated condensed set is quasiseparated. -/
theorem isQuasiseparated_of_mono {X Y : CondensedSet.{u}} (m : X ⟶ Y) [Mono m]
    (hY : TauCeti.Topos.IsQuasiseparated Y) : TauCeti.Topos.IsQuasiseparated X := by
  rw [TauCeti.Topos.isQuasiseparated_iff] at hY ⊢; intro A B W f g fst snd sq hA hB
  refine hY (f ≫ m) (g ≫ m) fst snd ⟨⟨by rw [← Category.assoc, ← Category.assoc, sq.w]⟩, ⟨{
    lift := fun s ↦ sq.lift (PullbackCone.fst s) (PullbackCone.snd s)
      (by rw [← cancel_mono m]; simpa [Category.assoc] using PullbackCone.condition s)
    fac := fun s j ↦ by
      rcases j with _ | _ | _ <;> first | exact sq.lift_fst _ _ _ | exact sq.lift_snd _ _ _ |
        (dsimp; rw [← Category.assoc, sq.lift_fst]; exact s.w WalkingCospan.Hom.inl)
    uniq := fun s m' hm' ↦ sq.hom_ext
      (by simpa using hm' WalkingCospan.left) (by simpa using hm' WalkingCospan.right) }⟩⟩ hA hB

private lemma pullback_iso_compHaus_of_iff {X : CondensedSet.{u}} {S T : CompHaus.{u}}
    (f : S.toCondensed ⟶ X) (g : T.toCondensed ⟶ X) (C : Set (S × T)) (hC : IsClosed C)
    (hcompat : ∀ (U : CompHaus.{u}) (a : U ⟶ S) (b : U ⟶ T),
      (f.hom.app ⟨U⟩ ⟨a⟩ = g.hom.app ⟨U⟩ ⟨b⟩) ↔ (∀ u : U, (a u, b u) ∈ C)) :
    PullbackClosedRepr f g C hC := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact; let P := Limits.pullback f g
  let ιC₁ : CompHaus.of C ⟶ S := CompHausLike.ofHom _
    ⟨Prod.fst ∘ Subtype.val, continuous_fst.comp continuous_subtype_val⟩
  let ιC₂ : CompHaus.of C ⟶ T := CompHausLike.ofHom _
    ⟨Prod.snd ∘ Subtype.val, continuous_snd.comp continuous_subtype_val⟩
  let pre {A : CompHaus.{u}} (π : P ⟶ A.toCondensed) {U : CompHaus.{u}} (q : U.toCondensed ⟶ P) :=
    compHausToCondensed.preimage (q ≫ π)
  let preA {U : CompHaus.{u}} (q : U.toCondensed ⟶ P) := pre (Limits.pullback.fst f g) q
  let preB {U : CompHaus.{u}} (q : U.toCondensed ⟶ P) := pre (Limits.pullback.snd f g) q
  have hpreAB {U : CompHaus.{u}} (q : U.toCondensed ⟶ P) : ∀ u : U, (preA q u, preB q u) ∈ C :=
    (hcompat U (preA q) (preB q)).mp ((compHaus_map_comp_eq_iff _ _).mp (by
      simp only [preA, preB, pre, compHausToCondensed.map_preimage, Category.assoc,
        Limits.pullback.condition]))
  let liftC {U : CompHaus.{u}} (q : U.toCondensed ⟶ P) : U ⟶ CompHaus.of C :=
    CompHausLike.ofHom _ ⟨fun u ↦ ⟨(preA q u, preB q u), hpreAB q u⟩,
      ((preA q).hom.hom.continuous.prodMk (preB q).hom.hom.continuous).subtype_mk (hpreAB q)⟩
  have hpre_comp {A : CompHaus.{u}} (π : P ⟶ A.toCondensed) {U V : CompHaus.{u}}
      (q₁ : U.toCondensed ⟶ P) (q₂ : V.toCondensed ⟶ P) (u : U ⟶ V)
      (hq : q₁ = compHausToCondensed.map u ≫ q₂) : pre π q₁ = u ≫ pre π q₂ :=
    compHausToCondensed.map_injective (by rw [compHausToCondensed.map_comp,
      compHausToCondensed.map_preimage, compHausToCondensed.map_preimage, hq, Category.assoc])
  let φ : P ⟶ (CompHaus.of C).toCondensed := ⟨{
    app := fun ⟨U⟩ ↦ TypeCat.ofHom fun p ↦ ⟨liftC (compHausYonedaEquiv.symm p)⟩
    naturality := fun ⟨U⟩ ⟨U'⟩ u ↦ by
      ext p; let q := compHausYonedaEquiv.symm p
      have hq' := (compHausYonedaEquiv_symm_comp_left u.unop p).symm
      have hc_eq : liftC (compHausYonedaEquiv.symm (P.obj.map u p)) = u.unop ≫ liftC q :=
        ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext
          (ConcreteCategory.congr_hom (hpre_comp _ _ q u.unop hq') x)
          (ConcreteCategory.congr_hom (hpre_comp _ _ q u.unop hq') x))
      have hnat := compHausYonedaEquiv_naturality (compHausToCondensed.map (liftC q)) u.unop
      rw [← compHausToCondensed.map_comp] at hnat
      change ⟨liftC (compHausYonedaEquiv.symm (P.obj.map u p))⟩ =
        ((CompHaus.of C).toCondensed.obj.map u) ⟨liftC q⟩
      rw [hc_eq]; exact hnat.symm }⟩
  have hφ_comp {U : CompHaus.{u}} (q : U.toCondensed ⟶ P) :
      q ≫ φ = compHausToCondensed.map (liftC q) := by
    apply compHausYonedaEquiv.injective; rw [compHausYonedaEquiv_comp]
    change ⟨liftC (compHausYonedaEquiv.symm (compHausYonedaEquiv q))⟩ =
      compHausYonedaEquiv (compHausToCondensed.map (liftC q))
    rw [compHausYonedaEquiv.symm_apply_apply]; rfl
  let ψ : (CompHaus.of C).toCondensed ⟶ P := Limits.pullback.lift (compHausToCondensed.map ιC₁)
    (compHausToCondensed.map ιC₂)
    (compHausYonedaEquiv.injective ((hcompat (CompHaus.of C) ιC₁ ιC₂).mpr fun c ↦ c.2))
  have hproj {A : CompHaus.{u}} (π : P ⟶ A.toCondensed) (a : CompHaus.of C ⟶ A)
      (h : ∀ {U : CompHaus.{u}} (q : U.toCondensed ⟶ P), liftC q ≫ a = pre π q) :
      φ ≫ compHausToCondensed.map a = π := compHausHom_ext fun U q ↦ by
    rw [← Category.assoc, hφ_comp q, ← compHausToCondensed.map_comp, h q,
      compHausToCondensed.map_preimage]
  have hφψ : φ ≫ ψ = 𝟙 P := Limits.pullback.hom_ext
    (by rw [Category.assoc, Limits.pullback.lift_fst, hproj _ ιC₁ fun _ ↦ rfl, Category.id_comp])
    (by rw [Category.assoc, Limits.pullback.lift_snd, hproj _ ιC₂ fun _ ↦ rfl, Category.id_comp])
  have hp {A : CompHaus.{u}} (π : P ⟶ A.toCondensed) (a : CompHaus.of C ⟶ A)
      (hψπ : ψ ≫ π = compHausToCondensed.map a) : pre π ψ = a :=
    compHausToCondensed.map_injective (by rw [compHausToCondensed.map_preimage, hψπ])
  have hψφ : ψ ≫ φ = 𝟙 (CompHaus.of C).toCondensed := by
    rw [hφ_comp ψ, ← compHausToCondensed.map_id]; congr 1
    exact ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext (Prod.ext
      (ConcreteCategory.congr_hom (hp _ ιC₁ (Limits.pullback.lift_fst _ _ _)) c)
      (ConcreteCategory.congr_hom (hp _ ιC₂ (Limits.pullback.lift_snd _ _ _)) c))
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, hproj _ ιC₁ fun _ ↦ rfl, hproj _ ιC₂ fun _ ↦ rfl⟩

/-- Quasiseparated condensed sets are closed under arbitrary limits. -/
theorem isQuasiseparated_limit {J : Type w} [Category.{w'} J] (F : J ⥤ CondensedSet.{u})
    [HasLimit F] (hF : ∀ j, TauCeti.Topos.IsQuasiseparated (F.obj j)) :
    TauCeti.Topos.IsQuasiseparated (Limits.limit F) := by
  rw [isQuasiseparated_pullbackClosed_compHausiff]; intro S T f g
  let C : Set (S × T) := ⋂ j, {p : S × T | (f ≫ Limits.limit.π F j).hom.app
      ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const p.1⟩ =
    (g ≫ Limits.limit.π F j).hom.app ⟨CompHaus.of PUnit.{u + 1}⟩
      ⟨(CompHaus.of PUnit.{u + 1}).const p.2⟩}
  have hC : IsClosed C := isClosed_iInter fun j ↦
    isClosed_pUnitFiber_of_isQuasiseparated (hF j) (f ≫ Limits.limit.π F j) (g ≫ Limits.limit.π F j)
  refine ⟨C, hC, pullback_iso_compHaus_of_iff f g C hC fun U a b ↦ ⟨fun hab u ↦ ?_, fun hu ↦ ?_⟩⟩
  · rw [Set.mem_iInter]; intro j
    refine (compHaus_map_comp_eq_iff ((CompHaus.of PUnit.{u + 1}).const u ≫ a)
      ((CompHaus.of PUnit.{u + 1}).const u ≫ b)).mp ?_
    simp only [compHausToCondensed.map_comp, Category.assoc]
    rw [← Category.assoc _ f, ← Category.assoc _ g, (compHaus_map_comp_eq_iff a b).mpr hab,
      Category.assoc]
  · refine (compHaus_map_comp_eq_iff a b).mp (Limits.limit.hom_ext fun j ↦ ?_)
    simpa [Category.assoc] using eq_of_pUnit_eq (hF j) a b fun u ↦ Set.mem_iInter.mp (hu u) j

/-- The condensed set associated to any Hausdorff topological space is quasiseparated. -/
theorem isQuasiseparated_topCatToCondensedSet_of_t2 (Y : TopCat.{u + 1}) [T2Space Y] :
    TauCeti.Topos.IsQuasiseparated Y.toCondensedSet := by
  rw [isQuasiseparated_pullbackClosed_compHausiff]; intro S T f g
  let f₀ : C(S, Y) := f.hom.app ⟨S⟩ ⟨𝟙 S⟩; let g₀ : C(T, Y) := g.hom.app ⟨T⟩ ⟨𝟙 T⟩
  have happ {A U : CompHaus.{u}} (φ : A.toCondensed ⟶ Y.toCondensedSet) (a : U ⟶ A) :
      φ.hom.app ⟨U⟩ ⟨a⟩ = (φ.hom.app ⟨A⟩ ⟨𝟙 A⟩).comp a.hom.hom :=
    NatTrans.naturality_apply φ.hom a.op ⟨𝟙 A⟩
  let C : Set (S × T) := {p : S × T | f₀ p.1 = g₀ p.2}
  have hC : IsClosed C :=
    isClosed_eq (f₀.continuous.comp continuous_fst) (g₀.continuous.comp continuous_snd)
  refine ⟨C, hC, pullback_iso_compHaus_of_iff f g C hC fun U a b ↦ ?_⟩; rw [happ f a, happ g b]
  exact ⟨fun h u ↦ congrArg (fun k : C(U, Y) ↦ k u) h, fun h ↦ ContinuousMap.ext h⟩

private def compHausToCondensedIsoTopCat (S : CompHaus.{u}) :
    S.toCondensed ≅ (TopCat.of (ULift.{u + 1} S)).toCondensedSet where
  hom := ⟨{ app := fun ⟨_⟩ ↦ TypeCat.ofHom fun ⟨f⟩ ↦
    ContinuousMap.comp ⟨ULift.up, continuous_uliftUp⟩ f.hom.hom, naturality := fun _ _ _ ↦ rfl }⟩
  inv := ⟨{ app := fun ⟨T⟩ ↦ TypeCat.ofHom fun g ↦ let g' : C(T.toTop, ULift.{u + 1} S) := g
              ⟨CompHausLike.ofHom _ ⟨fun t ↦ (g' t).down, continuous_uliftDown.comp g'.continuous⟩⟩
            naturality := fun _ _ _ ↦ rfl }⟩
  hom_inv_id := rfl; inv_hom_id := rfl

/-- Every condensed set represented by a compact Hausdorff space is quasiseparated. -/
theorem isQuasiseparated_compHaus (S : CompHaus.{u}) :
    TauCeti.Topos.IsQuasiseparated S.toCondensed :=
  have : T2Space (TopCat.of (ULift.{u + 1} S)) := Homeomorph.ulift.symm.t2Space
  isQuasiseparated_of_mono (compHausToCondensedIsoTopCat S).hom
    (isQuasiseparated_topCatToCondensedSet_of_t2 _)

/-- Every discrete condensed set `(Condensed.discrete (Type (u + 1))).obj A` is quasiseparated. -/
theorem isQuasiseparated_discrete (A : Type (u + 1)) :
    TauCeti.Topos.IsQuasiseparated ((Condensed.discrete (Type (u + 1))).obj A) :=
  isQuasiseparated_of_mono ((CondensedSet.LocallyConstant.iso.app A).symm ≪≫
    (CompHausLike.LocallyConstant.functorIso _ _).app A).hom
    (isQuasiseparated_topCatToCondensedSet_of_t2 _)

/-! ### QCQS condensed sets, closed quotients, and equivalence with `CompHaus` -/

/-- A condensed set is *quasicompact and quasiseparated* (`qcqs`) if it satisfies both
`TauCeti.Topos.IsQuasicompact` and `TauCeti.Topos.IsQuasiseparated`. -/
def IsQcqs (X : CondensedSet.{u}) : Prop :=
  TauCeti.Topos.IsQuasicompact X ∧ TauCeti.Topos.IsQuasiseparated X

@[simp] theorem isQcqs_iff (X : CondensedSet.{u}) :
    IsQcqs X ↔ TauCeti.Topos.IsQuasicompact X ∧ TauCeti.Topos.IsQuasiseparated X := Iff.rfl

theorem isQcqs_def (X : CondensedSet.{u}) : IsQcqs X =
    (TauCeti.Topos.IsQuasicompact X ∧ TauCeti.Topos.IsQuasiseparated X) := propext (isQcqs_iff X)

/-- The full subcategory of quasicompact quasiseparated condensed sets. -/
abbrev QcqsCondensedSet : Type (u + 2) :=
  ObjectProperty.FullSubcategory (IsQcqs : ObjectProperty CondensedSet.{u})

/-- The quotient map `Quotient.mk r` from a compact Hausdorff space by a closed equivalence
relation is a closed map. -/
theorem isClosedMap_quotient_mk_of_isClosed {S : CompHaus.{u}} (r : Setoid S)
    (hr : IsClosed {p : S × S | r p.1 p.2}) : IsClosedMap (Quotient.mk r) := by
  intro F hF; rw [isClosed_coinduced]; change IsClosed (Quotient.mk r ⁻¹' (Quotient.mk r '' F))
  rw [show Quotient.mk r ⁻¹' (Quotient.mk r '' F) =
      Prod.snd '' ({p : S × S | r p.1 p.2} ∩ (F ×ˢ Set.univ)) by
    ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, and_true, Prod.exists]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, y, ⟨Quotient.exact hxy, hx⟩, rfl⟩,
      fun ⟨x, _, ⟨hxy, hx⟩, hy⟩ ↦ ⟨x, hx, Quotient.sound (hy ▸ hxy)⟩⟩]
  exact ((hr.inter (hF.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

/-- The quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient_of_isClosed {S : CompHaus.{u}} (r : Setoid S)
    (hr : IsClosed {p : S × S | r p.1 p.2}) : T2Space (Quotient r) := by
  have hclosed_mk := isClosedMap_quotient_mk_of_isClosed r hr; refine ⟨fun {x y} hxy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective x; obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
  have hfib (c : S) : IsClosed (Quotient.mk r ⁻¹' {Quotient.mk r c}) := by
    rw [show Quotient.mk r ⁻¹' {Quotient.mk r c} = (fun s : S ↦ (c, s)) ⁻¹'
      {p : S × S | r p.1 p.2} from Set.ext fun s ↦ ⟨fun h ↦ Quotient.exact h.symm,
        fun h ↦ Quotient.sound (r.symm h)⟩]
    exact hr.preimage (continuous_const.prodMk continuous_id)
  have hdisj : Disjoint (Quotient.mk r ⁻¹' {Quotient.mk r a})
      (Quotient.mk r ⁻¹' {Quotient.mk r b}) :=
    Set.disjoint_left.mpr fun s hsa hsb ↦ hxy (hsa.symm.trans hsb)
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.mp
    (separatedNhds_iff_disjoint.mp (normal_separation (hfib a) (hfib b) hdisj))
  obtain ⟨U, hUo, hUsub, hUs⟩ := mem_nhdsSet_iff_exists.mp hs
  obtain ⟨V, hVo, hVsub, hVt⟩ := mem_nhdsSet_iff_exists.mp ht
  refine ⟨(Quotient.mk r '' Uᶜ)ᶜ, (Quotient.mk r '' Vᶜ)ᶜ,
    (hclosed_mk _ hUo.isClosed_compl).isOpen_compl, (hclosed_mk _ hVo.isClosed_compl).isOpen_compl,
    fun ⟨_, hsU, hs'⟩ ↦ hsU (hUsub hs'), fun ⟨_, hsV, hs'⟩ ↦ hsV (hVsub hs'), ?_⟩
  rw [Set.disjoint_left]; intro z hzU hzV; obtain ⟨s', rfl⟩ := Quotient.mk_surjective z
  exact Set.disjoint_left.mp (hst.mono hUs hVt)
    (by_contra fun hc ↦ hzU ⟨s', hc, rfl⟩) (by_contra fun hc ↦ hzV ⟨s', hc, rfl⟩)

private theorem exists_iso_compHaus_of_isQcqs {X : CondensedSet.{u}} (hX : IsQcqs X) :
    ∃ Q : CompHaus.{u}, Nonempty (X ≅ Q.toCondensed) := by
  obtain ⟨S, p, _⟩ := (isQuasicompact_iff_exists_compHaus_epi X).mp hX.1
  let P (s : S) := p.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const s⟩
  let r : Setoid S := ⟨fun s₁ s₂ ↦ P s₁ = P s₂, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
  have hr : IsClosed {q : S × S | r q.1 q.2} := isClosed_pUnitFiber_of_isQuasiseparated hX.2 p p
  have : T2Space (Quotient r) := t2Space_quotient_of_isClosed r hr
  have : CompactSpace (Quotient r) := Quotient.compactSpace
  let Q : CompHaus.{u} := CompHaus.of (Quotient r)
  let q : S ⟶ Q := CompHausLike.ofHom _ ⟨Quotient.mk r, continuous_quotient_mk'⟩
  have : Epi q := (CompHaus.epi_iff_surjective q).mpr Quotient.mk_surjective
  have : EffectiveEpi p := (regularEpiOfEpi p).effectiveEpi
  have : EffectiveEpi (compHausToCondensed.map q) := (regularEpiOfEpi _).effectiveEpi
  let φ : Q.toCondensed ⟶ X := EffectiveEpi.desc (compHausToCondensed.map q) p fun {Z} g₁ g₂ hg ↦
    compHausHom_ext fun U k ↦ by
      let a := compHausToCondensed.preimage (k ≫ g₁)
      let b := compHausToCondensed.preimage (k ≫ g₂)
      have ha := compHausToCondensed.map_preimage (k ≫ g₁)
      have hb := compHausToCondensed.map_preimage (k ≫ g₂)
      have hab : a ≫ q = b ≫ q := compHausToCondensed.map_injective (by
        rw [compHausToCondensed.map_comp, compHausToCondensed.map_comp, ha, hb,
          Category.assoc, Category.assoc, hg])
      rw [← Category.assoc, ← Category.assoc, ← ha, ← hb]
      exact eq_of_pUnit_eq hX.2 a b fun u ↦ Quotient.exact (ConcreteCategory.congr_hom hab u)
  let ψ : X ⟶ Q.toCondensed := EffectiveEpi.desc p (compHausToCondensed.map q) fun {Z} g₁ g₂ hg ↦
    compHausHom_ext fun U k ↦ by
      let a := compHausToCondensed.preimage (k ≫ g₁)
      let b := compHausToCondensed.preimage (k ≫ g₂)
      have ha := compHausToCondensed.map_preimage (k ≫ g₁)
      have hb := compHausToCondensed.map_preimage (k ≫ g₂)
      have hab : a ≫ q = b ≫ q := ConcreteCategory.hom_ext _ _ fun u ↦ Quotient.sound
        ((compHaus_map_comp_eq_iff ((CompHaus.of PUnit.{u + 1}).const u ≫ a)
          ((CompHaus.of PUnit.{u + 1}).const u ≫ b)).mp (by
            simp only [compHausToCondensed.map_comp, Category.assoc]
            rw [ha, hb, Category.assoc, Category.assoc, hg]))
      rw [← Category.assoc, ← Category.assoc, ← ha, ← hb,
        ← compHausToCondensed.map_comp, ← compHausToCondensed.map_comp, hab]
  exact ⟨Q, ⟨⟨ψ, φ, (cancel_epi p).mp (by rw [← Category.assoc, EffectiveEpi.fac,
      EffectiveEpi.fac, Category.comp_id]), (cancel_epi (compHausToCondensed.map q)).mp
    (by rw [← Category.assoc, EffectiveEpi.fac, EffectiveEpi.fac, Category.comp_id])⟩⟩⟩

private noncomputable abbrev compHausToQcqs : CompHaus.{u} ⥤ QcqsCondensedSet.{u} :=
  ObjectProperty.lift IsQcqs compHausToCondensed
    fun S ↦ ⟨isQuasicompact_compHaus S, isQuasiseparated_compHaus S⟩

/-- The full subcategory of `qcqs` condensed sets is equivalent to `CompHaus.{u}`. -/
noncomputable def qcqsCondensedSetEquivCompHaus :
    QcqsCondensedSet.{u} ≌ CompHaus.{u} :=
  have : compHausToQcqs.{u}.Full := ⟨fun f ↦ ⟨compHausToCondensed.preimage f.hom,
    ObjectProperty.hom_ext _ (compHausToCondensed.map_preimage f.hom)⟩⟩
  have : compHausToQcqs.{u}.Faithful :=
    ⟨fun h ↦ compHausToCondensed.map_injective (congrArg (fun k ↦ k.hom) h)⟩
  have : compHausToQcqs.{u}.EssSurj := ⟨fun X ↦
    let ⟨Q, ⟨e⟩⟩ := exists_iso_compHaus_of_isQcqs X.property
    ⟨Q, ⟨ObjectProperty.isoMk IsQcqs e.symm⟩⟩⟩
  have : compHausToQcqs.{u}.IsEquivalence := {}; compHausToQcqs.asEquivalence.symm

/-- The Yoneda embedding restricts to an equivalence between `CompHaus.{u}` and
`QcqsCondensedSet.{u}` (realized by `qcqsCondensedSetEquivCompHaus`). -/
theorem qcqsCondensedSet_equivCompactHausdorffSpace :
    (∀ (K₁ K₂ : CompHaus.{u}), Function.Bijective
      (qcqsCondensedSetEquivCompHaus.{u}.inverse.map (X := K₁) (Y := K₂))) ∧
    (∀ (X : QcqsCondensedSet.{u}), ∃ (K : CompHaus.{u}),
      Nonempty (qcqsCondensedSetEquivCompHaus.{u}.inverse.obj K ≅ X)) :=
  ⟨fun _ _ ↦ ⟨fun _ _ h ↦ qcqsCondensedSetEquivCompHaus.inverse.map_injective h,
    fun f ↦ ⟨qcqsCondensedSetEquivCompHaus.inverse.preimage f,
      qcqsCondensedSetEquivCompHaus.inverse.map_preimage f⟩⟩,
    fun X ↦ ⟨qcqsCondensedSetEquivCompHaus.functor.obj X,
      ⟨(qcqsCondensedSetEquivCompHaus.unitIso.app X).symm⟩⟩⟩

private theorem uCompactlyGeneratedSpace_ulift_compHaus (S : CompHaus.{u}) :
    UCompactlyGeneratedSpace.{u} (ULift.{u + 1} S) :=
  uCompactlyGeneratedSpace_of_continuous_maps fun {Y} _ f h ↦ by
    simpa [Function.comp_def] using (h S ⟨ULift.up, continuous_uliftUp⟩).comp continuous_uliftDown

private lemma homeo_toTopCat_of_isQcqs {X : CondensedSet.{u}} (hX : IsQcqs X) :
    ∃ Q : CompHaus.{u}, Nonempty ((condensedSetToTopCat.obj X) ≃ₜ ULift.{u + 1} Q) := by
  obtain ⟨Q, ⟨e⟩⟩ := exists_iso_compHaus_of_isQcqs hX
  have : UCompactlyGeneratedSpace.{u} (TopCat.of (ULift.{u + 1} Q)) :=
    uCompactlyGeneratedSpace_ulift_compHaus Q
  exact ⟨Q, ⟨(TopCat.homeoOfIso (condensedSetToTopCat.mapIso (e ≪≫
    compHausToCondensedIsoTopCat Q))).trans
      (CondensedSet.compactlyGeneratedAdjunctionCounitHomeo (TopCat.of (ULift.{u + 1} Q)))⟩⟩

/-- `condensedSetToTopCat.obj X` is compact for any `qcqs` condensed set `X`. -/
theorem compactSpace_toTopCat_of_isQcqs {X : CondensedSet.{u}} (hX : IsQcqs X) :
    CompactSpace (condensedSetToTopCat.obj X) :=
  let ⟨Q, ⟨h⟩⟩ := homeo_toTopCat_of_isQcqs hX
  have : CompactSpace (ULift.{u + 1} Q) := Homeomorph.ulift.symm.compactSpace; h.symm.compactSpace

/-- `condensedSetToTopCat.obj X` is Hausdorff for any `qcqs` condensed set `X`. -/
theorem t2Space_toTopCat_of_isQcqs {X : CondensedSet.{u}} (hX : IsQcqs X) :
    T2Space (condensedSetToTopCat.obj X) :=
  let ⟨Q, ⟨h⟩⟩ := homeo_toTopCat_of_isQcqs hX
  have : T2Space (ULift.{u + 1} Q) := Homeomorph.ulift.symm.t2Space; h.symm.t2Space

/-- For any `qcqs` condensed set `X`, `CondensedSet.topCatAdjunctionUnit X` is an isomorphism. -/
theorem isIso_topCatAdjunctionUnit_of_isQcqs {X : CondensedSet.{u}} (hX : IsQcqs X) :
    IsIso (CondensedSet.topCatAdjunctionUnit X) := by
  obtain ⟨Q, ⟨e⟩⟩ := exists_iso_compHaus_of_isQcqs hX
  let Y : TopCat.{u + 1} := TopCat.of (ULift.{u + 1} Q); let adj := CondensedSet.topCatAdjunction
  have : UCompactlyGeneratedSpace.{u} Y := uCompactlyGeneratedSpace_ulift_compHaus Q
  have : IsIso (adj.counit.app Y) :=
    (TopCat.isoOfHomeo (CondensedSet.compactlyGeneratedAdjunctionCounitHomeo Y)).isIso_hom
  have : IsIso (topCatToCondensedSet.map (adj.counit.app Y)) := Functor.map_isIso _ _
  have hunit_eq : adj.unit.app (topCatToCondensedSet.obj Y) =
      inv (topCatToCondensedSet.map (adj.counit.app Y)) := by
    rw [← Category.id_comp (inv _)]; dsimp only [Functor.id_obj]
    rw [← adj.right_triangle_components Y, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : IsIso (adj.unit.app (topCatToCondensedSet.obj Y)) := by rw [hunit_eq]; infer_instance
  let iso : X ≅ topCatToCondensedSet.obj Y := e ≪≫ compHausToCondensedIsoTopCat Q
  have : IsIso ((condensedSetToTopCat ⋙ topCatToCondensedSet).map iso.hom) :=
    Functor.map_isIso _ iso.hom
  change IsIso (adj.unit.app X)
  rw [show adj.unit.app X = (iso.hom ≫ adj.unit.app (topCatToCondensedSet.obj Y)) ≫
      inv ((condensedSetToTopCat ⋙ topCatToCondensedSet).map iso.hom) from
    (IsIso.eq_comp_inv _).mpr (adj.unit.naturality iso.hom).symm]
  infer_instance

/-! ### Filtered colimits of quasiseparated condensed sets and QCQS exhaustion -/

private lemma filteredPreservesTerminal {J : Type w} [Category.{w'} J] [IsFiltered J]
    (F : J ⥤ CondensedSet.{u}) {c : Cocone (F ⋙ toPresheaf)} (hcS : ∀ S : CompHaus.{u}ᵒᵖ,
      IsColimit (((evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj S).mapCocone c)) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) c.pt := by
  have hU (j : J) : Unique ((F.obj j).obj.obj (⊤_ CompHaus.{u}ᵒᵖ)) :=
    Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (F.obj j).obj _ terminalIsTerminal)
  have : Nonempty (c.pt.obj (⊤_ CompHaus.{u}ᵒᵖ)) :=
    ⟨(c.ι.app IsFiltered.nonempty.some).app _ (hU _).default⟩
  have : Subsingleton (c.pt.obj (⊤_ CompHaus.{u}ᵒᵖ)) := ⟨fun x y ↦ by
    obtain ⟨j, x', y', rfl, rfl⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ (hcS (⊤_ _)) x y
    rw [(hU j).uniq x', (hU j).uniq y']⟩
  have : Unique (⊤_ Type (u + 1)) := Types.isTerminalEquivUnique _ terminalIsTerminal
  have : IsIso (terminalComparison c.pt) := (isIso_iff_bijective _).mpr
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ y⟩⟩
  have := preservesTerminal_of_isIso c.pt (terminalComparison c.pt)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal c.pt

/-- Pointwise filtered colimits of sheaves in `CondensedSet.{u}` are sheaves, so
`sheafToPresheaf` creates filtered colimits. -/
@[instance_reducible]
noncomputable def createsColimitFilteredSheafToPresheaf {J : Type w} [Category.{w'} J]
    [IsFiltered J] [HasColimitsOfShape J (Type (u + 1))] (F : J ⥤ CondensedSet.{u}) :
    CreatesColimit F (sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1))) := by
  refine Sheaf.createsColimitOfIsSheaf F fun c hc ↦ ?_
  have : HasFiniteProducts CompHaus.{u}ᵒᵖ := hasFiniteProducts_of_has_binary_and_terminal
  rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
  let hcS (S) := isColimitOfPreserves ((evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj S) hc
  have hc_nat {j : J} {S T : CompHaus.{u}ᵒᵖ} (φ : S ⟶ T) (z : (F.obj j).obj.obj S) :
      (c.ι.app j).app T ((F.obj j).obj.map φ z) = c.pt.map φ ((c.ι.app j).app S z) :=
    NatTrans.naturality_apply (c.ι.app j) φ z
  have hc_w {j k : J} (u : j ⟶ k) (S) (z : (F.obj j).obj.obj S) :
      (c.ι.app k).app S ((F.map u).hom.app S z) = (c.ι.app j).app S z :=
    congrArg (fun η ↦ η.app S z) (c.w u)
  have hbin : PreservesLimitsOfShape (Discrete WalkingPair) c.pt := by
    refine preservesBinaryProducts_of_isIso_prodComparison c.pt (i := fun {A B} ↦ ?_)
    let Φ (P : CompHaus.{u}ᵒᵖ ⥤ Type (u + 1)) :=
      prodComparison P A B ≫ (Types.binaryProductIso (P.obj A) (P.obj B)).hom
    have phi_fst (P : CompHaus.{u}ᵒᵖ ⥤ Type (u + 1)) (x) : (Φ P x).1 = P.map Limits.prod.fst x :=
      congrArg (fun φ : P.obj (A ⨯ B) ⟶ P.obj A ↦ φ x)
        (show Φ P ≫ TypeCat.ofHom Prod.fst = P.map Limits.prod.fst by
          dsimp [Φ]; rw [Category.assoc, Types.binaryProductIso_hom_comp_fst, prodComparison_fst])
    have phi_snd (P : CompHaus.{u}ᵒᵖ ⥤ Type (u + 1)) (x) : (Φ P x).2 = P.map Limits.prod.snd x :=
      congrArg (fun φ : P.obj (A ⨯ B) ⟶ P.obj B ↦ φ x)
        (show Φ P ≫ TypeCat.ofHom Prod.snd = P.map Limits.prod.snd by
          dsimp [Φ]; rw [Category.assoc, Types.binaryProductIso_hom_comp_snd, prodComparison_snd])
    have hbij_j (j : J) : Function.Bijective (Φ (F.obj j).obj) :=
      (isIso_iff_bijective _).mp inferInstance
    have : IsIso (Φ c.pt) := (isIso_iff_bijective _).mpr ⟨fun w₁ w₂ hw ↦ by
      obtain ⟨j, z₁, z₂, rfl, rfl⟩ :=
        Types.FilteredColimit.jointly_surjective_of_isColimit₂ (hcS (A ⨯ B)) w₁ w₂
      change Φ c.pt ((c.ι.app j).app (A ⨯ B) z₁) = Φ c.pt ((c.ι.app j).app (A ⨯ B) z₂) at hw
      have hfst_eq : (c.ι.app j).app A ((F.obj j).obj.map Limits.prod.fst z₁) =
          (c.ι.app j).app A ((F.obj j).obj.map Limits.prod.fst z₂) := by
        rw [hc_nat, hc_nat, ← phi_fst, ← phi_fst, hw]
      have hsnd_eq : (c.ι.app j).app B ((F.obj j).obj.map Limits.prod.snd z₁) =
          (c.ι.app j).app B ((F.obj j).obj.map Limits.prod.snd z₂) := by
        rw [hc_nat, hc_nat, ← phi_snd, ← phi_snd, hw]
      obtain ⟨k₁, u₁, hk₁⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hcS A) _ _).mp hfst_eq
      obtain ⟨k₂, u₂, hk₂⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hcS B) _ _).mp hsnd_eq
      let f₁ := u₁ ≫ IsFiltered.leftToMax k₁ k₂; let f₂ := u₂ ≫ IsFiltered.rightToMax k₁ k₂
      let k := IsFiltered.coeq f₁ f₂; let v := IsFiltered.coeqHom f₁ f₂
      have hfst_k : (F.obj k).obj.map Limits.prod.fst ((F.map (f₁ ≫ v)).hom.app (A ⨯ B) z₁) =
          (F.obj k).obj.map Limits.prod.fst ((F.map (f₁ ≫ v)).hom.app (A ⨯ B) z₂) := by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
        simpa [f₁, Category.assoc, F.map_comp] using
          congrArg ((F.map (IsFiltered.leftToMax k₁ k₂ ≫ v)).hom.app A) hk₁
      have hsnd_k : (F.obj k).obj.map Limits.prod.snd ((F.map (f₁ ≫ v)).hom.app (A ⨯ B) z₁) =
          (F.obj k).obj.map Limits.prod.snd ((F.map (f₁ ≫ v)).hom.app (A ⨯ B) z₂) := by
        rw [IsFiltered.coeq_condition f₁ f₂, ← NatTrans.naturality_apply,
          ← NatTrans.naturality_apply]
        simpa [f₂, Category.assoc, F.map_comp] using
          congrArg ((F.map (IsFiltered.rightToMax k₁ k₂ ≫ v)).hom.app B) hk₂
      have hpair := (hbij_j k).1 (Prod.ext
        ((phi_fst (F.obj k).obj _).trans (hfst_k.trans (phi_fst (F.obj k).obj _).symm))
        ((phi_snd (F.obj k).obj _).trans (hsnd_k.trans (phi_snd (F.obj k).obj _).symm)))
      change (c.ι.app j).app (A ⨯ B) z₁ = (c.ι.app j).app (A ⨯ B) z₂
      rw [← hc_w (f₁ ≫ v), ← hc_w (f₁ ≫ v), hpair],
    fun ⟨x₁, x₂⟩ ↦ by
      obtain ⟨j₁, y₁, hy₁⟩ := Types.jointly_surjective_of_isColimit (hcS A) x₁
      obtain ⟨j₂, y₂, hy₂⟩ := Types.jointly_surjective_of_isColimit (hcS B) x₂
      let m := IsFiltered.max j₁ j₂
      obtain ⟨w, hw⟩ := (hbij_j m).2 ((F.map (IsFiltered.leftToMax j₁ j₂)).hom.app A y₁,
        (F.map (IsFiltered.rightToMax j₁ j₂)).hom.app B y₂)
      refine ⟨(c.ι.app m).app (A ⨯ B) w, Prod.ext ?_ ?_⟩
      · rw [phi_fst, ← hc_nat, ← phi_fst, hw, hc_w]; exact hy₁
      · rw [phi_snd, ← hc_nat, ← phi_snd, hw, hc_w]; exact hy₂⟩
    exact IsIso.of_isIso_comp_right _ (Types.binaryProductIso (c.pt.obj A) (c.pt.obj B)).hom
  have := filteredPreservesTerminal F hcS
  refine ⟨PreservesFiniteProducts.of_preserves_binary_and_terminal c.pt,
    regularTopology.EqualizerCondition.mk c.pt fun X B π _ _ ↦ ⟨fun b₁ b₂ hb ↦ ?_, ?_⟩⟩
  · obtain ⟨j, y₁, y₂, rfl, rfl⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ (hcS ⟨B⟩) b₁ b₂
    have hπeq : (c.ι.app j).app ⟨X⟩ ((F.obj j).obj.map π.op y₁) =
        (c.ι.app j).app ⟨X⟩ ((F.obj j).obj.map π.op y₂) := by
      rw [hc_nat, hc_nat]; exact congrArg Subtype.val hb
    obtain ⟨k, u, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hcS ⟨X⟩) _ _).mp hπeq
    have heq_k : (F.obj k).obj.map π.op ((F.map u).hom.app ⟨B⟩ y₁) =
        (F.obj k).obj.map π.op ((F.map u).hom.app ⟨B⟩ y₂) := by
      change (F.map u).hom.app ⟨X⟩ _ = (F.map u).hom.app ⟨X⟩ _ at hk
      rwa [NatTrans.naturality_apply, NatTrans.naturality_apply] at hk
    have hy_eq := (Condensed.equalizerCondition (F.obj k)).bijective_mapToEqualizer_pullback π |>.1
      (Subtype.ext heq_k); change (c.ι.app j).app ⟨B⟩ y₁ = (c.ι.app j).app ⟨B⟩ y₂
    rw [← hc_w u, ← hc_w u, hy_eq]
  · rintro ⟨x, hx⟩; obtain ⟨j, x_j, hx_j⟩ := Types.jointly_surjective_of_isColimit (hcS ⟨X⟩) x
    have hpeq : (c.ι.app j).app ⟨Limits.pullback π π⟩
          ((F.obj j).obj.map (Limits.pullback.fst π π).op x_j) =
        (c.ι.app j).app ⟨Limits.pullback π π⟩
          ((F.obj j).obj.map (Limits.pullback.snd π π).op x_j) := by
      rw [hc_nat, hc_nat, show (c.ι.app j).app ⟨X⟩ x_j = x from hx_j]; exact hx
    obtain ⟨k, u, hk⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' (hcS ⟨Limits.pullback π π⟩) _ _).mp hpeq
    have hpb_k : (F.obj k).obj.map (Limits.pullback.fst π π).op ((F.map u).hom.app ⟨X⟩ x_j) =
        (F.obj k).obj.map (Limits.pullback.snd π π).op ((F.map u).hom.app ⟨X⟩ x_j) := by
      change (F.map u).hom.app ⟨Limits.pullback π π⟩ _ =
        (F.map u).hom.app ⟨Limits.pullback π π⟩ _ at hk
      rwa [NatTrans.naturality_apply, NatTrans.naturality_apply] at hk
    obtain ⟨b_k, hbk⟩ := (Condensed.equalizerCondition (F.obj k)).bijective_mapToEqualizer_pullback
      π |>.2 ⟨(F.map u).hom.app ⟨X⟩ x_j, hpb_k⟩
    refine ⟨(c.ι.app k).app ⟨B⟩ b_k, Subtype.ext ?_⟩
    change c.pt.map π.op ((c.ι.app k).app ⟨B⟩ b_k) = x
    rw [← hc_nat, show (F.obj k).obj.map π.op b_k = (F.map u).hom.app ⟨X⟩ x_j from
      congrArg Subtype.val hbk, hc_w]; exact hx_j

private noncomputable def pullbackIsoOfMonoComp {A B E Y : CondensedSet.{u}}
    (f : A ⟶ E) (g : B ⟶ E) (m : E ⟶ Y) [Mono m] :
    Limits.pullback (f ≫ m) (g ≫ m) ≅ Limits.pullback f g where
  hom := Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _)
    ((cancel_mono m).mp (by simpa [Category.assoc] using Limits.pullback.condition))
  inv := Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _)
    (by rw [← Category.assoc, Limits.pullback.condition, Category.assoc])

private lemma filteredColimit_compHaus_lift {J : Type w} [Category.{w'} J] [IsFiltered J]
    (F : J ⥤ CondensedSet.{u}) [HasColimitsOfShape J (Type (u + 1))]
    {S : CompHaus.{u}} (f : S.toCondensed ⟶ Limits.colimit F) :
    ∃ (k : J) (f₀ : S.toCondensed ⟶ F.obj k), f₀ ≫ Limits.colimit.ι F k = f := by
  have := createsColimitFilteredSheafToPresheaf F
  have := preservesColimit_of_createsColimit_and_hasColimit F toPresheaf
  obtain ⟨k, x, hx⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves (toPresheaf ⋙
    (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj ⟨S⟩) (colimit.isColimit F))
    (compHausYonedaEquiv f)
  exact ⟨k, compHausYonedaEquiv.symm x, compHausYonedaEquiv.injective
    (by rw [compHausYonedaEquiv_comp, Equiv.apply_symm_apply]; exact hx)⟩

private lemma mono_colimit_ι_of_filtered_mono {J : Type w} [Category.{w'} J] [IsFiltered J]
    (F : J ⥤ CondensedSet.{u}) [HasColimitsOfShape J (Type (u + 1))]
    (hmono : ∀ {i j : J} (u : i ⟶ j), Mono (F.map u)) (j : J) : Mono (Limits.colimit.ι F j) := by
  have := createsColimitFilteredSheafToPresheaf F
  have := preservesColimit_of_createsColimit_and_hasColimit F toPresheaf
  have hmono_app : ∀ S : CompHaus.{u}ᵒᵖ, Mono ((Limits.colimit.ι F j).hom.app S) := fun S ↦ by
    rw [mono_iff_injective]; intro x y hxy
    obtain ⟨k, u, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves
      (toPresheaf ⋙ (evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj S) (colimit.isColimit F))
      x y).mp hxy
    have : Mono (F.map u) := hmono u
    exact ((mono_iff_injective _).mp (((evaluation _ _).obj S).map_mono (F.map u).hom)) hk
  have : Mono (Limits.colimit.ι F j).hom := NatTrans.mono_of_mono_app _
  exact toPresheaf.mono_of_mono_map this

/-- Any filtered colimit of quasiseparated condensed sets along monomorphisms is quasiseparated. -/
theorem isQuasiseparated_filteredColimit_mono {J : Type w} [Category.{w'} J] [IsFiltered J]
    (F : J ⥤ CondensedSet.{u}) [HasColimitsOfShape J (Type (u + 1))]
    (hF : ∀ j, TauCeti.Topos.IsQuasiseparated (F.obj j))
    (hmono : ∀ {i j : J} (u : i ⟶ j), Mono (F.map u)) :
    TauCeti.Topos.IsQuasiseparated (Limits.colimit F) := by
  rw [isQuasiseparated_pullbackClosed_compHausiff]; intro S T f g
  obtain ⟨j₁, f₁, hf₁⟩ := filteredColimit_compHaus_lift F f
  obtain ⟨j₂, g₂, hg₂⟩ := filteredColimit_compHaus_lift F g
  let k := IsFiltered.max j₁ j₂; let f' := f₁ ≫ F.map (IsFiltered.leftToMax j₁ j₂)
  let g' := g₂ ≫ F.map (IsFiltered.rightToMax j₁ j₂)
  have hf' : f' ≫ Limits.colimit.ι F k = f := by rw [Category.assoc, Limits.colimit.w, hf₁]
  have hg' : g' ≫ Limits.colimit.ι F k = g := by rw [Category.assoc, Limits.colimit.w, hg₂]
  have := mono_colimit_ι_of_filtered_mono F hmono k
  let e_fg := Limits.pullback.congrHom hf'.symm hg'.symm
  obtain ⟨C, hC, e, he₁, he₂⟩ :=
    (isQuasiseparated_pullbackClosed_compHausiff (F.obj k)).mp (hF k) S T f' g'
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  exact ⟨C, hC, e_fg ≪≫ pullbackIsoOfMonoComp f' g' (Limits.colimit.ι F k) ≪≫ e,
    by simp [e_fg, pullbackIsoOfMonoComp, he₁], by simp [e_fg, pullbackIsoOfMonoComp, he₂]⟩

/-- A filtered colimit of quasiseparated condensed sets along closed immersions is quasiseparated
and every colimit leg is a closed immersion. -/
theorem quasiseparated_filteredColimit_closedSubobjects
    {J : Type w} [Category.{w'} J] [IsFiltered J] (F : J ⥤ CondensedSet.{u})
    [HasColimitsOfShape J (Type (u + 1))] (hF : ∀ j, TauCeti.Topos.IsQuasiseparated (F.obj j))
    (hclosed : ∀ {i j : J} (u : i ⟶ j), IsClosedCondensedImmersion (F.map u)) :
    TauCeti.Topos.IsQuasiseparated (Limits.colimit F) ∧
      ∀ j, IsClosedCondensedImmersion (Limits.colimit.ι F j) := by
  have hmono : ∀ {i j : J} (u : i ⟶ j), Mono (F.map u) := fun u ↦ (hclosed u).mono
  refine ⟨isQuasiseparated_filteredColimit_mono F hF hmono, fun j S f ↦ ?_⟩
  obtain ⟨k, f₀, hf₀⟩ := filteredColimit_compHaus_lift F f
  let l := IsFiltered.max j k; let f' := f₀ ≫ F.map (IsFiltered.rightToMax j k)
  have hf' : f' ≫ Limits.colimit.ι F l = f := by rw [Category.assoc, Limits.colimit.w, hf₀]
  have hj' : F.map (IsFiltered.leftToMax j k) ≫ Limits.colimit.ι F l = Limits.colimit.ι F j :=
    Limits.colimit.w F _
  have := mono_colimit_ι_of_filtered_mono F hmono l
  let e_fl := Limits.pullback.congrHom hf'.symm hj'.symm
  obtain ⟨C, hC, e, he⟩ := hclosed (IsFiltered.leftToMax j k) S f'
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  exact ⟨C, hC, e_fl ≪≫ pullbackIsoOfMonoComp f' (F.map (IsFiltered.leftToMax j k))
    (Limits.colimit.ι F l) ≪≫ e, by simp [e_fl, pullbackIsoOfMonoComp, he]⟩

/-- The poset of quasicompact subobjects of a condensed set `X`. -/
abbrev QcqsSubobject (X : CondensedSet.{u}) : Type (u + 2) :=
  {U : Subobject X // TauCeti.Topos.IsQuasicompact (U : CondensedSet.{u})}

private lemma qcqsSubobject_small (X : CondensedSet.{u}) : Small.{u + 1} (QcqsSubobject X) := by
  refine small_of_injective (f := fun (U : QcqsSubobject X) (S : CompHaus.{u}) ↦
      Set.range (U.1.arrow.hom.app ⟨S⟩)) fun U V hUV ↦ Subtype.ext ?_
  have hle (A B : Subobject X)
      (h : ∀ S : CompHaus.{u}, Set.range (A.arrow.hom.app ⟨S⟩) ⊆ Set.range (B.arrow.hom.app ⟨S⟩)) :
      A ≤ B := by
    classical
    have hinj (S : CompHaus.{u}) : Function.Injective (B.arrow.hom.app ⟨S⟩) :=
      (mono_iff_injective _).mp (((evaluation CompHaus.{u}ᵒᵖ _).obj ⟨S⟩).map_mono B.arrow.hom)
    let g_app (S : CompHaus.{u}ᵒᵖ) (a : (A : CondensedSet.{u}).obj.obj S) :=
      (h S.unop ⟨a, rfl⟩).choose
    have hg (S : CompHaus.{u}ᵒᵖ) (a : (A : CondensedSet.{u}).obj.obj S) :
        B.arrow.hom.app S (g_app S a) = A.arrow.hom.app S a := (h S.unop ⟨a, rfl⟩).choose_spec
    let g : (A : CondensedSet.{u}) ⟶ (B : CondensedSet.{u}) :=
      ⟨{ app := fun S ↦ TypeCat.ofHom fun a ↦ g_app S a
         naturality := fun S S' u ↦ by ext a; exact hinj S'.unop (by dsimp; rw [hg,
           NatTrans.naturality_apply B.arrow.hom, hg, ← NatTrans.naturality_apply A.arrow.hom]) }⟩
    rw [← Subobject.mk_arrow A, ← Subobject.mk_arrow B]
    exact Subobject.mk_le_mk_of_comm g (by ext S a; exact hg S a)
  exact le_antisymm (hle U.1 V.1 fun S ↦ (congrFun hUV S).subset)
    (hle V.1 U.1 fun S ↦ (congrFun hUV S).symm.subset)

private instance qcqsSubobject_essentiallySmall (X : CondensedSet.{u}) :
    EssentiallySmall.{u + 1} (QcqsSubobject X) := by
  have := qcqsSubobject_small X; rw [essentiallySmall_iff]
  refine ⟨small_of_surjective (f := toSkeleton) fun y ↦ ⟨(fromSkeleton _).obj y,
    toSkeleton_fromSkeleton_obj y⟩, ⟨fun _ _ ↦ small_of_injective
      (f := fun h ↦ ULift.up.{u + 1, 0} h.down) fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

private noncomputable def qcqsImage {X : CondensedSet.{u}} {S : CompHaus.{u}}
    (f : S.toCondensed ⟶ X) : QcqsSubobject X :=
  ⟨Subobject.mk (Sheaf.imageι f), (TauCeti.Topos.isQuasicompact_iff_of_iso
    (Subobject.underlyingIso (Sheaf.imageι f)).symm).mp
    (isQuasicompact_of_epi (Sheaf.toImage f) (isQuasicompact_compHaus S))⟩

private instance qcqsSubobject_isFiltered (X : CondensedSet.{u}) :
    IsFiltered (QcqsSubobject X) where
  nonempty := by
    let S₀ : CompHaus.{u} := (⊤_ CompHaus.{u}ᵒᵖ).unop
    have hU : Unique (X.obj.obj ⟨S₀⟩) :=
      Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj X.obj _ terminalIsTerminal)
    exact ⟨qcqsImage (S := S₀) (compHausYonedaEquiv.symm hU.default)⟩
  cocone_objs U V := by
    obtain ⟨S₁, p₁, _⟩ := (isQuasicompact_iff_exists_compHaus_epi _).mp U.2
    obtain ⟨S₂, p₂, _⟩ := (isQuasicompact_iff_exists_compHaus_epi _).mp V.2
    let Sfn : Fin 2 → CompHaus.{u} := fun | ⟨0, _⟩ => S₁ | ⟨1, _⟩ => S₂
    let fs : (k : Fin 2) → (Sfn k).toCondensed ⟶ X :=
      fun | ⟨0, _⟩ => p₁ ≫ U.1.arrow | ⟨1, _⟩ => p₂ ≫ V.1.arrow
    let f := finiteCoproductYoneda Sfn fs
    have := strongEpi_of_epi p₁; have := strongEpi_of_epi p₂
    have hsq0 : CommSq (compHausToCondensed.map (CompHausLike.finiteCoproduct.ι Sfn 0) ≫
        Sheaf.toImage f) p₁ (Sheaf.imageι f) U.1.arrow :=
      ⟨by rw [Category.assoc, Sheaf.toImage_ι]; exact finiteCoproductYoneda_comp Sfn fs 0⟩
    have hsq1 : CommSq (compHausToCondensed.map (CompHausLike.finiteCoproduct.ι Sfn 1) ≫
        Sheaf.toImage f) p₂ (Sheaf.imageι f) V.1.arrow :=
      ⟨by rw [Category.assoc, Sheaf.toImage_ι]; exact finiteCoproductYoneda_comp Sfn fs 1⟩
    have := (inferInstance : HasLiftingProperty p₁ (Sheaf.imageι f)).1 hsq0
    have := (inferInstance : HasLiftingProperty p₂ (Sheaf.imageι f)).1 hsq1
    exact ⟨qcqsImage f,
      ⟨⟨show U.1 ≤ Subobject.mk (Sheaf.imageι f) by
          rw [← Subobject.mk_arrow U.1]; exact Subobject.mk_le_mk_of_comm _ hsq0.fac_right⟩⟩,
      ⟨⟨show V.1 ≤ Subobject.mk (Sheaf.imageι f) by
          rw [← Subobject.mk_arrow V.1]; exact Subobject.mk_le_mk_of_comm _ hsq1.fac_right⟩⟩, ⟨⟩⟩
  cocone_maps {U V} f g := by rw [Subsingleton.elim f g]; exact ⟨V, 𝟙 V, rfl⟩

/-- The canonical diagram `QcqsSubobject X ⥤ CondensedSet.{u}` of quasicompact subobjects of `X`. -/
noncomputable def qcqsSubobjectDiagram (X : CondensedSet.{u}) :
    QcqsSubobject X ⥤ CondensedSet.{u} where
  obj U := (U.1 : CondensedSet.{u}); map {U V} h := Subobject.ofLE U.1 V.1 h.le

/-- The canonical cocone on `qcqsSubobjectDiagram X` with vertex `X` and inclusion legs. -/
noncomputable def qcqsSubobjectCocone (X : CondensedSet.{u}) : Cocone (qcqsSubobjectDiagram X) where
  pt := X; ι := { app := fun U ↦ U.1.arrow
                  naturality := fun _ _ h ↦ by simp [qcqsSubobjectDiagram, Subobject.ofLE_arrow] }

/-- Every quasiseparated condensed set `X` is the filtered colimit of its `qcqs` closed subobjects
along closed immersions. -/
theorem isQuasiseparated_exhaustion_qcqsSubobjects {X : CondensedSet.{u}}
    (hX : TauCeti.Topos.IsQuasiseparated X) :
    (∀ U : QcqsSubobject X,
      IsQcqs (U.1 : CondensedSet.{u}) ∧ IsClosedCondensedImmersion U.1.arrow) ∧
      (∀ {U V : QcqsSubobject X} (f : U ⟶ V),
        IsClosedCondensedImmersion ((qcqsSubobjectDiagram X).map f)) ∧
      Nonempty (IsColimit (qcqsSubobjectCocone X)) := by
  have hU (U : QcqsSubobject X) : IsQcqs (U.1 : CondensedSet.{u}) ∧
      IsClosedCondensedImmersion U.1.arrow := ⟨⟨U.2, isQuasiseparated_of_mono U.1.arrow hX⟩,
    (isClosedCondensedImmersion_iff_mono_quasicompact U.1.arrow).mpr ⟨inferInstance,
      (TauCeti.Topos.quasicompact_iff _).mpr fun {Z W} g fst snd sq hZ ↦
        (TauCeti.Topos.isQuasiseparated_iff _).mp hX g U.1.arrow fst snd sq hZ U.2⟩⟩
  have hmap {U V : QcqsSubobject X} (f : U ⟶ V) :
      IsClosedCondensedImmersion ((qcqsSubobjectDiagram X).map f) :=
    IsClosedCondensedImmersion.baseChange (⟨⟨by simp [qcqsSubobjectDiagram]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ by
        dsimp [qcqsSubobjectDiagram]
        rw [← cancel_mono V.1.arrow, Category.assoc, Subobject.ofLE_arrow]; exact s.condition.symm)
        (fun _ ↦ Category.comp_id _) (fun _ _ _ hm ↦ (Category.comp_id _).symm.trans hm)⟩⟩ :
      IsPullback ((qcqsSubobjectDiagram X).map f) (𝟙 _) V.1.arrow U.1.arrow) (hU U).2
  have := @hasColimitsOfShape_of_essentiallySmall (QcqsSubobject X) _ (Type (u + 1)) _
    (qcqsSubobject_essentiallySmall X) _
  have := createsColimitFilteredSheafToPresheaf (qcqsSubobjectDiagram X)
  refine ⟨hU, hmap, ⟨isColimitOfReflects toPresheaf (evaluationJointlyReflectsColimits _ fun ⟨S⟩ ↦
      Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun U y₁ y₂ hy ↦ ?_))⟩⟩
  · let f : S.toCondensed ⟶ X := compHausYonedaEquiv.symm x
    refine ⟨qcqsImage f, (Subobject.underlyingIso (Sheaf.imageι f)).inv.hom.app ⟨S⟩
      ((Sheaf.toImage f).hom.app ⟨S⟩ ⟨𝟙 S⟩), ?_⟩
    change x = ((Sheaf.toImage f ≫ (Subobject.underlyingIso (Sheaf.imageι f)).inv ≫
      (qcqsImage f).1.arrow).hom.app ⟨S⟩) ⟨𝟙 S⟩
    rw [show Sheaf.toImage f ≫ (Subobject.underlyingIso (Sheaf.imageι f)).inv ≫
        (qcqsImage f).1.arrow = f by dsimp [qcqsImage]; rw [Subobject.underlyingIso_arrow,
          Sheaf.toImage_ι], ← Equiv.apply_symm_apply compHausYonedaEquiv x]; rfl
  · dsimp [qcqsSubobjectDiagram, qcqsSubobjectCocone] at hy ⊢
    have : Mono (((evaluation CompHaus.{u}ᵒᵖ (Type (u + 1))).obj ⟨S⟩).map U.1.arrow.hom) :=
      Functor.map_mono _ _
    exact ⟨U, 𝟙 U, by rw [(mono_iff_injective _).mp this hy]⟩

/-! ### Non-vacuity and separation witnesses -/

/-- The unit interval `[0, 1]` defines a nontrivial `qcqs` condensed set that is not discrete. -/
theorem unitInterval_qcqs_nonDiscrete :
    let I := CompHaus.of (ULift.{u} unitInterval)
    Nontrivial I ∧ IsQcqs I.toCondensed ∧ ¬ Condensed.IsDiscrete I.toCondensed := by
  let I := CompHaus.of (ULift.{u} unitInterval)
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩⟩,
    ⟨isQuasicompact_compHaus I, isQuasiseparated_compHaus I⟩, fun hdisc ↦ ?_⟩
  obtain ⟨A, ⟨e⟩⟩ := ((CondensedSet.isDiscrete_tfae I.toCondensed).out 1 4).mp hdisc
  have : PreconnectedSpace I := ⟨by
    rw [← (Homeomorph.ulift : ULift.{u} unitInterval ≃ₜ unitInterval).symm.surjective.range_eq,
      ← Set.image_univ]; exact (isPreconnected_univ :
      _root_.IsPreconnected (Set.univ : Set unitInterval)).image _ continuous_uliftUp.continuousOn⟩
  let f : LocallyConstant I A := e.inv.hom.app ⟨I⟩ ⟨𝟙 I⟩; let P := CompHaus.of PUnit.{u + 1}
  let c₀ : P ⟶ I := P.const ⟨0⟩; let c₁ : P ⟶ I := P.const ⟨1⟩
  have hnat (c : P ⟶ I) : e.inv.hom.app ⟨P⟩ ⟨c⟩ = f.comap c.hom.hom :=
    NatTrans.naturality_apply e.inv.hom c.op ⟨𝟙 I⟩
  have hf01 : f ⟨0⟩ = f ⟨1⟩ := by rw [LocallyConstant.eq_const f ⟨0⟩]; rfl
  have hpt : e.inv.hom.app ⟨P⟩ ⟨c₀⟩ = e.inv.hom.app ⟨P⟩ ⟨c₁⟩ := by
    rw [hnat c₀, hnat c₁]; exact LocallyConstant.ext fun _ ↦ hf01
  have hc : c₀ = c₁ := compHausToCondensed.map_injective (compHausYonedaEquiv.injective
    ((mono_iff_injective _).mp (((evaluation _ _).obj ⟨P⟩).map_mono e.inv.hom) hpt))
  exact zero_ne_one (congrArg (fun φ : P ⟶ I ↦ (φ PUnit.unit).down) hc)

/-- The discrete condensed set on `ULift.{u + 1} ℕ` is quasiseparated but not quasicompact. -/
theorem discrete_nat_quasiseparated_not_quasicompact :
    TauCeti.Topos.IsQuasiseparated ((Condensed.discrete (Type (u + 1))).obj (ULift.{u + 1} ℕ)) ∧
      ¬ TauCeti.Topos.IsQuasicompact
        ((Condensed.discrete (Type (u + 1))).obj (ULift.{u + 1} ℕ)) := by
  refine ⟨isQuasiseparated_discrete _, fun hqc ↦ ?_⟩
  obtain ⟨S, p, _⟩ := (isQuasicompact_iff_exists_compHaus_epi _).mp hqc
  let q : S.toCondensed ⟶ CondensedSet.LocallyConstant.functor.obj (ULift.{u + 1} ℕ) :=
    p ≫ (CondensedSet.LocallyConstant.iso.app (ULift.{u + 1} ℕ)).inv
  obtain ⟨n₀, hn₀⟩ := (q.hom.app ⟨S⟩ ⟨𝟙 S⟩ : LocallyConstant S _).range_finite.exists_notMem
  obtain ⟨S', _, hφ, g, hg⟩ := (CondensedSet.epi_iff_locallySurjective_on_compHaus q).mp
    (epi_comp p _) (CompHaus.of PUnit.{u + 1}) (LocallyConstant.const _ n₀)
  obtain ⟨s', _⟩ := hφ PUnit.unit; let g₀ : S' ⟶ S := g.down
  exact hn₀ ⟨g₀ s', congrArg (fun k : LocallyConstant S' (ULift.{u + 1} ℕ) ↦ k s')
    ((map_compHausYonedaEquiv q g₀).trans hg)⟩

private def twoOriginsRel : Setoid (ULift.{u + 1} (unitInterval ⊕ unitInterval)) where
  r a b := a.down = b.down ∨ ∃ t : unitInterval, 0 < (t : ℝ) ∧
    ((a.down = Sum.inl t ∧ b.down = Sum.inr t) ∨ (a.down = Sum.inr t ∧ b.down = Sum.inl t))
  iseqv :=
    { refl _ := Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨t, ht, h⟩ ↦ Or.inr ⟨t, ht,
        h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩)
      trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ (rfl | ⟨t₁, ht₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
                    (rfl | ⟨t₂, ht₂, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩) <;> simp_all }

/-- The compact-interval line with two origins `([0, 1] ⊔ [0, 1]) / ~`, identifying `t > 0`
across the two copies while keeping the two origins distinct. -/
def twoOriginsLine : TopCat.{u + 1} := TopCat.of (Quotient twoOriginsRel.{u})

/-- The line with two origins is a topological space whose condensed set is not quasiseparated. -/
theorem twoOriginsLine_not_quasiseparated :
    ¬ TauCeti.Topos.IsQuasiseparated twoOriginsLine.{u}.toCondensedSet := by
  open Topology in
  intro hqs; let S := CompHaus.of (ULift.{u} unitInterval)
  let mkSide (s : unitInterval → unitInterval ⊕ unitInterval) (hs : Continuous s) :
      twoOriginsLine.{u}.toCondensedSet.obj.obj ⟨S⟩ :=
    ⟨fun t ↦ Quotient.mk twoOriginsRel ⟨s t.down⟩,
      continuous_quotient_mk'.comp (continuous_uliftUp.comp (hs.comp continuous_uliftDown))⟩
  let f := compHausYonedaEquiv.symm (mkSide Sum.inl continuous_inl)
  let g := compHausYonedaEquiv.symm (mkSide Sum.inr continuous_inr)
  let seq : ℕ → S × S := fun n ↦ let pt : S := ⟨⟨1 / ((n : ℝ) + 2), by positivity,
    by rw [div_le_one (by positivity)]; linarith⟩⟩; (pt, pt)
  have ht_S : Filter.Tendsto (fun n ↦ (seq n).1) Filter.atTop (𝓝 ⟨(0 : unitInterval)⟩) :=
    continuous_uliftUp.continuousAt.tendsto.comp <|
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr <| by
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hmem : ∀ n : ℕ,
      f.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const (seq n).1⟩ =
      g.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ ⟨(CompHaus.of PUnit.{u + 1}).const (seq n).2⟩ := by
    intro n; rw [← map_compHausYonedaEquiv f, ← map_compHausYonedaEquiv g]
    dsimp [f, g]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun _ ↦ Quotient.sound (Or.inr ⟨(seq n).1.down,
      by change 0 < 1 / ((n : ℝ) + 2); positivity, Or.inl ⟨rfl, rfl⟩⟩)
  have hlim := (isClosed_pUnitFiber_of_isQuasiseparated hqs f g).mem_of_tendsto
    (ht_S.prodMk_nhds ht_S) (Filter.Eventually.of_forall hmem)
  simp only [Set.mem_ofPred_eq] at hlim
  rw [← map_compHausYonedaEquiv f, ← map_compHausYonedaEquiv g] at hlim
  dsimp [f, g] at hlim; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlim
  have heq0 := congrArg (fun k : C(_, twoOriginsLine.{u}) ↦ k PUnit.unit) hlim
  dsimp [mkSide] at heq0; rcases Quotient.exact heq0 with h | ⟨t, ht, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · cases h
  · have h0t : (0 : unitInterval) = t := Sum.inl.inj h1; simp [← h0t] at ht
  · simp at h1

end PaperLib.Condensed.QcqsLightPyknotic
