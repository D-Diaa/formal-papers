/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Presentable.Presheaf
public import TauCeti.Topology.Sheaves.Cech.Cofinal

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Topology.Sheaves.Skyscraper

/-!
# Degree-Zero Čech Cohomology, Finite-Cover Cofinality, and Opens-Presheaf Presentability

This module bridges topological Čech cohomology of sheaves and presheaves on the open-set site
`Opens X` of a topological space `X` (`TauCeti.Topology.Sheaves.Cech.Cofinal`) with the
Grothendieck plus construction (`Mathlib.CategoryTheory.Sites.Plus`) and the local finite
presentability of presheaf categories `(Opens X)ᵒᵖ ⥤ Type u`
(`PaperLib.CategoryTheory.Presentable.Presheaf`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Sheaf.sheafGlobalSectionsFunctor`,
  `PaperLib.CategoryTheory.Sheaf.sheafPlusGlobalSectionsFunctor`: the global sections functor
  `F ↦ F(⊤)` and its Grothendieck plus-construction counterpart `F ↦ (F⁺)(⊤)` on
  `Sheaf (Opens.grothendieckTopology X) A`.
* `PaperLib.CategoryTheory.Sheaf.sheafGlobalSectionsCechZeroNatIso`,
  `PaperLib.CategoryTheory.Sheaf.sheafPlusGlobalSectionsCechZeroIso`,
  `PaperLib.CategoryTheory.Sheaf.sheafPlusGlobalSectionsCechZeroNatIso`: natural isomorphisms
  identifying `F(⊤)` and `(F⁺)(⊤)` with degree-zero Čech cohomology `Ȟ⁰(X, F)`.
* `PaperLib.CategoryTheory.Sheaf.compactSpaceCechIsoFiniteCoverColimit`,
  `PaperLib.CategoryTheory.Sheaf.compactSpaceCechCohomologyDesc`,
  `PaperLib.CategoryTheory.Sheaf.compactSpaceCechZeroIsoFiniteCoverColimit`,
  `PaperLib.CategoryTheory.Sheaf.compactSpaceCechPlusZeroIsoFiniteCoverColimit`: the canonical
  finite-cover cofinality isomorphism on compact spaces, its universal descent morphism, and its
  degree-zero global-sections specializations for `F(⊤)` and `(F⁺)(⊤)`.
* `PaperLib.CategoryTheory.Sheaf.coyonedaOpIsoYoneda`,
  `PaperLib.CategoryTheory.Sheaf.coyonedaCoconeOpensPresheafDensity`: identification of covariant
  and contravariant representables on `(Opens X)ᵒᵖ` and the canonical representable-colimit
  presentation of every presheaf `F : (Opens X)ᵒᵖ ⥤ Type u`.

## Main results

* `PaperLib.CategoryTheory.Sheaf.cechCohomologyZeroIso_inv_naturality`,
  `PaperLib.CategoryTheory.Sheaf.isIso_cechCohomologyZero_map_iff_globalSections`,
  `PaperLib.CategoryTheory.Sheaf.isZero_sheafGlobalSections_iff_cechCohomologyZero`,
  `PaperLib.CategoryTheory.Sheaf.isZero_sheafGlobalSections_of_isEmpty`: inverse naturality,
  isomorphism reflection, and vanishing criteria between global sections and `Ȟ⁰(X, F)`.
* `PaperLib.CategoryTheory.Sheaf.toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom`,
  `PaperLib.CategoryTheory.Sheaf.cechZeroIso_inv_comp_toPlus`,
  `PaperLib.CategoryTheory.Sheaf.cechZeroIso_sheafGlobalSections_nat`,
  `PaperLib.CategoryTheory.Sheaf.cechZeroIso_sheafGlobalSections_inv_nat`,
  `PaperLib.CategoryTheory.Sheaf.isIso_cechCohomologyZero_map_iff_plusGlobalSections`,
  `PaperLib.CategoryTheory.Sheaf.isZero_sheafGlobalSections_iff_plusGlobalSections`,
  `PaperLib.CategoryTheory.Sheaf.isZero_sheafGlobalSections_of_isEmpty_plus`, and cover-level
  augmentation formulas (`toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom_eq_augmentation`,
  `sheafPlusGlobalSectionsCechZeroIso_hom_eq_augmentation`): naturality, `toPlus` compatibility,
  vanishing, and cover-level augmentation formulas for `(F⁺)(⊤) ≅ Ȟ⁰(X, F)`.
* `PaperLib.CategoryTheory.Sheaf.compactSpaceCechIsoFiniteCoverColimit_hom_naturality`,
  `PaperLib.CategoryTheory.Sheaf.compactSpaceCechIsoFiniteCoverColimit_inv_naturality`,
  `PaperLib.CategoryTheory.Sheaf.finiteCover_iota_comp_compactSpace_cechIso_hom`,
  `PaperLib.CategoryTheory.Sheaf.finiteCover_toCechCohomology_comp_compactSpace_cechIso_inv`,
  `PaperLib.CategoryTheory.Sheaf.compactSpace_cechCohomology_hom_ext`,
  `PaperLib.CategoryTheory.Sheaf.finiteCover_toCechCohomology_comp_desc`,
  `PaperLib.CategoryTheory.Sheaf.compactSpace_isZero_cechCohomology_iff_finiteCover`,
  `PaperLib.CategoryTheory.Sheaf.compactSpace_cechCohomology_exists_finiteCover_factor`,
  `PaperLib.CategoryTheory.Sheaf.compactSpace_cechZeroIso_finiteCoverColimit_hom_naturality`,
  `PaperLib.CategoryTheory.Sheaf.compactSpace_cechZeroIso_finiteCoverColimit_inv_naturality`,
  `PaperLib.CategoryTheory.Sheaf.compactSpace_cechPlusZeroIso_finiteCoverColimit_hom_naturality`,
  `PaperLib.CategoryTheory.Sheaf.toPlus_comp_sheafPlusGlobalSections_compactSpace_hom`:
  finite-cover cofinality naturality, extensionality, universal descent, factorization, and
  degree-zero compatibility on compact spaces.
* `PaperLib.CategoryTheory.Sheaf.opensPresheaf_colimit_fac`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_colimit_desc_app`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_hom_ext_of_coyoneda`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_locallyFinitelyPresentable`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_wellPowered`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_small_subobject`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_isFinitelyPresentable_yoneda`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_isFinitelyPresentable_coyoneda`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_isCardinalPresentable_iff`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_isFinitelyPresentable_iff_finite_elements`,
  `PaperLib.CategoryTheory.Sheaf.opensPresheaf_isFinitelyPresentable_iff_of_finite_space`:
  colimit density, local finite presentability, well-poweredness, subobject smallness, and
  cardinal/finite-presentability characterizations for presheaves on `Opens X`.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1*][sga-4-tome-1]
  (1972), Lecture Notes in Mathematics 269, Exposés II–III, doi:10.1007/bfb0081551, Zbl 0234.00007.
* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994]
  (1994), London Mathematical Society Lecture Note Series 189, xiv+316, Chapter 1,
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2, MR1294136.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 17–18, doi:10.1007/3-540-27950-4.

## Tags

Čech cohomology, Grothendieck plus construction, finite open cover, cofinality, presheaf category,
locally finitely presentable category
-/

public section

universe u v u'

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TauCeti.Topology

namespace PaperLib.CategoryTheory.Sheaf

/-! ### 1. Degree-Zero Čech Cohomology, Global Sections, and Plus-Construction Naturality -/

/-- The global sections functor `F ↦ F.obj.obj (op ⊤)` on sheaves over `Opens X`. -/
@[expose]
def sheafGlobalSectionsFunctor (X : TopCat.{u}) (A : Type u') [Category.{v} A] :
    Sheaf (Opens.grothendieckTopology X) A ⥤ A :=
  sheafToPresheaf (Opens.grothendieckTopology X) A ⋙ (evaluation (Opens X)ᵒᵖ A).obj (op ⊤)

/-- Evaluation of `sheafGlobalSectionsFunctor` on a sheaf `F`. -/
@[simp, grind =]
theorem sheafGlobalSectionsFunctor_obj (X : TopCat.{u}) (A : Type u') [Category.{v} A]
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    (sheafGlobalSectionsFunctor X A).obj F = F.obj.obj (op ⊤) :=
  rfl

/-- Action of `sheafGlobalSectionsFunctor` on a sheaf morphism `f`. -/
@[simp, grind =]
theorem sheafGlobalSectionsFunctor_map (X : TopCat.{u}) (A : Type u') [Category.{v} A]
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    (sheafGlobalSectionsFunctor X A).map f = f.hom.app (op ⊤) :=
  rfl

/-- Natural isomorphism between the global sections functor and degree-zero Čech cohomology
restricted to sheaves on `Opens X`. -/
noncomputable def sheafGlobalSectionsCechZeroNatIso (X : TopCat.{u}) (A : Type u') [Category.{v} A]
    [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
    [HasColimitsOfShape (PointOpenCover X) A] [HasZeroObject A] :
    sheafGlobalSectionsFunctor X A ≅
      sheafToPresheaf (Opens.grothendieckTopology X) A ⋙ TauCeti.Topology.cechCohomology X A 0 :=
  NatIso.ofComponents (fun F ↦ TauCeti.Topology.cechCohomologyZeroIso F)
    (fun f ↦ TauCeti.Topology.cechCohomologyZeroIso_hom_naturality _ f)

section DegreeZeroCech

variable {X : TopCat.{u}} {A : Type u'} [Category.{v} A] [Preadditive A]
  [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasZeroObject A]

/-- Naturality of the inverse of `TauCeti.Topology.cechCohomologyZeroIso`. -/
@[reassoc]
theorem cechCohomologyZeroIso_inv_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    (TauCeti.Topology.cechCohomology X A 0).map f.hom ≫
        (TauCeti.Topology.cechCohomologyZeroIso G).inv =
      (TauCeti.Topology.cechCohomologyZeroIso F).inv ≫ f.hom.app (op ⊤) := by
  rw [Iso.comp_inv_eq, Category.assoc, TauCeti.Topology.cechCohomologyZeroIso_hom_naturality F f,
    Iso.inv_hom_id_assoc]

/-- Forward component of `sheafGlobalSectionsCechZeroNatIso` at a sheaf `F`. -/
@[simp, grind =]
theorem sheafGlobalSectionsCechZeroNatIso_hom_app (F : Sheaf (Opens.grothendieckTopology X) A) :
    (sheafGlobalSectionsCechZeroNatIso X A).hom.app F =
      (TauCeti.Topology.cechCohomologyZeroIso F).hom := by
  rfl

/-- Inverse component of `sheafGlobalSectionsCechZeroNatIso` at a sheaf `F`. -/
@[simp, grind =]
theorem sheafGlobalSectionsCechZeroNatIso_inv_app (F : Sheaf (Opens.grothendieckTopology X) A) :
    (sheafGlobalSectionsCechZeroNatIso X A).inv.app F =
      (TauCeti.Topology.cechCohomologyZeroIso F).inv := by
  rfl

/-- A morphism of sheaves induces an isomorphism on degree-zero Čech cohomology if and only if
it induces an isomorphism on global sections. -/
theorem isIso_cechCohomologyZero_map_iff_globalSections
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    IsIso ((TauCeti.Topology.cechCohomology X A 0).map f.hom) ↔ IsIso (f.hom.app (op ⊤)) := by
  rw [← isIso_comp_left_iff (TauCeti.Topology.cechCohomologyZeroIso F).hom,
    ← TauCeti.Topology.cechCohomologyZeroIso_hom_naturality F f, isIso_comp_right_iff]

/-- Global sections of a sheaf are zero if and only if its degree-zero Čech cohomology is zero. -/
theorem isZero_sheafGlobalSections_iff_cechCohomologyZero
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    IsZero (F.obj.obj (op ⊤)) ↔ IsZero ((TauCeti.Topology.cechCohomology X A 0).obj F.obj) :=
  ⟨fun h ↦ h.of_iso (TauCeti.Topology.cechCohomologyZeroIso F).symm,
    fun h ↦ h.of_iso (TauCeti.Topology.cechCohomologyZeroIso F)⟩

end DegreeZeroCech

/-- On an empty topological space, global sections of every sheaf form a zero object. -/
theorem isZero_sheafGlobalSections_of_isEmpty
    {X : TopCat.{u}} {A : Type u'} [Category.{v} A] [HasZeroMorphisms A]
    (F : Sheaf (Opens.grothendieckTopology X) A) [IsEmpty X] :
    IsZero (F.obj.obj (op ⊤)) := by
  have htop : (⊤ : Opens X) = ⊥ := by
    ext x
    exact (IsEmpty.false x).elim
  have hT : IsTerminal (F.obj.obj (op ⊤)) :=
    TopCat.Sheaf.isTerminalOfEqEmpty (C := A) (X := X) F htop
  rw [IsZero.iff_id_eq_zero]
  exact hT.hom_ext (𝟙 _) 0

/-- The functor sending a sheaf `F` on `Opens X` to the global sections of its Grothendieck
plus construction `(F⁺)(⊤)`. -/
@[expose]
noncomputable def sheafPlusGlobalSectionsFunctor (X : TopCat.{u}) (A : Type u') [Category.{v} A]
    [∀ (P : (Opens X)ᵒᵖ ⥤ A) (U : Opens X) (S : (Opens.grothendieckTopology X).Cover U),
      HasMultiequalizer (S.index P)]
    [∀ (U : Opens X), HasColimitsOfShape ((Opens.grothendieckTopology X).Cover U)ᵒᵖ A] :
    Sheaf (Opens.grothendieckTopology X) A ⥤ A :=
  sheafToPresheaf (Opens.grothendieckTopology X) A ⋙
    (Opens.grothendieckTopology X).plusFunctor A ⋙
    (evaluation (Opens X)ᵒᵖ A).obj (op ⊤)

section PlusBasic

variable {X : TopCat.{u}} {A : Type u'} [Category.{v} A]
  [∀ (P : (Opens X)ᵒᵖ ⥤ A) (U : Opens X) (S : (Opens.grothendieckTopology X).Cover U),
    HasMultiequalizer (S.index P)]
  [∀ (U : Opens X), HasColimitsOfShape ((Opens.grothendieckTopology X).Cover U)ᵒᵖ A]

/-- Evaluation of `sheafPlusGlobalSectionsFunctor` on a sheaf `F`. -/
@[simp, grind =]
theorem sheafPlusGlobalSectionsFunctor_obj (F : Sheaf (Opens.grothendieckTopology X) A) :
    (sheafPlusGlobalSectionsFunctor X A).obj F =
      ((Opens.grothendieckTopology X).plusObj F.obj).obj (op ⊤) :=
  rfl

/-- Action of `sheafPlusGlobalSectionsFunctor` on a sheaf morphism `f`. -/
@[simp, grind =]
theorem sheafPlusGlobalSectionsFunctor_map
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    (sheafPlusGlobalSectionsFunctor X A).map f =
      ((Opens.grothendieckTopology X).plusMap f.hom).app (op ⊤) :=
  rfl

/-- Global sections of a sheaf are zero if and only if global sections of its plus construction
are zero. -/
theorem isZero_sheafGlobalSections_iff_plusGlobalSections
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    IsZero (F.obj.obj (op ⊤)) ↔
      IsZero (((Opens.grothendieckTopology X).plusObj F.obj).obj (op ⊤)) :=
  ⟨fun h ↦ h.of_iso (((Opens.grothendieckTopology X).isoToPlus F.obj F.property).app (op ⊤)).symm,
    fun h ↦ h.of_iso (((Opens.grothendieckTopology X).isoToPlus F.obj F.property).app (op ⊤))⟩

/-- On an empty space, global sections of the plus construction of any sheaf form a zero object. -/
theorem isZero_sheafGlobalSections_of_isEmpty_plus [HasZeroMorphisms A]
    (F : Sheaf (Opens.grothendieckTopology X) A) [IsEmpty X] :
    IsZero (((Opens.grothendieckTopology X).plusObj F.obj).obj (op ⊤)) :=
  (isZero_sheafGlobalSections_iff_plusGlobalSections F).mp
    (isZero_sheafGlobalSections_of_isEmpty F)

end PlusBasic

section PlusConstruction

variable {X : TopCat.{u}} {A : Type u'} [Category.{v} A] [Preadditive A]
  [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasZeroObject A]
  [∀ (P : (Opens X)ᵒᵖ ⥤ A) (U : Opens X) (S : (Opens.grothendieckTopology X).Cover U),
    HasMultiequalizer (S.index P)]
  [∀ (U : Opens X), HasColimitsOfShape ((Opens.grothendieckTopology X).Cover U)ᵒᵖ A]

/-- Canonical isomorphism between the global sections of the plus construction `(F⁺)(⊤)` and the
degree-zero Čech cohomology `Ȟ⁰(X, F)` for a sheaf `F` on `Opens X`. -/
noncomputable def sheafPlusGlobalSectionsCechZeroIso (F : Sheaf (Opens.grothendieckTopology X) A) :
    ((Opens.grothendieckTopology X).plusObj F.obj).obj (op ⊤) ≅
      (TauCeti.Topology.cechCohomology X A 0).obj F.obj :=
  (((Opens.grothendieckTopology X).isoToPlus F.obj F.property).app (op ⊤)).symm ≪≫
    TauCeti.Topology.cechCohomologyZeroIso F

/-- Composing the canonical map `F(⊤) ⟶ (F⁺)(⊤)` with `sheafPlusGlobalSectionsCechZeroIso` recovers
`TauCeti.Topology.cechCohomologyZeroIso`. -/
@[reassoc (attr := simp)]
theorem toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) ≫
        (sheafPlusGlobalSectionsCechZeroIso F).hom =
      (TauCeti.Topology.cechCohomologyZeroIso F).hom := by
  have hhom :
      (((Opens.grothendieckTopology X).isoToPlus F.obj F.property).app (op ⊤)).hom =
        ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) := by
    simp [GrothendieckTopology.isoToPlus_hom]
  rw [sheafPlusGlobalSectionsCechZeroIso, Iso.trans_hom, Iso.symm_hom, ← hhom,
    Iso.hom_inv_id_assoc]

/-- Composing the inverse of `cechCohomologyZeroIso` with `toPlus` yields the inverse of
`sheafPlusGlobalSectionsCechZeroIso`. -/
@[reassoc]
theorem cechZeroIso_inv_comp_toPlus (F : Sheaf (Opens.grothendieckTopology X) A) :
    (TauCeti.Topology.cechCohomologyZeroIso F).inv ≫
        ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) =
      (sheafPlusGlobalSectionsCechZeroIso F).inv := by
  have hhom :
      (((Opens.grothendieckTopology X).isoToPlus F.obj F.property).app (op ⊤)).hom =
        ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) := by
    simp [GrothendieckTopology.isoToPlus_hom]
  rw [sheafPlusGlobalSectionsCechZeroIso, Iso.trans_inv, Iso.symm_inv, hhom]

attribute [scoped simp] cechZeroIso_inv_comp_toPlus cechZeroIso_inv_comp_toPlus_assoc

/-- Naturality of the identification `(F⁺)(⊤) ≅ Ȟ⁰(X, F)` with respect to sheaf morphisms
`f : F ⟶ G`. -/
@[reassoc]
theorem cechZeroIso_sheafGlobalSections_nat
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    ((Opens.grothendieckTopology X).plusMap f.hom).app (op ⊤) ≫
        (sheafPlusGlobalSectionsCechZeroIso G).hom =
      (sheafPlusGlobalSectionsCechZeroIso F).hom ≫
        (TauCeti.Topology.cechCohomology X A 0).map f.hom := by
  have : IsIso (((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤)) := by
    have := (Opens.grothendieckTopology X).isIso_toPlus_of_isSheaf F.obj F.property
    infer_instance
  rw [← cancel_epi (((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤))]
  have hnat :
      ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) ≫
          ((Opens.grothendieckTopology X).plusMap f.hom).app (op ⊤) =
        f.hom.app (op ⊤) ≫ ((Opens.grothendieckTopology X).toPlus G.obj).app (op ⊤) :=
    (congrArg (fun η ↦ η.app (op ⊤))
      ((Opens.grothendieckTopology X).toPlus_naturality f.hom)).symm
  rw [← Category.assoc, hnat, Category.assoc,
    toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom G,
    ← Category.assoc, toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom F,
    TauCeti.Topology.cechCohomologyZeroIso_hom_naturality F f]

/-- Naturality of the inverse isomorphism `Ȟ⁰(X, F) ≅ (F⁺)(⊤)` with respect to sheaf morphisms. -/
@[reassoc]
theorem cechZeroIso_sheafGlobalSections_inv_nat
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    (TauCeti.Topology.cechCohomology X A 0).map f.hom ≫
        (sheafPlusGlobalSectionsCechZeroIso G).inv =
      (sheafPlusGlobalSectionsCechZeroIso F).inv ≫
        ((Opens.grothendieckTopology X).plusMap f.hom).app (op ⊤) := by
  rw [Iso.comp_inv_eq, Category.assoc, cechZeroIso_sheafGlobalSections_nat f, Iso.inv_hom_id_assoc]

end PlusConstruction

/-- Natural isomorphism between global sections of the plus construction and degree-zero Čech
cohomology on `Sheaf (Opens.grothendieckTopology X) A`. -/
noncomputable def sheafPlusGlobalSectionsCechZeroNatIso (X : TopCat.{u}) (A : Type u')
    [Category.{v} A] [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
    [HasColimitsOfShape (PointOpenCover X) A] [HasZeroObject A]
    [∀ (P : (Opens X)ᵒᵖ ⥤ A) (U : Opens X) (S : (Opens.grothendieckTopology X).Cover U),
      HasMultiequalizer (S.index P)]
    [∀ (U : Opens X), HasColimitsOfShape ((Opens.grothendieckTopology X).Cover U)ᵒᵖ A] :
    sheafPlusGlobalSectionsFunctor X A ≅
      sheafToPresheaf (Opens.grothendieckTopology X) A ⋙ TauCeti.Topology.cechCohomology X A 0 :=
  NatIso.ofComponents (fun F ↦ sheafPlusGlobalSectionsCechZeroIso F)
    (fun f ↦ cechZeroIso_sheafGlobalSections_nat f)

section PlusConstructionCorollaries

variable {X : TopCat.{u}} {A : Type u'} [Category.{v} A] [Preadditive A]
  [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasZeroObject A]
  [∀ (P : (Opens X)ᵒᵖ ⥤ A) (U : Opens X) (S : (Opens.grothendieckTopology X).Cover U),
    HasMultiequalizer (S.index P)]
  [∀ (U : Opens X), HasColimitsOfShape ((Opens.grothendieckTopology X).Cover U)ᵒᵖ A]

/-- Forward component of `sheafPlusGlobalSectionsCechZeroNatIso` at a sheaf `F`. -/
@[simp, grind =]
theorem sheafPlusGlobalSectionsCechZeroNatIso_hom_app
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    (sheafPlusGlobalSectionsCechZeroNatIso X A).hom.app F =
      (sheafPlusGlobalSectionsCechZeroIso F).hom := by
  rfl

/-- Inverse component of `sheafPlusGlobalSectionsCechZeroNatIso` at a sheaf `F`. -/
@[simp, grind =]
theorem sheafPlusGlobalSectionsCechZeroNatIso_inv_app
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    (sheafPlusGlobalSectionsCechZeroNatIso X A).inv.app F =
      (sheafPlusGlobalSectionsCechZeroIso F).inv := by
  rfl

/-- A morphism of sheaves induces an isomorphism on degree-zero Čech cohomology if and only if
its induced map on global sections of the plus construction is an isomorphism. -/
theorem isIso_cechCohomologyZero_map_iff_plusGlobalSections
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    IsIso ((TauCeti.Topology.cechCohomology X A 0).map f.hom) ↔
      IsIso (((Opens.grothendieckTopology X).plusMap f.hom).app (op ⊤)) := by
  rw [← isIso_comp_left_iff (sheafPlusGlobalSectionsCechZeroIso F).hom,
    ← cechZeroIso_sheafGlobalSections_nat f, isIso_comp_right_iff]

/-- Cover-level augmentation formula for `toPlus ≫ sheafPlusGlobalSectionsCechZeroIso.hom` at any
point open cover `U`. -/
theorem toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom_eq_augmentation
    (F : Sheaf (Opens.grothendieckTopology X) A) (U : PointOpenCover X) :
    ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) ≫
        (sheafPlusGlobalSectionsCechZeroIso F).hom =
      (HomologicalComplex.singleObjHomologySelfIso _ 0 _).inv ≫
        HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechAugmentation U.opens isTerminalTop F.obj) 0 ≫
        (TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) 0 U).app F.obj := by
  rw [toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom,
    TauCeti.Topology.cechCohomologyZeroIso_hom F U]

/-- Cover-level augmentation formula for `(sheafPlusGlobalSectionsCechZeroIso F).hom` at any point
open cover `U`. -/
theorem sheafPlusGlobalSectionsCechZeroIso_hom_eq_augmentation
    (F : Sheaf (Opens.grothendieckTopology X) A) (U : PointOpenCover X) :
    (sheafPlusGlobalSectionsCechZeroIso F).hom =
      (((Opens.grothendieckTopology X).isoToPlus F.obj F.property).app (op ⊤)).inv ≫
        (HomologicalComplex.singleObjHomologySelfIso _ 0 _).inv ≫
        HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechAugmentation U.opens isTerminalTop F.obj) 0 ≫
        (TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) 0 U).app F.obj := by
  rw [sheafPlusGlobalSectionsCechZeroIso, Iso.trans_hom, Iso.symm_hom,
    TauCeti.Topology.cechCohomologyZeroIso_hom F U]

end PlusConstructionCorollaries

/-! ### 2. Cofinal Finite-Cover Reduction on Compact Spaces -/

/-- On a compact space `X`, the Čech cohomology of a presheaf `P` computed as the colimit over
finite open covers is canonically isomorphic to the full Čech cohomology `Ȟⁿ(X, P)`. -/
noncomputable def compactSpaceCechIsoFiniteCoverColimit
    (X : TopCat.{u}) (A : Type u') [Category.{v} A] [Preadditive A]
    [HasProducts.{u} A] [CategoryWithHomology A]
    [HasColimitsOfShape (PointOpenCover X) A] (n : ℕ)
    [CompactSpace X] [HasColimitsOfShape (FiniteOpenCover X) A]
    (P : (Opens X)ᵒᵖ ⥤ A) :
    (TauCeti.CategoryTheory.cechCohomology A
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n).obj P ≅
      (TauCeti.Topology.cechCohomology X A n).obj P :=
  (TauCeti.Topology.finiteCechCohomologyIso X A n).app P

section CompactFiniteCover

variable {X : TopCat.{u}} {A : Type u'} [Category.{v} A] [Preadditive A]
  [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [CompactSpace X] [HasColimitsOfShape (FiniteOpenCover X) A]

/-- Forward morphism of `compactSpaceCechIsoFiniteCoverColimit`. -/
theorem compactSpaceCechIsoFiniteCoverColimit_hom (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A) :
    (compactSpaceCechIsoFiniteCoverColimit X A n P).hom =
      (TauCeti.Topology.finiteCechCohomologyIso X A n).hom.app P := by
  rfl

/-- Inverse morphism of `compactSpaceCechIsoFiniteCoverColimit`. -/
theorem compactSpaceCechIsoFiniteCoverColimit_inv (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A) :
    (compactSpaceCechIsoFiniteCoverColimit X A n P).inv =
      (TauCeti.Topology.finiteCechCohomologyIso X A n).inv.app P := by
  rfl

/-- Naturality of the forward isomorphism `compactSpaceCechIsoFiniteCoverColimit`. -/
@[reassoc]
theorem compactSpaceCechIsoFiniteCoverColimit_hom_naturality (n : ℕ)
    {P Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    (TauCeti.CategoryTheory.cechCohomology A
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n).map α ≫
        (compactSpaceCechIsoFiniteCoverColimit X A n Q).hom =
      (compactSpaceCechIsoFiniteCoverColimit X A n P).hom ≫
        (TauCeti.Topology.cechCohomology X A n).map α :=
  (TauCeti.Topology.finiteCechCohomologyIso X A n).hom.naturality α

/-- Naturality of the inverse isomorphism `compactSpaceCechIsoFiniteCoverColimit`. -/
@[reassoc]
theorem compactSpaceCechIsoFiniteCoverColimit_inv_naturality (n : ℕ)
    {P Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    (TauCeti.Topology.cechCohomology X A n).map α ≫
        (compactSpaceCechIsoFiniteCoverColimit X A n Q).inv =
      (compactSpaceCechIsoFiniteCoverColimit X A n P).inv ≫
        (TauCeti.CategoryTheory.cechCohomology A
          (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n).map α :=
  (TauCeti.Topology.finiteCechCohomologyIso X A n).inv.naturality α

/-- Compatibility of `compactSpaceCechIsoFiniteCoverColimit.hom` with the finite-cover colimit
inclusions `cechCohomologyι` and the canonical open-cover maps `toCechCohomology`. -/
@[reassoc (attr := simp)]
theorem finiteCover_iota_comp_compactSpace_cechIso_hom (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A)
    (W : FiniteOpenCover X) :
    (TauCeti.CategoryTheory.cechCohomologyι FiniteOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n W).app P ≫
        (compactSpaceCechIsoFiniteCoverColimit X A n P).hom =
      (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P :=
  congrArg (fun η ↦ η.app P)
    (TauCeti.Topology.cechCohomologyι_comp_finiteCechCohomologyIso_hom X A n W)

/-- Compatibility of `compactSpaceCechIsoFiniteCoverColimit.inv` with any open cover refined by
a finite open cover `W`. -/
@[reassoc]
theorem finiteCover_toCechCohomology_comp_compactSpace_cechIso_inv (n : ℕ)
    (P : (Opens X)ᵒᵖ ⥤ A) {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U)
    (W : FiniteOpenCover X) (φ : W.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) :
    (TauCeti.Topology.toCechCohomology A n U hU).app P ≫
        (compactSpaceCechIsoFiniteCoverColimit X A n P).inv =
      (TauCeti.CategoryTheory.cechComplexHomologyMap A n φ).app P ≫
        (TauCeti.CategoryTheory.cechCohomologyι FiniteOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n W).app P :=
  congrArg (fun η ↦ η.app P)
    (TauCeti.Topology.toCechCohomology_comp_finiteCechCohomologyIso_inv X A n U hU W φ)

omit [HasColimitsOfShape (FiniteOpenCover X) A] in
/-- Extensionality for morphisms out of the Čech cohomology of a presheaf on a compact space:
two morphisms coincide as soon as their precompositions with every finite open cover coincide. -/
theorem compactSpace_cechCohomology_hom_ext (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A) {Y : A}
    {g₁ g₂ : (TauCeti.Topology.cechCohomology X A n).obj P ⟶ Y}
    (h : ∀ W : FiniteOpenCover X,
      (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P ≫ g₁ =
        (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P ≫ g₂) :
    g₁ = g₂ := by
  apply TauCeti.CategoryTheory.cechCohomology_obj_hom_ext
  intro U
  have hU : (TauCeti.CategoryTheory.cechCohomologyι PointOpenCover.toFormalCoproduct
      (fun _ _ h ↦ h) n U).app P =
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P :=
    (congrArg (fun η ↦ η.app P) (TauCeti.Topology.toCechCohomology_opens A n U)).symm
  obtain ⟨W, ⟨φ⟩⟩ := FiniteOpenCover.exists_refinement U.opens U.isOpenCover
  have hfac :
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P =
        (TauCeti.CategoryTheory.cechComplexHomologyMap A n φ).app P ≫
          (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P :=
    (congrArg (fun η ↦ η.app P)
      (TauCeti.Topology.cechComplexHomologyMap_comp_toCechCohomology (X := X) (A := A) (n := n)
        φ U.isOpenCover W.isOpenCover)).symm
  have h1 : (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫ g₁ =
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫ g₂ := by
    rw [hfac, Category.assoc, Category.assoc, h W]
  exact (congrArg (· ≫ g₁) hU).trans (h1.trans (congrArg (· ≫ g₂) hU.symm))

/-- Universal morphism out of the Čech cohomology of a presheaf on a compact space constructed
from a refinement-compatible family of morphisms indexed strictly by finite open covers. -/
noncomputable def compactSpaceCechCohomologyDesc (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A) {Y : A}
    (f : ∀ W : FiniteOpenCover X, ((cechComplexFunctor W.opens).obj P).homology n ⟶ Y)
    (hf : ∀ ⦃W₁ W₂ : FiniteOpenCover X⦄, W₁ ≤ W₂ →
      ∀ φ : W₂.toFormalCoproduct ⟶ W₁.toFormalCoproduct,
        HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap P φ) n ≫ f W₂ =
          f W₁) :
    (TauCeti.Topology.cechCohomology X A n).obj P ⟶ Y :=
  (compactSpaceCechIsoFiniteCoverColimit X A n P).inv ≫
    TauCeti.CategoryTheory.cechCohomologyDesc FiniteOpenCover.toFormalCoproduct
      (fun _ _ h ↦ h) n f hf

/-- Precomposing `compactSpaceCechCohomologyDesc` with the canonical map from a finite open
cover `W` recovers the specified component `f W`. -/
@[reassoc (attr := simp)]
theorem finiteCover_toCechCohomology_comp_desc (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A) {Y : A}
    (f : ∀ W : FiniteOpenCover X, ((cechComplexFunctor W.opens).obj P).homology n ⟶ Y)
    (hf : ∀ ⦃W₁ W₂ : FiniteOpenCover X⦄, W₁ ≤ W₂ →
      ∀ φ : W₂.toFormalCoproduct ⟶ W₁.toFormalCoproduct,
        HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap P φ) n ≫ f W₂ =
          f W₁)
    (W : FiniteOpenCover X) :
    (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P ≫
        compactSpaceCechCohomologyDesc n P f hf = f W := by
  have h1 :
      (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P ≫
          (compactSpaceCechIsoFiniteCoverColimit X A n P).inv =
        (TauCeti.CategoryTheory.cechCohomologyι FiniteOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n W).app P :=
    (Iso.comp_inv_eq _).mpr (finiteCover_iota_comp_compactSpace_cechIso_hom n P W).symm
  rw [compactSpaceCechCohomologyDesc, ← Category.assoc, h1]
  exact TauCeti.CategoryTheory.cechCohomologyι_app_cechCohomologyDesc
    FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n f hf W

/-- Vanishing of Čech cohomology on a compact space is equivalent to vanishing of its finite-cover
colimit presentation. -/
theorem compactSpace_isZero_cechCohomology_iff_finiteCover (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A) :
    IsZero ((TauCeti.Topology.cechCohomology X A n).obj P) ↔
      IsZero ((TauCeti.CategoryTheory.cechCohomology A
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n).obj P) :=
  ⟨fun h ↦ h.of_iso (compactSpaceCechIsoFiniteCoverColimit X A n P),
    fun h ↦ h.of_iso (compactSpaceCechIsoFiniteCoverColimit X A n P).symm⟩

omit [HasColimitsOfShape (FiniteOpenCover X) A] in
/-- On a compact space, the canonical map from any open cover into Čech cohomology factors through
a finite open cover. -/
theorem compactSpace_cechCohomology_exists_finiteCover_factor (n : ℕ) (P : (Opens X)ᵒᵖ ⥤ A)
    {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    ∃ (W : FiniteOpenCover X) (φ : W.toFormalCoproduct ⟶ FormalCoproduct.mk ι U),
      (TauCeti.Topology.toCechCohomology A n U hU).app P =
        (TauCeti.CategoryTheory.cechComplexHomologyMap A n φ).app P ≫
          (TauCeti.Topology.toCechCohomology A n W.opens W.isOpenCover).app P := by
  obtain ⟨W, ⟨φ⟩⟩ := FiniteOpenCover.exists_refinement U hU
  refine ⟨W, φ, ?_⟩
  have hcomp :=
    congrArg (fun η ↦ η.app P)
      (TauCeti.Topology.cechComplexHomologyMap_comp_toCechCohomology (X := X) (A := A) (n := n)
        φ hU W.isOpenCover)
  exact hcomp.symm

section CompactDegreeZeroSheaf

variable [HasZeroObject A]

/-- On a compact space `X`, global sections of a sheaf `F` are canonically isomorphic to the
degree-zero Čech cohomology computed over finite open covers. -/
noncomputable def compactSpaceCechZeroIsoFiniteCoverColimit
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    F.obj.obj (op ⊤) ≅
      (TauCeti.CategoryTheory.cechCohomology A
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).obj F.obj :=
  TauCeti.Topology.cechCohomologyZeroIso F ≪≫
    (compactSpaceCechIsoFiniteCoverColimit X A 0 F.obj).symm

/-- Naturality of the forward isomorphism `compactSpaceCechZeroIsoFiniteCoverColimit`. -/
@[reassoc]
theorem compactSpace_cechZeroIso_finiteCoverColimit_hom_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    f.hom.app (op ⊤) ≫ (compactSpaceCechZeroIsoFiniteCoverColimit G).hom =
      (compactSpaceCechZeroIsoFiniteCoverColimit F).hom ≫
        (TauCeti.CategoryTheory.cechCohomology A
          (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).map f.hom := by
  rw [compactSpaceCechZeroIsoFiniteCoverColimit, compactSpaceCechZeroIsoFiniteCoverColimit,
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc,
    TauCeti.Topology.cechCohomologyZeroIso_hom_naturality F f, Category.assoc,
    compactSpaceCechIsoFiniteCoverColimit_inv_naturality 0 f.hom, Category.assoc]

/-- Naturality of the inverse isomorphism `compactSpaceCechZeroIsoFiniteCoverColimit`. -/
@[reassoc]
theorem compactSpace_cechZeroIso_finiteCoverColimit_inv_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    (TauCeti.CategoryTheory.cechCohomology A
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).map f.hom ≫
        (compactSpaceCechZeroIsoFiniteCoverColimit G).inv =
      (compactSpaceCechZeroIsoFiniteCoverColimit F).inv ≫ f.hom.app (op ⊤) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    compactSpace_cechZeroIso_finiteCoverColimit_hom_naturality f, Iso.inv_hom_id_assoc]

variable [∀ (P : (Opens X)ᵒᵖ ⥤ A) (U : Opens X) (S : (Opens.grothendieckTopology X).Cover U),
    HasMultiequalizer (S.index P)]
  [∀ (U : Opens X), HasColimitsOfShape ((Opens.grothendieckTopology X).Cover U)ᵒᵖ A]

/-- On a compact space `X`, global sections of the plus construction `(F⁺)(⊤)` are canonically
isomorphic to the degree-zero Čech cohomology computed over finite open covers. -/
noncomputable def compactSpaceCechPlusZeroIsoFiniteCoverColimit
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    ((Opens.grothendieckTopology X).plusObj F.obj).obj (op ⊤) ≅
      (TauCeti.CategoryTheory.cechCohomology A
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).obj F.obj :=
  sheafPlusGlobalSectionsCechZeroIso F ≪≫
    (compactSpaceCechIsoFiniteCoverColimit X A 0 F.obj).symm

/-- Naturality of `compactSpaceCechPlusZeroIsoFiniteCoverColimit` for sheaf morphisms. -/
@[reassoc]
theorem compactSpace_cechPlusZeroIso_finiteCoverColimit_hom_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) A} (f : F ⟶ G) :
    ((Opens.grothendieckTopology X).plusMap f.hom).app (op ⊤) ≫
        (compactSpaceCechPlusZeroIsoFiniteCoverColimit G).hom =
      (compactSpaceCechPlusZeroIsoFiniteCoverColimit F).hom ≫
        (TauCeti.CategoryTheory.cechCohomology A
          (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).map f.hom := by
  rw [compactSpaceCechPlusZeroIsoFiniteCoverColimit, compactSpaceCechPlusZeroIsoFiniteCoverColimit,
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc,
    cechZeroIso_sheafGlobalSections_nat f, Category.assoc,
    compactSpaceCechIsoFiniteCoverColimit_inv_naturality 0 f.hom, Category.assoc]

/-- Compatibility of `toPlus` with `compactSpaceCechPlusZeroIsoFiniteCoverColimit`. -/
@[reassoc (attr := simp)]
theorem toPlus_comp_sheafPlusGlobalSections_compactSpace_hom
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    ((Opens.grothendieckTopology X).toPlus F.obj).app (op ⊤) ≫
        (compactSpaceCechPlusZeroIsoFiniteCoverColimit F).hom =
      (compactSpaceCechZeroIsoFiniteCoverColimit F).hom := by
  rw [compactSpaceCechPlusZeroIsoFiniteCoverColimit, compactSpaceCechZeroIsoFiniteCoverColimit,
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    toPlus_comp_sheafPlusGlobalSectionsCechZeroIso_hom]

end CompactDegreeZeroSheaf

end CompactFiniteCover

/-! ### 3. Representable-Colimit Density and Local Finite Presentability of `Opens`-Presheaves -/

section OpensPresheafPresentable

/-- Explicit isomorphism identifying the covariant representable `coyoneda.obj (op (op U))` on
`(Opens X)ᵒᵖ` with the contravariant representable `yoneda.obj U`. -/
def coyonedaOpIsoYoneda (X : TopCat.{u}) (U : Opens X) :
    coyoneda.obj (op (op U)) ≅ yoneda.obj U where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom (fun f ↦ f.unop)
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom (fun g ↦ g.op)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Evaluation of `(coyonedaOpIsoYoneda X U).hom` on a morphism `f : op U ⟶ V`. -/
@[simp, grind =]
theorem coyoneda_op_iso_yoneda_hom_app (X : TopCat.{u}) (U : Opens X)
    (V : (Opens X)ᵒᵖ) (f : op U ⟶ V) :
    (coyonedaOpIsoYoneda X U).hom.app V f = f.unop := by
  rfl

/-- Evaluation of `(coyonedaOpIsoYoneda X U).inv` on a morphism `g : V.unop ⟶ U`. -/
@[simp, grind =]
theorem coyoneda_op_iso_yoneda_inv_app (X : TopCat.{u}) (U : Opens X)
    (V : (Opens X)ᵒᵖ) (g : V.unop ⟶ U) :
    (coyonedaOpIsoYoneda X U).inv.app V g = g.op := by
  rfl

/-- Representable-colimit density on `Opens X`: every presheaf `F : (Opens X)ᵒᵖ ⥤ Type u` is
canonically the colimit of its coyoneda diagram indexed by `(F.Elements)ᵒᵖ`. -/
def coyonedaCoconeOpensPresheafDensity {X : TopCat.{u}} (F : (Opens X)ᵒᵖ ⥤ Type u) :
    Limits.IsColimit (Functor.Elements.coyonedaCocone F) :=
  Functor.Elements.isColimitCoyonedaCocone F

/-- Triangle identity for the canonical representable-colimit cocone on `F : (Opens X)ᵒᵖ ⥤ Type u`.
-/
@[reassoc]
theorem opensPresheaf_colimit_fac {X : TopCat.{u}} (F : (Opens X)ᵒᵖ ⥤ Type u)
    (s : Limits.Cocone ((Functor.Elements.π F).op ⋙ coyoneda)) (j : (F.Elements)ᵒᵖ) :
    (Functor.Elements.coyonedaCocone F).ι.app j ≫
        (coyonedaCoconeOpensPresheafDensity F).desc s =
      s.ι.app j :=
  (coyonedaCoconeOpensPresheafDensity F).fac s j

/-- Pointwise evaluation formula for the colimit descent morphism of `coyonedaCocone F` at an open
set `U` and section `x : F.obj U`. -/
theorem opensPresheaf_colimit_desc_app {X : TopCat.{u}} (F : (Opens X)ᵒᵖ ⥤ Type u)
    (s : Limits.Cocone ((Functor.Elements.π F).op ⋙ coyoneda))
    (U : (Opens X)ᵒᵖ) (x : F.obj U) :
    ((coyonedaCoconeOpensPresheafDensity F).desc s).app U x =
      (s.ι.app (op (Functor.elementsMk F U x))).app U (𝟙 U) := by
  have hfac :=
    congrFun
      (congrArg (fun η ↦ (η.app U : _ → _))
        (opensPresheaf_colimit_fac F s (op (Functor.elementsMk F U x))))
      (𝟙 U)
  simpa [Functor.Elements.coyonedaCocone_def, Functor.elementsMk] using hfac

/-- Uniqueness of morphisms out of `F : (Opens X)ᵒᵖ ⥤ Type u` determined by their restrictions
along all representable cocone legs `coyonedaCocone F`. -/
theorem opensPresheaf_hom_ext_of_coyoneda {X : TopCat.{u}}
    {F G : (Opens X)ᵒᵖ ⥤ Type u} {f g : F ⟶ G}
    (h : ∀ j : (F.Elements)ᵒᵖ,
      (Functor.Elements.coyonedaCocone F).ι.app j ≫ f =
        (Functor.Elements.coyonedaCocone F).ι.app j ≫ g) :
    f = g :=
  (coyonedaCoconeOpensPresheafDensity F).hom_ext h

/-- The presheaf category `(Opens X)ᵒᵖ ⥤ Type u` of any topological space `X` is locally finitely
presentable. -/
theorem opensPresheaf_locallyFinitelyPresentable (X : TopCat.{u}) :
    IsLocallyFinitelyPresentable.{u} ((Opens X)ᵒᵖ ⥤ Type u) :=
  isLocallyFinitelyPresentable_presheaf_type (Opens X)

/-- The presheaf category `(Opens X)ᵒᵖ ⥤ Type u` is well-powered. -/
theorem opensPresheaf_wellPowered (X : TopCat.{u}) :
    WellPowered.{u} ((Opens X)ᵒᵖ ⥤ Type u) := by
  have : IsLocallyFinitelyPresentable.{u} ((Opens X)ᵒᵖ ⥤ Type u) :=
    opensPresheaf_locallyFinitelyPresentable X
  exact wellPowered_of_isLocallyPresentable ((Opens X)ᵒᵖ ⥤ Type u)

/-- Every presheaf `F : (Opens X)ᵒᵖ ⥤ Type u` has a `u`-small type of subobjects. -/
theorem opensPresheaf_small_subobject (X : TopCat.{u}) (F : (Opens X)ᵒᵖ ⥤ Type u) :
    Small.{u} (Subobject F) := by
  have : IsLocallyFinitelyPresentable.{u} ((Opens X)ᵒᵖ ⥤ Type u) :=
    opensPresheaf_locallyFinitelyPresentable X
  exact small_subobject_of_isLocallyPresentable F

/-- Every contravariant representable `yoneda.obj U` on `Opens X` is finitely presentable. -/
theorem opensPresheaf_isFinitelyPresentable_yoneda (X : TopCat.{u}) (U : Opens X) :
    IsFinitelyPresentable.{u} (yoneda.obj U) :=
  inferInstance

/-- Every covariant representable `coyoneda.obj (op (op U))` in `(Opens X)ᵒᵖ ⥤ Type u` is
finitely presentable. -/
theorem opensPresheaf_isFinitelyPresentable_coyoneda (X : TopCat.{u}) (U : Opens X) :
    IsFinitelyPresentable.{u} (coyoneda.obj (op (op U))) :=
  inferInstance

/-- Cardinal-presentability characterization for presheaves on `Opens X` when the arrow category
`Arrow (Opens X)` has cardinality strictly below a regular cardinal `κ`. -/
theorem opensPresheaf_isCardinalPresentable_iff (X : TopCat.{u})
    (F : (Opens X)ᵒᵖ ⥤ Type u) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hArr : HasCardinalLT (Arrow (Opens X)) κ) :
    IsCardinalPresentable F κ ↔ HasCardinalLT (Σ U : (Opens X)ᵒᵖ, F.obj U) κ :=
  isCardinalPresentable_presheaf_type_iff_of_hasCardinalLT_arrow F κ hArr

/-- On a space `X` with finitely many open sets, a presheaf `F : (Opens X)ᵒᵖ ⥤ Type u` is
finitely presentable if and only if its total set of sections `Σ U, F.obj U` is finite. -/
theorem opensPresheaf_isFinitelyPresentable_iff_finite_elements (X : TopCat.{u})
    [Finite (Opens X)] (F : (Opens X)ᵒᵖ ⥤ Type u) :
    IsFinitelyPresentable.{u} F ↔ Finite (Σ U : (Opens X)ᵒᵖ, F.obj U) := by
  classical
  let _ : Fintype (Opens X) := Fintype.ofFinite (Opens X)
  let _ : ∀ U V : Opens X, Fintype (U ⟶ V) := fun U V ↦ Fintype.ofFinite (U ⟶ V)
  let _ : FinCategory (Opens X) := {}
  exact isFinitelyPresentable_presheaf_type_iff F

/-- On a finite topological space `X`, a presheaf `F : (Opens X)ᵒᵖ ⥤ Type u` is finitely
presentable if and only if its total set of sections `Σ U, F.obj U` is finite. -/
theorem opensPresheaf_isFinitelyPresentable_iff_of_finite_space (X : TopCat.{u}) [Finite X]
    (F : (Opens X)ᵒᵖ ⥤ Type u) :
    IsFinitelyPresentable.{u} F ↔ Finite (Σ U : (Opens X)ᵒᵖ, F.obj U) := by
  have : Finite (Opens X) := Finite.of_injective (fun U : Opens X ↦ (U : Set X))
    SetLike.coe_injective
  exact opensPresheaf_isFinitelyPresentable_iff_finite_elements X F

end OpensPresheafPresentable

/-! ### 4. Concrete Non-Degenerate Sanity Checks and Separation Examples -/

section Examples

private abbrev cechPresentableTwoPointSpace : TopCat.{u} :=
  TopCat.of (ULift.{u} Bool)

private abbrev cechPresentableEmptySpace : TopCat.{u} :=
  TopCat.of (ULift.{u} PEmpty)

private noncomputable def cechPresentableTwoPointSheaf :
    Sheaf (Opens.grothendieckTopology cechPresentableTwoPointSpace.{u})
      AddCommGrpCat.{u} := by
  classical
  exact skyscraperSheaf (X := cechPresentableTwoPointSpace.{u})
    (ULift.up true) (AddCommGrpCat.of (ULift.{u} ℤ))

private noncomputable def cechPresentableTwoPointGlobalSectionsIso :
    cechPresentableTwoPointSheaf.{u}.obj.obj (op ⊤) ≅
      AddCommGrpCat.of (ULift.{u} ℤ) := by
  classical
  exact TauCeti.Topology.skyscraperSheafGlobalSectionsIso
    (X := cechPresentableTwoPointSpace.{u})
    (ULift.up true) (AddCommGrpCat.of (ULift.{u} ℤ))

private theorem twoPoint_not_isZero_globalSections :
    ¬ IsZero (cechPresentableTwoPointSheaf.{u}.obj.obj (op ⊤)) := by
  intro hzero
  have hZ : IsZero (AddCommGrpCat.of (ULift.{u} ℤ)) :=
    hzero.of_iso cechPresentableTwoPointGlobalSectionsIso.symm
  have hsub : Subsingleton (ULift.{u} ℤ) :=
    (AddCommGrpCat.isZero_iff_subsingleton).mp hZ
  have h01 : (ULift.up (0 : ℤ) : ULift.{u} ℤ) = ULift.up (1 : ℤ) :=
    Subsingleton.elim _ _
  have : (0 : ℤ) = 1 := congrArg ULift.down h01
  omega

private theorem twoPoint_not_isZero_cechZero :
    ¬ IsZero ((TauCeti.Topology.cechCohomology cechPresentableTwoPointSpace.{u}
      AddCommGrpCat.{u} 0).obj cechPresentableTwoPointSheaf.{u}.obj) := by
  intro hzero
  exact twoPoint_not_isZero_globalSections.{u}
    ((isZero_sheafGlobalSections_iff_cechCohomologyZero
      cechPresentableTwoPointSheaf.{u}).mpr hzero)

-- Sanity check: `cechZeroIso_sheafGlobalSections_nat` on a non-zero skyscraper sheaf over the
-- discrete two-point compact space `ULift.{u} Bool` with the doubling endomorphism `2 • 𝟙 F`.
example :
    let F := cechPresentableTwoPointSheaf.{u}
    let f : F ⟶ F := (2 : ℤ) • 𝟙 F
    (((Opens.grothendieckTopology cechPresentableTwoPointSpace.{u}).plusMap f.hom).app
          (op ⊤) ≫ (sheafPlusGlobalSectionsCechZeroIso F).hom =
        (sheafPlusGlobalSectionsCechZeroIso F).hom ≫
          (TauCeti.Topology.cechCohomology cechPresentableTwoPointSpace.{u}
            AddCommGrpCat.{u} 0).map f.hom) ∧
      ¬ IsZero ((TauCeti.Topology.cechCohomology cechPresentableTwoPointSpace.{u}
        AddCommGrpCat.{u} 0).obj F.obj) :=
  ⟨cechZeroIso_sheafGlobalSections_nat _, twoPoint_not_isZero_cechZero.{u}⟩

-- Sanity check: finite-cover cofinality and degree-zero identification on `ULift.{u} Bool`
-- with non-zero finite-cover Čech cohomology.
example :
    let X := cechPresentableTwoPointSpace.{u}
    let F := cechPresentableTwoPointSheaf.{u}
    Nonempty ((TauCeti.CategoryTheory.cechCohomology AddCommGrpCat.{u}
          (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).obj F.obj ≅
        (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).obj F.obj) ∧
      Nonempty (F.obj.obj (op ⊤) ≅
        (TauCeti.CategoryTheory.cechCohomology AddCommGrpCat.{u}
          (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).obj F.obj) ∧
      ¬ IsZero ((TauCeti.CategoryTheory.cechCohomology AddCommGrpCat.{u}
        (FiniteOpenCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) 0).obj F.obj) := by
  let X := cechPresentableTwoPointSpace.{u}
  let F := cechPresentableTwoPointSheaf.{u}
  refine ⟨⟨compactSpaceCechIsoFiniteCoverColimit X AddCommGrpCat.{u} 0 F.obj⟩,
    ⟨compactSpaceCechZeroIsoFiniteCoverColimit F⟩, ?_⟩
  intro hzero
  exact twoPoint_not_isZero_cechZero.{u}
    ((compactSpace_isZero_cechCohomology_iff_finiteCover 0 F.obj).mpr hzero)

-- Sanity check: vanishing of global sections and plus-construction global sections on the empty
-- space `ULift.{u} PEmpty`, plus an inhabited sheaf witness.
example (F : Sheaf (Opens.grothendieckTopology cechPresentableEmptySpace.{u}) AddCommGrpCat.{u}) :
    IsZero (F.obj.obj (op ⊤)) ∧
      IsZero (((Opens.grothendieckTopology cechPresentableEmptySpace.{u}).plusObj
        F.obj).obj (op ⊤)) :=
  ⟨isZero_sheafGlobalSections_of_isEmpty F,
    isZero_sheafGlobalSections_of_isEmpty_plus F⟩

example :
    ∃ F : Sheaf (Opens.grothendieckTopology cechPresentableEmptySpace.{u})
        AddCommGrpCat.{u},
      IsZero (F.obj.obj (op ⊤)) := by
  let Z : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} PUnit)
  have hZ : IsZero Z := AddCommGrpCat.isZero_iff_subsingleton.mpr inferInstance
  let F : Sheaf (Opens.grothendieckTopology cechPresentableEmptySpace.{u})
      AddCommGrpCat.{u} :=
    ⟨(Functor.const _).obj Z,
      Presheaf.isSheaf_of_isTerminal (Opens.grothendieckTopology _) hZ.isTerminal⟩
  exact ⟨F, isZero_sheafGlobalSections_of_isEmpty F⟩

private theorem twoPoint_finite_opens :
    Finite (Opens cechPresentableTwoPointSpace.{u}) :=
  Finite.of_injective
    (fun U : Opens cechPresentableTwoPointSpace.{u} ↦ (U : Set (ULift.{u} Bool)))
    SetLike.coe_injective

-- Sanity check: `Opens (ULift.{u} Bool)` has cardinality 4.
example : Nat.card (Opens cechPresentableTwoPointSpace.{u}) = 4 := by
  let e : Opens cechPresentableTwoPointSpace.{u} ≃ Set (ULift.{u} Bool) :=
    { toFun := fun U ↦ (U : Set (ULift.{u} Bool))
      invFun := fun s ↦ ⟨s, isOpen_discrete s⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Nat.card (Opens cechPresentableTwoPointSpace.{u}) =
      Nat.card (Set (ULift.{u} Bool)) := Nat.card_congr e
  have h2 : Nat.card (Set (ULift.{u} Bool)) = Nat.card (Set Bool) :=
    Nat.card_congr (Equiv.setCongr Equiv.ulift)
  rw [h1, h2, Nat.card_eq_fintype_card]
  decide

private theorem const_bool_finitelyPresentable :
    IsFinitelyPresentable.{u}
      ((Functor.const (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ).obj
        (ULift.{u} Bool)) := by
  have : Finite (Opens cechPresentableTwoPointSpace.{u}) :=
    twoPoint_finite_opens.{u}
  have : Finite (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ :=
    Finite.of_equiv _ Opposite.equivToOpposite
  rw [opensPresheaf_isFinitelyPresentable_iff_finite_elements]
  dsimp only [Functor.const_obj_obj]
  infer_instance

private theorem const_nat_not_finitelyPresentable :
    ¬ IsFinitelyPresentable.{u}
      ((Functor.const (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ).obj (ULift.{u} ℕ)) := by
  have : Finite (Opens cechPresentableTwoPointSpace.{u}) :=
    twoPoint_finite_opens.{u}
  rw [opensPresheaf_isFinitelyPresentable_iff_finite_elements]
  intro hfin
  have hnat : Finite ℕ :=
    Finite.of_injective
      (fun n : ℕ ↦ (⟨op (⊤ : Opens cechPresentableTwoPointSpace.{u}), ULift.up n⟩ :
        Σ U : (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ,
          ((Functor.const _).obj (ULift.{u} ℕ)).obj U))
      (fun a b hab ↦ by
        have h := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
        exact congrArg ULift.down h)
  exact not_finite ℕ

/-- On the discrete two-point space `TopCat.of (ULift.{u} Bool)`, the presheaf category
`(Opens (TopCat.of (ULift.{u} Bool)))ᵒᵖ ⥤ Type u` is locally finitely presentable and contains
both finitely presentable and non-finitely-presentable presheaves. -/
theorem opensPresheaf_twoPoint_presentability_separation :
    IsLocallyFinitelyPresentable.{u}
        ((Opens (TopCat.of (ULift.{u} Bool)))ᵒᵖ ⥤ Type u) ∧
      (∃ F : (Opens (TopCat.of (ULift.{u} Bool)))ᵒᵖ ⥤ Type u,
        IsFinitelyPresentable.{u} F) ∧
      (∃ F : (Opens (TopCat.of (ULift.{u} Bool)))ᵒᵖ ⥤ Type u,
        ¬ IsFinitelyPresentable.{u} F) :=
  ⟨opensPresheaf_locallyFinitelyPresentable cechPresentableTwoPointSpace.{u},
    ⟨_, const_bool_finitelyPresentable.{u}⟩,
    ⟨_, const_nat_not_finitelyPresentable.{u}⟩⟩

-- Sanity check: colimit density descent evaluation on the constant `ULift.{u} Bool` presheaf.
example
    (s : Limits.Cocone
      ((Functor.Elements.π
        ((Functor.const (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ).obj
          (ULift.{u} Bool))).op ⋙ coyoneda)) :
    ((coyonedaCoconeOpensPresheafDensity
        ((Functor.const (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ).obj
          (ULift.{u} Bool))).desc s).app (op ⊤) (ULift.up true) =
      (s.ι.app (op (Functor.elementsMk
        ((Functor.const (Opens cechPresentableTwoPointSpace.{u})ᵒᵖ).obj
          (ULift.{u} Bool))
        (op ⊤) (ULift.up true)))).app (op ⊤) (𝟙 (op ⊤)) :=
  opensPresheaf_colimit_desc_app _ s (op ⊤) (ULift.up true)

end Examples

end PaperLib.CategoryTheory.Sheaf

end
