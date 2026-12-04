/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.Data.List.TFAE
public import TauCeti.CategoryTheory.Core

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Maximal Subgroupoids, the Groupoid–Category Adjoint Triple, and Isomorphism Classes

For any category `C`, `CategoryTheory.Core C` equips the objects of `C` and the isomorphisms of `C`
with a groupoid structure, together with the faithful bijective-on-objects inclusion
`CategoryTheory.Core.inclusion C : Core C ⥤ C`. Building on `TauCeti.CategoryTheory.Core` and
`TauCeti.CategoryTheory.IsomorphismClasses`, this module packages the core construction into a
bundled functor `PaperLib.CategoryTheory.Cat.core : Cat.{v, u} ⥤ Grpd.{v, u}`, establishes its
universal coreflection adjunction and the small groupoid–category adjoint triple
`Grpd.free ⊣ Grpd.forgetToCat ⊣ Cat.core` (under standard Lean axioms), characterizes groupoids via
the core inclusion, proves opposite-category, Cartesian-product, and functor-category
compatibilities, and identifies the connected components of `Core C` naturally with the isomorphism
classes of `C`.

## Main declarations

- `PaperLib.CategoryTheory.Cat.core`, `PaperLib.CategoryTheory.Cat.coreCompObjectsIso`: bundled
  core functor `Cat.{v, u} ⥤ Grpd.{v, u}` and natural isomorphism
  `Cat.core ⋙ Grpd.objects ≅ Cat.objects`.
- `PaperLib.CategoryTheory.Core.functorToCoreEquiv`,
  `PaperLib.CategoryTheory.Grpd.forgetCoreHomEquiv`,
  `PaperLib.CategoryTheory.Grpd.forgetCoreAdjunction`,
  `PaperLib.CategoryTheory.Grpd.instCoreflectiveForgetToCat`,
  `PaperLib.CategoryTheory.Grpd.forgetCompCoreIso`,
  `PaperLib.CategoryTheory.Grpd.freeForgetCoreAdjunctionTriple`: hom-set bijection, coreflection
  adjunction `Grpd.forgetToCat.{v, u} ⊣ Cat.core.{v, u}`, unit isomorphism
  `Grpd.forgetToCat ⋙ Cat.core ≅ 𝟭 Grpd`, small adjoint triple
  `Grpd.free ⊣ Grpd.forgetToCat ⊣ Cat.core`, and limit/colimit preservation instances.
- `PaperLib.CategoryTheory.Core.fromGroupoid`, `PaperLib.CategoryTheory.Core.equivOfIsGroupoid`,
  `PaperLib.CategoryTheory.Core.catIsoOfIsGroupoid`,
  `PaperLib.CategoryTheory.Core.inclusion_full_iff_isGroupoid`,
  `PaperLib.CategoryTheory.Core.inclusion_isEquivalence_iff_isGroupoid`,
  `PaperLib.CategoryTheory.Core.isIso_forgetCoreAdjunction_counit_app_iff_isGroupoid`,
  `PaperLib.CategoryTheory.Core.mem_essImage_forgetToCat_iff_isGroupoid`,
  `PaperLib.CategoryTheory.Core.isGroupoid_tfae`: five equivalent characterizations of groupoids
  via the core inclusion and the coreflection counit.
- `PaperLib.CategoryTheory.Core.opEquivalence`, `PaperLib.CategoryTheory.Core.opSelfEquivalence`,
  `PaperLib.CategoryTheory.Grpd.opFunctor`, `PaperLib.CategoryTheory.Grpd.opFunctorInvolutive`,
  `PaperLib.CategoryTheory.Grpd.opFunctorCompForgetToCatIso`,
  `PaperLib.CategoryTheory.Grpd.opFunctorCompCoreIso`,
  `PaperLib.CategoryTheory.Core.prodEquivalence`, `PaperLib.CategoryTheory.instIsGroupoidFunctor`,
  `PaperLib.CategoryTheory.Core.isEquivalence_inclusion_functor`: opposite-category,
  Cartesian-product, and functor-category compatibilities.
- `PaperLib.CategoryTheory.zigzag_iff_nonempty_hom_of_isGroupoid`,
  `PaperLib.CategoryTheory.Core.connectedComponentsEquivIsomorphismClasses`,
  `PaperLib.CategoryTheory.isomorphismClassesProdEquiv`,
  `PaperLib.CategoryTheory.Cat.coreConnectedComponentsIsoIsomorphismClasses`,
  `PaperLib.CategoryTheory.isomorphismClassesToConnectedComponents`,
  `PaperLib.CategoryTheory.isomorphismClassesToConnectedComponents_surjective`: groupoid zigzags,
  bijection `ConnectedComponents (Core C) ≃ Quotient (isIsomorphicSetoid C)`, product decomposition
  of isomorphism classes, natural isomorphism
  `Cat.core ⋙ Grpd.forgetToCat ⋙ Cat.connectedComponents ≅ isomorphismClasses`, canonical
  surjection to connected components, and `[Nontrivial]` separation witnesses on `Fin 2` and
  `Discrete Bool`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer-Verlag, New York, 1971, DOI `10.1007/978-1-4612-9839-7`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN `048680903X`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications 50, Cambridge University Press, 1994, ISBN 0-521-44178-1,
  DOI `10.1017/cbo9780511525858`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Opposite

universe w w' v u v₁ v₂ u₁ u₂

/-! ### 1. The Bundled Core Functor from `Cat` to `Grpd` -/

/-- `Core.inclusion C : Core C ⥤ C` is bijective on objects, sending `x` to `x.of`. -/
theorem Core.bijective_inclusion_obj (C : Type u) [Category.{v} C] :
    Function.Bijective (Core.inclusion C).obj :=
  ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Core.mk h, fun X ↦ ⟨Core.mk X, rfl⟩⟩

namespace Core

/-- `Core C` inherits nontriviality from the object type `C`. -/
scoped instance instNontrivial {C : Type u} [Nontrivial C] : Nontrivial (Core C) :=
  let ⟨X, Y, hXY⟩ := exists_pair_ne C
  ⟨⟨Core.mk X, Core.mk Y, fun h ↦ hXY (congrArg Core.of h)⟩⟩

end Core

namespace Cat

open _root_.CategoryTheory.Cat

/-- The maximal-subgroupoid (core) functor `Cat.{v, u} ⥤ Grpd.{v, u}` sending each category `C` to
`Grpd.of (Core C)` and each functor `F : C ⟶ D` to `F.toFunctor.core`. -/
@[expose] def core : Cat.{v, u} ⥤ Grpd.{v, u} where
  obj C := Grpd.of (Core C)
  map F := F.toFunctor.core
  map_id _ := Functor.ext_of_iso (Functor.coreId _) (by cat_disch)
  map_comp F G := Functor.ext_of_iso (F.toFunctor.coreComp G.toFunctor) (by cat_disch)

/-- Definitional formula for `Cat.core`. -/
theorem core_def :
    core.{v, u} =
      { obj := fun C ↦ Grpd.of (Core C), map := fun F ↦ F.toFunctor.core,
        map_id := fun _ ↦ Functor.ext_of_iso (Functor.coreId _) (by cat_disch),
        map_comp := fun F G ↦ Functor.ext_of_iso (F.toFunctor.coreComp G.toFunctor)
          (by cat_disch) } := rfl

/-- Object action of `Cat.core`. -/
@[simp, grind =] theorem core_obj (C : Cat.{v, u}) : core.obj C = Grpd.of (Core C) := rfl

/-- Morphism action of `Cat.core`. -/
@[simp, grind =] theorem core_map {C D : Cat.{v, u}} (F : C ⟶ D) : core.map F = F.toFunctor.core :=
  rfl

/-- In `Cat`, the core functor commutes strictly with the core inclusions `Core.inclusion C`. -/
theorem core_comp_inclusion_toCatHom {C D : Cat.{v, u}} (F : C ⟶ D) :
    Grpd.forgetToCat.map (core.map F) ≫ (Core.inclusion D).toCatHom =
      (Core.inclusion C).toCatHom ≫ F :=
  Cat.ext (Functor.core_comp_inclusion F.toFunctor)

/-- Compatibility of `Cat.core` with the underlying-object functors:
`Cat.core ⋙ Grpd.objects ≅ Cat.objects`, sending `x : Core C` to `x.of` and `X : C` to
`Core.mk X`. -/
@[expose] def coreCompObjectsIso : core.{v, u} ⋙ Grpd.objects.{v, u} ≅ objects.{v, u} :=
  NatIso.ofComponents
    (fun (C : Cat.{v, u}) ↦ Equiv.toIso { toFun := @Core.of C, invFun := Core.mk }) (fun _ ↦ rfl)

/-- Definitional formula for `Cat.coreCompObjectsIso`. -/
theorem coreCompObjectsIso_def :
    coreCompObjectsIso.{v, u} =
      NatIso.ofComponents
        (fun (C : Cat.{v, u}) ↦ Equiv.toIso { toFun := @Core.of C, invFun := Core.mk })
        (fun _ ↦ rfl) := rfl

/-- Evaluation of the forward component of `Cat.coreCompObjectsIso`. -/
@[simp, grind =]
theorem coreCompObjectsIso_hom_app_apply (C : Cat.{v, u}) (x : Core C) :
    dsimp% coreCompObjectsIso.hom.app C x = x.of := rfl

/-- Evaluation of the inverse component of `Cat.coreCompObjectsIso`. -/
@[simp, grind =]
theorem coreCompObjectsIso_inv_app_apply (C : Cat.{v, u}) (X : C) :
    dsimp% coreCompObjectsIso.inv.app C X = Core.mk X := rfl

end Cat

/-! ### 2. Coreflectivity of Groupoids and the Groupoid–Category Adjoint Triple -/

/-- For any groupoid `G` and category `C` at arbitrary independent object and morphism universe
levels, postcomposition with `Core.inclusion C : Core C ⥤ C` defines a bijection
`(G ⥤ Core C) ≃ (G ⥤ C)` with inverse `Core.functorToCore`. -/
@[expose] def Core.functorToCoreEquiv (G : Type u₁) [Groupoid.{v₁} G] (C : Type u₂)
    [Category.{v₂} C] : (G ⥤ Core C) ≃ (G ⥤ C) where
  toFun H := H ⋙ Core.inclusion C
  invFun F := Core.functorToCore F
  left_inv _ := Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Core.hom_ext rfl)
  right_inv _ := Functor.ext_of_iso (Iso.refl _) (by cat_disch)

/-- Definitional formula for `Core.functorToCoreEquiv`. -/
theorem Core.functorToCoreEquiv_def (G : Type u₁) [Groupoid.{v₁} G] (C : Type u₂)
    [Category.{v₂} C] :
    Core.functorToCoreEquiv G C =
      { toFun := fun H ↦ H ⋙ Core.inclusion C, invFun := fun F ↦ Core.functorToCore F,
        left_inv := fun _ ↦ Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Core.hom_ext rfl),
        right_inv := fun _ ↦ Functor.ext_of_iso (Iso.refl _) (by cat_disch) } := rfl

/-- Forward direction of `Core.functorToCoreEquiv`. -/
@[simp, grind =]
theorem Core.functorToCoreEquiv_apply {G : Type u₁} [Groupoid.{v₁} G] {C : Type u₂}
    [Category.{v₂} C] (H : G ⥤ Core C) :
    Core.functorToCoreEquiv G C H = H ⋙ Core.inclusion C := rfl

/-- Inverse direction of `Core.functorToCoreEquiv`. -/
@[simp, grind =]
theorem Core.functorToCoreEquiv_symm_apply {G : Type u₁} [Groupoid.{v₁} G] {C : Type u₂}
    [Category.{v₂} C] (F : G ⥤ C) :
    (Core.functorToCoreEquiv G C).symm F = Core.functorToCore F := rfl

namespace Grpd

open _root_.CategoryTheory.Grpd

/-- The natural bijection `(Grpd.forgetToCat.obj G ⟶ C) ≃ (G ⟶ Cat.core.obj C)` between functors
out of the underlying category of a groupoid `G` into a category `C` and groupoid functors
`G ⥤ Core C`, given by factoring through `Core.functorToCore` and postcomposing with
`Core.inclusion C`. -/
@[expose] def forgetCoreHomEquiv (G : Grpd.{v, u}) (C : Cat.{v, u}) :
    (forgetToCat.obj G ⟶ C) ≃ (G ⟶ Cat.core.obj C) where
  toFun F := Core.functorToCore F.toFunctor
  invFun H := (H ⋙ Core.inclusion C).toCatHom
  left_inv _ := Cat.ext (Functor.ext_of_iso (Iso.refl _) (by cat_disch))
  right_inv _ := Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Core.hom_ext rfl)

/-- Definitional formula for `Grpd.forgetCoreHomEquiv`. -/
theorem forgetCoreHomEquiv_def (G : Grpd.{v, u}) (C : Cat.{v, u}) :
    forgetCoreHomEquiv G C =
      { toFun := fun F ↦ Core.functorToCore F.toFunctor
        invFun := fun H ↦ (H ⋙ Core.inclusion C).toCatHom
        left_inv := fun _ ↦ Cat.ext (Functor.ext_of_iso (Iso.refl _) (by cat_disch))
        right_inv := fun _ ↦
          Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Core.hom_ext rfl) } := rfl

/-- Forward direction of `Grpd.forgetCoreHomEquiv`. -/
@[simp, grind =]
theorem forgetCoreHomEquiv_apply (G : Grpd.{v, u}) (C : Cat.{v, u}) (F : forgetToCat.obj G ⟶ C) :
    dsimp% forgetCoreHomEquiv G C F = Core.functorToCore F.toFunctor := rfl

/-- Inverse direction of `Grpd.forgetCoreHomEquiv`. -/
@[simp, grind =]
theorem forgetCoreHomEquiv_symm_apply (G : Grpd.{v, u}) (C : Cat.{v, u}) (H : G ⟶ Cat.core.obj C) :
    dsimp% (forgetCoreHomEquiv G C).symm H = (H ⋙ Core.inclusion C).toCatHom := rfl

/-- The universe-polymorphic coreflection adjunction `Grpd.forgetToCat.{v, u} ⊣ Cat.core.{v, u}`
exhibiting `Grpd` as a full coreflective subcategory of `Cat`. -/
@[expose] def forgetCoreAdjunction : forgetToCat.{v, u} ⊣ Cat.core.{v, u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := forgetCoreHomEquiv
      homEquiv_naturality_left_symm _ _ := Cat.ext rfl
      homEquiv_naturality_right F G := Core.functorToCore_comp_right F.toFunctor G.toFunctor }

/-- Definitional formula for `Grpd.forgetCoreAdjunction`. -/
theorem forgetCoreAdjunction_def :
    forgetCoreAdjunction.{v, u} =
      Adjunction.mkOfHomEquiv
        { homEquiv := forgetCoreHomEquiv
          homEquiv_naturality_left_symm := fun _ _ ↦ Cat.ext rfl
          homEquiv_naturality_right := fun F G ↦
            Core.functorToCore_comp_right F.toFunctor G.toFunctor } := rfl

/-- Hom-set bijection of `Grpd.forgetCoreAdjunction`. -/
@[simp, grind =]
theorem forgetCoreAdjunction_homEquiv :
    forgetCoreAdjunction.{v, u}.homEquiv = forgetCoreHomEquiv.{v, u} := rfl

/-- Component of the unit of `Grpd.forgetCoreAdjunction` at `G`. -/
@[simp, grind =]
theorem forgetCoreAdjunction_unit_app (G : Grpd.{v, u}) :
    forgetCoreAdjunction.unit.app G = Core.functorToCore (𝟭 G) := rfl

/-- Component of the counit of `Grpd.forgetCoreAdjunction` at `C`. -/
@[simp, grind =]
theorem forgetCoreAdjunction_counit_app (C : Cat.{v, u}) :
    forgetCoreAdjunction.counit.app C = (Core.inclusion C).toCatHom := rfl

/-- `Grpd.forgetToCat` is a coreflective inclusion into `Cat` with right adjoint `Cat.core`. -/
scoped instance instCoreflectiveForgetToCat : Coreflective forgetToCat.{v, u} where
  R := Cat.core
  adj := forgetCoreAdjunction

/-- For every groupoid `G : Grpd.{v, u}`, the unit component `η_G : G ⟶ Cat.core.obj (U G)` of
`Grpd.forgetCoreAdjunction` is an isomorphism in `Grpd`. -/
instance instIsIsoForgetCoreAdjunctionUnitApp (G : Grpd.{v, u}) :
    IsIso (forgetCoreAdjunction.{v, u}.unit.app G) := inferInstance

/-- The unit `Grpd.forgetCoreAdjunction.unit` is a natural isomorphism on `Grpd.{v, u}`. -/
instance instIsIsoForgetCoreAdjunctionUnit : IsIso forgetCoreAdjunction.{v, u}.unit :=
  NatIso.isIso_of_isIso_app _

/-- The explicit natural isomorphism `Grpd.forgetToCat ⋙ Cat.core ≅ 𝟭 Grpd` whose forward
component on `G` is `Core.inclusion G` and whose inverse component is `Core.functorToCore (𝟭 G)`. -/
@[expose] def forgetCompCoreIso : forgetToCat.{v, u} ⋙ Cat.core.{v, u} ≅ 𝟭 Grpd.{v, u} :=
  NatIso.ofComponents
    (fun (G : Grpd.{v, u}) ↦
      { hom := Core.inclusion G, inv := Core.functorToCore (𝟭 G),
        hom_inv_id := Core.inclusion_comp_functorToCore, inv_hom_id := rfl }) (fun _ ↦ rfl)

/-- Definitional formula for `Grpd.forgetCompCoreIso`. -/
theorem forgetCompCoreIso_def :
    forgetCompCoreIso.{v, u} =
      NatIso.ofComponents
        (fun (G : Grpd.{v, u}) ↦
          { hom := Core.inclusion G, inv := Core.functorToCore (𝟭 G),
            hom_inv_id := Core.inclusion_comp_functorToCore, inv_hom_id := rfl })
        (fun _ ↦ rfl) := rfl

/-- Forward component of `Grpd.forgetCompCoreIso` at `G`. -/
@[simp, grind =]
theorem forgetCompCoreIso_hom_app (G : Grpd.{v, u}) :
    forgetCompCoreIso.hom.app G = Core.inclusion G := rfl

/-- Inverse component of `Grpd.forgetCompCoreIso` at `G`. -/
@[simp, grind =]
theorem forgetCompCoreIso_inv_app (G : Grpd.{v, u}) :
    forgetCompCoreIso.inv.app G = Core.functorToCore (𝟭 G) := rfl

/-- On small categories and small groupoids, `Grpd.free`, `Grpd.forgetToCat`, and `Cat.core` form
an adjoint triple `Grpd.free ⊣ Grpd.forgetToCat ⊣ Cat.core`. -/
@[expose] noncomputable def freeForgetCoreAdjunctionTriple :
    Adjunction.Triple free.{u} forgetToCat.{u, u} Cat.core.{u, u} where
  adj₁ := freeForgetAdjunction
  adj₂ := forgetCoreAdjunction

/-- Definitional formula for `Grpd.freeForgetCoreAdjunctionTriple`. -/
theorem freeForgetCoreAdjunctionTriple_def :
    freeForgetCoreAdjunctionTriple.{u} =
      { adj₁ := freeForgetAdjunction.{u}, adj₂ := forgetCoreAdjunction.{u, u} } := rfl

/-- First adjunction in `Grpd.freeForgetCoreAdjunctionTriple`. -/
@[simp, grind =]
theorem freeForgetCoreAdjunctionTriple_adj₁ :
    freeForgetCoreAdjunctionTriple.{u}.adj₁ = freeForgetAdjunction.{u} := rfl

/-- Second adjunction in `Grpd.freeForgetCoreAdjunctionTriple`. -/
@[simp, grind =]
theorem freeForgetCoreAdjunctionTriple_adj₂ :
    freeForgetCoreAdjunctionTriple.{u}.adj₂ = forgetCoreAdjunction.{u, u} := rfl

/-- Being left adjoint to `Cat.core`, `Grpd.forgetToCat.{v, u}` preserves colimits of arbitrary
size. -/
noncomputable scoped instance instPreservesColimitsOfSizeForgetToCat :
    Limits.PreservesColimitsOfSize.{w', w} forgetToCat.{v, u} :=
  forgetCoreAdjunction.leftAdjoint_preservesColimits

/-- Being right adjoint to `Grpd.free`, `Grpd.forgetToCat.{u, u}` preserves limits of arbitrary
size. -/
noncomputable scoped instance instPreservesLimitsOfSizeForgetToCat :
    Limits.PreservesLimitsOfSize.{w', w} forgetToCat.{u, u} :=
  freeForgetAdjunction.rightAdjoint_preservesLimits

end Grpd

namespace Cat

/-- Being right adjoint to `Grpd.forgetToCat`, `Cat.core.{v, u}` preserves limits of arbitrary
size. -/
noncomputable instance instPreservesLimitsOfSizeCore :
    Limits.PreservesLimitsOfSize.{w', w} Cat.core.{v, u} :=
  Grpd.forgetCoreAdjunction.rightAdjoint_preservesLimits

end Cat

/-! ### 3. Characterizations of Groupoids via the Core Inclusion -/

namespace Core

open _root_.CategoryTheory.Core

/-- When `[IsGroupoid C]`, the identity functor `𝟭 C` factors through `TauCeti`'s
`Core.functorToCoreOfIsIso` to give a canonical inverse functor `C ⥤ Core C` to
`Core.inclusion C`. -/
@[expose] noncomputable def fromGroupoid (C : Type u) [Category.{v} C] [IsGroupoid C] :
    C ⥤ Core C :=
  functorToCoreOfIsIso (𝟭 C) (fun _ _ _ ↦ inferInstance)

/-- Definitional formula for `Core.fromGroupoid`. -/
theorem fromGroupoid_def (C : Type u) [Category.{v} C] [IsGroupoid C] :
    fromGroupoid C = functorToCoreOfIsIso (𝟭 C) (fun _ _ _ ↦ inferInstance) := rfl

/-- Object action of `Core.fromGroupoid C`. -/
@[simp, grind =]
theorem fromGroupoid_obj (C : Type u) [Category.{v} C] [IsGroupoid C] (X : C) :
    (fromGroupoid C).obj X = Core.mk X := rfl

/-- Forward morphism of the isomorphism `(Core.fromGroupoid C).map f`. -/
@[simp, grind =]
theorem fromGroupoid_map_iso_hom (C : Type u) [Category.{v} C] [IsGroupoid C] {X Y : C}
    (f : X ⟶ Y) : ((fromGroupoid C).map f).iso.hom = f := rfl

/-- Postcomposing `Core.fromGroupoid C` with `Core.inclusion C` yields `𝟭 C`. -/
@[simp, grind =]
theorem fromGroupoid_comp_inclusion (C : Type u) [Category.{v} C] [IsGroupoid C] :
    fromGroupoid C ⋙ inclusion C = 𝟭 C :=
  functorToCoreOfIsIso_comp_inclusion (𝟭 C) _

/-- Postcomposing `Core.inclusion C` with `Core.fromGroupoid C` yields `𝟭 (Core C)`. -/
@[simp, grind =]
theorem inclusion_comp_fromGroupoid (C : Type u) [Category.{v} C] [IsGroupoid C] :
    inclusion C ⋙ fromGroupoid C = 𝟭 (Core C) :=
  Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Core.hom_ext rfl)

/-- When `[IsGroupoid C]`, `Core.inclusion C : Core C ⥤ C` and `Core.fromGroupoid C : C ⥤ Core C`
form an explicit equivalence of categories `Core C ≌ C`. -/
@[expose] noncomputable def equivOfIsGroupoid (C : Type u) [Category.{v} C] [IsGroupoid C] :
    Core C ≌ C where
  functor := inclusion C
  inverse := fromGroupoid C
  unitIso := NatIso.ofComponents (fun X ↦ Core.isoMk (Iso.refl X.of))
    (fun {X Y} f ↦ Core.hom_ext (by change f.iso.hom ≫ 𝟙 Y.of = 𝟙 X.of ≫ f.iso.hom; simp))
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 X.of)

/-- Definitional formula for `Core.equivOfIsGroupoid`. -/
theorem equivOfIsGroupoid_def (C : Type u) [Category.{v} C] [IsGroupoid C] :
    equivOfIsGroupoid C =
      { functor := inclusion C, inverse := fromGroupoid C,
        unitIso := NatIso.ofComponents (fun X ↦ Core.isoMk (Iso.refl X.of))
          (fun {X Y} f ↦ Core.hom_ext (by change f.iso.hom ≫ 𝟙 Y.of = 𝟙 X.of ≫ f.iso.hom; simp)),
        counitIso := Iso.refl _, functor_unitIso_comp := fun X ↦ Category.id_comp (𝟙 X.of) } := rfl

/-- Forward functor of `Core.equivOfIsGroupoid C`. -/
@[simp, grind =]
theorem equivOfIsGroupoid_functor (C : Type u) [Category.{v} C] [IsGroupoid C] :
    (equivOfIsGroupoid C).functor = inclusion C := rfl

/-- Inverse functor of `Core.equivOfIsGroupoid C`. -/
@[simp, grind =]
theorem equivOfIsGroupoid_inverse (C : Type u) [Category.{v} C] [IsGroupoid C] :
    (equivOfIsGroupoid C).inverse = fromGroupoid C := rfl

/-- When `[IsGroupoid C]`, `Core.inclusion C` and `Core.fromGroupoid C` define an isomorphism
`Cat.of (Core C) ≅ Cat.of C` in `Cat`. -/
@[expose] noncomputable def catIsoOfIsGroupoid (C : Type u) [Category.{v} C] [IsGroupoid C] :
    Cat.of (Core C) ≅ Cat.of C where
  hom := (inclusion C).toCatHom
  inv := (fromGroupoid C).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (inclusion_comp_fromGroupoid C)
  inv_hom_id := congrArg Functor.toCatHom (fromGroupoid_comp_inclusion C)

/-- Definitional formula for `Core.catIsoOfIsGroupoid`. -/
theorem catIsoOfIsGroupoid_def (C : Type u) [Category.{v} C] [IsGroupoid C] :
    catIsoOfIsGroupoid C =
      { hom := (inclusion C).toCatHom, inv := (fromGroupoid C).toCatHom,
        hom_inv_id := congrArg Functor.toCatHom (inclusion_comp_fromGroupoid C),
        inv_hom_id := congrArg Functor.toCatHom (fromGroupoid_comp_inclusion C) } := rfl

/-- Forward morphism of `Core.catIsoOfIsGroupoid C`. -/
@[simp, grind =]
theorem catIsoOfIsGroupoid_hom (C : Type u) [Category.{v} C] [IsGroupoid C] :
    (catIsoOfIsGroupoid C).hom = (inclusion C).toCatHom := rfl

/-- Inverse morphism of `Core.catIsoOfIsGroupoid C`. -/
@[simp, grind =]
theorem catIsoOfIsGroupoid_inv (C : Type u) [Category.{v} C] [IsGroupoid C] :
    (catIsoOfIsGroupoid C).inv = (fromGroupoid C).toCatHom := rfl

/-- The core inclusion `Core.inclusion C : Core C ⥤ C` is full if and only if `C` is a groupoid. -/
theorem inclusion_full_iff_isGroupoid (C : Type u) [Category.{v} C] :
    (inclusion C).Full ↔ IsGroupoid C := by
  refine ⟨fun hFull ↦ ⟨fun {X Y} f ↦ ?_⟩,
    fun hGroupoid ↦ ⟨fun f ↦ ⟨CoreHom.mk (@asIso _ _ _ _ f (hGroupoid.all_isIso f)), rfl⟩⟩⟩
  obtain ⟨g, hg⟩ := hFull.map_surjective (X := Core.mk X) (Y := Core.mk Y) f
  exact hg ▸ g.iso.isIso_hom

/-- The core inclusion `Core.inclusion C : Core C ⥤ C` is an equivalence of categories if and only
if `C` is a groupoid. -/
theorem inclusion_isEquivalence_iff_isGroupoid (C : Type u) [Category.{v} C] :
    (inclusion C).IsEquivalence ↔ IsGroupoid C :=
  ⟨fun hEquiv ↦ (inclusion_full_iff_isGroupoid C).mp hEquiv.full,
   fun hGroupoid ↦ (@equivOfIsGroupoid C _ hGroupoid).isEquivalence_functor⟩

/-- The counit component `Grpd.forgetCoreAdjunction.counit.app (Cat.of C)` is an isomorphism in
`Cat` if and only if `C` is a groupoid. -/
theorem isIso_forgetCoreAdjunction_counit_app_iff_isGroupoid (C : Type u) [Category.{v} C] :
    IsIso (Grpd.forgetCoreAdjunction.{v, u}.counit.app (Cat.of C)) ↔ IsGroupoid C := by
  refine ⟨fun hIso ↦ (inclusion_isEquivalence_iff_isGroupoid C).mp
      (Cat.equivOfIso (@asIso _ _ _ _ _ hIso)).isEquivalence_functor, fun hGroupoid ↦ ?_⟩
  rw [Grpd.forgetCoreAdjunction_counit_app]
  exact (@catIsoOfIsGroupoid C _ hGroupoid).isIso_hom

/-- A category `Cat.of C` lies in the essential image of `Grpd.forgetToCat : Grpd ⥤ Cat` if and
only if `C` is a groupoid. -/
theorem mem_essImage_forgetToCat_iff_isGroupoid (C : Type u) [Category.{v} C] :
    Grpd.forgetToCat.{v, u}.essImage (Cat.of C) ↔ IsGroupoid C := by
  rw [← Grpd.forgetCoreAdjunction.{v, u}.isIso_counit_app_iff_mem_essImage,
    isIso_forgetCoreAdjunction_counit_app_iff_isGroupoid]

/-- Five equivalent characterizations of groupoids for an arbitrary category `C`:
(1) `IsGroupoid C`; (2) `(Core.inclusion C).Full`; (3) `(Core.inclusion C).IsEquivalence`;
(4) `IsIso (Grpd.forgetCoreAdjunction.counit.app (Cat.of C))`;
(5) `Grpd.forgetToCat.essImage (Cat.of C)`. -/
theorem isGroupoid_tfae (C : Type u) [Category.{v} C] :
    List.TFAE
      [ IsGroupoid C, (inclusion C).Full, (inclusion C).IsEquivalence,
        IsIso (Grpd.forgetCoreAdjunction.{v, u}.counit.app (Cat.of C)),
        Grpd.forgetToCat.{v, u}.essImage (Cat.of C) ] := by
  refine List.tfae_of_forall (b := IsGroupoid C) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, inclusion_full_iff_isGroupoid C, inclusion_isEquivalence_iff_isGroupoid C,
    isIso_forgetCoreAdjunction_counit_app_iff_isGroupoid C,
    mem_essImage_forgetToCat_iff_isGroupoid C]

end Core

/-! ### 4. Opposite-Category, Product, and Functor-Category Compatibility -/

/-- The opposite of a groupoid `G` carries a canonical `Groupoid` structure with
`Groupoid.inv f = (Groupoid.inv f.unop).op`. -/
scoped instance instGroupoidOpposite {G : Type u} [Groupoid.{v} G] : Groupoid.{v} Gᵒᵖ where
  inv f := (Groupoid.inv f.unop).op

/-- The opposite category `Cᵒᵖ` of a category satisfying `[IsGroupoid C]` is a groupoid. -/
scoped instance instIsGroupoidOpposite {C : Type u} [Category.{v} C] [IsGroupoid C] :
    IsGroupoid Cᵒᵖ where
  all_isIso f := (isIso_unop_iff f).mp inferInstance

/-- Whenever `[IsGroupoid D]`, every natural transformation in `C ⥤ D` has invertible components
and is therefore a natural isomorphism, making `C ⥤ D` a groupoid. -/
scoped instance instIsGroupoidFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [IsGroupoid D] : IsGroupoid (C ⥤ D) where
  all_isIso _ := NatIso.isIso_of_isIso_app _

namespace Core

open _root_.CategoryTheory.Core

/-- Whenever `[IsGroupoid D]`, `Core.inclusion (C ⥤ D) : Core (C ⥤ D) ⥤ (C ⥤ D)` is an equivalence
of categories. -/
scoped instance isEquivalence_inclusion_functor (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] [IsGroupoid D] : (inclusion (C ⥤ D)).IsEquivalence :=
  (inclusion_isEquivalence_iff_isGroupoid (C ⥤ D)).mpr inferInstance

/-- Taking opposite isomorphisms defines a canonical equivalence of groupoids
`Core Cᵒᵖ ≌ (Core C)ᵒᵖ`. -/
@[expose] def opEquivalence (C : Type u) [Category.{v} C] : Core Cᵒᵖ ≌ (Core C)ᵒᵖ where
  functor :=
    { obj := fun X ↦ op (Core.mk X.of.unop)
      map := fun f ↦ Quiver.Hom.op (CoreHom.mk (X := Core.mk _) (Y := Core.mk _) f.iso.unop) }
  inverse :=
    { obj := fun X ↦ Core.mk (op X.unop.of)
      map := fun f ↦ CoreHom.mk (X := Core.mk _) (Y := Core.mk _) f.unop.iso.op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

/-- Definitional formula for `Core.opEquivalence`. -/
theorem opEquivalence_def (C : Type u) [Category.{v} C] :
    opEquivalence C =
      { functor :=
          { obj := fun X ↦ op (Core.mk X.of.unop)
            map := fun f ↦ Quiver.Hom.op (CoreHom.mk (X := Core.mk _) (Y := Core.mk _) f.iso.unop) }
        inverse :=
          { obj := fun X ↦ Core.mk (op X.unop.of)
            map := fun f ↦ CoreHom.mk (X := Core.mk _) (Y := Core.mk _) f.unop.iso.op }
        unitIso := Iso.refl _, counitIso := Iso.refl _,
        functor_unitIso_comp := fun _ ↦ Category.id_comp _ } := rfl

/-- Object action of the forward functor of `Core.opEquivalence C`. -/
@[simp, grind =]
theorem opEquivalence_functor_obj (C : Type u) [Category.{v} C] (X : Core Cᵒᵖ) :
    (opEquivalence C).functor.obj X = op (Core.mk X.of.unop) := rfl

/-- Morphism action of the forward functor of `Core.opEquivalence C`. -/
@[simp, grind =]
theorem opEquivalence_functor_map (C : Type u) [Category.{v} C] {X Y : Core Cᵒᵖ} (f : X ⟶ Y) :
    (opEquivalence C).functor.map f =
      Quiver.Hom.op (CoreHom.mk (X := Core.mk Y.of.unop) (Y := Core.mk X.of.unop) f.iso.unop) := rfl

/-- Object action of the inverse functor of `Core.opEquivalence C`. -/
@[simp, grind =]
theorem opEquivalence_inverse_obj (C : Type u) [Category.{v} C] (X : (Core C)ᵒᵖ) :
    (opEquivalence C).inverse.obj X = Core.mk (op X.unop.of) := rfl

/-- Underlying isomorphism of `(Core.opEquivalence C).inverse.map f`. -/
@[simp, grind =]
theorem opEquivalence_inverse_map_iso (C : Type u) [Category.{v} C] {X Y : (Core C)ᵒᵖ}
    (f : X ⟶ Y) : ((opEquivalence C).inverse.map f).iso = f.unop.iso.op := rfl

/-- Composing `Core Cᵒᵖ ≌ (Core C)ᵒᵖ` with inversion on the groupoid `Core C` yields a direct
equivalence of groupoids `Core Cᵒᵖ ≌ Core C` sending `e : X ≅ Y` in `Cᵒᵖ` to `e.unop.symm :
X.unop ≅ Y.unop` in `C`. -/
@[expose] def opSelfEquivalence (C : Type u) [Category.{v} C] : Core Cᵒᵖ ≌ Core C where
  functor := { obj := fun X ↦ Core.mk X.of.unop, map := fun f ↦ CoreHom.mk f.iso.unop.symm }
  inverse := { obj := fun X ↦ Core.mk (op X.of), map := fun f ↦ CoreHom.mk f.iso.symm.op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Definitional formula for `Core.opSelfEquivalence`. -/
theorem opSelfEquivalence_def (C : Type u) [Category.{v} C] :
    opSelfEquivalence C =
      { functor := { obj := fun X ↦ Core.mk X.of.unop, map := fun f ↦ CoreHom.mk f.iso.unop.symm },
        inverse := { obj := fun X ↦ Core.mk (op X.of), map := fun f ↦ CoreHom.mk f.iso.symm.op },
        unitIso := Iso.refl _, counitIso := Iso.refl _ } := rfl

/-- Object action of the forward functor of `Core.opSelfEquivalence C`. -/
@[simp, grind =]
theorem opSelfEquivalence_functor_obj (C : Type u) [Category.{v} C] (X : Core Cᵒᵖ) :
    (opSelfEquivalence C).functor.obj X = Core.mk X.of.unop := rfl

/-- Underlying isomorphism of `(Core.opSelfEquivalence C).functor.map f`. -/
@[simp, grind =]
theorem opSelfEquivalence_functor_map_iso (C : Type u) [Category.{v} C] {X Y : Core Cᵒᵖ}
    (f : X ⟶ Y) : ((opSelfEquivalence C).functor.map f).iso = f.iso.unop.symm := rfl

/-- Object action of the inverse functor of `Core.opSelfEquivalence C`. -/
@[simp, grind =]
theorem opSelfEquivalence_inverse_obj (C : Type u) [Category.{v} C] (X : Core C) :
    (opSelfEquivalence C).inverse.obj X = Core.mk (op X.of) := rfl

/-- Underlying isomorphism of `(Core.opSelfEquivalence C).inverse.map f`. -/
@[simp, grind =]
theorem opSelfEquivalence_inverse_map_iso (C : Type u) [Category.{v} C] {X Y : Core C}
    (f : X ⟶ Y) : ((opSelfEquivalence C).inverse.map f).iso = f.iso.symm.op := rfl

/-- Componentwise projection of product isomorphisms defines a canonical equivalence of groupoids
`Core (C × D) ≌ Core C × Core D`. -/
@[expose] def prodEquivalence (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Core (C × D) ≌ Core C × Core D where
  functor :=
    { obj := fun X ↦ (Core.mk X.of.1, Core.mk X.of.2)
      map := fun f ↦ (CoreHom.mk ((_root_.CategoryTheory.Prod.fst C D).mapIso f.iso),
        CoreHom.mk ((_root_.CategoryTheory.Prod.snd C D).mapIso f.iso)) }
  inverse :=
    { obj := fun X ↦ Core.mk (X.1.of, X.2.of)
      map := fun f ↦ CoreHom.mk (Iso.prod f.1.iso f.2.iso) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Definitional formula for `Core.prodEquivalence`. -/
theorem prodEquivalence_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    prodEquivalence C D =
      { functor :=
          { obj := fun X ↦ (Core.mk X.of.1, Core.mk X.of.2)
            map := fun f ↦ (CoreHom.mk ((_root_.CategoryTheory.Prod.fst C D).mapIso f.iso),
              CoreHom.mk ((_root_.CategoryTheory.Prod.snd C D).mapIso f.iso)) }
        inverse :=
          { obj := fun X ↦ Core.mk (X.1.of, X.2.of)
            map := fun f ↦ CoreHom.mk (Iso.prod f.1.iso f.2.iso) }
        unitIso := Iso.refl _, counitIso := Iso.refl _ } := rfl

/-- Object action of the forward functor of `Core.prodEquivalence C D`. -/
@[simp, grind =]
theorem prodEquivalence_functor_obj (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (X : Core (C × D)) :
    (prodEquivalence C D).functor.obj X = (Core.mk X.of.1, Core.mk X.of.2) := rfl

/-- First coordinate isomorphism of `(Core.prodEquivalence C D).functor.map f`. -/
@[simp, grind =]
theorem prodEquivalence_functor_map_fst_iso (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] {X Y : Core (C × D)} (f : X ⟶ Y) :
    ((prodEquivalence C D).functor.map f).1.iso =
      (_root_.CategoryTheory.Prod.fst C D).mapIso f.iso := rfl

/-- Second coordinate isomorphism of `(Core.prodEquivalence C D).functor.map f`. -/
@[simp, grind =]
theorem prodEquivalence_functor_map_snd_iso (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] {X Y : Core (C × D)} (f : X ⟶ Y) :
    ((prodEquivalence C D).functor.map f).2.iso =
      (_root_.CategoryTheory.Prod.snd C D).mapIso f.iso := rfl

/-- Object action of the inverse functor of `Core.prodEquivalence C D`. -/
@[simp, grind =]
theorem prodEquivalence_inverse_obj (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (X : Core C × Core D) :
    (prodEquivalence C D).inverse.obj X = Core.mk (X.1.of, X.2.of) := rfl

/-- Underlying isomorphism of `(Core.prodEquivalence C D).inverse.map f`. -/
@[simp, grind =]
theorem prodEquivalence_inverse_map_iso (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] {X Y : Core C × Core D} (f : X ⟶ Y) :
    ((prodEquivalence C D).inverse.map f).iso = Iso.prod f.1.iso f.2.iso := rfl

end Core

namespace Grpd

open _root_.CategoryTheory.Grpd

/-- The involutive endofunctor `Grpd ⥤ Grpd` sending each groupoid `G` to its opposite groupoid
`Gᵒᵖ` and each functor `F` to `F.op`. -/
@[expose] def opFunctor : Grpd.{v, u} ⥤ Grpd.{v, u} where
  obj G := of Gᵒᵖ
  map {G H} (F : G ⥤ H) := F.op

/-- Definitional formula for `Grpd.opFunctor`. -/
theorem opFunctor_def :
    opFunctor.{v, u} = { obj := fun G ↦ of Gᵒᵖ, map := fun {G H} (F : G ⥤ H) ↦ F.op } := rfl

/-- Object action of `Grpd.opFunctor`. -/
@[simp, grind =] theorem opFunctor_obj (G : Grpd.{v, u}) : opFunctor.obj G = of Gᵒᵖ := rfl

/-- Morphism action of `Grpd.opFunctor`. -/
@[simp, grind =]
theorem opFunctor_map {G H : Grpd.{v, u}} (F : G ⟶ H) :
    opFunctor.map F = Functor.op (C := G) (D := H) F := rfl

/-- Applying `Grpd.opFunctor` twice is naturally isomorphic to the identity functor on `Grpd`. -/
@[expose] def opFunctorInvolutive : opFunctor.{v, u} ⋙ opFunctor.{v, u} ≅ 𝟭 Grpd.{v, u} :=
  NatIso.ofComponents (fun (G : Grpd.{v, u}) ↦ Iso.mk (unopUnop G) (opOp G)) (fun _ ↦ rfl)

/-- Definitional formula for `Grpd.opFunctorInvolutive`. -/
theorem opFunctorInvolutive_def :
    opFunctorInvolutive.{v, u} =
      NatIso.ofComponents (fun (G : Grpd.{v, u}) ↦ Iso.mk (unopUnop G) (opOp G))
        (fun _ ↦ rfl) := rfl

/-- Forward component of `Grpd.opFunctorInvolutive` at `G`. -/
@[simp, grind =]
theorem opFunctorInvolutive_hom_app (G : Grpd.{v, u}) :
    opFunctorInvolutive.hom.app G = unopUnop G := rfl

/-- Inverse component of `Grpd.opFunctorInvolutive` at `G`. -/
@[simp, grind =]
theorem opFunctorInvolutive_inv_app (G : Grpd.{v, u}) :
    opFunctorInvolutive.inv.app G = opOp G := rfl

/-- `Grpd.opFunctor` intertwines `Grpd.forgetToCat` strictly with `Cat.opFunctor`. -/
@[expose] def opFunctorCompForgetToCatIso :
    opFunctor.{v, u} ⋙ forgetToCat.{v, u} ≅ forgetToCat.{v, u} ⋙ Cat.opFunctor.{v, u} :=
  NatIso.ofComponents (fun (G : Grpd.{v, u}) ↦ Iso.refl (Cat.of Gᵒᵖ)) (fun _ ↦ rfl)

/-- Definitional formula for `Grpd.opFunctorCompForgetToCatIso`. -/
theorem opFunctorCompForgetToCatIso_def :
    opFunctorCompForgetToCatIso.{v, u} =
      NatIso.ofComponents (fun (G : Grpd.{v, u}) ↦ Iso.refl (Cat.of Gᵒᵖ)) (fun _ ↦ rfl) := rfl

/-- Forward component of `Grpd.opFunctorCompForgetToCatIso` at `G`. -/
@[simp, grind =]
theorem opFunctorCompForgetToCatIso_hom_app (G : Grpd.{v, u}) :
    opFunctorCompForgetToCatIso.hom.app G = 𝟙 (Cat.of Gᵒᵖ) := rfl

/-- Inverse component of `Grpd.opFunctorCompForgetToCatIso` at `G`. -/
@[simp, grind =]
theorem opFunctorCompForgetToCatIso_inv_app (G : Grpd.{v, u}) :
    opFunctorCompForgetToCatIso.inv.app G = 𝟙 (Cat.of Gᵒᵖ) := rfl

/-- `Cat.opFunctor` intertwines `Cat.core` naturally with `Grpd.opFunctor` via
`Core.opEquivalence`. -/
@[expose] def opFunctorCompCoreIso :
    Cat.opFunctor.{v, u} ⋙ Cat.core.{v, u} ≅ Cat.core.{v, u} ⋙ opFunctor.{v, u} :=
  NatIso.ofComponents
    (fun (C : Cat.{v, u}) ↦
      { hom := (Core.opEquivalence C).functor, inv := (Core.opEquivalence C).inverse,
        hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ ↦ Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Quiver.Hom.unop_inj
      (Core.hom_ext rfl)))

/-- Definitional formula for `Grpd.opFunctorCompCoreIso`. -/
theorem opFunctorCompCoreIso_def :
    opFunctorCompCoreIso.{v, u} =
      NatIso.ofComponents
        (fun (C : Cat.{v, u}) ↦
          { hom := (Core.opEquivalence C).functor, inv := (Core.opEquivalence C).inverse,
            hom_inv_id := rfl, inv_hom_id := rfl })
        (fun _ ↦ Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Quiver.Hom.unop_inj
          (Core.hom_ext rfl))) := rfl

/-- Forward component of `Grpd.opFunctorCompCoreIso` at `C`. -/
@[simp, grind =]
theorem opFunctorCompCoreIso_hom_app (C : Cat.{v, u}) :
    opFunctorCompCoreIso.hom.app C = (Core.opEquivalence C).functor := rfl

/-- Inverse component of `Grpd.opFunctorCompCoreIso` at `C`. -/
@[simp, grind =]
theorem opFunctorCompCoreIso_inv_app (C : Cat.{v, u}) :
    opFunctorCompCoreIso.inv.app C = (Core.opEquivalence C).inverse := rfl

end Grpd

/-! ### 5. Connected Components of the Core and Isomorphism Classes -/

/-- In a groupoid `G`, `Zag X Y` holds if and only if `Nonempty (X ⟶ Y)`. -/
theorem zag_iff_nonempty_hom_of_isGroupoid {G : Type u} [Category.{v} G] [IsGroupoid G]
    {X Y : G} : Zag X Y ↔ Nonempty (X ⟶ Y) :=
  ⟨fun h ↦ h.elim id (fun ⟨g⟩ ↦ ⟨inv g⟩), fun ⟨f⟩ ↦ Zag.of_hom f⟩

/-- In a groupoid `G`, `Zigzag X Y` holds if and only if `Nonempty (X ⟶ Y)`. -/
theorem zigzag_iff_nonempty_hom_of_isGroupoid {G : Type u} [Category.{v} G] [IsGroupoid G]
    {X Y : G} : Zigzag X Y ↔ Nonempty (X ⟶ Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ Zigzag.of_hom f⟩
  induction h with
  | refl => exact ⟨𝟙 X⟩
  | tail _ hzag ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨g⟩ := zag_iff_nonempty_hom_of_isGroupoid.mp hzag
    exact ⟨f ≫ g⟩

namespace Core

/-- Two objects `X, Y : Core C` lie in the same connected component of `Core C` if and only if
their underlying objects `X.of` and `Y.of` are isomorphic in `C`. -/
theorem zigzag_iff_isIsomorphic {C : Type u} [Category.{v} C] {X Y : Core C} :
    Zigzag X Y ↔ IsIsomorphic X.of Y.of := by
  rw [zigzag_iff_nonempty_hom_of_isGroupoid]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.iso⟩, fun ⟨e⟩ ↦ ⟨CoreHom.mk e⟩⟩

/-- The canonical bijection between `ConnectedComponents (Core C)` and the quotient
`Quotient (isIsomorphicSetoid C)` of isomorphism classes of objects of `C`. -/
@[expose] def connectedComponentsEquivIsomorphismClasses (C : Type u) [Category.{v} C] :
    ConnectedComponents (Core C) ≃ _root_.Quotient (isIsomorphicSetoid C) where
  toFun := _root_.Quotient.lift (fun X ↦ _root_.Quotient.mk (isIsomorphicSetoid C) X.of)
    (fun _ _ h ↦ _root_.Quotient.sound (zigzag_iff_isIsomorphic.mp h))
  invFun := _root_.Quotient.lift (fun X ↦ ConnectedComponents.mk (Core.mk X))
    (fun _ _ h ↦ _root_.Quotient.sound (zigzag_iff_isIsomorphic.mpr h))
  left_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional formula for `Core.connectedComponentsEquivIsomorphismClasses`. -/
theorem connectedComponentsEquivIsomorphismClasses_def (C : Type u) [Category.{v} C] :
    connectedComponentsEquivIsomorphismClasses C =
      { toFun := _root_.Quotient.lift (fun X ↦ _root_.Quotient.mk (isIsomorphicSetoid C) X.of)
          (fun _ _ h ↦ _root_.Quotient.sound (zigzag_iff_isIsomorphic.mp h))
        invFun := _root_.Quotient.lift (fun X ↦ ConnectedComponents.mk (Core.mk X))
          (fun _ _ h ↦ _root_.Quotient.sound (zigzag_iff_isIsomorphic.mpr h))
        left_inv := fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl } := rfl

/-- Evaluation of `Core.connectedComponentsEquivIsomorphismClasses C` on a component. -/
@[simp, grind =]
theorem connectedComponentsEquivIsomorphismClasses_apply_mk (C : Type u) [Category.{v} C]
    (X : Core C) :
    connectedComponentsEquivIsomorphismClasses C (_root_.Quotient.mk (Zigzag.setoid (Core C)) X) =
      _root_.Quotient.mk (isIsomorphicSetoid C) X.of := rfl

/-- Evaluation of `(Core.connectedComponentsEquivIsomorphismClasses C).symm` on an iso class. -/
@[simp, grind =]
theorem connectedComponentsEquivIsomorphismClasses_symm_apply_mk (C : Type u) [Category.{v} C]
    (X : C) :
    (connectedComponentsEquivIsomorphismClasses C).symm
        (_root_.Quotient.mk (isIsomorphicSetoid C) X) =
      _root_.Quotient.mk (Zigzag.setoid (Core C)) (Core.mk X) := rfl

end Core

/-- Componentwise projection defines a canonical bijection between isomorphism classes of `C × D`
and pairs of isomorphism classes of `C` and `D`. -/
@[expose] def isomorphismClassesProdEquiv (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] :
    _root_.Quotient (isIsomorphicSetoid (C × D)) ≃
      _root_.Quotient (isIsomorphicSetoid C) × _root_.Quotient (isIsomorphicSetoid D) where
  toFun := _root_.Quotient.lift
    (fun X ↦ (_root_.Quotient.mk (isIsomorphicSetoid C) X.1,
      _root_.Quotient.mk (isIsomorphicSetoid D) X.2))
    (fun _ _ ⟨e⟩ ↦ Prod.ext
      (_root_.Quotient.sound ⟨(_root_.CategoryTheory.Prod.fst C D).mapIso e⟩)
      (_root_.Quotient.sound ⟨(_root_.CategoryTheory.Prod.snd C D).mapIso e⟩))
  invFun p := _root_.Quotient.liftOn₂ p.1 p.2
    (fun X Y ↦ _root_.Quotient.mk (isIsomorphicSetoid (C × D)) (X, Y))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ _root_.Quotient.sound ⟨Iso.prod e₁ e₂⟩)
  left_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl
  right_inv | ⟨q₁, q₂⟩ => _root_.Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl

/-- Definitional formula for `isomorphismClassesProdEquiv`. -/
theorem isomorphismClassesProdEquiv_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] :
    isomorphismClassesProdEquiv C D =
      { toFun := _root_.Quotient.lift
          (fun X ↦ (_root_.Quotient.mk (isIsomorphicSetoid C) X.1,
            _root_.Quotient.mk (isIsomorphicSetoid D) X.2))
          (fun _ _ ⟨e⟩ ↦ Prod.ext
            (_root_.Quotient.sound ⟨(_root_.CategoryTheory.Prod.fst C D).mapIso e⟩)
            (_root_.Quotient.sound ⟨(_root_.CategoryTheory.Prod.snd C D).mapIso e⟩))
        invFun := fun p ↦ _root_.Quotient.liftOn₂ p.1 p.2
          (fun X Y ↦ _root_.Quotient.mk (isIsomorphicSetoid (C × D)) (X, Y))
          (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ _root_.Quotient.sound ⟨Iso.prod e₁ e₂⟩)
        left_inv := fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun | ⟨q₁, q₂⟩ => _root_.Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl } := rfl

/-- Evaluation of `isomorphismClassesProdEquiv C D` on an isomorphism class of a pair `(X, Y)`. -/
@[simp, grind =]
theorem isomorphismClassesProdEquiv_apply_mk (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] (X : C) (Y : D) :
    isomorphismClassesProdEquiv C D (_root_.Quotient.mk (isIsomorphicSetoid (C × D)) (X, Y)) =
      (_root_.Quotient.mk (isIsomorphicSetoid C) X,
       _root_.Quotient.mk (isIsomorphicSetoid D) Y) := rfl

/-- Evaluation of `(isomorphismClassesProdEquiv C D).symm` on a pair of isomorphism classes. -/
@[simp, grind =]
theorem isomorphismClassesProdEquiv_symm_apply_mk (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] (X : C) (Y : D) :
    (isomorphismClassesProdEquiv C D).symm
        (_root_.Quotient.mk (isIsomorphicSetoid C) X,
         _root_.Quotient.mk (isIsomorphicSetoid D) Y) =
      _root_.Quotient.mk (isIsomorphicSetoid (C × D)) (X, Y) := rfl

namespace Cat

open _root_.CategoryTheory.Cat

/-- As `C` varies over `Cat.{v, u}`, `Core.connectedComponentsEquivIsomorphismClasses` assembles
into a natural isomorphism `Cat.core ⋙ Grpd.forgetToCat ⋙ Cat.connectedComponents ≅
isomorphismClasses`. -/
@[expose] def coreConnectedComponentsIsoIsomorphismClasses :
    core.{v, u} ⋙ Grpd.forgetToCat.{v, u} ⋙ connectedComponents.{v, u} ≅
      isomorphismClasses.{v, u} :=
  NatIso.ofComponents
    (fun (C : Cat.{v, u}) ↦ Equiv.toIso (Core.connectedComponentsEquivIsomorphismClasses C))
    (fun _ ↦ by ext q; obtain ⟨_, rfl⟩ := _root_.Quotient.exists_rep q; rfl)

/-- Definitional formula for `Cat.coreConnectedComponentsIsoIsomorphismClasses`. -/
theorem coreConnectedComponentsIsoIsomorphismClasses_def :
    coreConnectedComponentsIsoIsomorphismClasses.{v, u} =
      NatIso.ofComponents
        (fun (C : Cat.{v, u}) ↦ Equiv.toIso (Core.connectedComponentsEquivIsomorphismClasses C))
        (fun _ ↦ by ext q; obtain ⟨_, rfl⟩ := _root_.Quotient.exists_rep q; rfl) := rfl

/-- Evaluation of the forward component of `Cat.coreConnectedComponentsIsoIsomorphismClasses`. -/
@[simp, grind =]
theorem coreConnectedComponentsIsoIsomorphismClasses_hom_app_apply (C : Cat.{v, u})
    (q : ConnectedComponents (Core C)) :
    dsimp% coreConnectedComponentsIsoIsomorphismClasses.hom.app C q =
      Core.connectedComponentsEquivIsomorphismClasses C q := rfl

/-- Evaluation of the inverse component of `Cat.coreConnectedComponentsIsoIsomorphismClasses`. -/
@[simp, grind =]
theorem coreConnectedComponentsIsoIsomorphismClasses_inv_app_apply (C : Cat.{v, u})
    (q : _root_.Quotient (isIsomorphicSetoid C)) :
    dsimp% coreConnectedComponentsIsoIsomorphismClasses.inv.app C q =
      (Core.connectedComponentsEquivIsomorphismClasses C).symm q := rfl

end Cat

/-! ### 6. Canonical Surjection to Connected Components and Strict Separation Witnesses -/

/-- The canonical quotient map `Quotient (isIsomorphicSetoid C) → ConnectedComponents C` induced by
`Core.inclusion C : Core C ⥤ C` via `Core.connectedComponentsEquivIsomorphismClasses`. -/
@[expose] noncomputable def isomorphismClassesToConnectedComponents (C : Type u) [Category.{v} C] :
    _root_.Quotient (isIsomorphicSetoid C) → ConnectedComponents C :=
  (Core.inclusion C).mapConnectedComponents ∘
    (Core.connectedComponentsEquivIsomorphismClasses C).symm

/-- Definitional formula for `isomorphismClassesToConnectedComponents`. -/
theorem isomorphismClassesToConnectedComponents_def (C : Type u) [Category.{v} C] :
    isomorphismClassesToConnectedComponents C =
      (Core.inclusion C).mapConnectedComponents ∘
        (Core.connectedComponentsEquivIsomorphismClasses C).symm := rfl

/-- Evaluation of `isomorphismClassesToConnectedComponents C` on an isomorphism class. -/
@[simp, grind =]
theorem isomorphismClassesToConnectedComponents_mk (C : Type u) [Category.{v} C] (X : C) :
    isomorphismClassesToConnectedComponents C (_root_.Quotient.mk (isIsomorphicSetoid C) X) =
      _root_.Quotient.mk (Zigzag.setoid C) X := rfl

/-- For every category `C`, the canonical map `isomorphismClassesToConnectedComponents C` from
isomorphism classes of objects to connected components is surjective. -/
theorem isomorphismClassesToConnectedComponents_surjective (C : Type u) [Category.{v} C] :
    Function.Surjective (isomorphismClassesToConnectedComponents C) := fun q ↦
  let ⟨X, hX⟩ := _root_.Quotient.exists_rep q
  ⟨_root_.Quotient.mk (isIsomorphicSetoid C) X, hX⟩

/-- The walking-arrow preorder category `Fin 2` (`0 ≤ 1`) is not a groupoid because the unique
morphism `0 ⟶ 1` has no inverse `1 ⟶ 0`. -/
theorem not_isGroupoid_fin_two : ¬ IsGroupoid (Fin 2) := fun hGroupoid ↦ by
  have hIso : IsIso (homOfLE (by decide : (0 : Fin 2) ≤ 1)) := hGroupoid.all_isIso _
  have hle : (1 : Fin 2) ≤ 0 := leOfHom (@inv _ _ _ _ (homOfLE (by decide : (0 : Fin 2) ≤ 1)) hIso)
  omega

/-- On the walking-arrow category `Fin 2`, `Core.inclusion (Fin 2)` is not full. -/
theorem not_full_core_inclusion_fin_two : ¬ (Core.inclusion (Fin 2)).Full := by
  rw [Core.inclusion_full_iff_isGroupoid]
  exact not_isGroupoid_fin_two

/-- The walking-arrow preorder category `Fin 2` is connected. -/
scoped instance instIsConnectedFinTwo : IsConnected (Fin 2) :=
  zigzag_isConnected fun i j ↦ (le_total i j).elim (Zigzag.of_hom ∘ homOfLE)
    (Zigzag.of_inv ∘ homOfLE)

/-- `ConnectedComponents (Fin 2)` is a subsingleton (the walking arrow has a single connected
component). -/
scoped instance instSubsingletonConnectedComponentsFinTwo :
    Subsingleton (ConnectedComponents (Fin 2)) where
  allEq q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun i j ↦
    _root_.Quotient.sound (isPreconnected_zigzag i j)

/-- The free groupoid `FreeGroupoid (Fin 2)` of the walking arrow is connected. -/
scoped instance instIsConnectedFreeGroupoidFinTwo : IsConnected (FreeGroupoid (Fin 2)) :=
  zigzag_isConnected fun X Y ↦ by
    obtain ⟨i, rfl⟩ := FreeGroupoid.of_obj_bijective.2 X
    obtain ⟨j, rfl⟩ := FreeGroupoid.of_obj_bijective.2 Y
    exact (le_total i j).elim (Zigzag.of_hom ∘ FreeGroupoid.homMk ∘ homOfLE)
      (Zigzag.of_inv ∘ FreeGroupoid.homMk ∘ homOfLE)

/-- `ConnectedComponents (FreeGroupoid (Fin 2))` is a subsingleton (inverting `0 → 1` keeps `0` and
`1` in a single connected component). -/
scoped instance instSubsingletonConnectedComponentsFreeGroupoidFinTwo :
    Subsingleton (ConnectedComponents (FreeGroupoid (Fin 2))) where
  allEq q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun X Y ↦
    _root_.Quotient.sound (isPreconnected_zigzag X Y)

/-- By contrast, `ConnectedComponents (Core (Fin 2))` is nontrivial: `[0] ≠ [1]` because `0` and
`1` are not isomorphic in `Fin 2`. -/
scoped instance instNontrivialConnectedComponentsCoreFinTwo :
    Nontrivial (ConnectedComponents (Core (Fin 2))) where
  exists_pair_ne := ⟨ConnectedComponents.mk (Core.mk 0), ConnectedComponents.mk (Core.mk 1),
    fun hEq ↦ by
      obtain ⟨e⟩ := Core.zigzag_iff_isIsomorphic.mp (_root_.Quotient.exact hEq)
      have hle : (1 : Fin 2) ≤ 0 := leOfHom e.inv
      omega⟩

/-- On `Fin 2`, the canonical surjection `Quotient (isIsomorphicSetoid (Fin 2)) →
ConnectedComponents (Fin 2)` is not injective. -/
theorem not_injective_isomorphismClassesToConnectedComponents_fin_two :
    ¬ Function.Injective (isomorphismClassesToConnectedComponents (Fin 2)) := fun hInj ↦ by
  have hne :
      _root_.Quotient.mk (isIsomorphicSetoid (Fin 2)) (0 : Fin 2) ≠
        _root_.Quotient.mk (isIsomorphicSetoid (Fin 2)) 1 := fun hEq ↦ by
    obtain ⟨e⟩ := _root_.Quotient.exact hEq
    have hle : (1 : Fin 2) ≤ 0 := leOfHom e.inv
    omega
  exact hne (hInj (Subsingleton.elim _ _))

/-- Positive `[Nontrivial]` witness on `Discrete Bool`: `Core.inclusion (Discrete Bool)` is full. -/
theorem full_core_inclusion_discrete_bool : (Core.inclusion (Discrete Bool)).Full :=
  (Core.inclusion_full_iff_isGroupoid (Discrete Bool)).mpr inferInstance

/-- Positive `[Nontrivial]` witness on `Discrete Bool`: `Cat.of (Discrete Bool)` lies in the
essential image of `Grpd.forgetToCat`. -/
theorem mem_essImage_forgetToCat_discrete_bool :
    Grpd.forgetToCat.{0, 0}.essImage (Cat.of (Discrete Bool)) :=
  (Core.mem_essImage_forgetToCat_iff_isGroupoid (Discrete Bool)).mpr inferInstance

end PaperLib.CategoryTheory
