/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# Tight Symmetric Bimonoidal Categories and Strong Bimonoidal Functors

This module formalizes tight symmetric bimonoidal categories (symmetric rig categories with
invertible distributors and zero absorbers) following Laplaza (1972), Elmendorf–Mandell (2006),
and Johnson–Yau (2024), together with strong symmetric bimonoidal functors, symmetric bimonoidal
natural isomorphisms, derived right coherences, composition, and monoidal transport helpers.
Faithful induction and bimonoidal transport along categorical equivalences are developed in
`PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.Transport`.

Because a bimonoidal category equips a single category `C` with two distinct symmetric monoidal
structures—an additive law `(⊕, 0)` and a multiplicative law `(⊗, 1)`—each symmetric monoidal
structure is packaged as a `PaperLib.CategoryTheory.SymmMonoidal C` bundle wrapping Mathlib's
canonical `MonoidalCategory C` and `SymmetricCategory C` typeclasses without diamond collisions.

## Main definitions

* `PaperLib.CategoryTheory.SymmMonoidal`: bundled `MonoidalCategory` + `SymmetricCategory`
  structure on `C`, with operations, structural isomorphisms, four-fold interchange, coherence
  rewrites, and transport along categorical equivalences via `CategoryTheory.Monoidal.transport`.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory`: tight symmetric bimonoidal category with
  additive and multiplicative `SymmMonoidal` structures, natural zero-absorption isomorphisms
  `leftZeroMul` and `rightZeroMul`, natural distributivity isomorphisms `leftDistrib` and
  `rightDistrib`, and Laplaza's coherence axioms.
* `PaperLib.CategoryTheory.StrongSymmMonoidal`: strong symmetric monoidal structure on a functor
  between bundled symmetric monoidal structures, with identity, composition, and equivalence
  transport upgrades.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor`: strong symmetric bimonoidal functor
  between tight symmetric bimonoidal categories, with identity and composition.
* `PaperLib.CategoryTheory.SymmBimonoidalNatIso`: symmetric bimonoidal natural isomorphism
  between strong symmetric bimonoidal functors, with `refl`, `symm`, and `trans`.

## Main results

* `PaperLib.CategoryTheory.SymmBimonoidalCategory.braiding_leftZeroMul`: derived braiding
  compatibility `(mul.braiding X 0).hom ≫ (leftZeroMul X).hom = (rightZeroMul X).hom`.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.map_rightZeroMul`: every strong symmetric
  bimonoidal functor automatically commutes with right zero absorption.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.map_rightDistrib`: every strong symmetric
  bimonoidal functor automatically commutes with right distributivity.

## References

* Miguel L. Laplaza, *Coherence for distributivity*, in *Coherence in Categories*, Lecture Notes
  in Mathematics, vol. 281, Springer, 1972, pp. 29–65, DOI `10.1007/bfb0059555`.
* A. D. Elmendorf and M. A. Mandell, *Rings, modules, and algebras in infinite loop space
  theory*, Advances in Mathematics 205 (2006), no. 1, 163–228, DOI `10.1016/j.aim.2005.07.007`.
* Niles Johnson and Donald Yau, *Bimonoidal Categories, E_n-Monoidal Categories, and Algebraic
  K-Theory*, Mathematical Surveys and Monographs, vol. 285, American Mathematical Society, 2024,
  DOI `10.1090/surv/285`.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace PaperLib

namespace CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.MonoidalCategory

/-! ### 1. Value-level symmetric monoidal structures -/

/-- A bundled symmetric monoidal structure on a category `C`, wrapping Mathlib's `MonoidalCategory`
and `SymmetricCategory` so a single category `C` can carry both an additive `(⊕, 0)` and a
multiplicative `(⊗, 1)` symmetric monoidal structure without instance diamonds. -/
structure SymmMonoidal (C : Type u₁) [Category.{v₁} C] where
  /-- Underlying `MonoidalCategory` structure. -/
  toMonoidalCategory : MonoidalCategory.{v₁} C
  /-- Underlying `SymmetricCategory` structure over `toMonoidalCategory`. -/
  toSymmetricCategory : @SymmetricCategory.{v₁} C _ toMonoidalCategory

namespace SymmMonoidal

variable {C : Type u₁} [Category.{v₁} C] (M : SymmMonoidal C)

/-- Package ambient `[MonoidalCategory C] [SymmetricCategory C]` instances into `SymmMonoidal C`. -/
@[expose]
def ofMonoidalCategory (C : Type u₁) [Category.{v₁} C] [hM : MonoidalCategory.{v₁} C]
    [hS : SymmetricCategory.{v₁} C] : SymmMonoidal C :=
  ⟨hM, hS⟩

/-- Underlying `BraidedCategory` instance of `M : SymmMonoidal C`. -/
@[expose, instance_reducible]
def toBraidedCategory : @BraidedCategory.{v₁} C _ M.toMonoidalCategory :=
  @SymmetricCategory.toBraidedCategory C _ M.toMonoidalCategory M.toSymmetricCategory

/-- Binary monoidal product `X ⊙ Y` of `M`. -/
@[expose]
def tensorObj (X Y : C) : C :=
  @MonoidalCategoryStruct.tensorObj C _ M.toMonoidalCategory.toMonoidalCategoryStruct X Y

/-- Monoidal unit `I` of `M`. -/
@[expose]
def tensorUnit : C :=
  @MonoidalCategoryStruct.tensorUnit C _ M.toMonoidalCategory.toMonoidalCategoryStruct

/-- Functorial action `f ⊙ g` on morphisms. -/
@[expose]
def tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    M.tensorObj X₁ X₂ ⟶ M.tensorObj Y₁ Y₂ :=
  @MonoidalCategoryStruct.tensorHom C _ M.toMonoidalCategory.toMonoidalCategoryStruct _ _ _ _ f g

/-- Left whiskering `X ◁ f` of `M`. -/
@[expose]
def whiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    M.tensorObj X Y₁ ⟶ M.tensorObj X Y₂ :=
  @MonoidalCategoryStruct.whiskerLeft C _ M.toMonoidalCategory.toMonoidalCategoryStruct X _ _ f

/-- Right whiskering `f ▷ Y` of `M`. -/
@[expose]
def whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    M.tensorObj X₁ Y ⟶ M.tensorObj X₂ Y :=
  @MonoidalCategoryStruct.whiskerRight C _ M.toMonoidalCategory.toMonoidalCategoryStruct _ _ f Y

/-- Functorial action of `M` on isomorphisms. -/
@[expose]
def tensorIso {X₁ Y₁ X₂ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    M.tensorObj X₁ X₂ ≅ M.tensorObj Y₁ Y₂ :=
  @MonoidalCategory.tensorIso C _ M.toMonoidalCategory _ _ _ _ e₁ e₂

/-- Associator isomorphism `(X ⊙ Y) ⊙ Z ≅ X ⊙ (Y ⊙ Z)` of `M`. -/
@[expose]
def associator (X Y Z : C) :
    M.tensorObj (M.tensorObj X Y) Z ≅ M.tensorObj X (M.tensorObj Y Z) :=
  @MonoidalCategoryStruct.associator C _ M.toMonoidalCategory.toMonoidalCategoryStruct X Y Z

/-- Left unitor isomorphism `I ⊙ X ≅ X` of `M`. -/
@[expose]
def leftUnitor (X : C) : M.tensorObj M.tensorUnit X ≅ X :=
  @MonoidalCategoryStruct.leftUnitor C _ M.toMonoidalCategory.toMonoidalCategoryStruct X

/-- Right unitor isomorphism `X ⊙ I ≅ X` of `M`. -/
@[expose]
def rightUnitor (X : C) : M.tensorObj X M.tensorUnit ≅ X :=
  @MonoidalCategoryStruct.rightUnitor C _ M.toMonoidalCategory.toMonoidalCategoryStruct X

/-- Symmetric braiding isomorphism `X ⊙ Y ≅ Y ⊙ X` of `M`. -/
@[expose]
def braiding (X Y : C) : M.tensorObj X Y ≅ M.tensorObj Y X :=
  @BraidedCategory.braiding C _ M.toMonoidalCategory M.toBraidedCategory X Y

/-- Canonical middle-four interchange isomorphism
`(W ⊙ X) ⊙ (Y ⊙ Z) ≅ (W ⊙ Y) ⊙ (X ⊙ Z)` in `M`. -/
@[expose]
def fourInterchange (W X Y Z : C) :
    M.tensorObj (M.tensorObj W X) (M.tensorObj Y Z) ≅
      M.tensorObj (M.tensorObj W Y) (M.tensorObj X Z) :=
  M.associator W X (M.tensorObj Y Z) ≪≫
    M.tensorIso (Iso.refl W) ((M.associator X Y Z).symm ≪≫
      M.tensorIso (M.braiding X Y) (Iso.refl Z) ≪≫ M.associator Y X Z) ≪≫
    (M.associator W Y (M.tensorObj X Z)).symm

@[simp]
theorem tensorHom_id (X Y : C) : M.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (M.tensorObj X Y) := by
  let _ := M.toMonoidalCategory; exact id_tensorHom_id X Y

theorem tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁)
    (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    M.tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) = M.tensorHom f₁ f₂ ≫ M.tensorHom g₁ g₂ := by
  let _ := M.toMonoidalCategory; exact (tensorHom_comp_tensorHom f₁ f₂ g₁ g₂).symm

@[reassoc]
theorem tensorHom_comp_hom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁)
    (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    M.tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) = M.tensorHom f₁ f₂ ≫ M.tensorHom g₁ g₂ :=
  M.tensorHom_comp f₁ g₁ f₂ g₂

theorem whiskerLeft_eq_tensorHom (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    M.whiskerLeft X f = M.tensorHom (𝟙 X) f := by
  let _ := M.toMonoidalCategory; exact (id_tensorHom X f).symm

theorem whiskerRight_eq_tensorHom {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    M.whiskerRight f Y = M.tensorHom f (𝟙 Y) := by
  let _ := M.toMonoidalCategory; exact (MonoidalCategory.tensorHom_id f Y).symm

instance isIso_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsIso f] [IsIso g] :
    IsIso (M.tensorHom f g) := by
  let _ := M.toMonoidalCategory
  change IsIso (f ⊗ₘ g)
  infer_instance

instance isIso_whiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) [IsIso f] :
    IsIso (M.whiskerLeft X f) := by
  rw [M.whiskerLeft_eq_tensorHom]
  infer_instance

instance isIso_whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) [IsIso f] :
    IsIso (M.whiskerRight f Y) := by
  rw [M.whiskerRight_eq_tensorHom]
  infer_instance

@[reassoc]
theorem whiskerLeft_comp_hom (X : C) {Y₁ Y₂ Y₃ : C} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    M.whiskerLeft X (f ≫ g) = M.whiskerLeft X f ≫ M.whiskerLeft X g := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.whiskerLeft_comp X f g

@[reassoc]
theorem comp_whiskerRight_hom {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (Y : C) :
    M.whiskerRight (f ≫ g) Y = M.whiskerRight f Y ≫ M.whiskerRight g Y := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.comp_whiskerRight f g Y

@[reassoc]
theorem whisker_exchange_hom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    M.whiskerRight f Y ≫ M.whiskerLeft X g = M.whiskerLeft W g ≫ M.whiskerRight f Z := by
  let _ := M.toMonoidalCategory; exact (MonoidalCategory.whisker_exchange f g).symm

@[reassoc]
theorem tensorHom_def_left {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    M.tensorHom f g = M.whiskerRight f Y ≫ M.whiskerLeft X g := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.tensorHom_def f g

@[reassoc]
theorem tensorHom_def_right {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    M.tensorHom f g = M.whiskerLeft W g ≫ M.whiskerRight f Z := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.tensorHom_def' f g

@[reassoc]
theorem associator_naturality_hom {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂) :
    M.tensorHom (M.tensorHom f g) h ≫ (M.associator X₂ Y₂ Z₂).hom =
      (M.associator X₁ Y₁ Z₁).hom ≫ M.tensorHom f (M.tensorHom g h) := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.associator_naturality f g h

@[reassoc]
theorem associator_inv_naturality_hom {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂) :
    M.tensorHom f (M.tensorHom g h) ≫ (M.associator X₂ Y₂ Z₂).inv =
      (M.associator X₁ Y₁ Z₁).inv ≫ M.tensorHom (M.tensorHom f g) h := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.associator_inv_naturality f g h

@[simp]
theorem tensorIso_hom {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ≅ X₂) (g : Y₁ ≅ Y₂) :
    (M.tensorIso f g).hom = M.tensorHom f.hom g.hom := by
  let _ := M.toMonoidalCategory; rfl

theorem fourInterchange_hom_eq (W X Y Z : C) :
    (M.fourInterchange W X Y Z).hom =
      (M.associator W X (M.tensorObj Y Z)).hom ≫
        M.whiskerLeft W ((M.associator X Y Z).inv ≫
          M.whiskerRight (M.braiding X Y).hom Z ≫ (M.associator Y X Z).hom) ≫
        (M.associator W Y (M.tensorObj X Z)).inv := by
  simp only [fourInterchange, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    ← M.whiskerLeft_eq_tensorHom, ← M.whiskerRight_eq_tensorHom]

@[reassoc]
theorem leftUnitor_naturality_hom {X Y : C} (f : X ⟶ Y) :
    M.whiskerLeft M.tensorUnit f ≫ (M.leftUnitor Y).hom = (M.leftUnitor X).hom ≫ f := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.leftUnitor_naturality f

@[reassoc]
theorem rightUnitor_naturality_hom {X Y : C} (f : X ⟶ Y) :
    M.whiskerRight f M.tensorUnit ≫ (M.rightUnitor Y).hom = (M.rightUnitor X).hom ≫ f := by
  let _ := M.toMonoidalCategory; exact MonoidalCategory.rightUnitor_naturality f

@[reassoc]
theorem braiding_naturality_hom {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    M.tensorHom f g ≫ (M.braiding X₂ Y₂).hom = (M.braiding X₁ Y₁).hom ≫ M.tensorHom g f := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact BraidedCategory.braiding_naturality f g

@[simp]
theorem braiding_braiding (X Y : C) :
    (M.braiding X Y).hom ≫ (M.braiding Y X).hom = 𝟙 (M.tensorObj X Y) := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact SymmetricCategory.symmetry X Y

theorem braiding_inv (X Y : C) : (M.braiding X Y).inv = (M.braiding Y X).hom := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact (SymmetricCategory.braiding_swap_eq_inv_braiding X Y).symm

@[reassoc]
theorem fourInterchange_naturality_hom {W₁ W₂ X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (fW : W₁ ⟶ W₂) (fX : X₁ ⟶ X₂) (fY : Y₁ ⟶ Y₂) (fZ : Z₁ ⟶ Z₂) :
    M.tensorHom (M.tensorHom fW fX) (M.tensorHom fY fZ) ≫ (M.fourInterchange W₂ X₂ Y₂ Z₂).hom =
      (M.fourInterchange W₁ X₁ Y₁ Z₁).hom ≫
        M.tensorHom (M.tensorHom fW fY) (M.tensorHom fX fZ) := by
  simp only [fourInterchange, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, assoc]
  have hmid :
      M.tensorHom fX (M.tensorHom fY fZ) ≫
          ((M.associator X₂ Y₂ Z₂).inv ≫ M.tensorHom (M.braiding X₂ Y₂).hom (𝟙 Z₂) ≫
            (M.associator Y₂ X₂ Z₂).hom) =
        ((M.associator X₁ Y₁ Z₁).inv ≫ M.tensorHom (M.braiding X₁ Y₁).hom (𝟙 Z₁) ≫
            (M.associator Y₁ X₁ Z₁).hom) ≫
          M.tensorHom fY (M.tensorHom fX fZ) := by
    rw [M.associator_inv_naturality_hom_assoc fX fY fZ,
      ← M.tensorHom_comp_hom_assoc (M.tensorHom fX fY) (M.braiding X₂ Y₂).hom fZ (𝟙 Z₂),
      comp_id, M.braiding_naturality_hom fX fY, ← id_comp fZ,
      M.tensorHom_comp_hom_assoc (M.braiding X₁ Y₁).hom (M.tensorHom fY fX) (𝟙 Z₁) fZ,
      id_comp, M.associator_naturality_hom fY fX fZ, assoc, assoc]
  rw [M.associator_naturality_hom_assoc fW fX (M.tensorHom fY fZ),
    ← M.tensorHom_comp_hom_assoc fW (𝟙 W₂) (M.tensorHom fX (M.tensorHom fY fZ)), comp_id, hmid,
    ← id_comp fW, M.tensorHom_comp_hom_assoc (𝟙 W₁) fW, id_comp,
    M.associator_inv_naturality_hom fW fY (M.tensorHom fX fZ)]

/-- Transport `M : SymmMonoidal C` along a categorical equivalence `e : C ≌ D`. -/
noncomputable def transport {D : Type u₂} [Category.{v₂} D] (M : SymmMonoidal C) (e : C ≌ D) :
    SymmMonoidal D :=
  let _ := M.toMonoidalCategory
  let _ := M.toSymmetricCategory
  { toMonoidalCategory :=
      (inferInstance : MonoidalCategory (Monoidal.Transported e))
    toSymmetricCategory :=
      (inferInstance : SymmetricCategory (Monoidal.Transported e)) }

theorem transport_tensorObj {D : Type u₂} [Category.{v₂} D] (M : SymmMonoidal C) (e : C ≌ D)
    (X Y : D) :
    (M.transport e).tensorObj X Y =
      e.functor.obj (M.tensorObj (e.inverse.obj X) (e.inverse.obj Y)) := by
  rfl

theorem transport_tensorUnit {D : Type u₂} [Category.{v₂} D] (M : SymmMonoidal C) (e : C ≌ D) :
    (M.transport e).tensorUnit = e.functor.obj M.tensorUnit := by
  rfl

/-- Characterization of the unit and binary tensor product of `M.transport e`. -/
theorem transport_eq {D : Type u₂} [Category.{v₂} D] (M : SymmMonoidal C) (e : C ≌ D) :
    (M.transport e).tensorUnit = e.functor.obj M.tensorUnit ∧
      ∀ X Y : D, (M.transport e).tensorObj X Y =
        e.functor.obj (M.tensorObj (e.inverse.obj X) (e.inverse.obj Y)) :=
  ⟨M.transport_tensorUnit e, M.transport_tensorObj e⟩

end SymmMonoidal

/-! ### 2. Tight symmetric bimonoidal categories (Laplaza / Johnson–Yau Definition 2.1.2) -/

/-- A *tight symmetric bimonoidal category* (Laplaza 1972; Elmendorf–Mandell 2006, Definition 3.1;
Johnson–Yau 2024, Definition 2.1.2) equips a category `C` with an additive symmetric monoidal
structure `add`, a multiplicative symmetric monoidal structure `mul`, natural zero-absorption
isomorphisms `leftZeroMul : 0 ⊗ X ≅ 0` and `rightZeroMul : X ⊗ 0 ≅ 0`, and natural distributivity
isomorphisms `leftDistrib : X ⊗ (Y ⊕ Z) ≅ (X ⊗ Y) ⊕ (X ⊗ Z)` and
`rightDistrib : (X ⊕ Y) ⊗ Z ≅ (X ⊗ Z) ⊕ (Y ⊗ Z)`, subject to Laplaza's coherence axioms. -/
class SymmBimonoidalCategory (C : Type u₁) [Category.{v₁} C] where
  /-- Additive symmetric monoidal structure `(⊕, 0)` on `C`. -/
  add : SymmMonoidal C
  /-- Multiplicative symmetric monoidal structure `(⊗, 1)` on `C`. -/
  mul : SymmMonoidal C
  /-- Left zero-absorption isomorphism `0 ⊗ X ≅ 0`. -/
  leftZeroMul (X : C) : mul.tensorObj add.tensorUnit X ≅ add.tensorUnit
  /-- Right zero-absorption isomorphism `X ⊗ 0 ≅ 0`. -/
  rightZeroMul (X : C) : mul.tensorObj X add.tensorUnit ≅ add.tensorUnit
  /-- Left distributivity isomorphism `X ⊗ (Y ⊕ Z) ≅ (X ⊗ Y) ⊕ (X ⊗ Z)`. -/
  leftDistrib (X Y Z : C) :
    mul.tensorObj X (add.tensorObj Y Z) ≅
      add.tensorObj (mul.tensorObj X Y) (mul.tensorObj X Z)
  /-- Right distributivity isomorphism `(X ⊕ Y) ⊗ Z ≅ (X ⊗ Z) ⊕ (Y ⊗ Z)`. -/
  rightDistrib (X Y Z : C) :
    mul.tensorObj (add.tensorObj X Y) Z ≅
      add.tensorObj (mul.tensorObj X Z) (mul.tensorObj Y Z)
  /-- Naturality of `leftZeroMul`. -/
  leftZeroMul_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    mul.whiskerLeft add.tensorUnit f ≫ (leftZeroMul Y).hom = (leftZeroMul X).hom := by cat_disch
  /-- Naturality of `rightZeroMul`. -/
  rightZeroMul_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    mul.whiskerRight f add.tensorUnit ≫ (rightZeroMul Y).hom = (rightZeroMul X).hom := by cat_disch
  /-- Naturality of `leftDistrib`. -/
  leftDistrib_naturality : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂),
    mul.tensorHom f (add.tensorHom g h) ≫ (leftDistrib X₂ Y₂ Z₂).hom =
      (leftDistrib X₁ Y₁ Z₁).hom ≫ add.tensorHom (mul.tensorHom f g) (mul.tensorHom f h) := by
    cat_disch
  /-- Naturality of `rightDistrib`. -/
  rightDistrib_naturality : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂),
    mul.tensorHom (add.tensorHom f g) h ≫ (rightDistrib X₂ Y₂ Z₂).hom =
      (rightDistrib X₁ Y₁ Z₁).hom ≫ add.tensorHom (mul.tensorHom f h) (mul.tensorHom g h) := by
    cat_disch
  /-- (L1a) Braiding compatibility between `rightDistrib` and `leftDistrib`. -/
  rightDistrib_braiding : ∀ (X Y Z : C),
    (rightDistrib X Y Z).hom ≫
        add.tensorHom (mul.braiding X Z).hom (mul.braiding Y Z).hom =
      (mul.braiding (add.tensorObj X Y) Z).hom ≫ (leftDistrib Z X Y).hom := by cat_disch
  /-- (L1b) Additive braiding compatibility of `leftDistrib`. -/
  leftDistrib_addBraiding : ∀ (X Y Z : C),
    mul.whiskerLeft X (add.braiding Y Z).hom ≫ (leftDistrib X Z Y).hom =
      (leftDistrib X Y Z).hom ≫
        (add.braiding (mul.tensorObj X Y) (mul.tensorObj X Z)).hom := by cat_disch
  /-- (L1c) Additive braiding compatibility of `rightDistrib`. -/
  rightDistrib_addBraiding : ∀ (X Y Z : C),
    mul.whiskerRight (add.braiding X Y).hom Z ≫ (rightDistrib Y X Z).hom =
      (rightDistrib X Y Z).hom ≫
        (add.braiding (mul.tensorObj X Z) (mul.tensorObj Y Z)).hom := by cat_disch
  /-- (L2a) Additive associativity pentagon for `leftDistrib`. -/
  leftDistrib_addAssoc : ∀ (X Y Z W : C),
    (leftDistrib X (add.tensorObj Y Z) W).hom ≫
        add.whiskerRight (leftDistrib X Y Z).hom (mul.tensorObj X W) ≫
        (add.associator (mul.tensorObj X Y) (mul.tensorObj X Z) (mul.tensorObj X W)).hom =
      mul.whiskerLeft X (add.associator Y Z W).hom ≫
        (leftDistrib X Y (add.tensorObj Z W)).hom ≫
        add.whiskerLeft (mul.tensorObj X Y) (leftDistrib X Z W).hom := by cat_disch
  /-- (L2b) Additive associativity pentagon for `rightDistrib`. -/
  rightDistrib_addAssoc : ∀ (X Y Z W : C),
    (rightDistrib (add.tensorObj X Y) Z W).hom ≫
        add.whiskerRight (rightDistrib X Y W).hom (mul.tensorObj Z W) ≫
        (add.associator (mul.tensorObj X W) (mul.tensorObj Y W) (mul.tensorObj Z W)).hom =
      mul.whiskerRight (add.associator X Y Z).hom W ≫
        (rightDistrib X (add.tensorObj Y Z) W).hom ≫
        add.whiskerLeft (mul.tensorObj X W) (rightDistrib Y Z W).hom := by cat_disch
  /-- (L3a) Left multiplicative associativity for `leftDistrib`. -/
  leftDistrib_mulAssoc : ∀ (X Y Z W : C),
    (leftDistrib (mul.tensorObj X Y) Z W).hom ≫
        add.tensorHom (mul.associator X Y Z).hom (mul.associator X Y W).hom =
      (mul.associator X Y (add.tensorObj Z W)).hom ≫
        mul.whiskerLeft X (leftDistrib Y Z W).hom ≫
        (leftDistrib X (mul.tensorObj Y Z) (mul.tensorObj Y W)).hom := by cat_disch
  /-- (L3b) Right multiplicative associativity for `rightDistrib`. -/
  rightDistrib_mulAssoc : ∀ (X Y Z W : C),
    mul.whiskerRight (rightDistrib X Y Z).hom W ≫
        (rightDistrib (mul.tensorObj X Z) (mul.tensorObj Y Z) W).hom ≫
        add.tensorHom (mul.associator X Z W).hom (mul.associator Y Z W).hom =
      (mul.associator (add.tensorObj X Y) Z W).hom ≫
        (rightDistrib X Y (mul.tensorObj Z W)).hom := by cat_disch
  /-- (L3c) Middle multiplicative associativity for `leftDistrib` and `rightDistrib`. -/
  middleDistrib_mulAssoc : ∀ (X Y Z W : C),
    mul.whiskerRight (leftDistrib X Y Z).hom W ≫
        (rightDistrib (mul.tensorObj X Y) (mul.tensorObj X Z) W).hom ≫
        add.tensorHom (mul.associator X Y W).hom (mul.associator X Z W).hom =
      (mul.associator X (add.tensorObj Y Z) W).hom ≫
        mul.whiskerLeft X (rightDistrib Y Z W).hom ≫
        (leftDistrib X (mul.tensorObj Y W) (mul.tensorObj Z W)).hom := by cat_disch
  /-- (L4a) Multiplicative left unitality of `leftDistrib`. -/
  leftDistrib_mulLeftUnitor : ∀ (X Y : C),
    (leftDistrib mul.tensorUnit X Y).hom ≫
        add.tensorHom (mul.leftUnitor X).hom (mul.leftUnitor Y).hom =
      (mul.leftUnitor (add.tensorObj X Y)).hom := by cat_disch
  /-- (L4b) Multiplicative right unitality of `rightDistrib`. -/
  rightDistrib_mulRightUnitor : ∀ (X Y : C),
    (rightDistrib X Y mul.tensorUnit).hom ≫
        add.tensorHom (mul.rightUnitor X).hom (mul.rightUnitor Y).hom =
      (mul.rightUnitor (add.tensorObj X Y)).hom := by cat_disch
  /-- (L5) Laplaza's four-fold interchange on `(X ⊕ Y) ⊗ (Z ⊕ W)`. -/
  fourDistrib_interchange : ∀ (X Y Z W : C),
    (leftDistrib (add.tensorObj X Y) Z W).hom ≫
        add.tensorHom (rightDistrib X Y Z).hom (rightDistrib X Y W).hom ≫
        (add.fourInterchange (mul.tensorObj X Z) (mul.tensorObj Y Z)
          (mul.tensorObj X W) (mul.tensorObj Y W)).hom =
      (rightDistrib X Y (add.tensorObj Z W)).hom ≫
        add.tensorHom (leftDistrib X Z W).hom (leftDistrib Y Z W).hom := by cat_disch
  /-- (L6a) Agreement of left and right zero absorption on `0 ⊗ 0`. -/
  leftZeroMul_zero :
    (leftZeroMul add.tensorUnit).hom = (rightZeroMul add.tensorUnit).hom := by cat_disch
  /-- (L6b) Multiplicative braiding compatibility of `leftZeroMul` and `rightZeroMul`. -/
  zeroMul_braiding : ∀ (X : C),
    (mul.braiding add.tensorUnit X).hom ≫ (rightZeroMul X).hom = (leftZeroMul X).hom := by
    cat_disch
  /-- (L6c) Compatibility of `leftZeroMul` with multiplicative right unitor on `0 ⊗ 1`. -/
  leftZeroMul_one :
    (leftZeroMul mul.tensorUnit).hom = (mul.rightUnitor add.tensorUnit).hom := by cat_disch
  /-- (L6d) Compatibility of `rightZeroMul` with multiplicative left unitor on `1 ⊗ 0`. -/
  rightZeroMul_one :
    (rightZeroMul mul.tensorUnit).hom = (mul.leftUnitor add.tensorUnit).hom := by cat_disch
  /-- (L6e) Multiplicative associativity on `(0 ⊗ X) ⊗ Y`. -/
  leftZeroMul_mulAssoc : ∀ (X Y : C),
    (mul.associator add.tensorUnit X Y).hom ≫ (leftZeroMul (mul.tensorObj X Y)).hom =
      mul.whiskerRight (leftZeroMul X).hom Y ≫ (leftZeroMul Y).hom := by cat_disch
  /-- (L6f) Multiplicative associativity on `(X ⊗ 0) ⊗ Y`. -/
  middleZeroMul_mulAssoc : ∀ (X Y : C),
    (mul.associator X add.tensorUnit Y).hom ≫
        mul.whiskerLeft X (leftZeroMul Y).hom ≫ (rightZeroMul X).hom =
      mul.whiskerRight (rightZeroMul X).hom Y ≫ (leftZeroMul Y).hom := by cat_disch
  /-- (L6g) Multiplicative associativity on `(X ⊗ Y) ⊗ 0`. -/
  rightZeroMul_mulAssoc : ∀ (X Y : C),
    (mul.associator X Y add.tensorUnit).hom ≫
        mul.whiskerLeft X (rightZeroMul Y).hom ≫ (rightZeroMul X).hom =
      (rightZeroMul (mul.tensorObj X Y)).hom := by cat_disch
  /-- (L6h) Additive left unitor compatibility with `leftDistrib` on `X ⊗ (0 ⊕ Y)`. -/
  leftDistrib_addLeftUnitor : ∀ (X Y : C),
    (leftDistrib X add.tensorUnit Y).hom ≫
        add.whiskerRight (rightZeroMul X).hom (mul.tensorObj X Y) ≫
        (add.leftUnitor (mul.tensorObj X Y)).hom =
      mul.whiskerLeft X (add.leftUnitor Y).hom := by cat_disch
  /-- (L6i) Additive right unitor compatibility with `leftDistrib` on `X ⊗ (Y ⊕ 0)`. -/
  leftDistrib_addRightUnitor : ∀ (X Y : C),
    (leftDistrib X Y add.tensorUnit).hom ≫
        add.whiskerLeft (mul.tensorObj X Y) (rightZeroMul X).hom ≫
        (add.rightUnitor (mul.tensorObj X Y)).hom =
      mul.whiskerLeft X (add.rightUnitor Y).hom := by cat_disch
  /-- (L6j) Additive left unitor compatibility with `rightDistrib` on `(0 ⊕ X) ⊗ Y`. -/
  rightDistrib_addLeftUnitor : ∀ (X Y : C),
    (rightDistrib add.tensorUnit X Y).hom ≫
        add.whiskerRight (leftZeroMul Y).hom (mul.tensorObj X Y) ≫
        (add.leftUnitor (mul.tensorObj X Y)).hom =
      mul.whiskerRight (add.leftUnitor X).hom Y := by cat_disch
  /-- (L6k) Additive right unitor compatibility with `rightDistrib` on `(X ⊕ 0) ⊗ Y`. -/
  rightDistrib_addRightUnitor : ∀ (X Y : C),
    (rightDistrib X add.tensorUnit Y).hom ≫
        add.whiskerLeft (mul.tensorObj X Y) (leftZeroMul Y).hom ≫
        (add.rightUnitor (mul.tensorObj X Y)).hom =
      mul.whiskerRight (add.rightUnitor X).hom Y := by cat_disch
  /-- (L6l) Left zero absorption over `0 ⊗ (X ⊕ Y)`. -/
  leftDistrib_zero_left : ∀ (X Y : C),
    (leftDistrib add.tensorUnit X Y).hom ≫
        add.tensorHom (leftZeroMul X).hom (leftZeroMul Y).hom ≫
        (add.leftUnitor add.tensorUnit).hom =
      (leftZeroMul (add.tensorObj X Y)).hom := by cat_disch

namespace SymmBimonoidalCategory

section Accessors

variable (C : Type u₁) [Category.{v₁} C] [SymmBimonoidalCategory C]

/-- Additive zero object `0` of `C`. -/
abbrev zeroObj : C := (add (C := C)).tensorUnit

/-- Multiplicative unit object `1` of `C`. -/
abbrev oneObj : C := (mul (C := C)).tensorUnit

variable {C}

/-- Additive binary operation `X ⊕ Y` on `C`. -/
abbrev addObj (X Y : C) : C := (add (C := C)).tensorObj X Y

/-- Multiplicative binary operation `X ⊗ Y` on `C`. -/
abbrev mulObj (X Y : C) : C := (mul (C := C)).tensorObj X Y

/-- Additive morphism action `f ⊕ g` on `C`. -/
abbrev addHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    addObj X₁ X₂ ⟶ addObj Y₁ Y₂ :=
  (add (C := C)).tensorHom f g

/-- Multiplicative morphism action `f ⊗ g` on `C`. -/
abbrev mulHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    mulObj X₁ X₂ ⟶ mulObj Y₁ Y₂ :=
  (mul (C := C)).tensorHom f g

/-- Additive isomorphism action on `C`. -/
abbrev addIso {X₁ Y₁ X₂ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    addObj X₁ X₂ ≅ addObj Y₁ Y₂ :=
  (add (C := C)).tensorIso e₁ e₂

/-- Multiplicative isomorphism action on `C`. -/
abbrev mulIso {X₁ Y₁ X₂ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    mulObj X₁ X₂ ≅ mulObj Y₁ Y₂ :=
  (mul (C := C)).tensorIso e₁ e₂

/-- Derived identity `(mul.braiding X 0).hom ≫ (leftZeroMul X).hom = (rightZeroMul X).hom`. -/
theorem braiding_leftZeroMul (X : C) :
    (mul.braiding X (zeroObj C)).hom ≫ (leftZeroMul X).hom = (rightZeroMul X).hom := by
  rw [← zeroMul_braiding X, ← assoc, SymmMonoidal.braiding_braiding, id_comp]

end Accessors

end SymmBimonoidalCategory

/-! ### 3. Strong symmetric monoidal and bimonoidal functors -/

/-- Strong symmetric monoidal structure on `F : C ⥤ D` relative to bundled `MC : SymmMonoidal C`
and `MD : SymmMonoidal D`. -/
structure StrongSymmMonoidal {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (MC : SymmMonoidal C) (MD : SymmMonoidal D) (F : C ⥤ D) where
  /-- Underlying `Functor.Braided` (and hence `Functor.Monoidal`) structure. -/
  toBraided :
    @Functor.Braided C _ MC.toMonoidalCategory MC.toBraidedCategory
      D _ MD.toMonoidalCategory MD.toBraidedCategory F

namespace StrongSymmMonoidal

section Basic

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {MC : SymmMonoidal C} {MD : SymmMonoidal D} {ME : SymmMonoidal E}
  {F : C ⥤ D} (S : StrongSymmMonoidal MC MD F)

/-- Underlying `Functor.Monoidal` structure of `S`. -/
@[expose, instance_reducible]
def toMonoidal : @Functor.Monoidal C _ MC.toMonoidalCategory D _ MD.toMonoidalCategory F :=
  @Functor.Braided.toMonoidal C _ MC.toMonoidalCategory MC.toBraidedCategory
    D _ MD.toMonoidalCategory MD.toBraidedCategory F S.toBraided

/-- Unit isomorphism `I_D ≅ F(I_C)` of `S`. -/
@[expose]
def εIso : MD.tensorUnit ≅ F.obj MC.tensorUnit :=
  @Functor.Monoidal.εIso C _ MC.toMonoidalCategory D _ MD.toMonoidalCategory F S.toMonoidal

/-- Tensorator isomorphism `F(X) ⊙ F(Y) ≅ F(X ⊙ Y)` of `S`. -/
@[expose]
def μIso (X Y : C) : MD.tensorObj (F.obj X) (F.obj Y) ≅ F.obj (MC.tensorObj X Y) :=
  @Functor.Monoidal.μIso C _ MC.toMonoidalCategory D _ MD.toMonoidalCategory F S.toMonoidal X Y

/-- Construct `StrongSymmMonoidal` from `Functor.CoreMonoidal` and braiding preservation. -/
@[expose]
def ofCoreMonoidal
    (core : @Functor.CoreMonoidal C _ MC.toMonoidalCategory D _ MD.toMonoidalCategory F)
    (hbraid : ∀ X Y : C,
      (@Functor.CoreMonoidal.μIso C _ MC.toMonoidalCategory D _ MD.toMonoidalCategory F core
          X Y).hom ≫ F.map (MC.braiding X Y).hom =
        (MD.braiding (F.obj X) (F.obj Y)).hom ≫
          (@Functor.CoreMonoidal.μIso C _ MC.toMonoidalCategory D _ MD.toMonoidalCategory F core
            Y X).hom) :
    StrongSymmMonoidal MC MD F :=
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory
  let _ := MD.toMonoidalCategory; let _ := MD.toSymmetricCategory
  let _ : F.Monoidal := core.toMonoidal
  { toBraided :=
      { braided := fun X Y => by
          change (core.μIso X Y).hom ≫ F.map (MC.braiding X Y).hom =
            (MD.braiding (F.obj X) (F.obj Y)).hom ≫ (core.μIso Y X).hom
          exact hbraid X Y } }

/-- Identity `StrongSymmMonoidal` on `𝟭 C`. -/
@[expose]
def id (MC : SymmMonoidal C) : StrongSymmMonoidal MC MC (𝟭 C) :=
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory
  ⟨inferInstance⟩

/-- Composite `StrongSymmMonoidal` on `F ⋙ G`. -/
@[expose]
def comp {G : D ⥤ E} (S₁ : StrongSymmMonoidal MC MD F)
    (S₂ : StrongSymmMonoidal MD ME G) :
    StrongSymmMonoidal MC ME (F ⋙ G) :=
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory
  let _ := MD.toMonoidalCategory; let _ := MD.toSymmetricCategory
  let _ := ME.toMonoidalCategory; let _ := ME.toSymmetricCategory
  let _ := S₁.toBraided; let _ := S₂.toBraided
  ⟨inferInstance⟩

theorem braiding_comm (X Y : C) :
    (S.μIso X Y).hom ≫ F.map (MC.braiding X Y).hom =
      (MD.braiding (F.obj X) (F.obj Y)).hom ≫ (S.μIso Y X).hom := by
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory
  let _ := MD.toMonoidalCategory; let _ := MD.toSymmetricCategory
  let _ := S.toBraided
  simp only [SymmMonoidal.braiding, μIso, Functor.Monoidal.μIso_hom]
  exact Functor.LaxBraided.braided X Y

@[reassoc]
theorem braiding_comm_hom (X Y : C) :
    (S.μIso X Y).hom ≫ F.map (MC.braiding X Y).hom =
      (MD.braiding (F.obj X) (F.obj Y)).hom ≫ (S.μIso Y X).hom :=
  S.braiding_comm X Y

theorem naturality {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    MD.tensorHom (F.map f) (F.map g) ≫ (S.μIso Y₁ Y₂).hom =
      (S.μIso X₁ X₂).hom ≫ F.map (MC.tensorHom f g) := by
  let _ := MC.toMonoidalCategory; let _ := MD.toMonoidalCategory; let _ := S.toMonoidal
  simp only [SymmMonoidal.tensorHom, μIso, Functor.Monoidal.μIso_hom]
  exact Functor.LaxMonoidal.μ_natural F f g

@[reassoc]
theorem naturality_hom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    MD.tensorHom (F.map f) (F.map g) ≫ (S.μIso Y₁ Y₂).hom =
      (S.μIso X₁ X₂).hom ≫ F.map (MC.tensorHom f g) :=
  S.naturality f g

@[reassoc]
theorem whiskerLeft_comm (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    MD.whiskerLeft (F.obj X) (F.map f) ≫ (S.μIso X Y₂).hom =
      (S.μIso X Y₁).hom ≫ F.map (MC.whiskerLeft X f) := by
  simpa [SymmMonoidal.whiskerLeft_eq_tensorHom] using S.naturality (𝟙 X) f

@[reassoc]
theorem whiskerRight_comm {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    MD.whiskerRight (F.map f) (F.obj Y) ≫ (S.μIso X₂ Y).hom =
      (S.μIso X₁ Y).hom ≫ F.map (MC.whiskerRight f Y) := by
  simpa [SymmMonoidal.whiskerRight_eq_tensorHom] using S.naturality f (𝟙 Y)

@[reassoc]
theorem associator_comm (X Y Z : C) :
    MD.whiskerRight (S.μIso X Y).hom (F.obj Z) ≫
        (S.μIso (MC.tensorObj X Y) Z).hom ≫ F.map (MC.associator X Y Z).hom =
      (MD.associator (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        MD.whiskerLeft (F.obj X) (S.μIso Y Z).hom ≫ (S.μIso X (MC.tensorObj Y Z)).hom := by
  let _ := MC.toMonoidalCategory; let _ := MD.toMonoidalCategory; let _ := S.toMonoidal
  simp only [SymmMonoidal.tensorObj, SymmMonoidal.whiskerRight,
    SymmMonoidal.whiskerLeft, SymmMonoidal.associator, μIso, Functor.Monoidal.μIso_hom]
  exact Functor.LaxMonoidal.associativity F X Y Z

@[reassoc]
theorem associator_inv_comm (X Y Z : C) :
    MD.whiskerLeft (F.obj X) (S.μIso Y Z).hom ≫
        (S.μIso X (MC.tensorObj Y Z)).hom ≫ F.map (MC.associator X Y Z).inv =
      (MD.associator (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        MD.whiskerRight (S.μIso X Y).hom (F.obj Z) ≫ (S.μIso (MC.tensorObj X Y) Z).hom := by
  let _ := MC.toMonoidalCategory; let _ := MD.toMonoidalCategory; let _ := S.toMonoidal
  simp only [SymmMonoidal.tensorObj, SymmMonoidal.whiskerRight,
    SymmMonoidal.whiskerLeft, SymmMonoidal.associator, μIso, Functor.Monoidal.μIso_hom]
  exact Functor.LaxMonoidal.associativity_inv F X Y Z

@[reassoc]
theorem leftUnitor_comm (X : C) :
    MD.whiskerRight S.εIso.hom (F.obj X) ≫
        (S.μIso MC.tensorUnit X).hom ≫ F.map (MC.leftUnitor X).hom =
      (MD.leftUnitor (F.obj X)).hom := by
  let _ := MC.toMonoidalCategory; let _ := MD.toMonoidalCategory; let _ := S.toMonoidal
  simp only [SymmMonoidal.tensorUnit, SymmMonoidal.whiskerRight,
    SymmMonoidal.leftUnitor, εIso, μIso, Functor.Monoidal.εIso_hom, Functor.Monoidal.μIso_hom]
  exact (Functor.LaxMonoidal.left_unitality F X).symm

@[reassoc]
theorem rightUnitor_comm (X : C) :
    MD.whiskerLeft (F.obj X) S.εIso.hom ≫
        (S.μIso X MC.tensorUnit).hom ≫ F.map (MC.rightUnitor X).hom =
      (MD.rightUnitor (F.obj X)).hom := by
  let _ := MC.toMonoidalCategory; let _ := MD.toMonoidalCategory; let _ := S.toMonoidal
  simp only [SymmMonoidal.tensorUnit, SymmMonoidal.whiskerLeft,
    SymmMonoidal.rightUnitor, εIso, μIso, Functor.Monoidal.εIso_hom, Functor.Monoidal.μIso_hom]
  exact (Functor.LaxMonoidal.right_unitality F X).symm

@[reassoc]
theorem fourInterchange_comm (W X Y Z : C) :
    MD.tensorHom (S.μIso W X).hom (S.μIso Y Z).hom ≫
        (S.μIso (MC.tensorObj W X) (MC.tensorObj Y Z)).hom ≫
        F.map (MC.fourInterchange W X Y Z).hom =
      (MD.fourInterchange (F.obj W) (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        MD.tensorHom (S.μIso W Y).hom (S.μIso X Z).hom ≫
        (S.μIso (MC.tensorObj W Y) (MC.tensorObj X Z)).hom := by
  have hmid :
      MD.whiskerLeft (F.obj X) (S.μIso Y Z).hom ≫ (S.μIso X (MC.tensorObj Y Z)).hom ≫
          F.map ((MC.associator X Y Z).inv ≫
            MC.whiskerRight (MC.braiding X Y).hom Z ≫ (MC.associator Y X Z).hom) =
        ((MD.associator (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
          MD.whiskerRight (MD.braiding (F.obj X) (F.obj Y)).hom (F.obj Z) ≫
          (MD.associator (F.obj Y) (F.obj X) (F.obj Z)).hom) ≫
        MD.whiskerLeft (F.obj Y) (S.μIso X Z).hom ≫ (S.μIso Y (MC.tensorObj X Z)).hom := by
    simp only [Functor.map_comp, assoc]
    rw [S.associator_inv_comm_assoc X Y Z,
      ← S.whiskerRight_comm_assoc (MC.braiding X Y).hom Z,
      ← MD.comp_whiskerRight_hom_assoc, S.braiding_comm X Y, MD.comp_whiskerRight_hom_assoc,
      S.associator_comm Y X Z]
  rw [MC.fourInterchange_hom_eq, MD.fourInterchange_hom_eq, Functor.map_comp, Functor.map_comp,
    MD.tensorHom_def_right (S.μIso W X).hom (S.μIso Y Z).hom]
  simp only [assoc]
  rw [S.associator_comm_assoc W X (MC.tensorObj Y Z),
    MD.whiskerLeft_eq_tensorHom (MD.tensorObj (F.obj W) (F.obj X)) (S.μIso Y Z).hom,
    ← MD.tensorHom_id (F.obj W) (F.obj X),
    MD.associator_naturality_hom_assoc (𝟙 (F.obj W)) (𝟙 (F.obj X)) (S.μIso Y Z).hom,
    ← MD.whiskerLeft_eq_tensorHom, ← MD.whiskerLeft_eq_tensorHom,
    ← S.whiskerLeft_comm_assoc W _, ← MD.whiskerLeft_comp_hom_assoc,
    ← MD.whiskerLeft_comp_hom_assoc, assoc, hmid]
  simp only [MD.whiskerLeft_comp_hom, assoc]
  rw [S.associator_inv_comm W Y (MC.tensorObj X Z),
    MD.whiskerLeft_eq_tensorHom (F.obj Y) (S.μIso X Z).hom,
    MD.whiskerLeft_eq_tensorHom (F.obj W) (MD.tensorHom (𝟙 (F.obj Y)) (S.μIso X Z).hom),
    MD.associator_inv_naturality_hom_assoc (𝟙 (F.obj W)) (𝟙 (F.obj Y)) (S.μIso X Z).hom,
    MD.tensorHom_id, ← MD.whiskerLeft_eq_tensorHom,
    ← MD.tensorHom_def_right_assoc (S.μIso W Y).hom (S.μIso X Z).hom]

@[simp]
theorem id_εIso_hom (MC : SymmMonoidal C) : (id MC).εIso.hom = 𝟙 MC.tensorUnit := by
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory; rfl

@[simp]
theorem id_μIso_hom (MC : SymmMonoidal C) (X Y : C) :
    ((id MC).μIso X Y).hom = 𝟙 (MC.tensorObj X Y) := by
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory; rfl

theorem comp_εIso_hom {G : D ⥤ E} (S₁ : StrongSymmMonoidal MC MD F)
    (S₂ : StrongSymmMonoidal MD ME G) :
    (S₁.comp S₂).εIso.hom = S₂.εIso.hom ≫ G.map S₁.εIso.hom := by
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory
  let _ := MD.toMonoidalCategory; let _ := MD.toSymmetricCategory
  let _ := ME.toMonoidalCategory; let _ := ME.toSymmetricCategory
  let _ := S₁.toBraided; let _ := S₂.toBraided
  rfl

theorem comp_μIso_hom {G : D ⥤ E} (S₁ : StrongSymmMonoidal MC MD F)
    (S₂ : StrongSymmMonoidal MD ME G) (X Y : C) :
    ((S₁.comp S₂).μIso X Y).hom = (S₂.μIso (F.obj X) (F.obj Y)).hom ≫ G.map (S₁.μIso X Y).hom := by
  let _ := MC.toMonoidalCategory; let _ := MC.toSymmetricCategory
  let _ := MD.toMonoidalCategory; let _ := MD.toSymmetricCategory
  let _ := ME.toMonoidalCategory; let _ := ME.toSymmetricCategory
  let _ := S₁.toBraided; let _ := S₂.toBraided
  rfl

end Basic

end StrongSymmMonoidal

namespace SymmMonoidal

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- Upgrade `e.inverse : D ⥤ C` to `StrongSymmMonoidal (M.transport e) M e.inverse`. -/
noncomputable def transportInverse (M : SymmMonoidal C) (e : C ≌ D) :
    StrongSymmMonoidal (M.transport e) M e.inverse :=
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  ⟨(inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)⟩

/-- Upgrade `e.functor : C ⥤ D` to `StrongSymmMonoidal M (M.transport e) e.functor`. -/
noncomputable def transportFunctor (M : SymmMonoidal C) (e : C ≌ D) :
    StrongSymmMonoidal M (M.transport e) e.functor :=
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  ⟨(inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)⟩

theorem transportUnit_ε (M : SymmMonoidal C) (e : C ≌ D) :
    (StrongSymmMonoidal.id M).εIso.hom ≫ e.unitIso.hom.app M.tensorUnit =
      ((M.transportFunctor e).comp (M.transportInverse e)).εIso.hom := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact @NatTrans.IsMonoidal.unit _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).unit _ _
    (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported e).unit)

theorem transportUnit_μ (M : SymmMonoidal C) (e : C ≌ D) (X Y : C) :
    M.tensorHom (e.unitIso.hom.app X) (e.unitIso.hom.app Y) ≫
        (((M.transportFunctor e).comp (M.transportInverse e)).μIso X Y).hom =
      ((StrongSymmMonoidal.id M).μIso X Y).hom ≫ e.unitIso.hom.app (M.tensorObj X Y) := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact (@NatTrans.IsMonoidal.tensor _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).unit _ _
    (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported e).unit) X Y).symm

theorem transportCounit_ε (M : SymmMonoidal C) (e : C ≌ D) :
    ((M.transportInverse e).comp (M.transportFunctor e)).εIso.hom ≫
        e.counitIso.hom.app (M.transport e).tensorUnit =
      (StrongSymmMonoidal.id (M.transport e)).εIso.hom := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact @NatTrans.IsMonoidal.unit _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).counit _ _
    (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported e).counit)

theorem transportCounit_μ (M : SymmMonoidal C) (e : C ≌ D) (X Y : D) :
    (M.transport e).tensorHom (e.counitIso.hom.app X) (e.counitIso.hom.app Y) ≫
        ((StrongSymmMonoidal.id (M.transport e)).μIso X Y).hom =
      (((M.transportInverse e).comp (M.transportFunctor e)).μIso X Y).hom ≫
        e.counitIso.hom.app ((M.transport e).tensorObj X Y) := by
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  exact (@NatTrans.IsMonoidal.tensor _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).counit _ _
    (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported e).counit) X Y).symm

/-- Unit-coherence equation linking `M.transportInverse e` and `M.transportFunctor e` to
`e.unitIso`. -/
theorem transportInverse_eq (M : SymmMonoidal C) (e : C ≌ D) :
    (M.transportInverse e).εIso.hom ≫ e.inverse.map (M.transportFunctor e).εIso.hom =
      e.unitIso.hom.app M.tensorUnit := by
  have h := M.transportUnit_ε e
  rw [StrongSymmMonoidal.id_εIso_hom, id_comp, StrongSymmMonoidal.comp_εIso_hom] at h
  exact h.symm

/-- Counit-coherence equation linking `M.transportFunctor e` and `M.transportInverse e` to
`e.counitIso.inv`. -/
theorem transportFunctor_eq (M : SymmMonoidal C) (e : C ≌ D) :
    (M.transportFunctor e).εIso.hom ≫ e.functor.map (M.transportInverse e).εIso.hom =
      e.counitIso.inv.app (M.transport e).tensorUnit := by
  have h := M.transportCounit_ε e
  rw [StrongSymmMonoidal.id_εIso_hom, StrongSymmMonoidal.comp_εIso_hom] at h
  have h' := congrArg (· ≫ e.counitIso.inv.app (M.transport e).tensorUnit) h
  rw [assoc, ← NatTrans.comp_app, e.counitIso.hom_inv_id, NatTrans.id_app, comp_id, id_comp] at h'
  exact h'

end SymmMonoidal

/-- A *strong symmetric bimonoidal functor* `F : C → D` between tight symmetric bimonoidal
categories (Johnson–Yau 2024, Definition 3.1.5) consists of an underlying functor `toFunctor`
together with additive and multiplicative strong symmetric monoidal structures compatible with
left zero absorption and left distributivity. -/
structure StrongSymmBimonoidalFunctor (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D]
    [SymmBimonoidalCategory C] [SymmBimonoidalCategory D] where
  /-- Underlying functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- Strong symmetric monoidal structure for `(⊕, 0)`. -/
  addMonoidal : StrongSymmMonoidal (SymmBimonoidalCategory.add (C := C))
    (SymmBimonoidalCategory.add (C := D)) toFunctor
  /-- Strong symmetric monoidal structure for `(⊗, 1)`. -/
  mulMonoidal : StrongSymmMonoidal (SymmBimonoidalCategory.mul (C := C))
    (SymmBimonoidalCategory.mul (C := D)) toFunctor
  /-- Compatibility with left zero absorption `0 ⊗ X ≅ 0`. -/
  map_leftZeroMul : ∀ (X : C),
    (SymmBimonoidalCategory.mul (C := D)).whiskerRight addMonoidal.εIso.hom (toFunctor.obj X) ≫
        (mulMonoidal.μIso (SymmBimonoidalCategory.zeroObj C) X).hom ≫
        toFunctor.map (SymmBimonoidalCategory.leftZeroMul X).hom =
      (SymmBimonoidalCategory.leftZeroMul (toFunctor.obj X)).hom ≫ addMonoidal.εIso.hom := by
    cat_disch
  /-- Compatibility with left distributivity `X ⊗ (Y ⊕ Z) ≅ (X ⊗ Y) ⊕ (X ⊗ Z)`. -/
  map_leftDistrib : ∀ (X Y Z : C),
    (SymmBimonoidalCategory.mul (C := D)).whiskerLeft (toFunctor.obj X)
          (addMonoidal.μIso Y Z).hom ≫
        (mulMonoidal.μIso X (SymmBimonoidalCategory.addObj Y Z)).hom ≫
        toFunctor.map (SymmBimonoidalCategory.leftDistrib X Y Z).hom =
      (SymmBimonoidalCategory.leftDistrib (toFunctor.obj X) (toFunctor.obj Y)
          (toFunctor.obj Z)).hom ≫
        (SymmBimonoidalCategory.add (C := D)).tensorHom
          (mulMonoidal.μIso X Y).hom (mulMonoidal.μIso X Z).hom ≫
        (addMonoidal.μIso (SymmBimonoidalCategory.mulObj X Y)
          (SymmBimonoidalCategory.mulObj X Z)).hom := by cat_disch

namespace StrongSymmBimonoidalFunctor

/-- Identity strong symmetric bimonoidal functor on `C`. -/
@[expose]
def id (C : Type u₁) [Category.{v₁} C] [SymmBimonoidalCategory C] :
    StrongSymmBimonoidalFunctor C C where
  toFunctor := 𝟭 C
  addMonoidal := StrongSymmMonoidal.id _
  mulMonoidal := StrongSymmMonoidal.id _
  map_leftZeroMul X := by
    change (SymmBimonoidalCategory.mul (C := C)).whiskerRight (𝟙 _) X ≫ 𝟙 _ ≫
        (SymmBimonoidalCategory.leftZeroMul X).hom =
      (SymmBimonoidalCategory.leftZeroMul X).hom ≫ 𝟙 _
    rw [SymmMonoidal.whiskerRight_eq_tensorHom, SymmMonoidal.tensorHom_id,
      id_comp, id_comp, comp_id]
  map_leftDistrib X Y Z := by
    change (SymmBimonoidalCategory.mul (C := C)).whiskerLeft X (𝟙 _) ≫ 𝟙 _ ≫
        (SymmBimonoidalCategory.leftDistrib X Y Z).hom =
      (SymmBimonoidalCategory.leftDistrib X Y Z).hom ≫
        (SymmBimonoidalCategory.add (C := C)).tensorHom (𝟙 _) (𝟙 _) ≫ 𝟙 _
    rw [SymmMonoidal.whiskerLeft_eq_tensorHom, SymmMonoidal.tensorHom_id,
      SymmMonoidal.tensorHom_id, id_comp, id_comp, comp_id, comp_id]

section Operations

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [SymmBimonoidalCategory C] [SymmBimonoidalCategory D] [SymmBimonoidalCategory E]

/-- Derived compatibility of a strong symmetric bimonoidal functor with right zero absorption
`X ⊗ 0 ≅ 0`. -/
theorem map_rightZeroMul (F : StrongSymmBimonoidalFunctor C D) (X : C) :
    (SymmBimonoidalCategory.mul (C := D)).whiskerLeft (F.toFunctor.obj X) F.addMonoidal.εIso.hom ≫
        (F.mulMonoidal.μIso X (SymmBimonoidalCategory.zeroObj C)).hom ≫
        F.toFunctor.map (SymmBimonoidalCategory.rightZeroMul X).hom =
      (SymmBimonoidalCategory.rightZeroMul (F.toFunctor.obj X)).hom ≫ F.addMonoidal.εIso.hom := by
  have hbraid :
      (SymmBimonoidalCategory.mul (C := D)).whiskerLeft (F.toFunctor.obj X)
          F.addMonoidal.εIso.hom ≫
        ((SymmBimonoidalCategory.mul (C := D)).braiding (F.toFunctor.obj X)
          (F.toFunctor.obj (SymmBimonoidalCategory.zeroObj C))).hom =
      ((SymmBimonoidalCategory.mul (C := D)).braiding (F.toFunctor.obj X)
          (SymmBimonoidalCategory.zeroObj D)).hom ≫
        (SymmBimonoidalCategory.mul (C := D)).whiskerRight F.addMonoidal.εIso.hom
          (F.toFunctor.obj X) := by
    let _ := (SymmBimonoidalCategory.mul (C := D)).toMonoidalCategory
    let _ := (SymmBimonoidalCategory.mul (C := D)).toSymmetricCategory
    exact BraidedCategory.braiding_naturality_right (F.toFunctor.obj X) F.addMonoidal.εIso.hom
  rw [← SymmBimonoidalCategory.braiding_leftZeroMul X, F.toFunctor.map_comp,
    reassoc_of% (F.mulMonoidal.braiding_comm X (SymmBimonoidalCategory.zeroObj C)),
    reassoc_of% hbraid, F.map_leftZeroMul X, ← assoc,
    SymmBimonoidalCategory.braiding_leftZeroMul (F.toFunctor.obj X)]

/-- Derived compatibility of a strong symmetric bimonoidal functor with right distributivity
`(X ⊕ Y) ⊗ Z ≅ (X ⊗ Z) ⊕ (Y ⊗ Z)`. -/
theorem map_rightDistrib (F : StrongSymmBimonoidalFunctor C D) (X Y Z : C) :
    (SymmBimonoidalCategory.mul (C := D)).whiskerRight (F.addMonoidal.μIso X Y).hom
          (F.toFunctor.obj Z) ≫
        (F.mulMonoidal.μIso (SymmBimonoidalCategory.addObj X Y) Z).hom ≫
        F.toFunctor.map (SymmBimonoidalCategory.rightDistrib X Y Z).hom =
      (SymmBimonoidalCategory.rightDistrib (F.toFunctor.obj X) (F.toFunctor.obj Y)
          (F.toFunctor.obj Z)).hom ≫
        (SymmBimonoidalCategory.add (C := D)).tensorHom
          (F.mulMonoidal.μIso X Z).hom (F.mulMonoidal.μIso Y Z).hom ≫
        (F.addMonoidal.μIso (SymmBimonoidalCategory.mulObj X Z)
          (SymmBimonoidalCategory.mulObj Y Z)).hom := by
  have hRC : (SymmBimonoidalCategory.rightDistrib X Y Z).hom =
      ((SymmBimonoidalCategory.mul (C := C)).braiding
          ((SymmBimonoidalCategory.add (C := C)).tensorObj X Y) Z).hom ≫
        (SymmBimonoidalCategory.leftDistrib Z X Y).hom ≫
        (SymmBimonoidalCategory.add (C := C)).tensorHom
          ((SymmBimonoidalCategory.mul (C := C)).braiding Z X).hom
          ((SymmBimonoidalCategory.mul (C := C)).braiding Z Y).hom := by
    rw [← assoc, ← SymmBimonoidalCategory.rightDistrib_braiding X Y Z, assoc,
      ← (SymmBimonoidalCategory.add (C := C)).tensorHom_comp,
      (SymmBimonoidalCategory.mul (C := C)).braiding_braiding,
      (SymmBimonoidalCategory.mul (C := C)).braiding_braiding,
      (SymmBimonoidalCategory.add (C := C)).tensorHom_id, comp_id]
  have hRD : (SymmBimonoidalCategory.rightDistrib (F.toFunctor.obj X) (F.toFunctor.obj Y)
        (F.toFunctor.obj Z)).hom =
      ((SymmBimonoidalCategory.mul (C := D)).braiding
          ((SymmBimonoidalCategory.add (C := D)).tensorObj (F.toFunctor.obj X) (F.toFunctor.obj Y))
          (F.toFunctor.obj Z)).hom ≫
        (SymmBimonoidalCategory.leftDistrib (F.toFunctor.obj Z) (F.toFunctor.obj X)
          (F.toFunctor.obj Y)).hom ≫
        (SymmBimonoidalCategory.add (C := D)).tensorHom
          ((SymmBimonoidalCategory.mul (C := D)).braiding (F.toFunctor.obj Z)
            (F.toFunctor.obj X)).hom
          ((SymmBimonoidalCategory.mul (C := D)).braiding (F.toFunctor.obj Z)
            (F.toFunctor.obj Y)).hom := by
    rw [← assoc, ← SymmBimonoidalCategory.rightDistrib_braiding, assoc,
      ← (SymmBimonoidalCategory.add (C := D)).tensorHom_comp,
      (SymmBimonoidalCategory.mul (C := D)).braiding_braiding,
      (SymmBimonoidalCategory.mul (C := D)).braiding_braiding,
      (SymmBimonoidalCategory.add (C := D)).tensorHom_id, comp_id]
  have hbnat :
      (SymmBimonoidalCategory.mul (C := D)).whiskerRight (F.addMonoidal.μIso X Y).hom
          (F.toFunctor.obj Z) ≫
        ((SymmBimonoidalCategory.mul (C := D)).braiding
          (F.toFunctor.obj ((SymmBimonoidalCategory.add (C := C)).tensorObj X Y))
          (F.toFunctor.obj Z)).hom =
      ((SymmBimonoidalCategory.mul (C := D)).braiding
          ((SymmBimonoidalCategory.add (C := D)).tensorObj (F.toFunctor.obj X) (F.toFunctor.obj Y))
          (F.toFunctor.obj Z)).hom ≫
        (SymmBimonoidalCategory.mul (C := D)).whiskerLeft (F.toFunctor.obj Z)
          (F.addMonoidal.μIso X Y).hom := by
    let _ := (SymmBimonoidalCategory.mul (C := D)).toMonoidalCategory
    let _ := (SymmBimonoidalCategory.mul (C := D)).toSymmetricCategory
    exact BraidedCategory.braiding_naturality_left (F.addMonoidal.μIso X Y).hom (F.toFunctor.obj Z)
  rw [hRC, hRD, F.toFunctor.map_comp, F.toFunctor.map_comp,
    reassoc_of% (F.mulMonoidal.braiding_comm
      ((SymmBimonoidalCategory.add (C := C)).tensorObj X Y) Z),
    reassoc_of% hbnat, assoc, reassoc_of% (F.map_leftDistrib Z X Y),
    ← F.addMonoidal.naturality]
  slice_lhs 3 4 =>
    rw [← (SymmBimonoidalCategory.add (C := D)).tensorHom_comp,
      F.mulMonoidal.braiding_comm, F.mulMonoidal.braiding_comm,
      (SymmBimonoidalCategory.add (C := D)).tensorHom_comp]
  simp only [assoc]

/-- Composition `F.comp G` of strong symmetric bimonoidal functors `F : C → D` and `G : D → E`. -/
@[expose]
def comp (F : StrongSymmBimonoidalFunctor C D) (G : StrongSymmBimonoidalFunctor D E) :
    StrongSymmBimonoidalFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  addMonoidal := F.addMonoidal.comp G.addMonoidal
  mulMonoidal := F.mulMonoidal.comp G.mulMonoidal
  map_leftZeroMul X := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hw :
        (SymmBimonoidalCategory.mul (C := E)).whiskerRight
          (F.addMonoidal.comp G.addMonoidal).εIso.hom
          (G.toFunctor.obj (F.toFunctor.obj X)) =
        (SymmBimonoidalCategory.mul (C := E)).whiskerRight G.addMonoidal.εIso.hom
          (G.toFunctor.obj (F.toFunctor.obj X)) ≫
        (SymmBimonoidalCategory.mul (C := E)).whiskerRight (G.toFunctor.map F.addMonoidal.εIso.hom)
          (G.toFunctor.obj (F.toFunctor.obj X)) := by
      rw [StrongSymmMonoidal.comp_εIso_hom]
      exact (SymmBimonoidalCategory.mul (C := E)).comp_whiskerRight_hom _ _ _
    have hnat :
        (SymmBimonoidalCategory.mul (C := E)).whiskerRight (G.toFunctor.map F.addMonoidal.εIso.hom)
            (G.toFunctor.obj (F.toFunctor.obj X)) ≫
          (G.mulMonoidal.μIso (F.toFunctor.obj (SymmBimonoidalCategory.zeroObj C))
            (F.toFunctor.obj X)).hom =
        (G.mulMonoidal.μIso (SymmBimonoidalCategory.zeroObj D) (F.toFunctor.obj X)).hom ≫
          G.toFunctor.map ((SymmBimonoidalCategory.mul (C := D)).whiskerRight
            F.addMonoidal.εIso.hom (F.toFunctor.obj X)) := by
      simpa [SymmMonoidal.whiskerRight_eq_tensorHom] using
        G.mulMonoidal.naturality F.addMonoidal.εIso.hom (𝟙 (F.toFunctor.obj X))
    rw [hw, StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_εIso_hom]
    simp only [assoc]
    rw [reassoc_of% hnat, ← G.toFunctor.map_comp_assoc, ← G.toFunctor.map_comp]
    simp only [assoc]
    rw [F.map_leftZeroMul X, G.toFunctor.map_comp,
      reassoc_of% (G.map_leftZeroMul (F.toFunctor.obj X))]
  map_leftDistrib X Y Z := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hw :
        (SymmBimonoidalCategory.mul (C := E)).whiskerLeft (G.toFunctor.obj (F.toFunctor.obj X))
            ((F.addMonoidal.comp G.addMonoidal).μIso Y Z).hom =
          (SymmBimonoidalCategory.mul (C := E)).whiskerLeft (G.toFunctor.obj (F.toFunctor.obj X))
            (G.addMonoidal.μIso (F.toFunctor.obj Y) (F.toFunctor.obj Z)).hom ≫
          (SymmBimonoidalCategory.mul (C := E)).whiskerLeft (G.toFunctor.obj (F.toFunctor.obj X))
            (G.toFunctor.map (F.addMonoidal.μIso Y Z).hom) := by
      rw [StrongSymmMonoidal.comp_μIso_hom]
      exact (SymmBimonoidalCategory.mul (C := E)).whiskerLeft_comp_hom _ _ _
    have hnat :
        (SymmBimonoidalCategory.mul (C := E)).whiskerLeft (G.toFunctor.obj (F.toFunctor.obj X))
            (G.toFunctor.map (F.addMonoidal.μIso Y Z).hom) ≫
          (G.mulMonoidal.μIso (F.toFunctor.obj X)
            (F.toFunctor.obj (SymmBimonoidalCategory.addObj Y Z))).hom =
        (G.mulMonoidal.μIso (F.toFunctor.obj X)
            ((SymmBimonoidalCategory.add (C := D)).tensorObj (F.toFunctor.obj Y)
              (F.toFunctor.obj Z))).hom ≫
          G.toFunctor.map ((SymmBimonoidalCategory.mul (C := D)).whiskerLeft
            (F.toFunctor.obj X) (F.addMonoidal.μIso Y Z).hom) := by
      simpa [SymmMonoidal.whiskerLeft_eq_tensorHom] using
        G.mulMonoidal.naturality (𝟙 (F.toFunctor.obj X)) (F.addMonoidal.μIso Y Z).hom
    rw [hw, StrongSymmMonoidal.comp_μIso_hom,
      StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      StrongSymmMonoidal.comp_μIso_hom]
    simp only [assoc]
    rw [reassoc_of% hnat, ← G.toFunctor.map_comp_assoc, ← G.toFunctor.map_comp]
    simp only [assoc]
    rw [F.map_leftDistrib X Y Z, G.toFunctor.map_comp, G.toFunctor.map_comp,
      reassoc_of% (G.map_leftDistrib (F.toFunctor.obj X) (F.toFunctor.obj Y) (F.toFunctor.obj Z)),
      (SymmBimonoidalCategory.add (C := E)).tensorHom_comp, assoc,
      reassoc_of% (G.addMonoidal.naturality (F.mulMonoidal.μIso X Y).hom
        (F.mulMonoidal.μIso X Z).hom)]

@[simp]
theorem toFunctor_id : (id C).toFunctor = 𝟭 C :=
  rfl

@[simp]
theorem toFunctor_comp (F : StrongSymmBimonoidalFunctor C D)
    (G : StrongSymmBimonoidalFunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor :=
  rfl

end Operations

end StrongSymmBimonoidalFunctor

/-- A *symmetric bimonoidal natural isomorphism* between strong symmetric bimonoidal functors
`F, G : C → D` is a natural isomorphism `iso : F.toFunctor ≅ G.toFunctor` commuting with both the
additive and multiplicative monoidal structural isomorphisms. -/
structure SymmBimonoidalNatIso {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D]
    [SymmBimonoidalCategory C] [SymmBimonoidalCategory D]
    (F G : StrongSymmBimonoidalFunctor C D) where
  /-- Underlying natural isomorphism `F.toFunctor ≅ G.toFunctor`. -/
  iso : F.toFunctor ≅ G.toFunctor
  /-- Compatibility with additive units. -/
  add_unit : F.addMonoidal.εIso.hom ≫ iso.hom.app (SymmBimonoidalCategory.zeroObj C) =
    G.addMonoidal.εIso.hom := by cat_disch
  /-- Compatibility with additive tensorators. -/
  add_tensor : ∀ X Y : C,
    (SymmBimonoidalCategory.add (C := D)).tensorHom (iso.hom.app X) (iso.hom.app Y) ≫
        (G.addMonoidal.μIso X Y).hom =
      (F.addMonoidal.μIso X Y).hom ≫ iso.hom.app (SymmBimonoidalCategory.addObj X Y) := by
    cat_disch
  /-- Compatibility with multiplicative units. -/
  mul_unit : F.mulMonoidal.εIso.hom ≫ iso.hom.app (SymmBimonoidalCategory.oneObj C) =
    G.mulMonoidal.εIso.hom := by cat_disch
  /-- Compatibility with multiplicative tensorators. -/
  mul_tensor : ∀ X Y : C,
    (SymmBimonoidalCategory.mul (C := D)).tensorHom (iso.hom.app X) (iso.hom.app Y) ≫
        (G.mulMonoidal.μIso X Y).hom =
      (F.mulMonoidal.μIso X Y).hom ≫ iso.hom.app (SymmBimonoidalCategory.mulObj X Y) := by
    cat_disch

namespace SymmBimonoidalNatIso

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [SymmBimonoidalCategory C] [SymmBimonoidalCategory D]

@[ext]
theorem ext {F G : StrongSymmBimonoidalFunctor C D} {η₁ η₂ : SymmBimonoidalNatIso F G}
    (h : ∀ X : C, η₁.iso.hom.app X = η₂.iso.hom.app X) : η₁ = η₂ := by
  cases η₁; cases η₂; congr 1; ext X; exact h X

/-- Reflexive symmetric bimonoidal natural isomorphism `F ≅ F`. -/
@[expose]
def refl (F : StrongSymmBimonoidalFunctor C D) : SymmBimonoidalNatIso F F where
  iso := Iso.refl F.toFunctor
  add_unit := comp_id _
  add_tensor X Y := by
    change (SymmBimonoidalCategory.add (C := D)).tensorHom (𝟙 _) (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id]
  mul_unit := comp_id _
  mul_tensor X Y := by
    change (SymmBimonoidalCategory.mul (C := D)).tensorHom (𝟙 _) (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id]

/-- Symmetric inverse of a `SymmBimonoidalNatIso`. -/
@[expose]
def symm {F G : StrongSymmBimonoidalFunctor C D} (η : SymmBimonoidalNatIso F G) :
    SymmBimonoidalNatIso G F where
  iso := η.iso.symm
  add_unit := by rw [Iso.symm_hom, ← η.add_unit, assoc, ← NatTrans.comp_app, η.iso.hom_inv_id,
    NatTrans.id_app, comp_id]
  add_tensor X Y := by
    rw [Iso.symm_hom]
    have h := congrArg (fun k => (SymmBimonoidalCategory.add (C := D)).tensorHom
      (η.iso.inv.app X) (η.iso.inv.app Y) ≫
      k ≫ η.iso.inv.app (SymmBimonoidalCategory.addObj X Y)) (η.add_tensor X Y)
    simp only [← assoc] at h
    rw [← (SymmBimonoidalCategory.add (C := D)).tensorHom_comp,
      ← NatTrans.comp_app, ← NatTrans.comp_app, η.iso.inv_hom_id, NatTrans.id_app,
      NatTrans.id_app, (SymmBimonoidalCategory.add (C := D)).tensorHom_id, id_comp] at h
    simp only [assoc, ← NatTrans.comp_app, η.iso.hom_inv_id, NatTrans.id_app, comp_id] at h
    exact h.symm
  mul_unit := by rw [Iso.symm_hom, ← η.mul_unit, assoc, ← NatTrans.comp_app, η.iso.hom_inv_id,
    NatTrans.id_app, comp_id]
  mul_tensor X Y := by
    rw [Iso.symm_hom]
    have h := congrArg (fun k => (SymmBimonoidalCategory.mul (C := D)).tensorHom
      (η.iso.inv.app X) (η.iso.inv.app Y) ≫
      k ≫ η.iso.inv.app (SymmBimonoidalCategory.mulObj X Y)) (η.mul_tensor X Y)
    simp only [← assoc] at h
    rw [← (SymmBimonoidalCategory.mul (C := D)).tensorHom_comp,
      ← NatTrans.comp_app, ← NatTrans.comp_app, η.iso.inv_hom_id, NatTrans.id_app,
      NatTrans.id_app, (SymmBimonoidalCategory.mul (C := D)).tensorHom_id, id_comp] at h
    simp only [assoc, ← NatTrans.comp_app, η.iso.hom_inv_id, NatTrans.id_app, comp_id] at h
    exact h.symm

/-- Transitive composition of `SymmBimonoidalNatIso`s. -/
@[expose]
def trans {F G H : StrongSymmBimonoidalFunctor C D} (η₁ : SymmBimonoidalNatIso F G)
    (η₂ : SymmBimonoidalNatIso G H) : SymmBimonoidalNatIso F H where
  iso := η₁.iso ≪≫ η₂.iso
  add_unit := by rw [Iso.trans_hom, NatTrans.comp_app, ← assoc, η₁.add_unit, η₂.add_unit]
  add_tensor X Y := by
    rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      (SymmBimonoidalCategory.add (C := D)).tensorHom_comp, assoc, η₂.add_tensor,
      ← assoc, η₁.add_tensor, assoc]
  mul_unit := by rw [Iso.trans_hom, NatTrans.comp_app, ← assoc, η₁.mul_unit, η₂.mul_unit]
  mul_tensor X Y := by
    rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      (SymmBimonoidalCategory.mul (C := D)).tensorHom_comp, assoc, η₂.mul_tensor,
      ← assoc, η₁.mul_tensor, assoc]

end SymmBimonoidalNatIso

end CategoryTheory

end PaperLib
