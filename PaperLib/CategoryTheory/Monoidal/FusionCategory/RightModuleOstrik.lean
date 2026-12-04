/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra

import Mathlib.Tactic
import PaperLib.Algebra.Module.ExactModuleCategories.InternalHom

/-!
# Right Module Objects over Separable Algebras and Ostrik's Realization

This module develops right module objects over internal monoid (algebra) objects in a monoidal
category `C`, the categorical Maschke splitting for right modules over a separable algebra, and
Ostrik's realization of left `C`-module categories as categories of right modules over internal
endomorphism algebras, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.RightModuleOstrik.RightModObj`: right `A`-module objects in `C`.
* `PaperLib.CategoryTheory.RightModuleOstrik.RightModObj.forget`,
  `PaperLib.CategoryTheory.RightModuleOstrik.RightModObj.free`,
  `PaperLib.CategoryTheory.RightModuleOstrik.RightModObj.freeForgetAdj`: the free-forgetful
  adjunction between `C` and `RightModObj C A`.
* `PaperLib.CategoryTheory.RightModuleOstrik.rightModSection`: Maschke retraction from a right
  `A`-module into its free module induced by a `PaperLib.CategoryTheory.SeparableSplitting`.
* `PaperLib.CategoryTheory.RightModuleOstrik.RightModObj.leftActFunctor`: canonical left
  `C`-action on `RightModObj C A`.
* `PaperLib.CategoryTheory.RightModuleOstrik.InternalEndObj`,
  `PaperLib.CategoryTheory.RightModuleOstrik.ostrikComparisonFunctor`,
  `PaperLib.CategoryTheory.RightModuleOstrik.ostrikFreeIso`: the internal endomorphism monoid
  object `End(X)` and Ostrik's comparison functor `M ⥤ RightModObj C (InternalEndObj adj)`.

## Main results

* `PaperLib.CategoryTheory.RightModuleOstrik.rightModSection_comp_counit`: every right module over
  a separable algebra is a retract of its free module.
* `PaperLib.CategoryTheory.RightModuleOstrik.ostrikComparison_bijective_on_action`,
  `PaperLib.CategoryTheory.RightModuleOstrik.ostrikComparison_faithful_of_generator`,
  `PaperLib.CategoryTheory.RightModuleOstrik.ostrikComparison_full_of_generator`,
  `PaperLib.CategoryTheory.RightModuleOstrik.ostrikComparison_essSurj_of_separable`: fullness,
  faithfulness, and essential surjectivity of Ostrik's comparison functor.
* `PaperLib.CategoryTheory.RightModuleOstrik.ostrikEquivalence`: Ostrik's equivalence
  `M ≌ RightModObj C (InternalEndObj adj)` when `C` is right rigid, `X` generates `M` via
  retracts, `M` splits idempotents, and `InternalEndObj adj` is separable.

## References

* [V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transformation Groups
  8 (2003), 177–206][Ost03] (DOI `10.1007/s00031-003-0515-6`).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015][EGNO15] (ISBN `978-1-4704-3441-0`).
* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
-/

public section

namespace PaperLib.CategoryTheory.RightModuleOstrik

universe u v u₁ v₁

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open PaperLib.CategoryTheory (IsSeparableMonObj SeparableSplitting)
open scoped MonObj

section RightModObjects

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A right `A`-module object in a monoidal category `C`. -/
structure RightModObj (A : C) [MonObj A] where
  /-- Underlying object in `C`. -/
  obj : C
  /-- Right action morphism. -/
  act : obj ⊗ A ⟶ obj
  /-- Unitality of the right action. -/
  act_one : (ρ_ obj).inv ≫ (obj ◁ MonObj.one) ≫ act = 𝟙 obj
  /-- Associativity of the right action. -/
  act_assoc : (α_ obj A A).hom ≫ (obj ◁ MonObj.mul) ≫ act = (act ▷ A) ≫ act

end RightModObjects

section RightModCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms of right `A`-module objects in `C`. -/
@[ext]
structure RightModObj.Hom {A : C} [MonObj A] (M N : RightModObj C A) where
  /-- Underlying morphism in `C`. -/
  hom : M.obj ⟶ N.obj
  /-- Compatibility with the right `A`-action. -/
  comm : (hom ▷ A) ≫ N.act = M.act ≫ hom

instance instCategoryRightModObj (A : C) [MonObj A] : Category (RightModObj C A) where
  Hom M N := RightModObj.Hom M N
  id M :=
    { hom := 𝟙 M.obj
      comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by
        rw [comp_whiskerRight, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[ext]
lemma RightModObj.hom_ext {A : C} [MonObj A] {M N : RightModObj C A}
    {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  RightModObj.Hom.ext h

@[simp]
lemma RightModObj.id_hom {A : C} [MonObj A] (M : RightModObj C A) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.obj := rfl

@[simp]
lemma RightModObj.comp_hom {A : C} [MonObj A] {M N P : RightModObj C A}
    (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Unitality for the free right `A`-module `X ⊗ A`. -/
lemma RightModObj.free_act_one {A : C} [MonObj A] (X : C) :
    (ρ_ (X ⊗ A)).inv ≫ ((X ⊗ A) ◁ MonObj.one) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul) =
      𝟙 (X ⊗ A) := by
  rw [← Category.assoc ((X ⊗ A) ◁ MonObj.one), associator_naturality_right,
    rightUnitor_tensor_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, MonObj.mul_one,
    Iso.inv_hom_id, whiskerLeft_id]

/-- Associativity for the free right `A`-module `X ⊗ A`. -/
lemma RightModObj.free_act_assoc {A : C} [MonObj A] (X : C) :
    (α_ (X ⊗ A) A A).hom ≫ ((X ⊗ A) ◁ MonObj.mul) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul) =
      (((α_ X A A).hom ≫ (X ◁ MonObj.mul)) ▷ A) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul) := by
  rw [comp_whiskerRight, Category.assoc ((α_ X A A).hom ▷ A)]
  rw [← Category.assoc ((X ◁ MonObj.mul) ▷ A), associator_naturality_middle]
  rw [← Category.assoc ((X ⊗ A) ◁ MonObj.mul), associator_naturality_right]
  rw [Category.assoc, ← Category.assoc (α_ (X ⊗ A) A A).hom, ← pentagon X A A A]
  simp only [Category.assoc, ← whiskerLeft_comp, MonObj.mul_assoc]

/-- Action equivariance of `f ▷ A` on free right `A`-modules. -/
lemma RightModObj.free_map_comm {A : C} [MonObj A] {X Y : C} (f : X ⟶ Y) :
    ((f ▷ A) ▷ A) ≫ (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) =
      ((α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫ (f ▷ A) := by
  rw [← Category.assoc, associator_naturality_left, Category.assoc, ← whisker_exchange,
    ← Category.assoc]

/-- Naturality of the free-forgetful unit `(ρ_ X).inv ≫ (X ◁ MonObj.one)`. -/
lemma RightModObj.freeForget_unit_nat {A : C} [MonObj A] {X Y : C} (f : X ⟶ Y) :
    f ≫ (ρ_ Y).inv ≫ (Y ◁ MonObj.one) =
      ((ρ_ X).inv ≫ (X ◁ MonObj.one)) ≫ (f ▷ A) := by
  rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← whisker_exchange,
    Category.assoc]

/-- Action equivariance of the free-forgetful counit `M.act`. -/
lemma RightModObj.freeForget_counit_comm {A : C} [MonObj A] (M : RightModObj C A) :
    (M.act ▷ A) ≫ M.act = ((α_ M.obj A A).hom ≫ (M.obj ◁ MonObj.mul)) ≫ M.act := by
  rw [Category.assoc, M.act_assoc]

/-- Left triangle identity for the free-forgetful adjunction on `RightModObj C A`. -/
lemma RightModObj.freeForget_left_triangle {A : C} [MonObj A] (X : C) :
    (((ρ_ X).inv ≫ (X ◁ MonObj.one)) ▷ A) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul) =
      𝟙 (X ⊗ A) := by
  rw [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc ((X ◁ MonObj.one) ▷ A), associator_naturality_middle, Category.assoc]
  rw [← whiskerLeft_comp, MonObj.one_mul, triangle, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight]

end RightModCategory

section RightModAdjunction

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The forgetful functor from right `A`-modules to `C`. -/
@[expose]
def RightModObj.forget (A : C) [MonObj A] : RightModObj C A ⥤ C where
  obj M := M.obj
  map f := f.hom

/-- The free right `A`-module functor `X ↦ X ⊗ A`. -/
@[expose]
def RightModObj.free (A : C) [MonObj A] : C ⥤ RightModObj C A where
  obj X :=
    { obj := X ⊗ A
      act := (α_ X A A).hom ≫ (X ◁ MonObj.mul)
      act_one := RightModObj.free_act_one X
      act_assoc := RightModObj.free_act_assoc X }
  map f :=
    { hom := f ▷ A
      comm := RightModObj.free_map_comm f }
  map_id X := by ext; simp
  map_comp f g := by ext; simp [comp_whiskerRight]

/-- Unit of the free-forgetful adjunction `free C A ⊣ forget C A`. -/
@[expose]
def RightModObj.freeForgetUnit (A : C) [MonObj A] :
    𝟭 C ⟶ RightModObj.free C A ⋙ RightModObj.forget C A where
  app X := (ρ_ X).inv ≫ (X ◁ MonObj.one)
  naturality _ _ f := RightModObj.freeForget_unit_nat (A := A) f

/-- Counit of the free-forgetful adjunction `free C A ⊣ forget C A`. -/
@[expose]
def RightModObj.freeForgetCounit (A : C) [MonObj A] :
    RightModObj.forget C A ⋙ RightModObj.free C A ⟶ 𝟭 (RightModObj C A) where
  app M :=
    { hom := M.act
      comm := RightModObj.freeForget_counit_comm M }
  naturality _ _ f := by
    ext
    exact f.comm

/-- The free-forgetful adjunction between `C` and `RightModObj C A`. -/
@[expose]
def RightModObj.freeForgetAdj (A : C) [MonObj A] :
    RightModObj.free C A ⊣ RightModObj.forget C A :=
  Adjunction.mkOfUnitCounit
    { unit := RightModObj.freeForgetUnit C A
      counit := RightModObj.freeForgetCounit C A
      left_triangle := by
        ext X
        dsimp [RightModObj.freeForgetUnit, RightModObj.freeForgetCounit,
          RightModObj.free, RightModObj.forget]
        rw [Category.id_comp]
        exact RightModObj.freeForget_left_triangle (A := A) X
      right_triangle := by
        ext M
        dsimp [RightModObj.freeForgetUnit, RightModObj.freeForgetCounit,
          RightModObj.free, RightModObj.forget]
        rw [Category.id_comp, Category.assoc, M.act_one] }

end RightModAdjunction

section SeparableAndOstrik

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

@[simp]
lemma RightModObj.forget_obj {A : C} [MonObj A] (M : RightModObj C A) :
    (RightModObj.forget C A).obj M = M.obj := rfl

@[simp]
lemma RightModObj.forget_map {A : C} [MonObj A] {M N : RightModObj C A} (f : M ⟶ N) :
    (RightModObj.forget C A).map f = f.hom := rfl

@[simp]
lemma RightModObj.free_obj_obj {A : C} [MonObj A] (X : C) :
    ((RightModObj.free C A).obj X).obj = X ⊗ A := rfl

@[simp]
lemma RightModObj.free_obj_act {A : C} [MonObj A] (X : C) :
    ((RightModObj.free C A).obj X).act = (α_ X A A).hom ≫ (X ◁ MonObj.mul) := rfl

@[simp]
lemma RightModObj.free_map_hom {A : C} [MonObj A] {X Y : C} (f : X ⟶ Y) :
    ((RightModObj.free C A).map f).hom = f ▷ A := rfl

@[simp]
lemma RightModObj.freeForgetAdj_unit_app {A : C} [MonObj A] (X : C) :
    (RightModObj.freeForgetAdj C A).unit.app X = (ρ_ X).inv ≫ (X ◁ MonObj.one) := rfl

@[simp]
lemma RightModObj.freeForgetAdj_counit_app_hom {A : C} [MonObj A] (M : RightModObj C A) :
    ((RightModObj.freeForgetAdj C A).counit.app M).hom = M.act := rfl

lemma RightModObj.freeForgetAdj_homEquiv_apply {A : C} [MonObj A] (X : C) (M : RightModObj C A)
    (f : (RightModObj.free C A).obj X ⟶ M) :
    (RightModObj.freeForgetAdj C A).homEquiv X M f =
      (ρ_ X).inv ≫ (X ◁ MonObj.one) ≫ f.hom := by
  rw [Adjunction.homEquiv_unit, RightModObj.freeForgetAdj_unit_app, RightModObj.forget_map]
  erw [Category.assoc]
  rfl

/-- Compatibility of `rightModSection` with the right `A`-module actions. -/
lemma rightModSection_comm {A : C} [MonObj A]
    (s : SeparableSplitting A) (M : RightModObj C A) :
    (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
        (α_ M.obj A A).inv ≫ (M.act ▷ A)) ▷ A) ≫
      (α_ M.obj A A).hom ≫ (M.obj ◁ MonObj.mul) =
      M.act ≫ (ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
        (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
  have hlhs :
      (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
          (α_ M.obj A A).inv ≫ (M.act ▷ A)) ▷ A) ≫
        (α_ M.obj A A).hom ≫ (M.obj ◁ MonObj.mul) =
      (M.obj ◁ s.section_) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
    have h1 :
        ((α_ M.obj A A).inv ▷ A) ≫ (α_ (M.obj ⊗ A) A A).hom =
          (α_ M.obj (A ⊗ A) A).hom ≫ (M.obj ◁ (α_ A A A).hom) ≫ (α_ M.obj A (A ⊗ A)).inv := by
      monoidal
    calc
      (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
          (α_ M.obj A A).inv ≫ (M.act ▷ A)) ▷ A) ≫
        (α_ M.obj A A).hom ≫ (M.obj ◁ MonObj.mul)
          = (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one)) ▷ A) ≫
              ((M.obj ◁ s.section_) ▷ A) ≫ ((α_ M.obj A A).inv ▷ A) ≫
              (((M.act ▷ A) ▷ A) ≫ (α_ M.obj A A).hom) ≫ (M.obj ◁ MonObj.mul) := by
            simp only [comp_whiskerRight, Category.assoc]
      _ = (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one)) ▷ A) ≫
              ((M.obj ◁ s.section_) ▷ A) ≫ ((α_ M.obj A A).inv ▷ A) ≫
              (α_ (M.obj ⊗ A) A A).hom ≫ ((M.act ▷ (A ⊗ A)) ≫ (M.obj ◁ MonObj.mul)) := by
            rw [associator_naturality_left, Category.assoc]
      _ = (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one)) ▷ A) ≫
              ((M.obj ◁ s.section_) ▷ A) ≫ (((α_ M.obj A A).inv ▷ A) ≫ (α_ (M.obj ⊗ A) A A).hom) ≫
              ((M.obj ⊗ A) ◁ MonObj.mul) ≫ (M.act ▷ A) := by
            rw [← whisker_exchange]
            simp only [Category.assoc]
      _ = (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one)) ▷ A) ≫
              (((M.obj ◁ s.section_) ▷ A) ≫ (α_ M.obj (A ⊗ A) A).hom) ≫
              (M.obj ◁ (α_ A A A).hom) ≫
              ((α_ M.obj A (A ⊗ A)).inv ≫ ((M.obj ⊗ A) ◁ MonObj.mul)) ≫ (M.act ▷ A) := by
            rw [h1]
            simp only [Category.assoc]
      _ = (((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one)) ▷ A) ≫
              (α_ M.obj A A).hom ≫
              (M.obj ◁ ((s.section_ ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ MonObj.mul))) ≫
              (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [associator_naturality_middle, ← associator_inv_naturality_right]
            simp only [whiskerLeft_comp, Category.assoc]
      _ = ((((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one)) ▷ A) ≫
              (α_ M.obj A A).hom ≫ (M.obj ◁ MonObj.mul)) ≫
              (M.obj ◁ s.section_) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [← s.mul_section_right]
            simp only [whiskerLeft_comp, Category.assoc]
      _ = (M.obj ◁ s.section_) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [RightModObj.freeForget_left_triangle, Category.id_comp]
  have hrhs :
      M.act ≫ (ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
          (α_ M.obj A A).inv ≫ (M.act ▷ A) =
      (M.obj ◁ s.section_) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
    have h2 :
        (ρ_ (M.obj ⊗ A)).inv = (M.obj ◁ (ρ_ A).inv) ≫ (α_ M.obj A (𝟙_ C)).inv := by
      monoidal
    have h3 :
        (α_ M.obj A (A ⊗ A)).inv ≫ (α_ (M.obj ⊗ A) A A).inv ≫ ((α_ M.obj A A).hom ▷ A) =
          (M.obj ◁ (α_ A A A).inv) ≫ (α_ M.obj (A ⊗ A) A).inv := by
      monoidal
    calc
      M.act ≫ (ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
          (α_ M.obj A A).inv ≫ (M.act ▷ A)
          = (ρ_ (M.obj ⊗ A)).inv ≫ ((M.act ▷ 𝟙_ C) ≫ (M.obj ◁ MonObj.one)) ≫
              (M.obj ◁ s.section_) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [← Category.assoc, rightUnitor_inv_naturality]
            simp only [Category.assoc]
      _ = (ρ_ (M.obj ⊗ A)).inv ≫ ((M.obj ⊗ A) ◁ MonObj.one) ≫
              ((M.act ▷ A) ≫ (M.obj ◁ s.section_)) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [← whisker_exchange]
            simp only [Category.assoc]
      _ = (ρ_ (M.obj ⊗ A)).inv ≫ ((M.obj ⊗ A) ◁ MonObj.one) ≫ ((M.obj ⊗ A) ◁ s.section_) ≫
              ((M.act ▷ (A ⊗ A)) ≫ (α_ M.obj A A).inv) ≫ (M.act ▷ A) := by
            rw [← whisker_exchange]
            simp only [Category.assoc]
      _ = (ρ_ (M.obj ⊗ A)).inv ≫ ((M.obj ⊗ A) ◁ MonObj.one) ≫ ((M.obj ⊗ A) ◁ s.section_) ≫
              (α_ (M.obj ⊗ A) A A).inv ≫ (((M.act ▷ A) ≫ M.act) ▷ A) := by
            rw [associator_inv_naturality_left]
            simp only [comp_whiskerRight, Category.assoc]
      _ = (M.obj ◁ (ρ_ A).inv) ≫
              ((α_ M.obj A (𝟙_ C)).inv ≫ ((M.obj ⊗ A) ◁ MonObj.one)) ≫
              ((M.obj ⊗ A) ◁ s.section_) ≫ (α_ (M.obj ⊗ A) A A).inv ≫
              ((α_ M.obj A A).hom ▷ A) ≫ ((M.obj ◁ MonObj.mul) ▷ A) ≫ (M.act ▷ A) := by
            rw [← M.act_assoc, h2]
            simp only [comp_whiskerRight, Category.assoc]
      _ = (M.obj ◁ (ρ_ A).inv) ≫ (M.obj ◁ (A ◁ MonObj.one)) ≫
              ((α_ M.obj A A).inv ≫ ((M.obj ⊗ A) ◁ s.section_)) ≫
              (α_ (M.obj ⊗ A) A A).inv ≫ ((α_ M.obj A A).hom ▷ A) ≫
              ((M.obj ◁ MonObj.mul) ▷ A) ≫ (M.act ▷ A) := by
            rw [← associator_inv_naturality_right]
            simp only [Category.assoc]
      _ = (M.obj ◁ (ρ_ A).inv) ≫ (M.obj ◁ (A ◁ MonObj.one)) ≫ (M.obj ◁ (A ◁ s.section_)) ≫
              ((α_ M.obj A (A ⊗ A)).inv ≫ (α_ (M.obj ⊗ A) A A).inv ≫ ((α_ M.obj A A).hom ▷ A)) ≫
              ((M.obj ◁ MonObj.mul) ▷ A) ≫ (M.act ▷ A) := by
            rw [← associator_inv_naturality_right]
            simp only [Category.assoc]
      _ = (M.obj ◁ (ρ_ A).inv) ≫ (M.obj ◁ (A ◁ MonObj.one)) ≫ (M.obj ◁ (A ◁ s.section_)) ≫
              (M.obj ◁ (α_ A A A).inv) ≫
              ((α_ M.obj (A ⊗ A) A).inv ≫ ((M.obj ◁ MonObj.mul) ▷ A)) ≫ (M.act ▷ A) := by
            rw [h3]
            simp only [Category.assoc]
      _ = (M.obj ◁ ((ρ_ A).inv ≫ (A ◁ MonObj.one) ≫
              ((A ◁ s.section_) ≫ (α_ A A A).inv ≫ (MonObj.mul ▷ A)))) ≫
              (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [← associator_inv_naturality_middle]
            simp only [whiskerLeft_comp, Category.assoc]
      _ = (M.obj ◁ ((ρ_ A).inv ≫ (A ◁ MonObj.one) ≫ MonObj.mul ≫ s.section_)) ≫
              (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [← s.mul_section_left]
      _ = (M.obj ◁ s.section_) ≫ (α_ M.obj A A).inv ≫ (M.act ▷ A) := by
            rw [← Category.assoc ((A ◁ MonObj.one)), MonObj.mul_one]
            simp
  exact hlhs.trans hrhs.symm

/-- Every right module over a separable algebra splits as a retract of its free module
via the separability splitting. -/
@[expose]
def rightModSection {A : C} [MonObj A] (s : SeparableSplitting A)
    (M : RightModObj C A) : M ⟶ (RightModObj.free C A).obj M.obj where
  hom := (ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
    (α_ M.obj A A).inv ≫ (M.act ▷ A)
  comm := rightModSection_comm s M

@[simp]
lemma rightModSection_hom {A : C} [MonObj A] (s : SeparableSplitting A)
    (M : RightModObj C A) :
    (rightModSection s M).hom =
      (ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
        (α_ M.obj A A).inv ≫ (M.act ▷ A) := rfl

/-- The Maschke section `rightModSection` is a right inverse to the free-forgetful counit. -/
lemma rightModSection_comp_counit {A : C} [MonObj A]
    (s : SeparableSplitting A) (M : RightModObj C A) :
    rightModSection s M ≫ (RightModObj.freeForgetAdj C A).counit.app M = 𝟙 M := by
  ext
  change ((ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ s.section_) ≫
    (α_ M.obj A A).inv ≫ (M.act ▷ A)) ≫ M.act = 𝟙 M.obj
  simp only [Category.assoc]
  rw [← M.act_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, s.section_mul, Category.comp_id, M.act_one]

example (X : C) :
    rightModSection (SeparableSplitting.unit (C := C))
        ((RightModObj.free C (𝟙_ C)).obj X) ≫
      (RightModObj.freeForgetAdj C (𝟙_ C)).counit.app
        ((RightModObj.free C (𝟙_ C)).obj X) =
      𝟙 ((RightModObj.free C (𝟙_ C)).obj X) :=
  rightModSection_comp_counit (SeparableSplitting.unit (C := C)) _

/-- Unitality of the left `C`-action on `RightModObj C A`. -/
lemma RightModObj.leftAction_act_one {A : C} [MonObj A] (c : C) (M : RightModObj C A) :
    (ρ_ (c ⊗ M.obj)).inv ≫ ((c ⊗ M.obj) ◁ MonObj.one) ≫ (α_ c M.obj A).hom ≫ (c ◁ M.act) =
      𝟙 (c ⊗ M.obj) := by
  rw [← Category.assoc ((c ⊗ M.obj) ◁ MonObj.one), associator_naturality_right,
    rightUnitor_tensor_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, M.act_one, whiskerLeft_id]

/-- Associativity of the left `C`-action on `RightModObj C A`. -/
lemma RightModObj.leftAction_act_assoc {A : C} [MonObj A] (c : C) (M : RightModObj C A) :
    (α_ (c ⊗ M.obj) A A).hom ≫ ((c ⊗ M.obj) ◁ MonObj.mul) ≫ (α_ c M.obj A).hom ≫ (c ◁ M.act) =
      (((α_ c M.obj A).hom ≫ (c ◁ M.act)) ▷ A) ≫ (α_ c M.obj A).hom ≫ (c ◁ M.act) := by
  rw [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc ((c ◁ M.act) ▷ A), associator_naturality_middle]
  rw [Category.assoc, ← whiskerLeft_comp, ← M.act_assoc]
  rw [whiskerLeft_comp, whiskerLeft_comp]
  rw [← Category.assoc (α_ c (M.obj ⊗ A) A).hom, ← Category.assoc ((α_ c M.obj A).hom ▷ A),
    pentagon]
  rw [Category.assoc, ← Category.assoc (α_ c M.obj (A ⊗ A)).hom, ← associator_naturality_right]
  simp only [Category.assoc]

/-- Action equivariance of `c ◁ g.hom` under the left `C`-action on `RightModObj C A`. -/
lemma RightModObj.leftAction_homRight_comm {A : C} [MonObj A] (c : C)
    {M N : RightModObj C A} (g : M ⟶ N) :
    ((c ◁ g.hom) ▷ A) ≫ (α_ c N.obj A).hom ≫ (c ◁ N.act) =
      ((α_ c M.obj A).hom ≫ (c ◁ M.act)) ≫ (c ◁ g.hom) := by
  rw [← Category.assoc, associator_naturality_middle, Category.assoc, ← whiskerLeft_comp,
    g.comm, whiskerLeft_comp, ← Category.assoc]

/-- The left `C`-action endofunctor `M ↦ c ⊗ M` on `RightModObj C A`. -/
@[expose]
def RightModObj.leftActFunctor {A : C} [MonObj A] (c : C) :
    RightModObj C A ⥤ RightModObj C A where
  obj M :=
    { obj := c ⊗ M.obj
      act := (α_ c M.obj A).hom ≫ (c ◁ M.act)
      act_one := RightModObj.leftAction_act_one c M
      act_assoc := RightModObj.leftAction_act_assoc c M }
  map g :=
    { hom := c ◁ g.hom
      comm := RightModObj.leftAction_homRight_comm c g }
  map_id M := by ext; simp
  map_comp f g := by ext; simp [whiskerLeft_comp]

@[simp]
lemma RightModObj.leftActFunctor_obj_obj {A : C} [MonObj A] (c : C) (M : RightModObj C A) :
    ((RightModObj.leftActFunctor c).obj M).obj = c ⊗ M.obj := rfl

@[simp]
lemma RightModObj.leftActFunctor_obj_act {A : C} [MonObj A] (c : C) (M : RightModObj C A) :
    ((RightModObj.leftActFunctor c).obj M).act = (α_ c M.obj A).hom ≫ (c ◁ M.act) := rfl

@[simp]
lemma RightModObj.leftActFunctor_map_hom {A : C} [MonObj A] (c : C)
    {M N : RightModObj C A} (g : M ⟶ N) :
    ((RightModObj.leftActFunctor c).map g).hom = c ◁ g.hom := rfl

section InternalEnd

variable {M : Type u₁} [Category.{v₁} M] [MonoidalLeftAction C M]

/-- The unit morphism `𝟙_ C ⟶ ihom.obj X` of the internal endomorphism algebra. -/
def internalEndOne {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) : 𝟙_ C ⟶ ihom.obj X :=
  adj.homEquiv (𝟙_ C) X (λₗ X).hom

/-- The multiplication morphism `ihom.obj X ⊗ ihom.obj X ⟶ ihom.obj X` of the
internal endomorphism algebra. -/
def internalEndMul {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    ihom.obj X ⊗ ihom.obj X ⟶ ihom.obj X :=
  adj.homEquiv (ihom.obj X ⊗ ihom.obj X) X
    ((αₗ (ihom.obj X) (ihom.obj X) X).hom ≫
      (ihom.obj X ⊴ₗ adj.counit.app X) ≫ adj.counit.app X)

/-- The canonical right action `ihom.obj Y ⊗ ihom.obj X ⟶ ihom.obj Y`. -/
def internalHomRightAct {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    ihom.obj Y ⊗ ihom.obj X ⟶ ihom.obj Y :=
  adj.homEquiv (ihom.obj Y ⊗ ihom.obj X) Y
    ((αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫
      (ihom.obj Y ⊴ₗ adj.counit.app X) ≫ adj.counit.app Y)

private lemma adj_hom_ext_action {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) {c : C} {Y : M}
    {f g : c ⟶ ihom.obj Y}
    (h : (f ⊵ₗ X) ≫ adj.counit.app Y = (g ⊵ₗ X) ≫ adj.counit.app Y) : f = g := by
  apply (adj.homEquiv c Y).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  exact h

/-- Evaluation of `internalEndOne adj` against `adj.counit.app X` recovers `(λₗ X).hom`. -/
@[simp]
lemma internalEndOne_eval {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    (internalEndOne adj ⊵ₗ X) ≫ adj.counit.app X = (λₗ X).hom := by
  change (actionRight C X).map (internalEndOne adj) ≫ adj.counit.app X = (λₗ X).hom
  erw [← adj.homEquiv_counit]
  exact (adj.homEquiv (𝟙_ C) X).symm_apply_apply (λₗ X).hom

/-- Evaluation of `internalHomRightAct adj Y` against `adj.counit.app Y`. -/
@[simp]
lemma internalHomRightAct_eval {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    (internalHomRightAct adj Y ⊵ₗ X) ≫ adj.counit.app Y =
      (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫
        (ihom.obj Y ⊴ₗ adj.counit.app X) ≫ adj.counit.app Y := by
  change (actionRight C X).map (internalHomRightAct adj Y) ≫ adj.counit.app Y = _
  erw [← adj.homEquiv_counit]
  exact (adj.homEquiv (ihom.obj Y ⊗ ihom.obj X) Y).symm_apply_apply _

/-- Evaluation of `internalEndMul adj` against `adj.counit.app X`. -/
@[simp]
lemma internalEndMul_eval {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    (internalEndMul adj ⊵ₗ X) ≫ adj.counit.app X =
      (αₗ (ihom.obj X) (ihom.obj X) X).hom ≫
        (ihom.obj X ⊴ₗ adj.counit.app X) ≫ adj.counit.app X :=
  internalHomRightAct_eval adj X

/-- Right unitality of `internalHomRightAct adj Y` with respect to `internalEndOne adj`. -/
lemma internalHomRightAct_one {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    (ihom.obj Y ◁ internalEndOne adj) ≫ internalHomRightAct adj Y = (ρ_ (ihom.obj Y)).hom := by
  apply adj_hom_ext_action adj
  let εX : ihom.obj X ⊙ₗ X ⟶ X := adj.counit.app X
  let εY : ihom.obj Y ⊙ₗ X ⟶ Y := adj.counit.app Y
  change ((ihom.obj Y ◁ internalEndOne adj) ≫ internalHomRightAct adj Y) ⊵ₗ X ≫ εY =
    (ρ_ (ihom.obj Y)).hom ⊵ₗ X ≫ εY
  have hev1 : (internalEndOne adj ⊵ₗ X) ≫ εX = (λₗ X).hom := internalEndOne_eval adj
  have hevY : (internalHomRightAct adj Y ⊵ₗ X) ≫ εY =
      (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ εX) ≫ εY :=
    internalHomRightAct_eval adj Y
  rw [comp_actionHomLeft, Category.assoc, hevY]
  have h1 : ((ihom.obj Y ◁ internalEndOne adj) ⊵ₗ X) ≫ (αₗ (ihom.obj Y) (ihom.obj X) X).hom =
      (αₗ (ihom.obj Y) (𝟙_ C) X).hom ≫ (ihom.obj Y ⊴ₗ (internalEndOne adj ⊵ₗ X)) := by
    simp
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (ihom.obj Y ⊴ₗ _),
    ← actionHomRight_comp, hev1, ← Category.assoc]
  simp

/-- Unitality of the canonical right action `internalHomRightAct adj Y`. -/
lemma ostrikComparison_act_one {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    (ρ_ (ihom.obj Y)).inv ≫ (ihom.obj Y ◁ internalEndOne adj) ≫ internalHomRightAct adj Y =
      𝟙 (ihom.obj Y) := by
  rw [internalHomRightAct_one adj Y, Iso.inv_hom_id]

/-- Associativity of the canonical right action `internalHomRightAct adj Y`. -/
lemma ostrikComparison_act_assoc {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    (α_ (ihom.obj Y) (ihom.obj X) (ihom.obj X)).hom ≫
        (ihom.obj Y ◁ internalEndMul adj) ≫ internalHomRightAct adj Y =
      (internalHomRightAct adj Y ▷ ihom.obj X) ≫ internalHomRightAct adj Y := by
  apply adj_hom_ext_action adj
  let εX : ihom.obj X ⊙ₗ X ⟶ X := adj.counit.app X
  let εY : ihom.obj Y ⊙ₗ X ⟶ Y := adj.counit.app Y
  change ((α_ (ihom.obj Y) (ihom.obj X) (ihom.obj X)).hom ≫
      (ihom.obj Y ◁ internalEndMul adj) ≫ internalHomRightAct adj Y) ⊵ₗ X ≫ εY =
    ((internalHomRightAct adj Y ▷ ihom.obj X) ≫ internalHomRightAct adj Y) ⊵ₗ X ≫ εY
  rw [comp_actionHomLeft, comp_actionHomLeft, comp_actionHomLeft,
    Category.assoc, Category.assoc, Category.assoc]
  have hevY : (internalHomRightAct adj Y ⊵ₗ X) ≫ εY =
      (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ εX) ≫ εY :=
    internalHomRightAct_eval adj Y
  have hevX : (internalEndMul adj ⊵ₗ X) ≫ εX =
      (αₗ (ihom.obj X) (ihom.obj X) X).hom ≫ (ihom.obj X ⊴ₗ εX) ≫ εX :=
    internalEndMul_eval adj
  rw [hevY]
  have hmid :
      ((ihom.obj Y ◁ internalEndMul adj) ⊵ₗ X) ≫ (αₗ (ihom.obj Y) (ihom.obj X) X).hom =
        (αₗ (ihom.obj Y) (ihom.obj X ⊗ ihom.obj X) X).hom ≫
          (ihom.obj Y ⊴ₗ (internalEndMul adj ⊵ₗ X)) := by
    simp
  have hleft :
      ((internalHomRightAct adj Y ▷ ihom.obj X) ⊵ₗ X) ≫
          (αₗ (ihom.obj Y) (ihom.obj X) X).hom =
        (αₗ (ihom.obj Y ⊗ ihom.obj X) (ihom.obj X) X).hom ≫
          (internalHomRightAct adj Y ⊵ₗ (ihom.obj X ⊙ₗ X)) := by
    simp
  have hright :
      ((ihom.obj Y ⊗ ihom.obj X) ⊴ₗ εX) ≫ (αₗ (ihom.obj Y) (ihom.obj X) X).hom =
        (αₗ (ihom.obj Y) (ihom.obj X) (ihom.obj X ⊙ₗ X)).hom ≫
          (ihom.obj Y ⊴ₗ (ihom.obj X ⊴ₗ εX)) := by
    rw [tensor_actionHomRight]; simp
  have hlhs :
      ((α_ (ihom.obj Y) (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X) ≫
        ((ihom.obj Y ◁ internalEndMul adj) ⊵ₗ X) ≫
        (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ εX) ≫ εY =
      (αₗ (ihom.obj Y ⊗ ihom.obj X) (ihom.obj X) X).hom ≫
        (αₗ (ihom.obj Y) (ihom.obj X) (ihom.obj X ⊙ₗ X)).hom ≫
        (ihom.obj Y ⊴ₗ (ihom.obj X ⊴ₗ εX)) ≫ (ihom.obj Y ⊴ₗ εX) ≫ εY := by
    rw [← Category.assoc ((ihom.obj Y ◁ internalEndMul adj) ⊵ₗ X), hmid, Category.assoc,
      ← Category.assoc (ihom.obj Y ⊴ₗ (internalEndMul adj ⊵ₗ X)), ← actionHomRight_comp,
      hevX, actionHomRight_comp, actionHomRight_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((α_ (ihom.obj Y) (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X),
      ← Category.assoc (((α_ (ihom.obj Y) (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X) ≫ _),
      Category.assoc ((α_ (ihom.obj Y) (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X),
      associator_actionHom]
    simp only [Category.assoc]
  have hrhs :
      ((internalHomRightAct adj Y ▷ ihom.obj X) ⊵ₗ X) ≫
        (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ εX) ≫ εY =
      (αₗ (ihom.obj Y ⊗ ihom.obj X) (ihom.obj X) X).hom ≫
        (αₗ (ihom.obj Y) (ihom.obj X) (ihom.obj X ⊙ₗ X)).hom ≫
        (ihom.obj Y ⊴ₗ (ihom.obj X ⊴ₗ εX)) ≫ (ihom.obj Y ⊴ₗ εX) ≫ εY := by
    rw [← Category.assoc, hleft, Category.assoc,
      ← Category.assoc (internalHomRightAct adj Y ⊵ₗ _), ← actionHom_def, actionHom_def',
      Category.assoc, hevY, ← Category.assoc ((ihom.obj Y ⊗ ihom.obj X) ⊴ₗ _), hright]
    simp only [Category.assoc]
  exact hlhs.trans hrhs.symm

/-- Left unitality of `internalEndMul adj` with respect to `internalEndOne adj`. -/
lemma internalEnd_one_mul {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    (internalEndOne adj ▷ ihom.obj X) ≫ internalEndMul adj = (λ_ (ihom.obj X)).hom := by
  apply adj_hom_ext_action adj
  let εX : ihom.obj X ⊙ₗ X ⟶ X := adj.counit.app X
  change ((internalEndOne adj ▷ ihom.obj X) ≫ internalEndMul adj) ⊵ₗ X ≫ εX =
    (λ_ (ihom.obj X)).hom ⊵ₗ X ≫ εX
  have hev1 : (internalEndOne adj ⊵ₗ X) ≫ εX = (λₗ X).hom := internalEndOne_eval adj
  have hevX : (internalEndMul adj ⊵ₗ X) ≫ εX =
      (αₗ (ihom.obj X) (ihom.obj X) X).hom ≫ (ihom.obj X ⊴ₗ εX) ≫ εX :=
    internalEndMul_eval adj
  rw [comp_actionHomLeft, Category.assoc, hevX]
  have h1 : ((internalEndOne adj ▷ ihom.obj X) ⊵ₗ X) ≫ (αₗ (ihom.obj X) (ihom.obj X) X).hom =
      (αₗ (𝟙_ C) (ihom.obj X) X).hom ≫ (internalEndOne adj ⊵ₗ (ihom.obj X ⊙ₗ X)) := by
    simp
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (internalEndOne adj ⊵ₗ _),
    ← actionHom_def, actionHom_def', Category.assoc, hev1]
  simp

/-- Right unitality of `internalEndMul adj` with respect to `internalEndOne adj`. -/
lemma internalEnd_mul_one {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    (ihom.obj X ◁ internalEndOne adj) ≫ internalEndMul adj = (ρ_ (ihom.obj X)).hom :=
  internalHomRightAct_one adj X

/-- Associativity of `internalEndMul adj`. -/
lemma internalEnd_mul_assoc {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    (internalEndMul adj ▷ ihom.obj X) ≫ internalEndMul adj =
      (α_ (ihom.obj X) (ihom.obj X) (ihom.obj X)).hom ≫
        (ihom.obj X ◁ internalEndMul adj) ≫ internalEndMul adj :=
  (ostrikComparison_act_assoc adj X).symm

/-- The internal endomorphism object `End(X) = ihom.obj X`, tagged with the adjunction `adj`
so that its canonical `MonObj` structure is available to typeclass inference. -/
@[expose]
def InternalEndObj {X : M} {ihom : M ⥤ C}
    (_adj : MonoidalLeftAction.actionRight C X ⊣ ihom) : C :=
  ihom.obj X

@[simp]
lemma internalEndObj_eq {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    InternalEndObj adj = ihom.obj X := rfl

/-- The canonical algebra structure on `InternalEndObj adj`. -/
instance instMonObjInternalEndObj {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) : MonObj (InternalEndObj adj) where
  one := internalEndOne adj
  mul := internalEndMul adj
  one_mul := internalEnd_one_mul adj
  mul_one := internalEnd_mul_one adj
  mul_assoc := internalEnd_mul_assoc adj

@[simp]
lemma instMonObjInternalEndObj_one {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    MonObj.one (X := InternalEndObj adj) = internalEndOne adj := rfl

@[simp]
lemma instMonObjInternalEndObj_mul {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    MonObj.mul (X := InternalEndObj adj) = internalEndMul adj := rfl

/-- Naturality of `internalHomRightAct adj` under morphisms in `M`. -/
lemma ostrikComparison_map_comm {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) {Y Z : M} (f : Y ⟶ Z) :
    (ihom.map f ▷ ihom.obj X) ≫ internalHomRightAct adj Z =
      internalHomRightAct adj Y ≫ ihom.map f := by
  dsimp only [internalHomRightAct]
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
  congr 1
  let eX : ihom.obj X ⊙ₗ X ⟶ X := adj.counit.app X
  let eY : ihom.obj Y ⊙ₗ X ⟶ Y := adj.counit.app Y
  let eZ : ihom.obj Z ⊙ₗ X ⟶ Z := adj.counit.app Z
  have h : (ihom.map f ⊵ₗ X) ≫ eZ = eY ≫ f := adj.counit.naturality f
  change ((ihom.map f ▷ ihom.obj X) ⊵ₗ X) ≫
      (αₗ (ihom.obj Z) (ihom.obj X) X).hom ≫ (ihom.obj Z ⊴ₗ eX) ≫ eZ =
    ((αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ eX) ≫ eY) ≫ f
  have h1 : ((ihom.map f ▷ ihom.obj X) ⊵ₗ X) ≫ (αₗ (ihom.obj Z) (ihom.obj X) X).hom =
      (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.map f ⊵ₗ (ihom.obj X ⊙ₗ X)) := by
    simp
  have h2 : (ihom.map f ⊵ₗ (ihom.obj X ⊙ₗ X)) ≫ (ihom.obj Z ⊴ₗ eX) =
      (ihom.obj Y ⊴ₗ eX) ≫ (ihom.map f ⊵ₗ X) := by
    rw [← actionHom_def, ← actionHom_def']
  rw [← Category.assoc, h1, Category.assoc, reassoc_of% h2, h, Category.assoc, Category.assoc]

/-- The Ostrik comparison functor `M ⥤ RightModObj C (InternalEndObj adj)` sending `Y` to
`ihom.obj Y` with the canonical right action of the internal endomorphism algebra. -/
@[expose]
def ostrikComparisonFunctor {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) :
    M ⥤ RightModObj C (InternalEndObj adj) where
  obj Y :=
    { obj := ihom.obj Y
      act := internalHomRightAct adj Y
      act_one := ostrikComparison_act_one adj Y
      act_assoc := ostrikComparison_act_assoc adj Y }
  map f :=
    { hom := ihom.map f
      comm := ostrikComparison_map_comm adj f }
  map_id Y := by
    ext
    dsimp
    rw [ihom.map_id]
    rfl
  map_comp f g := by
    ext
    dsimp
    rw [ihom.map_comp]
    rfl

@[simp]
lemma ostrikComparisonFunctor_obj_obj {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    ((ostrikComparisonFunctor adj).obj Y).obj = ihom.obj Y := rfl

@[simp]
lemma ostrikComparisonFunctor_obj_act {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (Y : M) :
    ((ostrikComparisonFunctor adj).obj Y).act = internalHomRightAct adj Y := rfl

@[simp]
lemma ostrikComparisonFunctor_map_hom {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) {Y Z : M} (f : Y ⟶ Z) :
    ((ostrikComparisonFunctor adj).map f).hom = ihom.map f := rfl

section RightRigidOstrik

open PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  (internalHomLineatorIso internalHomLineatorIso_hom)

variable [RightRigidCategory C]

private lemma ostrikFreeIso_hom_comm {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (c : C) :
    ((internalHomLineatorIso adj c X).hom ▷ InternalEndObj adj) ≫
        internalHomRightAct adj (c ⊙ₗ X) =
      ((α_ c (InternalEndObj adj) (InternalEndObj adj)).hom ≫
          (c ◁ MonObj.mul (X := InternalEndObj adj))) ≫
        (internalHomLineatorIso adj c X).hom := by
  dsimp only [InternalEndObj, MonObj.mul]
  apply adj_hom_ext_action adj
  let εX : ihom.obj X ⊙ₗ X ⟶ X := adj.counit.app X
  let εcX : ihom.obj (c ⊙ₗ X) ⊙ₗ X ⟶ c ⊙ₗ X := adj.counit.app (c ⊙ₗ X)
  change (((internalHomLineatorIso adj c X).hom ▷ ihom.obj X) ≫
      internalHomRightAct adj (c ⊙ₗ X)) ⊵ₗ X ≫ εcX =
    (((α_ c (ihom.obj X) (ihom.obj X)).hom ≫ c ◁ internalEndMul adj) ≫
      (internalHomLineatorIso adj c X).hom) ⊵ₗ X ≫ εcX
  have hμ : ((internalHomLineatorIso adj c X).hom ⊵ₗ X) ≫ εcX =
      (αₗ c (ihom.obj X) X).hom ≫ (c ⊴ₗ εX) := by
    change (actionRight C X).map (internalHomLineatorIso adj c X).hom ≫
      adj.counit.app (c ⊙ₗ X) = _
    erw [← adj.homEquiv_counit, internalHomLineatorIso_hom]
    exact (adj.homEquiv (c ⊗ ihom.obj X) (c ⊙ₗ X)).symm_apply_apply _
  have hevcX : (internalHomRightAct adj (c ⊙ₗ X) ⊵ₗ X) ≫ εcX =
      (αₗ (ihom.obj (c ⊙ₗ X)) (ihom.obj X) X).hom ≫ (ihom.obj (c ⊙ₗ X) ⊴ₗ εX) ≫ εcX :=
    internalHomRightAct_eval adj (c ⊙ₗ X)
  have hevX : (internalEndMul adj ⊵ₗ X) ≫ εX =
      (αₗ (ihom.obj X) (ihom.obj X) X).hom ≫ (ihom.obj X ⊴ₗ εX) ≫ εX :=
    internalEndMul_eval adj
  rw [comp_actionHomLeft, comp_actionHomLeft, comp_actionHomLeft,
    Category.assoc, Category.assoc, Category.assoc, hevcX, hμ]
  have hleft :
      (((internalHomLineatorIso adj c X).hom ▷ ihom.obj X) ⊵ₗ X) ≫
          (αₗ (ihom.obj (c ⊙ₗ X)) (ihom.obj X) X).hom =
        (αₗ (c ⊗ ihom.obj X) (ihom.obj X) X).hom ≫
          ((internalHomLineatorIso adj c X).hom ⊵ₗ (ihom.obj X ⊙ₗ X)) := by
    simp
  have hright :
      ((c ⊗ ihom.obj X) ⊴ₗ εX) ≫ (αₗ c (ihom.obj X) X).hom =
        (αₗ c (ihom.obj X) (ihom.obj X ⊙ₗ X)).hom ≫ (c ⊴ₗ (ihom.obj X ⊴ₗ εX)) := by
    rw [tensor_actionHomRight]; simp
  have hmid :
      ((c ◁ internalEndMul adj) ⊵ₗ X) ≫ (αₗ c (ihom.obj X) X).hom =
        (αₗ c (ihom.obj X ⊗ ihom.obj X) X).hom ≫ (c ⊴ₗ (internalEndMul adj ⊵ₗ X)) := by
    simp
  have hlhs :
      (((internalHomLineatorIso adj c X).hom ▷ ihom.obj X) ⊵ₗ X) ≫
        (αₗ (ihom.obj (c ⊙ₗ X)) (ihom.obj X) X).hom ≫
        (ihom.obj (c ⊙ₗ X) ⊴ₗ εX) ≫ εcX =
      (αₗ (c ⊗ ihom.obj X) (ihom.obj X) X).hom ≫
        (αₗ c (ihom.obj X) (ihom.obj X ⊙ₗ X)).hom ≫
        (c ⊴ₗ (ihom.obj X ⊴ₗ εX)) ≫ (c ⊴ₗ εX) := by
    rw [← Category.assoc, hleft, Category.assoc,
      ← Category.assoc ((internalHomLineatorIso adj c X).hom ⊵ₗ _),
      ← actionHom_def, actionHom_def', Category.assoc, hμ,
      ← Category.assoc ((c ⊗ ihom.obj X) ⊴ₗ _), hright]
    simp only [Category.assoc]
  have hrhs :
      ((α_ c (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X) ≫
        ((c ◁ internalEndMul adj) ⊵ₗ X) ≫
        (αₗ c (ihom.obj X) X).hom ≫ (c ⊴ₗ εX) =
      (αₗ (c ⊗ ihom.obj X) (ihom.obj X) X).hom ≫
        (αₗ c (ihom.obj X) (ihom.obj X ⊙ₗ X)).hom ≫
        (c ⊴ₗ (ihom.obj X ⊴ₗ εX)) ≫ (c ⊴ₗ εX) := by
    rw [← Category.assoc ((c ◁ internalEndMul adj) ⊵ₗ X), hmid,
      Category.assoc, ← actionHomRight_comp, hevX, actionHomRight_comp,
      actionHomRight_comp]
    rw [← Category.assoc ((α_ c (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X),
      ← Category.assoc (((α_ c (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X) ≫ _),
      Category.assoc ((α_ c (ihom.obj X) (ihom.obj X)).hom ⊵ₗ X),
      associator_actionHom]
    simp only [Category.assoc]
  exact hlhs.trans hrhs.symm

private lemma ostrikFreeIso_inv_comm {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (c : C) :
    ((internalHomLineatorIso adj c X).inv ▷ InternalEndObj adj) ≫
        ((α_ c (InternalEndObj adj) (InternalEndObj adj)).hom ≫
          (c ◁ MonObj.mul (X := InternalEndObj adj))) =
      internalHomRightAct adj (c ⊙ₗ X) ≫
        (internalHomLineatorIso adj c X).inv := by
  refine (Iso.eq_comp_inv _).2 ?_
  have h := ostrikFreeIso_hom_comm adj c
  dsimp [InternalEndObj] at h ⊢
  rw [Category.assoc, ← h, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

/-- For a right rigid monoidal category `C`, the Ostrik comparison functor sends `c ⊙ₗ X`
to an object canonically isomorphic to the free right `InternalEndObj adj`-module. -/
noncomputable def ostrikFreeIso {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (c : C) :
    (RightModObj.free C (InternalEndObj adj)).obj c ≅
      (ostrikComparisonFunctor adj).obj (c ⊙ₗ X) where
  hom :=
    { hom := (internalHomLineatorIso adj c X).hom
      comm := ostrikFreeIso_hom_comm adj c }
  inv :=
    { hom := (internalHomLineatorIso adj c X).inv
      comm := ostrikFreeIso_inv_comm adj c }
  hom_inv_id := by
    ext
    exact (internalHomLineatorIso adj c X).hom_inv_id
  inv_hom_id := by
    ext
    exact (internalHomLineatorIso adj c X).inv_hom_id

/-- On morphisms out of `c ⊙ₗ X`, `ostrikComparisonFunctor` is bijective via the composite
of `adj.homEquiv`, `freeForgetAdj.homEquiv`, and `ostrikFreeIso`. -/
lemma ostrikComparison_bijective_on_action {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom) (c : C) (Y : M) :
    Function.Bijective (fun f : c ⊙ₗ X ⟶ Y => (ostrikComparisonFunctor adj).map f) := by
  have hcomp : ∀ f : c ⊙ₗ X ⟶ Y,
      (ostrikFreeIso adj c).hom ≫ (ostrikComparisonFunctor adj).map f =
        ((RightModObj.freeForgetAdj C (InternalEndObj adj)).homEquiv c
          ((ostrikComparisonFunctor adj).obj Y)).symm (adj.homEquiv c Y f) := by
    intro f
    rw [(RightModObj.freeForgetAdj C (InternalEndObj adj)).homEquiv_counit c
      ((ostrikComparisonFunctor adj).obj Y) (adj.homEquiv c Y f)]
    ext
    change (internalHomLineatorIso adj c X).hom ≫ ihom.map f =
      (adj.homEquiv c Y f ▷ ihom.obj X) ≫ internalHomRightAct adj Y
    apply (adj.homEquiv (c ⊗ ihom.obj X) Y).symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm]
    rw [internalHomLineatorIso_hom]
    dsimp only [internalHomRightAct]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    let gX : ihom.obj X ⊙ₗ X ⟶ X := adj.counit.app X
    let gY : ihom.obj Y ⊙ₗ X ⟶ Y := adj.counit.app Y
    have h1 : ((adj.homEquiv c Y f ▷ ihom.obj X) ⊵ₗ X) ≫
        (αₗ (ihom.obj Y) (ihom.obj X) X).hom =
        (αₗ c (ihom.obj X) X).hom ≫ (adj.homEquiv c Y f ⊵ₗ (ihom.obj X ⊙ₗ X)) := by
      simp
    have h2 : (adj.homEquiv c Y f ⊵ₗ (ihom.obj X ⊙ₗ X)) ≫ (ihom.obj Y ⊴ₗ gX) =
        (c ⊴ₗ gX) ≫ (adj.homEquiv c Y f ⊵ₗ X) :=
      (MonoidalLeftAction.actionHom_def (adj.homEquiv c Y f) gX).symm.trans
        (MonoidalLeftAction.actionHom_def' (adj.homEquiv c Y f) gX)
    have h3 : (adj.homEquiv c Y f ⊵ₗ X) ≫ gY = f := by
      change (MonoidalLeftAction.actionRight C X).map (adj.homEquiv c Y f) ≫
        adj.counit.app Y = f
      rw [← adj.homEquiv_counit c Y (adj.homEquiv c Y f)]
      exact (adj.homEquiv c Y).symm_apply_apply f
    change ((αₗ c (ihom.obj X) X).hom ≫ c ⊴ₗ gX) ≫ f =
      ((adj.homEquiv c Y f ▷ ihom.obj X) ⊵ₗ X) ≫
        (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ gX) ≫ gY
    symm
    calc ((adj.homEquiv c Y f ▷ ihom.obj X) ⊵ₗ X) ≫
          (αₗ (ihom.obj Y) (ihom.obj X) X).hom ≫ (ihom.obj Y ⊴ₗ gX) ≫ gY
        = (((adj.homEquiv c Y f ▷ ihom.obj X) ⊵ₗ X) ≫
            (αₗ (ihom.obj Y) (ihom.obj X) X).hom) ≫ (ihom.obj Y ⊴ₗ gX) ≫ gY := by
          simp only [Category.assoc]
      _ = ((αₗ c (ihom.obj X) X).hom ≫ (adj.homEquiv c Y f ⊵ₗ (ihom.obj X ⊙ₗ X))) ≫
            (ihom.obj Y ⊴ₗ gX) ≫ gY := by
          rw [h1]
      _ = (αₗ c (ihom.obj X) X).hom ≫
            ((adj.homEquiv c Y f ⊵ₗ (ihom.obj X ⊙ₗ X)) ≫ (ihom.obj Y ⊴ₗ gX)) ≫ gY := by
          simp only [Category.assoc]
      _ = (αₗ c (ihom.obj X) X).hom ≫ ((c ⊴ₗ gX) ≫ (adj.homEquiv c Y f ⊵ₗ X)) ≫ gY := by
          rw [h2]
      _ = ((αₗ c (ihom.obj X) X).hom ≫ c ⊴ₗ gX) ≫ ((adj.homEquiv c Y f ⊵ₗ X) ≫ gY) := by
          simp only [Category.assoc]
      _ = ((αₗ c (ihom.obj X) X).hom ≫ c ⊴ₗ gX) ≫ f := by
          rw [h3]
  have hfun : (fun f : c ⊙ₗ X ⟶ Y => (ostrikComparisonFunctor adj).map f) =
      (fun g => (ostrikFreeIso adj c).inv ≫ g) ∘
        ((RightModObj.freeForgetAdj C (InternalEndObj adj)).homEquiv c
          ((ostrikComparisonFunctor adj).obj Y)).symm ∘
        adj.homEquiv c Y := by
    funext f
    change (ostrikComparisonFunctor adj).map f =
      (ostrikFreeIso adj c).inv ≫
        ((RightModObj.freeForgetAdj C (InternalEndObj adj)).homEquiv c
          ((ostrikComparisonFunctor adj).obj Y)).symm (adj.homEquiv c Y f)
    rw [← hcomp f, Iso.inv_hom_id_assoc]
  rw [hfun]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp
    ((RightModObj.freeForgetAdj C (InternalEndObj adj)).homEquiv c
      ((ostrikComparisonFunctor adj).obj Y)).symm.bijective
    (adj.homEquiv c Y).bijective)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun h => (ostrikFreeIso adj c).hom ≫ h,
      fun g => Iso.hom_inv_id_assoc _ g,
      fun h => Iso.inv_hom_id_assoc _ h⟩

/-- If every object of `M` is a retract of some `c ⊙ₗ X`, then `ostrikComparisonFunctor`
is faithful. -/
lemma ostrikComparison_faithful_of_generator {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom)
    (hgen : ∀ Z : M, ∃ (c : C) (i : Z ⟶ c ⊙ₗ X) (r : c ⊙ₗ X ⟶ Z), i ≫ r = 𝟙 Z) :
    (ostrikComparisonFunctor adj).Faithful := by
  constructor
  intro Z Y f g h
  obtain ⟨c, i, r, hir⟩ := hgen Z
  have hrf : r ≫ f = r ≫ g := by
    apply (ostrikComparison_bijective_on_action adj c Y).1
    simp only [Functor.map_comp, h]
  calc
    f = 𝟙 Z ≫ f := (Category.id_comp f).symm
    _ = (i ≫ r) ≫ f := by rw [hir]
    _ = i ≫ (r ≫ f) := Category.assoc i r f
    _ = i ≫ (r ≫ g) := by rw [hrf]
    _ = (i ≫ r) ≫ g := (Category.assoc i r g).symm
    _ = 𝟙 Z ≫ g := by rw [hir]
    _ = g := Category.id_comp g

/-- If every object of `M` is a retract of some `c ⊙ₗ X`, then `ostrikComparisonFunctor`
is full. -/
lemma ostrikComparison_full_of_generator {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom)
    (hgen : ∀ Z : M, ∃ (c : C) (i : Z ⟶ c ⊙ₗ X) (r : c ⊙ₗ X ⟶ Z), i ≫ r = 𝟙 Z) :
    (ostrikComparisonFunctor adj).Full := by
  refine ⟨fun {Z Y} g => ?_⟩
  obtain ⟨c, i, r, hir⟩ := hgen Z
  obtain ⟨f', hf'⟩ := (ostrikComparison_bijective_on_action adj c Y).2
    ((ostrikComparisonFunctor adj).map r ≫ g)
  dsimp only at hf'
  refine ⟨i ≫ f', ?_⟩
  rw [Functor.map_comp, hf', ← Category.assoc, ← Functor.map_comp, hir,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- If `InternalEndObj adj` is separable, `M` splits idempotents, and `X` generates `M` via
retracts of `c ⊙ₗ X`, then `ostrikComparisonFunctor` is essentially surjective. -/
lemma ostrikComparison_essSurj_of_separable {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom)
    [IsSeparableMonObj (InternalEndObj adj)]
    (_hgen : ∀ Z : M, ∃ (c : C) (i : Z ⟶ c ⊙ₗ X) (r : c ⊙ₗ X ⟶ Z), i ≫ r = 𝟙 Z)
    (hidem : ∀ {W : M} (p : W ⟶ W), p ≫ p = p →
      ∃ (Y : M) (ι : Y ⟶ W) (π : W ⟶ Y), ι ≫ π = 𝟙 Y ∧ π ≫ ι = p) :
    (ostrikComparisonFunctor adj).EssSurj := by
  let s := IsSeparableMonObj.splitting (InternalEndObj adj)
  refine ⟨fun N => ?_⟩
  let e := ostrikFreeIso adj N.obj
  let i : N ⟶ (ostrikComparisonFunctor adj).obj (N.obj ⊙ₗ X) :=
    rightModSection s N ≫ e.hom
  let r : (ostrikComparisonFunctor adj).obj (N.obj ⊙ₗ X) ⟶ N :=
    e.inv ≫ (RightModObj.freeForgetAdj C (InternalEndObj adj)).counit.app N
  have hir : i ≫ r = 𝟙 N := by
    dsimp only [i, r]
    rw [Category.assoc]
    erw [← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
    exact rightModSection_comp_counit s N
  have hbij := ostrikComparison_bijective_on_action adj N.obj (N.obj ⊙ₗ X)
  obtain ⟨p, hp⟩ := hbij.2 (r ≫ i)
  dsimp only at hp
  have hpp : p ≫ p = p := by
    apply hbij.1
    dsimp only
    rw [(ostrikComparisonFunctor adj).map_comp, hp, Category.assoc, ← Category.assoc i,
      hir, Category.id_comp]
  obtain ⟨Y, ι, π, hιπ, hπι⟩ := hidem p hpp
  refine ⟨Y, ⟨{
    hom := (ostrikComparisonFunctor adj).map ι ≫ r
    inv := i ≫ (ostrikComparisonFunctor adj).map π
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc r, ← hp, ← (ostrikComparisonFunctor adj).map_comp,
        ← (ostrikComparisonFunctor adj).map_comp, ← hπι, Category.assoc, ← Category.assoc ι,
        hιπ, Category.id_comp, (ostrikComparisonFunctor adj).map_id]
    inv_hom_id := by
      calc (i ≫ (ostrikComparisonFunctor adj).map π) ≫ ((ostrikComparisonFunctor adj).map ι ≫ r)
          = i ≫ (ostrikComparisonFunctor adj).map (π ≫ ι) ≫ r := by
            simp only [Category.assoc, Functor.map_comp]
        _ = (i ≫ r) ≫ (i ≫ r) := by
            rw [hπι, hp]
            simp only [Category.assoc]
        _ = 𝟙 N := by rw [hir, Category.id_comp]
  }⟩⟩

/-- **Ostrik's Theorem**: Let `M` be a left `C`-module category over a right rigid monoidal
category `C`, with internal Hom `actionRight C X ⊣ ihom` at a generator `X` (every object of
`M` is a retract of some `c ⊙ₗ X`). If `M` splits idempotents and the internal endomorphism
algebra `InternalEndObj adj` is separable, then `ostrikComparisonFunctor` is an equivalence
`M ≌ RightModObj C (InternalEndObj adj)`. -/
noncomputable def ostrikEquivalence {X : M} {ihom : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C X ⊣ ihom)
    [IsSeparableMonObj (InternalEndObj adj)]
    (hgen : ∀ Z : M, ∃ (c : C) (i : Z ⟶ c ⊙ₗ X) (r : c ⊙ₗ X ⟶ Z), i ≫ r = 𝟙 Z)
    (hidem : ∀ {W : M} (p : W ⟶ W), p ≫ p = p →
      ∃ (Y : M) (ι : Y ⟶ W) (π : W ⟶ Y), ι ≫ π = 𝟙 Y ∧ π ≫ ι = p) :
    M ≌ RightModObj C (InternalEndObj adj) := by
  have _ := ostrikComparison_faithful_of_generator adj hgen
  have _ := ostrikComparison_full_of_generator adj hgen
  have _ := ostrikComparison_essSurj_of_separable adj hgen hidem
  have _ : (ostrikComparisonFunctor adj).IsEquivalence := {}
  exact (ostrikComparisonFunctor adj).asEquivalence

end RightRigidOstrik

end InternalEnd

end SeparableAndOstrik

end PaperLib.CategoryTheory.RightModuleOstrik
