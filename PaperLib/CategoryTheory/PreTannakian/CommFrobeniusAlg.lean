/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.PreTannakian.Basic
public import Mathlib.RepresentationTheory.FDRep

/-!
# Commutative Special Frobenius Algebras in Symmetric Monoidal Categories

This module defines commutative (special) Frobenius algebras inside symmetric monoidal categories,
establishes their pushforward, transport, and reflection/pullback along braided strong monoidal
functors, and constructs the canonical permutation coordinate Frobenius algebra `k^S` in
`FDRep k (Equiv.Perm S)` together with its functoriality under bijections `T ≃ S`.

## Main declarations

* `CategoryTheory.CommFrobeniusAlg`: commutative Frobenius algebra in a symmetric monoidal category.
* `CategoryTheory.CommFrobeniusAlg.IsSpecial`, `IsHom`, `IsIso`: special (normalized separable)
  condition and morphisms/isomorphisms of commutative Frobenius algebras.
* `CategoryTheory.CommFrobeniusAlg.transport`, `map`, `reflectOfFullFaithful`,
  `pullbackOfFullFaithful`: transport along isomorphisms, pushforward along braided strong monoidal
  functors, and pullback along fully faithful braided strong monoidal functors.
* `FDRep.permFrobeniusAlg`, `FDRep.isSpecial_permFrobeniusAlg`: the canonical commutative special
  permutation coordinate Frobenius algebra on `S → k` in `FDRep k (Equiv.Perm S)`.
* `FDRep.permTransportFunctor`, `FDRep.permTransportIso`, `FDRep.isIso_permTransportIso`:
  transport of the permutation Frobenius algebra along a bijection `e : T ≃ S`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct BigOperators

universe u v w

/-! ### 1. Commutative Special Frobenius Algebras in Symmetric Monoidal Categories -/

namespace CategoryTheory

section CommFrobeniusAlg

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A commutative Frobenius algebra `(A, mul, unit, comul, counit)` in a symmetric monoidal
category `C`. -/
structure CommFrobeniusAlg (A : C) where
  /-- Multiplication `A ⊗ A ⟶ A`. -/
  mul : A ⊗ A ⟶ A
  /-- Unit `𝟙_ C ⟶ A`. -/
  unit : 𝟙_ C ⟶ A
  /-- Comultiplication `A ⟶ A ⊗ A`. -/
  comul : A ⟶ A ⊗ A
  /-- Counit `A ⟶ 𝟙_ C`. -/
  counit : A ⟶ 𝟙_ C
  /-- Associativity of multiplication. -/
  mul_assoc : (mul ▷ A) ≫ mul = (α_ A A A).hom ≫ (A ◁ mul) ≫ mul
  /-- Left unit law for multiplication. -/
  one_mul : (unit ▷ A) ≫ mul = (λ_ A).hom
  /-- Right unit law for multiplication. -/
  mul_one : (A ◁ unit) ≫ mul = (ρ_ A).hom
  /-- Commutativity of multiplication. -/
  mul_comm : (β_ A A).hom ≫ mul = mul
  /-- Coassociativity of comultiplication. -/
  comul_coassoc : comul ≫ (comul ▷ A) ≫ (α_ A A A).hom = comul ≫ (A ◁ comul)
  /-- Left counit law for comultiplication. -/
  counit_comul : comul ≫ (counit ▷ A) = (λ_ A).inv
  /-- Right counit law for comultiplication. -/
  comul_counit : comul ≫ (A ◁ counit) = (ρ_ A).inv
  /-- Cocommutativity of comultiplication. -/
  comul_comm : comul ≫ (β_ A A).hom = comul
  /-- Left Frobenius compatibility law. -/
  frobenius_left : (A ◁ comul) ≫ (α_ A A A).inv ≫ (mul ▷ A) = mul ≫ comul
  /-- Right Frobenius compatibility law. -/
  frobenius_right : (comul ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ mul) = mul ≫ comul

namespace CommFrobeniusAlg

/-- A commutative Frobenius algebra is *special* (normalized separable) if `comul ≫ mul = 𝟙 A`. -/
def IsSpecial {A : C} (FA : CommFrobeniusAlg A) : Prop :=
  FA.comul ≫ FA.mul = 𝟙 A

@[simp, grind =]
theorem isSpecial_iff {A : C} (FA : CommFrobeniusAlg A) :
    FA.IsSpecial ↔ FA.comul ≫ FA.mul = 𝟙 A :=
  Iff.rfl

/-- A morphism `f : A ⟶ B` is a morphism of commutative Frobenius algebras if it preserves
multiplication, unit, comultiplication, and counit. -/
structure IsHom {A B : C} (FA : CommFrobeniusAlg A) (FB : CommFrobeniusAlg B) (f : A ⟶ B) :
    Prop where
  /-- Compatibility with multiplication. -/
  map_mul : (f ⊗ₘ f) ≫ FB.mul = FA.mul ≫ f
  /-- Compatibility with the unit. -/
  map_unit : FA.unit ≫ f = FB.unit
  /-- Compatibility with comultiplication. -/
  map_comul : f ≫ FB.comul = FA.comul ≫ (f ⊗ₘ f)
  /-- Compatibility with the counit. -/
  map_counit : f ≫ FB.counit = FA.counit

theorem IsHom.id {A : C} (FA : CommFrobeniusAlg A) : FA.IsHom FA (𝟙 A) where
  map_mul := by simp
  map_unit := by simp
  map_comul := by simp
  map_counit := by simp

theorem IsHom.comp {A B D : C} {FA : CommFrobeniusAlg A} {FB : CommFrobeniusAlg B}
    {FD : CommFrobeniusAlg D} {f : A ⟶ B} {g : B ⟶ D}
    (hf : FA.IsHom FB f) (hg : FB.IsHom FD g) : FA.IsHom FD (f ≫ g) where
  map_mul := by
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hg.map_mul,
      ← Category.assoc, hf.map_mul, Category.assoc]
  map_unit := by rw [← Category.assoc, hf.map_unit, hg.map_unit]
  map_comul := by
    rw [Category.assoc, hg.map_comul, ← Category.assoc, hf.map_comul, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom]
  map_counit := by rw [Category.assoc, hg.map_counit, hf.map_counit]

/-- An isomorphism `e : A ≅ B` is an isomorphism of commutative Frobenius algebras if `e.hom` is a
morphism of commutative Frobenius algebras. -/
abbrev IsIso {A B : C} (FA : CommFrobeniusAlg A) (FB : CommFrobeniusAlg B) (e : A ≅ B) : Prop :=
  FA.IsHom FB e.hom

theorem IsIso.symm {A B : C} {FA : CommFrobeniusAlg A} {FB : CommFrobeniusAlg B} {e : A ≅ B}
    (he : FA.IsIso FB e) : FB.IsIso FA e.symm where
  map_mul := by
    calc
      (e.inv ⊗ₘ e.inv) ≫ FA.mul
        = (e.inv ⊗ₘ e.inv) ≫ FA.mul ≫ e.hom ≫ e.inv := by simp
      _ = (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv := by
            simp only [← Category.assoc, he.map_mul]
      _ = FB.mul ≫ e.inv := by
            rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, e.inv_hom_id,
              id_tensorHom_id, Category.id_comp]
  map_unit := by
    change FB.unit ≫ e.inv = FA.unit
    rw [← he.map_unit, Category.assoc, e.hom_inv_id, Category.comp_id]
  map_comul := by
    calc
      e.inv ≫ FA.comul
        = e.inv ≫ FA.comul ≫ ((e.hom ⊗ₘ e.hom) ≫ (e.inv ⊗ₘ e.inv)) := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id,
              Category.comp_id]
      _ = e.inv ≫ (e.hom ≫ FB.comul) ≫ (e.inv ⊗ₘ e.inv) := by
            rw [← Category.assoc FA.comul, ← he.map_comul, Category.assoc]
      _ = FB.comul ≫ (e.inv ⊗ₘ e.inv) := by
            rw [← Category.assoc, e.inv_hom_id_assoc]
  map_counit := by
    change e.inv ≫ FA.counit = FB.counit
    rw [← he.map_counit, ← Category.assoc, e.inv_hom_id, Category.id_comp]

theorem IsIso.trans {A B D : C} {FA : CommFrobeniusAlg A} {FB : CommFrobeniusAlg B}
    {FD : CommFrobeniusAlg D} {e₁ : A ≅ B} {e₂ : B ≅ D}
    (h₁ : FA.IsIso FB e₁) (h₂ : FB.IsIso FD e₂) : FA.IsIso FD (e₁ ≪≫ e₂) :=
  h₁.comp h₂

theorem IsIso.isSpecial_iff {A B : C} {FA : CommFrobeniusAlg A} {FB : CommFrobeniusAlg B}
    {e : A ≅ B} (he : FA.IsIso FB e) : FA.IsSpecial ↔ FB.IsSpecial := by
  constructor
  · intro hA
    calc
      FB.comul ≫ FB.mul
        = e.inv ≫ (e.hom ≫ FB.comul) ≫ FB.mul := by simp
      _ = e.inv ≫ (FA.comul ≫ (e.hom ⊗ₘ e.hom)) ≫ FB.mul := by rw [he.map_comul]
      _ = e.inv ≫ FA.comul ≫ FA.mul ≫ e.hom := by
            rw [Category.assoc FA.comul, he.map_mul]
      _ = 𝟙 B := by rw [← Category.assoc FA.comul, hA, Category.id_comp, e.inv_hom_id]
  · intro hB
    calc
      FA.comul ≫ FA.mul
        = FA.comul ≫ (FA.mul ≫ e.hom) ≫ e.inv := by simp
      _ = FA.comul ≫ ((e.hom ⊗ₘ e.hom) ≫ FB.mul) ≫ e.inv := by rw [← he.map_mul]
      _ = (FA.comul ≫ (e.hom ⊗ₘ e.hom)) ≫ FB.mul ≫ e.inv := by simp only [Category.assoc]
      _ = (e.hom ≫ FB.comul) ≫ FB.mul ≫ e.inv := by rw [← he.map_comul]
      _ = e.hom ≫ (FB.comul ≫ FB.mul) ≫ e.inv := by simp only [Category.assoc]
      _ = 𝟙 A := by rw [hB, Category.id_comp, e.hom_inv_id]

/-- Transport of a commutative Frobenius algebra along an isomorphism `e : A ≅ B` in `C`. -/
def transport {A B : C} (FB : CommFrobeniusAlg B) (e : A ≅ B) : CommFrobeniusAlg A where
  mul := (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv
  unit := FB.unit ≫ e.inv
  comul := e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)
  counit := e.hom ≫ FB.counit
  mul_assoc := by
    have h1 : (((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv) ▷ A) ≫ (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv =
        ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (FB.mul ▷ B) ≫ FB.mul ≫ e.inv := by
      calc
        (((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv) ▷ A) ≫ (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv
          = ((e.hom ⊗ₘ e.hom) ▷ A) ≫ (FB.mul ▷ A) ≫ (e.inv ▷ A) ≫ (e.hom ▷ A) ≫
              (B ◁ e.hom) ≫ FB.mul ≫ e.inv := by
              simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_def,
                Category.assoc]
        _ = ((e.hom ⊗ₘ e.hom) ▷ A) ≫ (FB.mul ▷ A) ≫ (B ◁ e.hom) ≫ FB.mul ≫ e.inv := by
              rw [← MonoidalCategory.comp_whiskerRight_assoc e.inv e.hom, Iso.inv_hom_id,
                MonoidalCategory.id_whiskerRight, Category.id_comp]
        _ = ((e.hom ⊗ₘ e.hom) ▷ A) ≫ ((B ⊗ B) ◁ e.hom) ≫ (FB.mul ▷ B) ≫ FB.mul ≫ e.inv := by
              rw [MonoidalCategory.whisker_exchange_assoc]
        _ = ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (FB.mul ▷ B) ≫ FB.mul ≫ e.inv := by
              rw [← MonoidalCategory.tensorHom_def_assoc]
    have h2 : (α_ A A A).hom ≫ (A ◁ ((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv)) ≫
        (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv =
        ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (α_ B B B).hom ≫ (B ◁ FB.mul) ≫ FB.mul ≫ e.inv := by
      calc
        (α_ A A A).hom ≫ (A ◁ ((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv)) ≫
              (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv
          = (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom)) ≫ (A ◁ FB.mul) ≫ (A ◁ e.inv) ≫
              (A ◁ e.hom) ≫ (e.hom ▷ B) ≫ FB.mul ≫ e.inv := by
              simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_def',
                Category.assoc]
        _ = (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom)) ≫ (A ◁ FB.mul) ≫ (e.hom ▷ B) ≫
              FB.mul ≫ e.inv := by
              rw [← MonoidalCategory.whiskerLeft_comp_assoc A e.inv e.hom, Iso.inv_hom_id,
                MonoidalCategory.whiskerLeft_id, Category.id_comp]
        _ = (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom)) ≫ (e.hom ▷ (B ⊗ B)) ≫ (B ◁ FB.mul) ≫
              FB.mul ≫ e.inv := by
              rw [← MonoidalCategory.whisker_exchange_assoc]
        _ = (α_ A A A).hom ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ (B ◁ FB.mul) ≫ FB.mul ≫ e.inv := by
              rw [← MonoidalCategory.tensorHom_def'_assoc]
        _ = ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (α_ B B B).hom ≫ (B ◁ FB.mul) ≫ FB.mul ≫ e.inv := by
              rw [← MonoidalCategory.associator_naturality_assoc]
    rw [h1, h2, ← Category.assoc (FB.mul ▷ B), FB.mul_assoc]
    simp only [Category.assoc]
  one_mul := by
    calc
      ((FB.unit ≫ e.inv) ▷ A) ≫ (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv
        = (FB.unit ▷ A) ≫ (e.inv ▷ A) ≫ (e.hom ▷ A) ≫ (B ◁ e.hom) ≫ FB.mul ≫ e.inv := by
            simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_def,
              Category.assoc]
      _ = (FB.unit ▷ A) ≫ (B ◁ e.hom) ≫ FB.mul ≫ e.inv := by
            rw [← MonoidalCategory.comp_whiskerRight_assoc e.inv e.hom, Iso.inv_hom_id,
              MonoidalCategory.id_whiskerRight, Category.id_comp]
      _ = (𝟙_ C ◁ e.hom) ≫ (FB.unit ▷ B) ≫ FB.mul ≫ e.inv := by
            rw [MonoidalCategory.whisker_exchange_assoc]
      _ = (𝟙_ C ◁ e.hom) ≫ (λ_ B).hom ≫ e.inv := by
            rw [← Category.assoc (FB.unit ▷ B), FB.one_mul]
      _ = (λ_ A).hom := by
            rw [MonoidalCategory.leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  mul_one := by
    calc
      (A ◁ (FB.unit ≫ e.inv)) ≫ (e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv
        = (A ◁ FB.unit) ≫ (A ◁ e.inv) ≫ (A ◁ e.hom) ≫ (e.hom ▷ B) ≫ FB.mul ≫ e.inv := by
            simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_def',
              Category.assoc]
      _ = (A ◁ FB.unit) ≫ (e.hom ▷ B) ≫ FB.mul ≫ e.inv := by
            rw [← MonoidalCategory.whiskerLeft_comp_assoc A e.inv e.hom, Iso.inv_hom_id,
              MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = (e.hom ▷ 𝟙_ C) ≫ (B ◁ FB.unit) ≫ FB.mul ≫ e.inv := by
            rw [← MonoidalCategory.whisker_exchange_assoc]
      _ = (e.hom ▷ 𝟙_ C) ≫ (ρ_ B).hom ≫ e.inv := by
            rw [← Category.assoc (B ◁ FB.unit), FB.mul_one]
      _ = (ρ_ A).hom := by
            rw [MonoidalCategory.rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  mul_comm := by
    rw [← BraidedCategory.braiding_naturality_assoc, ← Category.assoc (β_ B B).hom, FB.mul_comm]
  comul_coassoc := by
    have h1 : (e.inv ⊗ₘ e.inv) ≫ ((e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ▷ A) ≫ (α_ A A A).hom =
        (FB.comul ▷ B) ≫ (α_ B B B).hom ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) := by
      calc
        (e.inv ⊗ₘ e.inv) ≫ ((e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ▷ A) ≫ (α_ A A A).hom
          = (B ◁ e.inv) ≫ (e.inv ▷ A) ≫ (e.hom ▷ A) ≫ (FB.comul ▷ A) ≫
              ((e.inv ⊗ₘ e.inv) ▷ A) ≫ (α_ A A A).hom := by
              simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight,
                Category.assoc]
        _ = (B ◁ e.inv) ≫ (FB.comul ▷ A) ≫ ((e.inv ⊗ₘ e.inv) ▷ A) ≫ (α_ A A A).hom := by
              rw [← MonoidalCategory.comp_whiskerRight_assoc e.inv e.hom, Iso.inv_hom_id,
                MonoidalCategory.id_whiskerRight, Category.id_comp]
        _ = (FB.comul ▷ B) ≫ ((B ⊗ B) ◁ e.inv) ≫ ((e.inv ⊗ₘ e.inv) ▷ A) ≫ (α_ A A A).hom := by
              rw [← MonoidalCategory.whisker_exchange_assoc]
        _ = (FB.comul ▷ B) ≫ ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (α_ A A A).hom := by
              rw [← MonoidalCategory.tensorHom_def'_assoc]
        _ = (FB.comul ▷ B) ≫ (α_ B B B).hom ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) := by
              rw [MonoidalCategory.associator_naturality]
    have h2 : (e.inv ⊗ₘ e.inv) ≫ (A ◁ (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv))) =
        (B ◁ FB.comul) ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) := by
      calc
        (e.inv ⊗ₘ e.inv) ≫ (A ◁ (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)))
          = (e.inv ▷ B) ≫ (A ◁ e.inv) ≫ (A ◁ e.hom) ≫ (A ◁ FB.comul) ≫
              (A ◁ (e.inv ⊗ₘ e.inv)) := by
              simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
                Category.assoc]
        _ = (e.inv ▷ B) ≫ (A ◁ FB.comul) ≫ (A ◁ (e.inv ⊗ₘ e.inv)) := by
              rw [← MonoidalCategory.whiskerLeft_comp_assoc A e.inv e.hom, Iso.inv_hom_id,
                MonoidalCategory.whiskerLeft_id, Category.id_comp]
        _ = (B ◁ FB.comul) ≫ (e.inv ▷ (B ⊗ B)) ≫ (A ◁ (e.inv ⊗ₘ e.inv)) := by
              rw [MonoidalCategory.whisker_exchange_assoc]
        _ = (B ◁ FB.comul) ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) := by
              rw [← MonoidalCategory.tensorHom_def]
    calc
      (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ≫
            ((e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ▷ A) ≫ (α_ A A A).hom
        = e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv) ≫
            ((e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ▷ A) ≫ (α_ A A A).hom := by
            simp only [Category.assoc]
      _ = e.hom ≫ (FB.comul ≫ (FB.comul ▷ B) ≫ (α_ B B B).hom) ≫
            (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) := by rw [h1]; simp only [Category.assoc]
      _ = e.hom ≫ (FB.comul ≫ (B ◁ FB.comul)) ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) := by
            rw [FB.comul_coassoc]
      _ = (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ≫
            (A ◁ (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv))) := by
            simp only [Category.assoc, h2]
  counit_comul := by
    calc
      (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ≫ ((e.hom ≫ FB.counit) ▷ A)
        = e.hom ≫ FB.comul ≫ (B ◁ e.inv) ≫ (e.inv ▷ A) ≫ (e.hom ▷ A) ≫ (FB.counit ▷ A) := by
            simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight,
              Category.assoc]
      _ = e.hom ≫ FB.comul ≫ (B ◁ e.inv) ≫ (FB.counit ▷ A) := by
            rw [← MonoidalCategory.comp_whiskerRight_assoc e.inv e.hom, Iso.inv_hom_id,
              MonoidalCategory.id_whiskerRight, Category.id_comp]
      _ = e.hom ≫ (FB.comul ≫ (FB.counit ▷ B)) ≫ (𝟙_ C ◁ e.inv) := by
            rw [Category.assoc FB.comul, MonoidalCategory.whisker_exchange]
      _ = e.hom ≫ (λ_ B).inv ≫ (𝟙_ C ◁ e.inv) := by rw [FB.counit_comul]
      _ = (λ_ A).inv := by
            rw [← MonoidalCategory.leftUnitor_inv_naturality, ← Category.assoc, Iso.hom_inv_id,
              Category.id_comp]
  comul_counit := by
    calc
      (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ≫ (A ◁ (e.hom ≫ FB.counit))
        = e.hom ≫ FB.comul ≫ (e.inv ▷ B) ≫ (A ◁ e.inv) ≫ (A ◁ e.hom) ≫ (A ◁ FB.counit) := by
            simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
              Category.assoc]
      _ = e.hom ≫ FB.comul ≫ (e.inv ▷ B) ≫ (A ◁ FB.counit) := by
            rw [← MonoidalCategory.whiskerLeft_comp_assoc A e.inv e.hom, Iso.inv_hom_id,
              MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = e.hom ≫ (FB.comul ≫ (B ◁ FB.counit)) ≫ (e.inv ▷ 𝟙_ C) := by
            rw [Category.assoc FB.comul, ← MonoidalCategory.whisker_exchange]
      _ = e.hom ≫ (ρ_ B).inv ≫ (e.inv ▷ 𝟙_ C) := by rw [FB.comul_counit]
      _ = (ρ_ A).inv := by
            rw [← MonoidalCategory.rightUnitor_inv_naturality, ← Category.assoc, Iso.hom_inv_id,
              Category.id_comp]
  comul_comm := by
    rw [Category.assoc, Category.assoc, BraidedCategory.braiding_naturality,
      ← Category.assoc FB.comul, FB.comul_comm]
  frobenius_left := by
    have hmid' : (A ◁ (e.inv ⊗ₘ e.inv)) ≫ (α_ A A A).inv ≫ ((e.hom ⊗ₘ e.hom) ▷ A) =
        (e.hom ▷ (B ⊗ B)) ≫ (α_ B B B).inv ≫ ((B ⊗ B) ◁ e.inv) := by
      calc
        (A ◁ (e.inv ⊗ₘ e.inv)) ≫ (α_ A A A).inv ≫ ((e.hom ⊗ₘ e.hom) ▷ A)
          = (e.hom ▷ (B ⊗ B)) ≫ (e.inv ▷ (B ⊗ B)) ≫ (A ◁ (e.inv ⊗ₘ e.inv)) ≫
              (α_ A A A).inv ≫ ((e.hom ⊗ₘ e.hom) ▷ A) := by
              rw [← MonoidalCategory.comp_whiskerRight_assoc e.hom e.inv, Iso.hom_inv_id,
                MonoidalCategory.id_whiskerRight, Category.id_comp]
        _ = (e.hom ▷ (B ⊗ B)) ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫
              (α_ A A A).inv ≫ ((e.hom ⊗ₘ e.hom) ▷ A) := by
              rw [← MonoidalCategory.tensorHom_def_assoc]
        _ = (e.hom ▷ (B ⊗ B)) ≫ (α_ B B B).inv ≫ ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫
              ((e.hom ⊗ₘ e.hom) ▷ A) := by
              rw [MonoidalCategory.associator_inv_naturality_assoc]
        _ = (e.hom ▷ (B ⊗ B)) ≫ (α_ B B B).inv ≫ ((B ⊗ B) ◁ e.inv) := by
              rw [MonoidalCategory.tensorHom_def' (e.inv ⊗ₘ e.inv) e.inv, Category.assoc,
                ← MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_comp_tensorHom,
                Iso.inv_hom_id, id_tensorHom_id, MonoidalCategory.id_whiskerRight,
                Category.comp_id]
    calc
      (A ◁ (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv))) ≫ (α_ A A A).inv ≫
            (((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv) ▷ A)
        = (A ◁ e.hom) ≫ (A ◁ FB.comul) ≫
            ((A ◁ (e.inv ⊗ₘ e.inv)) ≫ (α_ A A A).inv ≫ ((e.hom ⊗ₘ e.hom) ▷ A)) ≫
            (FB.mul ▷ A) ≫ (e.inv ▷ A) := by
            simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
              Category.assoc]
      _ = (A ◁ e.hom) ≫ ((A ◁ FB.comul) ≫ (e.hom ▷ (B ⊗ B))) ≫ (α_ B B B).inv ≫
            (((B ⊗ B) ◁ e.inv) ≫ (FB.mul ▷ A)) ≫ (e.inv ▷ A) := by
            rw [hmid']; simp only [Category.assoc]
      _ = (A ◁ e.hom) ≫ ((e.hom ▷ B) ≫ (B ◁ FB.comul)) ≫ (α_ B B B).inv ≫
            ((FB.mul ▷ B) ≫ (B ◁ e.inv)) ≫ (e.inv ▷ A) := by
            rw [← MonoidalCategory.whisker_exchange e.hom FB.comul,
              ← MonoidalCategory.whisker_exchange FB.mul e.inv]
      _ = (e.hom ⊗ₘ e.hom) ≫ ((B ◁ FB.comul) ≫ (α_ B B B).inv ≫ (FB.mul ▷ B)) ≫
            (e.inv ⊗ₘ e.inv) := by
            simp only [Category.assoc, ← MonoidalCategory.tensorHom_def'_assoc,
              ← MonoidalCategory.tensorHom_def']
      _ = ((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv) ≫ (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) := by
            rw [FB.frobenius_left]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
  frobenius_right := by
    have hmid : ((e.inv ⊗ₘ e.inv) ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom)) =
        ((B ⊗ B) ◁ e.hom) ≫ (α_ B B B).hom ≫ (e.inv ▷ (B ⊗ B)) := by
      calc
        ((e.inv ⊗ₘ e.inv) ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom))
          = ((B ⊗ B) ◁ e.hom) ≫ ((B ⊗ B) ◁ e.inv) ≫ ((e.inv ⊗ₘ e.inv) ▷ A) ≫
              (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom)) := by
              rw [← MonoidalCategory.whiskerLeft_comp_assoc (B ⊗ B) e.hom e.inv, Iso.hom_inv_id,
                MonoidalCategory.whiskerLeft_id, Category.id_comp]
        _ = ((B ⊗ B) ◁ e.hom) ≫ ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫
              (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom)) := by
              rw [← MonoidalCategory.tensorHom_def'_assoc]
        _ = ((B ⊗ B) ◁ e.hom) ≫ (α_ B B B).hom ≫ (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫
              (A ◁ (e.hom ⊗ₘ e.hom)) := by
              rw [MonoidalCategory.associator_naturality_assoc]
        _ = ((B ⊗ B) ◁ e.hom) ≫ (α_ B B B).hom ≫ (e.inv ▷ (B ⊗ B)) := by
              rw [MonoidalCategory.tensorHom_def e.inv (e.inv ⊗ₘ e.inv), Category.assoc,
                ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_comp_tensorHom,
                Iso.inv_hom_id, id_tensorHom_id, MonoidalCategory.whiskerLeft_id,
                Category.comp_id]
    calc
      ((e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ▷ A) ≫ (α_ A A A).hom ≫
            (A ◁ ((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv))
        = (e.hom ▷ A) ≫ (FB.comul ▷ A) ≫
            (((e.inv ⊗ₘ e.inv) ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ (e.hom ⊗ₘ e.hom))) ≫
            (A ◁ FB.mul) ≫ (A ◁ e.inv) := by
            simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
              Category.assoc]
      _ = (e.hom ▷ A) ≫ ((FB.comul ▷ A) ≫ ((B ⊗ B) ◁ e.hom)) ≫ (α_ B B B).hom ≫
            ((e.inv ▷ (B ⊗ B)) ≫ (A ◁ FB.mul)) ≫ (A ◁ e.inv) := by
            rw [hmid]; simp only [Category.assoc]
      _ = (e.hom ▷ A) ≫ ((B ◁ e.hom) ≫ (FB.comul ▷ B)) ≫ (α_ B B B).hom ≫
            ((B ◁ FB.mul) ≫ (e.inv ▷ B)) ≫ (A ◁ e.inv) := by
            rw [MonoidalCategory.whisker_exchange FB.comul e.hom,
              MonoidalCategory.whisker_exchange e.inv FB.mul]
      _ = (e.hom ⊗ₘ e.hom) ≫ ((FB.comul ▷ B) ≫ (α_ B B B).hom ≫ (B ◁ FB.mul)) ≫
            (e.inv ⊗ₘ e.inv) := by
            simp only [Category.assoc, ← MonoidalCategory.tensorHom_def_assoc,
              ← MonoidalCategory.tensorHom_def]
      _ = ((e.hom ⊗ₘ e.hom) ≫ FB.mul ≫ e.inv) ≫ (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) := by
            rw [FB.frobenius_right]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem isIso_transport {A B : C} (FB : CommFrobeniusAlg B) (e : A ≅ B) :
    (FB.transport e).IsIso FB e where
  map_mul := by simp [transport]
  map_unit := by simp [transport]
  map_comul := by
    change e.hom ≫ FB.comul = (e.hom ≫ FB.comul ≫ (e.inv ⊗ₘ e.inv)) ≫ (e.hom ⊗ₘ e.hom)
    rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.inv_hom_id, id_tensorHom_id, Category.comp_id]
  map_counit := rfl

section Functoriality

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]

private lemma δ_braiding (F : C ⥤ D) [F.Braided] (X Y : C) :
    F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := by
  calc
    F.map (β_ X Y).hom ≫ δ F Y X
      = δ F X Y ≫ μ F X Y ≫ F.map (β_ X Y).hom ≫ δ F Y X := by
          rw [Functor.Monoidal.δ_μ_assoc]
    _ = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≫ δ F Y X := by
          rw [← Functor.LaxBraided.braided_assoc]
    _ = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := by
          rw [Functor.Monoidal.μ_δ, Category.comp_id]

/-- Pushforward of a commutative Frobenius algebra along a braided strong monoidal functor `F`. -/
@[expose] noncomputable def map (F : C ⥤ D) [F.Braided] {A : C} (FA : CommFrobeniusAlg A) :
    CommFrobeniusAlg (F.obj A) where
  mul := μ F A A ≫ F.map FA.mul
  unit := ε F ≫ F.map FA.unit
  comul := F.map FA.comul ≫ δ F A A
  counit := F.map FA.counit ≫ η F
  mul_assoc := by
    have h := congrArg F.map FA.mul_assoc
    simp only [F.map_comp] at h
    calc
      ((μ F A A ≫ F.map FA.mul) ▷ F.obj A) ≫ μ F A A ≫ F.map FA.mul
        = (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫ F.map (FA.mul ▷ A) ≫ F.map FA.mul := by
            rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
              ← Functor.LaxMonoidal.μ_natural_left_assoc]
      _ = (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫
            F.map (α_ A A A).hom ≫ F.map (A ◁ FA.mul) ≫ F.map FA.mul := by rw [h]
      _ = (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
            (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (A ◁ FA.mul) ≫ F.map FA.mul := by
            rw [← Functor.LaxMonoidal.associativity_assoc]
      _ = (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
            (F.obj A ◁ (μ F A A ≫ F.map FA.mul)) ≫ μ F A A ≫ F.map FA.mul := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              Functor.LaxMonoidal.μ_natural_right_assoc]
  one_mul := by
    have h := congrArg F.map FA.one_mul
    rw [F.map_comp] at h
    calc
      ((ε F ≫ F.map FA.unit) ▷ F.obj A) ≫ μ F A A ≫ F.map FA.mul
        = (ε F ▷ F.obj A) ≫ μ F (𝟙_ C) A ≫ F.map (FA.unit ▷ A) ≫ F.map FA.mul := by
            rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
              ← Functor.LaxMonoidal.μ_natural_left_assoc]
      _ = (ε F ▷ F.obj A) ≫ μ F (𝟙_ C) A ≫ F.map (λ_ A).hom := by rw [h]
      _ = (λ_ (F.obj A)).hom := by rw [← Functor.LaxMonoidal.left_unitality]
  mul_one := by
    have h := congrArg F.map FA.mul_one
    rw [F.map_comp] at h
    calc
      (F.obj A ◁ (ε F ≫ F.map FA.unit)) ≫ μ F A A ≫ F.map FA.mul
        = (F.obj A ◁ ε F) ≫ μ F A (𝟙_ C) ≫ F.map (A ◁ FA.unit) ≫ F.map FA.mul := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← Functor.LaxMonoidal.μ_natural_right_assoc]
      _ = (F.obj A ◁ ε F) ≫ μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom := by rw [h]
      _ = (ρ_ (F.obj A)).hom := by rw [← Functor.LaxMonoidal.right_unitality]
  mul_comm := by
    rw [← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc, ← F.map_comp, FA.mul_comm]
  comul_coassoc := by
    have h := congrArg F.map FA.comul_coassoc
    simp only [F.map_comp] at h
    calc
      (F.map FA.comul ≫ δ F A A) ≫ ((F.map FA.comul ≫ δ F A A) ▷ F.obj A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).hom
        = F.map FA.comul ≫ F.map (FA.comul ▷ A) ≫ δ F (A ⊗ A) A ≫
            (δ F A A ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom := by
            simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
              Functor.OplaxMonoidal.δ_natural_left_assoc]
      _ = F.map FA.comul ≫ F.map (FA.comul ▷ A) ≫ F.map (α_ A A A).hom ≫
            δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) := by
            rw [Functor.OplaxMonoidal.associativity]
      _ = F.map FA.comul ≫ F.map (A ◁ FA.comul) ≫ δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) := by
            simp only [← Category.assoc, h]
      _ = (F.map FA.comul ≫ δ F A A) ≫ (F.obj A ◁ (F.map FA.comul ≫ δ F A A)) := by
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← Functor.OplaxMonoidal.δ_natural_right_assoc]
  counit_comul := by
    have h := congrArg F.map FA.counit_comul
    rw [F.map_comp] at h
    calc
      (F.map FA.comul ≫ δ F A A) ≫ ((F.map FA.counit ≫ η F) ▷ F.obj A)
        = F.map FA.comul ≫ F.map (FA.counit ▷ A) ≫ δ F (𝟙_ C) A ≫ (η F ▷ F.obj A) := by
            simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
              Functor.OplaxMonoidal.δ_natural_left_assoc]
      _ = F.map (λ_ A).inv ≫ δ F (𝟙_ C) A ≫ (η F ▷ F.obj A) := by
            rw [← Category.assoc (F.map FA.comul), h]
      _ = (λ_ (F.obj A)).inv := by
            rw [← Functor.OplaxMonoidal.left_unitality]
  comul_counit := by
    have h := congrArg F.map FA.comul_counit
    rw [F.map_comp] at h
    calc
      (F.map FA.comul ≫ δ F A A) ≫ (F.obj A ◁ (F.map FA.counit ≫ η F))
        = F.map FA.comul ≫ F.map (A ◁ FA.counit) ≫ δ F A (𝟙_ C) ≫ (F.obj A ◁ η F) := by
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              Functor.OplaxMonoidal.δ_natural_right_assoc]
      _ = F.map (ρ_ A).inv ≫ δ F A (𝟙_ C) ≫ (F.obj A ◁ η F) := by
            rw [← Category.assoc (F.map FA.comul), h]
      _ = (ρ_ (F.obj A)).inv := by
            rw [← Functor.OplaxMonoidal.right_unitality]
  comul_comm := by
    rw [Category.assoc, ← δ_braiding, ← F.map_comp_assoc, FA.comul_comm]
  frobenius_left := by
    have h := congrArg F.map FA.frobenius_left
    simp only [F.map_comp] at h
    calc
      (F.obj A ◁ (F.map FA.comul ≫ δ F A A)) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
            ((μ F A A ≫ F.map FA.mul) ▷ F.obj A)
        = (F.obj A ◁ F.map FA.comul) ≫ (F.obj A ◁ δ F A A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫ (μ F A A ▷ F.obj A) ≫
            (F.map FA.mul ▷ F.obj A) := by
            simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
              Category.assoc]
      _ = μ F A A ≫ δ F A A ≫ (F.obj A ◁ F.map FA.comul) ≫ (F.obj A ◁ δ F A A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫ (μ F A A ▷ F.obj A) ≫
            (F.map FA.mul ▷ F.obj A) := by
            rw [Functor.Monoidal.μ_δ_assoc]
      _ = μ F A A ≫ F.map (A ◁ FA.comul) ≫ δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫ (μ F A A ▷ F.obj A) ≫
            (F.map FA.mul ▷ F.obj A) := by
            rw [Functor.OplaxMonoidal.δ_natural_right_assoc]
      _ = μ F A A ≫ F.map (A ◁ FA.comul) ≫ F.map (α_ A A A).inv ≫
            δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) ≫ (μ F A A ▷ F.obj A) ≫
            (F.map FA.mul ▷ F.obj A) := by
            rw [Functor.OplaxMonoidal.associativity_inv_assoc]
      _ = μ F A A ≫ F.map (A ◁ FA.comul) ≫ F.map (α_ A A A).inv ≫
            F.map (FA.mul ▷ A) ≫ δ F A A := by
            rw [← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.δ_μ,
              MonoidalCategory.id_whiskerRight, Category.id_comp,
              Functor.OplaxMonoidal.δ_natural_left]
      _ = (μ F A A ≫ F.map FA.mul) ≫ F.map FA.comul ≫ δ F A A := by
            simp only [← Category.assoc] at h ⊢
            rw [Category.assoc (μ F A A), Category.assoc (μ F A A), h]
            simp only [Category.assoc]
  frobenius_right := by
    have h := congrArg F.map FA.frobenius_right
    simp only [F.map_comp] at h
    calc
      ((F.map FA.comul ≫ δ F A A) ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
            (F.obj A ◁ (μ F A A ≫ F.map FA.mul))
        = (F.map FA.comul ▷ F.obj A) ≫ (δ F A A ▷ F.obj A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ (F.obj A ◁ μ F A A) ≫
            (F.obj A ◁ F.map FA.mul) := by
            simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
              Category.assoc]
      _ = μ F A A ≫ δ F A A ≫ (F.map FA.comul ▷ F.obj A) ≫ (δ F A A ▷ F.obj A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ (F.obj A ◁ μ F A A) ≫
            (F.obj A ◁ F.map FA.mul) := by
            rw [Functor.Monoidal.μ_δ_assoc]
      _ = μ F A A ≫ F.map (FA.comul ▷ A) ≫ δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ (F.obj A ◁ μ F A A) ≫
            (F.obj A ◁ F.map FA.mul) := by
            rw [Functor.OplaxMonoidal.δ_natural_left_assoc]
      _ = μ F A A ≫ F.map (FA.comul ▷ A) ≫ F.map (α_ A A A).hom ≫
            δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) ≫ (F.obj A ◁ μ F A A) ≫
            (F.obj A ◁ F.map FA.mul) := by
            rw [Functor.OplaxMonoidal.associativity_assoc]
      _ = μ F A A ≫ F.map (FA.comul ▷ A) ≫ F.map (α_ A A A).hom ≫
            F.map (A ◁ FA.mul) ≫ δ F A A := by
            rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ,
              MonoidalCategory.whiskerLeft_id, Category.id_comp,
              Functor.OplaxMonoidal.δ_natural_right]
      _ = (μ F A A ≫ F.map FA.mul) ≫ F.map FA.comul ≫ δ F A A := by
            simp only [← Category.assoc] at h ⊢
            rw [Category.assoc (μ F A A), Category.assoc (μ F A A), h]
            simp only [Category.assoc]

@[simp]
theorem map_mul (F : C ⥤ D) [F.Braided] {A : C} (FA : CommFrobeniusAlg A) :
    (FA.map F).mul = μ F A A ≫ F.map FA.mul := by rfl

@[simp]
theorem map_unit (F : C ⥤ D) [F.Braided] {A : C} (FA : CommFrobeniusAlg A) :
    (FA.map F).unit = ε F ≫ F.map FA.unit := by rfl

@[simp]
theorem map_comul (F : C ⥤ D) [F.Braided] {A : C} (FA : CommFrobeniusAlg A) :
    (FA.map F).comul = F.map FA.comul ≫ δ F A A := by rfl

@[simp]
theorem map_counit (F : C ⥤ D) [F.Braided] {A : C} (FA : CommFrobeniusAlg A) :
    (FA.map F).counit = F.map FA.counit ≫ η F := by rfl

theorem IsSpecial.map (F : C ⥤ D) [F.Braided] {A : C} {FA : CommFrobeniusAlg A}
    (hA : FA.IsSpecial) : (FA.map F).IsSpecial := by
  change (F.map FA.comul ≫ δ F A A) ≫ (μ F A A ≫ F.map FA.mul) = 𝟙 (F.obj A)
  rw [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, hA, F.map_id]

theorem IsHom.map (F : C ⥤ D) [F.Braided] {A B : C} {FA : CommFrobeniusAlg A}
    {FB : CommFrobeniusAlg B} {f : A ⟶ B} (hf : FA.IsHom FB f) :
    (FA.map F).IsHom (FB.map F) (F.map f) where
  map_mul := by
    change (F.map f ⊗ₘ F.map f) ≫ μ F B B ≫ F.map FB.mul = (μ F A A ≫ F.map FA.mul) ≫ F.map f
    rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← F.map_comp, hf.map_mul,
      F.map_comp]
  map_unit := by
    change (ε F ≫ F.map FA.unit) ≫ F.map f = ε F ≫ F.map FB.unit
    rw [Category.assoc, ← F.map_comp, hf.map_unit]
  map_comul := by
    change F.map f ≫ F.map FB.comul ≫ δ F B B = (F.map FA.comul ≫ δ F A A) ≫ (F.map f ⊗ₘ F.map f)
    rw [Category.assoc, Functor.OplaxMonoidal.δ_natural, ← F.map_comp_assoc, hf.map_comul,
      F.map_comp_assoc]
  map_counit := by
    change F.map f ≫ F.map FB.counit ≫ η F = F.map FA.counit ≫ η F
    rw [← F.map_comp_assoc, hf.map_counit]

/-- Pushing forward a commutative Frobenius algebra along `F ⋙ G` agrees with pushing forward
along `F` and then `G` via the identity isomorphism. -/
theorem isIso_map_comp {E : Type*} [Category* E] [MonoidalCategory E] [SymmetricCategory E]
    (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided] {A : C} (FA : CommFrobeniusAlg A) :
    (FA.map (F ⋙ G)).IsIso ((FA.map F).map G) (Iso.refl (G.obj (F.obj A))) where
  map_mul := by
    simp [Functor.LaxMonoidal.comp_μ, Category.assoc]
  map_unit := by
    simp [Functor.LaxMonoidal.comp_ε, Category.assoc]
  map_comul := by
    simp [Functor.OplaxMonoidal.comp_δ, Category.assoc]
  map_counit := by
    simp [Functor.OplaxMonoidal.comp_η, Category.assoc]

theorem IsIso.comp_map {E : Type*} [Category* E] [MonoidalCategory E] [SymmetricCategory E]
    (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]
    {A : C} {FA : CommFrobeniusAlg A} {B : E} {FB : CommFrobeniusAlg B}
    {e : (F ⋙ G).obj A ≅ B} (he : ((FA.map F).map G).IsIso FB e) :
    (FA.map (F ⋙ G)).IsIso FB e := by
  simpa [IsIso] using (isIso_map_comp F G FA).trans he

/-- Reflecting a commutative Frobenius algebra structure from `F.obj A` to `A` along a fully
faithful braided strong monoidal functor `F : C ⥤ D`. -/
noncomputable def reflectOfFullFaithful (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]
    {A : C} (FA : CommFrobeniusAlg (F.obj A)) : CommFrobeniusAlg A where
  mul := F.preimage (δ F A A ≫ FA.mul)
  unit := F.preimage (η F ≫ FA.unit)
  comul := F.preimage (FA.comul ≫ μ F A A)
  counit := F.preimage (FA.counit ≫ ε F)
  mul_assoc := by
    apply F.map_injective
    have hpreR : ∀ (f : A ⊗ A ⟶ A),
        F.map (f ▷ A) = δ F (A ⊗ A) A ≫ (F.map f ▷ F.obj A) ≫ μ F A A := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    have hpreL : ∀ (f : A ⊗ A ⟶ A),
        F.map (A ◁ f) = δ F A (A ⊗ A) ≫ (F.obj A ◁ F.map f) ≫ μ F A A := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    simp only [F.map_comp, hpreR, hpreL, F.map_preimage, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [FA.mul_assoc]
    calc
      δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ (F.obj A ◁ FA.mul) ≫ FA.mul
        = (δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) ≫
            (α_ (F.obj A) (F.obj A) (F.obj A)).hom) ≫ (F.obj A ◁ FA.mul) ≫ FA.mul := by
            simp only [Category.assoc]
      _ = (F.map (α_ A A A).hom ≫ δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A)) ≫
            (F.obj A ◁ FA.mul) ≫ FA.mul := by
            rw [Functor.OplaxMonoidal.associativity]
      _ = F.map (α_ A A A).hom ≫ δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) ≫
            (F.obj A ◁ FA.mul) ≫ FA.mul := by
            simp only [Category.assoc]
  one_mul := by
    apply F.map_injective
    have hpre : F.map (F.preimage (η F ≫ FA.unit) ▷ A) =
        δ F (𝟙_ C) A ≫ ((η F ≫ FA.unit) ▷ F.obj A) ≫ μ F A A := by
      have h := Functor.OplaxMonoidal.δ_natural_left F (F.preimage (η F ≫ FA.unit)) A
      rw [F.map_preimage] at h
      rw [← Category.comp_id (F.map _), ← Functor.Monoidal.δ_μ F A A, ← Category.assoc, ← h,
        Category.assoc]
    rw [F.map_comp, hpre, F.map_preimage, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, MonoidalCategory.comp_whiskerRight, Category.assoc, FA.one_mul,
      Functor.OplaxMonoidal.left_unitality_hom]
  mul_one := by
    apply F.map_injective
    have hpre : F.map (A ◁ F.preimage (η F ≫ FA.unit)) =
        δ F A (𝟙_ C) ≫ (F.obj A ◁ (η F ≫ FA.unit)) ≫ μ F A A := by
      have h := Functor.OplaxMonoidal.δ_natural_right F A (F.preimage (η F ≫ FA.unit))
      rw [F.map_preimage] at h
      rw [← Category.comp_id (F.map _), ← Functor.Monoidal.δ_μ F A A, ← Category.assoc, ← h,
        Category.assoc]
    rw [F.map_comp, hpre, F.map_preimage, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, FA.mul_one,
      Functor.OplaxMonoidal.right_unitality_hom]
  mul_comm := by
    apply F.map_injective
    rw [F.map_comp, F.map_preimage, ← Category.assoc, δ_braiding, Category.assoc, FA.mul_comm]
  comul_coassoc := by
    apply F.map_injective
    have hpreR : ∀ (f : A ⟶ A ⊗ A),
        F.map (f ▷ A) = δ F A A ≫ (F.map f ▷ F.obj A) ≫ μ F (A ⊗ A) A := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    have hpreL : ∀ (f : A ⟶ A ⊗ A),
        F.map (A ◁ f) = δ F A A ≫ (F.obj A ◁ F.map f) ≫ μ F A (A ⊗ A) := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    simp only [F.map_comp, hpreR, hpreL, F.map_preimage, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    calc
      FA.comul ≫ (FA.comul ▷ F.obj A) ≫ (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫
            F.map (α_ A A A).hom
        = FA.comul ≫ (FA.comul ▷ F.obj A) ≫ ((μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫
            F.map (α_ A A A).hom) := rfl
      _ = FA.comul ≫ (FA.comul ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
            (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) := by
            rw [← Functor.LaxMonoidal.associativity]
      _ = (FA.comul ≫ (FA.comul ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom) ≫
            (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) := by simp only [Category.assoc]
      _ = FA.comul ≫ (F.obj A ◁ FA.comul) ≫ (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) := by
            rw [FA.comul_coassoc, Category.assoc]
  counit_comul := by
    apply F.map_injective
    have hpre : F.map (F.preimage (FA.counit ≫ ε F) ▷ A) =
        δ F A A ≫ ((FA.counit ≫ ε F) ▷ F.obj A) ≫ μ F (𝟙_ C) A := by
      have h := Functor.OplaxMonoidal.δ_natural_left F (F.preimage (FA.counit ≫ ε F)) A
      rw [F.map_preimage] at h
      rw [← Category.comp_id (F.map _), ← Functor.Monoidal.δ_μ F (𝟙_ C) A, ← Category.assoc, ← h,
        Category.assoc]
    rw [F.map_comp, hpre, F.map_preimage, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      MonoidalCategory.comp_whiskerRight, Category.assoc, ← Category.assoc FA.comul,
      FA.counit_comul, ← Functor.LaxMonoidal.left_unitality_inv]
  comul_counit := by
    apply F.map_injective
    have hpre : F.map (A ◁ F.preimage (FA.counit ≫ ε F)) =
        δ F A A ≫ (F.obj A ◁ (FA.counit ≫ ε F)) ≫ μ F A (𝟙_ C) := by
      have h := Functor.OplaxMonoidal.δ_natural_right F A (F.preimage (FA.counit ≫ ε F))
      rw [F.map_preimage] at h
      rw [← Category.comp_id (F.map _), ← Functor.Monoidal.δ_μ F A (𝟙_ C), ← Category.assoc, ← h,
        Category.assoc]
    rw [F.map_comp, hpre, F.map_preimage, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc FA.comul,
      FA.comul_counit, ← Functor.LaxMonoidal.right_unitality_inv]
  comul_comm := by
    apply F.map_injective
    rw [F.map_comp, F.map_preimage, Category.assoc, Functor.LaxBraided.braided,
      ← Category.assoc FA.comul, FA.comul_comm]
  frobenius_left := by
    apply F.map_injective
    have hpreR : ∀ (f : A ⊗ A ⟶ A),
        F.map (f ▷ A) = δ F (A ⊗ A) A ≫ (F.map f ▷ F.obj A) ≫ μ F A A := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    have hpreL : ∀ (f : A ⟶ A ⊗ A),
        F.map (A ◁ f) = δ F A A ≫ (F.obj A ◁ F.map f) ≫ μ F A (A ⊗ A) := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    have hassoc_inv : (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv ≫
        δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) = (α_ (F.obj A) (F.obj A) (F.obj A)).inv := by
      have h1 : (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv =
          (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫ (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A := by
        rw [Iso.eq_inv_comp]
        calc
          (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
                (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv
            = ((α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
                (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A)) ≫ F.map (α_ A A A).inv := by
                simp only [Category.assoc]
          _ = ((μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫ F.map (α_ A A A).hom) ≫
                F.map (α_ A A A).inv := by
                rw [← Functor.LaxMonoidal.associativity]
          _ = (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A := by
                rw [Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
                  Category.comp_id]
      calc
        (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv ≫
              δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A)
          = ((F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv) ≫
              δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) := by simp only [Category.assoc]
        _ = (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫ (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫
              δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) := by rw [h1]; simp only [Category.assoc]
        _ = (α_ (F.obj A) (F.obj A) (F.obj A)).inv := by
              simp only [Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.comp_whiskerRight,
                Functor.Monoidal.μ_δ, MonoidalCategory.id_whiskerRight, Category.comp_id]
    simp only [F.map_comp, hpreR, hpreL, F.map_preimage, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    calc
      δ F A A ≫ (F.obj A ◁ FA.comul) ≫ (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫
            F.map (α_ A A A).inv ≫ δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A) ≫
            (FA.mul ▷ F.obj A) ≫ μ F A A
        = δ F A A ≫ (F.obj A ◁ FA.comul) ≫
            ((F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv ≫
              δ F (A ⊗ A) A ≫ (δ F A A ▷ F.obj A)) ≫ (FA.mul ▷ F.obj A) ≫ μ F A A := by
            simp only [Category.assoc]
      _ = δ F A A ≫ ((F.obj A ◁ FA.comul) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
            (FA.mul ▷ F.obj A)) ≫ μ F A A := by
            rw [hassoc_inv]; simp only [Category.assoc]
      _ = δ F A A ≫ FA.mul ≫ FA.comul ≫ μ F A A := by
            rw [FA.frobenius_left]; simp only [Category.assoc]
  frobenius_right := by
    apply F.map_injective
    have hpreR : ∀ (f : A ⟶ A ⊗ A),
        F.map (f ▷ A) = δ F A A ≫ (F.map f ▷ F.obj A) ≫ μ F (A ⊗ A) A := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    have hpreL : ∀ (f : A ⊗ A ⟶ A),
        F.map (A ◁ f) = δ F A (A ⊗ A) ≫ (F.obj A ◁ F.map f) ≫ μ F A A := fun f ↦ by
      rw [Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    have hassoc : (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫ F.map (α_ A A A).hom ≫
        δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) = (α_ (F.obj A) (F.obj A) (F.obj A)).hom := by
      calc
        (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫ F.map (α_ A A A).hom ≫
              δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A)
          = (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ (F.obj A ◁ μ F A A) ≫ μ F A (A ⊗ A) ≫
              δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) := by
              rw [← Functor.LaxMonoidal.associativity_assoc]
        _ = (α_ (F.obj A) (F.obj A) (F.obj A)).hom := by
              simp only [Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp,
                Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    simp only [F.map_comp, hpreR, hpreL, F.map_preimage, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    calc
      δ F A A ≫ (FA.comul ▷ F.obj A) ≫ (μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫
            F.map (α_ A A A).hom ≫ δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A) ≫
            (F.obj A ◁ FA.mul) ≫ μ F A A
        = δ F A A ≫ (FA.comul ▷ F.obj A) ≫
            ((μ F A A ▷ F.obj A) ≫ μ F (A ⊗ A) A ≫ F.map (α_ A A A).hom ≫
              δ F A (A ⊗ A) ≫ (F.obj A ◁ δ F A A)) ≫ (F.obj A ◁ FA.mul) ≫ μ F A A := by
            simp only [Category.assoc]
      _ = δ F A A ≫ ((FA.comul ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
            (F.obj A ◁ FA.mul)) ≫ μ F A A := by
            rw [hassoc]; simp only [Category.assoc]
      _ = δ F A A ≫ FA.mul ≫ FA.comul ≫ μ F A A := by
            rw [FA.frobenius_right]; simp only [Category.assoc]

theorem map_reflectOfFullFaithful_eq (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]
    {A : C} (FA : CommFrobeniusAlg (F.obj A)) :
    (FA.reflectOfFullFaithful F).map F = FA := by
  cases FA with
  | mk mul unit comul counit _ _ _ _ _ _ _ _ _ _ =>
    simp only [map, reflectOfFullFaithful, F.map_preimage]
    congr 1
    · rw [Functor.Monoidal.μ_δ_assoc]
    · rw [Functor.Monoidal.ε_η_assoc]
    · rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    · rw [Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]

/-- Pulling back a commutative Frobenius algebra structure on `B : D` along a fully faithful
braided strong monoidal functor `F : C ⥤ D` and an isomorphism `e : F.obj A ≅ B`. -/
noncomputable def pullbackOfFullFaithful (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]
    {A : C} {B : D} (FB : CommFrobeniusAlg B) (e : F.obj A ≅ B) :
    CommFrobeniusAlg A :=
  (FB.transport e).reflectOfFullFaithful F

/-- The isomorphism `e : F.obj A ≅ B` is an isomorphism of commutative Frobenius algebras from
`((FB.pullbackOfFullFaithful F e).map F)` to `FB`. -/
theorem isIso_pullbackOfFullFaithful (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]
    {A : C} {B : D} (FB : CommFrobeniusAlg B) (e : F.obj A ≅ B) :
    ((FB.pullbackOfFullFaithful F e).map F).IsIso FB e := by
  rw [pullbackOfFullFaithful, map_reflectOfFullFaithful_eq]
  exact isIso_transport FB e

theorem isSpecial_pullbackOfFullFaithful (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]
    {A : C} {B : D} {FB : CommFrobeniusAlg B} (e : F.obj A ≅ B) (hB : FB.IsSpecial) :
    (FB.pullbackOfFullFaithful F e).IsSpecial := by
  have hmap : ((FB.pullbackOfFullFaithful F e).map F).IsSpecial :=
    (isIso_pullbackOfFullFaithful F FB e).isSpecial_iff.mpr hB
  apply F.map_injective
  rw [F.map_comp, F.map_id]
  have h1 : (F.map (FB.pullbackOfFullFaithful F e).comul ≫ δ F A A) ≫
      (μ F A A ≫ F.map (FB.pullbackOfFullFaithful F e).mul) = 𝟙 (F.obj A) := hmap
  simpa [Category.assoc, Functor.Monoidal.δ_μ_assoc] using h1

end Functoriality

end CommFrobeniusAlg

end CommFrobeniusAlg

end CategoryTheory

/-! ### 2. Permutation Coordinate Frobenius Algebra in `FDRep k (Equiv.Perm S)` -/

namespace FDRep

/-- Linear maps out of `S → k` are determined on the standard basis `Pi.single s 1`. -/
theorem pi_single_ext {k : Type u} [Field k] {S : Type*} [Finite S] [DecidableEq S]
    {M : Type*} [AddCommMonoid M] [Module k M]
    {L₁ L₂ : (S → k) →ₗ[k] M} (h : ∀ s : S, L₁ (Pi.single s 1) = L₂ (Pi.single s 1)) :
    L₁ = L₂ := by
  have _ : Fintype S := Fintype.ofFinite S
  apply LinearMap.ext
  intro f
  have hf : f = ∑ s : S, f s • Pi.single s (1 : k) := by
    ext t
    simp [Pi.single_apply]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp [map_sum, map_smul, h]

section PermFrobenius

variable (k : Type u) [Field k] (S : Type u) [Fintype S] [DecidableEq S]

/-- The permutation representation of `Equiv.Perm S` on `S → k`, acting by
`(σ • f)(t) = f(σ⁻¹ t)` (so `σ • Pi.single s 1 = Pi.single (σ s) 1`). -/
@[expose] def permRepresentation : Representation k (Equiv.Perm S) (S → k) where
  toFun σ :=
    { toFun := fun f t ↦ f (σ⁻¹ t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f t; rfl
  map_mul' σ τ := by ext f t; simp [mul_inv_rev]

@[simp]
theorem permRepresentation_apply (σ : Equiv.Perm S) (f : S → k) (t : S) :
    permRepresentation k S σ f t = f (σ⁻¹ t) :=
  rfl

@[simp]
theorem permRepresentation_single (σ : Equiv.Perm S) (s : S) (c : k) :
    permRepresentation k S σ (Pi.single s c) = Pi.single (σ s) c := by
  ext t
  simp only [permRepresentation_apply, Pi.single_apply]
  by_cases h : t = σ s
  · subst h; simp
  · have h' : σ.symm t ≠ s := fun heq ↦ h (by simpa using congrArg σ heq)
    simp [h, h']

/-- The permutation coordinate object `k^S` in `FDRep k (Equiv.Perm S)`. -/
noncomputable abbrev permRep : FDRep.{u} k (Equiv.Perm S) :=
  FDRep.of (permRepresentation k S)

/-- Coordinate multiplication linear map `(S → k) ⊗ (S → k) →ₗ[k] (S → k)`. -/
@[expose] noncomputable def permMulLinear : ((S → k) ⊗[k] (S → k)) →ₗ[k] (S → k) :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g t ↦ f t * g t
          map_add' := fun g₁ g₂ ↦ by ext t; exact mul_add (f t) (g₁ t) (g₂ t)
          map_smul' := fun c g ↦ by ext t; change f t * (c * g t) = c * (f t * g t); ring }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g; ext t; exact add_mul (f₁ t) (f₂ t) (g t)
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro g; ext t; exact mul_assoc c (f t) (g t) }

omit [Fintype S] [DecidableEq S] in
@[simp]
theorem permMulLinear_tmul (f g : S → k) :
    permMulLinear k S (f ⊗ₜ[k] g) = fun t ↦ f t * g t :=
  rfl

/-- Coordinate multiplication `(f ⊗ g) ↦ f * g` in `FDRep k (Equiv.Perm S)`. -/
@[expose] noncomputable def permMul : permRep k S ⊗ permRep k S ⟶ permRep k S where
  hom := FGModuleCat.ofHom (permMulLinear k S)
  comm σ := by
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun f g ↦ ?_
    ext t
    change permMulLinear k S (permRepresentation k S σ f ⊗ₜ[k] permRepresentation k S σ g) t =
      permRepresentation k S σ (permMulLinear k S (f ⊗ₜ[k] g)) t
    simp [permMulLinear_tmul]

/-- Unit linear map `k →ₗ[k] (S → k)`, `c ↦ const c`. -/
@[expose] noncomputable def permUnitLinear : k →ₗ[k] (S → k) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype S] [DecidableEq S] in
@[simp]
theorem permUnitLinear_apply (c : k) (t : S) :
    permUnitLinear k S c t = c :=
  rfl

/-- Unit `1 ↦ (fun _ ↦ 1)` in `FDRep k (Equiv.Perm S)`. -/
@[expose] noncomputable def permUnit : 𝟙_ (FDRep.{u} k (Equiv.Perm S)) ⟶ permRep k S where
  hom := FGModuleCat.ofHom (permUnitLinear k S)
  comm σ := by
    apply FGModuleCat.hom_ext
    ext1
    ext t
    change permUnitLinear k S (1 : k) t = permRepresentation k S σ (permUnitLinear k S 1) t
    rfl

/-- Diagonal comultiplication linear map `(S → k) →ₗ[k] (S → k) ⊗ (S → k)`. -/
@[expose] noncomputable def permComulLinear : (S → k) →ₗ[k] ((S → k) ⊗[k] (S → k)) where
  toFun f := ∑ s : S, f s • (Pi.single s (1 : k) ⊗ₜ[k] Pi.single s (1 : k))
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

@[simp]
theorem permComulLinear_single (s : S) :
    permComulLinear k S (Pi.single s (1 : k)) =
      Pi.single s (1 : k) ⊗ₜ[k] Pi.single s (1 : k) := by
  change ∑ t : S, (Pi.single s (1 : k) : S → k) t •
      (Pi.single t (1 : k) ⊗ₜ[k] Pi.single t (1 : k)) = _
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht, zero_smul]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Diagonal comultiplication `Pi.single s 1 ↦ Pi.single s 1 ⊗ Pi.single s 1` in
`FDRep k (Equiv.Perm S)`. -/
@[expose] noncomputable def permComul : permRep k S ⟶ permRep k S ⊗ permRep k S where
  hom := FGModuleCat.ofHom (permComulLinear k S)
  comm σ := by
    apply FGModuleCat.hom_ext
    refine pi_single_ext fun s ↦ ?_
    change permComulLinear k S (permRepresentation k S σ (Pi.single s (1 : k))) =
      TensorProduct.map (permRepresentation k S σ) (permRepresentation k S σ)
        (permComulLinear k S (Pi.single s (1 : k)))
    rw [permRepresentation_single, permComulLinear_single, permComulLinear_single,
      TensorProduct.map_tmul, permRepresentation_single]

/-- Counit linear map `(S → k) →ₗ[k] k`, `f ↦ ∑ s, f s`. -/
@[expose] noncomputable def permCounitLinear : (S → k) →ₗ[k] k where
  toFun f := ∑ s : S, f s
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

@[simp]
theorem permCounitLinear_single (s : S) :
    permCounitLinear k S (Pi.single s (1 : k)) = 1 := by
  change ∑ t : S, (Pi.single s (1 : k) : S → k) t = 1
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht; simp [Pi.single_eq_of_ne ht]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Counit `f ↦ ∑ s, f s` in `FDRep k (Equiv.Perm S)`. -/
@[expose] noncomputable def permCounit : permRep k S ⟶ 𝟙_ (FDRep.{u} k (Equiv.Perm S)) where
  hom := FGModuleCat.ofHom (permCounitLinear k S)
  comm σ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change ∑ s : S, f (σ⁻¹ s) = ∑ s : S, f s
    exact Equiv.sum_comp σ⁻¹ f

/-- The canonical commutative Frobenius algebra structure on `permRep k S` in
`FDRep k (Equiv.Perm S)`. -/
noncomputable def permFrobeniusAlg : CommFrobeniusAlg (permRep k S) where
  mul := permMul k S
  unit := permUnit k S
  comul := permComul k S
  counit := permCounit k S
  mul_assoc := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext_threefold fun f g h ↦ ?_
    ext t
    change permMulLinear k S (permMulLinear k S (f ⊗ₜ[k] g) ⊗ₜ[k] h) t =
      permMulLinear k S (f ⊗ₜ[k] permMulLinear k S (g ⊗ₜ[k] h)) t
    simp only [permMulLinear_tmul]
    exact mul_assoc (f t) (g t) (h t)
  one_mul := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun c f ↦ ?_
    ext t
    change permMulLinear k S (permUnitLinear k S c ⊗ₜ[k] f) t = c * f t
    simp [permMulLinear_tmul, permUnitLinear_apply]
  mul_one := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun f c ↦ ?_
    ext t
    change permMulLinear k S (f ⊗ₜ[k] permUnitLinear k S c) t = c * f t
    simp only [permMulLinear_tmul, permUnitLinear_apply]
    exact mul_comm (f t) c
  mul_comm := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun f g ↦ ?_
    ext t
    change permMulLinear k S (g ⊗ₜ[k] f) t = permMulLinear k S (f ⊗ₜ[k] g) t
    simp only [permMulLinear_tmul]
    exact mul_comm (g t) (f t)
  comul_coassoc := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine pi_single_ext fun s ↦ ?_
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      Action.whiskerRight_hom, Action.whiskerLeft_hom, Action.associator_hom_hom]
    change (TensorProduct.assoc k (S → k) (S → k) (S → k))
        ((TensorProduct.map (permComulLinear k S) LinearMap.id)
          (permComulLinear k S (Pi.single s 1))) =
      (TensorProduct.map LinearMap.id (permComulLinear k S))
        (permComulLinear k S (Pi.single s 1))
    simp [permComulLinear_single]
  counit_comul := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine pi_single_ext fun s ↦ ?_
    change (TensorProduct.map (permCounitLinear k S) LinearMap.id)
        (permComulLinear k S (Pi.single s 1)) =
      (1 : k) ⊗ₜ[k] Pi.single s (1 : k)
    simp [permComulLinear_single, permCounitLinear_single]
  comul_counit := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine pi_single_ext fun s ↦ ?_
    change (TensorProduct.map LinearMap.id (permCounitLinear k S))
        (permComulLinear k S (Pi.single s 1)) =
      Pi.single s (1 : k) ⊗ₜ[k] (1 : k)
    simp [permComulLinear_single, permCounitLinear_single]
  comul_comm := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine pi_single_ext fun s ↦ ?_
    change (TensorProduct.comm k (S → k) (S → k)) (permComulLinear k S (Pi.single s 1)) =
      permComulLinear k S (Pi.single s 1)
    simp [permComulLinear_single]
  frobenius_left := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun (f g : S → k) ↦ ?_
    have hf : f = ∑ s : S, f s • Pi.single s (1 : k) := by ext t; simp [Pi.single_apply]
    have hg : g = ∑ s : S, g s • Pi.single s (1 : k) := by ext t; simp [Pi.single_apply]
    have hbasis : ∀ s₁ s₂ : S,
        (TensorProduct.map (permMulLinear k S) LinearMap.id)
          ((TensorProduct.assoc k (S → k) (S → k) (S → k)).symm
            ((TensorProduct.map LinearMap.id (permComulLinear k S))
              (Pi.single s₁ 1 ⊗ₜ[k] Pi.single s₂ 1))) =
        permComulLinear k S (permMulLinear k S (Pi.single s₁ 1 ⊗ₜ[k] Pi.single s₂ 1)) := by
      intro s₁ s₂
      rw [TensorProduct.map_tmul, LinearMap.id_apply, permComulLinear_single,
        TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        permMulLinear_tmul]
      by_cases h12 : s₁ = s₂
      · subst h12
        have hmul : (fun t ↦ (Pi.single s₁ (1 : k) : S → k) t *
            (Pi.single s₁ (1 : k) : S → k) t) = Pi.single s₁ (1 : k) := by
          ext t; by_cases ht : t = s₁ <;> simp [ht]
        rw [hmul, permComulLinear_single]
      · have hmul : (fun t ↦ (Pi.single s₁ (1 : k) : S → k) t *
            (Pi.single s₂ (1 : k) : S → k) t) = 0 := by
          ext t; by_cases ht : t = s₁
          · subst ht; simp [Pi.single_eq_of_ne h12]
          · simp [Pi.single_eq_of_ne ht]
        rw [hmul, TensorProduct.zero_tmul, map_zero]
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.associator_inv_hom]
    change (TensorProduct.map (permMulLinear k S) LinearMap.id)
        ((TensorProduct.assoc k (S → k) (S → k) (S → k)).symm
          ((TensorProduct.map LinearMap.id (permComulLinear k S)) (f ⊗ₜ[k] g))) =
      permComulLinear k S (permMulLinear k S (f ⊗ₜ[k] g))
    conv_lhs => rw [hf, hg]
    conv_rhs => rw [hf, hg]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, map_sum, map_smul, hbasis]
  frobenius_right := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun (f g : S → k) ↦ ?_
    have hf : f = ∑ s : S, f s • Pi.single s (1 : k) := by ext t; simp [Pi.single_apply]
    have hg : g = ∑ s : S, g s • Pi.single s (1 : k) := by ext t; simp [Pi.single_apply]
    have hbasis : ∀ s₁ s₂ : S,
        (TensorProduct.map LinearMap.id (permMulLinear k S))
          ((TensorProduct.assoc k (S → k) (S → k) (S → k))
            ((TensorProduct.map (permComulLinear k S) LinearMap.id)
              (Pi.single s₁ 1 ⊗ₜ[k] Pi.single s₂ 1))) =
        permComulLinear k S (permMulLinear k S (Pi.single s₁ 1 ⊗ₜ[k] Pi.single s₂ 1)) := by
      intro s₁ s₂
      rw [TensorProduct.map_tmul, LinearMap.id_apply, permComulLinear_single,
        TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        permMulLinear_tmul]
      by_cases h12 : s₁ = s₂
      · subst h12
        have hmul : (fun t ↦ (Pi.single s₁ (1 : k) : S → k) t *
            (Pi.single s₁ (1 : k) : S → k) t) = Pi.single s₁ (1 : k) := by
          ext t; by_cases ht : t = s₁ <;> simp [ht]
        rw [hmul, permComulLinear_single]
      · have hmul : (fun t ↦ (Pi.single s₁ (1 : k) : S → k) t *
            (Pi.single s₂ (1 : k) : S → k) t) = 0 := by
          ext t; by_cases ht : t = s₁
          · subst ht; simp [Pi.single_eq_of_ne h12]
          · simp [Pi.single_eq_of_ne ht]
        rw [hmul, TensorProduct.tmul_zero, map_zero]
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.associator_hom_hom]
    change (TensorProduct.map LinearMap.id (permMulLinear k S))
        ((TensorProduct.assoc k (S → k) (S → k) (S → k))
          ((TensorProduct.map (permComulLinear k S) LinearMap.id) (f ⊗ₜ[k] g))) =
      permComulLinear k S (permMulLinear k S (f ⊗ₜ[k] g))
    conv_lhs => rw [hf, hg]
    conv_rhs => rw [hf, hg]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, map_sum, map_smul, hbasis]

@[simp]
theorem permFrobeniusAlg_mul : (permFrobeniusAlg k S).mul = permMul k S := by rfl

@[simp]
theorem permFrobeniusAlg_unit : (permFrobeniusAlg k S).unit = permUnit k S := by rfl

@[simp]
theorem permFrobeniusAlg_comul : (permFrobeniusAlg k S).comul = permComul k S := by rfl

@[simp]
theorem permFrobeniusAlg_counit : (permFrobeniusAlg k S).counit = permCounit k S := by rfl

/-- `permFrobeniusAlg k S` is a special commutative Frobenius algebra. -/
theorem isSpecial_permFrobeniusAlg : (permFrobeniusAlg k S).IsSpecial := by
  dsimp only [CommFrobeniusAlg.IsSpecial, permFrobeniusAlg]
  apply Action.hom_ext; apply FGModuleCat.hom_ext
  refine pi_single_ext fun s ↦ ?_
  change permMulLinear k S (permComulLinear k S (Pi.single s 1)) = Pi.single s 1
  rw [permComulLinear_single, permMulLinear_tmul]
  ext t
  by_cases ht : t = s <;> simp [ht]

/-- The braided strong monoidal functor `FDRep k (Equiv.Perm S) ⥤ FDRep k (Equiv.Perm T)` induced
by a bijection `e : T ≃ S`, transporting `permFrobeniusAlg k S` to `permFrobeniusAlg k T`. -/
noncomputable abbrev permTransportFunctor {T : Type u}
    (e : T ≃ S) : FDRep.{u} k (Equiv.Perm S) ⥤ FDRep.{u} k (Equiv.Perm T) :=
  Action.res (FGModuleCat.{u} k) (Equiv.permCongrHom e).toMonoidHom

noncomputable instance instMonoidalPermTransportFunctor {T : Type u}
    (e : T ≃ S) : (permTransportFunctor k S e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) fun _ ↦ by
        apply FGModuleCat.hom_ext; ext1; rfl
      μIso V W := Action.mkIso (Iso.refl _) fun _ ↦ by
        apply FGModuleCat.hom_ext; refine TensorProduct.ext' fun _ _ ↦ rfl
      μIso_hom_natural_left _ _ := by
        apply Action.hom_ext; apply FGModuleCat.hom_ext; refine TensorProduct.ext' fun _ _ ↦ rfl
      μIso_hom_natural_right _ _ := by
        apply Action.hom_ext; apply FGModuleCat.hom_ext; refine TensorProduct.ext' fun _ _ ↦ rfl
      associativity _ _ _ := by
        apply Action.hom_ext; apply FGModuleCat.hom_ext
        refine TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      left_unitality _ := by
        apply Action.hom_ext; apply FGModuleCat.hom_ext; refine TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality _ := by
        apply Action.hom_ext; apply FGModuleCat.hom_ext; refine TensorProduct.ext' fun _ _ ↦ rfl }

noncomputable instance instBraidedPermTransportFunctor {T : Type u}
    (e : T ≃ S) : (permTransportFunctor k S e).Braided where
  braided _ _ := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; refine TensorProduct.ext' fun _ _ ↦ rfl

/-- Linear equivalence `(S → k) ≃ₗ[k] (T → k)` given by precomposition with `e : T ≃ S`. -/
@[expose] def permTransportLinearEquiv {T : Type u} (e : T ≃ S) : (S → k) ≃ₗ[k] (T → k) where
  toFun f t := f (e t)
  invFun g s := g (e.symm s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext s; simp
  right_inv g := by ext t; simp

/-- Isomorphism `(permTransportFunctor k S e).obj (permRep k S) ≅ permRep k T` in
`FDRep k (Equiv.Perm T)` given by precomposition with `e`. -/
noncomputable def permTransportIso {T : Type u} [Fintype T] [DecidableEq T] (e : T ≃ S) :
    (permTransportFunctor k S e).obj (permRep k S) ≅ permRep k T :=
  Action.mkIso
    (LinearEquiv.toFGModuleCatIso (permTransportLinearEquiv k S e))
    fun σ ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      ext t
      change f ((Equiv.permCongr e σ)⁻¹ (e t)) = f (e (σ⁻¹ t))
      have h : (Equiv.permCongr e σ)⁻¹ (e t) = e (σ⁻¹ t) := by
        change (Equiv.permCongr e σ).symm (e t) = e (σ.symm t)
        exact Equiv.symm_apply_eq (Equiv.permCongr e σ) |>.mpr (by simp [Equiv.permCongr_apply])
      rw [h]

@[simp]
theorem permTransportIso_hom_apply {T : Type u} [Fintype T] [DecidableEq T] (e : T ≃ S)
    (f : S → k) (t : T) :
    (permTransportIso k S e).hom.hom.hom f t = f (e t) := by
  rfl

theorem isIso_permTransportIso {T : Type u} [Fintype T] [DecidableEq T] (e : T ≃ S) :
    ((permFrobeniusAlg k S).map (permTransportFunctor k S e)).IsIso
      (permFrobeniusAlg k T) (permTransportIso k S e) where
  map_mul := by
    dsimp only [CommFrobeniusAlg.map, permFrobeniusAlg]
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun f g ↦ ?_
    ext t
    change permMulLinear k T ((permTransportLinearEquiv k S e f) ⊗ₜ[k]
        (permTransportLinearEquiv k S e g)) t =
      permTransportLinearEquiv k S e (permMulLinear k S (f ⊗ₜ[k] g)) t
    rfl
  map_unit := by
    dsimp only [CommFrobeniusAlg.map, permFrobeniusAlg]
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    ext1; ext t
    rfl
  map_comul := by
    dsimp only [CommFrobeniusAlg.map, permFrobeniusAlg]
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    refine pi_single_ext fun s ↦ ?_
    have hcomp : permTransportLinearEquiv k S e (Pi.single s (1 : k)) =
        Pi.single (e.symm s) (1 : k) := by
      ext t
      change (Pi.single s (1 : k) : S → k) (e t) = (Pi.single (e.symm s) (1 : k) : T → k) t
      simp only [Pi.single_apply]
      by_cases h : t = e.symm s
      · subst h; simp
      · have h' : e t ≠ s := fun heq ↦ h (e.symm_apply_eq.mpr heq.symm).symm
        simp [h, h']
    change permComulLinear k T (permTransportLinearEquiv k S e (Pi.single s 1)) =
      TensorProduct.map (permTransportLinearEquiv k S e).toLinearMap
        (permTransportLinearEquiv k S e).toLinearMap (permComulLinear k S (Pi.single s 1))
    rw [hcomp, permComulLinear_single, permComulLinear_single, TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) hcomp.symm hcomp.symm
  map_counit := by
    dsimp only [CommFrobeniusAlg.map, permFrobeniusAlg]
    apply Action.hom_ext; apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change ∑ t : T, f (e t) = ∑ s : S, f s
    exact Equiv.sum_comp e f

end PermFrobenius

end FDRep
