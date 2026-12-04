/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Monoidal Actegories and the Bicategorical Para Construction

Given a monoidal category `A` acting on the left on a category `D` via
`CategoryTheory.MonoidalCategory.MonoidalLeftAction A D`, the bicategorical parameterized
construction `CategoryTheory.ActPara A D` has objects wrapping `D`, 1-morphisms `(param, hom)`
with `param : A` and `hom : param ⊙ₗ X.as ⟶ Y.as`, and 2-morphisms given by reparameterization
maps `mor : f.param ⟶ g.param` satisfying `mor ⊵ₗ X.as ≫ g.hom = f.hom`. When `A` is a groupoid,
each hom-category `ActPara.Hom X Y` is a groupoid.

When `A` and `D` are symmetric monoidal categories and the action carries a coherent strong
monoidal interchanger `(a₁ ⊗ a₂) ⊙ₗ (d₁ ⊗ d₂) ≅ (a₁ ⊙ₗ d₁) ⊗ (a₂ ⊙ₗ d₂)`
(`CategoryTheory.MonoidalActegory A D`), `ActPara A D` inherits a symmetric monoidal bicategorical
structure. Every strong braided monoidal functor `J : A ⥤ D` induces such a structure on the type
synonym `CategoryTheory.ActByFunctor J` via `a ⊙ₗ d := J.obj a ⊗ d`.

Functoriality of `ActPara` along action squares and monoidal action squares is developed in
`PaperLib.CategoryTheory.Monoidal.ActegoryParaFunctor`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

/-! ### Private auxiliary lemmas -/

private lemma tensorμ_braid_swap_general {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y₁ X₂, tensorHom_def]

private lemma braided_map_tensorμ_δ {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    [BraidedCategory A] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] (J : A ⥤ D) [J.Braided] (b₁ b₂ a₁ a₂ : A) :
    J.map (tensorμ b₁ b₂ a₁ a₂) ≫ δ J (b₁ ⊗ a₁) (b₂ ⊗ a₂) ≫ (δ J b₁ a₁ ⊗ₘ δ J b₂ a₂) =
      δ J (b₁ ⊗ b₂) (a₁ ⊗ a₂) ≫ (δ J b₁ b₂ ⊗ₘ δ J a₁ a₂) ≫
        tensorμ (J.obj b₁) (J.obj b₂) (J.obj a₁) (J.obj a₂) := by
  rw [← cancel_mono ((μ J b₁ a₁ ⊗ₘ μ J b₂ a₂) ≫ μ J (b₁ ⊗ a₁) (b₂ ⊗ a₂)),
    ← cancel_epi (μ J (b₁ ⊗ b₂) (a₁ ⊗ a₂)), ← cancel_epi (μ J b₁ b₂ ⊗ₘ μ J a₁ a₂)]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, δ_μ, tensorHom_id, id_whiskerRight,
    Category.id_comp, Category.comp_id, μ_δ_assoc]
  rw [← tensorμ_comp_μ_tensorHom_μ_comp_μ J b₁ b₂ a₁ a₂]
  simp only [μ_δ, tensorHom_id, id_whiskerRight, Category.id_comp]

/-! ### Section 1: Monoidal actegories and functor-induced actions -/

/-- A symmetric monoidal actegory structure on a left monoidal action `MonoidalLeftAction A D`
between symmetric monoidal categories `A` and `D`, providing a coherent strong monoidal
interchanger `(a₁ ⊗ a₂) ⊙ₗ (d₁ ⊗ d₂) ≅ (a₁ ⊙ₗ d₁) ⊗ (a₂ ⊙ₗ d₂)`. -/
class MonoidalActegory (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
    [MonoidalLeftAction A D] where
  /-- The strong monoidal interchanger `(a₁ ⊗ a₂) ⊙ₗ (d₁ ⊗ d₂) ≅ (a₁ ⊙ₗ d₁) ⊗ (a₂ ⊙ₗ d₂)`. -/
  interchanger (a₁ a₂ : A) (d₁ d₂ : D) : (a₁ ⊗ a₂) ⊙ₗ (d₁ ⊗ d₂) ≅ (a₁ ⊙ₗ d₁) ⊗ (a₂ ⊙ₗ d₂)
  /-- The unit isomorphism `𝟙_ A ⊙ₗ 𝟙_ D ≅ 𝟙_ D`, coinciding with `λₗ (𝟙_ D)`. -/
  actUnitIso : 𝟙_ A ⊙ₗ 𝟙_ D ≅ 𝟙_ D := λₗ (𝟙_ D)
  /-- Compatibility of `actUnitIso` with `λₗ (𝟙_ D)`. -/
  actUnitIso_eq : actUnitIso = λₗ (𝟙_ D) := by rfl
  /-- Naturality of the interchanger in all four arguments. -/
  interchanger_natural {a₁ a₁' a₂ a₂' : A} {d₁ d₁' d₂ d₂' : D}
      (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') (g₁ : d₁ ⟶ d₁') (g₂ : d₂ ⟶ d₂') :
      ((f₁ ⊗ₘ f₂) ⊙ₗₘ (g₁ ⊗ₘ g₂)) ≫ (interchanger a₁' a₂' d₁' d₂').hom =
        (interchanger a₁ a₂ d₁ d₂).hom ≫ ((f₁ ⊙ₗₘ g₁) ⊗ₘ (f₂ ⊙ₗₘ g₂))
  /-- Compatibility of the interchanger with the action associator (middle-four interchange). -/
  interchanger_actionAssoc (b₁ b₂ a₁ a₂ : A) (d₁ d₂ : D) :
      (tensorμ b₁ b₂ a₁ a₂ ⊵ₗ (d₁ ⊗ d₂)) ≫ (interchanger (b₁ ⊗ a₁) (b₂ ⊗ a₂) d₁ d₂).hom ≫
        ((αₗ b₁ a₁ d₁).hom ⊗ₘ (αₗ b₂ a₂ d₂).hom) =
      (αₗ (b₁ ⊗ b₂) (a₁ ⊗ a₂) (d₁ ⊗ d₂)).hom ≫
        ((b₁ ⊗ b₂) ⊴ₗ (interchanger a₁ a₂ d₁ d₂).hom) ≫
        (interchanger b₁ b₂ (a₁ ⊙ₗ d₁) (a₂ ⊙ₗ d₂)).hom
  /-- Compatibility of the interchanger with the action unit isomorphism `λₗ`. -/
  interchanger_actionUnit (d₁ d₂ : D) :
      ((λ_ (𝟙_ A)).inv ⊵ₗ (d₁ ⊗ d₂)) ≫ (interchanger (𝟙_ A) (𝟙_ A) d₁ d₂).hom ≫
        ((λₗ d₁).hom ⊗ₘ (λₗ d₂).hom) =
      (λₗ (d₁ ⊗ d₂)).hom
  /-- Compatibility of the interchanger with the tensor associators of `A` and `D`. -/
  interchanger_associator (a₁ a₂ a₃ : A) (d₁ d₂ d₃ : D) :
      (interchanger (a₁ ⊗ a₂) a₃ (d₁ ⊗ d₂) d₃).hom ≫
        ((interchanger a₁ a₂ d₁ d₂).hom ▷ (a₃ ⊙ₗ d₃)) ≫
        (α_ (a₁ ⊙ₗ d₁) (a₂ ⊙ₗ d₂) (a₃ ⊙ₗ d₃)).hom =
      ((α_ a₁ a₂ a₃).hom ⊙ₗₘ (α_ d₁ d₂ d₃).hom) ≫
        (interchanger a₁ (a₂ ⊗ a₃) d₁ (d₂ ⊗ d₃)).hom ≫
        ((a₁ ⊙ₗ d₁) ◁ (interchanger a₂ a₃ d₂ d₃).hom)
  /-- Compatibility of the interchanger with the left unitors of `A` and `D`. -/
  interchanger_leftUnitor (a : A) (d : D) :
      (interchanger (𝟙_ A) a (𝟙_ D) d).hom ≫ ((λₗ (𝟙_ D)).hom ▷ (a ⊙ₗ d)) ≫
        (λ_ (a ⊙ₗ d)).hom =
      (λ_ a).hom ⊙ₗₘ (λ_ d).hom
  /-- Compatibility of the interchanger with the right unitors of `A` and `D`. -/
  interchanger_rightUnitor (a : A) (d : D) :
      (interchanger a (𝟙_ A) d (𝟙_ D)).hom ≫ ((a ⊙ₗ d) ◁ (λₗ (𝟙_ D)).hom) ≫
        (ρ_ (a ⊙ₗ d)).hom =
      (ρ_ a).hom ⊙ₗₘ (ρ_ d).hom
  /-- Compatibility of the interchanger with the symmetric braidings of `A` and `D`. -/
  interchanger_braiding (a₁ a₂ : A) (d₁ d₂ : D) :
      (interchanger a₁ a₂ d₁ d₂).hom ≫ (β_ (a₁ ⊙ₗ d₁) (a₂ ⊙ₗ d₂)).hom =
        ((β_ a₁ a₂).hom ⊙ₗₘ (β_ d₁ d₂).hom) ≫ (interchanger a₂ a₁ d₂ d₁).hom

namespace MonoidalActegory

attribute [reassoc] interchanger_natural interchanger_actionAssoc interchanger_actionUnit
  interchanger_associator interchanger_leftUnitor interchanger_rightUnitor interchanger_braiding

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalLeftAction A D] [MonoidalActegory A D]

/-- Naturality of the interchanger in the `A`-variables alone. -/
@[reassoc]
theorem interchanger_natural_left {a₁ a₁' a₂ a₂' : A} (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂')
    (d₁ d₂ : D) :
    ((f₁ ⊗ₘ f₂) ⊵ₗ (d₁ ⊗ d₂)) ≫ (interchanger a₁' a₂' d₁ d₂).hom =
      (interchanger a₁ a₂ d₁ d₂).hom ≫ ((f₁ ⊵ₗ d₁) ⊗ₘ (f₂ ⊵ₗ d₂)) := by
  simpa using interchanger_natural f₁ f₂ (𝟙 d₁) (𝟙 d₂)

/-- Naturality of the interchanger in the `D`-variables alone. -/
@[reassoc]
theorem interchanger_natural_right (a₁ a₂ : A) {d₁ d₁' d₂ d₂' : D}
    (g₁ : d₁ ⟶ d₁') (g₂ : d₂ ⟶ d₂') :
    ((a₁ ⊗ a₂) ⊴ₗ (g₁ ⊗ₘ g₂)) ≫ (interchanger a₁ a₂ d₁' d₂').hom =
      (interchanger a₁ a₂ d₁ d₂).hom ≫ ((a₁ ⊴ₗ g₁) ⊗ₘ (a₂ ⊴ₗ g₂)) := by
  simpa using interchanger_natural (𝟙 a₁) (𝟙 a₂) g₁ g₂

end MonoidalActegory

section InducedByFunctor

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The left monoidal action `a ⊙ₗ d := J.obj a ⊗ d` on `D` induced by a strong monoidal functor
`J : A ⥤ D`. Defined as a `def` rather than a global `instance` to avoid orphan instances on `D`. -/
@[instance_reducible]
def monoidalLeftActionOfStrongFunctor (J : A ⥤ D) [J.Monoidal] : MonoidalLeftAction A D where
  actionObj a d := J.obj a ⊗ d
  actionHomLeft f d := J.map f ▷ d
  actionHomRight a _ _ g := J.obj a ◁ g
  actionHom f g := J.map f ⊗ₘ g
  actionAssocIso a b d := whiskerRightIso (μIso J a b).symm d ≪≫ α_ (J.obj a) (J.obj b) d
  actionUnitIso d := whiskerRightIso (εIso J).symm d ≪≫ λ_ d
  actionHom_def f g := by simp [tensorHom_def]
  actionHomRight_id a d := by simp
  id_actionHomLeft a d := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [tensorHom_comp_tensorHom]
  actionAssocIso_hom_naturality f g h := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, μIso_inv, Category.assoc]
    rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      ← Functor.OplaxMonoidal.δ_natural, comp_whiskerRight_assoc,
      ← tensorHom_def_assoc, associator_naturality]
  actionUnitIso_hom_naturality f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, εIso_inv, Category.assoc,
      leftUnitor_naturality, whisker_exchange_assoc]
  whiskerLeft_actionHomLeft a _ _ f d := by
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      Iso.symm_hom, Iso.symm_inv, μIso_hom, μIso_inv, Category.assoc]
    rw [Functor.Monoidal.map_whiskerLeft, comp_whiskerRight, comp_whiskerRight]
    simp
  whiskerRight_actionHomLeft c f d := by
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      Iso.symm_hom, Iso.symm_inv, μIso_hom, μIso_inv, Category.assoc]
    rw [Functor.Monoidal.map_whiskerRight, comp_whiskerRight, comp_whiskerRight]
    simp
  associator_actionHom a b c d := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, μIso_inv, Category.assoc,
      whiskerLeft_comp]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc (J.map _), ← Functor.OplaxMonoidal.associativity,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, pentagon,
      associator_naturality_left_assoc]
  leftUnitor_actionHom a d := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, μIso_inv, εIso_inv,
      Category.assoc]
    rw [Functor.Monoidal.map_leftUnitor, comp_whiskerRight, comp_whiskerRight,
      ← associator_naturality_left_assoc]
    monoidal
  rightUnitor_actionHom a d := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, μIso_inv, εIso_inv,
      Category.assoc, whiskerLeft_comp]
    rw [Functor.Monoidal.map_rightUnitor, comp_whiskerRight, comp_whiskerRight,
      ← triangle, associator_naturality_middle_assoc]

@[simp]
theorem monoidalLeftActionOfStrongFunctor_actionObj (J : A ⥤ D) [J.Monoidal] (a : A) (d : D) :
    @MonoidalLeftActionStruct.actionObj A D _ _ _
      (monoidalLeftActionOfStrongFunctor J).toMonoidalLeftActionStruct a d = J.obj a ⊗ d := rfl

@[simp]
theorem monoidalLeftActionOfStrongFunctor_actionHomLeft (J : A ⥤ D) [J.Monoidal]
    {a b : A} (f : a ⟶ b) (d : D) :
    @MonoidalLeftActionStruct.actionHomLeft A D _ _ _
      (monoidalLeftActionOfStrongFunctor J).toMonoidalLeftActionStruct a b f d =
        J.map f ▷ d := rfl

@[simp]
theorem monoidalLeftActionOfStrongFunctor_actionHomRight (J : A ⥤ D) [J.Monoidal]
    (a : A) {d₁ d₂ : D} (g : d₁ ⟶ d₂) :
    @MonoidalLeftActionStruct.actionHomRight A D _ _ _
      (monoidalLeftActionOfStrongFunctor J).toMonoidalLeftActionStruct a d₁ d₂ g =
        J.obj a ◁ g := rfl

/-- The symmetric monoidal actegory structure on `D` induced by a strong braided monoidal functor
`J : A ⥤ D` between symmetric monoidal categories. -/
@[instance_reducible]
def monoidalActegoryOfStrongFunctor [SymmetricCategory A] [SymmetricCategory D]
    (J : A ⥤ D) [J.Braided] :
    @MonoidalActegory A _ _ _ D _ _ _ (monoidalLeftActionOfStrongFunctor J) :=
  @MonoidalActegory.mk A _ _ _ D _ _ _ (monoidalLeftActionOfStrongFunctor J)
    (fun a₁ a₂ d₁ d₂ =>
      whiskerRightIso (μIso J a₁ a₂).symm (d₁ ⊗ d₂) ≪≫
        { hom := tensorμ (J.obj a₁) (J.obj a₂) d₁ d₂
          inv := tensorδ (J.obj a₁) (J.obj a₂) d₁ d₂ })
    (whiskerRightIso (εIso J).symm (𝟙_ D) ≪≫ λ_ (𝟙_ D))
    rfl
    (fun f₁ f₂ g₁ g₂ => by
      change (J.map (f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ (δ J _ _ ▷ _ ≫ tensorμ _ _ _ _) =
        (δ J _ _ ▷ _ ≫ tensorμ _ _ _ _) ≫ ((J.map f₁ ⊗ₘ g₁) ⊗ₘ (J.map f₂ ⊗ₘ g₂))
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
        ← Functor.OplaxMonoidal.δ_natural, ← Category.id_comp (g₁ ⊗ₘ g₂),
        ← tensorHom_comp_tensorHom_assoc, tensorHom_id, Category.assoc, tensorμ_natural])
    (fun b₁ b₂ a₁ a₂ d₁ d₂ => by
      change (J.map (tensorμ b₁ b₂ a₁ a₂) ▷ (d₁ ⊗ d₂)) ≫
          (δ J (b₁ ⊗ a₁) (b₂ ⊗ a₂) ▷ (d₁ ⊗ d₂) ≫
            tensorμ (J.obj (b₁ ⊗ a₁)) (J.obj (b₂ ⊗ a₂)) d₁ d₂) ≫
          ((δ J b₁ a₁ ▷ d₁ ≫ (α_ (J.obj b₁) (J.obj a₁) d₁).hom) ⊗ₘ
            (δ J b₂ a₂ ▷ d₂ ≫ (α_ (J.obj b₂) (J.obj a₂) d₂).hom)) =
        (δ J (b₁ ⊗ b₂) (a₁ ⊗ a₂) ▷ (d₁ ⊗ d₂) ≫
            (α_ (J.obj (b₁ ⊗ b₂)) (J.obj (a₁ ⊗ a₂)) (d₁ ⊗ d₂)).hom) ≫
          (J.obj (b₁ ⊗ b₂) ◁ (δ J a₁ a₂ ▷ (d₁ ⊗ d₂) ≫
            tensorμ (J.obj a₁) (J.obj a₂) d₁ d₂)) ≫
          (δ J b₁ b₂ ▷ ((J.obj a₁ ⊗ d₁) ⊗ (J.obj a₂ ⊗ d₂)) ≫
            tensorμ (J.obj b₁) (J.obj b₂) (J.obj a₁ ⊗ d₁) (J.obj a₂ ⊗ d₂))
      simp only [Category.assoc]
      rw [← tensorHom_comp_tensorHom, ← tensorμ_natural_left_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Category.assoc (J.map _), braided_map_tensorμ_δ,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc, tensor_associativity]
      simp only [Category.assoc, whiskerLeft_comp]
      congr 1
      rw [tensorHom_def', comp_whiskerRight_assoc, associator_naturality_left_assoc,
        associator_naturality_middle_assoc, whisker_exchange_assoc]
      congr 1
      rw [whisker_exchange_assoc, whisker_exchange_assoc])
    (fun d₁ d₂ => by
      change (J.map (λ_ (𝟙_ A)).inv ▷ (d₁ ⊗ d₂)) ≫
          (δ J (𝟙_ A) (𝟙_ A) ▷ (d₁ ⊗ d₂) ≫ tensorμ (J.obj (𝟙_ A)) (J.obj (𝟙_ A)) d₁ d₂) ≫
          ((η J ▷ d₁ ≫ (λ_ d₁).hom) ⊗ₘ (η J ▷ d₂ ≫ (λ_ d₂).hom)) =
        η J ▷ (d₁ ⊗ d₂) ≫ (λ_ (d₁ ⊗ d₂)).hom
      simp only [Category.assoc]
      rw [← tensorHom_comp_tensorHom, ← tensorμ_natural_left_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      have hη : J.map (λ_ (𝟙_ A)).inv ≫ δ J (𝟙_ A) (𝟙_ A) ≫ (η J ⊗ₘ η J) =
          η J ≫ (λ_ (𝟙_ D)).inv := by
        rw [← cancel_mono (λ_ (𝟙_ D)).hom, Category.assoc (η J), Iso.inv_hom_id, Category.comp_id,
          Category.assoc, Category.assoc, tensorHom_def, Category.assoc,
          leftUnitor_naturality, ← Category.assoc (η J ▷ _), ← Category.assoc (δ J _ _),
          ← Functor.Monoidal.map_leftUnitor, ← J.map_comp_assoc, Iso.inv_hom_id, J.map_id,
          Category.id_comp]
      rw [Category.assoc (J.map _), hη, comp_whiskerRight_assoc, ← tensor_left_unitality])
    (fun a₁ a₂ a₃ d₁ d₂ d₃ => by
      change (δ J (a₁ ⊗ a₂) a₃ ▷ ((d₁ ⊗ d₂) ⊗ d₃) ≫
            tensorμ (J.obj (a₁ ⊗ a₂)) (J.obj a₃) (d₁ ⊗ d₂) d₃) ≫
          ((δ J a₁ a₂ ▷ (d₁ ⊗ d₂) ≫ tensorμ (J.obj a₁) (J.obj a₂) d₁ d₂) ▷
            (J.obj a₃ ⊗ d₃)) ≫
          (α_ (J.obj a₁ ⊗ d₁) (J.obj a₂ ⊗ d₂) (J.obj a₃ ⊗ d₃)).hom =
        (J.map (α_ a₁ a₂ a₃).hom ⊗ₘ (α_ d₁ d₂ d₃).hom) ≫
          (δ J a₁ (a₂ ⊗ a₃) ▷ (d₁ ⊗ (d₂ ⊗ d₃)) ≫
            tensorμ (J.obj a₁) (J.obj (a₂ ⊗ a₃)) d₁ (d₂ ⊗ d₃)) ≫
          ((J.obj a₁ ⊗ d₁) ◁ (δ J a₂ a₃ ▷ (d₂ ⊗ d₃) ≫
            tensorμ (J.obj a₂) (J.obj a₃) d₂ d₃))
      simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
      rw [← tensorHom_id (δ J a₁ a₂ ▷ (d₁ ⊗ d₂)), ← id_whiskerRight (J.obj a₃) d₃,
        ← tensorμ_natural_left_assoc, ← comp_whiskerRight_assoc, tensorHom_id,
        associator_monoidal]
      rw [← id_tensorHom (J.obj a₁ ⊗ d₁) (δ J a₂ a₃ ▷ (d₂ ⊗ d₃)),
        ← id_whiskerRight (J.obj a₁) d₁, ← tensorμ_natural_left_assoc,
        ← tensorHom_id (δ J a₁ (a₂ ⊗ a₃)), tensorHom_comp_tensorHom_assoc, Category.comp_id]
      rw [id_tensorHom, ← tensorHom_id (J.obj a₁ ◁ δ J a₂ a₃),
        tensorHom_comp_tensorHom_assoc, Category.comp_id,
        ← tensorHom_id (δ J (a₁ ⊗ a₂) a₃ ≫ δ J a₁ a₂ ▷ J.obj a₃),
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
        Functor.OplaxMonoidal.associativity, Category.assoc])
    (fun a d => by
      change (δ J (𝟙_ A) a ▷ (𝟙_ D ⊗ d) ≫ tensorμ (J.obj (𝟙_ A)) (J.obj a) (𝟙_ D) d) ≫
          ((η J ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom) ▷ (J.obj a ⊗ d)) ≫ (λ_ (J.obj a ⊗ d)).hom =
        J.map (λ_ a).hom ⊗ₘ (λ_ d).hom
      simp only [Category.assoc, comp_whiskerRight]
      rw [← tensorHom_id (η J ▷ 𝟙_ D), ← id_whiskerRight (J.obj a) d,
        ← tensorμ_natural_left_assoc, ← comp_whiskerRight_assoc, ← leftUnitor_monoidal,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_id,
        Category.assoc, ← Functor.Monoidal.map_leftUnitor])
    (fun a d => by
      change (δ J a (𝟙_ A) ▷ (d ⊗ 𝟙_ D) ≫ tensorμ (J.obj a) (J.obj (𝟙_ A)) d (𝟙_ D)) ≫
          ((J.obj a ⊗ d) ◁ (η J ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom)) ≫ (ρ_ (J.obj a ⊗ d)).hom =
        J.map (ρ_ a).hom ⊗ₘ (ρ_ d).hom
      simp only [Category.assoc, whiskerLeft_comp]
      rw [← id_tensorHom (J.obj a ⊗ d) (η J ▷ 𝟙_ D), ← id_whiskerRight (J.obj a) d,
        ← tensorμ_natural_left_assoc, ← comp_whiskerRight_assoc, ← rightUnitor_monoidal,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom,
        Category.assoc, ← Functor.Monoidal.map_rightUnitor])
    (fun a₁ a₂ d₁ d₂ => by
      change (δ J a₁ a₂ ▷ (d₁ ⊗ d₂) ≫ tensorμ (J.obj a₁) (J.obj a₂) d₁ d₂) ≫
          (β_ (J.obj a₁ ⊗ d₁) (J.obj a₂ ⊗ d₂)).hom =
        (J.map (β_ a₁ a₂).hom ⊗ₘ (β_ d₁ d₂).hom) ≫
          (δ J a₂ a₁ ▷ (d₂ ⊗ d₁) ≫ tensorμ (J.obj a₂) (J.obj a₁) d₂ d₁)
      rw [Category.assoc, tensorμ_braid_swap_general, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]
      have hβ : δ J a₁ a₂ ≫ (β_ (J.obj a₁) (J.obj a₂)).hom =
          J.map (β_ a₁ a₂).hom ≫ δ J a₂ a₁ := by
        rw [Functor.map_braiding, Category.assoc, Category.assoc, μ_δ, Category.comp_id]
      rw [hβ])

@[simp]
theorem monoidalActegoryOfStrongFunctor_interchanger_hom [SymmetricCategory A]
    [SymmetricCategory D] (J : A ⥤ D) [J.Braided] (a₁ a₂ : A) (d₁ d₂ : D) :
    (@MonoidalActegory.interchanger A _ _ _ D _ _ _ (monoidalLeftActionOfStrongFunctor J)
      (monoidalActegoryOfStrongFunctor J) a₁ a₂ d₁ d₂).hom =
      δ J a₁ a₂ ▷ (d₁ ⊗ d₂) ≫ tensorμ (J.obj a₁) (J.obj a₂) d₁ d₂ := rfl

end InducedByFunctor

/-- Type synonym for `D` equipped with the left monoidal action `a ⊙ₗ d := J.obj a ⊗ d` induced
by a functor `J : A ⥤ D`. Using a non-reducible `def` guarantees that all instances on
`ActByFunctor J` are orphan-free and never collide with `MonoidalCategory.selfLeftAction`. -/
def ActByFunctor {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D]
    (_J : A ⥤ D) : Type u₂ :=
  D

namespace ActByFunctor

section Basic

variable {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D]

/-- Wrap an object of `D` as an object of `ActByFunctor J`. -/
def of (J : A ⥤ D) (d : D) : ActByFunctor J := d

/-- Unwrap an object of `ActByFunctor J` to its underlying object of `D`. -/
def as {J : A ⥤ D} (d : ActByFunctor J) : D := d

theorem of_def (J : A ⥤ D) : of J = fun d => d := rfl
theorem as_def {J : A ⥤ D} : (as (J := J)) = fun d => d := rfl
@[simp] theorem as_of (J : A ⥤ D) (d : D) : (of J d).as = d := rfl
@[simp] theorem of_as {J : A ⥤ D} (d : ActByFunctor J) : of J d.as = d := rfl

/-- Category instance on `ActByFunctor J`, inherited from `D`. -/
instance instCategory (J : A ⥤ D) : Category.{v₂} (ActByFunctor J) :=
  inferInstanceAs (Category D)

/-- Monoidal category instance on `ActByFunctor J`, inherited from `D`. -/
instance instMonoidalCategory [MonoidalCategory D] (J : A ⥤ D) :
    MonoidalCategory (ActByFunctor J) :=
  inferInstanceAs (MonoidalCategory D)

/-- Braided monoidal category instance on `ActByFunctor J`, inherited from `D`. -/
instance instBraidedCategory [MonoidalCategory D] [BraidedCategory D] (J : A ⥤ D) :
    BraidedCategory (ActByFunctor J) :=
  inferInstanceAs (BraidedCategory D)

/-- Symmetric monoidal category instance on `ActByFunctor J`, inherited from `D`. -/
instance instSymmetricCategory [MonoidalCategory D] [SymmetricCategory D] (J : A ⥤ D) :
    SymmetricCategory (ActByFunctor J) :=
  inferInstanceAs (SymmetricCategory D)

/-- Left monoidal action of `A` on `ActByFunctor J` given by `a ⊙ₗ d := J.obj a ⊗ d`. -/
instance instMonoidalLeftAction [MonoidalCategory A] [MonoidalCategory D] (J : A ⥤ D)
    [J.Monoidal] : MonoidalLeftAction A (ActByFunctor J) :=
  show MonoidalLeftAction A D from monoidalLeftActionOfStrongFunctor J

/-- Symmetric monoidal actegory structure on `ActByFunctor J` induced by `[J.Braided]`. -/
instance instMonoidalActegory [MonoidalCategory A] [SymmetricCategory A]
    [MonoidalCategory D] [SymmetricCategory D] (J : A ⥤ D) [J.Braided] :
    MonoidalActegory A (ActByFunctor J) :=
  show @MonoidalActegory A _ _ _ D _ _ _ (monoidalLeftActionOfStrongFunctor J) from
    monoidalActegoryOfStrongFunctor J

end Basic

section MapFunctor

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']

/-- View a functor `G : D ⥤ D'` as a functor `ActByFunctor J ⥤ ActByFunctor J'`. -/
def mapFunctor (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') : ActByFunctor J ⥤ ActByFunctor J' where
  obj d := of J' (G.obj d.as)
  map f := G.map f
  map_id d := G.map_id d.as
  map_comp f g := G.map_comp f g

theorem mapFunctor_def (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') : mapFunctor J J' G = G := rfl
@[simp] theorem mapFunctor_obj (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') (d : ActByFunctor J) :
    (mapFunctor J J' G).obj d = of J' (G.obj d.as) := rfl
@[simp] theorem mapFunctor_map (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D')
    {d₁ d₂ : ActByFunctor J} (f : d₁ ⟶ d₂) : (mapFunctor J J' G).map f = G.map f := rfl

/-- `ActByFunctor.mapFunctor J J' G` inherits lax monoidal structure from `G`. -/
instance instLaxMonoidalMapFunctor [MonoidalCategory D] [MonoidalCategory D']
    (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') [G.LaxMonoidal] :
    (mapFunctor J J' G).LaxMonoidal := inferInstanceAs G.LaxMonoidal

/-- `ActByFunctor.mapFunctor J J' G` inherits lax braided structure from `G`. -/
instance instLaxBraidedMapFunctor [MonoidalCategory D] [BraidedCategory D]
    [MonoidalCategory D'] [BraidedCategory D']
    (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') [G.LaxBraided] :
    (mapFunctor J J' G).LaxBraided := inferInstanceAs G.LaxBraided

/-- `ActByFunctor.mapFunctor J J' G` inherits strong monoidal structure from `G`. -/
instance instMonoidalMapFunctor [MonoidalCategory D] [MonoidalCategory D']
    (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') [G.Monoidal] :
    (mapFunctor J J' G).Monoidal := inferInstanceAs G.Monoidal

/-- `ActByFunctor.mapFunctor J J' G` inherits strong braided structure from `G`. -/
instance instBraidedMapFunctor [MonoidalCategory D] [BraidedCategory D]
    [MonoidalCategory D'] [BraidedCategory D']
    (J : A ⥤ D) (J' : A' ⥤ D') (G : D ⥤ D') [G.Braided] :
    (mapFunctor J J' G).Braided := inferInstanceAs G.Braided

end MapFunctor

end ActByFunctor

/-! ### Section 2: Bicategorical Para construction `ActPara A D` -/

/-- Objects of the bicategorical parameterized construction `ActPara A D` over a left monoidal
action of `A` on `D`. -/
structure ActPara (A : Type u₁) (D : Type u₂) : Type u₂ where
  /-- Construct an object of `ActPara A D` from an object of `D`. -/
  of ::
  /-- The underlying object of `D`. -/
  as : D

namespace ActPara

@[simp] theorem of_as {A : Type u₁} {D : Type u₂} (X : ActPara A D) : of X.as = X := rfl
@[simp] theorem as_of {A : Type u₁} {D : Type u₂} (d : D) : (of d : ActPara A D).as = d := rfl

/-- A 1-morphism in `ActPara A D` from `X` to `Y` consists of a parameter object `param : A`
and a morphism `hom : param ⊙ₗ X.as ⟶ Y.as` in `D`. -/
structure Hom {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction A D]
    (X Y : ActPara A D) : Type (max u₁ v₂) where
  /-- The parameter object in `A`. -/
  param : A
  /-- The underlying parameterized morphism in `D`. -/
  hom : param ⊙ₗ X.as ⟶ Y.as

/-- Extensionality for 1-morphisms in `ActPara A D` along a parameter equality. -/
theorem Hom.ext_of_eqToHom {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction A D]
    {X Y : ActPara A D} {f g : Hom X Y} (hp : f.param = g.param)
    (hh : f.hom = eqToHom (congrArg (· ⊙ₗ X.as) hp) ≫ g.hom) : f = g := by
  cases f with
  | mk p₁ h₁ =>
    cases g with
    | mk p₂ h₂ =>
      dsimp only at hp hh
      subst hp
      simpa using hh

/-- A 2-morphism in `ActPara A D` from `f` to `g` is a reparameterization morphism
`mor : f.param ⟶ g.param` in `A` commuting with the underlying morphisms in `D`. -/
@[ext]
structure Hom₂ {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction A D]
    {X Y : ActPara A D} (f g : Hom X Y) : Type v₁ where
  /-- The reparameterization morphism in `A`. -/
  mor : f.param ⟶ g.param
  /-- Compatibility of the reparameterization with the underlying morphisms in `D`. -/
  comm : mor ⊵ₗ X.as ≫ g.hom = f.hom := by cat_disch

section BicategoryStructure

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction A D]

/-- Category instance on 1-morphisms `X ⟶ Y` in `ActPara A D` with 2-morphisms `Hom₂`. -/
instance instCategoryHom (X Y : ActPara A D) : Category.{v₁} (Hom X Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 f.param, by simp⟩
  comp α β := ⟨α.mor ≫ β.mor, by simp [α.comm, β.comm]⟩
  id_comp α := by ext; simp
  comp_id α := by ext; simp
  assoc α β γ := by ext; simp

@[ext]
theorem hom₂_ext {X Y : ActPara A D} {f g : Hom X Y} {α β : f ⟶ g} (h : α.mor = β.mor) :
    α = β :=
  Hom₂.ext h

@[simp] theorem hom₂_id_mor_hom {X Y : ActPara A D} (f : Hom X Y) :
    (𝟙 f : f ⟶ f).mor = 𝟙 f.param := rfl
@[simp] theorem hom₂_comp_mor_hom {X Y : ActPara A D} {f g h : Hom X Y} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).mor = α.mor ≫ β.mor := rfl

/-- Construct a 2-isomorphism in `ActPara A D` from an isomorphism of parameter objects in `A`
satisfying the commutation condition. -/
def isoMk {X Y : ActPara A D} {f g : Hom X Y} (e : f.param ≅ g.param)
    (h : e.hom ⊵ₗ X.as ≫ g.hom = f.hom) : f ≅ g where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← h, ← MonoidalLeftAction.comp_actionHomLeft_assoc, e.inv_hom_id,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp]⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

theorem isoMk_def {X Y : ActPara A D} {f g : Hom X Y} (e : f.param ≅ g.param)
    (h : e.hom ⊵ₗ X.as ≫ g.hom = f.hom) : (isoMk e h).hom = ⟨e.hom, h⟩ := rfl
@[simp] theorem isoMk_hom_mor {X Y : ActPara A D} {f g : Hom X Y} (e : f.param ≅ g.param)
    (h : e.hom ⊵ₗ X.as ≫ g.hom = f.hom) : (isoMk e h).hom.mor = e.hom := rfl
@[simp] theorem isoMk_inv_mor {X Y : ActPara A D} {f g : Hom X Y} (e : f.param ≅ g.param)
    (h : e.hom ⊵ₗ X.as ≫ g.hom = f.hom) : (isoMk e h).inv.mor = e.inv := rfl

/-- Bicategory structure on `ActPara A D`. -/
instance instBicategory : Bicategory.{v₁, max u₁ v₂, u₂} (ActPara A D) where
  Hom := Hom
  id X := ⟨𝟙_ A, (λₗ X.as).hom⟩
  comp {X _ _} f g :=
    ⟨g.param ⊗ f.param, (αₗ g.param f.param X.as).hom ≫ g.param ⊴ₗ f.hom ≫ g.hom⟩
  homCategory := instCategoryHom
  whiskerLeft f _ _ η := ⟨η.mor ▷ f.param, by
    dsimp only
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← MonoidalLeftAction.action_exchange_assoc, η.comm]⟩
  whiskerRight {_ _ _ _ _} η h := ⟨h.param ◁ η.mor, by
    dsimp only
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft_assoc, Iso.inv_hom_id_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, η.comm]⟩
  associator {X Y Z W} f g h :=
    isoMk (α_ h.param g.param f.param).symm (by
      dsimp only [Iso.symm_hom]
      rw [← cancel_epi ((α_ h.param g.param f.param).hom ⊵ₗ X.as),
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        MonoidalLeftAction.associator_actionHom_assoc]
      rw [MonoidalLeftAction.tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc])
  leftUnitor f := isoMk (ρ_ f.param) (by
    dsimp only; rw [MonoidalLeftAction.rightUnitor_actionHom_assoc])
  rightUnitor f := isoMk (λ_ f.param) (by
    dsimp only
    rw [MonoidalLeftAction.leftUnitor_actionHom_assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality])
  whiskerLeft_id := by intros; ext; simp
  whiskerLeft_comp := by intros; ext; simp
  id_whiskerLeft := by intros; ext; simp
  comp_whiskerLeft := by intros; ext; simp
  id_whiskerRight := by intros; ext; simp
  comp_whiskerRight := by intros; ext; simp
  whiskerRight_id := by intros; ext; simp
  whiskerRight_comp := by intros; ext; simp
  whisker_assoc := by intros; ext; simp
  whisker_exchange := by intros; ext; simp [whisker_exchange]
  pentagon := by intros; ext; simp [pentagon_inv]
  triangle f g := by
    ext
    change (α_ g.param (𝟙_ A) f.param).inv ≫ (ρ_ g.param).hom ▷ f.param =
      g.param ◁ (λ_ f.param).hom
    rw [Iso.inv_comp_eq, triangle]

@[ext]
theorem hom₂_bicat_ext {X Y : ActPara A D} {f g : X ⟶ Y} {α β : f ⟶ g} (h : α.mor = β.mor) :
    α = β :=
  Hom₂.ext h

@[simp] theorem hom₂_id_mor {X Y : ActPara A D} (f : X ⟶ Y) : (𝟙 f : f ⟶ f).mor = 𝟙 f.param := rfl
@[simp] theorem hom₂_comp_mor {X Y : ActPara A D} {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).mor = α.mor ≫ β.mor := rfl

@[simp] theorem id_param (X : ActPara A D) : (𝟙 X : X ⟶ X).param = 𝟙_ A := rfl
@[simp] theorem id_hom (X : ActPara A D) : (𝟙 X : X ⟶ X).hom = (λₗ X.as).hom := rfl
@[simp] theorem comp_param {X Y Z : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).param = g.param ⊗ f.param := rfl
@[simp] theorem comp_hom {X Y Z : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = (αₗ g.param f.param X.as).hom ≫ g.param ⊴ₗ f.hom ≫ g.hom := rfl

@[simp] theorem whiskerLeft_mor {X Y Z : ActPara A D} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    (Bicategory.whiskerLeft f η).mor = η.mor ▷ f.param := rfl
@[simp] theorem whiskerRight_mor {X Y Z : ActPara A D} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    (Bicategory.whiskerRight η h).mor = h.param ◁ η.mor := rfl
@[simp] theorem associator_hom_mor {X Y Z W : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (Bicategory.associator f g h).hom.mor = (α_ h.param g.param f.param).inv := rfl
@[simp] theorem associator_inv_mor {X Y Z W : ActPara A D} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (Bicategory.associator f g h).inv.mor = (α_ h.param g.param f.param).hom := rfl
@[simp] theorem leftUnitor_hom_mor {X Y : ActPara A D} (f : X ⟶ Y) :
    (Bicategory.leftUnitor f).hom.mor = (ρ_ f.param).hom := rfl
@[simp] theorem leftUnitor_inv_mor {X Y : ActPara A D} (f : X ⟶ Y) :
    (Bicategory.leftUnitor f).inv.mor = (ρ_ f.param).inv := rfl
@[simp] theorem rightUnitor_hom_mor {X Y : ActPara A D} (f : X ⟶ Y) :
    (Bicategory.rightUnitor f).hom.mor = (λ_ f.param).hom := rfl
@[simp] theorem rightUnitor_inv_mor {X Y : ActPara A D} (f : X ⟶ Y) :
    (Bicategory.rightUnitor f).inv.mor = (λ_ f.param).inv := rfl

/-- Lift a morphism `f : X.as ⟶ Y.as` in `D` to a trivially parameterized 1-morphism
`X ⟶ Y` in `ActPara A D` with parameter `𝟙_ A`. -/
def liftHom {X Y : ActPara A D} (f : X.as ⟶ Y.as) : X ⟶ Y :=
  ⟨𝟙_ A, (λₗ X.as).hom ≫ f⟩

theorem liftHom_def {X Y : ActPara A D} (f : X.as ⟶ Y.as) :
    liftHom (A := A) (X := X) (Y := Y) f = ⟨𝟙_ A, (λₗ X.as).hom ≫ f⟩ := rfl
@[simp] theorem liftHom_param {X Y : ActPara A D} (f : X.as ⟶ Y.as) :
    (liftHom (A := A) (X := X) (Y := Y) f).param = 𝟙_ A := rfl
@[simp] theorem liftHom_hom {X Y : ActPara A D} (f : X.as ⟶ Y.as) :
    (liftHom (A := A) (X := X) (Y := Y) f).hom = (λₗ X.as).hom ≫ f := rfl

/-- Composition of two lifted 1-morphisms is canonically 2-isomorphic to the lift of their
composite in `D`. -/
def liftHomCompIso {X Y Z : ActPara A D} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    liftHom (A := A) (X := X) (Y := Y) f ≫ liftHom (A := A) (X := Y) (Y := Z) g ≅
      liftHom (A := A) (X := X) (Y := Z) (f ≫ g) :=
  isoMk (λ_ (𝟙_ A)) (by
    dsimp only [comp_param, comp_hom, liftHom_param, liftHom_hom]
    rw [unitors_equal, MonoidalLeftAction.rightUnitor_actionHom_assoc,
      MonoidalLeftAction.actionHomRight_comp_assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality_assoc])

@[simp]
theorem liftHomCompIso_hom_mor {X Y Z : ActPara A D} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    (liftHomCompIso (A := A) (X := X) (Y := Y) (Z := Z) f g).hom.mor = (λ_ (𝟙_ A)).hom := rfl
@[simp]
theorem liftHomCompIso_inv_mor {X Y Z : ActPara A D} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    (liftHomCompIso (A := A) (X := X) (Y := Y) (Z := Z) f g).inv.mor = (λ_ (𝟙_ A)).inv := rfl

/-- Lift an isomorphism `e : X.as ≅ Y.as` in `D` to an internal adjoint equivalence `X ≌ Y`
in `ActPara A D`. -/
def liftEquiv {X Y : ActPara A D} (e : X.as ≅ Y.as) : Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := liftHom e.hom) (g := liftHom e.inv)
    (isoMk (λ_ (𝟙_ A)).symm (by
      have h := (liftHomCompIso (A := A) (X := X) (Y := Y) (Z := X) e.hom e.inv).inv.comm
      simpa [e.hom_inv_id] using h))
    (isoMk (λ_ (𝟙_ A)) (by
      simp [e.inv_hom_id]))

@[simp] theorem liftEquiv_hom {X Y : ActPara A D} (e : X.as ≅ Y.as) :
    (liftEquiv (A := A) (X := X) (Y := Y) e).hom = liftHom e.hom := rfl
@[simp] theorem liftEquiv_inv {X Y : ActPara A D} (e : X.as ≅ Y.as) :
    (liftEquiv (A := A) (X := X) (Y := Y) e).inv = liftHom e.inv := rfl

private theorem isIso_of_equiv_liftHom {X Y : ActPara A D} (k : X.as ⟶ Y.as)
    (g : Y ⟶ X) (unit : 𝟙 X ≅ liftHom k ≫ g) (counit : g ≫ liftHom k ≅ 𝟙 Y) :
    IsIso k := by
  let u : 𝟙_ A ⟶ g.param ⊗ 𝟙_ A := unit.hom.mor
  let c : 𝟙_ A ⟶ 𝟙_ A ⊗ g.param := counit.inv.mor
  have hunit : (u ⊵ₗ X.as) ≫ (αₗ g.param (𝟙_ A) X.as).hom ≫
      g.param ⊴ₗ ((λₗ X.as).hom ≫ k) ≫ g.hom = (λₗ X.as).hom := by
    simpa [u] using unit.hom.comm
  have hcounit : (c ⊵ₗ Y.as) ≫ (αₗ (𝟙_ A) g.param Y.as).hom ≫
      (𝟙_ A) ⊴ₗ g.hom ≫ (λₗ X.as).hom ≫ k = (λₗ Y.as).hom := by
    simpa [c] using counit.inv.comm
  let kL : Y.as ⟶ X.as :=
    (λₗ Y.as).inv ≫ ((u ≫ (ρ_ g.param).hom) ⊵ₗ Y.as) ≫ g.hom
  let kR : Y.as ⟶ X.as :=
    (λₗ Y.as).inv ≫ (c ⊵ₗ Y.as) ≫ (αₗ (𝟙_ A) g.param Y.as).hom ≫
      (𝟙_ A) ⊴ₗ g.hom ≫ (λₗ X.as).hom
  have hL : k ≫ kL = 𝟙 X.as := by
    dsimp only [kL]
    rw [← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
      MonoidalLeftAction.comp_actionHomLeft_assoc,
      MonoidalLeftAction.action_exchange_assoc,
      MonoidalLeftAction.rightUnitor_actionHom_assoc]
    have hnat : ((g.param ⊗ 𝟙_ A) ⊴ₗ k) ≫ (αₗ g.param (𝟙_ A) Y.as).hom ≫
        g.param ⊴ₗ (λₗ Y.as).hom =
      (αₗ g.param (𝟙_ A) X.as).hom ≫ g.param ⊴ₗ ((λₗ X.as).hom ≫ k) := by
      rw [MonoidalLeftAction.tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc,
        ← MonoidalLeftAction.actionHomRight_comp,
        MonoidalLeftAction.actionUnitIso_hom_naturality]
    rw [← Category.assoc ((αₗ g.param (𝟙_ A) Y.as).hom),
      ← Category.assoc ((g.param ⊗ 𝟙_ A) ⊴ₗ k), hnat]
    simp only [Category.assoc, hunit, Iso.inv_hom_id]
  have hR : kR ≫ k = 𝟙 Y.as := by
    dsimp only [kR]
    simp only [Category.assoc, hcounit, Iso.inv_hom_id]
  have hLR : kL = kR := by
    calc
      kL = (kR ≫ k) ≫ kL := by rw [hR, Category.id_comp]
      _ = kR ≫ (k ≫ kL) := Category.assoc _ _ _
      _ = kR := by rw [hL, Category.comp_id]
  exact ⟨⟨kL, hL, hLR ▸ hR⟩⟩

/-- A lifted 1-morphism `liftHom k : X ⟶ Y` in `ActPara A D` is the forward map of an internal
adjoint equivalence `X ≌ Y` if and only if `k : X.as ⟶ Y.as` is an isomorphism in `D`. -/
theorem isEquiv_liftHom_iff_isIso {X Y : ActPara A D} (k : X.as ⟶ Y.as) :
    (∃ e : Bicategory.Equivalence X Y, e.hom = liftHom k) ↔ IsIso k := by
  constructor
  · rintro ⟨e, he⟩
    exact isIso_of_equiv_liftHom k e.inv
      (e.unit ≪≫ Bicategory.whiskerRightIso (eqToIso he) e.inv)
      (Bicategory.whiskerLeftIso e.inv (eqToIso he).symm ≪≫ e.counit)
  · intro hk
    exact ⟨liftEquiv (asIso k), rfl⟩

end BicategoryStructure

section GroupoidHom

variable {A : Type u₁} [Groupoid.{v₁} A] [MonoidalCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction A D]

/-- When the acting monoidal category `A` is a groupoid, each hom-category `ActPara.Hom X Y` is
a groupoid. -/
instance instGroupoidHom (X Y : ActPara A D) : Groupoid.{v₁} (Hom X Y) where
  toCategory := instCategoryHom X Y
  inv α := ⟨Groupoid.inv α.mor, by
    rw [← α.comm, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Groupoid.inv_comp,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp]⟩
  inv_comp α := by ext; exact Groupoid.inv_comp α.mor
  comp_inv α := by ext; exact Groupoid.comp_inv α.mor

@[simp]
theorem groupoid_inv_mor {X Y : ActPara A D} {f g : Hom X Y} (α : f ⟶ g) :
    (Groupoid.inv α).mor = Groupoid.inv α.mor := rfl

end GroupoidHom

/-! ### Section 3: Symmetric monoidal structure on `ActPara A D` -/

section TensorObjects

variable {A : Type u₁} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Tensor product of objects in `ActPara A D`. -/
def tensorObj (X Y : ActPara A D) : ActPara A D := of (X.as ⊗ Y.as)

theorem tensorObj_def :
    (tensorObj (A := A) (D := D)) = fun X Y => of (X.as ⊗ Y.as) := rfl
@[simp] theorem tensorObj_as (X Y : ActPara A D) : (tensorObj X Y).as = X.as ⊗ Y.as := rfl

/-- Tensor unit object in `ActPara A D`. -/
def tensorUnit : ActPara A D := of (𝟙_ D)

theorem tensorUnit_def : (tensorUnit (A := A) (D := D)) = of (𝟙_ D) := rfl
@[simp] theorem tensorUnit_as : (tensorUnit (A := A) (D := D)).as = 𝟙_ D := rfl

end TensorObjects

section LiftedStructural

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [MonoidalLeftAction A D]

/-- Associator 1-morphism in `ActPara A D`, lifted from the associator of `D`. -/
def associatorHom (X Y Z : ActPara A D) :
    tensorObj (tensorObj X Y) Z ⟶ tensorObj X (tensorObj Y Z) :=
  liftHom (α_ X.as Y.as Z.as).hom

theorem associatorHom_def (X Y Z : ActPara A D) :
    associatorHom (A := A) X Y Z = liftHom (α_ X.as Y.as Z.as).hom := rfl
@[simp] theorem associatorHom_param (X Y Z : ActPara A D) :
    (associatorHom (A := A) X Y Z).param = 𝟙_ A := rfl
@[simp] theorem associatorHom_hom (X Y Z : ActPara A D) :
    (associatorHom (A := A) X Y Z).hom =
      (λₗ ((X.as ⊗ Y.as) ⊗ Z.as)).hom ≫ (α_ X.as Y.as Z.as).hom := rfl

/-- Associator internal adjoint equivalence in `ActPara A D`. -/
def associatorEquiv (X Y Z : ActPara A D) :
    Bicategory.Equivalence (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z)) :=
  liftEquiv (α_ X.as Y.as Z.as)

@[simp] theorem associatorEquiv_hom (X Y Z : ActPara A D) :
    (associatorEquiv (A := A) X Y Z).hom = associatorHom X Y Z := rfl
@[simp] theorem associatorEquiv_inv (X Y Z : ActPara A D) :
    (associatorEquiv (A := A) X Y Z).inv = liftHom (α_ X.as Y.as Z.as).inv := rfl

/-- Left unitor 1-morphism in `ActPara A D`, lifted from the left unitor of `D`. -/
def leftUnitorHom (X : ActPara A D) : tensorObj tensorUnit X ⟶ X := liftHom (λ_ X.as).hom

theorem leftUnitorHom_def (X : ActPara A D) :
    leftUnitorHom (A := A) X = liftHom (λ_ X.as).hom := rfl
@[simp] theorem leftUnitorHom_param (X : ActPara A D) :
    (leftUnitorHom (A := A) X).param = 𝟙_ A := rfl
@[simp] theorem leftUnitorHom_hom (X : ActPara A D) :
    (leftUnitorHom (A := A) X).hom = (λₗ (𝟙_ D ⊗ X.as)).hom ≫ (λ_ X.as).hom := rfl

/-- Left unitor internal adjoint equivalence in `ActPara A D`. -/
def leftUnitorEquiv (X : ActPara A D) :
    Bicategory.Equivalence (tensorObj tensorUnit X) X := liftEquiv (λ_ X.as)

@[simp] theorem leftUnitorEquiv_hom (X : ActPara A D) :
    (leftUnitorEquiv (A := A) X).hom = leftUnitorHom X := rfl
@[simp] theorem leftUnitorEquiv_inv (X : ActPara A D) :
    (leftUnitorEquiv (A := A) X).inv = liftHom (λ_ X.as).inv := rfl

/-- Right unitor 1-morphism in `ActPara A D`, lifted from the right unitor of `D`. -/
def rightUnitorHom (X : ActPara A D) : tensorObj X tensorUnit ⟶ X := liftHom (ρ_ X.as).hom

theorem rightUnitorHom_def (X : ActPara A D) :
    rightUnitorHom (A := A) X = liftHom (ρ_ X.as).hom := rfl
@[simp] theorem rightUnitorHom_param (X : ActPara A D) :
    (rightUnitorHom (A := A) X).param = 𝟙_ A := rfl
@[simp] theorem rightUnitorHom_hom (X : ActPara A D) :
    (rightUnitorHom (A := A) X).hom = (λₗ (X.as ⊗ 𝟙_ D)).hom ≫ (ρ_ X.as).hom := rfl

/-- Right unitor internal adjoint equivalence in `ActPara A D`. -/
def rightUnitorEquiv (X : ActPara A D) :
    Bicategory.Equivalence (tensorObj X tensorUnit) X := liftEquiv (ρ_ X.as)

@[simp] theorem rightUnitorEquiv_hom (X : ActPara A D) :
    (rightUnitorEquiv (A := A) X).hom = rightUnitorHom X := rfl
@[simp] theorem rightUnitorEquiv_inv (X : ActPara A D) :
    (rightUnitorEquiv (A := A) X).inv = liftHom (ρ_ X.as).inv := rfl

/-- Symmetric braiding 1-morphism in `ActPara A D`, lifted from the braiding of `D`. -/
def braidingHom [BraidedCategory D] (X Y : ActPara A D) : tensorObj X Y ⟶ tensorObj Y X :=
  liftHom (β_ X.as Y.as).hom

theorem braidingHom_def [BraidedCategory D] (X Y : ActPara A D) :
    braidingHom (A := A) X Y = liftHom (β_ X.as Y.as).hom := rfl
@[simp] theorem braidingHom_param [BraidedCategory D] (X Y : ActPara A D) :
    (braidingHom (A := A) X Y).param = 𝟙_ A := rfl
@[simp] theorem braidingHom_hom [BraidedCategory D] (X Y : ActPara A D) :
    (braidingHom (A := A) X Y).hom = (λₗ (X.as ⊗ Y.as)).hom ≫ (β_ X.as Y.as).hom := rfl

/-- Symmetric braiding internal adjoint equivalence in `ActPara A D`. -/
def braidingEquiv [BraidedCategory D] (X Y : ActPara A D) :
    Bicategory.Equivalence (tensorObj X Y) (tensorObj Y X) := liftEquiv (β_ X.as Y.as)

@[simp] theorem braidingEquiv_hom [BraidedCategory D] (X Y : ActPara A D) :
    (braidingEquiv (A := A) X Y).hom = braidingHom X Y := rfl
@[simp] theorem braidingEquiv_inv [BraidedCategory D] (X Y : ActPara A D) :
    (braidingEquiv (A := A) X Y).inv = liftHom (β_ X.as Y.as).inv := rfl

/-- Symmetry 2-isomorphism `braidingHom X Y ≫ braidingHom Y X ≅ 𝟙 (tensorObj X Y)` in
`ActPara A D`. -/
def braidingSymmetry [SymmetricCategory D] (X Y : ActPara A D) :
    braidingHom (A := A) X Y ≫ braidingHom Y X ≅ 𝟙 (tensorObj X Y) :=
  isoMk (λ_ (𝟙_ A)) (by
    change (λ_ (𝟙_ A)).hom ⊵ₗ (X.as ⊗ Y.as) ≫ (λₗ (X.as ⊗ Y.as)).hom =
      (αₗ (𝟙_ A) (𝟙_ A) (X.as ⊗ Y.as)).hom ≫
        𝟙_ A ⊴ₗ ((λₗ (X.as ⊗ Y.as)).hom ≫ (β_ X.as Y.as).hom) ≫
        (λₗ (Y.as ⊗ X.as)).hom ≫ (β_ Y.as X.as).hom
    rw [unitors_equal, MonoidalLeftAction.rightUnitor_actionHom_assoc,
      MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc,
      SymmetricCategory.symmetry, Category.comp_id])

@[simp] theorem braidingSymmetry_hom_mor [SymmetricCategory D] (X Y : ActPara A D) :
    (braidingSymmetry (A := A) X Y).hom.mor = (λ_ (𝟙_ A)).hom := rfl
@[simp] theorem braidingSymmetry_inv_mor [SymmetricCategory D] (X Y : ActPara A D) :
    (braidingSymmetry (A := A) X Y).inv.mor = (λ_ (𝟙_ A)).inv := rfl

end LiftedStructural

section SymmetricMonoidal

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalLeftAction A D] [MonoidalActegory A D]

/-- Tensor product of 1-morphisms in `ActPara A D`, defined via the monoidal actegory
interchanger. -/
def tensorHom {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorObj X X' ⟶ tensorObj Y Y' where
  param := f.param ⊗ g.param
  hom := (MonoidalActegory.interchanger f.param g.param X.as X'.as).hom ≫ (f.hom ⊗ₘ g.hom)

theorem tensorHom_def {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHom f g =
      ⟨f.param ⊗ g.param,
        (MonoidalActegory.interchanger f.param g.param X.as X'.as).hom ≫ (f.hom ⊗ₘ g.hom)⟩ := rfl
@[simp] theorem tensorHom_param {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (tensorHom f g).param = f.param ⊗ g.param := rfl
@[simp] theorem tensorHom_hom {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (tensorHom f g).hom =
      (MonoidalActegory.interchanger f.param g.param X.as X'.as).hom ≫ (f.hom ⊗ₘ g.hom) := rfl

/-- Tensor product of 2-morphisms in `ActPara A D`. -/
def tensorHom₂ {X X' Y Y' : ActPara A D} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : X' ⟶ Y'}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) : tensorHom f₁ g₁ ⟶ tensorHom f₂ g₂ where
  mor := α.mor ⊗ₘ β.mor
  comm := by
    simp only [tensorHom_param, tensorHom_hom, tensorObj_as,
      MonoidalActegory.interchanger_natural_left_assoc]
    rw [tensorHom_comp_tensorHom, α.comm, β.comm]

@[simp] theorem tensorHom₂_mor {X X' Y Y' : ActPara A D} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : X' ⟶ Y'}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) : (tensorHom₂ α β).mor = α.mor ⊗ₘ β.mor := rfl
@[simp] theorem tensorHom₂_id {X X' Y Y' : ActPara A D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHom₂ (𝟙 f) (𝟙 g) = 𝟙 (tensorHom f g) := by ext; simp
@[simp] theorem tensorHom₂_comp {X X' Y Y' : ActPara A D} {f₁ f₂ f₃ : X ⟶ Y} {g₁ g₂ g₃ : X' ⟶ Y'}
    (α₁ : f₁ ⟶ f₂) (α₂ : f₂ ⟶ f₃) (β₁ : g₁ ⟶ g₂) (β₂ : g₂ ⟶ g₃) :
    tensorHom₂ (α₁ ≫ α₂) (β₁ ≫ β₂) = tensorHom₂ α₁ β₁ ≫ tensorHom₂ α₂ β₂ := by
  ext; simp [tensorHom_comp_tensorHom]

/-- Canonical 2-isomorphism `tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (tensorObj X Y)` expressing unitality of
the tensor product on 1-morphisms. -/
def tensorHomIdIso (X Y : ActPara A D) : tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (tensorObj X Y) :=
  (isoMk (λ_ (𝟙_ A)).symm (by
    simpa [tensorHom_hom, tensorObj_as] using
      MonoidalActegory.interchanger_actionUnit (A := A) X.as Y.as)).symm

@[simp] theorem tensorHomIdIso_hom_mor (X Y : ActPara A D) :
    (tensorHomIdIso X Y).hom.mor = (λ_ (𝟙_ A)).hom := rfl
@[simp] theorem tensorHomIdIso_inv_mor (X Y : ActPara A D) :
    (tensorHomIdIso X Y).inv.mor = (λ_ (𝟙_ A)).inv := rfl

/-- Canonical 2-isomorphism expressing the interchange law
`tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) ≅ tensorHom f₁ f₂ ≫ tensorHom g₁ g₂`. -/
def tensorHomCompIso {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ActPara A D}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) ≅ tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ :=
  (isoMk
    { hom := tensorμ g₁.param g₂.param f₁.param f₂.param
      inv := tensorδ g₁.param g₂.param f₁.param f₂.param }
    (by
      simp only [comp_param, comp_hom, tensorHom_param, tensorHom_hom, tensorObj_as]
      rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
        MonoidalActegory.interchanger_actionAssoc_assoc]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        MonoidalActegory.interchanger_natural_right_assoc])).symm

@[simp] theorem tensorHomCompIso_hom_mor {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ActPara A D}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    (tensorHomCompIso f₁ g₁ f₂ g₂).hom.mor = tensorδ g₁.param g₂.param f₁.param f₂.param := rfl
@[simp] theorem tensorHomCompIso_inv_mor {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ActPara A D}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    (tensorHomCompIso f₁ g₁ f₂ g₂).inv.mor = tensorμ g₁.param g₂.param f₁.param f₂.param := rfl

/-- Naturality 2-isomorphism for the associator of `ActPara A D`. -/
def associatorNaturality {X X' Y Y' Z Z' : ActPara A D}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ associatorHom X' Y' Z' ≅
      associatorHom X Y Z ≫ tensorHom f (tensorHom g h) :=
  isoMk
    (λ_ ((f.param ⊗ g.param) ⊗ h.param) ≪≫ α_ f.param g.param h.param ≪≫
      (ρ_ (f.param ⊗ (g.param ⊗ h.param))).symm)
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, comp_param, comp_hom, tensorHom_param,
        tensorHom_hom, associatorHom_param, associatorHom_hom, tensorObj_as]
      rw [MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.rightUnitor_actionHom_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc (ρ_ _).inv, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        MonoidalLeftAction.leftUnitor_actionHom_assoc,
        ← MonoidalLeftAction.actionHom_def_assoc]
      have hR :
          f.hom ⊗ₘ
            ((MonoidalActegory.interchanger g.param h.param Y.as Z.as).hom ≫ (g.hom ⊗ₘ h.hom)) =
          ((f.param ⊙ₗ X.as) ◁ (MonoidalActegory.interchanger g.param h.param Y.as Z.as).hom) ≫
            (f.hom ⊗ₘ (g.hom ⊗ₘ h.hom)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have hL :
          ((MonoidalActegory.interchanger f.param g.param X.as Y.as).hom ≫ (f.hom ⊗ₘ g.hom)) ⊗ₘ
            h.hom =
          ((MonoidalActegory.interchanger f.param g.param X.as Y.as).hom ▷ (h.param ⊙ₗ Z.as)) ≫
            ((f.hom ⊗ₘ g.hom) ⊗ₘ h.hom) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [hR, hL, ← MonoidalActegory.interchanger_associator_assoc]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
      congr 1
      rw [MonoidalCategory.associator_naturality])

@[simp] theorem associatorNaturality_hom_mor {X X' Y Y' Z Z' : ActPara A D}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (associatorNaturality f g h).hom.mor =
      (λ_ ((f.param ⊗ g.param) ⊗ h.param)).hom ≫ (α_ f.param g.param h.param).hom ≫
        (ρ_ (f.param ⊗ (g.param ⊗ h.param))).inv := rfl

/-- Naturality 2-isomorphism for the left unitor of `ActPara A D`. -/
def leftUnitorNaturality {X Y : ActPara A D} (f : X ⟶ Y) :
    tensorHom (𝟙 tensorUnit) f ≫ leftUnitorHom Y ≅ leftUnitorHom X ≫ f :=
  isoMk (λ_ (𝟙_ A ⊗ f.param) ≪≫ λ_ f.param ≪≫ (ρ_ f.param).symm)
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, comp_param, comp_hom, tensorHom_param,
        tensorHom_hom, leftUnitorHom_param, leftUnitorHom_hom, id_param, id_hom,
        tensorObj_as, tensorUnit_as]
      rw [MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.rightUnitor_actionHom_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc (ρ_ _).inv, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        MonoidalLeftAction.leftUnitor_actionHom_assoc,
        ← MonoidalLeftAction.actionHom_def_assoc,
        ← MonoidalActegory.interchanger_leftUnitor_assoc]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
      rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality])

@[simp] theorem leftUnitorNaturality_hom_mor {X Y : ActPara A D} (f : X ⟶ Y) :
    (leftUnitorNaturality f).hom.mor =
      (λ_ (𝟙_ A ⊗ f.param)).hom ≫ (λ_ f.param).hom ≫ (ρ_ f.param).inv := rfl

/-- Naturality 2-isomorphism for the right unitor of `ActPara A D`. -/
def rightUnitorNaturality {X Y : ActPara A D} (f : X ⟶ Y) :
    tensorHom f (𝟙 tensorUnit) ≫ rightUnitorHom Y ≅ rightUnitorHom X ≫ f :=
  isoMk (λ_ (f.param ⊗ 𝟙_ A))
    (by
      simp only [comp_param, comp_hom, tensorHom_param, tensorHom_hom, rightUnitorHom_param,
        rightUnitorHom_hom, id_param, id_hom, tensorObj_as, tensorUnit_as]
      rw [MonoidalLeftAction.leftUnitor_actionHom_assoc,
        MonoidalLeftAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.rightUnitor_actionHom_assoc,
        ← MonoidalLeftAction.actionHom_def_assoc,
        ← MonoidalActegory.interchanger_rightUnitor_assoc]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
      rw [tensorHom_def', Category.assoc, MonoidalCategory.rightUnitor_naturality])

@[simp] theorem rightUnitorNaturality_hom_mor {X Y : ActPara A D} (f : X ⟶ Y) :
    (rightUnitorNaturality f).hom.mor = (λ_ (f.param ⊗ 𝟙_ A)).hom := rfl

/-- Naturality 2-isomorphism for the symmetric braiding of `ActPara A D`. -/
def braidingNaturality {X X' Y Y' : ActPara A D} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom f g ≫ braidingHom X' Y' ≅ braidingHom X Y ≫ tensorHom g f :=
  isoMk (λ_ (f.param ⊗ g.param) ≪≫ β_ f.param g.param ≪≫ (ρ_ (g.param ⊗ f.param)).symm)
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, comp_param, comp_hom, tensorHom_param,
        tensorHom_hom, braidingHom_param, braidingHom_hom, tensorObj_as]
      rw [MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.rightUnitor_actionHom_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc (ρ_ _).inv, Iso.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        MonoidalLeftAction.leftUnitor_actionHom_assoc,
        ← MonoidalLeftAction.actionHom_def_assoc,
        ← MonoidalActegory.interchanger_braiding_assoc]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
      rw [BraidedCategory.braiding_naturality])

@[simp] theorem braidingNaturality_hom_mor {X X' Y Y' : ActPara A D}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidingNaturality f g).hom.mor =
      (λ_ (f.param ⊗ g.param)).hom ≫ (β_ f.param g.param).hom ≫
        (ρ_ (g.param ⊗ f.param)).inv := rfl

end SymmetricMonoidal

/-! ### Section 4: Concrete non-vacuity witnesses -/

/-- Concrete symmetric monoidal actegory witness on `ActByFunctor (𝟭 (Type 0))` induced by the
identity strong braided monoidal functor on `Type 0`. -/
@[instance_reducible]
noncomputable def typeActegoryWitness :
    MonoidalActegory (Type 0) (ActByFunctor (𝟭 (Type 0))) :=
  inferInstance

theorem typeActegoryWitness_def :
    typeActegoryWitness = ActByFunctor.instMonoidalActegory (𝟭 (Type 0)) := rfl

/-- A non-trivial 1-morphism `of ℕ ⟶ of ℕ` in `ActPara (Type 0) (ActByFunctor (𝟭 (Type 0)))`
with parameter space `ℕ` acting by addition `(p, x) ↦ p + x`. -/
def typeAddHom :
    (ActPara.of (ActByFunctor.of (𝟭 (Type 0)) ℕ) :
        ActPara (Type 0) (ActByFunctor (𝟭 (Type 0)))) ⟶
      ActPara.of (ActByFunctor.of (𝟭 (Type 0)) ℕ) where
  param := ℕ
  hom := TypeCat.ofHom (fun p : ℕ × ℕ => p.1 + p.2)

theorem typeAddHom_def : typeAddHom = ⟨ℕ, TypeCat.ofHom (fun p : ℕ × ℕ => p.1 + p.2)⟩ := rfl
@[simp] theorem typeAddHom_param : typeAddHom.param = ℕ := rfl
@[simp] theorem typeAddHom_hom_apply (p : ℕ × ℕ) :
    (show ℕ × ℕ ⟶ ℕ from typeAddHom.hom) p = p.1 + p.2 := rfl

end ActPara

end CategoryTheory
