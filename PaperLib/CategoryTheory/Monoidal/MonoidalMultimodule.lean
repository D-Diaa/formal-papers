/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.MonoidalComp

/-!
# Monoidal Multimodule Categories

Develops monoidal multimodule categories (`PaperLib.CategoryTheory.MonoidalMultimodule`) over
families of left and right acting monoidal categories, their bimodule and symmetric monoidal
embeddings (`PaperLib.CategoryTheory.MonoidalMultimodule.ofBimodule`,
`PaperLib.CategoryTheory.MonoidalMultimodule.ofSymmetric`), multimodule linear functors
(`PaperLib.CategoryTheory.Functor.MultimoduleLinear`), multimodule linear natural transformations
(`PaperLib.CategoryTheory.NatTrans.IsMultimoduleLinear`), and multimodule functor categories
(`PaperLib.CategoryTheory.MultimoduleFunCat`) at full universe generality.

## Main declarations

* `PaperLib.CategoryTheory.MonoidalMultimodule`: monoidal multimodule structure with pairwise
  `(C i, D j)`-bimodule associators, involutive left and right commutation isomorphisms, and all
  four triple mutual-coherence hexagons.
* `PaperLib.CategoryTheory.MonoidalMultimodule.ofBimodule`,
  `PaperLib.CategoryTheory.MonoidalMultimodule.ofSymmetric`: canonical multimodule instances from
  a monoidal bimodule category and from a symmetric monoidal category.
* `PaperLib.CategoryTheory.Functor.MultimoduleLinear`,
  `PaperLib.CategoryTheory.Functor.MultimoduleLinear.id`,
  `PaperLib.CategoryTheory.Functor.MultimoduleLinear.comp`: multimodule linear functors and their
  identity and composition operations.
* `PaperLib.CategoryTheory.NatTrans.IsMultimoduleLinear`,
  `PaperLib.CategoryTheory.MultimoduleFunCat`,
  `PaperLib.CategoryTheory.MultimoduleFunCat.instFaithfulForget`: multimodule linear natural
  transformations and the category of multimodule functors with its faithful forgetful functor.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, American Mathematical Society, 2015, DOI `10.1090/surv/205`.
* V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in
  Mathematics 322, Birkhäuser, 2017, DOI `10.1007/978-3-319-49834-8`.
-/

public section

universe w₁ w₂ u u₁ u₂ u₃ v v₁ v₂ v₃

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction

/-- A `({C_i}_{i ∈ I}, {D_j}_{j ∈ J})`-multimodule category structure on `M` equips a family of
left actions of `C i` and right actions of `D j` on `M` with pairwise `(C i, D j)`-bimodule
structures and coherent pairwise commutation isomorphisms between distinct left actions and
between distinct right actions, satisfying all four triple mutual-coherence hexagons (left and
right 3-way Yang–Baxter hexagons and the two mixed left–right hexagons). -/
class MonoidalMultimodule (I : Type w₁) (J : Type w₂)
    (C : I → Type u₁) (D : J → Type u₂) (M : Type u₃)
    [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)] [Category.{v₃} M]
    [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
    [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M] where
  /-- Pairwise `(C i, D j)`-bimodule structures for all `i : I` and `j : J`. -/
  leftRightAssoc (i : I) (j : J) : MonoidalBimodule (C i) (D j) M
  /-- Commutation isomorphism between distinct left actions `C i₁` and `C i₂`. -/
  leftComm {i₁ i₂ : I} (h : i₁ ≠ i₂) (c₁ : C i₁) (c₂ : C i₂) (m : M) :
    c₁ ⊙ₗ (c₂ ⊙ₗ m) ≅ c₂ ⊙ₗ (c₁ ⊙ₗ m)
  /-- Naturality of `leftComm` in all three arguments. -/
  leftComm_naturality {i₁ i₂ : I} (h : i₁ ≠ i₂) {c₁ c₁' : C i₁} {c₂ c₂' : C i₂} {m m' : M}
      (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (g : m ⟶ m') :
      (f₁ ⊙ₗₘ (f₂ ⊙ₗₘ g)) ≫ (leftComm h c₁' c₂' m').hom =
        (leftComm h c₁ c₂ m).hom ≫ (f₂ ⊙ₗₘ (f₁ ⊙ₗₘ g)) := by cat_disch
  /-- Symmetry (involution) of `leftComm`. -/
  leftComm_symm {i₁ i₂ : I} (h : i₁ ≠ i₂) (c₁ : C i₁) (c₂ : C i₂) (m : M) :
      (leftComm h c₁ c₂ m).hom ≫ (leftComm h.symm c₂ c₁ m).hom = 𝟙 _ := by cat_disch
  /-- Compatibility of `leftComm` with the left unitor `λₗ`. -/
  leftComm_unit {i₁ i₂ : I} (h : i₁ ≠ i₂) (c₂ : C i₂) (m : M) :
      (λₗ[C i₁] (c₂ ⊙ₗ m)).hom =
        (leftComm h (𝟙_ (C i₁)) c₂ m).hom ≫ c₂ ⊴ₗ (λₗ[C i₁] m).hom := by cat_disch
  /-- Compatibility of `leftComm` with the left associator `αₗ`. -/
  leftComm_assoc {i₁ i₂ : I} (h : i₁ ≠ i₂) (c₁ c₁' : C i₁) (c₂ : C i₂) (m : M) :
      (αₗ c₁ c₁' (c₂ ⊙ₗ m)).hom ≫ c₁ ⊴ₗ (leftComm h c₁' c₂ m).hom ≫
        (leftComm h c₁ c₂ (c₁' ⊙ₗ m)).hom =
      (leftComm h (c₁ ⊗ c₁') c₂ m).hom ≫ c₂ ⊴ₗ (αₗ c₁ c₁' m).hom := by cat_disch
  /-- 3-way left Yang–Baxter hexagon for pairwise distinct left actions `C i₁`, `C i₂`, `C i₃`. -/
  leftComm_hexagon {i₁ i₂ i₃ : I} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
      (c₁ : C i₁) (c₂ : C i₂) (c₃ : C i₃) (m : M) :
      (leftComm h₁₂ c₁ c₂ (c₃ ⊙ₗ m)).hom ≫ c₂ ⊴ₗ (leftComm h₁₃ c₁ c₃ m).hom ≫
        (leftComm h₂₃ c₂ c₃ (c₁ ⊙ₗ m)).hom =
      c₁ ⊴ₗ (leftComm h₂₃ c₂ c₃ m).hom ≫ (leftComm h₁₃ c₁ c₃ (c₂ ⊙ₗ m)).hom ≫
        c₃ ⊴ₗ (leftComm h₁₂ c₁ c₂ m).hom := by cat_disch
  /-- Commutation isomorphism between distinct right actions `D j₁` and `D j₂`. -/
  rightComm {j₁ j₂ : J} (h : j₁ ≠ j₂) (m : M) (d₁ : D j₁) (d₂ : D j₂) :
    (m ⊙ᵣ d₁) ⊙ᵣ d₂ ≅ (m ⊙ᵣ d₂) ⊙ᵣ d₁
  /-- Naturality of `rightComm` in all three arguments. -/
  rightComm_naturality {j₁ j₂ : J} (h : j₁ ≠ j₂) {m m' : M} {d₁ d₁' : D j₁} {d₂ d₂' : D j₂}
      (g : m ⟶ m') (f₁ : d₁ ⟶ d₁') (f₂ : d₂ ⟶ d₂') :
      ((g ⊙ᵣₘ f₁) ⊙ᵣₘ f₂) ≫ (rightComm h m' d₁' d₂').hom =
        (rightComm h m d₁ d₂).hom ≫ ((g ⊙ᵣₘ f₂) ⊙ᵣₘ f₁) := by cat_disch
  /-- Symmetry (involution) of `rightComm`. -/
  rightComm_symm {j₁ j₂ : J} (h : j₁ ≠ j₂) (m : M) (d₁ : D j₁) (d₂ : D j₂) :
      (rightComm h m d₁ d₂).hom ≫ (rightComm h.symm m d₂ d₁).hom = 𝟙 _ := by cat_disch
  /-- Compatibility of `rightComm` with the right unitor `ρᵣ`. -/
  rightComm_unit {j₁ j₂ : J} (h : j₁ ≠ j₂) (m : M) (d₂ : D j₂) :
      (ρᵣ[D j₁] m).hom ⊵ᵣ d₂ =
        (rightComm h m (𝟙_ (D j₁)) d₂).hom ≫ (ρᵣ[D j₁] (m ⊙ᵣ d₂)).hom := by cat_disch
  /-- Compatibility of `rightComm` with the right associator `αᵣ`. -/
  rightComm_assoc {j₁ j₂ : J} (h : j₁ ≠ j₂) (m : M) (d₁ d₁' : D j₁) (d₂ : D j₂) :
      (αᵣ m d₁ d₁').inv ⊵ᵣ d₂ ≫ (rightComm h m (d₁ ⊗ d₁') d₂).hom =
      (rightComm h (m ⊙ᵣ d₁) d₁' d₂).hom ≫ (rightComm h m d₁ d₂).hom ⊵ᵣ d₁' ≫
        (αᵣ (m ⊙ᵣ d₂) d₁ d₁').inv := by cat_disch
  /-- 3-way right Yang–Baxter hexagon for pairwise distinct right actions
  `D j₁`, `D j₂`, `D j₃`. -/
  rightComm_hexagon {j₁ j₂ j₃ : J} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
      (m : M) (d₁ : D j₁) (d₂ : D j₂) (d₃ : D j₃) :
      (rightComm h₁₂ m d₁ d₂).hom ⊵ᵣ d₃ ≫ (rightComm h₁₃ (m ⊙ᵣ d₂) d₁ d₃).hom ≫
        (rightComm h₂₃ m d₂ d₃).hom ⊵ᵣ d₁ =
      (rightComm h₂₃ (m ⊙ᵣ d₁) d₂ d₃).hom ≫ (rightComm h₁₃ m d₁ d₃).hom ⊵ᵣ d₂ ≫
        (rightComm h₁₂ (m ⊙ᵣ d₃) d₁ d₂).hom := by cat_disch
  /-- Mixed hexagon relating `leftComm` on distinct left actions `C i₁`, `C i₂` with the middle
  associators for a right action `D j`. -/
  leftComm_middleAssoc_hexagon {i₁ i₂ : I} (h : i₁ ≠ i₂) (j : J)
      (c₁ : C i₁) (c₂ : C i₂) (m : M) (d : D j) :
      (leftComm h c₁ c₂ m).hom ⊵ᵣ d ≫
        ((leftRightAssoc i₂ j).middleAssoc c₂ (c₁ ⊙ₗ m) d).hom ≫
        c₂ ⊴ₗ ((leftRightAssoc i₁ j).middleAssoc c₁ m d).hom =
      ((leftRightAssoc i₁ j).middleAssoc c₁ (c₂ ⊙ₗ m) d).hom ≫
        c₁ ⊴ₗ ((leftRightAssoc i₂ j).middleAssoc c₂ m d).hom ≫
        (leftComm h c₁ c₂ (m ⊙ᵣ d)).hom := by cat_disch
  /-- Mixed hexagon relating `rightComm` on distinct right actions `D j₁`, `D j₂` with the middle
  associators for a left action `C i`. -/
  rightComm_middleAssoc_hexagon (i : I) {j₁ j₂ : J} (h : j₁ ≠ j₂)
      (c : C i) (m : M) (d₁ : D j₁) (d₂ : D j₂) :
      (rightComm h (c ⊙ₗ m) d₁ d₂).hom ≫
        ((leftRightAssoc i j₂).middleAssoc c m d₂).hom ⊵ᵣ d₁ ≫
        ((leftRightAssoc i j₁).middleAssoc c (m ⊙ᵣ d₂) d₁).hom =
      ((leftRightAssoc i j₁).middleAssoc c m d₁).hom ⊵ᵣ d₂ ≫
        ((leftRightAssoc i j₂).middleAssoc c (m ⊙ᵣ d₁) d₂).hom ≫
        c ⊴ₗ (rightComm h m d₁ d₂).hom := by cat_disch

namespace MonoidalMultimodule

/-- Any `(C, D)`-bimodule category is canonically a monoidal multimodule category indexed by
singleton index types `PUnit` and `PUnit`. -/
@[expose, instance_reducible]
def ofBimodule (C : Type u₁) (D : Type u₂) (M : Type u₃)
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalBimodule C D M] :
    MonoidalMultimodule PUnit.{w₁ + 1} PUnit.{w₂ + 1} (fun _ => C) (fun _ => D) M where
  leftRightAssoc _ _ := inferInstance
  leftComm h := (h (Subsingleton.elim _ _)).elim
  leftComm_naturality h := (h (Subsingleton.elim _ _)).elim
  leftComm_symm h := (h (Subsingleton.elim _ _)).elim
  leftComm_unit h := (h (Subsingleton.elim _ _)).elim
  leftComm_assoc h := (h (Subsingleton.elim _ _)).elim
  leftComm_hexagon h := (h (Subsingleton.elim _ _)).elim
  rightComm h := (h (Subsingleton.elim _ _)).elim
  rightComm_naturality h := (h (Subsingleton.elim _ _)).elim
  rightComm_symm h := (h (Subsingleton.elim _ _)).elim
  rightComm_unit h := (h (Subsingleton.elim _ _)).elim
  rightComm_assoc h := (h (Subsingleton.elim _ _)).elim
  rightComm_hexagon h := (h (Subsingleton.elim _ _)).elim
  leftComm_middleAssoc_hexagon h := (h (Subsingleton.elim _ _)).elim
  rightComm_middleAssoc_hexagon _ {_ _} h := (h (Subsingleton.elim _ _)).elim

/-- The unique left–right bimodule structure of `MonoidalMultimodule.ofBimodule` is the given
`MonoidalBimodule` instance. -/
@[simp]
theorem ofBimodule_leftRightAssoc {C : Type u₁} {D : Type u₂} {M : Type u₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [hM : MonoidalBimodule C D M] (i : PUnit.{w₁ + 1}) (j : PUnit.{w₂ + 1}) :
    (ofBimodule C D M).leftRightAssoc i j = hM := rfl

section OfSymmetric

variable (I : Type w₁) (J : Type w₂) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

omit [SymmetricCategory C] in
private theorem assoc_whiskerLeft_whiskerRight
    (X Y Z W : C) (f : Y ⟶ Z) :
    X ◁ (f ▷ W) = (α_ X Y W).inv ≫ (X ◁ f) ▷ W ≫ (α_ X Z W).hom := by monoidal

omit [SymmetricCategory C] in
private theorem assoc_whiskerRight_tensor
    (X Y Z W : C) (f : X ⟶ Y) :
    f ▷ (Z ⊗ W) = (α_ X Z W).inv ≫ (f ▷ Z) ▷ W ≫ (α_ Y Z W).hom := by monoidal

omit [SymmetricCategory C] in
private theorem assoc_tensor_whiskerLeft
    (X Y Z W : C) (f : Z ⟶ W) :
    (X ⊗ Y) ◁ f = (α_ X Y Z).hom ≫ X ◁ (Y ◁ f) ≫ (α_ X Y W).inv := by monoidal

omit [SymmetricCategory C] in
private theorem assoc_whiskerRight_whiskerLeft
    (X Y Z W : C) (f : Y ⟶ Z) :
    (X ◁ f) ▷ W = (α_ X Y W).hom ≫ X ◁ (f ▷ W) ≫ (α_ X Z W).inv := by monoidal

/-- Every symmetric monoidal category `C` is canonically a monoidal multimodule category over
itself for arbitrary index types `I` and `J`, with pairwise middle associators given by `α_` and
pairwise left and right commutation isomorphisms induced by the braiding `β_`. -/
@[expose, instance_reducible]
def ofSymmetric :
    MonoidalMultimodule I J (fun _ => C) (fun _ => C) C where
  leftRightAssoc _ _ := MonoidalBimodule.instSelf C
  leftComm _ c₁ c₂ m := (α_ c₁ c₂ m).symm ≪≫ whiskerRightIso (β_ c₁ c₂) m ≪≫ α_ c₂ c₁ m
  leftComm_naturality {_ _} _ {c₁ c₁' c₂ c₂' m m'} f₁ f₂ g := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
    change (f₁ ⊗ₘ (f₂ ⊗ₘ g)) ≫ (α_ c₁' c₂' m').inv ≫ (β_ c₁' c₂').hom ▷ m' ≫
        (α_ c₂' c₁' m').hom =
      (α_ c₁ c₂ m).inv ≫ (β_ c₁ c₂).hom ▷ m ≫ (α_ c₂ c₁ m).hom ≫ (f₂ ⊗ₘ (f₁ ⊗ₘ g))
    have hnat : ((f₁ ⊗ₘ f₂) ⊗ₘ g) ≫ (β_ c₁' c₂').hom ▷ m' =
        (β_ c₁ c₂).hom ▷ m ≫ ((f₂ ⊗ₘ f₁) ⊗ₘ g) := by
      simp only [← tensorHom_id]
      rw [tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality, Category.comp_id,
        ← Category.id_comp g, ← tensorHom_comp_tensorHom]; simp only [Category.id_comp]
    rw [associator_inv_naturality_assoc, ← Category.assoc ((f₁ ⊗ₘ f₂) ⊗ₘ g), hnat,
      Category.assoc, associator_naturality]
  leftComm_symm _ c₁ c₂ m := by
    change ((α_ c₁ c₂ m).inv ≫ (β_ c₁ c₂).hom ▷ m ≫ (α_ c₂ c₁ m).hom) ≫
      ((α_ c₂ c₁ m).inv ≫ (β_ c₂ c₁).hom ▷ m ≫ (α_ c₁ c₂ m).hom) = 𝟙 _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  leftComm_unit _ c₂ m := by
    change (λ_ (c₂ ⊗ m)).hom =
      ((α_ (𝟙_ C) c₂ m).inv ≫ (β_ (𝟙_ C) c₂).hom ▷ m ≫ (α_ c₂ (𝟙_ C) m).hom) ≫ c₂ ◁ (λ_ m).hom
    rw [braiding_tensorUnit_left]; monoidal
  leftComm_assoc _ c₁ c₁' c₂ m := by
    calc
      (α_ c₁ c₁' (c₂ ⊗ m)).hom ≫
          c₁ ◁ ((α_ c₁' c₂ m).inv ≫ (β_ c₁' c₂).hom ▷ m ≫ (α_ c₂ c₁' m).hom) ≫
          ((α_ c₁ c₂ (c₁' ⊗ m)).inv ≫ (β_ c₁ c₂).hom ▷ (c₁' ⊗ m) ≫ (α_ c₂ c₁ (c₁' ⊗ m)).hom) =
        𝟙 _ ⊗≫ (c₁ ◁ (β_ c₁' c₂).hom) ▷ m ⊗≫ ((β_ c₁ c₂).hom ▷ c₁') ▷ m ⊗≫ 𝟙 _ := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [assoc_whiskerLeft_whiskerRight, assoc_whiskerRight_tensor]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ (c₁ ⊗ c₁') c₂).hom ▷ m ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_hom]; simp only [comp_whiskerRight]; monoidal
      _ = ((α_ (c₁ ⊗ c₁') c₂ m).inv ≫ (β_ (c₁ ⊗ c₁') c₂).hom ▷ m ≫ (α_ c₂ (c₁ ⊗ c₁') m).hom) ≫
          c₂ ◁ (α_ c₁ c₁' m).hom := by monoidal
  leftComm_hexagon _ _ _ c₁ c₂ c₃ m := by
    calc
      ((α_ c₁ c₂ (c₃ ⊗ m)).inv ≫ (β_ c₁ c₂).hom ▷ (c₃ ⊗ m) ≫ (α_ c₂ c₁ (c₃ ⊗ m)).hom) ≫
          c₂ ◁ ((α_ c₁ c₃ m).inv ≫ (β_ c₁ c₃).hom ▷ m ≫ (α_ c₃ c₁ m).hom) ≫
          ((α_ c₂ c₃ (c₁ ⊗ m)).inv ≫ (β_ c₂ c₃).hom ▷ (c₁ ⊗ m) ≫ (α_ c₃ c₂ (c₁ ⊗ m)).hom) =
        𝟙 _ ⊗≫ (((β_ c₁ c₂).hom ▷ c₃ ⊗≫ c₂ ◁ (β_ c₁ c₃).hom ⊗≫
          (β_ c₂ c₃).hom ▷ c₁) ▷ m) ⊗≫ 𝟙 _ := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [assoc_whiskerRight_tensor, assoc_whiskerLeft_whiskerRight, assoc_whiskerRight_tensor]
          monoidal
      _ = 𝟙 _ ⊗≫ ((c₁ ◁ (β_ c₂ c₃).hom ⊗≫ (β_ c₁ c₃).hom ▷ c₂ ⊗≫
          c₃ ◁ (β_ c₁ c₂).hom) ▷ m) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.yang_baxter']; monoidal
      _ = c₁ ◁ ((α_ c₂ c₃ m).inv ≫ (β_ c₂ c₃).hom ▷ m ≫ (α_ c₃ c₂ m).hom) ≫
          ((α_ c₁ c₃ (c₂ ⊗ m)).inv ≫ (β_ c₁ c₃).hom ▷ (c₂ ⊗ m) ≫ (α_ c₃ c₁ (c₂ ⊗ m)).hom) ≫
          c₃ ◁ ((α_ c₁ c₂ m).inv ≫ (β_ c₁ c₂).hom ▷ m ≫ (α_ c₂ c₁ m).hom) := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [assoc_whiskerLeft_whiskerRight, assoc_whiskerRight_tensor,
            assoc_whiskerLeft_whiskerRight]; monoidal
  rightComm _ m d₁ d₂ := α_ m d₁ d₂ ≪≫ whiskerLeftIso m (β_ d₁ d₂) ≪≫ (α_ m d₂ d₁).symm
  rightComm_naturality {_ _} _ {m m' d₁ d₁' d₂ d₂'} g f₁ f₂ := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
    change ((g ⊗ₘ f₁) ⊗ₘ f₂) ≫ (α_ m' d₁' d₂').hom ≫ m' ◁ (β_ d₁' d₂').hom ≫
        (α_ m' d₂' d₁').inv =
      (α_ m d₁ d₂).hom ≫ m ◁ (β_ d₁ d₂).hom ≫ (α_ m d₂ d₁).inv ≫ ((g ⊗ₘ f₂) ⊗ₘ f₁)
    have hnat : (g ⊗ₘ (f₁ ⊗ₘ f₂)) ≫ m' ◁ (β_ d₁' d₂').hom =
        m ◁ (β_ d₁ d₂).hom ≫ (g ⊗ₘ (f₂ ⊗ₘ f₁)) := by
      simp only [← id_tensorHom]
      rw [tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality, Category.comp_id,
        ← Category.id_comp g, ← tensorHom_comp_tensorHom]; simp only [Category.id_comp]
    rw [associator_naturality_assoc, ← Category.assoc (g ⊗ₘ (f₁ ⊗ₘ f₂)), hnat,
      Category.assoc, associator_inv_naturality]
  rightComm_symm _ m d₁ d₂ := by
    change ((α_ m d₁ d₂).hom ≫ m ◁ (β_ d₁ d₂).hom ≫ (α_ m d₂ d₁).inv) ≫
      ((α_ m d₂ d₁).hom ≫ m ◁ (β_ d₂ d₁).hom ≫ (α_ m d₁ d₂).inv) = 𝟙 _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  rightComm_unit _ m d₂ := by
    change (ρ_ m).hom ▷ d₂ =
      ((α_ m (𝟙_ C) d₂).hom ≫ m ◁ (β_ (𝟙_ C) d₂).hom ≫ (α_ m d₂ (𝟙_ C)).inv) ≫
        (ρ_ (m ⊗ d₂)).hom
    rw [braiding_tensorUnit_left]; monoidal
  rightComm_assoc _ m d₁ d₁' d₂ := by
    calc
      (α_ m d₁ d₁').hom ▷ d₂ ≫
          ((α_ m (d₁ ⊗ d₁') d₂).hom ≫ m ◁ (β_ (d₁ ⊗ d₁') d₂).hom ≫ (α_ m d₂ (d₁ ⊗ d₁')).inv) =
        𝟙 _ ⊗≫ m ◁ (β_ (d₁ ⊗ d₁') d₂).hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ m ◁ (d₁ ◁ (β_ d₁' d₂).hom) ⊗≫ m ◁ ((β_ d₁ d₂).hom ▷ d₁') ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_hom]; simp only [whiskerLeft_comp]; monoidal
      _ = ((α_ (m ⊗ d₁) d₁' d₂).hom ≫ (m ⊗ d₁) ◁ (β_ d₁' d₂).hom ≫ (α_ (m ⊗ d₁) d₂ d₁').inv) ≫
          ((α_ m d₁ d₂).hom ≫ m ◁ (β_ d₁ d₂).hom ≫ (α_ m d₂ d₁).inv) ▷ d₁' ≫
          (α_ (m ⊗ d₂) d₁ d₁').hom := by
          simp only [comp_whiskerRight, Category.assoc]
          rw [assoc_tensor_whiskerLeft, assoc_whiskerRight_whiskerLeft]; monoidal
  rightComm_hexagon _ _ _ m d₁ d₂ d₃ := by
    calc
      ((α_ m d₁ d₂).hom ≫ m ◁ (β_ d₁ d₂).hom ≫ (α_ m d₂ d₁).inv) ▷ d₃ ≫
          ((α_ (m ⊗ d₂) d₁ d₃).hom ≫ (m ⊗ d₂) ◁ (β_ d₁ d₃).hom ≫ (α_ (m ⊗ d₂) d₃ d₁).inv) ≫
          ((α_ m d₂ d₃).hom ≫ m ◁ (β_ d₂ d₃).hom ≫ (α_ m d₃ d₂).inv) ▷ d₁ =
        𝟙 _ ⊗≫ (m ◁ ((β_ d₁ d₂).hom ▷ d₃ ⊗≫ d₂ ◁ (β_ d₁ d₃).hom ⊗≫
          (β_ d₂ d₃).hom ▷ d₁)) ⊗≫ 𝟙 _ := by
          simp only [comp_whiskerRight, Category.assoc]
          rw [assoc_whiskerRight_whiskerLeft, assoc_tensor_whiskerLeft,
            assoc_whiskerRight_whiskerLeft]; monoidal
      _ = 𝟙 _ ⊗≫ (m ◁ (d₁ ◁ (β_ d₂ d₃).hom ⊗≫ (β_ d₁ d₃).hom ▷ d₂ ⊗≫
          d₃ ◁ (β_ d₁ d₂).hom)) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.yang_baxter']; monoidal
      _ = ((α_ (m ⊗ d₁) d₂ d₃).hom ≫ (m ⊗ d₁) ◁ (β_ d₂ d₃).hom ≫ (α_ (m ⊗ d₁) d₃ d₂).inv) ≫
          ((α_ m d₁ d₃).hom ≫ m ◁ (β_ d₁ d₃).hom ≫ (α_ m d₃ d₁).inv) ▷ d₂ ≫
          ((α_ (m ⊗ d₃) d₁ d₂).hom ≫ (m ⊗ d₃) ◁ (β_ d₁ d₂).hom ≫ (α_ (m ⊗ d₃) d₂ d₁).inv) := by
          simp only [comp_whiskerRight, Category.assoc]
          rw [assoc_tensor_whiskerLeft, assoc_whiskerRight_whiskerLeft, assoc_tensor_whiskerLeft]
          monoidal
  leftComm_middleAssoc_hexagon _ _ c₁ c₂ m d := by
    calc
      ((α_ c₁ c₂ m).inv ≫ (β_ c₁ c₂).hom ▷ m ≫ (α_ c₂ c₁ m).hom) ▷ d ≫
          (α_ c₂ (c₁ ⊗ m) d).hom ≫ c₂ ◁ (α_ c₁ m d).hom =
        𝟙 _ ⊗≫ ((β_ c₁ c₂).hom ▷ m) ▷ d ⊗≫ 𝟙 _ := by
          simp only [comp_whiskerRight, Category.assoc]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ c₁ c₂).hom ▷ (m ⊗ d) ⊗≫ 𝟙 _ := by
          rw [assoc_whiskerRight_tensor]; monoidal
      _ = (α_ c₁ (c₂ ⊗ m) d).hom ≫ c₁ ◁ (α_ c₂ m d).hom ≫
          ((α_ c₁ c₂ (m ⊗ d)).inv ≫ (β_ c₁ c₂).hom ▷ (m ⊗ d) ≫ (α_ c₂ c₁ (m ⊗ d)).hom) := by
          monoidal
  rightComm_middleAssoc_hexagon _ {_ _} _ c m d₁ d₂ := by
    calc
      ((α_ (c ⊗ m) d₁ d₂).hom ≫ (c ⊗ m) ◁ (β_ d₁ d₂).hom ≫ (α_ (c ⊗ m) d₂ d₁).inv) ≫
          (α_ c m d₂).hom ▷ d₁ ≫ (α_ c (m ⊗ d₂) d₁).hom =
        𝟙 _ ⊗≫ (c ⊗ m) ◁ (β_ d₁ d₂).hom ⊗≫ 𝟙 _ := by
          simp only [Category.assoc]; monoidal
      _ = 𝟙 _ ⊗≫ c ◁ (m ◁ (β_ d₁ d₂).hom) ⊗≫ 𝟙 _ := by
          rw [assoc_tensor_whiskerLeft]; monoidal
      _ = (α_ c m d₁).hom ▷ d₂ ≫ (α_ c (m ⊗ d₁) d₂).hom ≫
          c ◁ ((α_ m d₁ d₂).hom ≫ m ◁ (β_ d₁ d₂).hom ≫ (α_ m d₂ d₁).inv) := by
          monoidal

/-- The pairwise `(C, C)`-bimodule structure of `MonoidalMultimodule.ofSymmetric I J C` is
`MonoidalBimodule.instSelf C`. -/
@[simp]
theorem ofSymmetric_leftRightAssoc (i : I) (j : J) :
    (ofSymmetric I J C).leftRightAssoc i j = MonoidalBimodule.instSelf C := rfl

/-- The left commutation morphism of `MonoidalMultimodule.ofSymmetric I J C`. -/
@[simp]
theorem ofSymmetric_leftComm_hom {i₁ i₂ : I} (h : i₁ ≠ i₂) (c₁ c₂ m : C) :
    ((ofSymmetric I J C).leftComm h c₁ c₂ m).hom =
      (α_ c₁ c₂ m).inv ≫ (β_ c₁ c₂).hom ▷ m ≫ (α_ c₂ c₁ m).hom := rfl

/-- The right commutation morphism of `MonoidalMultimodule.ofSymmetric I J C`. -/
@[simp]
theorem ofSymmetric_rightComm_hom {j₁ j₂ : J} (h : j₁ ≠ j₂) (m d₁ d₂ : C) :
    ((ofSymmetric I J C).rightComm h m d₁ d₂).hom =
      (α_ m d₁ d₂).hom ≫ m ◁ (β_ d₁ d₂).hom ≫ (α_ m d₂ d₁).inv := rfl

end OfSymmetric

end MonoidalMultimodule

/-- A multimodule linear functor `F : M ⥤ N` between `({C_i}, {D_j})`-multimodule categories is a
functor equipped with left `C i`-linear structures and right `D j`-linear structures compatible
with all middle associators and pairwise left and right commutation isomorphisms. -/
class Functor.MultimoduleLinear {M : Type u₃} {N : Type*} [Category.{v₃} M] [Category* N]
    (F : M ⥤ N) (I : Type w₁) (J : Type w₂) (C : I → Type u₁) (D : J → Type u₂)
    [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)]
    [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
    [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M]
    [∀ i, MonoidalLeftAction (C i) N] [∀ j, MonoidalRightAction (D j) N]
    [MonoidalMultimodule I J C D M] [MonoidalMultimodule I J C D N] where
  /-- Left `C i`-linear structure on `F` for each `i : I`. -/
  leftLinear (i : I) : F.LeftLinear (C i)
  /-- Right `D j`-linear structure on `F` for each `j : J`. -/
  rightLinear (j : J) : F.RightLinear (D j)
  /-- Compatibility with the `(C i, D j)`-middle associator for each `i : I` and `j : J`. -/
  middleAssoc_compat (F) (i : I) (j : J) (c : C i) (m : M) (d : D j) :
    (leftLinear i).μₗ c m ⊵ᵣ d ≫ (rightLinear j).μᵣ (c ⊙ₗ m) d ≫
      F.map ((MonoidalMultimodule.leftRightAssoc (I := I) (J := J) (C := C) (D := D)
        (M := M) i j).middleAssoc c m d).hom =
    ((MonoidalMultimodule.leftRightAssoc (I := I) (J := J) (C := C) (D := D)
        (M := N) i j).middleAssoc c (F.obj m) d).hom ≫
      c ⊴ₗ (rightLinear j).μᵣ m d ≫ (leftLinear i).μₗ c (m ⊙ᵣ d) := by cat_disch
  /-- Compatibility with `MonoidalMultimodule.leftComm` for distinct `i₁ ≠ i₂`. -/
  leftComm_compat (F) {i₁ i₂ : I} (h : i₁ ≠ i₂) (c₁ : C i₁) (c₂ : C i₂) (m : M) :
    c₁ ⊴ₗ (leftLinear i₂).μₗ c₂ m ≫ (leftLinear i₁).μₗ c₁ (c₂ ⊙ₗ m) ≫
      F.map (MonoidalMultimodule.leftComm (I := I) (J := J) (C := C) (D := D) h c₁ c₂ m).hom =
    (MonoidalMultimodule.leftComm (I := I) (J := J) (C := C) (D := D) h c₁ c₂ (F.obj m)).hom ≫
      c₂ ⊴ₗ (leftLinear i₁).μₗ c₁ m ≫ (leftLinear i₂).μₗ c₂ (c₁ ⊙ₗ m) := by cat_disch
  /-- Compatibility with `MonoidalMultimodule.rightComm` for distinct `j₁ ≠ j₂`. -/
  rightComm_compat (F) {j₁ j₂ : J} (h : j₁ ≠ j₂) (m : M) (d₁ : D j₁) (d₂ : D j₂) :
    (rightLinear j₁).μᵣ m d₁ ⊵ᵣ d₂ ≫ (rightLinear j₂).μᵣ (m ⊙ᵣ d₁) d₂ ≫
      F.map (MonoidalMultimodule.rightComm (I := I) (J := J) (C := C) (D := D) h m d₁ d₂).hom =
    (MonoidalMultimodule.rightComm (I := I) (J := J) (C := C) (D := D) h (F.obj m) d₁ d₂).hom ≫
      (rightLinear j₂).μᵣ m d₂ ⊵ᵣ d₁ ≫ (rightLinear j₁).μᵣ (m ⊙ᵣ d₂) d₁ := by cat_disch

namespace Functor.MultimoduleLinear

open _root_.CategoryTheory.Functor (LaxLeftLinear LaxRightLinear)

attribute [reassoc] middleAssoc_compat leftComm_compat rightComm_compat

variable {I : Type w₁} {J : Type w₂}
  {C : I → Type u₁} {D : J → Type u₂} {M : Type u₃} {N : Type*} {P : Type*}
  [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)]
  [Category.{v₃} M] [Category* N] [Category* P]
  [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
  [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M]
  [∀ i, MonoidalLeftAction (C i) N] [∀ j, MonoidalRightAction (D j) N]
  [∀ i, MonoidalLeftAction (C i) P] [∀ j, MonoidalRightAction (D j) P]
  [MonoidalMultimodule I J C D M] [MonoidalMultimodule I J C D N]
  [MonoidalMultimodule I J C D P]

variable (I J C D M) in
/-- The identity functor `𝟭 M` is canonically multimodule linear. -/
@[expose, instance_reducible]
def id : Functor.MultimoduleLinear (𝟭 M) I J C D where
  leftLinear i := Functor.LeftLinear.id (C i) M
  rightLinear j := Functor.RightLinear.id (D j) M
  middleAssoc_compat i j c m d := by
    change (𝟙 (c ⊙ₗ m)) ⊵ᵣ d ≫ 𝟙 ((c ⊙ₗ m) ⊙ᵣ d) ≫
        ((MonoidalMultimodule.leftRightAssoc (I := I) (J := J) (C := C) (D := D)
          (M := M) i j).middleAssoc c m d).hom =
      ((MonoidalMultimodule.leftRightAssoc (I := I) (J := J) (C := C) (D := D)
          (M := M) i j).middleAssoc c m d).hom ≫
        c ⊴ₗ 𝟙 (m ⊙ᵣ d) ≫ 𝟙 (c ⊙ₗ (m ⊙ᵣ d))
    simp
  leftComm_compat h c₁ c₂ m := by
    change c₁ ⊴ₗ 𝟙 (c₂ ⊙ₗ m) ≫ 𝟙 (c₁ ⊙ₗ (c₂ ⊙ₗ m)) ≫
        (MonoidalMultimodule.leftComm (I := I) (J := J) (C := C) (D := D) h c₁ c₂ m).hom =
      (MonoidalMultimodule.leftComm (I := I) (J := J) (C := C) (D := D) h c₁ c₂ m).hom ≫
        c₂ ⊴ₗ 𝟙 (c₁ ⊙ₗ m) ≫ 𝟙 (c₂ ⊙ₗ (c₁ ⊙ₗ m))
    simp
  rightComm_compat h m d₁ d₂ := by
    change (𝟙 (m ⊙ᵣ d₁)) ⊵ᵣ d₂ ≫ 𝟙 ((m ⊙ᵣ d₁) ⊙ᵣ d₂) ≫
        (MonoidalMultimodule.rightComm (I := I) (J := J) (C := C) (D := D) h m d₁ d₂).hom =
      (MonoidalMultimodule.rightComm (I := I) (J := J) (C := C) (D := D) h m d₁ d₂).hom ≫
        (𝟙 (m ⊙ᵣ d₂)) ⊵ᵣ d₁ ≫ 𝟙 ((m ⊙ᵣ d₂) ⊙ᵣ d₁)
    simp

/-- The `i`-th left-linear structure of `MultimoduleLinear.id` is `LeftLinear.id`. -/
@[simp]
theorem id_leftLinear (i : I) :
    (id I J C D M).leftLinear i = Functor.LeftLinear.id (C i) M := rfl

/-- The `j`-th right-linear structure of `MultimoduleLinear.id` is `RightLinear.id`. -/
@[simp]
theorem id_rightLinear (j : J) :
    (id I J C D M).rightLinear j = Functor.RightLinear.id (D j) M := rfl

/-- The composite of two multimodule linear functors is multimodule linear. -/
@[expose, instance_reducible]
def comp (F : M ⥤ N) (G : N ⥤ P)
    [hF : Functor.MultimoduleLinear F I J C D]
    [hG : Functor.MultimoduleLinear G I J C D] :
    Functor.MultimoduleLinear (F ⋙ G) I J C D where
  leftLinear i :=
    let _ := hF.leftLinear i
    let _ := hG.leftLinear i
    Functor.LeftLinear.comp F G
  rightLinear j :=
    let _ := hF.rightLinear j
    let _ := hG.rightLinear j
    Functor.RightLinear.comp F G
  middleAssoc_compat i j c m d := by
    let _ := hF.leftLinear i
    let _ := hG.leftLinear i
    let _ := hF.rightLinear j
    let _ := hG.rightLinear j
    change (LaxLeftLinear.μₗ G c (F.obj m) ≫ G.map (LaxLeftLinear.μₗ F c m)) ⊵ᵣ d ≫
        (LaxRightLinear.μᵣ G (F.obj (c ⊙ₗ m)) d ≫ G.map (LaxRightLinear.μᵣ F (c ⊙ₗ m) d)) ≫
        G.map (F.map ((MonoidalMultimodule.leftRightAssoc (I := I) (J := J) (C := C) (D := D)
          (M := M) i j).middleAssoc c m d).hom) =
      ((MonoidalMultimodule.leftRightAssoc (I := I) (J := J) (C := C) (D := D)
          (M := P) i j).middleAssoc c (G.obj (F.obj m)) d).hom ≫
        c ⊴ₗ (LaxRightLinear.μᵣ G (F.obj m) d ≫ G.map (LaxRightLinear.μᵣ F m d)) ≫
        (LaxLeftLinear.μₗ G c (F.obj (m ⊙ᵣ d)) ≫ G.map (LaxLeftLinear.μₗ F c (m ⊙ᵣ d)))
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      LaxRightLinear.μᵣ_naturality_left_assoc G (LaxLeftLinear.μₗ F c m) d,
      ← G.map_comp, ← G.map_comp, ← Category.assoc,
      Functor.MultimoduleLinear.middleAssoc_compat F i j c m d,
      G.map_comp, G.map_comp, Category.assoc,
      Functor.MultimoduleLinear.middleAssoc_compat_assoc G i j c (F.obj m) d,
      ← LaxLeftLinear.μₗ_naturality_right_assoc G c (LaxRightLinear.μᵣ F m d),
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  leftComm_compat {i₁ i₂} h c₁ c₂ m := by
    have hnat₁ :
        ∀ {Z : P} (k : G.obj (c₁ ⊙ₗ F.obj (c₂ ⊙ₗ m)) ⟶ Z),
          c₁ ⊴ₗ G.map ((hF.leftLinear i₂).μₗ c₂ m) ≫
            (hG.leftLinear i₁).μₗ c₁ (F.obj (c₂ ⊙ₗ m)) ≫ k =
          (hG.leftLinear i₁).μₗ c₁ (c₂ ⊙ₗ F.obj m) ≫
            G.map (c₁ ⊴ₗ (hF.leftLinear i₂).μₗ c₂ m) ≫ k := by
      intro Z k
      let _ := (hG.leftLinear i₁).toLaxLeftLinear
      exact LaxLeftLinear.μₗ_naturality_right_assoc G c₁ ((hF.leftLinear i₂).μₗ c₂ m) k
    have hnat₂ :
        ∀ {Z : P} (k : G.obj (c₂ ⊙ₗ F.obj (c₁ ⊙ₗ m)) ⟶ Z),
          c₂ ⊴ₗ G.map ((hF.leftLinear i₁).μₗ c₁ m) ≫
            (hG.leftLinear i₂).μₗ c₂ (F.obj (c₁ ⊙ₗ m)) ≫ k =
          (hG.leftLinear i₂).μₗ c₂ (c₁ ⊙ₗ F.obj m) ≫
            G.map (c₂ ⊴ₗ (hF.leftLinear i₁).μₗ c₁ m) ≫ k := by
      intro Z k
      let _ := (hG.leftLinear i₂).toLaxLeftLinear
      exact LaxLeftLinear.μₗ_naturality_right_assoc G c₂ ((hF.leftLinear i₁).μₗ c₁ m) k
    change c₁ ⊴ₗ ((hG.leftLinear i₂).μₗ c₂ (F.obj m) ≫ G.map ((hF.leftLinear i₂).μₗ c₂ m)) ≫
        ((hG.leftLinear i₁).μₗ c₁ (F.obj (c₂ ⊙ₗ m)) ≫
          G.map ((hF.leftLinear i₁).μₗ c₁ (c₂ ⊙ₗ m))) ≫
        G.map (F.map (MonoidalMultimodule.leftComm (I := I) (J := J) (C := C) (D := D)
          h c₁ c₂ m).hom) =
      (MonoidalMultimodule.leftComm (I := I) (J := J) (C := C) (D := D)
          h c₁ c₂ (G.obj (F.obj m))).hom ≫
        c₂ ⊴ₗ ((hG.leftLinear i₁).μₗ c₁ (F.obj m) ≫ G.map ((hF.leftLinear i₁).μₗ c₁ m)) ≫
        ((hG.leftLinear i₂).μₗ c₂ (F.obj (c₁ ⊙ₗ m)) ≫
          G.map ((hF.leftLinear i₂).μₗ c₂ (c₁ ⊙ₗ m)))
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc,
      hnat₁, ← G.map_comp, ← G.map_comp, ← Category.assoc,
      Functor.MultimoduleLinear.leftComm_compat F h c₁ c₂ m,
      G.map_comp, G.map_comp, Category.assoc,
      Functor.MultimoduleLinear.leftComm_compat_assoc G h c₁ c₂ (F.obj m),
      ← hnat₂, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  rightComm_compat {j₁ j₂} h m d₁ d₂ := by
    have hnat₂ :
        ∀ {Z : P} (k : G.obj (F.obj (m ⊙ᵣ d₁) ⊙ᵣ d₂) ⟶ Z),
          G.map ((hF.rightLinear j₁).μᵣ m d₁) ⊵ᵣ d₂ ≫
            (hG.rightLinear j₂).μᵣ (F.obj (m ⊙ᵣ d₁)) d₂ ≫ k =
          (hG.rightLinear j₂).μᵣ (F.obj m ⊙ᵣ d₁) d₂ ≫
            G.map ((hF.rightLinear j₁).μᵣ m d₁ ⊵ᵣ d₂) ≫ k := by
      intro Z k
      let _ := (hG.rightLinear j₂).toLaxRightLinear
      exact LaxRightLinear.μᵣ_naturality_left_assoc G ((hF.rightLinear j₁).μᵣ m d₁) d₂ k
    have hnat₁ :
        ∀ {Z : P} (k : G.obj (F.obj (m ⊙ᵣ d₂) ⊙ᵣ d₁) ⟶ Z),
          G.map ((hF.rightLinear j₂).μᵣ m d₂) ⊵ᵣ d₁ ≫
            (hG.rightLinear j₁).μᵣ (F.obj (m ⊙ᵣ d₂)) d₁ ≫ k =
          (hG.rightLinear j₁).μᵣ (F.obj m ⊙ᵣ d₂) d₁ ≫
            G.map ((hF.rightLinear j₂).μᵣ m d₂ ⊵ᵣ d₁) ≫ k := by
      intro Z k
      let _ := (hG.rightLinear j₁).toLaxRightLinear
      exact LaxRightLinear.μᵣ_naturality_left_assoc G ((hF.rightLinear j₂).μᵣ m d₂) d₁ k
    change ((hG.rightLinear j₁).μᵣ (F.obj m) d₁ ≫ G.map ((hF.rightLinear j₁).μᵣ m d₁)) ⊵ᵣ d₂ ≫
        ((hG.rightLinear j₂).μᵣ (F.obj (m ⊙ᵣ d₁)) d₂ ≫
          G.map ((hF.rightLinear j₂).μᵣ (m ⊙ᵣ d₁) d₂)) ≫
        G.map (F.map (MonoidalMultimodule.rightComm (I := I) (J := J) (C := C) (D := D)
          h m d₁ d₂).hom) =
      (MonoidalMultimodule.rightComm (I := I) (J := J) (C := C) (D := D)
          h (G.obj (F.obj m)) d₁ d₂).hom ≫
        ((hG.rightLinear j₂).μᵣ (F.obj m) d₂ ≫ G.map ((hF.rightLinear j₂).μᵣ m d₂)) ⊵ᵣ d₁ ≫
        ((hG.rightLinear j₁).μᵣ (F.obj (m ⊙ᵣ d₂)) d₁ ≫
          G.map ((hF.rightLinear j₁).μᵣ (m ⊙ᵣ d₂) d₁))
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      hnat₂, ← G.map_comp, ← G.map_comp, ← Category.assoc,
      Functor.MultimoduleLinear.rightComm_compat F h m d₁ d₂,
      G.map_comp, G.map_comp, Category.assoc,
      Functor.MultimoduleLinear.rightComm_compat_assoc G h (F.obj m) d₁ d₂,
      ← hnat₁, MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]

/-- The `i`-th left lineator of `MultimoduleLinear.comp F G`. -/
@[simp]
theorem comp_leftLinear_μₗ (F : M ⥤ N) (G : N ⥤ P)
    [hF : Functor.MultimoduleLinear F I J C D]
    [hG : Functor.MultimoduleLinear G I J C D] (i : I) (c : C i) (m : M) :
    ((comp (I := I) (J := J) (C := C) (D := D) F G).leftLinear i).μₗ c m =
      (hG.leftLinear i).μₗ c (F.obj m) ≫ G.map ((hF.leftLinear i).μₗ c m) := rfl

/-- The `j`-th right lineator of `MultimoduleLinear.comp F G`. -/
@[simp]
theorem comp_rightLinear_μᵣ (F : M ⥤ N) (G : N ⥤ P)
    [hF : Functor.MultimoduleLinear F I J C D]
    [hG : Functor.MultimoduleLinear G I J C D] (j : J) (m : M) (d : D j) :
    ((comp (I := I) (J := J) (C := C) (D := D) F G).rightLinear j).μᵣ m d =
      (hG.rightLinear j).μᵣ (F.obj m) d ≫ G.map ((hF.rightLinear j).μᵣ m d) := rfl

end Functor.MultimoduleLinear

/-- A natural transformation `τ : F₁ ⟶ F₂` between multimodule linear functors is multimodule
linear if it commutes with every left lineator `C i` and every right lineator `D j`. -/
class NatTrans.IsMultimoduleLinear {M : Type u₃} {N : Type*} [Category.{v₃} M] [Category* N]
    {F₁ F₂ : M ⥤ N} (τ : F₁ ⟶ F₂)
    (I : Type w₁) (J : Type w₂) (C : I → Type u₁) (D : J → Type u₂)
    [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)]
    [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
    [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M]
    [∀ i, MonoidalLeftAction (C i) N] [∀ j, MonoidalRightAction (D j) N]
    [MonoidalMultimodule I J C D M] [MonoidalMultimodule I J C D N]
    [hF₁ : Functor.MultimoduleLinear F₁ I J C D]
    [hF₂ : Functor.MultimoduleLinear F₂ I J C D] : Prop where
  /-- Compatibility of `τ` with the `i`-th left lineators for every `i : I`. -/
  μₗ_comp_app (τ) (i : I) (c : C i) (m : M) :
    (hF₁.leftLinear i).μₗ c m ≫ τ.app (c ⊙ₗ m) =
      c ⊴ₗ τ.app m ≫ (hF₂.leftLinear i).μₗ c m := by cat_disch
  /-- Compatibility of `τ` with the `j`-th right lineators for every `j : J`. -/
  μᵣ_comp_app (τ) (j : J) (m : M) (d : D j) :
    (hF₁.rightLinear j).μᵣ m d ≫ τ.app (m ⊙ᵣ d) =
      τ.app m ⊵ᵣ d ≫ (hF₂.rightLinear j).μᵣ m d := by cat_disch

namespace NatTrans.IsMultimoduleLinear

attribute [reassoc (attr := simp)] μₗ_comp_app μᵣ_comp_app

variable {I : Type w₁} {J : Type w₂}
  {C : I → Type u₁} {D : J → Type u₂} {M : Type u₃} {N : Type*}
  [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)] [Category.{v₃} M] [Category* N]
  [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
  [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M]
  [∀ i, MonoidalLeftAction (C i) N] [∀ j, MonoidalRightAction (D j) N]
  [MonoidalMultimodule I J C D M] [MonoidalMultimodule I J C D N]

/-- Characterization of `IsMultimoduleLinear` in terms of commutation with all left and right
lineators. -/
theorem iff {F₁ F₂ : M ⥤ N}
    [hF₁ : Functor.MultimoduleLinear F₁ I J C D]
    [hF₂ : Functor.MultimoduleLinear F₂ I J C D] (τ : F₁ ⟶ F₂) :
    IsMultimoduleLinear τ I J C D ↔
      (∀ (i : I) (c : C i) (m : M),
        (hF₁.leftLinear i).μₗ c m ≫ τ.app (c ⊙ₗ m) =
          c ⊴ₗ τ.app m ≫ (hF₂.leftLinear i).μₗ c m) ∧
      (∀ (j : J) (m : M) (d : D j),
        (hF₁.rightLinear j).μᵣ m d ≫ τ.app (m ⊙ᵣ d) =
          τ.app m ⊵ᵣ d ≫ (hF₂.rightLinear j).μᵣ m d) :=
  ⟨fun h => ⟨h.μₗ_comp_app, h.μᵣ_comp_app⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

/-- The identity natural transformation is multimodule linear. -/
instance id {F₁ : M ⥤ N} [Functor.MultimoduleLinear F₁ I J C D] :
    IsMultimoduleLinear (𝟙 F₁) I J C D where
  μₗ_comp_app i c m := by simp
  μᵣ_comp_app j m d := by simp

/-- The vertical composite of multimodule linear natural transformations is multimodule linear. -/
instance comp {F₁ F₂ F₃ : M ⥤ N}
    [hF₁ : Functor.MultimoduleLinear F₁ I J C D]
    [hF₂ : Functor.MultimoduleLinear F₂ I J C D]
    [hF₃ : Functor.MultimoduleLinear F₃ I J C D]
    (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃)
    [hτ : IsMultimoduleLinear τ I J C D] [hτ' : IsMultimoduleLinear τ' I J C D] :
    IsMultimoduleLinear (τ ≫ τ') I J C D where
  μₗ_comp_app i c m := by
    rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, hτ.μₗ_comp_app,
      Category.assoc, hτ'.μₗ_comp_app, ← Category.assoc, ← MonoidalLeftAction.actionHomRight_comp]
  μᵣ_comp_app j m d := by
    rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, hτ.μᵣ_comp_app,
      Category.assoc, hτ'.μᵣ_comp_app, ← Category.assoc, ← MonoidalRightAction.comp_actionHomLeft]

/-- The inverse of a multimodule linear natural isomorphism is multimodule linear. -/
instance of_iso_inv {F₁ F₂ : M ⥤ N}
    [hF₁ : Functor.MultimoduleLinear F₁ I J C D]
    [hF₂ : Functor.MultimoduleLinear F₂ I J C D]
    (e : F₁ ≅ F₂) [he : IsMultimoduleLinear e.hom I J C D] :
    IsMultimoduleLinear e.inv I J C D where
  μₗ_comp_app i c m := by
    rw [← cancel_mono (e.hom.app (c ⊙ₗ m)), Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id, Category.assoc, he.μₗ_comp_app,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Iso.inv_hom_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  μᵣ_comp_app j m d := by
    rw [← cancel_mono (e.hom.app (m ⊙ᵣ d)), Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id, Category.assoc, he.μᵣ_comp_app,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Iso.inv_hom_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp]

end NatTrans.IsMultimoduleLinear

/-- The category of `({C_i}, {D_j})`-multimodule functors from `M` to `N` and multimodule linear
natural transformations. -/
structure MultimoduleFunCat (I : Type w₁) (J : Type w₂)
    (C : I → Type u₁) (D : J → Type u₂) (M : Type u₃) (N : Type*)
    [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)] [Category.{v₃} M] [Category* N]
    [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
    [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M]
    [∀ i, MonoidalLeftAction (C i) N] [∀ j, MonoidalRightAction (D j) N]
    [MonoidalMultimodule I J C D M] [MonoidalMultimodule I J C D N] where
  /-- The underlying functor `M ⥤ N`. -/
  functor : M ⥤ N
  /-- The multimodule linear structure on `functor`. -/
  [multimoduleLinear : Functor.MultimoduleLinear functor I J C D]

namespace MultimoduleFunCat

attribute [instance] MultimoduleFunCat.multimoduleLinear

variable {I : Type w₁} {J : Type w₂}
  {C : I → Type u₁} {D : J → Type u₂} {M : Type u₃} {N : Type*}
  [∀ i, Category.{v₁} (C i)] [∀ j, Category.{v₂} (D j)] [Category.{v₃} M] [Category* N]
  [∀ i, MonoidalCategory (C i)] [∀ j, MonoidalCategory (D j)]
  [∀ i, MonoidalLeftAction (C i) M] [∀ j, MonoidalRightAction (D j) M]
  [∀ i, MonoidalLeftAction (C i) N] [∀ j, MonoidalRightAction (D j) N]
  [MonoidalMultimodule I J C D M] [MonoidalMultimodule I J C D N]

/-- Morphisms in `MultimoduleFunCat I J C D M N`: multimodule linear natural transformations. -/
@[ext]
structure Hom (F G : MultimoduleFunCat I J C D M N) where
  /-- The underlying natural transformation. -/
  hom : F.functor ⟶ G.functor
  /-- Proof that `hom` is multimodule linear. -/
  [isMultimoduleLinear : NatTrans.IsMultimoduleLinear hom I J C D]

attribute [instance] Hom.isMultimoduleLinear

/-- Category structure on `MultimoduleFunCat I J C D M N`. -/
instance instCategory : Category (MultimoduleFunCat I J C D M N) where
  Hom F G := Hom F G
  id F := ⟨𝟙 F.functor⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- The underlying natural transformation of an identity morphism in `MultimoduleFunCat`. -/
@[simp]
theorem id_hom (F : MultimoduleFunCat I J C D M N) : (𝟙 F : F ⟶ F).hom = 𝟙 F.functor := rfl

/-- The underlying natural transformation of a composition in `MultimoduleFunCat`. -/
@[simp]
theorem comp_hom {F G H : MultimoduleFunCat I J C D M N} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

variable (I J C D M) in
/-- The identity multimodule functor on `M`. -/
@[expose]
def idObj : MultimoduleFunCat I J C D M M where
  functor := 𝟭 M
  multimoduleLinear := Functor.MultimoduleLinear.id I J C D M

/-- The underlying functor of `MultimoduleFunCat.idObj` is `𝟭 M`. -/
@[simp]
theorem idObj_functor : (idObj I J C D M).functor = 𝟭 M := rfl

/-- Composition of multimodule functors as an object of `MultimoduleFunCat`. -/
@[expose]
def compObj {P : Type*} [Category* P]
    [∀ i, MonoidalLeftAction (C i) P] [∀ j, MonoidalRightAction (D j) P]
    [MonoidalMultimodule I J C D P]
    (F : MultimoduleFunCat I J C D M N) (G : MultimoduleFunCat I J C D N P) :
    MultimoduleFunCat I J C D M P where
  functor := F.functor ⋙ G.functor
  multimoduleLinear := Functor.MultimoduleLinear.comp F.functor G.functor

/-- The underlying functor of `MultimoduleFunCat.compObj F G` is `F.functor ⋙ G.functor`. -/
@[simp]
theorem compObj_functor {P : Type*} [Category* P]
    [∀ i, MonoidalLeftAction (C i) P] [∀ j, MonoidalRightAction (D j) P]
    [MonoidalMultimodule I J C D P]
    (F : MultimoduleFunCat I J C D M N) (G : MultimoduleFunCat I J C D N P) :
    (compObj F G).functor = F.functor ⋙ G.functor := rfl

variable (I J C D M N) in
/-- The forgetful functor from `MultimoduleFunCat I J C D M N` to `M ⥤ N`. -/
@[expose]
def forget : MultimoduleFunCat I J C D M N ⥤ (M ⥤ N) where
  obj F := F.functor
  map f := f.hom

/-- Object action of `MultimoduleFunCat.forget`. -/
@[simp]
theorem forget_obj (F : MultimoduleFunCat I J C D M N) :
    (forget I J C D M N).obj F = F.functor := rfl

/-- Morphism action of `MultimoduleFunCat.forget`. -/
@[simp]
theorem forget_map {F G : MultimoduleFunCat I J C D M N} (f : F ⟶ G) :
    (forget I J C D M N).map f = f.hom := rfl

/-- The forgetful functor from `MultimoduleFunCat I J C D M N` to `M ⥤ N` is faithful. -/
instance instFaithfulForget : (forget I J C D M N).Faithful where
  map_injective h := Hom.ext h

end MultimoduleFunCat

end PaperLib.CategoryTheory
