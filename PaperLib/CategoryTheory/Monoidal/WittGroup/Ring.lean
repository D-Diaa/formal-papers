/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.WittGroup.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# The Witt Ring of a Rigid Symmetric Monoidal Category

This module equips the Witt group `CategoryTheory.MonoidalCategory.WittGroup C` of a right rigid,
symmetric, preadditive, monoidal-preadditive category `C` (with a zero object and binary biproducts)
with its canonical commutative ring structure induced by the symmetric tensor product of
non-singular symmetric bilinear forms.

## Main declarations

- `CategoryTheory.MonoidalCategory.tensorForm`: the symmetric tensor product
  `b₁ ⊗_sym b₂ : (M ⊗ N) ⊗ (M ⊗ N) ⟶ 𝟙_ C` of two bilinear forms `b₁` and `b₂`.
- `CategoryTheory.MonoidalCategory.IsSymmetricForm.tensor` and
  `CategoryTheory.MonoidalCategory.IsNonsingularForm.tensor`: symmetry and non-singularity of
  `tensorForm`, via `CategoryTheory.MonoidalCategory.formToRightDual_tensorForm`.
- `CategoryTheory.MonoidalCategory.QuadraticObj.one` and
  `CategoryTheory.MonoidalCategory.QuadraticObj.tensor`: the unit quadratic object
  `(𝟙_ C, (λ_ (𝟙_ C)).hom)` and the tensor product of non-singular quadratic objects, together with
  associativity, commutativity, unitor, distributivity, and hyperbolic absorption isometries
  (`CategoryTheory.MonoidalCategory.QuadraticObj.hyperbolicTensorIso`).
- `CategoryTheory.MonoidalCategory.WittGroup.instCommRing`: the `CommRing (WittGroup C)` instance
  extending `WittGroup.instAddCommGroup`, with `@[simp]` lemmas `WittGroup.mk_one` and
  `WittGroup.mk_tensor`.
- `CategoryTheory.MonoidalCategory.WittGroup.mapRingHom` and
  `CategoryTheory.MonoidalCategory.WittGroup.ringEquivOfSymmetricEquivalence`: ring functoriality
  for braided (symmetric) additive strong monoidal functors and monoidal equivalences.
- `CategoryTheory.MonoidalCategory.wittGroup_fgModuleCat_rat_one_ne_zero`,
  `CategoryTheory.MonoidalCategory.instNontrivialWittGroupFGModuleCatRat`, and
  `CategoryTheory.MonoidalCategory.wittGroup_fgModuleCat_rat_one_add_one_ne_zero`: concrete
  non-vacuity and sharpness witnesses showing `WittGroup (FGModuleCat.{0} ℚ)` is nontrivial and
  `(1 : WittGroup (FGModuleCat.{0} ℚ)) + 1 ≠ 0`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing HasRightDual Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped ZeroObject TensorProduct

universe v u v₂ u₂ v₃ u₃

namespace CategoryTheory.MonoidalCategory

/-! ### Symmetric tensor product of bilinear forms -/

section TensorForms

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The symmetric tensor product `(M ⊗ N) ⊗ (M ⊗ N) ⟶ 𝟙_ C` of bilinear forms `b₁` on `M` and
`b₂` on `N`, defined by rearranging middle factors via `tensorμ` and applying `b₁ ⊗ₘ b₂`. -/
def tensorForm {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    (M ⊗ N) ⊗ (M ⊗ N) ⟶ 𝟙_ C :=
  tensorμ M N M N ≫ (b₁ ⊗ₘ b₂) ≫ (λ_ (𝟙_ C)).hom

/-- Definitional unfolding of `tensorForm`. -/
theorem tensorForm_def {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm b₁ b₂ = tensorμ M N M N ≫ (b₁ ⊗ₘ b₂) ≫ (λ_ (𝟙_ C)).hom :=
  rfl

/-- In a symmetric monoidal category, `tensorμ X Y Z W` is inverse to `tensorμ X Z Y W`. -/
@[reassoc (attr := simp)]
theorem tensorμ_comp_tensorμ (X Y Z W : C) :
    tensorμ X Y Z W ≫ tensorμ X Z Y W = 𝟙 ((X ⊗ Y) ⊗ Z ⊗ W) := by
  have h : tensorμ X Z Y W = tensorδ X Y Z W := by
    simp [tensorμ, tensorδ, SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [h, tensorμ_tensorδ]

/-- In a symmetric monoidal category, `β_{X ⊗ Y, X ⊗ Y}` intertwines `tensorμ X Y X Y` with
`β_{X, X} ⊗ₘ β_{Y, Y}`. -/
@[reassoc]
theorem braiding_comp_tensorμ (X Y : C) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ tensorμ X Y X Y =
      tensorμ X Y X Y ≫ ((β_ X X).hom ⊗ₘ (β_ Y Y).hom) := by
  have h := congrArg (fun f ↦ tensorμ X Y X Y ≫ f ≫ tensorμ X Y X Y)
    (SymmetricCategory.tensorμ_braid_swap X Y)
  simpa only [Category.assoc, tensorμ_comp_tensorμ, tensorμ_comp_tensorμ_assoc, Category.comp_id,
    Category.id_comp] using h

/-- The symmetric tensor product of two symmetric bilinear forms is symmetric. -/
theorem IsSymmetricForm.tensor {M N : C} {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (hb₁ : IsSymmetricForm b₁) (hb₂ : IsSymmetricForm b₂) :
    IsSymmetricForm (tensorForm b₁ b₂) := by
  rw [isSymmetricForm_def, tensorForm, braiding_comp_tensorμ_assoc,
    tensorHom_comp_tensorHom_assoc, hb₁, hb₂]

/-- Swapping `Mᘁ ⊗ Nᘁ` before applying the tensor evaluation `ε_{M ⊗ N, Nᘁ ⊗ Mᘁ}` equals the
symmetric tensor product of the individual evaluations `ε_{M, Mᘁ}` and `ε_{N, Nᘁ}`. -/
@[reassoc]
theorem braiding_whiskerRight_comp_tensor_evaluation (M N : C) [HasRightDual M] [HasRightDual N] :
    (β_ Mᘁ Nᘁ).hom ▷ (M ⊗ N) ≫ ε_ (M ⊗ N) (Nᘁ ⊗ Mᘁ) =
      tensorμ Mᘁ Nᘁ M N ≫ (ε_ M Mᘁ ⊗ₘ ε_ N Nᘁ) ≫ (λ_ (𝟙_ C)).hom := by
  have hnat : (α_ Mᘁ M Nᘁ).hom ≫ Mᘁ ◁ (β_ M Nᘁ).hom ≫ (α_ Mᘁ Nᘁ M).inv ≫
      (β_ Mᘁ Nᘁ).hom ▷ M ≫ (α_ Nᘁ Mᘁ M).hom ≫ Nᘁ ◁ ε_ M Mᘁ =
      ε_ M Mᘁ ▷ Nᘁ ≫ (λ_ Nᘁ).hom ≫ (ρ_ Nᘁ).inv := by
    have h := braiding_naturality_left (ε_ M Mᘁ) Nᘁ
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simpa only [Category.assoc] using h.symm
  have hswap : (β_ Mᘁ Nᘁ).hom ▷ M ≫ (α_ Nᘁ Mᘁ M).hom ≫ Nᘁ ◁ ε_ M Mᘁ =
      (α_ Mᘁ Nᘁ M).hom ≫ Mᘁ ◁ (β_ Nᘁ M).hom ≫ (α_ Mᘁ M Nᘁ).inv ≫
        ε_ M Mᘁ ▷ Nᘁ ≫ (λ_ Nᘁ).hom ≫ (ρ_ Nᘁ).inv := by
    have h1 := congrArg
      (fun f ↦ (α_ Mᘁ Nᘁ M).hom ≫ Mᘁ ◁ (β_ Nᘁ M).hom ≫ (α_ Mᘁ M Nᘁ).inv ≫ f) hnat
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
      using h1
  have hswap' : ((β_ Mᘁ Nᘁ).hom ▷ M) ▷ N ≫ ((α_ Nᘁ Mᘁ M).hom ≫ Nᘁ ◁ ε_ M Mᘁ) ▷ N =
      ((α_ Mᘁ Nᘁ M).hom ≫ Mᘁ ◁ (β_ Nᘁ M).hom ≫ (α_ Mᘁ M Nᘁ).inv ≫
        ε_ M Mᘁ ▷ Nᘁ ≫ (λ_ Nᘁ).hom ≫ (ρ_ Nᘁ).inv) ▷ N := by
    rw [← comp_whiskerRight, hswap]
  calc
    (β_ Mᘁ Nᘁ).hom ▷ (M ⊗ N) ≫ ε_ (M ⊗ N) (Nᘁ ⊗ Mᘁ)
        = (α_ (Mᘁ ⊗ Nᘁ) M N).inv ≫
            (((β_ Mᘁ Nᘁ).hom ▷ M) ▷ N ≫ ((α_ Nᘁ Mᘁ M).hom ≫ Nᘁ ◁ ε_ M Mᘁ) ▷ N) ≫
            (α_ Nᘁ (𝟙_ C) N).hom ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ := by
          change (β_ Mᘁ Nᘁ).hom ▷ (M ⊗ N) ≫ (𝟙 _ ⊗≫ Nᘁ ◁ (ε_ M Mᘁ ▷ N) ⊗≫ ε_ N Nᘁ) = _
          simp only [comp_whiskerRight, Category.assoc]
          monoidal
    _ = (α_ (Mᘁ ⊗ Nᘁ) M N).inv ≫
            ((α_ Mᘁ Nᘁ M).hom ≫ Mᘁ ◁ (β_ Nᘁ M).hom ≫ (α_ Mᘁ M Nᘁ).inv ≫
              ε_ M Mᘁ ▷ Nᘁ ≫ (λ_ Nᘁ).hom ≫ (ρ_ Nᘁ).inv) ▷ N ≫
            (α_ Nᘁ (𝟙_ C) N).hom ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ := by
          rw [hswap']
    _ = tensorμ Mᘁ Nᘁ M N ≫ (ε_ M Mᘁ ⊗ₘ ε_ N Nᘁ) ≫ (λ_ (𝟙_ C)).hom := by
          dsimp only [tensorμ]
          rw [tensorHom_def]
          simp only [comp_whiskerRight, Category.assoc]
          monoidal

/-- The right-dual map of `tensorForm b₁ b₂` is `(formToRightDual b₁ ⊗ₘ formToRightDual b₂)`
followed by the braiding and `(rightDualTensorIso M N).inv`. -/
theorem formToRightDual_tensorForm {M N : C} [HasRightDual M] [HasRightDual N]
    [HasRightDual (M ⊗ N)] (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    formToRightDual (tensorForm b₁ b₂) =
      (formToRightDual b₁ ⊗ₘ formToRightDual b₂) ≫ (β_ Mᘁ Nᘁ).hom ≫
        (rightDualTensorIso M N).inv := by
  rw [formToRightDual_eq_iff, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation,
    braiding_whiskerRight_comp_tensor_evaluation, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom_assoc, formToRightDual_whiskerRight_comp_evaluation,
    formToRightDual_whiskerRight_comp_evaluation, tensorForm]

/-- The symmetric tensor product of two non-singular bilinear forms is non-singular. -/
theorem IsNonsingularForm.tensor {M N : C} [HasRightDual M] [HasRightDual N]
    [HasRightDual (M ⊗ N)] {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (hb₁ : IsNonsingularForm b₁) (hb₂ : IsNonsingularForm b₂) :
    IsNonsingularForm (tensorForm b₁ b₂) := by
  rw [isNonsingularForm_def, formToRightDual_tensorForm]
  have : IsIso (formToRightDual b₁) := hb₁
  have : IsIso (formToRightDual b₂) := hb₂
  infer_instance

end TensorForms

/-! ### Symmetric tensor product and unit on `QuadraticObj` -/

section QuadraticTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- The unit quadratic object `(𝟙_ C, (λ_ (𝟙_ C)).hom)`. -/
@[simps obj form]
noncomputable def QuadraticObj.one : QuadraticObj C where
  obj := 𝟙_ C
  form := (λ_ (𝟙_ C)).hom
  symm := by
    rw [isSymmetricForm_def, braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, unitors_equal]
  nonsingular := by
    let d := RightRigidCategory.rightDual (𝟙_ C)
    change @IsNonsingularForm C _ _ (𝟙_ C) d (λ_ (𝟙_ C)).hom
    rw [@isNonsingularForm_def C _ _ (𝟙_ C) d]
    have htr : @formToRightDual C _ _ (𝟙_ C) d (λ_ (𝟙_ C)).hom =
        (rightDualIso d.exact exactPairingUnit).inv := by
      rw [@formToRightDual_eq_iff C _ _ (𝟙_ C) d,
        @rightDualIso_inv_whiskerRight_evaluation C _ _ (𝟙_ C) _ _ d.exact exactPairingUnit]
      exact unitors_equal.symm
    rw [htr]
    infer_instance

/-- The symmetric tensor product `Q₁ ⊗ Q₂` of two non-singular quadratic objects. -/
@[simps obj form]
def QuadraticObj.tensor (Q₁ Q₂ : QuadraticObj C) : QuadraticObj C where
  obj := Q₁.obj ⊗ Q₂.obj
  form := tensorForm Q₁.form Q₂.form
  symm := Q₁.symm.tensor Q₂.symm
  nonsingular := Q₁.nonsingular.tensor Q₂.nonsingular

/-- Tensor product of isometries between quadratic objects. -/
@[simps]
def QuadraticObj.Iso.tensor {Q₁ Q₁' Q₂ Q₂' : QuadraticObj C}
    (e₁ : Q₁.Iso Q₁') (e₂ : Q₂.Iso Q₂') : (Q₁.tensor Q₂).Iso (Q₁'.tensor Q₂') where
  iso := tensorIso e₁.iso e₂.iso
  map_form := by
    dsimp only [QuadraticObj.tensor, tensorForm, tensorIso_hom]
    rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, e₁.map_form, e₂.map_form]

/-- Left unitor isometry `1 ⊗ Q ≅ Q`. -/
@[simps]
noncomputable def QuadraticObj.oneTensorIso (Q : QuadraticObj C) :
    (QuadraticObj.one.tensor Q).Iso Q where
  iso := λ_ Q.obj
  map_form := by
    dsimp only [QuadraticObj.one, QuadraticObj.tensor, tensorForm]
    rw [leftUnitor_monoidal_assoc, tensorHom_def, Category.assoc]
    congr 2
    exact (leftUnitor_naturality Q.form).symm

/-- Right unitor isometry `Q ⊗ 1 ≅ Q`. -/
@[simps]
noncomputable def QuadraticObj.tensorOneIso (Q : QuadraticObj C) :
    (Q.tensor QuadraticObj.one).Iso Q where
  iso := ρ_ Q.obj
  map_form := by
    dsimp only [QuadraticObj.one, QuadraticObj.tensor, tensorForm]
    rw [rightUnitor_monoidal_assoc, tensorHom_def, Category.assoc]
    congr 1
    rw [← rightUnitor_naturality, ← whisker_exchange_assoc, unitors_equal]

/-- Commutativity isometry `Q₁ ⊗ Q₂ ≅ Q₂ ⊗ Q₁`. -/
@[simps]
def QuadraticObj.tensorCommIso (Q₁ Q₂ : QuadraticObj C) :
    (Q₁.tensor Q₂).Iso (Q₂.tensor Q₁) where
  iso := β_ Q₁.obj Q₂.obj
  map_form := by
    have hμ : ((β_ Q₁.obj Q₂.obj).hom ⊗ₘ (β_ Q₁.obj Q₂.obj).hom) ≫
        tensorμ Q₂.obj Q₁.obj Q₂.obj Q₁.obj =
        tensorμ Q₁.obj Q₂.obj Q₁.obj Q₂.obj ≫ (β_ (Q₁.obj ⊗ Q₁.obj) (Q₂.obj ⊗ Q₂.obj)).hom := by
      have hsym : (Q₁.obj ◁ (β_ Q₂.obj Q₁.obj).hom ▷ Q₂.obj) ≫
          (Q₁.obj ◁ (β_ Q₁.obj Q₂.obj).hom ▷ Q₂.obj) = 𝟙 _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
          id_whiskerRight, whiskerLeft_id]
      symm
      dsimp only [tensorμ]
      rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
      calc
        _ = 𝟙 _ ⊗≫ ((Q₁.obj ◁ (β_ Q₂.obj Q₁.obj).hom ▷ Q₂.obj) ≫
              (Q₁.obj ◁ (β_ Q₁.obj Q₂.obj).hom ▷ Q₂.obj)) ⊗≫
              (Q₁.obj ⊗ Q₂.obj) ◁ (β_ Q₁.obj Q₂.obj).hom ⊗≫
              (β_ Q₁.obj Q₂.obj).hom ▷ (Q₂.obj ⊗ Q₁.obj) ⊗≫
              Q₂.obj ◁ (β_ Q₁.obj Q₂.obj).hom ▷ Q₁.obj ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ (Q₁.obj ⊗ Q₂.obj) ◁ (β_ Q₁.obj Q₂.obj).hom ⊗≫
              (β_ Q₁.obj Q₂.obj).hom ▷ (Q₂.obj ⊗ Q₁.obj) ⊗≫
              Q₂.obj ◁ (β_ Q₁.obj Q₂.obj).hom ▷ Q₁.obj ⊗≫ 𝟙 _ := by
            rw [hsym]; monoidal
        _ = ((β_ Q₁.obj Q₂.obj).hom ⊗ₘ (β_ Q₁.obj Q₂.obj).hom) ≫
              (α_ Q₂.obj Q₁.obj (Q₂.obj ⊗ Q₁.obj)).hom ≫
              Q₂.obj ◁ (α_ Q₁.obj Q₂.obj Q₁.obj).inv ≫
              Q₂.obj ◁ (β_ Q₁.obj Q₂.obj).hom ▷ Q₁.obj ≫
              Q₂.obj ◁ (α_ Q₂.obj Q₁.obj Q₁.obj).hom ≫
              (α_ Q₂.obj Q₂.obj (Q₁.obj ⊗ Q₁.obj)).inv := by
            rw [tensorHom_def']
            monoidal
    dsimp only [QuadraticObj.tensor, tensorForm]
    rw [← Category.assoc, hμ, Category.assoc, ← braiding_naturality_assoc,
      braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.hom_inv_id_assoc]

/-- Associativity isometry `(Q₁ ⊗ Q₂) ⊗ Q₃ ≅ Q₁ ⊗ (Q₂ ⊗ Q₃)`. -/
@[simps]
def QuadraticObj.tensorAssocIso (Q₁ Q₂ Q₃ : QuadraticObj C) :
    ((Q₁.tensor Q₂).tensor Q₃).Iso (Q₁.tensor (Q₂.tensor Q₃)) where
  iso := α_ Q₁.obj Q₂.obj Q₃.obj
  map_form := by
    dsimp only [QuadraticObj.tensor, tensorForm]
    have hsplitL : (Q₁.form ⊗ₘ
          (tensorμ Q₂.obj Q₃.obj Q₂.obj Q₃.obj ≫ (Q₂.form ⊗ₘ Q₃.form) ≫ (λ_ (𝟙_ C)).hom)) =
        (Q₁.obj ⊗ Q₁.obj) ◁ tensorμ Q₂.obj Q₃.obj Q₂.obj Q₃.obj ≫
          (Q₁.form ⊗ₘ ((Q₂.form ⊗ₘ Q₃.form) ≫ (λ_ (𝟙_ C)).hom)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hsplitR : ((tensorμ Q₁.obj Q₂.obj Q₁.obj Q₂.obj ≫ (Q₁.form ⊗ₘ Q₂.form) ≫
            (λ_ (𝟙_ C)).hom) ⊗ₘ Q₃.form) =
        tensorμ Q₁.obj Q₂.obj Q₁.obj Q₂.obj ▷ (Q₃.obj ⊗ Q₃.obj) ≫
          (((Q₁.form ⊗ₘ Q₂.form) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ Q₃.form) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [hsplitL, hsplitR, Category.assoc, Category.assoc, ← associator_monoidal_assoc]
    congr 2
    rw [tensorHom_def, tensorHom_def, tensorHom_def, tensorHom_def]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_left_assoc]
    have h1 : (α_ (𝟙_ C) (Q₂.obj ⊗ Q₂.obj) (Q₃.obj ⊗ Q₃.obj)).hom ≫
        𝟙_ C ◁ (Q₂.form ▷ (Q₃.obj ⊗ Q₃.obj)) =
        (𝟙_ C ◁ Q₂.form) ▷ (Q₃.obj ⊗ Q₃.obj) ≫
          (α_ (𝟙_ C) (𝟙_ C) (Q₃.obj ⊗ Q₃.obj)).hom :=
      (associator_naturality_middle (𝟙_ C) Q₂.form (Q₃.obj ⊗ Q₃.obj)).symm
    have h2 : (α_ (𝟙_ C) (𝟙_ C) (Q₃.obj ⊗ Q₃.obj)).hom ≫
        𝟙_ C ◁ (𝟙_ C ◁ Q₃.form) =
        (𝟙_ C ⊗ 𝟙_ C) ◁ Q₃.form ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom :=
      (associator_naturality_right (𝟙_ C) (𝟙_ C) Q₃.form).symm
    rw [reassoc_of% h1, reassoc_of% h2]
    congr 2
    rw [← whisker_exchange_assoc]
    congr 1
    monoidal

section DistributivityAndAbsorption

variable [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C]

/-- Right distributivity isometry `(Q₁ ⊥ Q₂) ⊗ Q₃ ≅ (Q₁ ⊗ Q₃) ⊥ (Q₂ ⊗ Q₃)`. -/
noncomputable def QuadraticObj.orthSumTensorIso (Q₁ Q₂ Q₃ : QuadraticObj C) :
    ((Q₁.orthSum Q₂).tensor Q₃).Iso ((Q₁.tensor Q₃).orthSum (Q₂.tensor Q₃)) where
  iso := additiveMapBiprod (tensorRight Q₃.obj) Q₁.obj Q₂.obj
  map_form := by
    let p := biprod.lift (biprod.fst (X := Q₁.obj) (Y := Q₂.obj) ▷ Q₃.obj)
      (biprod.snd (X := Q₁.obj) (Y := Q₂.obj) ▷ Q₃.obj)
    change (p ⊗ₘ p) ≫
        ((biprod.fst (X := Q₁.obj ⊗ Q₃.obj) (Y := Q₂.obj ⊗ Q₃.obj) ⊗ₘ
            biprod.fst (X := Q₁.obj ⊗ Q₃.obj) (Y := Q₂.obj ⊗ Q₃.obj)) ≫
            tensorForm Q₁.form Q₃.form +
          (biprod.snd (X := Q₁.obj ⊗ Q₃.obj) (Y := Q₂.obj ⊗ Q₃.obj) ⊗ₘ
            biprod.snd (X := Q₁.obj ⊗ Q₃.obj) (Y := Q₂.obj ⊗ Q₃.obj)) ≫
            tensorForm Q₂.form Q₃.form) =
      tensorForm ((biprod.fst ⊗ₘ biprod.fst) ≫ Q₁.form + (biprod.snd ⊗ₘ biprod.snd) ≫ Q₂.form)
        Q₃.form
    rw [tensorForm, tensorForm, tensorForm, Preadditive.comp_add,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    dsimp only [p]
    rw [biprod.lift_fst, biprod.lift_snd, ← tensorHom_id, ← tensorHom_id,
      tensorμ_natural_assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp,
      ← Preadditive.comp_add, ← Preadditive.add_comp, ← MonoidalPreadditive.add_tensor]

/-- Left distributivity isometry `Q₁ ⊗ (Q₂ ⊥ Q₃) ≅ (Q₁ ⊗ Q₂) ⊥ (Q₁ ⊗ Q₃)`. -/
noncomputable def QuadraticObj.tensorOrthSumIso (Q₁ Q₂ Q₃ : QuadraticObj C) :
    (Q₁.tensor (Q₂.orthSum Q₃)).Iso ((Q₁.tensor Q₂).orthSum (Q₁.tensor Q₃)) :=
  (Q₁.tensorCommIso (Q₂.orthSum Q₃)).trans
    ((QuadraticObj.orthSumTensorIso Q₂ Q₃ Q₁).trans
      ((Q₂.tensorCommIso Q₁).orthSum (Q₃.tensorCommIso Q₁)))

/-- Hyperbolic absorption: in a symmetric monoidal category, tensoring a hyperbolic object on the
right by any non-singular quadratic object yields a hyperbolic object:
`H(M) ⊗ Q ≅ H(M ⊗ Q.obj)`. -/
noncomputable def QuadraticObj.hyperbolicTensorIso (M : C) (Q : QuadraticObj C) :
    ((QuadraticObj.hyperbolic M (isWeaklySymmetricObj_of_symmetric M)).tensor Q).Iso
      (QuadraticObj.hyperbolic (M ⊗ Q.obj) (isWeaklySymmetricObj_of_symmetric (M ⊗ Q.obj))) where
  iso := additiveMapBiprod (tensorRight Q.obj) M Mᘁ ≪≫
    biprod.mapIso (CategoryTheory.Iso.refl (M ⊗ Q.obj))
      ((whiskerLeftIso Mᘁ Q.formIso) ≪≫ (β_ Mᘁ Q.objᘁ) ≪≫ (rightDualTensorIso M Q.obj).symm)
  map_form := by
    let e := additiveMapBiprod (tensorRight Q.obj) M Mᘁ ≪≫
      biprod.mapIso (CategoryTheory.Iso.refl (M ⊗ Q.obj))
        ((whiskerLeftIso Mᘁ Q.formIso) ≪≫ (β_ Mᘁ Q.objᘁ) ≪≫ (rightDualTensorIso M Q.obj).symm)
    have hfst : e.hom ≫ biprod.fst = biprod.fst ▷ Q.obj := by
      simp only [e, CategoryTheory.Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
        biprod.map_fst, CategoryTheory.Iso.refl_hom, additiveMapBiprod_hom_fst_assoc]
      exact Category.comp_id (biprod.fst ▷ Q.obj)
    have hsnd : e.hom ≫ biprod.snd =
        biprod.snd ▷ Q.obj ≫ (Mᘁ : C) ◁ Q.formIso.hom ≫ (β_ Mᘁ Q.objᘁ).hom ≫
          (rightDualTensorIso M Q.obj).inv := by
      simp only [e, CategoryTheory.Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
        biprod.map_snd, whiskerLeftIso_hom, CategoryTheory.Iso.symm_hom,
        additiveMapBiprod_hom_snd_assoc]
      rfl
    have hterm1 : (e.hom ⊗ₘ e.hom) ≫ (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ (M ⊗ Q.obj) (M ⊗ Q.obj)ᘁ =
        tensorμ (M ⊞ Mᘁ) Q.obj (M ⊞ Mᘁ) Q.obj ≫
          (((biprod.snd ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ) ⊗ₘ Q.form) ≫ (λ_ (𝟙_ C)).hom := by
      rw [tensorHom_comp_tensorHom_assoc, hsnd, hfst,
        ← Category.comp_id (biprod.fst ▷ Q.obj), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation,
        braiding_whiskerRight_comp_tensor_evaluation, ← tensorHom_id, ← id_tensorHom,
        tensorμ_natural_left_assoc, tensorHom_comp_tensorHom_assoc, id_whiskerRight,
        Category.id_comp, QuadraticObj.formIso_hom, formToRightDual_whiskerRight_comp_evaluation,
        ← tensorHom_id, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, id_tensorHom_id,
        Category.id_comp]
    have hterm2 : (e.hom ⊗ₘ e.hom) ≫ (biprod.fst ⊗ₘ biprod.snd) ≫
          (β_ (M ⊗ Q.obj) (M ⊗ Q.obj)ᘁ).hom ≫ ε_ (M ⊗ Q.obj) (M ⊗ Q.obj)ᘁ =
        tensorμ (M ⊞ Mᘁ) Q.obj (M ⊞ Mᘁ) Q.obj ≫
          (((biprod.fst ⊗ₘ biprod.snd) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ) ⊗ₘ Q.form) ≫
          (λ_ (𝟙_ C)).hom := by
      have hbr : (e.hom ⊗ₘ e.hom) ≫ (biprod.fst ⊗ₘ biprod.snd) ≫
            (β_ (M ⊗ Q.obj) (M ⊗ Q.obj)ᘁ).hom =
          (β_ ((M ⊞ Mᘁ) ⊗ Q.obj) ((M ⊞ Mᘁ) ⊗ Q.obj)).hom ≫
            (e.hom ⊗ₘ e.hom) ≫ (biprod.snd ⊗ₘ biprod.fst) := by
        rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, braiding_naturality]
        rfl
      rw [reassoc_of% hbr, hterm1, braiding_comp_tensorμ_assoc, tensorHom_comp_tensorHom_assoc,
        Q.symm]
      congr 2
      rw [← braiding_naturality_assoc]
    change (e.hom ⊗ₘ e.hom) ≫ hyperbolicForm (M ⊗ Q.obj) =
      tensorμ (M ⊞ Mᘁ) Q.obj (M ⊞ Mᘁ) Q.obj ≫ (hyperbolicForm M ⊗ₘ Q.form) ≫ (λ_ (𝟙_ C)).hom
    rw [hyperbolicForm_def, hyperbolicForm_def, Preadditive.comp_add, hterm1, hterm2,
      ← Preadditive.comp_add, ← Preadditive.add_comp, ← MonoidalPreadditive.add_tensor]

/-- Left hyperbolic absorption `Q ⊗ H(M) ≅ H(Q.obj ⊗ M)`. -/
noncomputable def QuadraticObj.tensorHyperbolicIso (Q : QuadraticObj C) (M : C) :
    (Q.tensor (QuadraticObj.hyperbolic M (isWeaklySymmetricObj_of_symmetric M))).Iso
      (QuadraticObj.hyperbolic (Q.obj ⊗ M) (isWeaklySymmetricObj_of_symmetric (Q.obj ⊗ M))) :=
  (Q.tensorCommIso _).trans
    ((QuadraticObj.hyperbolicTensorIso M Q).trans
      (QuadraticObj.hyperbolicIsoOfIso (β_ M Q.obj) _ _))

end DistributivityAndAbsorption

end QuadraticTensor

/-! ### The Witt ring structure on `WittGroup C` -/

section WittRingDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

namespace WittGroup

/-- Right multiplication by a fixed quadratic object `Q` as an additive endomorphism of
`WittGroup C`. -/
protected noncomputable def mulRight (Q : QuadraticObj C) : WittGroup C →+ WittGroup C :=
  lift (fun Q' ↦ mk (Q'.tensor Q))
    (fun _ _ e ↦ mk_eq_of_iso (e.tensor (.refl Q)))
    (fun Q₁ Q₂ ↦ (mk_eq_of_iso (QuadraticObj.orthSumTensorIso Q₁ Q₂ Q)).trans (mk_orthSum _ _))
    (fun M _ ↦ (mk_eq_of_iso (QuadraticObj.hyperbolicTensorIso M Q)).trans (mk_hyperbolic _ _))

private theorem mulRight_mk (Q' Q : QuadraticObj C) :
    WittGroup.mulRight Q (mk Q') = mk (Q'.tensor Q) :=
  lift_mk _ _ _ _ Q'

/-- Curried multiplication `WittGroup C →+ (WittGroup C →+ WittGroup C)` induced by the symmetric
tensor product of quadratic objects. -/
protected noncomputable def mulHom : WittGroup C →+ (WittGroup C →+ WittGroup C) :=
  lift (fun Q ↦ WittGroup.mulRight Q)
    (fun _ _ e ↦ by
      ext Q'
      simp only [mulRight_mk]
      exact mk_eq_of_iso ((QuadraticObj.Iso.refl Q').tensor e))
    (fun Q₁ Q₂ ↦ by
      ext Q'
      simp only [AddMonoidHom.add_apply, mulRight_mk]
      exact (mk_eq_of_iso (QuadraticObj.tensorOrthSumIso Q' Q₁ Q₂)).trans (mk_orthSum _ _))
    (fun M _ ↦ by
      ext Q'
      simp only [AddMonoidHom.zero_apply, mulRight_mk]
      exact (mk_eq_of_iso (QuadraticObj.tensorHyperbolicIso Q' M)).trans (mk_hyperbolic _ _))

private theorem mulHom_mk_mk (Q₁ Q₂ : QuadraticObj C) :
    WittGroup.mulHom (mk Q₂) (mk Q₁) = mk (Q₁.tensor Q₂) := by
  have h : WittGroup.mulHom (mk Q₂) = WittGroup.mulRight Q₂ := lift_mk _ _ _ _ Q₂
  rw [h, mulRight_mk]

/-- The commutative ring structure on `WittGroup C` for a right rigid symmetric preadditive
monoidal category `C` with a zero object and binary biproducts. -/
noncomputable instance instCommRing : CommRing (WittGroup C) where
  __ := instAddCommGroupWittGroup C
  one := mk QuadraticObj.one
  mul x y := WittGroup.mulHom y x
  left_distrib x y z := by
    change WittGroup.mulHom (y + z) x = WittGroup.mulHom y x + WittGroup.mulHom z x
    rw [map_add, AddMonoidHom.add_apply]
  right_distrib x y z := by
    change WittGroup.mulHom z (x + y) = WittGroup.mulHom z x + WittGroup.mulHom z y
    exact map_add (WittGroup.mulHom z) x y
  zero_mul x := map_zero (WittGroup.mulHom x)
  mul_zero x := by
    change WittGroup.mulHom 0 x = 0
    rw [map_zero, AddMonoidHom.zero_apply]
  one_mul x := by
    change WittGroup.mulHom x (mk QuadraticObj.one) = x
    have h : (AddMonoidHom.eval (mk QuadraticObj.one)).comp WittGroup.mulHom =
        AddMonoidHom.id (WittGroup C) := by
      ext Q
      change WittGroup.mulHom (mk Q) (mk QuadraticObj.one) = mk Q
      rw [mulHom_mk_mk]
      exact mk_eq_of_iso Q.oneTensorIso
    exact DFunLike.congr_fun h x
  mul_one x := by
    change WittGroup.mulHom (mk QuadraticObj.one) x = x
    have h : WittGroup.mulHom (mk QuadraticObj.one) = AddMonoidHom.id (WittGroup C) := by
      ext Q
      simp only [AddMonoidHom.id_apply, mulHom_mk_mk]
      exact mk_eq_of_iso Q.tensorOneIso
    exact DFunLike.congr_fun h x
  mul_comm x y := by
    change WittGroup.mulHom y x = WittGroup.mulHom x y
    have h1 : ∀ Q₂ : QuadraticObj C,
        WittGroup.mulHom (mk Q₂) = (AddMonoidHom.eval (mk Q₂)).comp WittGroup.mulHom := by
      intro Q₂
      ext Q₁
      change WittGroup.mulHom (mk Q₂) (mk Q₁) = WittGroup.mulHom (mk Q₁) (mk Q₂)
      rw [mulHom_mk_mk, mulHom_mk_mk]
      exact mk_eq_of_iso (Q₁.tensorCommIso Q₂)
    have h2 : ∀ z : WittGroup C,
        WittGroup.mulHom z = (AddMonoidHom.eval z).comp WittGroup.mulHom := by
      intro z
      obtain ⟨Q₁, Q₂, rfl⟩ := exists_sub z
      ext w
      change WittGroup.mulHom (mk Q₁ - mk Q₂) (mk w) = WittGroup.mulHom (mk w) (mk Q₁ - mk Q₂)
      rw [map_sub, AddMonoidHom.sub_apply, map_sub, DFunLike.congr_fun (h1 Q₁) (mk w),
        DFunLike.congr_fun (h1 Q₂) (mk w)]
      rfl
    exact DFunLike.congr_fun (h2 y) x
  mul_assoc x y z := by
    change WittGroup.mulHom z (WittGroup.mulHom y x) =
      WittGroup.mulHom (WittGroup.mulHom z y) x
    have hstep : ∀ Q₁ Q₂ Q₃ : QuadraticObj C,
        WittGroup.mulHom (mk Q₃) (WittGroup.mulHom (mk Q₂) (mk Q₁)) =
          WittGroup.mulHom (WittGroup.mulHom (mk Q₃) (mk Q₂)) (mk Q₁) := by
      intro Q₁ Q₂ Q₃
      simp only [mulHom_mk_mk]
      exact mk_eq_of_iso (QuadraticObj.tensorAssocIso Q₁ Q₂ Q₃)
    have h2 : ∀ (y' : WittGroup C) (Q₃ : QuadraticObj C),
        (WittGroup.mulHom (mk Q₃)).comp (WittGroup.mulHom y') =
          WittGroup.mulHom (WittGroup.mulHom (mk Q₃) y') := by
      intro y' Q₃
      obtain ⟨Q₁, Q₂, rfl⟩ := exists_sub y'
      ext w
      simp only [map_sub, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, hstep w Q₁ Q₃,
        hstep w Q₂ Q₃]
    obtain ⟨Q₁, Q₂, rfl⟩ := exists_sub z
    have e1 := DFunLike.congr_fun (h2 y Q₁) x
    have e2 := DFunLike.congr_fun (h2 y Q₂) x
    simp only [map_sub, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply] at e1 e2 ⊢
    rw [e1, e2]

@[simp]
theorem mk_one : mk (QuadraticObj.one (C := C)) = 1 :=
  rfl

@[simp]
theorem mk_tensor (Q₁ Q₂ : QuadraticObj C) : mk (Q₁.tensor Q₂) = mk Q₁ * mk Q₂ :=
  (mulHom_mk_mk Q₁ Q₂).symm

end WittGroup

end WittRingDef

/-! ### Symmetric monoidal functoriality of the Witt ring -/

section SymmetricFunctoriality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  [RightRigidCategory D]

omit [SymmetricCategory C] [RightRigidCategory C] [SymmetricCategory D] [RightRigidCategory D] in
private theorem η_tensor_η_comp_leftUnitor (F : C ⥤ D) [F.Monoidal] :
    (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ D)).hom = μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F := by
  rw [← cancel_epi (ε F ⊗ₘ ε F), tensorHom_comp_tensorHom_assoc, ε_η, id_tensorHom_id,
    Category.id_comp, tensorHom_def', Category.assoc,
    ← Functor.LaxMonoidal.left_unitality_assoc, leftUnitor_naturality_assoc, ε_η,
    Category.comp_id]

/-- A braided strong monoidal functor preserves the unit quadratic object up to isometry. -/
noncomputable def QuadraticObj.mapOneIso (F : C ⥤ D) [F.Braided] :
    (QuadraticObj.one.map F).Iso QuadraticObj.one where
  iso := (Functor.Monoidal.εIso F).symm
  map_form := by
    rw [Iso.symm_hom, Functor.Monoidal.εIso_inv]
    change (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ D)).hom = μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F
    exact η_tensor_η_comp_leftUnitor F

/-- A braided strong monoidal functor preserves symmetric tensor products of quadratic objects up
to isometry. -/
noncomputable def QuadraticObj.mapTensorIso (F : C ⥤ D) [F.Braided] (Q₁ Q₂ : QuadraticObj C) :
    ((Q₁.tensor Q₂).map F).Iso ((Q₁.map F).tensor (Q₂.map F)) where
  iso := (Functor.Monoidal.μIso F Q₁.obj Q₂.obj).symm
  map_form := by
    rw [Iso.symm_hom, Functor.Monoidal.μIso_inv]
    change (δ F Q₁.obj Q₂.obj ⊗ₘ δ F Q₁.obj Q₂.obj) ≫
        tensorμ (F.obj Q₁.obj) (F.obj Q₂.obj) (F.obj Q₁.obj) (F.obj Q₂.obj) ≫
          ((μ F Q₁.obj Q₁.obj ≫ F.map Q₁.form ≫ η F) ⊗ₘ
            (μ F Q₂.obj Q₂.obj ≫ F.map Q₂.form ≫ η F)) ≫ (λ_ (𝟙_ D)).hom =
      μ F (Q₁.obj ⊗ Q₂.obj) (Q₁.obj ⊗ Q₂.obj) ≫
        F.map (tensorμ Q₁.obj Q₂.obj Q₁.obj Q₂.obj ≫ (Q₁.form ⊗ₘ Q₂.form) ≫ (λ_ (𝟙_ C)).hom) ≫ η F
    rw [← cancel_epi (μ F Q₁.obj Q₂.obj ⊗ₘ μ F Q₁.obj Q₂.obj),
      tensorHom_comp_tensorHom_assoc, μ_δ, id_tensorHom_id, Category.id_comp]
    symm
    calc
      (μ F Q₁.obj Q₂.obj ⊗ₘ μ F Q₁.obj Q₂.obj) ≫
          μ F (Q₁.obj ⊗ Q₂.obj) (Q₁.obj ⊗ Q₂.obj) ≫
          F.map (tensorμ Q₁.obj Q₂.obj Q₁.obj Q₂.obj ≫ (Q₁.form ⊗ₘ Q₂.form) ≫ (λ_ (𝟙_ C)).hom) ≫
          η F
          = (μ F Q₁.obj Q₂.obj ⊗ₘ μ F Q₁.obj Q₂.obj) ≫
              μ F (Q₁.obj ⊗ Q₂.obj) (Q₁.obj ⊗ Q₂.obj) ≫
              F.map (tensorμ Q₁.obj Q₂.obj Q₁.obj Q₂.obj) ≫
              F.map (Q₁.form ⊗ₘ Q₂.form) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F := by
          simp only [F.map_comp, Category.assoc]
      _ = tensorμ (F.obj Q₁.obj) (F.obj Q₂.obj) (F.obj Q₁.obj) (F.obj Q₂.obj) ≫
            (μ F Q₁.obj Q₁.obj ⊗ₘ μ F Q₂.obj Q₂.obj) ≫
            μ F (Q₁.obj ⊗ Q₁.obj) (Q₂.obj ⊗ Q₂.obj) ≫
            F.map (Q₁.form ⊗ₘ Q₂.form) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F := by
          rw [← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc]
      _ = tensorμ (F.obj Q₁.obj) (F.obj Q₂.obj) (F.obj Q₁.obj) (F.obj Q₂.obj) ≫
            (μ F Q₁.obj Q₁.obj ⊗ₘ μ F Q₂.obj Q₂.obj) ≫
            (F.map Q₁.form ⊗ₘ F.map Q₂.form) ≫
            μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F := by
          rw [μ_natural_assoc]
      _ = tensorμ (F.obj Q₁.obj) (F.obj Q₂.obj) (F.obj Q₁.obj) (F.obj Q₂.obj) ≫
            ((μ F Q₁.obj Q₁.obj ≫ F.map Q₁.form ≫ η F) ⊗ₘ
              (μ F Q₂.obj Q₂.obj ≫ F.map Q₂.form ≫ η F)) ≫
            (λ_ (𝟙_ D)).hom := by
          rw [← η_tensor_η_comp_leftUnitor F, tensorHom_comp_tensorHom_assoc,
            tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]

section RingHom

variable [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Preadditive D] [MonoidalPreadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

namespace WittGroup

/-- The ring homomorphism `W(F) : WittGroup C →+* WittGroup D` induced by a braided (symmetric)
additive strong monoidal functor `F : C ⥤ D`. -/
noncomputable def mapRingHom (F : C ⥤ D) [F.Braided] [F.Additive] :
    WittGroup C →+* WittGroup D where
  __ := mapAddMonoidHom F
  map_one' := by
    change mapAddMonoidHom F (mk QuadraticObj.one) = mk QuadraticObj.one
    rw [mapAddMonoidHom_mk]
    exact mk_eq_of_iso (QuadraticObj.mapOneIso F)
  map_mul' x y := by
    change mapAddMonoidHom F (x * y) = mapAddMonoidHom F x * mapAddMonoidHom F y
    have h1 : ∀ Q₁ Q₂ : QuadraticObj C,
        mapAddMonoidHom F (mk Q₁ * mk Q₂) =
          mapAddMonoidHom F (mk Q₁) * mapAddMonoidHom F (mk Q₂) := by
      intro Q₁ Q₂
      rw [← mk_tensor, mapAddMonoidHom_mk, mapAddMonoidHom_mk, mapAddMonoidHom_mk, ← mk_tensor]
      exact mk_eq_of_iso (QuadraticObj.mapTensorIso F Q₁ Q₂)
    obtain ⟨A₁, A₂, rfl⟩ := exists_sub x
    obtain ⟨B₁, B₂, rfl⟩ := exists_sub y
    simp only [sub_mul, mul_sub, map_sub, h1]

@[simp]
theorem mapRingHom_toAddMonoidHom (F : C ⥤ D) [F.Braided] [F.Additive] :
    (mapRingHom F : WittGroup C →+ WittGroup D) = mapAddMonoidHom F :=
  rfl

@[simp]
theorem mapRingHom_mk (F : C ⥤ D) [F.Braided] [F.Additive] (Q : QuadraticObj C) :
    mapRingHom F (mk Q) = mk (Q.map F) :=
  mapAddMonoidHom_mk F Q

@[simp]
theorem mapRingHom_id :
    mapRingHom (𝟭 C) = RingHom.id (WittGroup C) := by
  ext x
  exact DFunLike.congr_fun mapAddMonoidHom_id x

theorem mapRingHom_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [SymmetricCategory E] [RightRigidCategory E] [Preadditive E] [MonoidalPreadditive E]
    [HasZeroObject E] [HasBinaryBiproducts E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [F.Additive] [G.Braided] [G.Additive] :
    mapRingHom (F ⋙ G) = (mapRingHom G).comp (mapRingHom F) := by
  ext x
  exact DFunLike.congr_fun (mapAddMonoidHom_comp F G) x

theorem mapRingHom_congr {F G : C ⥤ D} [F.Braided] [F.Additive] [G.Braided] [G.Additive]
    (α : F ≅ G) [α.hom.IsMonoidal] : mapRingHom F = mapRingHom G := by
  ext x
  exact DFunLike.congr_fun (mapAddMonoidHom_congr α) x

/-- A symmetric additive monoidal equivalence `C ≌ D` induces a ring isomorphism
`WittGroup C ≃+* WittGroup D`. -/
noncomputable def ringEquivOfSymmetricEquivalence (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] :
    WittGroup C ≃+* WittGroup D where
  toFun := mapRingHom e.functor
  invFun := mapRingHom e.inverse
  left_inv x := by
    have h : (mapRingHom e.inverse).comp (mapRingHom e.functor) = RingHom.id (WittGroup C) := by
      rw [← mapRingHom_comp, ← mapRingHom_congr e.unitIso, mapRingHom_id]
    exact DFunLike.congr_fun h x
  right_inv y := by
    have h : (mapRingHom e.functor).comp (mapRingHom e.inverse) = RingHom.id (WittGroup D) := by
      rw [← mapRingHom_comp, mapRingHom_congr e.counitIso, mapRingHom_id]
    exact DFunLike.congr_fun h y
  map_mul' := (mapRingHom e.functor).map_mul
  map_add' := (mapRingHom e.functor).map_add

@[simp]
theorem ringEquivOfSymmetricEquivalence_apply (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] (x : WittGroup C) :
    ringEquivOfSymmetricEquivalence e x = mapRingHom e.functor x :=
  rfl

@[simp]
theorem ringEquivOfSymmetricEquivalence_symm_apply (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] (y : WittGroup D) :
    (ringEquivOfSymmetricEquivalence e).symm y = mapRingHom e.inverse y :=
  rfl

end WittGroup

end RingHom

end SymmetricFunctoriality

/-! ### Non-vacuity and sharpness witnesses on `FGModuleCat ℚ` -/

section NonVacuity

private lemma fgMod_finrank_eq_of_iso {X Y : FGModuleCat.{0} ℚ} (e : X ≅ Y) :
    Module.finrank ℚ X = Module.finrank ℚ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

private lemma fgMod_finrank_biprod (X Y : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (X ⊞ Y : FGModuleCat.{0} ℚ) = Module.finrank ℚ X + Module.finrank ℚ Y := by
  let e : (X × Y) ≃ₗ[ℚ] (X ⊞ Y : FGModuleCat.{0} ℚ) :=
    LinearEquiv.ofLinearMap
      ((biprod.inl : X ⟶ X ⊞ Y).hom.hom.comp (LinearMap.fst ℚ X Y) +
        (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.comp (LinearMap.snd ℚ X Y))
      ((biprod.fst : X ⊞ Y ⟶ X).hom.hom.prod (biprod.snd : X ⊞ Y ⟶ Y).hom.hom)
      (by
        have htot := congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y ↦ f.hom.hom)
          (biprod.total (X := X) (Y := Y))
        exact LinearMap.ext fun v ↦ LinearMap.congr_fun htot v)
      (by
        have h11 : ∀ x : X,
            (biprod.fst : X ⊞ Y ⟶ X).hom.hom ((biprod.inl : X ⟶ X ⊞ Y).hom.hom x) = x :=
          fun x ↦ LinearMap.congr_fun
            (congrArg (fun f : X ⟶ X ↦ f.hom.hom) (biprod.inl_fst (X := X) (Y := Y))) x
        have h12 : ∀ x : X,
            (biprod.snd : X ⊞ Y ⟶ Y).hom.hom ((biprod.inl : X ⟶ X ⊞ Y).hom.hom x) = 0 :=
          fun x ↦ LinearMap.congr_fun
            (congrArg (fun f : X ⟶ Y ↦ f.hom.hom) (biprod.inl_snd (X := X) (Y := Y))) x
        have h21 : ∀ y : Y,
            (biprod.fst : X ⊞ Y ⟶ X).hom.hom ((biprod.inr : Y ⟶ X ⊞ Y).hom.hom y) = 0 :=
          fun y ↦ LinearMap.congr_fun
            (congrArg (fun f : Y ⟶ X ↦ f.hom.hom) (biprod.inr_fst (X := X) (Y := Y))) y
        have h22 : ∀ y : Y,
            (biprod.snd : X ⊞ Y ⟶ Y).hom.hom ((biprod.inr : Y ⟶ X ⊞ Y).hom.hom y) = y :=
          fun y ↦ LinearMap.congr_fun
            (congrArg (fun f : Y ⟶ Y ↦ f.hom.hom) (biprod.inr_snd (X := X) (Y := Y))) y
        refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
        · change (biprod.fst : X ⊞ Y ⟶ X).hom.hom
            ((biprod.inl : X ⟶ X ⊞ Y).hom.hom x + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom y) = x
          rw [map_add, h11, h21, add_zero]
        · change (biprod.snd : X ⊞ Y ⟶ Y).hom.hom
            ((biprod.inl : X ⟶ X ⊞ Y).hom.hom x + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom y) = y
          rw [map_add, h12, h22, zero_add])
  rw [← e.finrank_eq, Module.finrank_prod]

private lemma fgMod_finrank_hyperbolic (M : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ
      ((QuadraticObj.hyperbolic M (isWeaklySymmetricObj_of_symmetric M)).obj : FGModuleCat.{0} ℚ) =
      2 * Module.finrank ℚ M := by
  rw [QuadraticObj.hyperbolic_obj, fgMod_finrank_biprod]
  have hdual : Module.finrank ℚ (Mᘁ : FGModuleCat.{0} ℚ) = Module.finrank ℚ M :=
    Subspace.dual_finrank_eq
  rw [hdual, two_mul]

/-- The multiplicative identity `1` in `WittGroup (FGModuleCat.{0} ℚ)` is nonzero (by dimension
parity). -/
theorem wittGroup_fgModuleCat_rat_one_ne_zero :
    (1 : WittGroup (FGModuleCat.{0} ℚ)) ≠ 0 := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  rw [← WittGroup.mk_one]
  intro h
  obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := (WittGroup.mk_eq_zero_iff ℚ).mp h
  have hr := fgMod_finrank_eq_of_iso e.iso
  rw [QuadraticObj.orthSum_obj, fgMod_finrank_biprod, fgMod_finrank_hyperbolic,
    fgMod_finrank_hyperbolic] at hr
  have hunit : Module.finrank ℚ (QuadraticObj.one (C := FGModuleCat.{0} ℚ)).obj = 1 :=
    Module.finrank_self ℚ
  rw [hunit] at hr
  omega

/-- Concrete non-vacuity witness: the Witt ring `WittGroup (FGModuleCat.{0} ℚ)` is nontrivial. -/
instance instNontrivialWittGroupFGModuleCatRat : Nontrivial (WittGroup (FGModuleCat.{0} ℚ)) :=
  ⟨1, 0, wittGroup_fgModuleCat_rat_one_ne_zero⟩

private def fgModDiagEval {X : FGModuleCat.{0} ℚ}
    (b : X ⊗ X ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) (v : X) : ℚ :=
  b.hom.hom (v ⊗ₜ[ℚ] v)

private lemma fgModDiagEval_pullback {X Y : FGModuleCat.{0} ℚ} (f : X ⟶ Y)
    (b : Y ⊗ Y ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) (v : X) :
    fgModDiagEval ((f ⊗ₘ f) ≫ b) v = fgModDiagEval b (f.hom.hom v) := by
  have ht : (f ⊗ₘ f).hom.hom (v ⊗ₜ[ℚ] v) = (f.hom.hom v) ⊗ₜ[ℚ] (f.hom.hom v) := by simp
  rw [fgModDiagEval, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, ht]
  rfl

private lemma fgModDiagEval_hyperbolic (M : FGModuleCat.{0} ℚ)
    (v : (M ⊞ Mᘁ : FGModuleCat.{0} ℚ)) :
    fgModDiagEval (hyperbolicForm M) v =
      2 * ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v).toFun
        ((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) := by
  have h1 : fgModDiagEval ((biprod.snd ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ) v =
      ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v).toFun
        ((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) := by
    have ht : ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ) ⊗ₘ (biprod.fst : M ⊞ Mᘁ ⟶ M)).hom.hom (v ⊗ₜ[ℚ] v) =
        ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v) ⊗ₜ[ℚ]
          ((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) := by simp
    rw [fgModDiagEval, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, ht]
    exact FGModuleCat.FGModuleCatEvaluation_apply ℚ M _ _
  have h2 : fgModDiagEval ((biprod.fst ⊗ₘ biprod.snd) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ) v =
      ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v).toFun
        ((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) := by
    have ht : ((biprod.fst : M ⊞ Mᘁ ⟶ M) ⊗ₘ (biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ)).hom.hom (v ⊗ₜ[ℚ] v) =
        ((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) ⊗ₜ[ℚ]
          ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v) := by simp
    have hbr : (β_ M Mᘁ).hom.hom.hom
        (((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) ⊗ₜ[ℚ]
          ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v)) =
        ((biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom v) ⊗ₜ[ℚ]
          ((biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom v) := rfl
    rw [fgModDiagEval, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, ht, hbr]
    exact FGModuleCat.FGModuleCatEvaluation_apply ℚ M _ _
  change fgModDiagEval ((biprod.snd ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ) v +
      fgModDiagEval ((biprod.fst ⊗ₘ biprod.snd) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ) v = _
  rw [h1, h2, two_mul]

/-- Sharpness witness for `WittGroup.nsmul_two_eq_zero_of_sq_eq_neg_one`: over `ℚ`, where `-1` is
not a square, `1 + 1 ≠ 0` in `WittGroup (FGModuleCat.{0} ℚ)`. -/
theorem wittGroup_fgModuleCat_rat_one_add_one_ne_zero :
    (1 : WittGroup (FGModuleCat.{0} ℚ)) + 1 ≠ 0 := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let Q₁ := QuadraticObj.one (C := FGModuleCat.{0} ℚ)
  let A := Q₁.orthSum Q₁
  rw [← WittGroup.mk_one, ← WittGroup.mk_orthSum]
  intro h
  obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := (WittGroup.mk_eq_zero_iff ℚ).mp h
  let H₁ := QuadraticObj.hyperbolic M hM
  let U : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ) ⊞ 𝟙_ (FGModuleCat.{0} ℚ)
  let W : FGModuleCat.{0} ℚ := U ⊞ (M ⊞ Mᘁ)
  let eW : W ≅ N ⊞ Nᘁ := e.iso
  let bW : (W ⊗ W : FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) := (A.orthSum H₁).form
  -- Basis-induced positive-definite embedding `m ↦ (m, b.toDual m)` of `M` into `M ⊞ Mᘁ`.
  let b := Module.finBasis ℚ M
  let φ : M ⟶ Mᘁ := FGModuleCat.ofHom b.toDual
  let diagM : M ⟶ M ⊞ Mᘁ := biprod.lift (𝟙 M) φ
  let ιU : U →ₗ[ℚ] W := (biprod.inl : U ⟶ W).hom.hom
  let ιM : M →ₗ[ℚ] W := (diagM ≫ (biprod.inr : M ⊞ Mᘁ ⟶ W)).hom.hom
  let ιP : (U × M) →ₗ[ℚ] W :=
    ιU.comp (LinearMap.fst ℚ U M) + ιM.comp (LinearMap.snd ℚ U M)
  have hfstP : ∀ a m, (biprod.fst : W ⟶ U).hom.hom (ιP (a, m)) = a := by
    intro a m
    have h1 : (biprod.fst : W ⟶ U).hom.hom ((biprod.inl : U ⟶ W).hom.hom a) = a :=
      LinearMap.congr_fun
        (congrArg (fun f : U ⟶ U ↦ f.hom.hom) (biprod.inl_fst (X := U) (Y := M ⊞ Mᘁ))) a
    have h2 : (biprod.fst : W ⟶ U).hom.hom ((diagM ≫ (biprod.inr : M ⊞ Mᘁ ⟶ W)).hom.hom m) = 0 :=
      LinearMap.congr_fun (congrArg (fun f : M ⟶ U ↦ f.hom.hom)
        (by rw [Category.assoc, biprod.inr_fst, comp_zero] :
          (diagM ≫ (biprod.inr : M ⊞ Mᘁ ⟶ W)) ≫ biprod.fst = 0)) m
    change (biprod.fst : W ⟶ U).hom.hom (ιU a + ιM m) = a
    rw [map_add, h1, h2, add_zero]
  have hsndP : ∀ a m, (biprod.snd : W ⟶ M ⊞ Mᘁ).hom.hom (ιP (a, m)) = diagM.hom.hom m := by
    intro a m
    have h1 : (biprod.snd : W ⟶ M ⊞ Mᘁ).hom.hom ((biprod.inl : U ⟶ W).hom.hom a) = 0 :=
      LinearMap.congr_fun
        (congrArg (fun f : U ⟶ M ⊞ Mᘁ ↦ f.hom.hom) (biprod.inl_snd (X := U) (Y := M ⊞ Mᘁ))) a
    have h2 : (biprod.snd : W ⟶ M ⊞ Mᘁ).hom.hom
        ((diagM ≫ (biprod.inr : M ⊞ Mᘁ ⟶ W)).hom.hom m) = diagM.hom.hom m :=
      LinearMap.congr_fun (congrArg (fun f : M ⟶ M ⊞ Mᘁ ↦ f.hom.hom)
        (by rw [Category.assoc, biprod.inr_snd, Category.comp_id] :
          (diagM ≫ (biprod.inr : M ⊞ Mᘁ ⟶ W)) ≫ biprod.snd = diagM)) m
    change (biprod.snd : W ⟶ M ⊞ Mᘁ).hom.hom (ιU a + ιM m) = diagM.hom.hom m
    rw [map_add, h1, h2, zero_add]
  have hιP_inj : Function.Injective ιP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, m⟩ hker
    have ha := hfstP a m
    have hm : (biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom
        ((biprod.snd : W ⟶ M ⊞ Mᘁ).hom.hom (ιP (a, m))) = m := by
      rw [hsndP]
      exact LinearMap.congr_fun
        (congrArg (fun f : M ⟶ M ↦ f.hom.hom) (biprod.lift_fst (𝟙 M) φ)) m
    rw [LinearMap.mem_ker.mp hker, map_zero] at ha hm
    rw [map_zero] at hm
    exact Prod.ext ha.symm hm.symm
  -- Positive-definiteness of `A ⊥ H₁` on `P = range ιP`.
  let bU : (U ⊗ U : FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) := A.form
  have hposA : ∀ a : U, 0 ≤ fgModDiagEval bU a ∧ (fgModDiagEval bU a = 0 → a = 0) := by
    intro a
    let x : ℚ := (biprod.fst : U ⟶ 𝟙_ (FGModuleCat.{0} ℚ)).hom.hom a
    let y : ℚ := (biprod.snd : U ⟶ 𝟙_ (FGModuleCat.{0} ℚ)).hom.hom a
    have hQ₁ : ∀ q : ℚ,
        fgModDiagEval (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom q = q * q := fun q ↦ by
      change (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom.hom.hom (q ⊗ₜ[ℚ] q) = q * q
      simp
    have hval : fgModDiagEval bU a = x * x + y * y := by
      change fgModDiagEval ((biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom) a +
          fgModDiagEval ((biprod.snd ⊗ₘ biprod.snd) ≫ (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom) a = _
      rw [fgModDiagEval_pullback, fgModDiagEval_pullback]
      exact congrArg₂ (· + ·) (hQ₁ x) (hQ₁ y)
    rw [hval]
    refine ⟨add_nonneg (mul_self_nonneg x) (mul_self_nonneg y), fun h0 ↦ ?_⟩
    have hx : x = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg y])
    have hy : y = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg x])
    have htot := LinearMap.congr_fun
      (congrArg (fun f : U ⟶ U ↦ f.hom.hom)
        (biprod.total (X := 𝟙_ (FGModuleCat.{0} ℚ)) (Y := 𝟙_ (FGModuleCat.{0} ℚ)))) a
    change (biprod.inl : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ U).hom.hom x +
        (biprod.inr : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ U).hom.hom y = a at htot
    have hx0 : (x : 𝟙_ (FGModuleCat.{0} ℚ)) = 0 := hx
    have hy0 : (y : 𝟙_ (FGModuleCat.{0} ℚ)) = 0 := hy
    rw [hx0, hy0, map_zero, map_zero, add_zero] at htot
    exact htot.symm
  have hposM : ∀ m : M, 0 ≤ b.toDual m m ∧ (b.toDual m m = 0 → m = 0) := by
    intro m
    have hsum : b.toDual m m = ∑ i : Fin (Module.finrank ℚ M), b.repr m i * b.repr m i := by
      have hr : b.toDual m m = b.toDual m (∑ i, b.repr m i • b i) :=
        congrArg (b.toDual m) (b.sum_repr m).symm
      rw [hr, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, b.toDual_apply_left, smul_eq_mul]
    rw [hsum]
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _, fun h0 ↦ ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)] at h0
    apply b.repr.injective
    ext i
    simp [mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))]
  have hposP : ∀ a m, (a, m) ≠ 0 → 0 < fgModDiagEval bW (ιP (a, m)) := by
    intro a m hne
    have hval : fgModDiagEval bW (ιP (a, m)) = fgModDiagEval bU a + 2 * b.toDual m m := by
      change fgModDiagEval ((biprod.fst ⊗ₘ biprod.fst) ≫ bU) (ιP (a, m)) +
          fgModDiagEval ((biprod.snd ⊗ₘ biprod.snd) ≫ hyperbolicForm M) (ιP (a, m)) = _
      rw [fgModDiagEval_pullback, fgModDiagEval_pullback, hfstP, hsndP, fgModDiagEval_hyperbolic]
      have hf1 : (biprod.fst : M ⊞ Mᘁ ⟶ M).hom.hom (diagM.hom.hom m) = m :=
        LinearMap.congr_fun
          (congrArg (fun f : M ⟶ M ↦ f.hom.hom) (biprod.lift_fst (𝟙 M) φ)) m
      have hf2 : (biprod.snd : M ⊞ Mᘁ ⟶ Mᘁ).hom.hom (diagM.hom.hom m) = φ.hom.hom m :=
        LinearMap.congr_fun
          (congrArg (fun f : M ⟶ Mᘁ ↦ f.hom.hom) (biprod.lift_snd (𝟙 M) φ)) m
      rw [hf1, hf2]
      rfl
    rw [hval]
    have ⟨ha0, ha_eq⟩ := hposA a
    have ⟨hm0, hm_eq⟩ := hposM m
    by_contra hle
    push Not at hle
    have ha' : a = 0 := ha_eq (by linarith)
    have hm' : m = 0 := hm_eq (by linarith)
    exact hne (Prod.ext ha' hm')
  let P : Submodule ℚ W := LinearMap.range ιP
  have hdimU : Module.finrank ℚ U = 2 := by
    rw [fgMod_finrank_biprod]
    have h1 : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 := Module.finrank_self ℚ
    omega
  have hdimP : Module.finrank ℚ P = 2 + Module.finrank ℚ M := by
    rw [LinearMap.finrank_range_of_inj hιP_inj, Module.finrank_prod, hdimU]
  -- Isotropic subspace `I = im(N ↪ N ⊞ Nᘁ ≅ W)` of dim `dim N`.
  let ιI : N →ₗ[ℚ] W := ((biprod.inl : N ⟶ N ⊞ Nᘁ) ≫ eW.inv).hom.hom
  have hιI_inj : Function.Injective ιI := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro n hn
    have hback : (eW.hom ≫ (biprod.fst : N ⊞ Nᘁ ⟶ N)).hom.hom (ιI n) = n :=
      LinearMap.congr_fun (congrArg (fun f : N ⟶ N ↦ f.hom.hom)
        (by rw [Category.assoc, eW.inv_hom_id_assoc, biprod.inl_fst] :
          ((biprod.inl : N ⟶ N ⊞ Nᘁ) ≫ eW.inv) ≫ eW.hom ≫ (biprod.fst : N ⊞ Nᘁ ⟶ N) =
            𝟙 N)) n
    have h0 : (eW.hom ≫ (biprod.fst : N ⊞ Nᘁ ⟶ N)).hom.hom (ιI n) = 0 := by
      rw [LinearMap.mem_ker.mp hn, map_zero]
    exact hback.symm.trans h0
  let I : Submodule ℚ W := LinearMap.range ιI
  have hdimI : Module.finrank ℚ I = Module.finrank ℚ N :=
    LinearMap.finrank_range_of_inj hιI_inj
  have hisoI : ∀ n : N, fgModDiagEval bW (ιI n) = 0 := by
    intro n
    have hmap : (eW.hom ⊗ₘ eW.hom) ≫ hyperbolicForm N = bW := e.map_form
    rw [← hmap, fgModDiagEval_pullback]
    have hev : eW.hom.hom.hom (ιI n) = (biprod.inl : N ⟶ N ⊞ Nᘁ).hom.hom n :=
      LinearMap.congr_fun (congrArg (fun f : N ⟶ N ⊞ Nᘁ ↦ f.hom.hom)
        (by rw [Category.assoc, eW.inv_hom_id, Category.comp_id] :
          ((biprod.inl : N ⟶ N ⊞ Nᘁ) ≫ eW.inv) ≫ eW.hom = biprod.inl)) n
    rw [hev, fgModDiagEval_hyperbolic]
    have hsnd0 : (biprod.snd : N ⊞ Nᘁ ⟶ Nᘁ).hom.hom ((biprod.inl : N ⟶ N ⊞ Nᘁ).hom.hom n) = 0 :=
      LinearMap.congr_fun
        (congrArg (fun f : N ⟶ Nᘁ ↦ f.hom.hom) (biprod.inl_snd (X := N) (Y := Nᘁ))) n
    rw [hsnd0]
    exact mul_zero 2
  -- Dimension counting: `dim W = 2 + 2 dim M = 2 dim N`, so `dim P + dim I > dim W`.
  have hdimW : Module.finrank ℚ W = 2 + 2 * Module.finrank ℚ M := by
    rw [fgMod_finrank_biprod, hdimU]
    have hHM := fgMod_finrank_hyperbolic M
    rw [QuadraticObj.hyperbolic_obj] at hHM
    omega
  have hdimEq : Module.finrank ℚ W = 2 * Module.finrank ℚ N :=
    (fgMod_finrank_eq_of_iso eW).trans (fgMod_finrank_hyperbolic N)
  have hinf_pos : 0 < Module.finrank ℚ (P ⊓ I : Submodule ℚ W) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P I
    have hsup : Module.finrank ℚ (P ⊔ I : Submodule ℚ W) ≤ Module.finrank ℚ W :=
      Submodule.finrank_le (P ⊔ I)
    omega
  have : Nontrivial (P ⊓ I : Submodule ℚ W) := Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨w, hwP, hwI⟩, hwne⟩ := exists_ne (0 : (P ⊓ I : Submodule ℚ W))
  obtain ⟨⟨a, m⟩, rfl⟩ := hwP
  obtain ⟨n, hn⟩ := hwI
  have ham : (a, m) ≠ 0 :=
    fun h0 ↦ hwne (Subtype.ext (show ιP (a, m) = 0 by rw [h0, map_zero]))
  have hpos := hposP a m ham
  rw [← hn, hisoI n] at hpos
  exact lt_irrefl 0 hpos

end NonVacuity

end CategoryTheory.MonoidalCategory
