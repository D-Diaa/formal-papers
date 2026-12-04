/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.Hopf.AdjointAction

import PaperLib.Algebra.Bialgebra.SweedlerFour
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Adjoint Action Cocommutativity-Class Criterion

This module proves the symmetric-monoidal comultiplication identity and cocommutativity-class
criterion for the left adjoint action of an internal Hopf object `H`, together with private
concrete non-vacuity (`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`) and separation
(`HopfAlgebra.SweedlerFour ℚ`) witnesses. All results are proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.CategoryTheory.HopfObj.comul_adjointAction_eq`: expansion of `adjointAction H ≫ Δ[H]`
  in a symmetric monoidal category.
* `PaperLib.CategoryTheory.HopfObj.isLeftModCoalgebra_adjointModObj_of_isInCocommClass`: if
  `adjointAction H` lies in the cocommutativity class of `H`, then `adjointModObj H` makes `H` a
  left `H`-module coalgebra.
* `PaperLib.CategoryTheory.HopfObj.isInCocommClass_adjointAction_of_isLeftModCoalgebra`: converse
  when the antipode `𝒮[H]` is an isomorphism.
* `PaperLib.CategoryTheory.HopfObj.isLeftModCoalgebra_adjointModObj_iff`: equivalence between
  `IsLeftModCoalgebra H H` (under `adjointModObj H`) and `IsInCocommClass (adjointAction H)` when
  `𝒮[H]` is an isomorphism.

## References

* R. K. Molnar, *Semi-direct products of Hopf algebras*, Journal of Algebra (1977),
  `doi:10.1016/0021-8693(77)90208-3`.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics, American Mathematical Society, 1993, `doi:10.1090/cbms/082`.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  American Mathematical Society, 2010, `doi:10.1090/crmm/029`.
* D. E. Radford, *Hopf Algebras*, Series on Knots and Everything, World Scientific, 2011,
  `doi:10.1142/8055`.
-/

public section

universe v₁ u₁

open CategoryTheory MonoidalCategory ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

namespace PaperLib.CategoryTheory.HopfObj

section SymmetricAdjoint

open MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

private lemma braid_four_cancel_swap (H₂ H₃ H₄ X₂ : C) :
    (H₂ ◁ (β_ (H₃ ⊗ H₄) X₂).hom) ≫ (H₂ ◁ (X₂ ◁ (β_ H₃ H₄).hom)) ≫
        (H₂ ◁ (α_ X₂ H₄ H₃).inv) ≫ (α_ H₂ (X₂ ⊗ H₄) H₃).inv ≫
        ((α_ H₂ X₂ H₄).inv ▷ H₃) ≫ ((β_ (H₂ ⊗ X₂) H₄).hom ▷ H₃) ≫
        (α_ H₄ (H₂ ⊗ X₂) H₃).hom =
      (α_ H₂ (H₃ ⊗ H₄) X₂).inv ≫ ((α_ H₂ H₃ H₄).inv ▷ X₂) ≫
        ((β_ (H₂ ⊗ H₃) H₄).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
        (H₄ ◁ (α_ H₂ H₃ X₂).hom) ≫ (H₄ ◁ (H₂ ◁ (β_ H₃ X₂).hom)) ≫
        (H₄ ◁ (α_ H₂ X₂ H₃).inv) := by
  have hL :
      (β_ (H₃ ⊗ H₄) X₂).hom ≫ (X₂ ◁ (β_ H₃ H₄).hom) =
        ((β_ H₃ H₄).hom ▷ X₂) ≫ (α_ H₄ H₃ X₂).hom ≫ (H₄ ◁ (β_ H₃ X₂).hom) ≫
          (α_ H₄ X₂ H₃).inv ≫ ((β_ H₄ X₂).hom ▷ H₃) ≫ (α_ X₂ H₄ H₃).hom := by
    rw [← BraidedCategory.braiding_naturality_left]
    simp only [BraidedCategory.braiding_tensor_left_hom]
  have hL' := congrArg (H₂ ◁ ·) hL
  simp only [whiskerLeft_comp] at hL'
  rw [← Category.assoc (H₂ ◁ (β_ (H₃ ⊗ H₄) X₂).hom), hL']
  simp only [Category.assoc]
  have hcancel_alpha :
      (H₂ ◁ (α_ X₂ H₄ H₃).hom) ≫ (H₂ ◁ (α_ X₂ H₄ H₃).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  rw [← Category.assoc (H₂ ◁ (α_ X₂ H₄ H₃).hom), hcancel_alpha, Category.id_comp]
  have hcancel :
      (H₂ ◁ ((β_ H₄ X₂).hom ▷ H₃)) ≫ (α_ H₂ (X₂ ⊗ H₄) H₃).inv ≫
          ((α_ H₂ X₂ H₄).inv ▷ H₃) ≫ ((β_ (H₂ ⊗ X₂) H₄).hom ▷ H₃) =
        (α_ H₂ (H₄ ⊗ X₂) H₃).inv ≫ ((α_ H₂ H₄ X₂).inv ▷ H₃) ≫
          (((β_ H₂ H₄).hom ▷ X₂) ▷ H₃) ≫ ((α_ H₄ H₂ X₂).hom ▷ H₃) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      ← comp_whiskerRight, BraidedCategory.braiding_tensor_left_hom]
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
      whiskerLeft_id, Category.id_comp, comp_whiskerRight, comp_whiskerRight]
  rw [reassoc_of% hcancel]
  have ha1 :
      (H₂ ◁ (α_ H₄ X₂ H₃).inv) ≫ (α_ H₂ (H₄ ⊗ X₂) H₃).inv ≫ ((α_ H₂ H₄ X₂).inv ▷ H₃) =
        (α_ H₂ H₄ (X₂ ⊗ H₃)).inv ≫ (α_ (H₂ ⊗ H₄) X₂ H₃).inv := by monoidal
  rw [reassoc_of% ha1, associator_inv_naturality_right_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  have ha2 :
      (H₂ ◁ (α_ H₄ H₃ X₂).hom) ≫ (α_ H₂ H₄ (H₃ ⊗ X₂)).inv =
        (α_ H₂ (H₄ ⊗ H₃) X₂).inv ≫ ((α_ H₂ H₄ H₃).inv ▷ X₂) ≫ (α_ (H₂ ⊗ H₄) H₃ X₂).hom := by
    monoidal
  rw [reassoc_of% ha2, ← associator_naturality_left_assoc]
  have ha3_nat :
      ((H₄ ⊗ H₂) ◁ (β_ H₃ X₂).hom) ≫ (α_ (H₄ ⊗ H₂) X₂ H₃).inv ≫ ((α_ H₄ H₂ X₂).hom ▷ H₃) ≫
          (α_ H₄ (H₂ ⊗ X₂) H₃).hom =
        (α_ (H₄ ⊗ H₂) H₃ X₂).inv ≫ ((α_ H₄ H₂ H₃).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
          (H₄ ◁ (α_ H₂ H₃ X₂).hom) ≫ (H₄ ◁ (H₂ ◁ (β_ H₃ X₂).hom)) ≫
          (H₄ ◁ (α_ H₂ X₂ H₃).inv) := by
    have hm1 :
        (α_ (H₄ ⊗ H₂) X₂ H₃).inv ≫ ((α_ H₄ H₂ X₂).hom ▷ H₃) ≫ (α_ H₄ (H₂ ⊗ X₂) H₃).hom =
          (α_ H₄ H₂ (X₂ ⊗ H₃)).hom ≫ (H₄ ◁ (α_ H₂ X₂ H₃).inv) := by monoidal
    have hm2 :
        (α_ (H₄ ⊗ H₂) H₃ X₂).inv ≫ ((α_ H₄ H₂ H₃).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
            (H₄ ◁ (α_ H₂ H₃ X₂).hom) =
          (α_ H₄ H₂ (H₃ ⊗ X₂)).hom := by monoidal
    rw [hm1, associator_naturality_right_assoc, ← hm2]
    simp only [Category.assoc]
  rw [ha3_nat]
  have hbraidL :
      (H₂ ◁ ((β_ H₃ H₄).hom ▷ X₂)) ≫ (α_ H₂ (H₄ ⊗ H₃) X₂).inv ≫
          ((α_ H₂ H₄ H₃).inv ▷ X₂) ≫ (((β_ H₂ H₄).hom ▷ H₃) ▷ X₂) ≫
          (α_ (H₄ ⊗ H₂) H₃ X₂).hom ≫ (α_ (H₄ ⊗ H₂) H₃ X₂).inv ≫
          ((α_ H₄ H₂ H₃).hom ▷ X₂) =
        (α_ H₂ (H₃ ⊗ H₄) X₂).inv ≫ ((α_ H₂ H₃ H₄).inv ▷ X₂) ≫ ((β_ (H₂ ⊗ H₃) H₄).hom ▷ X₂) := by
    rw [Iso.hom_inv_id_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, ← comp_whiskerRight, BraidedCategory.braiding_tensor_left_hom]
    simp only [comp_whiskerRight]
    rw [← comp_whiskerRight_assoc (α_ H₂ H₃ H₄).inv, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have hLfull := congrArg (· ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫ (H₄ ◁ (α_ H₂ H₃ X₂).hom) ≫
    (H₄ ◁ (H₂ ◁ (β_ H₃ X₂).hom)) ≫ (H₄ ◁ (α_ H₂ X₂ H₃).inv)) hbraidL
  simpa only [Category.assoc] using hLfull

private lemma tensorμ_assoc_whiskerRight (A B X D E : C) :
    (α_ (A ⊗ B) (X ⊗ D) E).inv ≫ (tensorμ A B X D ▷ E) =
      ((A ⊗ B) ◁ (α_ X D E).hom) ≫ tensorμ A B X (D ⊗ E) ≫
        ((A ⊗ X) ◁ (α_ B D E).inv) ≫ (α_ (A ⊗ X) (B ⊗ D) E).inv := by
  dsimp only [tensorμ]
  rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
  have hm1 :
      (α_ (A ⊗ B) (X ⊗ D) E).inv ≫ ((α_ A B (X ⊗ D)).hom ▷ E) ≫
          ((A ◁ (α_ B X D).inv) ▷ E) =
        ((A ⊗ B) ◁ (α_ X D E).hom) ≫ (α_ A B (X ⊗ (D ⊗ E))).hom ≫
          (A ◁ (α_ B X (D ⊗ E)).inv) ≫ (A ◁ (α_ (B ⊗ X) D E).inv) ≫
          (α_ A ((B ⊗ X) ⊗ D) E).inv := by monoidal
  have hm2 :
      (A ◁ (α_ (X ⊗ B) D E).inv) ≫ (α_ A ((X ⊗ B) ⊗ D) E).inv ≫
          ((A ◁ (α_ X B D).hom) ▷ E) ≫ ((α_ A X (B ⊗ D)).inv ▷ E) =
        (A ◁ (α_ X B (D ⊗ E)).hom) ≫ (α_ A X (B ⊗ (D ⊗ E))).inv ≫
          ((A ⊗ X) ◁ (α_ B D E).inv) ≫ (α_ (A ⊗ X) (B ⊗ D) E).inv := by monoidal
  have hmid :
      (A ◁ (α_ (B ⊗ X) D E).inv) ≫ (α_ A ((B ⊗ X) ⊗ D) E).inv ≫
          ((A ◁ ((β_ B X).hom ▷ D)) ▷ E) =
        (A ◁ ((β_ B X).hom ▷ (D ⊗ E))) ≫ (A ◁ (α_ (X ⊗ B) D E).inv) ≫
          (α_ A ((X ⊗ B) ⊗ D) E).inv := by
    rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc,
      ← associator_inv_naturality_left, whiskerLeft_comp]
    simp only [Category.assoc]
  rw [reassoc_of% hm1, reassoc_of% hmid, hm2]
  simp only [Category.assoc]

private lemma braid_six_swap (H₁ H₂ H₃ H₄ X₁ X₂ : C) :
    (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫
        ((H₁ ⊗ H₂) ◁ (β_ (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom) ≫
        (α_ (H₁ ⊗ H₂) (X₁ ⊗ X₂) (H₃ ⊗ H₄)).inv ≫
        (tensorμ H₁ H₂ X₁ X₂ ▷ (H₃ ⊗ H₄)) ≫
        (((H₁ ⊗ X₁) ⊗ (H₂ ⊗ X₂)) ◁ (β_ H₃ H₄).hom) ≫
        tensorμ (H₁ ⊗ X₁) (H₂ ⊗ X₂) H₄ H₃ =
      ((α_ H₁ H₂ (H₃ ⊗ H₄)).hom ▷ (X₁ ⊗ X₂)) ≫
        ((H₁ ◁ (α_ H₂ H₃ H₄).inv) ▷ (X₁ ⊗ X₂)) ≫
        tensorμ H₁ ((H₂ ⊗ H₃) ⊗ H₄) X₁ X₂ ≫
        ((H₁ ⊗ X₁) ◁ (((β_ (H₂ ⊗ H₃) H₄).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
          (H₄ ◁ ((α_ H₂ H₃ X₂).hom ≫ (H₂ ◁ (β_ H₃ X₂).hom) ≫ (α_ H₂ X₂ H₃).inv)))) ≫
        (α_ (H₁ ⊗ X₁) H₄ ((H₂ ⊗ X₂) ⊗ H₃)).inv := by
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp only [whiskerLeft_comp, Category.assoc]
  have hmid :
      ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).inv) ≫
          ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).hom) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [reassoc_of% (tensorμ_assoc_whiskerRight H₁ H₂ X₁ X₂ (H₃ ⊗ H₄)),
    ← Category.assoc ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).inv), hmid, Category.id_comp,
    ← id_tensorHom X₁ (β_ (H₃ ⊗ H₄) X₂).hom, tensorμ_natural_right_assoc, whiskerLeft_id,
    id_tensorHom]
  have htail2 :
      ((H₁ ⊗ X₁) ◁ (α_ H₂ X₂ (H₃ ⊗ H₄)).inv) ≫
          (α_ (H₁ ⊗ X₁) (H₂ ⊗ X₂) (H₃ ⊗ H₄)).inv ≫
          (((H₁ ⊗ X₁) ⊗ (H₂ ⊗ X₂)) ◁ (β_ H₃ H₄).hom) ≫
          tensorμ (H₁ ⊗ X₁) (H₂ ⊗ X₂) H₄ H₃ =
        ((H₁ ⊗ X₁) ◁ (H₂ ◁ (X₂ ◁ (β_ H₃ H₄).hom))) ≫
          ((H₁ ⊗ X₁) ◁ (H₂ ◁ (α_ X₂ H₄ H₃).inv)) ≫
          ((H₁ ⊗ X₁) ◁ (α_ H₂ (X₂ ⊗ H₄) H₃).inv) ≫
          ((H₁ ⊗ X₁) ◁ ((α_ H₂ X₂ H₄).inv ▷ H₃)) ≫
          ((H₁ ⊗ X₁) ◁ ((β_ (H₂ ⊗ X₂) H₄).hom ▷ H₃)) ≫
          ((H₁ ⊗ X₁) ◁ (α_ H₄ (H₂ ⊗ X₂) H₃).hom) ≫
          (α_ (H₁ ⊗ X₁) H₄ ((H₂ ⊗ X₂) ⊗ H₃)).inv := by
    dsimp only [tensorμ]
    rw [← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc, ← associator_inv_naturality_right,
      whiskerLeft_comp_assoc]
    congr 1
    monoidal
  rw [htail2]
  have hmid4 := congrArg ((H₁ ⊗ X₁) ◁ ·) (braid_four_cancel_swap H₂ H₃ H₄ X₂)
  simp only [whiskerLeft_comp] at hmid4
  rw [reassoc_of% hmid4]
  -- Now compare the `X₁`-crossing prefix on LHS and RHS!
  have hX₁ :
      (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫
          ((H₁ ⊗ H₂) ◁ (α_ (H₃ ⊗ H₄) X₁ X₂).inv) ≫
          ((H₁ ⊗ H₂) ◁ ((β_ (H₃ ⊗ H₄) X₁).hom ▷ X₂)) ≫
          ((H₁ ⊗ H₂) ◁ (α_ X₁ (H₃ ⊗ H₄) X₂).hom) ≫
          tensorμ H₁ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂) ≫
          ((H₁ ⊗ X₁) ◁ (α_ H₂ (H₃ ⊗ H₄) X₂).inv) ≫
          ((H₁ ⊗ X₁) ◁ ((α_ H₂ H₃ H₄).inv ▷ X₂)) =
        ((α_ H₁ H₂ (H₃ ⊗ H₄)).hom ▷ (X₁ ⊗ X₂)) ≫
          ((H₁ ◁ (α_ H₂ H₃ H₄).inv) ▷ (X₁ ⊗ X₂)) ≫
          tensorμ H₁ ((H₂ ⊗ H₃) ⊗ H₄) X₁ X₂ := by
    have hnat :
        ((H₁ ◁ (α_ H₂ H₃ H₄).inv) ▷ (X₁ ⊗ X₂)) ≫ tensorμ H₁ ((H₂ ⊗ H₃) ⊗ H₄) X₁ X₂ =
          tensorμ H₁ (H₂ ⊗ (H₃ ⊗ H₄)) X₁ X₂ ≫
            ((H₁ ⊗ X₁) ◁ ((α_ H₂ H₃ H₄).inv ▷ X₂)) := by
      have hn := tensorμ_natural_left (𝟙 H₁) (α_ H₂ H₃ H₄).inv X₁ X₂
      rwa [id_tensorHom, id_whiskerRight, id_tensorHom] at hn
    rw [hnat]
    simp only [← Category.assoc]
    refine congrArg (· ≫ ((H₁ ⊗ X₁) ◁ ((α_ H₂ H₃ H₄).inv ▷ X₂))) ?_
    simp only [Category.assoc]
    dsimp only [tensorμ]
    have ha1 :
        (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫
            ((H₁ ⊗ H₂) ◁ (α_ (H₃ ⊗ H₄) X₁ X₂).inv) ≫
            ((H₁ ⊗ H₂) ◁ ((β_ (H₃ ⊗ H₄) X₁).hom ▷ X₂)) =
          ((α_ H₁ H₂ (H₃ ⊗ H₄)).hom ▷ (X₁ ⊗ X₂)) ≫
            (α_ H₁ (H₂ ⊗ (H₃ ⊗ H₄)) (X₁ ⊗ X₂)).hom ≫
            (H₁ ◁ (α_ (H₂ ⊗ (H₃ ⊗ H₄)) X₁ X₂).inv) ≫
            (H₁ ◁ ((α_ H₂ (H₃ ⊗ H₄) X₁).hom ▷ X₂)) ≫
            (H₁ ◁ ((H₂ ◁ (β_ (H₃ ⊗ H₄) X₁).hom) ▷ X₂)) ≫
            (H₁ ◁ ((α_ H₂ X₁ (H₃ ⊗ H₄)).inv ▷ X₂)) ≫
            (H₁ ◁ (α_ (H₂ ⊗ X₁) (H₃ ⊗ H₄) X₂).hom) ≫
            (H₁ ◁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).hom) ≫
            (α_ H₁ H₂ (X₁ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).inv ≫
            ((H₁ ⊗ H₂) ◁ (α_ X₁ (H₃ ⊗ H₄) X₂).inv) := by
      have hp1 :
          (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫
              ((H₁ ⊗ H₂) ◁ (α_ (H₃ ⊗ H₄) X₁ X₂).inv) =
            ((α_ H₁ H₂ (H₃ ⊗ H₄)).hom ▷ (X₁ ⊗ X₂)) ≫
              (α_ H₁ (H₂ ⊗ (H₃ ⊗ H₄)) (X₁ ⊗ X₂)).hom ≫
              (H₁ ◁ (α_ (H₂ ⊗ (H₃ ⊗ H₄)) X₁ X₂).inv) ≫
              (H₁ ◁ ((α_ H₂ (H₃ ⊗ H₄) X₁).hom ▷ X₂)) ≫
              (H₁ ◁ (α_ H₂ ((H₃ ⊗ H₄) ⊗ X₁) X₂).hom) ≫
              (α_ H₁ H₂ (((H₃ ⊗ H₄) ⊗ X₁) ⊗ X₂)).inv := by monoidal
      have hp2 :
          (H₁ ◁ (α_ H₂ (X₁ ⊗ (H₃ ⊗ H₄)) X₂).inv) ≫
              (H₁ ◁ ((α_ H₂ X₁ (H₃ ⊗ H₄)).inv ▷ X₂)) ≫
              (H₁ ◁ (α_ (H₂ ⊗ X₁) (H₃ ⊗ H₄) X₂).hom) ≫
              (H₁ ◁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).hom) ≫
              (α_ H₁ H₂ (X₁ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).inv ≫
              ((H₁ ⊗ H₂) ◁ (α_ X₁ (H₃ ⊗ H₄) X₂).inv) =
            (α_ H₁ H₂ ((X₁ ⊗ (H₃ ⊗ H₄)) ⊗ X₂)).inv := by monoidal
      rw [reassoc_of% hp1, ← associator_inv_naturality_right,
        ← whiskerLeft_comp_assoc _ (α_ H₂ ((H₃ ⊗ H₄) ⊗ X₁) X₂).hom,
        ← associator_naturality_middle, whiskerLeft_comp_assoc, ← hp2,
        ← whiskerLeft_comp_assoc H₁ (α_ H₂ (X₁ ⊗ (H₃ ⊗ H₄)) X₂).hom,
        Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    have ha2 :
        ((H₁ ⊗ H₂) ◁ (α_ X₁ (H₃ ⊗ H₄) X₂).inv) ≫
            ((H₁ ⊗ H₂) ◁ (α_ X₁ (H₃ ⊗ H₄) X₂).hom) ≫
            (α_ H₁ H₂ (X₁ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).hom ≫
            (H₁ ◁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).inv) ≫
            (H₁ ◁ ((β_ H₂ X₁).hom ▷ ((H₃ ⊗ H₄) ⊗ X₂))) =
          (α_ H₁ H₂ (X₁ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).hom ≫
            (H₁ ◁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).inv) ≫
            (H₁ ◁ ((β_ H₂ X₁).hom ▷ ((H₃ ⊗ H₄) ⊗ X₂))) := by
      rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rw [reassoc_of% ha1]
    simp only [Category.assoc]
    rw [reassoc_of% ha2]
    have ha3 :
        (H₁ ◁ (α_ (H₂ ⊗ X₁) (H₃ ⊗ H₄) X₂).hom) ≫
            (H₁ ◁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).hom) ≫
            (α_ H₁ H₂ (X₁ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).inv ≫
            (α_ H₁ H₂ (X₁ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).hom ≫
            (H₁ ◁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).inv) ≫
            (H₁ ◁ ((β_ H₂ X₁).hom ▷ ((H₃ ⊗ H₄) ⊗ X₂))) =
          (H₁ ◁ (α_ (H₂ ⊗ X₁) (H₃ ⊗ H₄) X₂).hom) ≫
            (H₁ ◁ ((β_ H₂ X₁).hom ▷ ((H₃ ⊗ H₄) ⊗ X₂))) := by
      rw [Iso.inv_hom_id_assoc,
        ← whiskerLeft_comp_assoc H₁ (α_ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂)).hom,
        Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    rw [reassoc_of% ha3,
      ← whiskerLeft_comp_assoc H₁ (α_ (H₂ ⊗ X₁) (H₃ ⊗ H₄) X₂).hom,
      ← associator_naturality_left, whiskerLeft_comp_assoc]
    have ha4 :
        (H₁ ◁ (α_ (X₁ ⊗ H₂) (H₃ ⊗ H₄) X₂).hom) ≫
            (H₁ ◁ (α_ X₁ H₂ ((H₃ ⊗ H₄) ⊗ X₂)).hom) ≫
            (α_ H₁ X₁ (H₂ ⊗ ((H₃ ⊗ H₄) ⊗ X₂))).inv ≫
            ((H₁ ⊗ X₁) ◁ (α_ H₂ (H₃ ⊗ H₄) X₂).inv) =
          (H₁ ◁ ((α_ X₁ H₂ (H₃ ⊗ H₄)).hom ▷ X₂)) ≫
            (H₁ ◁ (α_ X₁ (H₂ ⊗ (H₃ ⊗ H₄)) X₂).hom) ≫
            (α_ H₁ X₁ ((H₂ ⊗ (H₃ ⊗ H₄)) ⊗ X₂)).inv := by monoidal
    rw [ha4, BraidedCategory.braiding_tensor_left_hom H₂ (H₃ ⊗ H₄) X₁]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hX₁]

private lemma comulAdjointWrap_cocomm (H : C) [HopfObj H] :
    (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (adjointAction H ⊗ₘ adjointAction H) =
      (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
        ((H ⊗ H) ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (𝒮[H] ⊗ₘ adjointAction H))) ≫
        (α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) := by
  have hadjR :
      ((H ⊗ H) ◁ (H ◁ adjointAction H)) ≫ (α_ (H ⊗ H) H H).inv ≫
          ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) =
        (α_ (H ⊗ H) H (H ⊗ H)).inv ≫ ((μ[H] ▷ H) ▷ (H ⊗ H)) ≫ (μ[H] ▷ (H ⊗ H)) ≫
          (H ◁ adjointAction H) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange]
  rw [tensorHom_def 𝒮[H] (adjointAction H)]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hadjR]
  simp only [← Category.assoc]
  nth_rw 1 [tensorHom_def (adjointAction H) (adjointAction H)]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [adjointAction_def, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    comp_whiskerRight, tensorHom_def' μ[H] 𝒮[H], comp_whiskerRight]
  simp only [Category.assoc]
  have hpre :
      (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ ((Δ[H] ▷ H) ▷ (H ⊗ H)) ≫
          ((α_ H H H).hom ▷ (H ⊗ H)) ≫ ((H ◁ (β_ H H).hom) ▷ (H ⊗ H)) ≫
          ((α_ H H H).inv ▷ (H ⊗ H)) =
        (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ ((H ⊗ H) ◁ (Δ[H] ▷ H)) ≫
          ((H ⊗ H) ◁ (α_ H H H).hom) ≫ (α_ (H ⊗ H) H (H ⊗ H)).inv := by
    have hL :
        (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ ((Δ[H] ▷ H) ▷ (H ⊗ H)) =
          ((Δ[H] ≫ (Δ[H] ▷ H)) ⊗ₘ Δ[H]) ≫ tensorμ (H ⊗ H) H H H := by
      have hnat := (tensorμ_natural_left Δ[H] (𝟙 H) H H).symm
      rw [tensorHom_id, id_whiskerRight] at hnat
      rw [← tensorHom_id (Δ[H] ▷ H) (H ⊗ H), hnat]
      simp only [← Category.assoc]
      rw [← tensorHom_id (Δ[H] ▷ H) (H ⊗ H), tensorHom_comp_tensorHom, Category.comp_id]
    have hR :
        (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ ((H ⊗ H) ◁ (Δ[H] ▷ H)) =
          ((Δ[H] ≫ (H ◁ Δ[H])) ⊗ₘ Δ[H]) ≫ tensorμ H (H ⊗ H) H H := by
      have hnat := (tensorμ_natural_left (𝟙 H) Δ[H] H H).symm
      rw [id_tensorHom, id_whiskerRight] at hnat
      rw [← id_tensorHom (H ⊗ H) (Δ[H] ▷ H), hnat]
      simp only [← Category.assoc]
      rw [← tensorHom_id (H ◁ Δ[H]) (H ⊗ H), tensorHom_comp_tensorHom, Category.comp_id]
    have hsplit :
        ((Δ[H] ≫ (Δ[H] ▷ H) ≫ (α_ H H H).hom) ⊗ₘ Δ[H]) =
          ((Δ[H] ≫ (Δ[H] ▷ H)) ⊗ₘ Δ[H]) ≫ ((α_ H H H).hom ▷ (H ⊗ H)) := by
      rw [← Category.assoc Δ[H] (Δ[H] ▷ H), ← Category.comp_id Δ[H],
        ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    rw [reassoc_of% hL, reassoc_of% hR, ComonObj.comul_assoc, hsplit]
    simp only [Category.assoc]
    refine congrArg (((Δ[H] ≫ (Δ[H] ▷ H)) ⊗ₘ Δ[H]) ≫ ·) ?_
    dsimp only [tensorμ]
    rw [BraidedCategory.braiding_tensor_left_hom]
    have hA :
        (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) ≫
            ((H ⊗ H) ◁ ((β_ H H).hom ▷ H)) ≫ ((H ⊗ H) ◁ (α_ H H H).hom) ≫
            (α_ (H ⊗ H) H (H ⊗ H)).inv ≫ ((α_ H H H).hom ▷ (H ⊗ H)) ≫
            ((H ◁ (β_ H H).hom) ▷ (H ⊗ H)) ≫ ((α_ H H H).inv ▷ (H ⊗ H)) =
          ((α_ H H H).hom ▷ (H ⊗ H)) ≫ (α_ H (H ⊗ H) (H ⊗ H)).hom ≫
            (H ◁ (α_ (H ⊗ H) H H).inv) ≫ (H ◁ ((α_ H H H).hom ▷ H)) ≫
            (H ◁ ((H ◁ (β_ H H).hom) ▷ H)) ≫ (H ◁ ((α_ H H H).inv ▷ H)) ≫
            (H ◁ (((β_ H H).hom ▷ H) ▷ H)) ≫ (H ◁ ((α_ H H H).hom ▷ H)) ≫
            (H ◁ (α_ H (H ⊗ H) H).hom) ≫ (α_ H H ((H ⊗ H) ⊗ H)).inv ≫
            ((H ⊗ H) ◁ (α_ H H H).hom) ≫ (α_ (H ⊗ H) H (H ⊗ H)).inv := by
      have hm1 :
          (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) =
            ((α_ H H H).hom ▷ (H ⊗ H)) ≫ (α_ H (H ⊗ H) (H ⊗ H)).hom ≫
              (H ◁ (α_ (H ⊗ H) H H).inv) ≫ (H ◁ ((α_ H H H).hom ▷ H)) ≫
              (H ◁ (α_ H (H ⊗ H) H).hom) ≫ (α_ H H ((H ⊗ H) ⊗ H)).inv := by monoidal
      have hb1 :
          (H ◁ (α_ H (H ⊗ H) H).hom) ≫ (α_ H H ((H ⊗ H) ⊗ H)).inv ≫
              ((H ⊗ H) ◁ ((β_ H H).hom ▷ H)) =
            (H ◁ ((H ◁ (β_ H H).hom) ▷ H)) ≫ (H ◁ (α_ H (H ⊗ H) H).hom) ≫
              (α_ H H ((H ⊗ H) ⊗ H)).inv := by
        rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
          ← associator_naturality_middle, whiskerLeft_comp_assoc]
      have hm2 :
          (H ◁ (α_ H (H ⊗ H) H).hom) ≫ (α_ H H ((H ⊗ H) ⊗ H)).inv ≫
              ((H ⊗ H) ◁ (α_ H H H).hom) ≫ (α_ (H ⊗ H) H (H ⊗ H)).inv ≫
              ((α_ H H H).hom ▷ (H ⊗ H)) =
            (H ◁ ((α_ H H H).inv ▷ H)) ≫ (H ◁ (α_ (H ⊗ H) H H).hom) ≫
              (α_ H (H ⊗ H) (H ⊗ H)).inv := by monoidal
      have hb2 :
          (H ◁ (α_ (H ⊗ H) H H).hom) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv ≫
              ((H ◁ (β_ H H).hom) ▷ (H ⊗ H)) =
            (H ◁ (((β_ H H).hom ▷ H) ▷ H)) ≫ (H ◁ (α_ (H ⊗ H) H H).hom) ≫
              (α_ H (H ⊗ H) (H ⊗ H)).inv := by
        rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc,
          ← associator_naturality_left, whiskerLeft_comp_assoc]
      have hm3 :
          (H ◁ (α_ (H ⊗ H) H H).hom) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv ≫
              ((α_ H H H).inv ▷ (H ⊗ H)) =
            (H ◁ ((α_ H H H).hom ▷ H)) ≫ (H ◁ (α_ H (H ⊗ H) H).hom) ≫
              (α_ H H ((H ⊗ H) ⊗ H)).inv ≫ ((H ⊗ H) ◁ (α_ H H H).hom) ≫
              (α_ (H ⊗ H) H (H ⊗ H)).inv := by monoidal
      rw [reassoc_of% hm1, reassoc_of% hb1, reassoc_of% hm2, reassoc_of% hb2, hm3]
    simpa only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] using hA
  rw [reassoc_of% hpre, ← associator_inv_naturality_middle_assoc]

/-- Comultiplication of the left adjoint action in a symmetric monoidal category. -/
theorem comul_adjointAction_eq (H : C) [HopfObj H] :
    adjointAction H ≫ Δ[H] =
      (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
        ((H ⊗ H) ◁ (((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom ≫
          (𝒮[H] ⊗ₘ adjointAction H))) ≫
        (α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) := by
  -- Step 1: Expand LHS using bimonoid comultiplication and antipode anti-comultiplicativity.
  have hLHS :
      adjointAction H ≫ Δ[H] =
        ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
          ((((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H) ⊗ₘ (Δ[H] ≫ (β_ H H).hom)) ≫
            tensorμ (H ⊗ H) (H ⊗ H) H H)) ≫
          (((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
    rw [adjointAction_def]
    simp only [Category.assoc]
    rw [BimonObj.mul_comul, ← Category.assoc (μ[H] ⊗ₘ 𝒮[H]),
      tensorHom_comp_tensorHom, BimonObj.mul_comul, HopfObj.antipode_comul,
      ← Category.assoc Δ[H] (β_ H H).hom (𝒮[H] ⊗ₘ 𝒮[H]),
      ← Category.assoc (Δ[H] ⊗ₘ Δ[H]),
      ← tensorHom_comp_tensorHom ((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H) (Δ[H] ≫ (β_ H H).hom)
        (μ[H] ⊗ₘ μ[H]) (𝒮[H] ⊗ₘ 𝒮[H]),
      Category.assoc _ ((μ[H] ⊗ₘ μ[H]) ⊗ₘ (𝒮[H] ⊗ₘ 𝒮[H])),
      tensorμ_natural_assoc, tensorHom_comp_tensorHom]
  rw [hLHS]
  -- Step 2: Factor the common multiplication-and-antipode suffix out of the RHS.
  have hRHS_factor :
      (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
          ((H ⊗ H) ◁ (((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom ≫
            (𝒮[H] ⊗ₘ adjointAction H))) ≫
          (α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) =
        ((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
          ((H ⊗ H) ◁ (((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom ≫
            (H ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)))) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).inv) ≫
          (((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
    have hs :
        (𝒮[H] ⊗ₘ adjointAction H) =
          (H ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) ≫
            (𝒮[H] ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
      rw [adjointAction_def, tensorHom_def 𝒮[H]]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, ← whiskerLeft_comp H (μ[H] ⊗ₘ 𝒮[H]) μ[H],
        ← tensorHom_def 𝒮[H] ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])]
    rw [hs]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [tensorHom_def 𝒮[H] ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]), whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange,
      ← Category.assoc ((H ⊗ H) ◁ (𝒮[H] ▷ _)), associator_inv_naturality_middle,
      Category.assoc, ← comp_whiskerRight_assoc, ← tensorHom_def' μ[H] 𝒮[H],
      ← comp_whiskerRight_assoc,
      ← tensorHom_def ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])]
  rw [hRHS_factor]
  refine congrArg (· ≫ (((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]))) ?_
  -- Step 3: Normalize both six-fold comultiplication prefixes and close via `braid_six_swap`.
  have hprefL :
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
          ((((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H) ⊗ₘ (Δ[H] ≫ (β_ H H).hom)) ≫
            tensorμ (H ⊗ H) (H ⊗ H) H H) =
        (H ◁ Δ[H]) ≫ ((Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H])) ▷ (H ⊗ H)) ≫
          (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).hom ≫
          ((H ⊗ H) ◁ (β_ (H ⊗ H) (H ⊗ H)).hom) ≫
          (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv ≫
          (tensorμ H H H H ▷ (H ⊗ H)) ≫
          (((H ⊗ H) ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ≫
          tensorμ (H ⊗ H) (H ⊗ H) H H := by
    have hsep :
        (((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H) ⊗ₘ (Δ[H] ≫ (β_ H H).hom)) =
          ((Δ[H] ⊗ₘ Δ[H]) ⊗ₘ Δ[H]) ≫ (tensorμ H H H H ▷ (H ⊗ H)) ≫
            (((H ⊗ H) ⊗ (H ⊗ H)) ◁ (β_ H H).hom) := by
      rw [← tensorHom_comp_tensorHom, tensorHom_def (tensorμ H H H H) (β_ H H).hom]
    have hmid :
        (H ◁ (β_ H H).hom) ≫ (Δ[H] ⊗ₘ (Δ[H] ⊗ₘ Δ[H])) =
          (Δ[H] ⊗ₘ (Δ[H] ⊗ₘ Δ[H])) ≫ ((H ⊗ H) ◁ (β_ (H ⊗ H) (H ⊗ H)).hom) := by
      rw [tensorHom_def' Δ[H] (Δ[H] ⊗ₘ Δ[H]), ← whiskerLeft_comp_assoc,
        ← BraidedCategory.braiding_naturality, whiskerLeft_comp_assoc, whisker_exchange]
      simp only [← Category.assoc]
    rw [hsep, ← Category.assoc (α_ H H H).inv]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_assoc, reassoc_of% hmid,
      tensorHom_def' Δ[H] (Δ[H] ⊗ₘ Δ[H])]
    have hfront :
        (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (Δ[H] ⊗ₘ Δ[H])) ≫
            (Δ[H] ▷ ((H ⊗ H) ⊗ (H ⊗ H))) =
          (H ◁ Δ[H]) ≫ ((Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H])) ▷ (H ⊗ H)) ≫
            (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).hom := by
      rw [tensorHom_def' Δ[H] Δ[H], whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← associator_naturality_right_assoc, ← Category.assoc (Δ[H] ▷ H)]
      nth_rw 1 [← whisker_exchange Δ[H] Δ[H]]
      rw [Category.assoc (H ◁ Δ[H]), ← associator_naturality_middle_assoc,
        ← associator_naturality_left, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Category.assoc Δ[H], ← tensorHom_def' Δ[H] Δ[H]]
    simp only [Category.assoc]
    rw [reassoc_of% hfront]
  have hprefR :
      (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
          ((H ⊗ H) ◁ (((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom ≫
            (H ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)))) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).inv =
        (H ◁ Δ[H]) ≫ ((Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H])) ▷ (H ⊗ H)) ≫
          ((α_ H H (H ⊗ H)).hom ▷ (H ⊗ H)) ≫ ((H ◁ (α_ H H H).inv) ▷ (H ⊗ H)) ≫
          tensorμ H ((H ⊗ H) ⊗ H) H H ≫
          ((H ⊗ H) ◁ (((β_ (H ⊗ H) H).hom ▷ H) ≫ (α_ H (H ⊗ H) H).hom ≫
            (H ◁ ((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)))) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).inv := by
    have hinn :
        ((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom ≫
            (H ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) =
          ((Δ[H] ≫ (Δ[H] ▷ H)) ▷ H) ≫ ((β_ (H ⊗ H) H).hom ▷ H) ≫
            (α_ H (H ⊗ H) H).hom ≫
            (H ◁ ((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) := by
      rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        Category.assoc Δ[H], ← BraidedCategory.braiding_naturality_left, ← Category.assoc Δ[H],
        comp_whiskerRight_assoc]
    have hnat :
        tensorμ H H H H ≫ ((H ⊗ H) ◁ ((Δ[H] ≫ (Δ[H] ▷ H)) ▷ H)) =
          ((H ◁ (Δ[H] ≫ (Δ[H] ▷ H))) ▷ (H ⊗ H)) ≫ tensorμ H ((H ⊗ H) ⊗ H) H H := by
      have hn := (tensorμ_natural_left (𝟙 H) (Δ[H] ≫ (Δ[H] ▷ H)) H H).symm
      rw [id_whiskerRight, id_tensorHom, id_tensorHom] at hn
      exact hn
    have hco :
        Δ[H] ≫ (H ◁ (Δ[H] ≫ (Δ[H] ▷ H))) =
          ((Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H])) ≫ (α_ H H (H ⊗ H)).hom) ≫ (H ◁ (α_ H H H).inv) := by
      symm
      rw [tensorHom_def]
      simp only [Category.assoc]
      have hco_inn :
          ((Δ[H] ≫ (H ◁ Δ[H])) ≫ (α_ H H H).inv) = Δ[H] ≫ (Δ[H] ▷ H) := by
        rw [Category.assoc, ComonObj.comul_assoc_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [associator_naturality_right_assoc, ← ComonObj.comul_assoc_assoc,
        ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, hco_inn]
    rw [hinn, whiskerLeft_comp, ← Category.assoc (tensorμ H H H H), reassoc_of% hnat]
    nth_rw 1 [tensorHom_def' Δ[H] Δ[H]]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hco, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  rw [hprefL, hprefR]
  exact congrArg ((H ◁ Δ[H]) ≫ ((Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H])) ▷ (H ⊗ H)) ≫ ·)
    (braid_six_swap H H H H H H)

/-- If the left adjoint action `HopfObj.adjointAction H` belongs to the cocommutativity class of
`H`, then `HopfObj.adjointModObj H` makes `H` a left `H`-module coalgebra. -/
theorem isLeftModCoalgebra_adjointModObj_of_isInCocommClass (H : C) [HopfObj H]
    [IsInCocommClass (adjointAction H)] :
    let _ := adjointModObj H
    IsLeftModCoalgebra H H := by
  let _ := adjointModObj H
  refine ⟨adjointAction_counit H, ?_⟩
  change adjointAction H ≫ Δ[H] =
    (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (adjointAction H ⊗ₘ adjointAction H)
  rw [comul_adjointAction_eq, comulAdjointWrap_cocomm]
  have hc := IsInCocommClass.cocomm_smul_left (adjointAction H)
  rw [tensorHom_def' 𝒮[H] (adjointAction H),
    ← Category.assoc _ _ (𝒮[H] ▷ H), ← Category.assoc _ _ (𝒮[H] ▷ H), ← hc]
  simp only [Category.assoc]

omit [SymmetricCategory C] in
private lemma mul_pull_left (H : C) [MonObj H] :
    (H ◁ ((α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H))) ≫
        (α_ H H H).inv ≫ (μ[H] ▷ H) =
      (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
        (((μ[H] ▷ H) ≫ μ[H]) ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (H ◁ (μ[H] ▷ H)), associator_inv_naturality_middle, Category.assoc,
    ← comp_whiskerRight (H ◁ μ[H]) μ[H] H, MonObj.mul_assoc_flip,
    comp_whiskerRight, comp_whiskerRight, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, associator_inv_naturality_middle, comp_whiskerRight, Category.assoc,
    ← comp_whiskerRight_assoc ((H ◁ μ[H]) ▷ H) (μ[H] ▷ H) H,
    ← comp_whiskerRight (H ◁ μ[H]) μ[H] H, MonObj.mul_assoc_flip,
    comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
  have hm3 :
      (((μ[H] ▷ H) ≫ μ[H]) ▷ (H ⊗ H)) ≫ (α_ H H H).inv =
        (α_ ((H ⊗ H) ⊗ H) H H).inv ≫ (((μ[H] ▷ H) ▷ H) ▷ H) ≫ ((μ[H] ▷ H) ▷ H) := by
    rw [associator_inv_naturality_left, comp_whiskerRight, comp_whiskerRight]
  rw [← Category.assoc _ (α_ H H H).inv, hm3]
  have hprefix :
      (H ◁ (α_ (H ⊗ H) H H).inv) ≫ (α_ H ((H ⊗ H) ⊗ H) H).inv ≫
          ((α_ H (H ⊗ H) H).inv ▷ H) ≫ (((α_ H H H).inv ▷ H) ▷ H) =
        (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
          (α_ ((H ⊗ H) ⊗ H) H H).inv := by monoidal
  simp only [Category.assoc]
  rw [reassoc_of% hprefix]

private lemma comulAdjointWrap_cancel_left (H : C) [HopfObj H] (g : H ⊗ H ⟶ H ⊗ H) :
    ((Δ[H] ≫ (𝒮[H] ▷ H)) ▷ H) ≫ (α_ H H H).hom ≫
        (H ◁ ((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ ((H ⊗ H) ◁ g) ≫
          (α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H))) ≫
        (α_ H H H).inv ≫ (μ[H] ▷ H) =
      (H ◁ Δ[H]) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom ≫
        (H ◁ g) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) := by
  -- Step 1: Pull outer multiplications across `tensorμ` and push `g` past `μ[H]`.
  rw [whiskerLeft_comp H (Δ[H] ⊗ₘ Δ[H]), whiskerLeft_comp H (tensorμ H H H H),
    whiskerLeft_comp H ((H ⊗ H) ◁ g)]
  simp only [Category.assoc]
  rw [mul_pull_left H, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]
  have ht :
      (H ◁ tensorμ H H H H) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv ≫
          ((α_ H H H).inv ▷ (H ⊗ H)) =
        (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
          tensorμ (H ⊗ H) H H H := by
    dsimp only [tensorμ]
    have hm1 :
        (H ◁ (α_ H H (H ⊗ H)).hom) ≫ (H ◁ (H ◁ (α_ H H H).inv)) =
          (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
            (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) ≫
            (α_ H H ((H ⊗ H) ⊗ H)).hom := by monoidal
    have hm2 :
        (α_ H H ((H ⊗ H) ⊗ H)).hom ≫ (H ◁ (H ◁ (α_ H H H).hom)) ≫
            (H ◁ (α_ H H (H ⊗ H)).inv) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv ≫
            ((α_ H H H).inv ▷ (H ⊗ H)) =
          ((H ⊗ H) ◁ (α_ H H H).hom) ≫ (α_ (H ⊗ H) H (H ⊗ H)).inv := by monoidal
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hm1, ← associator_naturality_right_assoc, hm2]
  rw [reassoc_of% ht]
  have hμsplit : (((μ[H] ▷ H) ≫ μ[H]) ▷ (H ⊗ H)) =
      ((μ[H] ▷ H) ▷ (H ⊗ H)) ≫ (μ[H] ▷ (H ⊗ H)) := by rw [comp_whiskerRight]
  rw [hμsplit, ← Category.assoc (tensorμ (H ⊗ H) H H H)]
  have hμnat := (tensorμ_natural_left μ[H] (𝟙 H) H H).symm
  rw [tensorHom_id, id_whiskerRight, tensorHom_id (μ[H] ▷ H) (H ⊗ H)] at hμnat
  rw [reassoc_of% hμnat, tensorHom_def' Δ[H] Δ[H], whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
  -- Step 2: Cancel the first `H` factor via `HopfObj.antipode_left` and collapse the unit.
  have hfront :
      ((Δ[H] ≫ (𝒮[H] ▷ H)) ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫
          (H ◁ (Δ[H] ▷ (H ⊗ H))) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv ≫
          ((α_ H H H).inv ▷ (H ⊗ H)) ≫ ((μ[H] ▷ H) ▷ (H ⊗ H)) =
        ((Δ[H] ≫ (H ◁ Δ[H]) ≫ (α_ H H H).inv ≫ ((𝒮[H] ▷ H) ▷ H) ≫
          (μ[H] ▷ H)) ▷ (H ⊗ H)) := by
    rw [← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, Category.assoc Δ[H], ← whisker_exchange,
      ← Category.assoc Δ[H], Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight]
    congr 1
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc]
  rw [reassoc_of% hfront, ComonObj.comul_assoc_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight, Category.assoc Δ[H], HopfObj.antipode_left,
    comp_whiskerRight ε[H] η[H] H, ← Category.assoc Δ[H], ComonObj.counit_comul,
    comp_whiskerRight (λ_ H).inv (η[H] ▷ H) (H ⊗ H), Category.assoc]
  have hηnat := tensorμ_natural_left η[H] (𝟙 H) H H
  rw [tensorHom_id, id_whiskerRight, tensorHom_id (η[H] ▷ H) (H ⊗ H)] at hηnat
  rw [reassoc_of% hηnat]
  have hηmul :
      ((η[H] ▷ H) ▷ (H ⊗ H)) ≫ (μ[H] ▷ (H ⊗ H)) = ((λ_ H).hom ▷ (H ⊗ H)) := by
    rw [← comp_whiskerRight, MonObj.one_mul]
  rw [reassoc_of% hηmul]
  have htriv :
      ((λ_ H).inv ▷ (H ⊗ H)) ≫ tensorμ (𝟙_ C) H H H ≫ ((λ_ H).hom ▷ (H ⊗ H)) =
        (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫ (α_ H H H).hom := by
    dsimp only [tensorμ]
    simp only [Category.assoc]
    have h1 :
        ((λ_ H).inv ▷ (H ⊗ H)) ≫ (α_ (𝟙_ C) H (H ⊗ H)).hom ≫ (𝟙_ C ◁ (α_ H H H).inv) =
          (α_ H H H).inv ≫ (λ_ ((H ⊗ H) ⊗ H)).inv := by monoidal
    have h2 :
        (𝟙_ C ◁ (α_ H H H).hom) ≫ (α_ (𝟙_ C) H (H ⊗ H)).inv ≫ ((λ_ H).hom ▷ (H ⊗ H)) =
          (λ_ ((H ⊗ H) ⊗ H)).hom ≫ (α_ H H H).hom := by monoidal
    rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, h2, Iso.inv_hom_id_assoc]
  rw [reassoc_of% htriv]

private lemma comulAdjointWrap_cancel (H : C) [HopfObj H] (s : H ⟶ H) (F : H ⊗ H ⟶ H ⊗ H) :
    (H ◁ (Δ[H] ≫ (𝒮[H] ▷ H))) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫
        (α_ H H H).hom ≫ (H ◁ (((Δ[H] ≫ (𝒮[H] ▷ H)) ▷ H) ≫ (α_ H H H).hom ≫
          (H ◁ ((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ ((H ⊗ H) ◁ (F ≫ (s ▷ H))) ≫
            (α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H))) ≫
          (α_ H H H).inv ≫ (μ[H] ▷ H))) ≫
        (α_ H H H).inv ≫ (μ[H] ▷ H) =
      F ≫ (s ▷ H) := by
  -- Step 1: Apply the first-factor cancellation and group the remaining two left multiplications.
  rw [comulAdjointWrap_cancel_left]
  have hmul :
      (H ◁ ((H ◁ (F ≫ (s ▷ H))) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H))) ≫
          (α_ H H H).inv ≫ (μ[H] ▷ H) =
        (H ◁ (H ◁ (F ≫ (s ▷ H)))) ≫ (α_ H H (H ⊗ H)).inv ≫
          (μ[H] ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) := by
    rw [whiskerLeft_comp H (H ◁ (F ≫ (s ▷ H))), whiskerLeft_comp H (α_ H H H).inv,
      Category.assoc, Category.assoc, ← Category.assoc (H ◁ (μ[H] ▷ H)),
      associator_inv_naturality_middle, Category.assoc, ← comp_whiskerRight, MonObj.mul_assoc_flip,
      comp_whiskerRight, comp_whiskerRight]
    have ha :
        (H ◁ (α_ H H H).inv) ≫ (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) =
          (α_ H H (H ⊗ H)).inv ≫ (α_ (H ⊗ H) H H).inv := by monoidal
    rw [reassoc_of% ha, ← associator_inv_naturality_left_assoc]
  rw [whiskerLeft_comp H (H ◁ Δ[H]), whiskerLeft_comp H (α_ H H H).inv,
    whiskerLeft_comp H ((β_ H H).hom ▷ H), whiskerLeft_comp H (α_ H H H).hom]
  simp only [Category.assoc]
  rw [hmul, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  -- Step 2: Cancel the second `H` factor via `HopfObj.antipode_left` and clear the unit.
  have hfull :
      (H ◁ Δ[H]) ≫ (H ◁ (𝒮[H] ▷ H)) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫
          (α_ H H H).hom ≫ (H ◁ (H ◁ Δ[H])) ≫ (H ◁ (α_ H H H).inv) ≫
          (H ◁ ((β_ H H).hom ▷ H)) ≫ (H ◁ (α_ H H H).hom) ≫
          (α_ H H (H ⊗ H)).inv ≫ (μ[H] ▷ (H ⊗ H)) =
        (λ_ (H ⊗ H)).inv ≫ (η[H] ▷ (H ⊗ H)) := by
    have hbr :
        (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫
            ((β_ H H).hom ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫
            (H ◁ (α_ H H H).inv) ≫ (H ◁ ((β_ H H).hom ▷ H)) ≫
            (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv =
          (α_ H (H ⊗ H) H).inv ≫ ((β_ H (H ⊗ H)).hom ▷ H) ≫ (α_ (H ⊗ H) H H).hom := by
      rw [BraidedCategory.braiding_tensor_right_hom, comp_whiskerRight, comp_whiskerRight,
        comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
      have hmA :
          (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) ≫ (((β_ H H).hom ▷ H) ▷ H) =
            (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫
              ((β_ H H).hom ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H H).inv := by
        rw [associator_inv_naturality_left]
        simp only [← Category.assoc]
        congr 1
        monoidal
      have hmB :
          (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) ≫ ((H ◁ (β_ H H).hom) ▷ H) ≫
              ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom =
            (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) ≫
              (H ◁ ((β_ H H).hom ▷ H)) ≫ (H ◁ (α_ H H H).hom) ≫
              (α_ H H (H ⊗ H)).inv := by
        have h0 :
            (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) =
              (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) ≫ (α_ H (H ⊗ H) H).inv := by
          monoidal
        rw [reassoc_of% h0, ← Category.assoc (α_ H (H ⊗ H) H).inv,
          ← associator_inv_naturality_middle, Category.assoc]
        congr 3
        monoidal
      rw [reassoc_of% hmA, hmB]
    rw [← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc H (𝒮[H] ▷ H) (H ◁ Δ[H]), ← whisker_exchange,
      whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc H Δ[H],
      ComonObj.comul_assoc, whiskerLeft_comp, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (H ◁ (α_ H H H).hom),
      ← whiskerLeft_comp, ← associator_naturality_left, whiskerLeft_comp_assoc,
      reassoc_of% hbr, ← associator_naturality_left, ← comp_whiskerRight_assoc,
      ← BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc H ((𝒮[H] ▷ H) ▷ H) (μ[H] ▷ H),
      ← whiskerLeft_comp_assoc H (Δ[H] ▷ H),
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, Category.assoc Δ[H],
      HopfObj.antipode_left, comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc H Δ[H], ComonObj.counit_comul,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right,
      braiding_tensorUnit_right, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      associator_naturality_left]
    simp only [← Category.assoc]
    refine congrArg (· ≫ (η[H] ▷ (H ⊗ H))) ?_
    monoidal
  rw [reassoc_of% hfull, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
  have hunit :
      (λ_ (H ⊗ H)).inv ≫ (α_ (𝟙_ C) H H).inv ≫ ((λ_ H).hom ▷ H) = 𝟙 (H ⊗ H) := by monoidal
  rw [hunit, Category.comp_id]

/-- Conversely, if `𝒮[H]` is an isomorphism and `HopfObj.adjointModObj H` makes `H` a left
`H`-module coalgebra, then `HopfObj.adjointAction H` belongs to the cocommutativity class of
`H`. -/
theorem isInCocommClass_adjointAction_of_isLeftModCoalgebra (H : C) [HopfObj H] [IsIso 𝒮[H]]
    (h : let _ := adjointModObj H; IsLeftModCoalgebra H H) :
    IsInCocommClass (adjointAction H) := by
  let _ := adjointModObj H
  have hcomul :
      adjointAction H ≫ Δ[H] =
        (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (adjointAction H ⊗ₘ adjointAction H) :=
    @IsLeftModCoalgebra.smul_comul C _ _ _ H H _ _ (adjointModObj H) h
  rw [comul_adjointAction_eq, comulAdjointWrap_cocomm] at hcomul
  have hc1 := congrArg (fun k : H ⊗ H ⟶ H ⊗ H ↦
    (H ◁ (Δ[H] ≫ (𝒮[H] ▷ H))) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) ≫
      (α_ H H H).hom ≫ (H ◁ (((Δ[H] ≫ (𝒮[H] ▷ H)) ▷ H) ≫ (α_ H H H).hom ≫
        (H ◁ k) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H))) ≫
      (α_ H H H).inv ≫ (μ[H] ▷ H)) hcomul
  have h1 := comulAdjointWrap_cancel H 𝒮[H]
    (((Δ[H] ≫ (β_ H H).hom) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ adjointAction H))
  have h2 := comulAdjointWrap_cancel H 𝒮[H]
    ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ adjointAction H))
  rw [tensorHom_def' 𝒮[H] (adjointAction H)] at hc1
  simp only [← Category.assoc] at hc1 h1 h2
  rw [h1, h2] at hc1
  rw [isInCocommClass_iff_left]
  simpa only [Category.assoc] using ((cancel_mono (𝒮[H] ▷ H)).mp hc1).symm

/-- For a Hopf object `H` in a symmetric monoidal category whose antipode `𝒮[H]` is an
isomorphism, `HopfObj.adjointModObj H` makes `H` a left `H`-module coalgebra if and only if
`HopfObj.adjointAction H` lies in the cocommutativity class of `H`. -/
theorem isLeftModCoalgebra_adjointModObj_iff (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    (let _ := adjointModObj H; IsLeftModCoalgebra H H) ↔
      IsInCocommClass (adjointAction H) :=
  ⟨fun h ↦ isInCocommClass_adjointAction_of_isLeftModCoalgebra H h,
   fun _ ↦ isLeftModCoalgebra_adjointModObj_of_isInCocommClass H⟩

end SymmetricAdjoint

section Examples

private lemma toHopfObj_adjointAction_tmul {R : Type u₁} {H : Type u₁}
    [CommRing R] [Ring H] [HopfAlgebra R H] (a b : H) :
    let _ : HopfObj (ModuleCat.of R H) := HopfAlgebra.toHopfObj R H
    (adjointAction (ModuleCat.of R H)) (a ⊗ₜ[R] b) =
      (LinearMap.mul' R H)
        ((TensorProduct.map (LinearMap.mul' R H) (HopfAlgebra.antipode R))
          ((TensorProduct.assoc R H H H).symm
            ((LinearMap.lTensor H (TensorProduct.comm R H H).toLinearMap)
              ((TensorProduct.assoc R H H H) ((Coalgebra.comul (R := R) a) ⊗ₜ[R] b))))) := by
  intro _
  rw [adjointAction_def]
  rfl

private theorem example_perm3_adjointModObj_nonvacuous :
    let H := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ := adjointModObj H
    IsLeftModAlgebra H H ∧ IsLeftModCoalgebra H H ∧
      IsInCocommClass (adjointAction H) ∧
      adjointAction H ≠ ε[H] ▷ H ≫ (λ_ H).hom := by
  let H := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ := adjointModObj H
  have _ : IsCommComonObj H :=
    (HopfAlgebra.isCommComonObj_toHopfObj_iff ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))).mpr
      inferInstance
  have _ : IsInCocommClass (adjointAction H) :=
    isInCocommClass_of_isCommComonObj (adjointAction H)
  refine ⟨isLeftModAlgebra_adjointModObj H,
    isLeftModCoalgebra_adjointModObj_of_isInCocommClass H, inferInstance, ?_⟩
  intro heq
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hval := congrArg (fun f : H ⊗ H ⟶ H ↦
    f (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ))) heq
  have hL :
      (adjointAction H)
          (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
        MonoidAlgebra.single (s₁ * s₂ * s₁) (1 : ℤ) := by
    rw [toHopfObj_adjointAction_tmul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
    simp only [MonoidAlgebra.lsingle_apply, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
    have hs1 : s₁⁻¹ = s₁ := by decide
    rw [hs1, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, one_mul]
  have hR :
      (ε[H] ▷ H ≫ (λ_ H).hom)
          (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
        MonoidAlgebra.single s₂ (1 : ℤ) := by
    change (λ_ H).hom ((ε[H] (MonoidAlgebra.single s₁ (1 : ℤ))) ⊗ₜ[ℤ]
      MonoidAlgebra.single s₂ (1 : ℤ)) = _
    rw [HopfAlgebra.toHopfObj_counit]
    change (λ_ H).hom ((Coalgebra.counit (R := ℤ) (MonoidAlgebra.single s₁ (1 : ℤ))) ⊗ₜ[ℤ]
      MonoidAlgebra.single s₂ (1 : ℤ)) = _
    rw [MonoidAlgebra.counit_single, Bialgebra.counit_one,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul]
  rw [hL, hR] at hval
  have hne : s₁ * s₂ * s₁ ≠ s₂ := by decide
  exact hne ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp hval)

private theorem example_sweedlerFour_adjointModObj_separates :
    let H := ModuleCat.of ℚ (HopfAlgebra.SweedlerFour ℚ)
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℚ (HopfAlgebra.SweedlerFour ℚ)
    let _ := adjointModObj H
    IsLeftModAlgebra H H ∧ IsIso 𝒮[H] ∧
      ¬ IsLeftModCoalgebra H H ∧ ¬ IsInCocommClass (adjointAction H) := by
  let H := ModuleCat.of ℚ (HopfAlgebra.SweedlerFour ℚ)
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℚ (HopfAlgebra.SweedlerFour ℚ)
  let _ := adjointModObj H
  -- Step 1: Exhibit the explicit inverse of the antipode on `SweedlerFour ℚ`.
  have hS : IsIso 𝒮[H] := by
    refine ⟨ModuleCat.ofHom
        { toFun := fun u ↦ ⟨u.c1, u.cg, -u.cgx, u.cx⟩
          map_add' := fun _ _ ↦ by ext <;> simp [neg_add_rev, add_comm]
          map_smul' := fun _ _ ↦ by ext <;> simp }, ?_, ?_⟩
    · apply ModuleCat.hom_ext
      apply HopfAlgebra.SweedlerFour.linearMap_ext
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HopfAlgebra.toHopfObj_antipode,
          ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply, HopfAlgebra.antipode_one]
        rfl
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HopfAlgebra.toHopfObj_antipode,
          ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply]
        rw [show (HopfAlgebraStruct.antipode ℚ) HopfAlgebra.SweedlerFour.g =
          HopfAlgebra.SweedlerFour.g from HopfAlgebra.SweedlerFour.antipode_g]
        ext <;> simp
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HopfAlgebra.toHopfObj_antipode,
          ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply]
        rw [show (HopfAlgebraStruct.antipode ℚ) HopfAlgebra.SweedlerFour.x =
          -HopfAlgebra.SweedlerFour.gx from HopfAlgebra.SweedlerFour.antipode_x]
        ext <;> simp
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HopfAlgebra.toHopfObj_antipode,
          ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply]
        rw [show (HopfAlgebraStruct.antipode ℚ) HopfAlgebra.SweedlerFour.gx =
          HopfAlgebra.SweedlerFour.x from HopfAlgebra.SweedlerFour.antipode_gx]
        ext <;> simp
    · apply ModuleCat.hom_ext
      apply HopfAlgebra.SweedlerFour.linearMap_ext
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          HopfAlgebra.toHopfObj_antipode, ModuleCat.hom_id, LinearMap.id_apply]
        change (HopfAlgebra.antipode ℚ (1 : HopfAlgebra.SweedlerFour ℚ)) = 1
        exact HopfAlgebra.antipode_one
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          HopfAlgebra.toHopfObj_antipode, ModuleCat.hom_id, LinearMap.id_apply]
        change (HopfAlgebra.antipode ℚ HopfAlgebra.SweedlerFour.g) = HopfAlgebra.SweedlerFour.g
        exact HopfAlgebra.SweedlerFour.antipode_g
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          HopfAlgebra.toHopfObj_antipode, ModuleCat.hom_id, LinearMap.id_apply]
        change (HopfAlgebra.antipode ℚ HopfAlgebra.SweedlerFour.gx) = HopfAlgebra.SweedlerFour.x
        exact HopfAlgebra.SweedlerFour.antipode_gx
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          HopfAlgebra.toHopfObj_antipode, ModuleCat.hom_id, LinearMap.id_apply]
        have hnegx :
            ({ c1 := 0, cg := 0, cx := -1, cgx := 0 } : HopfAlgebra.SweedlerFour ℚ) =
              -HopfAlgebra.SweedlerFour.x := by
          ext <;> norm_num
        change (HopfAlgebra.antipode ℚ
          ({ c1 := 0, cg := 0, cx := -1, cgx := 0 } : HopfAlgebra.SweedlerFour ℚ)) =
            HopfAlgebra.SweedlerFour.gx
        rw [hnegx, map_neg, HopfAlgebra.SweedlerFour.antipode_x, neg_neg]
  -- Step 2: Evaluate both sides of `smul_comul` on `x ⊗ₜ g` to separate `-2 ≠ 0`.
  have hnot : ¬ IsLeftModCoalgebra H H := by
    intro hmod
    have hsmul := @IsLeftModCoalgebra.smul_comul _ _ _ _ H H _ _ (adjointModObj H) hmod
    have hpt := congrArg (fun f : H ⊗ H ⟶ H ⊗ H ↦
      (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        (f (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g)))) hsmul
    have hadj_xg :
        (adjointAction H)
            (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g) =
          (-2 : ℚ) • HopfAlgebra.SweedlerFour.gx := by
      rw [toHopfObj_adjointAction_tmul, HopfAlgebra.SweedlerFour.comul_x,
        TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add]
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, HopfAlgebra.SweedlerFour.antipode_x, HopfAlgebra.antipode_one]
      ext <;> norm_num
    have hadj_gg :
        (adjointAction H)
            (HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g) =
          HopfAlgebra.SweedlerFour.g := by
      rw [toHopfObj_adjointAction_tmul, HopfAlgebra.SweedlerFour.comul_g]
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, HopfAlgebra.SweedlerFour.antipode_g]
      ext <;> norm_num
    have hadj_1g :
        (adjointAction H)
            ((1 : HopfAlgebra.SweedlerFour ℚ) ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g) =
          HopfAlgebra.SweedlerFour.g := by
      rw [toHopfObj_adjointAction_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, HopfAlgebra.antipode_one, one_mul, mul_one]
    have hL :
        (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
          (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
          ((adjointAction H ≫ Δ[H])
            (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) = (-2 : ℚ) := by
      change (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        (Δ[H] ((adjointAction H)
          (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g)))) = _
      rw [hadj_xg, HopfAlgebra.toHopfObj_comul]
      change (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        (Coalgebra.comul (R := ℚ) ((-2 : ℚ) • HopfAlgebra.SweedlerFour.gx))) = _
      rw [map_smul, HopfAlgebra.SweedlerFour.comul_gx]
      simp [HopfAlgebra.SweedlerFour.c1Hom_apply, HopfAlgebra.SweedlerFour.cgxHom_apply]
    have hR :
        (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
          (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
          (((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
            (adjointAction H ⊗ₘ adjointAction H))
            (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) = (0 : ℚ) := by
      change (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        ((adjointAction H ⊗ₘ adjointAction H)
          ((tensorμ H H H H)
            ((Δ[H] HopfAlgebra.SweedlerFour.x) ⊗ₜ[ℚ]
              (Δ[H] HopfAlgebra.SweedlerFour.g))))) = _
      rw [HopfAlgebra.toHopfObj_comul]
      change (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        ((adjointAction H ⊗ₘ adjointAction H)
          ((tensorμ H H H H)
            ((Coalgebra.comul (R := ℚ) HopfAlgebra.SweedlerFour.x) ⊗ₜ[ℚ]
              (Coalgebra.comul (R := ℚ) HopfAlgebra.SweedlerFour.g))))) = _
      rw [HopfAlgebra.SweedlerFour.comul_x, HopfAlgebra.SweedlerFour.comul_g,
        TensorProduct.add_tmul, map_add, map_add, map_add,
        ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
      change (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
          (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
          ((TensorProduct.map (adjointAction H).hom (adjointAction H).hom)
            (TensorProduct.tensorTensorTensorComm ℚ _ _ _ _
              ((HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.x) ⊗ₜ[ℚ]
                (HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g)))) +
        (TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
          (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
          ((TensorProduct.map (adjointAction H).hom (adjointAction H).hom)
            (TensorProduct.tensorTensorTensorComm ℚ _ _ _ _
              ((HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] (1 : HopfAlgebra.SweedlerFour ℚ)) ⊗ₜ[ℚ]
                (HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))))) = _
      simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
      change (LinearMap.mul' ℚ ℚ)
          ((HopfAlgebra.SweedlerFour.c1Hom
            ((adjointAction H)
              (HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) ⊗ₜ[ℚ]
            (HopfAlgebra.SweedlerFour.cgxHom
              ((adjointAction H)
                (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) +
          (HopfAlgebra.SweedlerFour.c1Hom
            ((adjointAction H)
              (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) ⊗ₜ[ℚ]
            (HopfAlgebra.SweedlerFour.cgxHom
              ((adjointAction H)
                ((1 : HopfAlgebra.SweedlerFour ℚ) ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g)))) = _
      rw [hadj_gg, hadj_xg, hadj_1g]
      simp [HopfAlgebra.SweedlerFour.c1Hom_apply, HopfAlgebra.SweedlerFour.cgxHom_apply]
    change (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        ((adjointAction H ≫ Δ[H])
          (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) =
      (LinearMap.mul' ℚ ℚ) ((TensorProduct.map (HopfAlgebra.SweedlerFour.c1Hom (R := ℚ))
        (HopfAlgebra.SweedlerFour.cgxHom (R := ℚ)))
        (((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
          (adjointAction H ⊗ₘ adjointAction H))
          (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℚ] HopfAlgebra.SweedlerFour.g))) at hpt
    rw [hL, hR] at hpt
    norm_num at hpt
  exact ⟨isLeftModAlgebra_adjointModObj H, hS, hnot,
    fun _ ↦ hnot (isLeftModCoalgebra_adjointModObj_of_isInCocommClass H)⟩

end Examples

end PaperLib.CategoryTheory.HopfObj
