/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenQuotient
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple

import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenUnitarity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Semisimple.Finrank

/-!
# Modular Verlinde Fusion Ring and Realization for Affine $\mathfrak{so}_{2r}$

For every rank $r \ge 4$ and positive integer level $k \ge 1$, this module constructs the
modular Verlinde fusion ring `soEvenModularFusionRing r k hr hk` on `soEvenAlcove r k`
realized by the semisimplified tilting quotient category `SoEvenModCat r k hr hk`.

The 16 axioms of `ModularFusionRing` are verified from the categorical structure of
`SoEvenModCat r k hr hk`:
- Quantum dimensions, ribbon twists, and Hopf links on `alcoveObjQ` match `soEvenSMatrix` and
  `soEvenTwist` via `alcoveFamily_rightDim`, `alcoveFamily_twist`, and `alcoveFamily_hopfLink`.
- Row Hermitian orthogonality follows directly from `soEvenSMatrix_orthog`.
- Ribbon balancing follows from `TauCeti.BalancedCategory.twist_tensor` and
  `TauCeti.trace_biproduct`.
- The Verlinde formula follows from the braided right partial-trace endomorphism
  `centralAct Y X : Y ⟶ Y`, which is multiplicative in `X`, invariant under isomorphism,
  additive on finite biproducts, and acts on each simple `alcoveObjQ x` by the scalar
  `S_{X, x} / d_x`.

Finally, we verify `IsSoEvenKacPetersonRing r k hr (Equiv.refl _)` and
`IsModularRealization`, yielding `affine_soEven_wzw_modularity_proof`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CategoryTheory

open MonoidalCategory BraidedCategory Limits ExactPairing

/-! ### Section 1: Braided Partial Trace and Central Endomorphisms -/

section PartialTrace

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C]

/-- Right partial trace of a morphism `f : X ⊗ B ⟶ Y ⊗ B` over `B` in a pivotal category. -/
private noncomputable def rightPartialTrace {X Y B : C} (f : X ⊗ B ⟶ Y ⊗ B) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ f ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
    Y ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫ (ρ_ Y).hom

private lemma rightTrace_rightPartialTrace {X B : C} (f : X ⊗ B ⟶ X ⊗ B) :
    TauCeti.rightTrace (rightPartialTrace f) = TauCeti.rightTrace f :=
  (TauCeti.rightTrace_tensorObj f).symm

private lemma rightPartialTrace_whiskerRight_comp {X₁ X₂ Y B : C}
    (u : X₁ ⟶ X₂) (f : X₂ ⊗ B ⟶ Y ⊗ B) :
    rightPartialTrace (u ▷ B ≫ f) = u ≫ rightPartialTrace f := by
  dsimp only [rightPartialTrace]
  rw [comp_whiskerRight]
  have h1 : u ≫ (ρ_ X₂).inv = (ρ_ X₁).inv ≫ u ▷ 𝟙_ C := by
    rw [← cancel_mono (ρ_ X₂).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h2 : u ▷ 𝟙_ C ≫ X₂ ◁ η_ B Bᘁ = X₁ ◁ η_ B Bᘁ ≫ u ▷ (B ⊗ Bᘁ) := by
    simpa only using (whisker_exchange u (η_ B Bᘁ)).symm
  have h3 : u ▷ (B ⊗ Bᘁ) ≫ (α_ X₂ B Bᘁ).inv = (α_ X₁ B Bᘁ).inv ≫ (u ▷ B) ▷ Bᘁ := by
    rw [← associator_inv_naturality_left]
  calc (ρ_ X₁).inv ≫ X₁ ◁ η_ B Bᘁ ≫ (α_ X₁ B Bᘁ).inv ≫ ((u ▷ B) ▷ Bᘁ ≫ f ▷ Bᘁ) ≫
        (α_ Y B Bᘁ).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y).hom
      = ((ρ_ X₁).inv ≫ X₁ ◁ η_ B Bᘁ ≫ (α_ X₁ B Bᘁ).inv ≫ (u ▷ B) ▷ Bᘁ) ≫
        f ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y).hom := by simp only [Category.assoc]
    _ = ((ρ_ X₁).inv ≫ X₁ ◁ η_ B Bᘁ ≫ u ▷ (B ⊗ Bᘁ) ≫ (α_ X₂ B Bᘁ).inv) ≫
        f ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y).hom := by rw [← h3]
    _ = ((ρ_ X₁).inv ≫ (u ▷ 𝟙_ C ≫ X₂ ◁ η_ B Bᘁ) ≫ (α_ X₂ B Bᘁ).inv) ≫
        f ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y).hom := by rw [← Category.assoc (X₁ ◁ _), ← h2, Category.assoc]
    _ = (u ≫ (ρ_ X₂).inv ≫ X₂ ◁ η_ B Bᘁ ≫ (α_ X₂ B Bᘁ).inv) ≫
        f ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y).hom := by simp only [← Category.assoc, h1]
    _ = _ := by simp only [Category.assoc]

private lemma rightPartialTrace_comp_whiskerRight {X Y₁ Y₂ B : C}
    (f : X ⊗ B ⟶ Y₁ ⊗ B) (v : Y₁ ⟶ Y₂) :
    rightPartialTrace (f ≫ v ▷ B) = rightPartialTrace f ≫ v := by
  dsimp only [rightPartialTrace]
  rw [comp_whiskerRight]
  have h1 : (v ▷ B) ▷ Bᘁ ≫ (α_ Y₂ B Bᘁ).hom = (α_ Y₁ B Bᘁ).hom ≫ v ▷ (B ⊗ Bᘁ) := by
    rw [associator_naturality_left]
  have h2 : v ▷ (B ⊗ Bᘁ) ≫
      Y₂ ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) =
      Y₁ ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫ v ▷ 𝟙_ C := by
    exact Eq.symm (whisker_exchange v
      (@ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B)))
  have h3 : v ▷ 𝟙_ C ≫ (ρ_ Y₂).hom = (ρ_ Y₁).hom ≫ v := rightUnitor_naturality v
  calc (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ (f ▷ Bᘁ ≫ (v ▷ B) ▷ Bᘁ) ≫
        (α_ Y₂ B Bᘁ).hom ≫
        Y₂ ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y₂).hom
      = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ f ▷ Bᘁ ≫
        ((v ▷ B) ▷ Bᘁ ≫ (α_ Y₂ B Bᘁ).hom) ≫
        Y₂ ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (ρ_ Y₂).hom := by simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ f ▷ Bᘁ ≫
        (α_ Y₁ B Bᘁ).hom ≫
        (v ▷ (B ⊗ Bᘁ) ≫
          Y₂ ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B)) ≫
        (ρ_ Y₂).hom := by rw [h1]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ f ▷ Bᘁ ≫
        (α_ Y₁ B Bᘁ).hom ≫
        Y₁ ◁ @ExactPairing.evaluation C _ _ Bᘁ B (TauCeti.pivotalExactPairing B) ≫
        (v ▷ 𝟙_ C ≫ (ρ_ Y₂).hom) := by rw [h2]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

private lemma rightPartialTrace_comm {X Y A B : C} (g : A ⟶ B) (h : X ⊗ B ⟶ Y ⊗ A) :
    rightPartialTrace (X ◁ g ≫ h) = rightPartialTrace (h ≫ Y ◁ g) := by
  dsimp only [rightPartialTrace]
  rw [TauCeti.pivotalExactPairing_evaluation A, TauCeti.pivotalExactPairing_evaluation B]
  rw [comp_whiskerRight, comp_whiskerRight]
  have hR : (Y ◁ g) ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
      Y ◁ ((TauCeti.pivotalIsoApp B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ : C)ᘁ) =
      (Y ⊗ A) ◁ gᘁ ≫ (α_ Y A Aᘁ).hom ≫
        Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) := by
    calc (Y ◁ g) ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
          Y ◁ ((TauCeti.pivotalIsoApp B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ : C)ᘁ)
        = (α_ Y A Bᘁ).hom ≫ Y ◁ (g ▷ Bᘁ) ≫
          Y ◁ ((TauCeti.pivotalIsoApp B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ : C)ᘁ) := by
          rw [associator_naturality_middle_assoc]
      _ = (α_ Y A Bᘁ).hom ≫
          Y ◁ (g ▷ Bᘁ ≫ (TauCeti.pivotalIsoApp B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ : C)ᘁ) := by
          rw [← MonoidalCategory.whiskerLeft_comp]
      _ = (α_ Y A Bᘁ).hom ≫
          Y ◁ (A ◁ gᘁ ≫ (TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) := by
          rw [TauCeti.whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight g]
      _ = (α_ Y A Bᘁ).hom ≫ Y ◁ (A ◁ gᘁ) ≫
          Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) := by
          rw [MonoidalCategory.whiskerLeft_comp]
      _ = (Y ⊗ A) ◁ gᘁ ≫ (α_ Y A Aᘁ).hom ≫
          Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) := by
          rw [← associator_naturality_right_assoc]
  have hL : X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ (X ⊗ B) ◁ gᘁ =
      X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ (X ◁ g) ▷ Aᘁ := by
    calc X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ (X ⊗ B) ◁ gᘁ
        = X ◁ η_ B Bᘁ ≫ X ◁ (B ◁ gᘁ) ≫ (α_ X B Aᘁ).inv := by
          rw [associator_inv_naturality_right]
      _ = X ◁ (η_ B Bᘁ ≫ B ◁ gᘁ) ≫ (α_ X B Aᘁ).inv := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = X ◁ (η_ A Aᘁ ≫ g ▷ Aᘁ) ≫ (α_ X B Aᘁ).inv := by
          rw [coevaluation_comp_rightAdjointMate g]
      _ = X ◁ η_ A Aᘁ ≫ X ◁ (g ▷ Aᘁ) ≫ (α_ X B Aᘁ).inv := by
          rw [MonoidalCategory.whiskerLeft_comp_assoc]
      _ = X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ (X ◁ g) ▷ Aᘁ := by
          rw [← associator_inv_naturality_middle]
  calc (ρ_ X).inv ≫ X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ ((X ◁ g) ▷ Aᘁ ≫ h ▷ Aᘁ) ≫
        (α_ Y A Aᘁ).hom ≫ Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) ≫
        (ρ_ Y).hom
      = (ρ_ X).inv ≫ (X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ (X ◁ g) ▷ Aᘁ) ≫ h ▷ Aᘁ ≫
        (α_ Y A Aᘁ).hom ≫ Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) ≫
        (ρ_ Y).hom := by simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ (X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ (X ⊗ B) ◁ gᘁ) ≫ h ▷ Aᘁ ≫
        (α_ Y A Aᘁ).hom ≫ Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) ≫
        (ρ_ Y).hom := by rw [← hL]
    _ = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ ((X ⊗ B) ◁ gᘁ ≫ h ▷ Aᘁ) ≫
        (α_ Y A Aᘁ).hom ≫ Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) ≫
        (ρ_ Y).hom := by simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ (h ▷ Bᘁ ≫ (Y ⊗ A) ◁ gᘁ) ≫
        (α_ Y A Aᘁ).hom ≫ Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ) ≫
        (ρ_ Y).hom := by rw [whisker_exchange]
    _ = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ h ▷ Bᘁ ≫
        ((Y ⊗ A) ◁ gᘁ ≫ (α_ Y A Aᘁ).hom ≫
          Y ◁ ((TauCeti.pivotalIsoApp A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ : C)ᘁ)) ≫
        (ρ_ Y).hom := by simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ η_ B Bᘁ ≫ (α_ X B Bᘁ).inv ≫ h ▷ Bᘁ ≫
        ((Y ◁ g) ▷ Bᘁ ≫ (α_ Y B Bᘁ).hom ≫
          Y ◁ ((TauCeti.pivotalIsoApp B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ : C)ᘁ)) ≫
        (ρ_ Y).hom := by rw [← hR]
    _ = _ := by simp only [Category.assoc]

private lemma rightPartialTrace_whiskerLeft {A Y Y' B : C} (f : Y ⊗ B ⟶ Y' ⊗ B) :
    rightPartialTrace ((α_ A Y B).hom ≫ A ◁ f ≫ (α_ A Y' B).inv) = A ◁ rightPartialTrace f := by
  dsimp only [rightPartialTrace]
  monoidal

private lemma rightPartialTrace_tensorObj {X Y A B : C} (h : X ⊗ (A ⊗ B) ⟶ Y ⊗ (A ⊗ B)) :
    rightPartialTrace h =
      rightPartialTrace (rightPartialTrace ((α_ X A B).hom ≫ h ≫ (α_ Y A B).inv)) := by
  dsimp only [rightPartialTrace]
  rw [TauCeti.pivotalExactPairing_tensor_evaluation A B]
  have hnat : h ▷ (A ⊗ B)ᘁ ≫ (α_ Y (A ⊗ B) (A ⊗ B)ᘁ).hom ≫
      Y ◁ ((A ⊗ B) ◁ (rightDualTensorIso A B).hom) =
      (X ⊗ (A ⊗ B)) ◁ (rightDualTensorIso A B).hom ≫
        h ▷ (Bᘁ ⊗ Aᘁ) ≫ (α_ Y (A ⊗ B) (Bᘁ ⊗ Aᘁ)).hom := by
    rw [← associator_naturality_right, ← Category.assoc, ← whisker_exchange, Category.assoc]
  have hcoev : X ◁ η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (α_ X (A ⊗ B) (A ⊗ B)ᘁ).inv ≫
      (X ⊗ (A ⊗ B)) ◁ (rightDualTensorIso A B).hom =
      X ◁ @ExactPairing.coevaluation C _ _ (A ⊗ B) (Bᘁ ⊗ Aᘁ) inferInstance ≫
        (α_ X (A ⊗ B) (Bᘁ ⊗ Aᘁ)).inv := by
    calc X ◁ η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (α_ X (A ⊗ B) (A ⊗ B)ᘁ).inv ≫
          (X ⊗ (A ⊗ B)) ◁ (rightDualTensorIso A B).hom
        = X ◁ η_ (A ⊗ B) (A ⊗ B)ᘁ ≫
          X ◁ ((A ⊗ B) ◁ (rightDualTensorIso A B).hom) ≫ (α_ X (A ⊗ B) (Bᘁ ⊗ Aᘁ)).inv := by
          rw [associator_inv_naturality_right]
      _ = X ◁ (η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (A ⊗ B) ◁ (rightDualTensorIso A B).hom) ≫
          (α_ X (A ⊗ B) (Bᘁ ⊗ Aᘁ)).inv := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = X ◁ @ExactPairing.coevaluation C _ _ (A ⊗ B) (Bᘁ ⊗ Aᘁ) inferInstance ≫
          (α_ X (A ⊗ B) (Bᘁ ⊗ Aᘁ)).inv := by
          rw [TauCeti.coevaluation_comp_whiskerLeft_rightDualTensorIso_hom]
  calc (ρ_ X).inv ≫ X ◁ η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (α_ X (A ⊗ B) (A ⊗ B)ᘁ).inv ≫
        h ▷ (A ⊗ B)ᘁ ≫ (α_ Y (A ⊗ B) (A ⊗ B)ᘁ).hom ≫
        Y ◁ ((A ⊗ B) ◁ (rightDualTensorIso A B).hom ≫
          @ExactPairing.evaluation C _ _ (Bᘁ ⊗ Aᘁ) (A ⊗ B)
            (@ExactPairing.tensor C _ _ Bᘁ Aᘁ B A
              (TauCeti.pivotalExactPairing B) (TauCeti.pivotalExactPairing A))) ≫
        (ρ_ Y).hom
      = (ρ_ X).inv ≫ X ◁ η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (α_ X (A ⊗ B) (A ⊗ B)ᘁ).inv ≫
        (h ▷ (A ⊗ B)ᘁ ≫ (α_ Y (A ⊗ B) (A ⊗ B)ᘁ).hom ≫
          Y ◁ ((A ⊗ B) ◁ (rightDualTensorIso A B).hom)) ≫
        Y ◁ @ExactPairing.evaluation C _ _ (Bᘁ ⊗ Aᘁ) (A ⊗ B)
            (@ExactPairing.tensor C _ _ Bᘁ Aᘁ B A
              (TauCeti.pivotalExactPairing B) (TauCeti.pivotalExactPairing A)) ≫
        (ρ_ Y).hom := by rw [MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ (X ◁ η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (α_ X (A ⊗ B) (A ⊗ B)ᘁ).inv ≫
          (X ⊗ (A ⊗ B)) ◁ (rightDualTensorIso A B).hom) ≫
        h ▷ (Bᘁ ⊗ Aᘁ) ≫ (α_ Y (A ⊗ B) (Bᘁ ⊗ Aᘁ)).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ (Bᘁ ⊗ Aᘁ) (A ⊗ B)
            (@ExactPairing.tensor C _ _ Bᘁ Aᘁ B A
              (TauCeti.pivotalExactPairing B) (TauCeti.pivotalExactPairing A)) ≫
        (ρ_ Y).hom := by rw [hnat]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫
        X ◁ @ExactPairing.coevaluation C _ _ (A ⊗ B) (Bᘁ ⊗ Aᘁ) inferInstance ≫
        (α_ X (A ⊗ B) (Bᘁ ⊗ Aᘁ)).inv ≫
        h ▷ (Bᘁ ⊗ Aᘁ) ≫ (α_ Y (A ⊗ B) (Bᘁ ⊗ Aᘁ)).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ (Bᘁ ⊗ Aᘁ) (A ⊗ B)
            (@ExactPairing.tensor C _ _ Bᘁ Aᘁ B A
              (TauCeti.pivotalExactPairing B) (TauCeti.pivotalExactPairing A)) ≫
        (ρ_ Y).hom := by rw [hcoev]; simp only [Category.assoc]
    _ = _ := by
      rw [ExactPairing.tensor_coevaluation,
        @ExactPairing.tensor_evaluation C _ _ _ _ _ _
          (TauCeti.pivotalExactPairing B) (TauCeti.pivotalExactPairing A)]
      monoidal

private lemma rightPartialTrace_add [Preadditive C] [MonoidalPreadditive C]
    {X Y B : C} (f g : X ⊗ B ⟶ Y ⊗ B) :
    rightPartialTrace (f + g) = rightPartialTrace f + rightPartialTrace g := by
  simp only [rightPartialTrace, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

private lemma rightPartialTrace_zero [Preadditive C] [MonoidalPreadditive C]
    {X Y B : C} : rightPartialTrace (0 : X ⊗ B ⟶ Y ⊗ B) = 0 := by
  simp only [rightPartialTrace, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

private lemma rightPartialTrace_sum [Preadditive C] [MonoidalPreadditive C]
    {ι : Type*} (s : Finset ι) {X Y B : C} (f : ι → (X ⊗ B ⟶ Y ⊗ B)) :
    rightPartialTrace (∑ i ∈ s, f i) = ∑ i ∈ s, rightPartialTrace (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, rightPartialTrace_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rightPartialTrace_add, ih]

variable [BraidedCategory C]

/-- The braided central endomorphism `centralAct Y X : Y ⟶ Y` obtained by taking the right partial
trace of the double braiding `(β_ Y X).hom ≫ (β_ X Y).hom` over `X`. -/
private noncomputable def centralAct (Y X : C) : Y ⟶ Y :=
  rightPartialTrace ((β_ Y X).hom ≫ (β_ X Y).hom)

private lemma trace_centralAct [TauCeti.SphericalCategory C] (Y X : C) :
    TauCeti.trace (centralAct Y X) = hopfLink Y X := by
  rw [TauCeti.trace_eq_rightTrace, centralAct, rightTrace_rightPartialTrace,
    ← TauCeti.trace_eq_rightTrace, ← hopfLink_def]

private lemma centralAct_congr (Y : C) {X X' : C} (e : X ≅ X') :
    centralAct Y X = centralAct Y X' := by
  have h1 : (β_ Y X).hom ≫ (β_ X Y).hom =
      Y ◁ e.hom ≫ (β_ Y X').hom ≫ (β_ X' Y).hom ≫ Y ◁ e.inv := by
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  dsimp only [centralAct]
  rw [h1, rightPartialTrace_comm e.hom]
  have h2 : ((β_ Y X').hom ≫ (β_ X' Y).hom ≫ Y ◁ e.inv) ≫ Y ◁ e.hom =
      (β_ Y X').hom ≫ (β_ X' Y).hom := by
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [h2]

private lemma centralAct_biproduct [Preadditive C] [MonoidalPreadditive C]
    {ι : Type*} [Fintype ι] (Y : C) (F : ι → C) [HasBiproduct F] :
    centralAct Y (⨁ F) = ∑ i : ι, centralAct Y (F i) := by
  dsimp only [centralAct]
  have hid : (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom =
      ∑ i : ι, Y ◁ (biproduct.π F i) ≫ Y ◁ (biproduct.ι F i) ≫
        (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom := by
    have hsum : ∀ (s : Finset ι) (g : ι → (⨁ F ⟶ ⨁ F)),
        Y ◁ (∑ i ∈ s, g i) = ∑ i ∈ s, Y ◁ g i := fun s g ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, MonoidalPreadditive.whiskerLeft_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidalPreadditive.whiskerLeft_add, ih]
    have h1 : 𝟙 (Y ⊗ ⨁ F) = ∑ i : ι, Y ◁ (biproduct.π F i ≫ biproduct.ι F i) := by
      rw [← hsum, biproduct.total, MonoidalCategory.whiskerLeft_id]
    calc (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom
        = 𝟙 (Y ⊗ ⨁ F) ≫ (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom := (Category.id_comp _).symm
      _ = (∑ i : ι, Y ◁ (biproduct.π F i ≫ biproduct.ι F i)) ≫
          (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom := by rw [h1]
      _ = ∑ i : ι, Y ◁ (biproduct.π F i ≫ biproduct.ι F i) ≫
          (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom := by rw [Preadditive.sum_comp]
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hid, rightPartialTrace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rightPartialTrace_comm (biproduct.π F i)]
  have hnat : (Y ◁ biproduct.ι F i ≫ (β_ Y (⨁ F)).hom ≫ (β_ (⨁ F) Y).hom) ≫
      Y ◁ biproduct.π F i = (β_ Y (F i)).hom ≫ (β_ (F i) Y).hom := by
    rw [Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp, biproduct.ι_π_self,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [hnat]

private lemma centralAct_tensor (Y A B : C) :
    centralAct Y (A ⊗ B) = centralAct Y A ≫ centralAct Y B := by
  dsimp only [centralAct]
  rw [rightPartialTrace_tensorObj]
  have hhex : (α_ Y A B).hom ≫ ((β_ Y (A ⊗ B)).hom ≫ (β_ (A ⊗ B) Y).hom) ≫ (α_ Y A B).inv =
      (β_ Y A).hom ▷ B ≫
        ((α_ A Y B).hom ≫ A ◁ ((β_ Y B).hom ≫ (β_ B Y).hom) ≫ (α_ A Y B).inv) ≫
        (β_ A Y).hom ▷ B := by
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  rw [hhex, rightPartialTrace_whiskerRight_comp, rightPartialTrace_comp_whiskerRight,
    rightPartialTrace_whiskerLeft]
  have hnat : (β_ Y A).hom ≫ A ◁ rightPartialTrace ((β_ Y B).hom ≫ (β_ B Y).hom) ≫
      (β_ A Y).hom =
      ((β_ Y A).hom ≫ (β_ A Y).hom) ≫ rightPartialTrace ((β_ Y B).hom ≫ (β_ B Y).hom) ▷ A := by
    rw [BraidedCategory.braiding_naturality_right, ← Category.assoc]
  rw [hnat, rightPartialTrace_comp_whiskerRight]

end PartialTrace

/-! ### Section 2: General Helpers for Duals, Twists, and Sums -/

private lemma rightAdjointMate_smul {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    {X Y : C} (c : ℂ) (f : X ⟶ Y) : (c • f)ᘁ = c • fᘁ := by
  refine @ExactPairing.rightHom_ext _ _ _ X Xᘁ Yᘁ inferInstance _ _ ?_
  rw [rightAdjointMate_comp_evaluation, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, rightAdjointMate_comp_evaluation]

private noncomputable def rightDualIsoOfIso {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {X Y : C} (e : X ≅ Y) : Xᘁ ≅ Yᘁ where
  hom := e.invᘁ
  inv := e.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

private lemma end_of_sum {C : Type*} [Category* C] [Preadditive C] {α : Type*} {X : C}
    (s : Finset α) (f : α → (X ⟶ X)) :
    End.of (∑ a ∈ s, f a) = ∑ a ∈ s, End.of (f a) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma twist_hom_conj {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [TauCeti.BalancedCategory C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ TauCeti.BalancedCategory.twist.hom.app Y ≫ e.inv =
      TauCeti.BalancedCategory.twist.hom.app X := by
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality e.hom
  dsimp only [Functor.id_map, Functor.id_obj] at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ### Section 3: Finite-Dimensional Hom Spaces and Scalar Bridges in `SoEvenModCat` -/

namespace SoEvenModCat

instance instFiniteDimensionalHom {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (X Y : SoEvenModCat r k hr hk) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ X
  let fam : (v : soEvenAlcove r k) × Fin (n v) → SoEvenModCat r k hr hk :=
    fun p ↦ alcoveObjQ r k hr hk p.1
  let eFlat : X ≅ ⨁ fam := e ≪≫ alcoveSumQSigmaIso n
  let eLin : (X ⟶ Y) ≃ₗ[ℂ]
      ∀ p : (v : soEvenAlcove r k) × Fin (n v), fam p ⟶ Y :=
    { toFun := fun f p ↦ biproduct.ι fam p ≫ eFlat.inv ≫ f
      invFun := fun g ↦ eFlat.hom ≫ biproduct.desc g
      map_add' := fun f₁ f₂ ↦ by ext p; simp only [Pi.add_apply, Preadditive.comp_add]
      map_smul' := fun a f ↦ by
        ext p; simp only [Pi.smul_apply, RingHom.id_apply, Linear.comp_smul]
      left_inv := fun f ↦ by
        rw [← cancel_epi eFlat.inv, eFlat.inv_hom_id_assoc]
        apply biproduct.hom_ext'; intro p
        rw [biproduct.ι_desc]
      right_inv := fun g ↦ by
        ext p
        dsimp only
        rw [eFlat.inv_hom_id_assoc, biproduct.ι_desc] }
  exact Module.Finite.equiv eLin.symm

/-- Quantum dimension of `alcoveObjQ v` evaluated in `ℂ` equals `soEvenSMatrix r k unit v`. -/
lemma quantumDim_alcoveObjQ {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} (v : soEvenAlcove r k) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoEvenModCat r k hr hk))
        (End.of (TauCeti.quantumDim (alcoveObjQ r k hr hk v))) =
      soEvenSMatrix r k (soEvenUnit r k) v := by
  rw [quantumDim_obj, endAlgEquivOfSimple_unit_map, SoEvenTilting.quantumDim_hom,
    RibbonSoEvenMod.quantumDim_hom]
  exact alcoveFamily_rightDim hr hk v

/-- Categorical Hopf link of `alcoveObjQ u` and `alcoveObjQ v` evaluated in `ℂ` equals
`star (soEvenSMatrix r k u v)`. -/
lemma hopfLink_alcoveObjQ {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} (u v : soEvenAlcove r k) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoEvenModCat r k hr hk))
        (End.of (hopfLink (alcoveObjQ r k hr hk u) (alcoveObjQ r k hr hk v))) =
      star (soEvenSMatrix r k u v) := by
  rw [hopfLink_obj, endAlgEquivOfSimple_unit_map, SoEvenTilting.hopfLink_hom,
    RibbonSoEvenMod.hopfLink_hom]
  exact alcoveFamily_hopfLink hr hk u v

/-- Ribbon twist on `alcoveObjQ v` equals `soEvenTwist r k v • 𝟙 (alcoveObjQ v)`. -/
lemma twist_alcoveObjQ {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} (v : soEvenAlcove r k) :
    TauCeti.BalancedCategory.twist.hom.app (alcoveObjQ r k hr hk v) =
      soEvenTwist r k v • 𝟙 (alcoveObjQ r k hr hk v) := by
  rw [twist_hom_app_obj]
  have hT : TauCeti.BalancedCategory.twist.hom.app (SoEvenTilting.alcoveObj r k hr hk v) =
      soEvenTwist r k v • 𝟙 (SoEvenTilting.alcoveObj r k hr hk v) := by
    apply ObjectProperty.hom_ext
    rw [SoEvenTilting.twist_hom_app_hom]
    apply ObjectProperty.hom_ext
    rw [RibbonSoEvenMod.twist_hom_app_hom]
    exact alcoveFamily_twist hr hk v
  rw [hT, Functor.map_smul]
  exact congrArg (soEvenTwist r k v • ·) ((soEvenQuot r k hr hk).map_id _)

/-- Real quantum dimension of an alcove label `v ∈ P_+^k(so_{2r})`. -/
noncomputable def soEvenQdim (r k : ℕ) (v : soEvenAlcove r k) : ℝ :=
  (soEvenSMatrix r k (soEvenUnit r k) v).re

lemma soEvenQdim_pos {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    0 < soEvenQdim r k v := by
  obtain ⟨d, hd, hEq⟩ := soEvenSMatrix_unit_left_eq_real_pos hr v
  simpa only [soEvenQdim, hEq, Complex.ofReal_re] using hd

lemma soEvenQdim_cast {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    (soEvenQdim r k v : ℂ) = soEvenSMatrix r k (soEvenUnit r k) v := by
  obtain ⟨d, _, hEq⟩ := soEvenSMatrix_unit_left_eq_real_pos hr v
  rw [soEvenQdim, hEq, Complex.ofReal_re]

lemma soEvenQdim_ne_zero {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    (soEvenQdim r k v : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (soEvenQdim_pos hr v).ne'

lemma norm_soEvenTwist (r k : ℕ) (v : soEvenAlcove r k) :
    ‖soEvenTwist r k v‖ = 1 := by
  let num : ℝ := ∑ a : Fin r, (v.1 a : ℝ) * ((v.1 a : ℝ) + 4 * ((r : ℝ) - 1 - (a.1 : ℝ)))
  let den : ℝ := 4 * ((k : ℝ) + 2 * (r : ℝ) - 2)
  have harg : Real.pi * Complex.I *
      (∑ a : Fin r, (v.1 a : ℂ) * ((v.1 a : ℂ) + 4 * ((r : ℂ) - 1 - (a.1 : ℂ)))) /
        (4 * ((k : ℂ) + 2 * (r : ℂ) - 2)) =
      ((Real.pi * num / den : ℝ) : ℂ) * Complex.I := by
    have hnum : (∑ a : Fin r, (v.1 a : ℂ) * ((v.1 a : ℂ) + 4 * ((r : ℂ) - 1 - (a.1 : ℂ)))) =
        (num : ℂ) := by
      dsimp only [num]; push_cast; rfl
    have hden : (4 * ((k : ℂ) + 2 * (r : ℂ) - 2)) = (den : ℂ) := by
      dsimp only [den]; push_cast; ring
    rw [hnum, hden]
    push_cast
    ring
  rw [soEvenTwist_def, harg]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp]
lemma soEvenTwist_unit (r k : ℕ) : soEvenTwist r k (soEvenUnit r k) = 1 := by
  rw [soEvenTwist_def]
  have hzero : ∑ a : Fin r, ((soEvenUnit r k).1 a : ℂ) *
      (((soEvenUnit r k).1 a : ℂ) + 4 * ((r : ℂ) - 1 - (a.1 : ℂ))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    simp only [soEvenUnit_val, Pi.zero_apply, Int.cast_zero, zero_mul]
  rw [hzero, mul_zero, zero_div, Complex.exp_zero]

lemma soEvenTwist_ne_zero (r k : ℕ) (v : soEvenAlcove r k) : soEvenTwist r k v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_soEvenTwist]; norm_num)

/-- Duality involution on `soEvenAlcove r k` induced by categorical right duality in
`SoEvenModCat r k hr hk`. -/
noncomputable def soEvenDual (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    soEvenAlcove r k :=
  (alcoveSimpleEquiv r k hr hk).symm
    (TauCeti.SimpleClasses.classOf ((alcoveObjQ r k hr hk v)ᘁ))

lemma soEvenDual_iso {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} (v : soEvenAlcove r k) :
    Nonempty (alcoveObjQ r k hr hk (soEvenDual r k hr hk v) ≅ (alcoveObjQ r k hr hk v)ᘁ) := by
  have heq : TauCeti.SimpleClasses.classOf (alcoveObjQ r k hr hk (soEvenDual r k hr hk v)) =
      TauCeti.SimpleClasses.classOf ((alcoveObjQ r k hr hk v)ᘁ) := by
    rw [← alcoveSimpleEquiv_apply, soEvenDual, Equiv.apply_symm_apply]
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp heq

lemma alcoveSimpleEquiv_unit {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} :
    alcoveSimpleEquiv r k hr hk (soEvenUnit r k) =
      TauCeti.SimpleClasses.classOf (𝟙_ (SoEvenModCat r k hr hk)) := by
  rw [alcoveSimpleEquiv_apply]
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
    (alcoveObjQ_unit_iso r k hr hk)

@[simp]
lemma soEvenDual_unit {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} :
    soEvenDual r k hr hk (soEvenUnit r k) = soEvenUnit r k := by
  apply (alcoveSimpleEquiv r k hr hk).injective
  rw [soEvenDual, Equiv.apply_symm_apply, alcoveSimpleEquiv_unit]
  obtain ⟨eU⟩ := alcoveObjQ_unit_iso r k hr hk
  let e1 : (𝟙_ (SoEvenModCat r k hr hk))ᘁ ≅ 𝟙_ (SoEvenModCat r k hr hk) :=
    rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoEvenModCat r k hr hk))).exact exactPairingUnit
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
    ⟨rightDualIsoOfIso eU ≪≫ e1⟩

@[simp]
lemma soEvenDual_dual {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} (v : soEvenAlcove r k) :
    soEvenDual r k hr hk (soEvenDual r k hr hk v) = v := by
  apply (alcoveSimpleEquiv r k hr hk).injective
  rw [soEvenDual, Equiv.apply_symm_apply, alcoveSimpleEquiv_apply]
  obtain ⟨eD⟩ := soEvenDual_iso (hr := hr) (hk := hk) v
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
    ⟨rightDualIsoOfIso eD ≪≫ (TauCeti.pivotalIsoApp (alcoveObjQ r k hr hk v)).symm⟩

/-! ### Section 4: Central Action Eigenvalue Equation and Modular Verlinde Fusion Ring -/

private lemma centralAct_alcoveObjQ_scalar {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (x : soEvenAlcove r k) (X : SoEvenModCat r k hr hk) :
    alcoveQScalar (hr := hr) (hk := hk) x (centralAct (alcoveObjQ r k hr hk x) X) *
      (soEvenQdim r k x : ℂ) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoEvenModCat r k hr hk))
        (End.of (hopfLink (alcoveObjQ r k hr hk x) X)) := by
  let c := alcoveQScalar (hr := hr) (hk := hk) x (centralAct (alcoveObjQ r k hr hk x) X)
  have hspec : centralAct (alcoveObjQ r k hr hk x) X = c • 𝟙 (alcoveObjQ r k hr hk x) :=
    alcoveQScalar_spec x _
  have htr : hopfLink (alcoveObjQ r k hr hk x) X =
      c • TauCeti.quantumDim (alcoveObjQ r k hr hk x) := by
    rw [← trace_centralAct, hspec, TauCeti.trace_smul, TauCeti.trace_id]
  rw [htr, End.of_smul, map_smul, smul_eq_mul, quantumDim_alcoveObjQ, soEvenQdim_cast hr x]

private lemma centralAct_alcoveObjQ_alcove {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (x a : soEvenAlcove r k) :
    alcoveQScalar (hr := hr) (hk := hk) x
        (centralAct (alcoveObjQ r k hr hk x) (alcoveObjQ r k hr hk a)) =
      star (soEvenSMatrix r k a x) / (soEvenQdim r k x : ℂ) := by
  have h := centralAct_alcoveObjQ_scalar (hr := hr) (hk := hk) x (alcoveObjQ r k hr hk a)
  rw [hopfLink_alcoveObjQ, soEvenSMatrix_symm r k x a] at h
  exact eq_div_of_mul_eq (soEvenQdim_ne_zero hr x) h

private lemma sMatrix_character_eq {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (a b x : soEvenAlcove r k) :
    star (soEvenSMatrix r k a x) * star (soEvenSMatrix r k b x) / (soEvenQdim r k x : ℂ) =
      ∑ l : soEvenAlcove r k,
        (TauCeti.simpleMultiplicities
          (alcoveObjQ r k hr hk a ⊗ alcoveObjQ r k hr hk b)
          (alcoveSimpleEquiv r k hr hk l) : ℂ) *
          star (soEvenSMatrix r k l x) := by
  let e := alcoveSimpleEquiv r k hr hk
  let M : soEvenAlcove r k → SoEvenModCat r k hr hk := alcoveObjQ r k hr hk
  let χ (X : SoEvenModCat r k hr hk) : ℂ :=
    alcoveQScalar (hr := hr) (hk := hk) x (centralAct (M x) X)
  have hχ_mul : χ (M a ⊗ M b) = χ (M a) * χ (M b) := by
    apply alcoveObjQ_smul_id_inj (hr := hr) (hk := hk) x
    have hspec : centralAct (M x) (M a ⊗ M b) = χ (M a ⊗ M b) • 𝟙 (M x) :=
      alcoveQScalar_spec x _
    rw [← hspec, centralAct_tensor, alcoveQScalar_spec x (centralAct (M x) (M a)),
      alcoveQScalar_spec x (centralAct (M x) (M b)), Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul]
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (M a ⊗ M b)
  let _ := hι; let _ := hf; let _ := hbf
  have hχ_sum : χ (M a ⊗ M b) = ∑ i : ι, χ (f i) := by
    apply alcoveObjQ_smul_id_inj (hr := hr) (hk := hk) x
    rw [← alcoveQScalar_spec x (centralAct (M x) (M a ⊗ M b)),
      centralAct_congr (M x) d, centralAct_biproduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact alcoveQScalar_spec x (centralAct (M x) (f i))
  have hχ_f (i : ι) : χ (f i) = χ (M (e.symm (TauCeti.SimpleClasses.classOf (f i)))) := by
    let l := e.symm (TauCeti.SimpleClasses.classOf (f i))
    have hcl : TauCeti.SimpleClasses.classOf (f i) = TauCeti.SimpleClasses.classOf (M l) := by
      rw [← alcoveSimpleEquiv_apply]; exact (e.apply_symm_apply _).symm
    obtain ⟨φ⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hcl
    dsimp only [χ]; rw [centralAct_congr (M x) φ]
  have hχ_eq : χ (M a) * χ (M b) =
      ∑ l : soEvenAlcove r k,
        (TauCeti.simpleMultiplicities (M a ⊗ M b) (e l) : ℂ) * χ (M l) := by
    rw [← hχ_mul, hχ_sum]
    simp_rw [hχ_f]
    classical
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (soEvenAlcove r k)))
      (g := fun i ↦ e.symm (TauCeti.SimpleClasses.classOf (f i))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard :
        (Finset.univ.filter (fun i ↦ e.symm (TauCeti.SimpleClasses.classOf (f i)) = l)).card =
          TauCeti.simpleMultiplicities (M a ⊗ M b) (e l) := by
      rw [TauCeti.simpleMultiplicities_apply_eq_card f d (e l), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1; ext i; simp [Equiv.symm_apply_eq]
    exact_mod_cast hcard
  have hqx : (soEvenQdim r k x : ℂ) ≠ 0 := soEvenQdim_ne_zero hr x
  have hmul := congrArg (· * (soEvenQdim r k x : ℂ)) hχ_eq
  dsimp only [χ, M, e] at hmul
  simp only [centralAct_alcoveObjQ_alcove, Finset.sum_mul] at hmul
  calc star (soEvenSMatrix r k a x) * star (soEvenSMatrix r k b x) / (soEvenQdim r k x : ℂ)
      = star (soEvenSMatrix r k a x) / (soEvenQdim r k x : ℂ) *
        (star (soEvenSMatrix r k b x) / (soEvenQdim r k x : ℂ)) * (soEvenQdim r k x : ℂ) := by
        field_simp [hqx]
    _ = ∑ l : soEvenAlcove r k,
        (TauCeti.simpleMultiplicities
          (alcoveObjQ r k hr hk a ⊗ alcoveObjQ r k hr hk b)
          (alcoveSimpleEquiv r k hr hk l) : ℂ) *
          (star (soEvenSMatrix r k l x) / (soEvenQdim r k x : ℂ)) * (soEvenQdim r k x : ℂ) := hmul
    _ = _ := Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ hqx]

/-- The modular Verlinde fusion ring realized by `SoEvenModCat r k hr hk`. -/
noncomputable def soEvenModularFusionRing (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    ModularFusionRing (soEvenAlcove r k) where
  unit := soEvenUnit r k
  dual := soEvenDual r k hr hk
  fusion i j l :=
    TauCeti.simpleMultiplicities
      (alcoveObjQ r k hr hk i ⊗ alcoveObjQ r k hr hk j)
      (alcoveSimpleEquiv r k hr hk l)
  qdim := soEvenQdim r k
  twist := soEvenTwist r k
  sMatrix i j := star (soEvenSMatrix r k i j)
  dual_unit := soEvenDual_unit (hr := hr) (hk := hk)
  dual_dual := soEvenDual_dual (hr := hr) (hk := hk)
  fusion_comm i j l := by
    exact congrArg (fun m ↦ m (alcoveSimpleEquiv r k hr hk l))
      (TauCeti.simpleMultiplicities_eq_of_iso
        (β_ (alcoveObjQ r k hr hk i) (alcoveObjQ r k hr hk j)))
  fusion_unit_left i j := by
    classical
    obtain ⟨eU⟩ := alcoveObjQ_unit_iso r k hr hk
    let eIso : alcoveObjQ r k hr hk (soEvenUnit r k) ⊗ alcoveObjQ r k hr hk i ≅
        alcoveObjQ r k hr hk i :=
      tensorIso eU (Iso.refl _) ≪≫ λ_ (alcoveObjQ r k hr hk i)
    have hmul := congrArg (fun m ↦ m (alcoveSimpleEquiv r k hr hk j))
      (TauCeti.simpleMultiplicities_eq_of_iso eIso)
    rw [hmul, TauCeti.simpleMultiplicities_simple (alcoveObjQ r k hr hk i)]
    change (Finsupp.single (alcoveSimpleEquiv r k hr hk i) 1) (alcoveSimpleEquiv r k hr hk j) = _
    rw [Finsupp.single_apply]
    simp only [(alcoveSimpleEquiv r k hr hk).injective.eq_iff]
  fusion_dual i j := by
    have hsymm : TauCeti.simpleMultiplicities
        (alcoveObjQ r k hr hk i ⊗ alcoveObjQ r k hr hk j)
        (alcoveSimpleEquiv r k hr hk (soEvenUnit r k)) =
      TauCeti.simpleMultiplicities
        (alcoveObjQ r k hr hk j ⊗ alcoveObjQ r k hr hk i)
        (TauCeti.SimpleClasses.classOf (𝟙_ (SoEvenModCat r k hr hk))) := by
      rw [alcoveSimpleEquiv_unit]
      exact congrArg (fun m ↦ m (TauCeti.SimpleClasses.classOf (𝟙_ (SoEvenModCat r k hr hk))))
        (TauCeti.simpleMultiplicities_eq_of_iso
          (β_ (alcoveObjQ r k hr hk i) (alcoveObjQ r k hr hk j)))
    rw [hsymm, ← TauCeti.finrank_homTo_simple_eq_simpleMultiplicities ℂ
      (alcoveObjQ r k hr hk j ⊗ alcoveObjQ r k hr hk i) (𝟙_ (SoEvenModCat r k hr hk))]
    rw [(TauCeti.tensorRightHomLinearEquiv ℂ (alcoveObjQ r k hr hk j) (alcoveObjQ r k hr hk i)
          ((alcoveObjQ r k hr hk i)ᘁ) (𝟙_ (SoEvenModCat r k hr hk))).finrank_eq,
      (Linear.homCongr ℂ (Iso.refl (alcoveObjQ r k hr hk j))
        (λ_ ((alcoveObjQ r k hr hk i)ᘁ))).finrank_eq,
      CategoryTheory.finrank_hom_simple_simple ℂ]
    have hiff : Nonempty (alcoveObjQ r k hr hk j ≅ (alcoveObjQ r k hr hk i)ᘁ) ↔
        j = soEvenDual r k hr hk i := by
      rw [← TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso, ← alcoveSimpleEquiv_apply,
        soEvenDual, Equiv.eq_symm_apply]
    by_cases h : j = soEvenDual r k hr hk i
    · have h' := hiff.mpr h
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h' := mt hiff.mp h
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
  qdim_pos := soEvenQdim_pos hr
  qdim_unit := by
    have h1 : soEvenSMatrix r k (soEvenUnit r k) (soEvenUnit r k) = 1 := by
      rw [soEvenSMatrix_def, div_self (soEvenSMatrixKP_unit_unit_ne_zero hr)]
    simp only [soEvenQdim, h1, Complex.one_re]
  qdim_dual i := by
    obtain ⟨φ⟩ := soEvenDual_iso (hr := hr) (hk := hk) i
    have hC : (soEvenQdim r k (soEvenDual r k hr hk i) : ℂ) = (soEvenQdim r k i : ℂ) := by
      rw [soEvenQdim_cast hr, soEvenQdim_cast hr,
        ← quantumDim_alcoveObjQ (hr := hr) (hk := hk) (soEvenDual r k hr hk i),
        ← quantumDim_alcoveObjQ (hr := hr) (hk := hk) i,
        TauCeti.quantumDim_congr φ, TauCeti.quantumDim_rightDual]
    exact Complex.ofReal_injective hC
  twist_unit := soEvenTwist_unit r k
  twist_dual i := by
    obtain ⟨φ⟩ := soEvenDual_iso (hr := hr) (hk := hk) i
    have htw : TauCeti.BalancedCategory.twist.hom.app
        (alcoveObjQ r k hr hk (soEvenDual r k hr hk i)) =
        soEvenTwist r k i • 𝟙 (alcoveObjQ r k hr hk (soEvenDual r k hr hk i)) := by
      rw [← twist_hom_conj φ, TauCeti.RibbonCategory.twist_rightDual,
        twist_alcoveObjQ (hr := hr) (hk := hk) i, rightAdjointMate_smul]
      change φ.hom ≫ (soEvenTwist r k i • (𝟙 (alcoveObjQ r k hr hk i))ᘁ) ≫ φ.inv = _
      rw [rightAdjointMate_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, φ.hom_inv_id]
    rw [twist_alcoveObjQ (hr := hr) (hk := hk)] at htw
    exact alcoveObjQ_smul_id_inj (hr := hr) (hk := hk) (soEvenDual r k hr hk i) htw
  norm_twist := norm_soEvenTwist r k
  sMatrix_symm i j := congrArg star (soEvenSMatrix_symm r k i j)
  sMatrix_unit_left i := by
    rw [← soEvenQdim_cast hr i, Complex.star_def, Complex.conj_ofReal]
  sMatrix_orthog i j := by
    have hsum : ∑ l : soEvenAlcove r k,
        star (soEvenSMatrix r k i l) * star (star (soEvenSMatrix r k j l)) =
        ∑ l : soEvenAlcove r k,
          star (soEvenSMatrix r k i l) * soEvenSMatrix r k j l := by
      refine Finset.sum_congr rfl fun l _ ↦ by rw [star_star]
    rw [hsum, soEvenSMatrix_orthog hr i j]
    split_ifs with h
    · push_cast
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← soEvenQdim_cast hr u, Complex.star_def, Complex.conj_ofReal, sq]
    · rfl
  balancing i j := by
    let e := alcoveSimpleEquiv r k hr hk
    let M : soEvenAlcove r k → SoEvenModCat r k hr hk := alcoveObjQ r k hr hk
    have htw_mul : (TauCeti.BalancedCategory.twist.hom.app (M i) ⊗ₘ
          TauCeti.BalancedCategory.twist.hom.app (M j)) =
        (soEvenTwist r k i * soEvenTwist r k j) • 𝟙 (M i ⊗ M j) := by
      rw [twist_alcoveObjQ (hr := hr) (hk := hk) i, twist_alcoveObjQ (hr := hr) (hk := hk) j,
        tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul, Linear.smul_comp, smul_smul]
      dsimp only [Functor.id_obj]
      rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, mul_comm]
    have hbraid : (β_ (M i) (M j)).hom ≫ (β_ (M j) (M i)).hom =
        ((soEvenTwist r k i)⁻¹ * (soEvenTwist r k j)⁻¹) •
          TauCeti.BalancedCategory.twist.hom.app (M i ⊗ M j) := by
      have ht := TauCeti.BalancedCategory.twist_tensor (M i) (M j)
      dsimp only [Functor.id_obj] at ht
      rw [htw_mul, Linear.smul_comp, Category.id_comp] at ht
      have hne_i := soEvenTwist_ne_zero r k i
      have hne_j := soEvenTwist_ne_zero r k j
      have hmul := congrArg (((soEvenTwist r k i)⁻¹ * (soEvenTwist r k j)⁻¹) • ·) ht
      rw [smul_smul, show ((soEvenTwist r k i)⁻¹ * (soEvenTwist r k j)⁻¹) *
            (soEvenTwist r k i * soEvenTwist r k j) = 1 from by field_simp [hne_i, hne_j],
        one_smul] at hmul
      exact hmul.symm
    have hhopf : hopfLink (M i) (M j) =
        ((soEvenTwist r k i)⁻¹ * (soEvenTwist r k j)⁻¹) •
          TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (M i ⊗ M j)) := by
      rw [hopfLink_def, hbraid, TauCeti.trace_smul]
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (M i ⊗ M j)
    let _ := hι; let _ := hf; let _ := hbf
    have htr_d : TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (M i ⊗ M j)) =
        ∑ a : ι, TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)) := by
      have hcd : TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (M i ⊗ M j)) =
          TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (⨁ f)) := by
        rw [← twist_hom_conj d]; exact TauCeti.trace_conj d.symm _
      rw [hcd, TauCeti.trace_biproduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hna := TauCeti.BalancedCategory.twist.hom.naturality (biproduct.ι f a)
      dsimp only [Functor.id_map, Functor.id_obj] at hna
      rw [← Category.assoc, hna, Category.assoc, biproduct.ι_π_self, Category.comp_id]
    have htr_f (a : ι) :
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoEvenModCat r k hr hk))
            (End.of (TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)))) =
          soEvenTwist r k (e.symm (TauCeti.SimpleClasses.classOf (f a))) *
            (soEvenQdim r k (e.symm (TauCeti.SimpleClasses.classOf (f a))) : ℂ) := by
      let l := e.symm (TauCeti.SimpleClasses.classOf (f a))
      have hcl : TauCeti.SimpleClasses.classOf (M l) = TauCeti.SimpleClasses.classOf (f a) := by
        rw [← alcoveSimpleEquiv_apply]; exact e.apply_symm_apply _
      obtain ⟨φ⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hcl
      have htr : TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)) =
          soEvenTwist r k l • TauCeti.quantumDim (M l) := by
        rw [← TauCeti.trace_conj φ.symm, Iso.symm_inv, Iso.symm_hom, twist_hom_conj φ,
          twist_alcoveObjQ (hr := hr) (hk := hk) l, TauCeti.trace_smul, TauCeti.trace_id]
      rw [htr, End.of_smul, map_smul, smul_eq_mul, quantumDim_alcoveObjQ, soEvenQdim_cast hr l]
    rw [← hopfLink_alcoveObjQ (hr := hr) (hk := hk) i j, hhopf, End.of_smul, map_smul,
      smul_eq_mul, htr_d, end_of_sum, map_sum]
    congr 1
    simp_rw [htr_f]
    classical
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (soEvenAlcove r k)))
      (g := fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 2
    have hcard :
        (Finset.univ.filter (fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a)) = l)).card =
          TauCeti.simpleMultiplicities (M i ⊗ M j) (e l) := by
      rw [TauCeti.simpleMultiplicities_apply_eq_card f d (e l), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1; ext a; simp [Equiv.symm_apply_eq]
    exact_mod_cast hcard
  verlinde a b c := by
    let D : ℝ := ∑ m : soEvenAlcove r k, soEvenQdim r k m ^ 2
    have hD_pos : 0 < D :=
      Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (soEvenQdim_pos hr m))
        ⟨soEvenUnit r k, Finset.mem_univ _⟩
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hsum_orth (l : soEvenAlcove r k) :
        ∑ x : soEvenAlcove r k,
          star (soEvenSMatrix r k l x) * star (star (soEvenSMatrix r k c x)) =
          if l = c then (D : ℂ) else 0 := by
      have h1 : ∑ x : soEvenAlcove r k,
          star (soEvenSMatrix r k l x) * star (star (soEvenSMatrix r k c x)) =
          ∑ x : soEvenAlcove r k,
            star (soEvenSMatrix r k l x) * soEvenSMatrix r k c x :=
        Finset.sum_congr rfl fun x _ ↦ by rw [star_star]
      rw [h1, soEvenSMatrix_orthog hr l c]
      split_ifs with h
      · dsimp only [D]; push_cast
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← soEvenQdim_cast hr u, Complex.star_def, Complex.conj_ofReal, sq]
      · rfl
    have hsum : ∑ x : soEvenAlcove r k,
        star (soEvenSMatrix r k a x) * star (soEvenSMatrix r k b x) *
          star (star (soEvenSMatrix r k c x)) / (soEvenQdim r k x : ℂ) =
        (TauCeti.simpleMultiplicities
          (alcoveObjQ r k hr hk a ⊗ alcoveObjQ r k hr hk b)
          (alcoveSimpleEquiv r k hr hk c) : ℂ) * (D : ℂ) := by
      have hrewrite : ∑ x : soEvenAlcove r k,
          star (soEvenSMatrix r k a x) * star (soEvenSMatrix r k b x) *
            star (star (soEvenSMatrix r k c x)) / (soEvenQdim r k x : ℂ) =
          ∑ x : soEvenAlcove r k,
            (∑ l : soEvenAlcove r k,
              (TauCeti.simpleMultiplicities
                (alcoveObjQ r k hr hk a ⊗ alcoveObjQ r k hr hk b)
                (alcoveSimpleEquiv r k hr hk l) : ℂ) *
                star (soEvenSMatrix r k l x)) *
              star (star (soEvenSMatrix r k c x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← sMatrix_character_eq (hr := hr) (hk := hk) a b x]
        ring
      rw [hrewrite]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hstep : ∀ l : soEvenAlcove r k,
          ∑ x : soEvenAlcove r k,
            (TauCeti.simpleMultiplicities
              (alcoveObjQ r k hr hk a ⊗ alcoveObjQ r k hr hk b)
              (alcoveSimpleEquiv r k hr hk l) : ℂ) *
              (star (soEvenSMatrix r k l x) * star (star (soEvenSMatrix r k c x))) =
            if l = c then
              (TauCeti.simpleMultiplicities
                (alcoveObjQ r k hr hk a ⊗ alcoveObjQ r k hr hk b)
                (alcoveSimpleEquiv r k hr hk c) : ℂ) * (D : ℂ)
            else 0 := fun l ↦ by
        rw [← Finset.mul_sum, hsum_orth l]
        split_ifs with h
        · subst h; rfl
        · simp only [mul_zero]
      rw [Finset.sum_congr rfl fun l _ ↦ hstep l, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum, mul_comm _ (D : ℂ), ← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul]

@[simp]
lemma soEvenModularFusionRing_unit (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (soEvenModularFusionRing r k hr hk).unit = soEvenUnit r k := rfl

@[simp]
lemma soEvenModularFusionRing_dual (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (soEvenModularFusionRing r k hr hk).dual = soEvenDual r k hr hk := rfl

@[simp]
lemma soEvenModularFusionRing_qdim (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (soEvenModularFusionRing r k hr hk).qdim = soEvenQdim r k := rfl

@[simp]
lemma soEvenModularFusionRing_twist (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (soEvenModularFusionRing r k hr hk).twist = soEvenTwist r k := rfl

@[simp]
lemma soEvenModularFusionRing_sMatrix (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k)
    (i j : soEvenAlcove r k) :
    (soEvenModularFusionRing r k hr hk).sMatrix i j = star (soEvenSMatrix r k i j) := rfl

/-- `soEvenModularFusionRing r k hr hk` matches the Kac--Peterson twists and conjugated normalized
$S$-matrix along `Equiv.refl _`. -/
theorem soEvenModularFusionRing_isKacPeterson (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    IsSoEvenKacPetersonRing r k hr (Equiv.refl _) (soEvenModularFusionRing r k hr hk) where
  unit_eq := rfl
  twist_eq _ := rfl
  sMatrix_eq _ _ := rfl

/-- `SoEvenModCat r k hr hk` realizes `soEvenModularFusionRing r k hr hk` along
`alcoveSimpleEquiv r k hr hk`. -/
theorem soEvenModularFusionRing_realization (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    IsModularRealization (soEvenModularFusionRing r k hr hk)
      (SoEvenModCat r k hr hk) (alcoveSimpleEquiv r k hr hk) where
  map_unit := alcoveSimpleEquiv_unit (hr := hr) (hk := hk)
  map_fusion i j l := by
    let e := alcoveSimpleEquiv r k hr hk
    have hi : (e i).repr ≅ alcoveObjQ r k hr hk i :=
      TauCeti.SimpleClasses.classOfReprIso (alcoveObjQ r k hr hk i)
    have hj : (e j).repr ≅ alcoveObjQ r k hr hk j :=
      TauCeti.SimpleClasses.classOfReprIso (alcoveObjQ r k hr hk j)
    exact congrArg (fun m ↦ m (e l)) (TauCeti.simpleMultiplicities_eq_of_iso (tensorIso hi hj))
  map_qdim i := by
    have hi : ((alcoveSimpleEquiv r k hr hk) i).repr ≅ alcoveObjQ r k hr hk i :=
      TauCeti.SimpleClasses.classOfReprIso (alcoveObjQ r k hr hk i)
    rw [TauCeti.quantumDim_congr hi, quantumDim_alcoveObjQ (hr := hr) (hk := hk) i,
      ← soEvenQdim_cast hr i]
    rfl
  map_twist i := by
    have hi : ((alcoveSimpleEquiv r k hr hk) i).repr ≅ alcoveObjQ r k hr hk i :=
      TauCeti.SimpleClasses.classOfReprIso (alcoveObjQ r k hr hk i)
    have hnat := TauCeti.BalancedCategory.twist.hom.naturality hi.hom
    dsimp only [Functor.id_map, Functor.id_obj] at hnat
    rw [twist_alcoveObjQ (hr := hr) (hk := hk) i, Linear.comp_smul, Category.comp_id] at hnat
    have h := congrArg (· ≫ hi.inv) hnat.symm
    rw [Category.assoc, hi.hom_inv_id, Category.comp_id, Linear.smul_comp, hi.hom_inv_id] at h
    exact h
  map_sMatrix i j := by
    have hi : ((alcoveSimpleEquiv r k hr hk) i).repr ≅ alcoveObjQ r k hr hk i :=
      TauCeti.SimpleClasses.classOfReprIso (alcoveObjQ r k hr hk i)
    have hj : ((alcoveSimpleEquiv r k hr hk) j).repr ≅ alcoveObjQ r k hr hk j :=
      TauCeti.SimpleClasses.classOfReprIso (alcoveObjQ r k hr hk j)
    rw [hopfLink_eq_of_iso hi hj, hopfLink_alcoveObjQ (hr := hr) (hk := hk) i j]
    rfl

end SoEvenModCat

/-- Complete proof under standard Lean axioms of **Affine $\mathfrak{so}_{2r}$ WZW Modularity**:
for every rank $r \ge 4$ and positive integer level $k \ge 1$, the semisimplified tilting
quotient category `SoEvenModCat r k hr hk` realizes a modular Verlinde fusion ring on
`soEvenAlcove r k` matching the Kac--Peterson twists and conjugated normalized $S$-matrix. -/
theorem affine_soEven_wzw_modularity_proof (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    ∃ M : ModularFusionRing (soEvenAlcove r k),
      IsSoEvenKacPetersonRing r k hr (Equiv.refl _) M ∧ ExistsModularRealization M :=
  ⟨SoEvenModCat.soEvenModularFusionRing r k hr hk,
   SoEvenModCat.soEvenModularFusionRing_isKacPeterson r k hr hk,
   ⟨SoEvenModCat r k hr hk, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨SoEvenModCat.alcoveSimpleEquiv r k hr hk,
     SoEvenModCat.soEvenModularFusionRing_realization r k hr hk⟩⟩⟩

end CategoryTheory
