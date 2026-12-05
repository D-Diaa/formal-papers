module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Basic
public import PaperLib.CategoryTheory.Monoidal.Hopf.DoiHopf
public import PaperLib.CategoryTheory.Monoidal.Hopf.AdjointAction
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import PaperLib.CategoryTheory.Monoidal.Hopf.SmashDoiHopf
import PaperLib.CategoryTheory.Monoidal.Hopf.DualHopf
import PaperLib.CategoryTheory.Monoidal.Hopf.ModuleAlgebra
import PaperLib.CategoryTheory.Monoidal.Hopf.Comodule
import PaperLib.CategoryTheory.Monoidal.Convolution
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Free Monoidal Tensor Signatures and Doi--Hopf Action--Coaction Duality Bridge

This module bridges the free monoidal category on a tensor signature
(`TauCeti.TensorSignature.FreeMonoidal`) with braided and symmetric Hopf action--coaction duality
(`PaperLib.CategoryTheory.Monoidal.Hopf.DoiHopf`), establishing:

1. **String-diagram action/coaction transpose coherence**: braided naturality of
   `dualCoactionOfAction` and `dualActionOfCoaction`, colinearity characterization of left
   `H`-module morphisms (`isModHom_iff_isRightComodHom_dualRightComodObj`), trivial-action
   dualization (`dualCoactionOfAction_trivial_action`), and the bidirectional involution and
   evaluation-transpose characterization `dualCoactionEquiv_involution_simp`.
2. **Monoidal compatibility and categorical equivalence**: braided monoidal structure on
   `RightComod C B`, strict tensor and unit compatibility of `dualRightComodObj`
   (`dualRightComodObj_monoidalCompat`, `dualRightComodObj_tensorUnit`,
   `dualCoactionOfAction_tensorObj`), the strong monoidal functor `dualRightComodFunctor`, and the
   monoidal equivalence `modEquivDualRightComod : Mod C H ≌ RightComod C H'`.
3. **Free monoidal Doi--Hopf signature and universal interpretation**: the four-coupon signature
   `doiHopfActionSignature`, its canonical strong monoidal lift `doiHopfActionLift`, the formal
   coaction--evaluation diagram `formalCoactionEvalHom`, string-diagram transpose coherence
   `stringDiagram_coactionEval_coherence`, uniqueness of strong monoidal interpretations
   `freeMonoidal_doiHopf_universalInterpretation`, and general `TensorSignature` lift commutation
   with `dualRightComodFunctor`.
4. **Single-generator signature and `ℤ[S₃]` witness**: `singleGeneratorSignature` and
   `singleGeneratorLift`, together with a concrete non-degenerate Doi--Hopf coaction witness in
   `ModuleCat ℤ` via the adjoint action of `ℤ[S₃]`.

All results are proved under standard Lean axioms.
-/

public section

universe v u v₁ u₁

namespace PaperLib.CategoryTheory.AInfTensorDoiInterop

open _root_.CategoryTheory MonoidalCategory MonObj ComonObj HopfObj BraidedCategory ExactPairing
  HasRightDual TauCeti TauCeti.TensorSignature
open scoped ModObj MonoidalLeftAction _root_.CategoryTheory.ComonObj _root_.CategoryTheory.BimonObj

/-! ### 1. String-Diagram Action/Coaction Transpose Coherence -/

section TransposeCoherence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

section BraidedTranspose

variable [BraidedCategory C]

/-- Braided naturality of `dualCoactionOfAction`: any morphism intertwining left `H`-actions
intertwines their dual right `H'`-coactions. -/
@[reassoc]
theorem dualCoactionOfAction_naturality (H H' : C) [ExactPairing H H']
    {A B : C} (φ : H ⊗ A ⟶ A) (ψ : H ⊗ B ⟶ B) (f : A ⟶ B)
    (h : (H ◁ f) ≫ ψ = φ ≫ f) :
    dualCoactionOfAction H H' A φ ≫ (f ▷ H') = f ≫ dualCoactionOfAction H H' B ψ := by
  rw [dualCoactionOfAction_def, dualCoactionOfAction_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← h, comp_whiskerRight,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- Braided naturality of `dualActionOfCoaction`: any morphism intertwining right `H'`-coactions
intertwines their dual left `H`-actions. -/
@[reassoc]
theorem dualActionOfCoaction_naturality (H H' : C) [ExactPairing H H']
    {A B : C} (c₁ : A ⟶ A ⊗ H') (c₂ : B ⟶ B ⊗ H') (f : A ⟶ B)
    (h : c₁ ≫ (f ▷ H') = f ≫ c₂) :
    (H ◁ f) ≫ dualActionOfCoaction H H' B c₂ = dualActionOfCoaction H H' A c₁ ≫ f := by
  rw [dualActionOfCoaction_def, dualActionOfCoaction_def]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, ← h,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

end BraidedTranspose

section SymmetricTranspose

variable [SymmetricCategory C]

/-- Evaluation-transpose characterization of `dualCoactionOfAction H H' A φ = c`. -/
theorem dualCoactionOfAction_eq_iff (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) (c : A ⟶ A ⊗ H') :
    dualCoactionOfAction H H' A φ = c ↔
      (c ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') = (β_ A H).hom ≫ φ ≫ (ρ_ A).inv := by
  refine ⟨fun h ↦ h ▸ dualCoactionOfAction_comp_evaluation H H' A φ, fun h ↦ ?_⟩
  apply exactPairing_tensorRight_ext (X := H); rw [dualCoactionOfAction_comp_evaluation, h]

/-- Evaluation-transpose characterization of `dualActionOfCoaction H H' A c = φ`. -/
theorem dualActionOfCoaction_eq_iff (H H' A : C) [ExactPairing H H']
    (c : A ⟶ A ⊗ H') (φ : H ⊗ A ⟶ A) :
    dualActionOfCoaction H H' A c = φ ↔
      (c ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') = (β_ A H).hom ≫ φ ≫ (ρ_ A).inv := by
  rw [← dualCoactionEquiv_symm_apply H H' A c, (dualCoactionEquiv H H' A).symm_apply_eq,
    dualCoactionEquiv_apply, eq_comm, dualCoactionOfAction_eq_iff]

/-- Pairing `dualActionOfCoaction H H' A c` with `β_ A H` and `(ρ_ A).inv` recovers evaluation of
`c` against `ε_ H H'`. -/
@[reassoc]
theorem dualActionOfCoaction_comp_evaluation (H H' A : C) [ExactPairing H H'] (c : A ⟶ A ⊗ H') :
    (β_ A H).hom ≫ dualActionOfCoaction H H' A c ≫ (ρ_ A).inv =
      (c ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') := by
  symm; exact (dualActionOfCoaction_eq_iff H H' A c (dualActionOfCoaction H H' A c)).mp rfl

/-- Coupled round-trip involution and evaluation-transpose characterization of
`dualCoactionEquiv H H' A`. -/
theorem dualCoactionEquiv_involution_simp (H H' A : C) [ExactPairing H H'] :
    (∀ φ : H ⊗ A ⟶ A, (dualCoactionEquiv H H' A).symm (dualCoactionEquiv H H' A φ) = φ) ∧
    (∀ c : A ⟶ A ⊗ H', dualCoactionEquiv H H' A ((dualCoactionEquiv H H' A).symm c) = c) ∧
    (∀ (φ : H ⊗ A ⟶ A) (c : A ⟶ A ⊗ H'),
      dualCoactionEquiv H H' A φ = c ↔
        (c ▷ H) ≫ (α_ A H' H).hom ≫ (A ◁ ε_ H H') = (β_ A H).hom ≫ φ ≫ (ρ_ A).inv) :=
  ⟨fun φ ↦ (dualCoactionEquiv H H' A).symm_apply_apply φ,
   fun c ↦ (dualCoactionEquiv H H' A).apply_symm_apply c,
   fun φ c ↦ by rw [dualCoactionEquiv_apply, dualCoactionOfAction_eq_iff]⟩

/-- A morphism between left `H`-modules is left `H`-linear if and only if it is right
`H'`-colinear with respect to `dualRightComodObj`. -/
theorem isModHom_iff_isRightComodHom_dualRightComodObj (H H' : C) [HopfObj H]
    [ExactPairing H H'] {A B : C} [ModObj H A] [ModObj H B] (f : A ⟶ B) :
    IsModHom H f ↔
      @IsRightComodHom C _ _ H' (dualHopfObj H H').toComonObj A B
        (dualRightComodObj H H' A) (dualRightComodObj H H' B) f :=
  _root_.CategoryTheory.isModHom_iff_isRightComodHom_dual H H' f

/-- Dualizing the trivial left `H`-action `(ε[H] ▷ A) ≫ (λ_ A).hom` produces the trivial right
`H'`-coaction `(ρ_ A).inv ≫ (A ◁ dualOne H H')`. -/
@[simp]
theorem dualCoactionOfAction_trivial_action (H H' A : C) [ComonObj H] [ExactPairing H H'] :
    dualCoactionOfAction H H' A ((ε[H] ▷ A) ≫ (λ_ A).hom) =
      (ρ_ A).inv ≫ (A ◁ dualOne H H') := by
  rw [dualCoactionOfAction_eq_iff, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp, dualOne_comp_evaluation]
  have htri : ((ρ_ A).inv ▷ H) ≫ (α_ A (𝟙_ C) H).hom ≫ (A ◁ ((λ_ H).hom ≫ ε[H])) = A ◁ ε[H] := by
    rw [whiskerLeft_comp]; monoidal
  rw [htri]; symm; simp only [Category.assoc]
  rw [← braiding_naturality_right_assoc, braiding_leftUnitor_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Dualizing the trivial right `H'`-coaction `(ρ_ A).inv ≫ (A ◁ dualOne H H')` recovers the
trivial left `H`-action `(ε[H] ▷ A) ≫ (λ_ A).hom`. -/
@[simp]
theorem dualActionOfCoaction_trivial_coaction (H H' A : C) [ComonObj H] [ExactPairing H H'] :
    dualActionOfCoaction H H' A ((ρ_ A).inv ≫ (A ◁ dualOne H H')) = (ε[H] ▷ A) ≫ (λ_ A).hom := by
  rw [← dualCoactionOfAction_trivial_action H H' A, dualActionOfCoaction_dualCoactionOfAction]

/-- Colinearity characterization of `ofDualRightComodObj`. -/
theorem isRightComodHom_iff_isModHom_ofDualRightComodObj (H H' : C) [HopfObj H]
    [ExactPairing H H'] {A B : C}
    [instA : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj A]
    [instB : @RightComodObj C _ _ H' (dualHopfObj H H').toComonObj B] (f : A ⟶ B) :
    @IsRightComodHom C _ _ H' (dualHopfObj H H').toComonObj A B instA instB f ↔
      @IsModHom C _ _ C _ _ H _ A B
        (ofDualRightComodObj H H' A) (ofDualRightComodObj H H' B) f := by
  let _ : ModObj H A := ofDualRightComodObj H H' A
  let _ : ModObj H B := ofDualRightComodObj H H' B
  rw [isModHom_iff_isRightComodHom_dualRightComodObj H H' f,
    dualRightComodObj_ofDualRightComodObj H H' A, dualRightComodObj_ofDualRightComodObj H H' B]

end SymmetricTranspose

end TransposeCoherence

/-! ### 2. Monoidal Compatibility of `dualRightComodObj` and Categorical Equivalence -/

section MonoidalRightComod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

lemma isRightComodHom_tensor_whiskerLeft (B : C) [BimonObj B] (X : C)
    [RightComodObj B X] {Y Z : C} [RightComodObj B Y] [RightComodObj B Z]
    (g : Y ⟶ Z) [IsRightComodHom B g] :
    @IsRightComodHom C _ _ B _ (X ⊗ Y) (X ⊗ Z)
      (RightComodObj.tensorObj B X Y) (RightComodObj.tensorObj B X Z) (X ◁ g) :=
  @IsRightComodHom.mk C _ _ B _ (X ⊗ Y) (X ⊗ Z)
      (RightComodObj.tensorObj B X Y) (RightComodObj.tensorObj B X Z) (X ◁ g) <| by
    simp only [RightComodObj.tensorObj_coaction, Category.assoc]
    have h₁ : (X ◁ g) ≫ (ρ[B, X] ⊗ₘ ρ[B, Z]) = ρ[B, X] ⊗ₘ (g ≫ ρ[B, Z]) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have h₂ : (ρ[B, X] ⊗ₘ (ρ[B, Y] ≫ (g ▷ B))) =
        (ρ[B, X] ⊗ₘ ρ[B, Y]) ≫ (𝟙 (X ⊗ B) ⊗ₘ (g ▷ B)) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    have hnat : (𝟙 (X ⊗ B) ⊗ₘ (g ▷ B)) ≫ tensorμ X B Z B =
        tensorμ X B Y B ≫ ((X ◁ g) ⊗ₘ 𝟙 (B ⊗ B)) := by
      rw [← id_tensorHom_id X B, ← tensorHom_id g B, tensorμ_natural, id_tensorHom_id,
        id_tensorHom, tensorHom_id]
    rw [← Category.assoc (X ◁ g), h₁, IsRightComodHom.coaction_hom, h₂, Category.assoc,
      reassoc_of% hnat, tensorHom_id, ← whisker_exchange]

lemma isRightComodHom_tensor_whiskerRight (B : C) [BimonObj B] {X Y : C}
    [RightComodObj B X] [RightComodObj B Y] (f : X ⟶ Y) [IsRightComodHom B f]
    (Z : C) [RightComodObj B Z] :
    @IsRightComodHom C _ _ B _ (X ⊗ Z) (Y ⊗ Z)
      (RightComodObj.tensorObj B X Z) (RightComodObj.tensorObj B Y Z) (f ▷ Z) :=
  @IsRightComodHom.mk C _ _ B _ (X ⊗ Z) (Y ⊗ Z)
      (RightComodObj.tensorObj B X Z) (RightComodObj.tensorObj B Y Z) (f ▷ Z) <| by
    simp only [RightComodObj.tensorObj_coaction, Category.assoc]
    have h₁ : (f ▷ Z) ≫ (ρ[B, Y] ⊗ₘ ρ[B, Z]) = (f ≫ ρ[B, Y]) ⊗ₘ ρ[B, Z] := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have h₂ : ((ρ[B, X] ≫ (f ▷ B)) ⊗ₘ ρ[B, Z]) =
        (ρ[B, X] ⊗ₘ ρ[B, Z]) ≫ ((f ▷ B) ⊗ₘ 𝟙 (Z ⊗ B)) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    have hnat : ((f ▷ B) ⊗ₘ 𝟙 (Z ⊗ B)) ≫ tensorμ Y B Z B =
        tensorμ X B Z B ≫ ((f ▷ Z) ▷ (B ⊗ B)) := by
      rw [← id_tensorHom_id Z B, ← tensorHom_id f B, tensorμ_natural, id_tensorHom_id,
        tensorHom_id, tensorHom_id]
    rw [← Category.assoc (f ▷ Z), h₁, IsRightComodHom.coaction_hom, h₂, Category.assoc,
      reassoc_of% hnat, ← whisker_exchange]

lemma isRightComodHom_tensor_hom (B : C) [BimonObj B] {X₁ Y₁ X₂ Y₂ : C}
    [RightComodObj B X₁] [RightComodObj B Y₁] [RightComodObj B X₂] [RightComodObj B Y₂]
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsRightComodHom B f] [IsRightComodHom B g] :
    @IsRightComodHom C _ _ B _ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)
      (RightComodObj.tensorObj B X₁ X₂) (RightComodObj.tensorObj B Y₁ Y₂) (f ⊗ₘ g) := by
  let _ := RightComodObj.tensorObj B X₁ X₂; let _ := RightComodObj.tensorObj B Y₁ Y₂
  let _ := RightComodObj.tensorObj B Y₁ X₂
  have _ : IsRightComodHom B (f ▷ X₂) := isRightComodHom_tensor_whiskerRight B f X₂
  have _ : IsRightComodHom B (Y₁ ◁ g) := isRightComodHom_tensor_whiskerLeft B Y₁ g
  rw [tensorHom_def]; infer_instance

lemma isRightComodHom_tensor_associator_hom (B : C) [BimonObj B] (X Y Z : C)
    [RightComodObj B X] [RightComodObj B Y] [RightComodObj B Z] :
    @IsRightComodHom C _ _ B _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      (let _ := RightComodObj.tensorObj B X Y; RightComodObj.tensorObj B (X ⊗ Y) Z)
      (let _ := RightComodObj.tensorObj B Y Z; RightComodObj.tensorObj B X (Y ⊗ Z))
      (α_ X Y Z).hom :=
  @IsRightComodHom.mk C _ _ B _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      (let _ := RightComodObj.tensorObj B X Y; RightComodObj.tensorObj B (X ⊗ Y) Z)
      (let _ := RightComodObj.tensorObj B Y Z; RightComodObj.tensorObj B X (Y ⊗ Z))
      (α_ X Y Z).hom <| by
    simp only [RightComodObj.tensorObj_coaction, Category.assoc]
    have hL₁ :
        (ρ[B, X] ⊗ₘ ((ρ[B, Y] ⊗ₘ ρ[B, Z]) ≫ tensorμ Y B Z B ≫ ((Y ⊗ Z) ◁ μ[B]))) =
          (ρ[B, X] ⊗ₘ (ρ[B, Y] ⊗ₘ ρ[B, Z])) ≫ (𝟙 (X ⊗ B) ⊗ₘ tensorμ Y B Z B) ≫
            (𝟙 (X ⊗ B) ⊗ₘ ((Y ⊗ Z) ◁ μ[B])) := by
      rw [← Category.comp_id ρ[B, X], tensorHom_comp_tensorHom, Category.comp_id,
        ← Category.comp_id (𝟙 (X ⊗ B)), tensorHom_comp_tensorHom]; simp only [Category.comp_id]
    have hR₁ :
        (((ρ[B, X] ⊗ₘ ρ[B, Y]) ≫ tensorμ X B Y B ≫ ((X ⊗ Y) ◁ μ[B])) ⊗ₘ ρ[B, Z]) =
          ((ρ[B, X] ⊗ₘ ρ[B, Y]) ⊗ₘ ρ[B, Z]) ≫ (tensorμ X B Y B ⊗ₘ 𝟙 (Z ⊗ B)) ≫
            (((X ⊗ Y) ◁ μ[B]) ⊗ₘ 𝟙 (Z ⊗ B)) := by
      rw [← Category.comp_id ρ[B, Z], tensorHom_comp_tensorHom, Category.comp_id,
        ← Category.comp_id (𝟙 (Z ⊗ B)), tensorHom_comp_tensorHom]; simp only [Category.comp_id]
    rw [hL₁, hR₁]; simp only [Category.assoc]; rw [← associator_naturality_assoc]; congr 1
    simp only [id_tensorHom, tensorHom_id]
    have hnatL : ((X ⊗ B) ◁ ((Y ⊗ Z) ◁ μ[B])) ≫ tensorμ X B (Y ⊗ Z) B =
        tensorμ X B (Y ⊗ Z) (B ⊗ B) ≫ ((X ⊗ (Y ⊗ Z)) ◁ (B ◁ μ[B])) := by
      rw [← id_tensorHom (X ⊗ B), ← id_tensorHom_id X B, ← id_tensorHom (Y ⊗ Z) μ[B],
        tensorμ_natural, id_tensorHom_id, id_tensorHom, id_tensorHom]
    have hnatR : (((X ⊗ Y) ◁ μ[B]) ▷ (Z ⊗ B)) ≫ tensorμ (X ⊗ Y) B Z B =
        tensorμ (X ⊗ Y) (B ⊗ B) Z B ≫ (((X ⊗ Y) ⊗ Z) ◁ (μ[B] ▷ B)) := by
      rw [← tensorHom_id _ (Z ⊗ B), ← id_tensorHom_id Z B, ← id_tensorHom (X ⊗ Y) μ[B],
        tensorμ_natural, id_tensorHom_id, tensorHom_id, id_tensorHom]
    rw [reassoc_of% hnatL, reassoc_of% hnatR, ← tensor_associativity_assoc X B Y B Z B,
      tensorHom_def' (α_ X Y Z).hom (α_ B B B).hom]; simp only [Category.assoc]
    rw [← whiskerLeft_comp, ← whisker_exchange (α_ X Y Z).hom (B ◁ μ[B] ≫ μ[B]),
      ← whiskerLeft_comp_assoc, ← MonObj.mul_assoc, whiskerLeft_comp_assoc]

lemma isRightComodHom_tensor_leftUnitor_hom (B : C) [BimonObj B] (X : C) [RightComodObj B X] :
    @IsRightComodHom C _ _ B _ (𝟙_ C ⊗ X) X
      (let _ := RightComodObj.trivial B (𝟙_ C); RightComodObj.tensorObj B (𝟙_ C) X) _
      (λ_ X).hom :=
  @IsRightComodHom.mk C _ _ B _ (𝟙_ C ⊗ X) X
      (let _ := RightComodObj.trivial B (𝟙_ C); RightComodObj.tensorObj B (𝟙_ C) X) _
      (λ_ X).hom <| by
    simp only [RightComodObj.tensorObj_coaction, RightComodObj.trivial_coaction, Category.assoc]
    have hsplit : (((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η[B])) ⊗ₘ ρ[B, X]) =
        (𝟙 (𝟙_ C) ⊗ₘ ρ[B, X]) ≫ ((ρ_ (𝟙_ C)).inv ▷ (X ⊗ B)) ≫
          ((𝟙_ C ◁ η[B]) ⊗ₘ 𝟙 (X ⊗ B)) := by
      rw [← tensorHom_id (ρ_ (𝟙_ C)).inv, tensorHom_comp_tensorHom, Category.id_comp,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hnat : ((𝟙_ C ◁ η[B]) ⊗ₘ 𝟙 (X ⊗ B)) ≫ tensorμ (𝟙_ C) B X B =
        tensorμ (𝟙_ C) (𝟙_ C) X B ≫ ((𝟙_ C ⊗ X) ◁ (η[B] ▷ B)) := by
      rw [← id_tensorHom_id X B, ← id_tensorHom (𝟙_ C) η[B], tensorμ_natural,
        id_tensorHom_id, tensorHom_id, id_tensorHom]
    have hcoh : ((ρ_ (𝟙_ C)).inv ▷ (X ⊗ B)) ≫ tensorμ (𝟙_ C) (𝟙_ C) X B ≫
        ((𝟙_ C ⊗ X) ◁ (λ_ B).hom) ≫ ((λ_ X).hom ▷ B) = (λ_ (X ⊗ B)).hom := by
      have hb : (β_ (𝟙_ C) X).hom = (λ_ X).hom ≫ (ρ_ X).inv := by
        rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      dsimp only [tensorμ]; rw [hb]; monoidal
    rw [hsplit, Category.assoc, Category.assoc, reassoc_of% hnat, ← whiskerLeft_comp_assoc,
      MonObj.one_mul, id_tensorHom, hcoh, leftUnitor_naturality]

lemma isRightComodHom_tensor_rightUnitor_hom (B : C) [BimonObj B] (X : C) [RightComodObj B X] :
    @IsRightComodHom C _ _ B _ (X ⊗ 𝟙_ C) X
      (let _ := RightComodObj.trivial B (𝟙_ C); RightComodObj.tensorObj B X (𝟙_ C)) _
      (ρ_ X).hom :=
  @IsRightComodHom.mk C _ _ B _ (X ⊗ 𝟙_ C) X
      (let _ := RightComodObj.trivial B (𝟙_ C); RightComodObj.tensorObj B X (𝟙_ C)) _
      (ρ_ X).hom <| by
    simp only [RightComodObj.tensorObj_coaction, RightComodObj.trivial_coaction, Category.assoc]
    have hsplit : (ρ[B, X] ⊗ₘ ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η[B]))) =
        (ρ[B, X] ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((X ⊗ B) ◁ (ρ_ (𝟙_ C)).inv) ≫
          (𝟙 (X ⊗ B) ⊗ₘ (𝟙_ C ◁ η[B])) := by
      rw [← id_tensorHom (X ⊗ B) (ρ_ (𝟙_ C)).inv, tensorHom_comp_tensorHom, Category.id_comp,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hnat : (𝟙 (X ⊗ B) ⊗ₘ (𝟙_ C ◁ η[B])) ≫ tensorμ X B (𝟙_ C) B =
        tensorμ X B (𝟙_ C) (𝟙_ C) ≫ ((X ⊗ 𝟙_ C) ◁ (B ◁ η[B])) := by
      rw [← id_tensorHom_id X B, ← id_tensorHom (𝟙_ C) η[B], tensorμ_natural]
      simp only [whiskerLeft_id, id_tensorHom]
    have hcoh : ((X ⊗ B) ◁ (ρ_ (𝟙_ C)).inv) ≫ tensorμ X B (𝟙_ C) (𝟙_ C) ≫
        ((X ⊗ 𝟙_ C) ◁ (ρ_ B).hom) ≫ ((ρ_ X).hom ▷ B) = (ρ_ (X ⊗ B)).hom := by
      have hb : (β_ B (𝟙_ C)).hom = (ρ_ B).hom ≫ (λ_ B).inv := by
        rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      dsimp only [tensorμ]; rw [hb]; monoidal
    rw [hsplit, Category.assoc, Category.assoc, reassoc_of% hnat, ← whiskerLeft_comp_assoc,
      MonObj.mul_one, tensorHom_id, hcoh, rightUnitor_naturality]

/-- The monoidal category structure data on `RightComod C B` for a bimonoid `B` in a braided
monoidal category `C`. -/
@[expose, instance_reducible]
def rightComodMonoidalCategoryStruct (B : C) [BimonObj B] :
    MonoidalCategoryStruct (RightComod C B) where
  tensorObj M N := let _ := RightComodObj.tensorObj B M.X N.X; ⟨M.X ⊗ N.X⟩
  whiskerLeft M N₁ N₂ g :=
    let _ := RightComodObj.tensorObj B M.X N₁.X; let _ := RightComodObj.tensorObj B M.X N₂.X
    let _ := isRightComodHom_tensor_whiskerLeft B M.X g.hom; ⟨M.X ◁ g.hom⟩
  whiskerRight {M₁ M₂} f N :=
    let _ := RightComodObj.tensorObj B M₁.X N.X; let _ := RightComodObj.tensorObj B M₂.X N.X
    let _ := isRightComodHom_tensor_whiskerRight B f.hom N.X; ⟨f.hom ▷ N.X⟩
  tensorHom {M₁ N₁ M₂ N₂} f g :=
    let _ := RightComodObj.tensorObj B M₁.X M₂.X; let _ := RightComodObj.tensorObj B N₁.X N₂.X
    let _ := isRightComodHom_tensor_hom B f.hom g.hom; ⟨f.hom ⊗ₘ g.hom⟩
  tensorUnit := let _ := RightComodObj.trivial B (𝟙_ C); ⟨𝟙_ C⟩
  associator M N P :=
    let _ := RightComodObj.tensorObj B M.X N.X
    let _ := RightComodObj.tensorObj B (M.X ⊗ N.X) P.X
    let _ := RightComodObj.tensorObj B N.X P.X; let _ := RightComodObj.tensorObj B M.X (N.X ⊗ P.X)
    let _ := isRightComodHom_tensor_associator_hom B M.X N.X P.X
    { hom := ⟨(α_ M.X N.X P.X).hom⟩, inv := ⟨(α_ M.X N.X P.X).inv⟩ }
  leftUnitor M :=
    let _ := RightComodObj.trivial B (𝟙_ C); let _ := RightComodObj.tensorObj B (𝟙_ C) M.X
    let _ := isRightComodHom_tensor_leftUnitor_hom B M.X
    { hom := ⟨(λ_ M.X).hom⟩, inv := ⟨(λ_ M.X).inv⟩ }
  rightUnitor M :=
    let _ := RightComodObj.trivial B (𝟙_ C); let _ := RightComodObj.tensorObj B M.X (𝟙_ C)
    let _ := isRightComodHom_tensor_rightUnitor_hom B M.X
    { hom := ⟨(ρ_ M.X).hom⟩, inv := ⟨(ρ_ M.X).inv⟩ }

scoped[PaperLib.CategoryTheory.AInfTensorDoiInterop]
  attribute [instance] rightComodMonoidalCategoryStruct

/-- Data exhibiting `RightComod.forget (C := C) B : RightComod C B ⥤ C` as a strict monoidal
inducing functor for a bimonoid `B`. -/
@[expose] def rightComodInducingFunctorData (B : C) [BimonObj B] :
    Monoidal.InducingFunctorData (RightComod.forget (C := C) B) where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  whiskerLeft_eq := fun M _ _ g ↦ by
    change M.X ◁ g.hom = (Iso.refl _).inv ≫ (M.X ◁ g.hom) ≫ (Iso.refl _).hom
    rw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  whiskerRight_eq := fun f N ↦ by
    change f.hom ▷ N.X = (Iso.refl _).inv ≫ (f.hom ▷ N.X) ≫ (Iso.refl _).hom
    rw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  tensorHom_eq := fun f g ↦ by
    change f.hom ⊗ₘ g.hom = (Iso.refl _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (Iso.refl _).hom
    rw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  associator_eq := fun X Y Z ↦ by
    change (α_ X.X Y.X Z.X).hom = (((Iso.refl _).symm ≪≫ ((Iso.refl _).symm ⊗ᵢ Iso.refl _)) ≪≫
      α_ X.X Y.X Z.X ≪≫ (Iso.refl _ ⊗ᵢ Iso.refl _) ≪≫ Iso.refl _).hom
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, tensorIso_hom,
      id_tensorHom_id, Category.comp_id, Category.id_comp]
  leftUnitor_eq := fun X ↦ by
    change (λ_ X.X).hom = (((Iso.refl _).symm ≪≫ ((Iso.refl _).symm ⊗ᵢ Iso.refl _)) ≪≫ λ_ X.X).hom
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, tensorIso_hom,
      id_tensorHom_id, Category.comp_id, Category.id_comp]
  rightUnitor_eq := fun X ↦ by
    change (ρ_ X.X).hom = (((Iso.refl _).symm ≪≫ (Iso.refl _ ⊗ᵢ (Iso.refl _).symm)) ≪≫ ρ_ X.X).hom
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, tensorIso_hom,
      id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- The monoidal category structure on `RightComod C B` induced along `RightComod.forget B`. -/
@[expose, instance_reducible]
def rightComodMonoidalCategory (B : C) [BimonObj B] : MonoidalCategory (RightComod C B) :=
  Monoidal.induced (RightComod.forget (C := C) B) (rightComodInducingFunctorData B)

scoped[PaperLib.CategoryTheory.AInfTensorDoiInterop] attribute [instance] rightComodMonoidalCategory

/-- The forgetful functor `RightComod.forget (C := C) B : RightComod C B ⥤ C` is strict
monoidal. -/
@[expose, instance_reducible]
def rightComodForgetMonoidal (B : C) [BimonObj B] : (RightComod.forget (C := C) B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    (Monoidal.fromInducedCoreMonoidal (RightComod.forget (C := C) B)
      (rightComodInducingFunctorData B))

scoped[PaperLib.CategoryTheory.AInfTensorDoiInterop] attribute [instance] rightComodForgetMonoidal

open scoped PaperLib.CategoryTheory.AInfTensorDoiInterop

section RightComodMonoidalSimp

variable {B : C} [BimonObj B]

@[simp] theorem rightComod_tensorUnit_X : (𝟙_ (RightComod C B)).X = 𝟙_ C := rfl

@[simp] theorem rightComod_tensorObj_X (M N : RightComod C B) : (M ⊗ N).X = M.X ⊗ N.X := rfl

@[simp] theorem rightComod_whiskerLeft_hom (M : RightComod C B) {N₁ N₂ : RightComod C B}
    (g : N₁ ⟶ N₂) : (M ◁ g).hom = M.X ◁ g.hom := rfl

@[simp] theorem rightComod_whiskerRight_hom {M₁ M₂ : RightComod C B} (f : M₁ ⟶ M₂)
    (N : RightComod C B) : (f ▷ N).hom = f.hom ▷ N.X := rfl

@[simp] theorem rightComod_tensorHom_hom {M₁ N₁ M₂ N₂ : RightComod C B} (f : M₁ ⟶ N₁)
    (g : M₂ ⟶ N₂) : (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

@[simp] theorem rightComod_associator_hom_hom (M N P : RightComod C B) :
    (α_ M N P).hom.hom = (α_ M.X N.X P.X).hom := rfl

@[simp] theorem rightComod_leftUnitor_hom_hom (M : RightComod C B) :
    (λ_ M).hom.hom = (λ_ M.X).hom := rfl

@[simp] theorem rightComod_rightUnitor_hom_hom (M : RightComod C B) :
    (ρ_ M).hom.hom = (ρ_ M.X).hom := rfl

end RightComodMonoidalSimp

end MonoidalRightComod

section DualRightComodMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

/-- Tensor product compatibility of `dualRightComodObj`: dualizing `ModObj.tensorObj H M N` agrees
strictly with `RightComodObj.tensorObj H' (dualRightComodObj H H' M) (dualRightComodObj H H' N)`. -/
theorem dualRightComodObj_monoidalCompat (H H' M N : C) [HopfObj H] [ExactPairing H H']
    [ModObj H M] [ModObj H N] :
    @dualRightComodObj C _ _ _ H H' (M ⊗ N) _ _ (ModObj.tensorObj H M N) =
      @RightComodObj.tensorObj C _ _ _ H' (dualHopfObj H H').toBimonObj M N
        (dualRightComodObj H H' M) (dualRightComodObj H H' N) :=
  _root_.CategoryTheory.dualRightComodObj_tensorObj H H' M N

/-- Coaction-level tensor compatibility of `dualCoactionOfAction` for `ModObj.tensorObj`. -/
theorem dualCoactionOfAction_tensorObj (H H' M N : C) [HopfObj H] [ExactPairing H H']
    [ModObj H M] [ModObj H N] :
    dualCoactionOfAction H H' (M ⊗ N) (ModObj.tensorObj H M N).smul =
      (dualCoactionOfAction H H' M γ[H, M] ⊗ₘ dualCoactionOfAction H H' N γ[H, N]) ≫
        tensorμ M H' N H' ≫ ((M ⊗ N) ◁ dualMul H H') := by
  let _ := dualHopfObj H H'; let _ := dualRightComodObj H H' M; let _ := dualRightComodObj H H' N
  have h := congrArg (@RightComodObj.coaction C _ _ H' _ (M ⊗ N))
    (dualRightComodObj_monoidalCompat H H' M N)
  simpa only [dualRightComodObj_coaction, RightComodObj.tensorObj_coaction, dualHopfObj_mul] using h

/-- Unit compatibility of `dualRightComodObj`: dualizing `ModObj.tensorUnit H` agrees strictly
with `RightComodObj.trivial H' (𝟙_ C)`. -/
theorem dualRightComodObj_tensorUnit (H H' : C) [HopfObj H] [ExactPairing H H'] :
    @dualRightComodObj C _ _ _ H H' (𝟙_ C) _ _ (ModObj.tensorUnit H) =
      @RightComodObj.trivial C _ _ _ H' (dualHopfObj H H').toBimonObj (𝟙_ C) := by
  let _ := dualHopfObj H H'; ext
  rw [dualRightComodObj_coaction, RightComodObj.trivial_coaction, dualHopfObj_one]
  exact dualCoactionOfAction_trivial_action H H' (𝟙_ C)

/-- Trivial-action compatibility of `dualRightComodObj` on any object `M : C`. -/
theorem dualRightComodObj_trivial (H H' M : C) [HopfObj H] [ExactPairing H H'] :
    @dualRightComodObj C _ _ _ H H' M _ _ (ModObj.trivial H M) =
      @RightComodObj.trivial C _ _ _ H' (dualHopfObj H H').toBimonObj M := by
  let _ := dualHopfObj H H'; ext
  rw [dualRightComodObj_coaction, RightComodObj.trivial_coaction, dualHopfObj_one]
  exact dualCoactionOfAction_trivial_action H H' M

/-- Functorial lift of `dualRightComodObj` from left `H`-modules to right `H'`-comodules over
`dualHopfObj H H'`. -/
@[expose] def dualRightComodFunctor (H H' : C) [HopfObj H] [ExactPairing H H'] :
    Mod C H ⥤ @RightComod C _ _ H' (dualHopfObj H H').toComonObj where
  obj M := let _ := dualHopfObj H H'; let _ := dualRightComodObj H H' M.X; ⟨M.X⟩
  map {M N} f :=
    let _ := dualHopfObj H H'
    let _ := dualRightComodObj H H' M.X; let _ := dualRightComodObj H H' N.X
    let _ := (isModHom_iff_isRightComodHom_dualRightComodObj H H' f.hom).mp f.isModHom; ⟨f.hom⟩

@[simp] theorem dualRightComodFunctor_obj_X (H H' : C) [HopfObj H] [ExactPairing H H']
    (M : Mod C H) :
    @RightComod.X C _ _ H' (dualHopfObj H H').toComonObj
      ((dualRightComodFunctor H H').obj M) = M.X := rfl

@[simp] theorem dualRightComodFunctor_map_hom (H H' : C) [HopfObj H] [ExactPairing H H']
    {M N : Mod C H} (f : M ⟶ N) :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
      ((dualRightComodFunctor H H').map f) = f.hom := rfl

instance instFaithfulDualRightComodFunctor (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (dualRightComodFunctor H H').Faithful where
  map_injective h := Mod.Hom.ext (congrArg
    (@RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _) h)

/-- Inverse functor from right `H'`-comodules over `dualHopfObj H H'` to left `H`-modules via
`ofDualRightComodObj`. -/
@[expose] def ofDualRightComodFunctor (H H' : C) [HopfObj H] [ExactPairing H H'] :
    @RightComod C _ _ H' (dualHopfObj H H').toComonObj ⥤ Mod C H where
  obj M := let _ := dualHopfObj H H'; let _ := ofDualRightComodObj H H' M.X; ⟨M.X⟩
  map {M N} f :=
    let _ := dualHopfObj H H'
    let _ := ofDualRightComodObj H H' M.X; let _ := ofDualRightComodObj H H' N.X
    let _ := (isRightComodHom_iff_isModHom_ofDualRightComodObj H H' f.hom).mp f.isRightComodHom
    ⟨f.hom⟩

@[simp] theorem ofDualRightComodFunctor_obj_X (H H' : C) [HopfObj H] [ExactPairing H H']
    (M : @RightComod C _ _ H' (dualHopfObj H H').toComonObj) :
    ((ofDualRightComodFunctor H H').obj M).X =
      @RightComod.X C _ _ H' (dualHopfObj H H').toComonObj M := rfl

@[simp] theorem ofDualRightComodFunctor_map_hom (H H' : C) [HopfObj H] [ExactPairing H H']
    {M N : @RightComod C _ _ H' (dualHopfObj H H').toComonObj} (f : M ⟶ N) :
    ((ofDualRightComodFunctor H H').map f).hom =
      @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _ f := rfl

instance instFaithfulOfDualRightComodFunctor (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (ofDualRightComodFunctor H H').Faithful where
  map_injective h := RightComod.Hom.ext (congrArg Mod.Hom.hom h)

omit [SymmetricCategory C] in
private lemma mod_eq_of_mod_eq {R : C} [MonObj R] {M₁ M₂ : Mod C R} (hX : M₁.X = M₂.X)
    (hmod : hX ▸ M₁.mod = M₂.mod) : M₁ = M₂ := by
  rcases M₁ with ⟨_, _⟩; rcases M₂ with ⟨_, _⟩; cases hX; cases hmod; rfl

omit [SymmetricCategory C] in
private lemma mod_eqToHom_hom {R : C} [MonObj R] {M₁ M₂ : Mod C R} (h : M₁ = M₂) :
    (eqToHom h).hom = eqToHom (congrArg Mod.X h) := by cases h; simp

omit [SymmetricCategory C] in
private lemma rightComod_eq_of_eq {B : C} [ComonObj B] {M₁ M₂ : RightComod C B}
    (hX : M₁.X = M₂.X) (hcomod : hX ▸ M₁.comod = M₂.comod) : M₁ = M₂ := by
  rcases M₁ with ⟨_, _⟩; rcases M₂ with ⟨_, _⟩; cases hX; cases hcomod; rfl

omit [SymmetricCategory C] in
private lemma rightComod_eqToHom_hom {B : C} [ComonObj B] {M₁ M₂ : RightComod C B} (h : M₁ = M₂) :
    (eqToHom h).hom = eqToHom (congrArg RightComod.X h) := by cases h; simp

/-- Round-trip equality `dualRightComodFunctor ⋙ ofDualRightComodFunctor = 𝟭`. -/
theorem dualRightComodFunctor_comp_ofDualRightComodFunctor (H H' : C) [HopfObj H]
    [ExactPairing H H'] :
    dualRightComodFunctor H H' ⋙ ofDualRightComodFunctor H H' = 𝟭 (Mod C H) := by
  let _ := dualHopfObj H H'
  refine _root_.CategoryTheory.Functor.ext (fun M ↦
    mod_eq_of_mod_eq rfl (@ofDualRightComodObj_dualRightComodObj C _ _ _ H H' M.X _ _ M.mod))
    (fun M N f ↦ ?_)
  ext; rw [Mod.comp_hom', Mod.comp_hom', mod_eqToHom_hom, mod_eqToHom_hom]
  change f.hom = eqToHom (rfl : M.X = M.X) ≫ f.hom ≫ eqToHom (rfl : N.X = N.X); simp

/-- Reverse round-trip equality `ofDualRightComodFunctor ⋙ dualRightComodFunctor = 𝟭`. -/
theorem ofDualRightComodFunctor_comp_dualRightComodFunctor (H H' : C) [HopfObj H]
    [ExactPairing H H'] :
    ofDualRightComodFunctor H H' ⋙ dualRightComodFunctor H H' =
      𝟭 (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) := by
  let _ := dualHopfObj H H'
  refine _root_.CategoryTheory.Functor.ext (fun M ↦
    rightComod_eq_of_eq rfl
      (@dualRightComodObj_ofDualRightComodObj C _ _ _ H H' M.X _ _ M.comod)) (fun M N f ↦ ?_)
  apply RightComod.hom_ext
  rw [RightComod.comp_hom', RightComod.comp_hom', rightComod_eqToHom_hom, rightComod_eqToHom_hom]
  change f.hom = eqToHom (rfl : M.X = M.X) ≫ f.hom ≫ eqToHom (rfl : N.X = N.X); simp

/-- Categorical equivalence `Mod C H ≌ RightComod C H'` induced by `dualRightComodObj` and
`ofDualRightComodObj`. -/
@[expose] def modEquivDualRightComod (H H' : C) [HopfObj H] [ExactPairing H H'] :
    Mod C H ≌ @RightComod C _ _ H' (dualHopfObj H H').toComonObj :=
  let _ := dualHopfObj H H'
  { functor := dualRightComodFunctor H H'
    inverse := ofDualRightComodFunctor H H'
    unitIso := NatIso.ofComponents (fun M ↦
      { hom := @Mod.Hom.mk C _ _ C _ _ H _ M
          ((ofDualRightComodFunctor H H').obj ((dualRightComodFunctor H H').obj M)) (𝟙 M.X)
          (@IsModHom.mk C _ _ C _ _ H _ M.X M.X M.mod
            (@ofDualRightComodObj C _ _ _ H H' M.X _ _
              (@dualRightComodObj C _ _ _ H H' M.X _ _ M.mod))
            (𝟙 M.X) (by simp [selfLeftAction_actionHomRight]))
        inv := @Mod.Hom.mk C _ _ C _ _ H _
          ((ofDualRightComodFunctor H H').obj ((dualRightComodFunctor H H').obj M)) M (𝟙 M.X)
          (@IsModHom.mk C _ _ C _ _ H _ M.X M.X
            (@ofDualRightComodObj C _ _ _ H H' M.X _ _
              (@dualRightComodObj C _ _ _ H H' M.X _ _ M.mod))
            M.mod (𝟙 M.X) (by simp [selfLeftAction_actionHomRight]))
        hom_inv_id := by ext; simp
        inv_hom_id := by ext; simp }) (fun _ ↦ by ext; simp)
    counitIso := NatIso.ofComponents (fun M ↦
      let h1 := congrArg (@RightComodObj.coaction C _ _ H' _ M.X)
        (@dualRightComodObj_ofDualRightComodObj C _ _ _ H H' M.X _ _ M.comod)
      { hom := @RightComod.Hom.mk C _ _ H' _
          ((dualRightComodFunctor H H').obj ((ofDualRightComodFunctor H H').obj M)) M (𝟙 M.X)
          (@IsRightComodHom.mk C _ _ H' _ M.X M.X
            (@dualRightComodObj C _ _ _ H H' M.X _ _
              (@ofDualRightComodObj C _ _ _ H H' M.X _ _ M.comod))
            M.comod (𝟙 M.X) (by rw [h1]; simp))
        inv := @RightComod.Hom.mk C _ _ H' _
          M ((dualRightComodFunctor H H').obj ((ofDualRightComodFunctor H H').obj M)) (𝟙 M.X)
          (@IsRightComodHom.mk C _ _ H' _ M.X M.X M.comod
            (@dualRightComodObj C _ _ _ H H' M.X _ _
              (@ofDualRightComodObj C _ _ _ H H' M.X _ _ M.comod))
            (𝟙 M.X) (by rw [h1]; simp))
        hom_inv_id := by apply RightComod.hom_ext; simp
        inv_hom_id := by apply RightComod.hom_ext; simp })
          (fun _ ↦ by apply RightComod.hom_ext; simp)
    functor_unitIso_comp _ := by apply RightComod.hom_ext; simp }

@[simp] theorem modEquivDualRightComod_functor (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (modEquivDualRightComod H H').functor = dualRightComodFunctor H H' := rfl

@[simp] theorem modEquivDualRightComod_inverse (H H' : C) [HopfObj H] [ExactPairing H H'] :
    (modEquivDualRightComod H H').inverse = ofDualRightComodFunctor H H' := rfl

@[simp] theorem modEquivDualRightComod_unitIso_hom_app_hom (H H' : C) [HopfObj H]
    [ExactPairing H H'] (M : Mod C H) :
    ((modEquivDualRightComod H H').unitIso.hom.app M).hom = 𝟙 M.X := rfl

@[simp] theorem modEquivDualRightComod_counitIso_hom_app_hom (H H' : C) [HopfObj H]
    [ExactPairing H H'] (M : @RightComod C _ _ H' (dualHopfObj H H').toComonObj) :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
      ((modEquivDualRightComod H H').counitIso.hom.app M) =
      𝟙 (@RightComod.X C _ _ H' (dualHopfObj H H').toComonObj M) := rfl

/-- Strong monoidal structure on `dualRightComodFunctor H H'` witnessing strict tensor and unit
compatibility up to identity-underlying isomorphisms in `RightComod C H'`. -/
@[expose, instance_reducible]
def instMonoidalDualRightComodFunctor (H H' : C) [HopfObj H] [ExactPairing H H'] :
    @Functor.Monoidal (Mod C H) _ (Mod.instMonoidalCategory H)
      (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) _
      (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
      (dualRightComodFunctor H H') :=
  let _ := dualHopfObj H H'
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := { hom := (by exact 𝟙 (𝟙_ C)), isRightComodHom := (by
            exact @IsRightComodHom.mk C _ _ H' _ (𝟙_ C) (𝟙_ C) (RightComodObj.trivial H' (𝟙_ C))
              (@dualRightComodObj C _ _ _ H H' (𝟙_ C) _ _ (ModObj.tensorUnit H)) (𝟙 (𝟙_ C))
              (by rw [congrArg (@RightComodObj.coaction C _ _ H' _ (𝟙_ C))
                (dualRightComodObj_tensorUnit H H')]; simp)) }
          inv := { hom := (by exact 𝟙 (𝟙_ C)), isRightComodHom := (by
            exact @IsRightComodHom.mk C _ _ H' _ (𝟙_ C) (𝟙_ C)
              (@dualRightComodObj C _ _ _ H H' (𝟙_ C) _ _ (ModObj.tensorUnit H))
              (RightComodObj.trivial H' (𝟙_ C)) (𝟙 (𝟙_ C))
              (by rw [congrArg (@RightComodObj.coaction C _ _ H' _ (𝟙_ C))
                (dualRightComodObj_tensorUnit H H')]; simp)) }
          hom_inv_id := by apply RightComod.hom_ext; simp
          inv_hom_id := by apply RightComod.hom_ext; simp }
      μIso := fun M N ↦
        { hom := { hom := (by exact 𝟙 (M.X ⊗ N.X)), isRightComodHom := (by
            exact @IsRightComodHom.mk C _ _ H' _ (M.X ⊗ N.X) (M.X ⊗ N.X)
              (@RightComodObj.tensorObj C _ _ _ H' _ M.X N.X
                (dualRightComodObj H H' M.X) (dualRightComodObj H H' N.X))
              (@dualRightComodObj C _ _ _ H H' (M.X ⊗ N.X) _ _ (ModObj.tensorObj H M.X N.X))
              (𝟙 (M.X ⊗ N.X))
              (by rw [congrArg (@RightComodObj.coaction C _ _ H' _ (M.X ⊗ N.X))
                (dualRightComodObj_monoidalCompat H H' M.X N.X)]; simp)) }
          inv := { hom := (by exact 𝟙 (M.X ⊗ N.X)), isRightComodHom := (by
            exact @IsRightComodHom.mk C _ _ H' _ (M.X ⊗ N.X) (M.X ⊗ N.X)
              (@dualRightComodObj C _ _ _ H H' (M.X ⊗ N.X) _ _ (ModObj.tensorObj H M.X N.X))
              (@RightComodObj.tensorObj C _ _ _ H' _ M.X N.X
                (dualRightComodObj H H' M.X) (dualRightComodObj H H' N.X))
              (𝟙 (M.X ⊗ N.X))
              (by rw [congrArg (@RightComodObj.coaction C _ _ H' _ (M.X ⊗ N.X))
                (dualRightComodObj_monoidalCompat H H' M.X N.X)]; simp)) }
          hom_inv_id := by apply RightComod.hom_ext; simp
          inv_hom_id := by apply RightComod.hom_ext; simp }
      μIso_hom_natural_left := by
        intros; apply RightComod.hom_ext; simp [rightComod_whiskerRight_hom (B := H')]
      μIso_hom_natural_right := by
        intros; apply RightComod.hom_ext; simp [rightComod_whiskerLeft_hom (B := H')]
      associativity := by
        intros; apply RightComod.hom_ext
        simp [rightComod_whiskerRight_hom (B := H'), rightComod_whiskerLeft_hom (B := H'),
          rightComod_associator_hom_hom (B := H')]
      left_unitality := by
        intros; apply RightComod.hom_ext
        simp [rightComod_whiskerRight_hom (B := H'), rightComod_leftUnitor_hom_hom (B := H')]
      right_unitality := by
        intros; apply RightComod.hom_ext
        simp [rightComod_whiskerLeft_hom (B := H'), rightComod_rightUnitor_hom_hom (B := H')] }

scoped[PaperLib.CategoryTheory.AInfTensorDoiInterop]
  attribute [instance] instMonoidalDualRightComodFunctor

theorem dualRightComodFunctor_ε_hom (H H' : C) [HopfObj H] [ExactPairing H H'] :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
      (@Functor.LaxMonoidal.ε (Mod C H) _ (Mod.instMonoidalCategory H) _ _
        (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
        (dualRightComodFunctor H H')
        (instMonoidalDualRightComodFunctor H H').toLaxMonoidal) = 𝟙 (𝟙_ C) := rfl

theorem dualRightComodFunctor_η_hom (H H' : C) [HopfObj H] [ExactPairing H H'] :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
      (@Functor.OplaxMonoidal.η (Mod C H) _ (Mod.instMonoidalCategory H) _ _
        (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
        (dualRightComodFunctor H H')
        (instMonoidalDualRightComodFunctor H H').toOplaxMonoidal) = 𝟙 (𝟙_ C) := rfl

theorem dualRightComodFunctor_μ_hom (H H' : C) [HopfObj H] [ExactPairing H H'] (M N : Mod C H) :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
      (@Functor.LaxMonoidal.μ (Mod C H) _ (Mod.instMonoidalCategory H) _ _
        (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
        (dualRightComodFunctor H H')
        (instMonoidalDualRightComodFunctor H H').toLaxMonoidal M N) = 𝟙 (M.X ⊗ N.X) := rfl

theorem dualRightComodFunctor_δ_hom (H H' : C) [HopfObj H] [ExactPairing H H'] (M N : Mod C H) :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
      (@Functor.OplaxMonoidal.δ (Mod C H) _ (Mod.instMonoidalCategory H) _ _
        (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
        (dualRightComodFunctor H H')
        (instMonoidalDualRightComodFunctor H H').toOplaxMonoidal M N) = 𝟙 (M.X ⊗ N.X) := rfl

end DualRightComodMonoidal

/-! ### 3. Free Monoidal Doi--Hopf Signature and Universal Interpretation -/

section FreeMonoidalDoiHopf

/-- The three generating ports of the Doi--Hopf action--coaction tensor signature. -/
inductive DoiHopfPort : Type
  | hopf | dualHopf | carrier
  deriving DecidableEq

/-- The four generating coupons of the Doi--Hopf action--coaction tensor signature. -/
inductive DoiHopfCoupon : Type
  | act | coact | eval | coeval
  deriving DecidableEq

/-- The tensor signature with ports `hopf`, `dualHopf`, `carrier` and coupons `act`, `coact`,
`eval`, `coeval`. -/
abbrev doiHopfActionSignature : TensorSignature.{0, 0} where
  Obj := DoiHopfPort
  Coupon := DoiHopfCoupon
  src
    | .act => .tensor (.of .hopf) (.of .carrier)
    | .coact => .of .carrier
    | .eval => .tensor (.of .dualHopf) (.of .hopf)
    | .coeval => .unit
  tgt
    | .act => .of .carrier
    | .coact => .tensor (.of .carrier) (.of .dualHopf)
    | .eval => .unit
    | .coeval => .tensor (.of .hopf) (.of .dualHopf)

/-- Interpretation of the generating ports `DoiHopfPort` as `H`, `H'`, and `A` in `C`. -/
@[expose] def doiHopfPortObj {C : Type u₁} (H H' A : C) : DoiHopfPort → C
  | .hopf => H
  | .dualHopf => H'
  | .carrier => A

@[simp] theorem doiHopfPortObj_hopf {C : Type u₁} (H H' A : C) :
    doiHopfPortObj H H' A .hopf = H := rfl

@[simp] theorem doiHopfPortObj_dualHopf {C : Type u₁} (H H' A : C) :
    doiHopfPortObj H H' A .dualHopf = H' := rfl

@[simp] theorem doiHopfPortObj_carrier {C : Type u₁} (H H' A : C) :
    doiHopfPortObj H H' A .carrier = A := rfl

/-- Interpretation of the four coupons of `doiHopfActionSignature` determined by an exact pairing
`(H, H')` and a morphism `φ : H ⊗ A ⟶ A`. -/
@[expose] def doiHopfActionCouponMap {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [BraidedCategory C] (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) :
    ∀ g : doiHopfActionSignature.Coupon,
      FreeMonoidalCategory.projectObj (doiHopfPortObj H H' A) (doiHopfActionSignature.src g) ⟶
        FreeMonoidalCategory.projectObj (doiHopfPortObj H H' A) (doiHopfActionSignature.tgt g)
  | .act => φ
  | .coact => dualCoactionOfAction H H' A φ
  | .eval => ε_ H H'
  | .coeval => η_ H H'

/-- The canonical strong monoidal interpretation
`doiHopfActionSignature.FreeMonoidal ⥤ C` determined by `(H, H', A, φ)`. -/
@[expose] def doiHopfActionLift {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [BraidedCategory C] (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) :
    doiHopfActionSignature.FreeMonoidal ⥤ C :=
  FreeMonoidal.lift (S := doiHopfActionSignature)
    (doiHopfPortObj H H' A) (doiHopfActionCouponMap H H' A φ)

@[instance_reducible]
instance instMonoidalDoiHopfActionLift {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [BraidedCategory C] (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A) :
    (doiHopfActionLift H H' A φ).Monoidal :=
  inferInstanceAs (FreeMonoidal.lift (S := doiHopfActionSignature)
    (doiHopfPortObj H H' A) (doiHopfActionCouponMap H H' A φ)).Monoidal

section DoiHopfActionLiftAPI

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  (H H' A : C) [ExactPairing H H'] (φ : H ⊗ A ⟶ A)

theorem doiHopfActionLift_def : doiHopfActionLift H H' A φ =
    FreeMonoidal.lift (S := doiHopfActionSignature)
      (doiHopfPortObj H H' A) (doiHopfActionCouponMap H H' A φ) := rfl

@[simp] theorem doiHopfActionLift_obj_of (p : DoiHopfPort) :
    (doiHopfActionLift H H' A φ).obj (FreeMonoidal.of p) = doiHopfPortObj H H' A p := rfl

@[simp] theorem doiHopfActionLift_obj_tensor (X Y : doiHopfActionSignature.FreeMonoidal) :
    (doiHopfActionLift H H' A φ).obj (X ⊗ Y) =
      (doiHopfActionLift H H' A φ).obj X ⊗ (doiHopfActionLift H H' A φ).obj Y := rfl

@[simp] theorem doiHopfActionLift_obj_tensorUnit :
    (doiHopfActionLift H H' A φ).obj (𝟙_ doiHopfActionSignature.FreeMonoidal) = 𝟙_ C := rfl

@[simp] theorem doiHopfActionLift_map_act :
    (doiHopfActionLift H H' A φ).map
      (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.act) = φ :=
  FreeMonoidal.lift_map_coupon (S := doiHopfActionSignature) _ _ DoiHopfCoupon.act

@[simp] theorem doiHopfActionLift_map_coact :
    (doiHopfActionLift H H' A φ).map
      (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact) =
      dualCoactionOfAction H H' A φ :=
  FreeMonoidal.lift_map_coupon (S := doiHopfActionSignature) _ _ DoiHopfCoupon.coact

@[simp] theorem doiHopfActionLift_map_eval :
    (doiHopfActionLift H H' A φ).map
      (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.eval) = ε_ H H' :=
  FreeMonoidal.lift_map_coupon (S := doiHopfActionSignature) _ _ DoiHopfCoupon.eval

@[simp] theorem doiHopfActionLift_map_coeval :
    (doiHopfActionLift H H' A φ).map
      (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coeval) = η_ H H' :=
  FreeMonoidal.lift_map_coupon (S := doiHopfActionSignature) _ _ DoiHopfCoupon.coeval

@[simp] theorem doiHopfActionLift_ε : Functor.LaxMonoidal.ε (doiHopfActionLift H H' A φ) = 𝟙 _ :=
  rfl

@[simp] theorem doiHopfActionLift_η : Functor.OplaxMonoidal.η (doiHopfActionLift H H' A φ) = 𝟙 _ :=
  rfl

@[simp] theorem doiHopfActionLift_μ (X Y : doiHopfActionSignature.FreeMonoidal) :
    Functor.LaxMonoidal.μ (doiHopfActionLift H H' A φ) X Y = 𝟙 _ := rfl

@[simp] theorem doiHopfActionLift_δ (X Y : doiHopfActionSignature.FreeMonoidal) :
    Functor.OplaxMonoidal.δ (doiHopfActionLift H H' A φ) X Y = 𝟙 _ := rfl

end DoiHopfActionLiftAPI

/-- The formal string-diagram transpose morphism `(coact ▷ hopf) ≫ α ≫ (carrier ◁ eval)` built
directly from `FreeMonoidal.Hom` constructors in `doiHopfActionSignature.FreeMonoidal`. -/
@[expose] def formalCoactionEvalHom :
    FreeMonoidal.Hom (S := doiHopfActionSignature)
      ((FreeMonoidalCategory.of DoiHopfPort.carrier).tensor (.of DoiHopfPort.hopf))
      ((FreeMonoidalCategory.of DoiHopfPort.carrier).tensor .unit) :=
  FreeMonoidal.Hom.comp (S := doiHopfActionSignature)
    (FreeMonoidal.Hom.whiskerRight (S := doiHopfActionSignature)
      (FreeMonoidal.Hom.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact)
      (.of DoiHopfPort.hopf))
    (FreeMonoidal.Hom.comp (S := doiHopfActionSignature)
      (FreeMonoidal.Hom.α_hom (S := doiHopfActionSignature)
        (.of DoiHopfPort.carrier) (.of DoiHopfPort.dualHopf) (.of DoiHopfPort.hopf))
      (FreeMonoidal.Hom.whiskerLeft (S := doiHopfActionSignature)
        (.of DoiHopfPort.carrier)
        (FreeMonoidal.Hom.coupon (S := doiHopfActionSignature) DoiHopfCoupon.eval)))

/-- Evaluating `formalCoactionEvalHom` under `doiHopfActionLift H H' A φ` in a symmetric monoidal
category yields `(β_ A H).hom ≫ φ ≫ (ρ_ A).inv`. -/
theorem stringDiagram_coactionEval_coherence {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [SymmetricCategory C] (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) :
    (doiHopfActionLift H H' A φ).map
        (FreeMonoidal.homMk (S := doiHopfActionSignature) formalCoactionEvalHom) =
      (β_ A H).hom ≫ φ ≫ (ρ_ A).inv := by
  let oC : doiHopfActionSignature.FreeMonoidal := FreeMonoidal.of .carrier
  let oD : doiHopfActionSignature.FreeMonoidal := FreeMonoidal.of .dualHopf
  let oH : doiHopfActionSignature.FreeMonoidal := FreeMonoidal.of .hopf
  let fo := doiHopfPortObj H H' A; let fc := doiHopfActionCouponMap H H' A φ
  let f1 : (oC ⊗ oH) ⟶ ((oC ⊗ oD) ⊗ oH) :=
    FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact ▷ oH
  let f2 : ((oC ⊗ oD) ⊗ oH) ⟶ (oC ⊗ (oD ⊗ oH)) := (α_ oC oD oH).hom
  let f3 : (oC ⊗ (oD ⊗ oH)) ⟶ (oC ⊗ 𝟙_ doiHopfActionSignature.FreeMonoidal) :=
    oC ◁ FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.eval
  have hm1 : (doiHopfActionLift H H' A φ).map f1 = dualCoactionOfAction H H' A φ ▷ H := by
    change (FreeMonoidal.lift fo fc).map
      (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact ▷ oH) = _
    rw [FreeMonoidal.lift_map_whiskerRight, FreeMonoidal.lift_map_coupon]; rfl
  have hm2 : (doiHopfActionLift H H' A φ).map f2 = (α_ A H' H).hom := by
    change (FreeMonoidal.lift fo fc).map (α_ oC oD oH).hom = _
    rw [FreeMonoidal.lift_map_associator_hom]; rfl
  have hm3 : (doiHopfActionLift H H' A φ).map f3 = A ◁ ε_ H H' := by
    change (FreeMonoidal.lift fo fc).map
      (oC ◁ FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.eval) = _
    rw [FreeMonoidal.lift_map_whiskerLeft, FreeMonoidal.lift_map_coupon]; rfl
  have hmk : FreeMonoidal.homMk (S := doiHopfActionSignature) formalCoactionEvalHom =
      f1 ≫ f2 ≫ f3 := rfl
  have hmap : (doiHopfActionLift H H' A φ).map
        (FreeMonoidal.homMk (S := doiHopfActionSignature) formalCoactionEvalHom) =
      (doiHopfActionLift H H' A φ).map f1 ≫ (doiHopfActionLift H H' A φ).map f2 ≫
        (doiHopfActionLift H H' A φ).map f3 :=
    (congrArg (doiHopfActionLift H H' A φ).map hmk).trans
      ((Functor.map_comp _ f1 (f2 ≫ f3)).trans (congrArg (_ ≫ ·) (Functor.map_comp _ f2 f3)))
  exact hmap.trans ((congrArg₂ (· ≫ ·) hm1 (congrArg₂ (· ≫ ·) hm2 hm3)).trans
    (dualCoactionOfAction_comp_evaluation H H' A φ))

/-- Symmetric recovery of `φ` from `formalCoactionEvalHom` via braiding and the right unitor. -/
theorem stringDiagram_coactionEval_recover {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [SymmetricCategory C] (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) :
    (β_ H A).hom ≫
        (doiHopfActionLift H H' A φ).map
          (FreeMonoidal.homMk (S := doiHopfActionSignature) formalCoactionEvalHom) ≫
        (ρ_ A).hom = φ := by
  have h := congrArg (fun g : A ⊗ H ⟶ A ⊗ 𝟙_ C ↦ (β_ H A).hom ≫ g ≫ (ρ_ A).hom)
    (stringDiagram_coactionEval_coherence H H' A φ)
  refine h.trans ?_
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Symmetric recovery of `φ` via `dualActionOfCoaction` applied to the image of `.coact`. -/
theorem dualActionOfCoaction_doiHopfActionLift_coact {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [SymmetricCategory C] (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) :
    dualActionOfCoaction H H' A ((doiHopfActionLift H H' A φ).map
      (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact)) = φ := by
  rw [doiHopfActionLift_map_coact, dualActionOfCoaction_dualCoactionOfAction]

private lemma doiHopfAction_wordIso_compat {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [BraidedCategory C] (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) (F : doiHopfActionSignature.FreeMonoidal ⥤ C) [F.Monoidal]
    (e : ∀ p : DoiHopfPort, F.obj (FreeMonoidal.of p) ≅ doiHopfPortObj H H' A p)
    (hact : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.act) ≫
        (e .carrier).hom =
      Functor.OplaxMonoidal.δ F (.of DoiHopfPort.hopf) (.of DoiHopfPort.carrier) ≫
        ((e .hopf).hom ⊗ₘ (e .carrier).hom) ≫ φ)
    (hcoact : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact) ≫
        Functor.OplaxMonoidal.δ F (.of DoiHopfPort.carrier) (.of DoiHopfPort.dualHopf) ≫
        ((e .carrier).hom ⊗ₘ (e .dualHopf).hom) =
      (e .carrier).hom ≫ dualCoactionOfAction H H' A φ)
    (heval : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.eval) ≫
        Functor.OplaxMonoidal.η F =
      Functor.OplaxMonoidal.δ F (.of DoiHopfPort.dualHopf) (.of DoiHopfPort.hopf) ≫
        ((e .dualHopf).hom ⊗ₘ (e .hopf).hom) ≫ ε_ H H')
    (hcoeval : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coeval) ≫
        Functor.OplaxMonoidal.δ F (.of DoiHopfPort.hopf) (.of DoiHopfPort.dualHopf) ≫
        ((e .hopf).hom ⊗ₘ (e .dualHopf).hom) =
      Functor.OplaxMonoidal.η F ≫ η_ H H') :
    ∀ g : doiHopfActionSignature.Coupon,
      F.map (FreeMonoidal.coupon g) ≫
          (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e
            (doiHopfActionSignature.tgt g)).hom =
        (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e
            (doiHopfActionSignature.src g)).hom ≫
          (doiHopfActionLift H H' A φ).map (FreeMonoidal.coupon g) := by
  intro g
  let e' : ∀ p : DoiHopfPort,
      F.obj (FreeMonoidal.of p) ≅ (doiHopfActionLift H H' A φ).obj (FreeMonoidal.of p) := e
  have hpair : ∀ (p q : DoiHopfPort),
      (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e' (.tensor (.of p) (.of q))).hom =
        Functor.OplaxMonoidal.δ F (.of p) (.of q) ≫ ((e p).hom ⊗ₘ (e q).hom) := by
    intro p q
    change (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e'
      (FreeMonoidal.of (S := doiHopfActionSignature) p ⊗ FreeMonoidal.of q).as).hom = _
    rw [FreeMonoidal.wordIso_tensor_hom, FreeMonoidal.wordIso_of, FreeMonoidal.wordIso_of,
      doiHopfActionLift_μ]
    exact congrArg (Functor.OplaxMonoidal.δ F (.of p) (.of q) ≫ ·)
      (Category.comp_id ((e' p).hom ⊗ₘ (e' q).hom))
  have hunit : (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e' .unit).hom =
      Functor.OplaxMonoidal.η F := by
    change (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e'
      (𝟙_ doiHopfActionSignature.FreeMonoidal).as).hom = _
    rw [FreeMonoidal.wordIso_tensorUnit_hom, doiHopfActionLift_ε]
    exact Category.comp_id (Functor.OplaxMonoidal.η F)
  have hof : ∀ p : DoiHopfPort,
      (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e' (.of p)).hom = (e p).hom :=
    fun p ↦ congrArg Iso.hom (FreeMonoidal.wordIso_of F (doiHopfActionLift H H' A φ) e' p)
  cases g
  · exact (congrArg (F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) .act) ≫ ·)
      (hof .carrier)).trans ((hact.trans (Category.assoc _ _ _).symm).trans
        (congrArg₂ (· ≫ ·) (hpair .hopf .carrier).symm (doiHopfActionLift_map_act H H' A φ).symm))
  · exact (congrArg (F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) .coact) ≫ ·)
      (hpair .carrier .dualHopf)).trans (hcoact.trans
        (congrArg₂ (· ≫ ·) (hof .carrier).symm (doiHopfActionLift_map_coact H H' A φ).symm))
  · exact (congrArg (F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) .eval) ≫ ·)
      hunit).trans ((heval.trans (Category.assoc _ _ _).symm).trans
        (congrArg₂ (· ≫ ·) (hpair .dualHopf .hopf).symm
          (doiHopfActionLift_map_eval H H' A φ).symm))
  · exact (congrArg (F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) .coeval) ≫ ·)
      (hpair .hopf .dualHopf)).trans (hcoeval.trans
        (congrArg₂ (· ≫ ·) hunit.symm (doiHopfActionLift_map_coeval H H' A φ).symm))

/-- Universal property of `doiHopfActionLift`: any strong monoidal functor `F` out of
`doiHopfActionSignature.FreeMonoidal` equipped with port isomorphisms `e` intertwining the four
coupons admits a unique monoidal natural isomorphism `α : F ≅ doiHopfActionLift H H' A φ`
extending `e`, and `F.map (homMk formalCoactionEvalHom)` commutes with `α` to match
`(β_ A H).hom ≫ φ ≫ (ρ_ A).inv`. -/
theorem freeMonoidal_doiHopf_universalInterpretation {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C] [SymmetricCategory C] (H H' A : C) [ExactPairing H H']
    (φ : H ⊗ A ⟶ A) (F : doiHopfActionSignature.FreeMonoidal ⥤ C) [F.Monoidal]
    (e : ∀ p : DoiHopfPort, F.obj (FreeMonoidal.of p) ≅ doiHopfPortObj H H' A p)
    (hact : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.act) ≫
        (e .carrier).hom =
      Functor.OplaxMonoidal.δ F (.of DoiHopfPort.hopf) (.of DoiHopfPort.carrier) ≫
        ((e .hopf).hom ⊗ₘ (e .carrier).hom) ≫ φ)
    (hcoact : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coact) ≫
        Functor.OplaxMonoidal.δ F (.of DoiHopfPort.carrier) (.of DoiHopfPort.dualHopf) ≫
        ((e .carrier).hom ⊗ₘ (e .dualHopf).hom) =
      (e .carrier).hom ≫ dualCoactionOfAction H H' A φ)
    (heval : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.eval) ≫
        Functor.OplaxMonoidal.η F =
      Functor.OplaxMonoidal.δ F (.of DoiHopfPort.dualHopf) (.of DoiHopfPort.hopf) ≫
        ((e .dualHopf).hom ⊗ₘ (e .hopf).hom) ≫ ε_ H H')
    (hcoeval : F.map (FreeMonoidal.coupon (S := doiHopfActionSignature) DoiHopfCoupon.coeval) ≫
        Functor.OplaxMonoidal.δ F (.of DoiHopfPort.hopf) (.of DoiHopfPort.dualHopf) ≫
        ((e .hopf).hom ⊗ₘ (e .dualHopf).hom) =
      Functor.OplaxMonoidal.η F ≫ η_ H H') :
    ∃ α : F ≅ doiHopfActionLift H H' A φ,
      NatTrans.IsMonoidal α.hom ∧
      (∀ p : DoiHopfPort, α.hom.app (FreeMonoidal.of p) = (e p).hom) ∧
      (∀ (β : F ≅ doiHopfActionLift H H' A φ) [NatTrans.IsMonoidal β.hom],
        (∀ p : DoiHopfPort, β.hom.app (FreeMonoidal.of p) = (e p).hom) → β = α) ∧
      F.map (FreeMonoidal.homMk (S := doiHopfActionSignature) formalCoactionEvalHom) ≫
          α.hom.app ⟨(FreeMonoidalCategory.of DoiHopfPort.carrier).tensor .unit⟩ =
        α.hom.app ⟨(FreeMonoidalCategory.of DoiHopfPort.carrier).tensor (.of DoiHopfPort.hopf)⟩ ≫
          (β_ A H).hom ≫ φ ≫ (ρ_ A).inv := by
  have he := doiHopfAction_wordIso_compat H H' A φ F e hact hcoact heval hcoeval
  let e' : ∀ p : DoiHopfPort,
      F.obj (FreeMonoidal.of p) ≅ (doiHopfActionLift H H' A φ).obj (FreeMonoidal.of p) := e
  have he' : ∀ g : doiHopfActionSignature.Coupon,
      F.map (FreeMonoidal.coupon g) ≫
          (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e'
            (doiHopfActionSignature.tgt g)).hom =
        (FreeMonoidal.wordIso F (doiHopfActionLift H H' A φ) e'
            (doiHopfActionSignature.src g)).hom ≫
          (doiHopfActionLift H H' A φ).map (FreeMonoidal.coupon g) := he
  refine ⟨FreeMonoidal.monoidalNatIso he', inferInstance,
    fun p ↦ FreeMonoidal.monoidalNatIso_hom_app_of he' p, ?_, ?_⟩
  · intro β _ hβ; ext1
    exact FreeMonoidal.natTrans_ext fun p ↦
      (hβ p).trans (FreeMonoidal.monoidalNatIso_hom_app_of he' p).symm
  · have hnat := (FreeMonoidal.monoidalNatIso he').hom.naturality
      (FreeMonoidal.homMk (S := doiHopfActionSignature) formalCoactionEvalHom)
    change F.map (FreeMonoidal.homMk formalCoactionEvalHom) ≫
        (FreeMonoidal.monoidalNatIso he').hom.app
          ⟨(FreeMonoidalCategory.of .carrier).tensor .unit⟩ = _
    rw [hnat]
    exact congrArg (_ ≫ ·) (stringDiagram_coactionEval_coherence H H' A φ)

section GeneralTensorSignatureBridge

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory C]

/-- Canonical isomorphism between `(dualRightComodFunctor H H').obj (projectObj fo w)` and
`projectObj (fun a ↦ (dualRightComodFunctor H H').obj (fo a)) w` with identity underlying
morphism in `C`. -/
@[expose] def dualRightComodProjectObjIso {S : TensorSignature.{u, v}} (H H' : C) [HopfObj H]
    [ExactPairing H H'] (fo : S.Obj → Mod C H) :
    ∀ w : FreeMonoidalCategory S.Obj,
      (dualRightComodFunctor H H').obj (FreeMonoidalCategory.projectObj fo w) ≅
        FreeMonoidalCategory.projectObj (fun a ↦ (dualRightComodFunctor H H').obj (fo a)) w
  | .of _ => Iso.refl _
  | .unit =>
    (@Functor.Monoidal.εIso (Mod C H) _ (Mod.instMonoidalCategory H) _ _
      (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
      (dualRightComodFunctor H H') (instMonoidalDualRightComodFunctor H H')).symm
  | .tensor X Y =>
    (@Functor.Monoidal.μIso (Mod C H) _ (Mod.instMonoidalCategory H) _ _
      (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
      (dualRightComodFunctor H H') (instMonoidalDualRightComodFunctor H H') _ _).symm ≪≫
      (dualRightComodProjectObjIso H H' fo X ⊗ᵢ dualRightComodProjectObjIso H H' fo Y)

/-- Transport coupon interpretations in `Mod C H` along `dualRightComodFunctor H H'` into
`RightComod C H'`. -/
@[expose] def dualizeSignatureCoupons {S : TensorSignature.{u, v}} (H H' : C) [HopfObj H]
    [ExactPairing H H'] (fo : S.Obj → Mod C H)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶
        FreeMonoidalCategory.projectObj fo (S.tgt g))
    (g : S.Coupon) :
    FreeMonoidalCategory.projectObj (fun a ↦ (dualRightComodFunctor H H').obj (fo a)) (S.src g) ⟶
      FreeMonoidalCategory.projectObj (fun a ↦ (dualRightComodFunctor H H').obj (fo a))
        (S.tgt g) :=
  let _ := dualHopfObj H H'
  (dualRightComodProjectObjIso H H' fo (S.src g)).inv ≫
    (dualRightComodFunctor H H').map (fc g) ≫
    (dualRightComodProjectObjIso H H' fo (S.tgt g)).hom

private def dualLiftObjIso {S : TensorSignature.{u, v}} (H H' : C) [HopfObj H]
    [ExactPairing H H'] (fo : S.Obj → Mod C H)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶
        FreeMonoidalCategory.projectObj fo (S.tgt g)) (a : S.Obj) :
    (FreeMonoidal.lift fo fc ⋙ dualRightComodFunctor H H').obj (FreeMonoidal.of a) ≅
      (FreeMonoidal.lift (fun a ↦ (dualRightComodFunctor H H').obj (fo a))
        (dualizeSignatureCoupons H H' fo fc)).obj (FreeMonoidal.of a) := Iso.refl _

private lemma wordIso_refl_eq_projectObjIso {S : TensorSignature.{u, v}} (H H' : C) [HopfObj H]
    [ExactPairing H H'] (fo : S.Obj → Mod C H)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶
        FreeMonoidalCategory.projectObj fo (S.tgt g))
    (w : FreeMonoidalCategory S.Obj) :
    let _ := dualHopfObj H H'
    let _ : MonoidalCategory (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) :=
      @rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj
    let _ : @Functor.Monoidal (Mod C H) _ (Mod.instMonoidalCategory H) _ _
        (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
        (dualRightComodFunctor H H') := instMonoidalDualRightComodFunctor H H'
    FreeMonoidal.wordIso (FreeMonoidal.lift fo fc ⋙ dualRightComodFunctor H H')
      (FreeMonoidal.lift (fun a ↦ (dualRightComodFunctor H H').obj (fo a))
        (dualizeSignatureCoupons H H' fo fc))
      (dualLiftObjIso H H' fo fc) w = dualRightComodProjectObjIso H H' fo w := by
  let _ := dualHopfObj H H'
  let _ : MonoidalCategory (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) :=
    @rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj
  let _ : @Functor.Monoidal (Mod C H) _ (Mod.instMonoidalCategory H) _ _
      (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
      (dualRightComodFunctor H H') := instMonoidalDualRightComodFunctor H H'
  let F₁ := FreeMonoidal.lift fo fc ⋙ dualRightComodFunctor H H'
  let F₂ := FreeMonoidal.lift (fun a ↦ (dualRightComodFunctor H H').obj (fo a))
    (dualizeSignatureCoupons H H' fo fc)
  let e₀ := dualLiftObjIso H H' fo fc
  induction w with
  | of a => exact FreeMonoidal.wordIso_of _ _ _ a
  | unit =>
    ext1; apply RightComod.hom_ext
    have h1 := congrArg (@RightComod.Hom.hom C _ _ H' _ _ _)
      (FreeMonoidal.wordIso_tensorUnit_hom F₁ F₂ e₀)
    have hη : (Functor.OplaxMonoidal.η (FreeMonoidal.lift fo fc)).hom =
        𝟙 ((FreeMonoidal.lift fo fc).obj (𝟙_ S.FreeMonoidal)).X :=
      (congrArg Mod.Hom.hom (FreeMonoidal.lift_η fo fc)).trans (Mod.id_hom' _)
    have hε : @RightComod.Hom.hom C _ _ H' _ _ _ (Functor.LaxMonoidal.ε F₂) =
        𝟙 (𝟙_ (@RightComod C _ _ H' (dualHopfObj H H').toComonObj)).X :=
      (congrArg (@RightComod.Hom.hom C _ _ H' _ _ _) (FreeMonoidal.lift_ε _ _)).trans
        (RightComod.id_hom' _)
    change (FreeMonoidal.wordIso F₁ F₂ e₀ (𝟙_ S.FreeMonoidal).as).hom.hom =
      (dualRightComodProjectObjIso H H' fo FreeMonoidalCategory.unit).hom.hom
    rw [h1, RightComod.comp_hom', Functor.OplaxMonoidal.comp_η, RightComod.comp_hom',
      dualRightComodFunctor_map_hom]
    exact (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hη rfl) hε).trans
      ((congrArg (· ≫ _) (Category.id_comp _)).trans ((Category.comp_id _).trans rfl))
  | tensor X Y ihX ihY =>
    ext1; apply RightComod.hom_ext
    have h1 := congrArg (@RightComod.Hom.hom C _ _ H' _ _ _)
      (FreeMonoidal.wordIso_tensor_hom F₁ F₂ e₀ ⟨X⟩ ⟨Y⟩)
    have hδ : (Functor.OplaxMonoidal.δ (FreeMonoidal.lift fo fc) ⟨X⟩ ⟨Y⟩).hom =
        𝟙 ((FreeMonoidal.lift fo fc).obj ⟨X⟩ ⊗ (FreeMonoidal.lift fo fc).obj ⟨Y⟩).X :=
      (congrArg Mod.Hom.hom (FreeMonoidal.lift_δ fo fc ⟨X⟩ ⟨Y⟩)).trans (Mod.id_hom' _)
    have hμ : @RightComod.Hom.hom C _ _ H' _ _ _ (Functor.LaxMonoidal.μ F₂ ⟨X⟩ ⟨Y⟩) =
        𝟙 (F₂.obj ⟨X⟩ ⊗ F₂.obj ⟨Y⟩).X :=
      (congrArg (@RightComod.Hom.hom C _ _ H' _ _ _)
        (FreeMonoidal.lift_μ _ _ ⟨X⟩ ⟨Y⟩)).trans (RightComod.id_hom' _)
    have hX := congrArg (fun (e : _ ≅ _) ↦ @RightComod.Hom.hom C _ _ H' _ _ _ e.hom) ihX
    have hY := congrArg (fun (e : _ ≅ _) ↦ @RightComod.Hom.hom C _ _ H' _ _ _ e.hom) ihY
    change (FreeMonoidal.wordIso F₁ F₂ e₀ (⟨X⟩ ⊗ ⟨Y⟩ : S.FreeMonoidal).as).hom.hom =
      (dualRightComodProjectObjIso H H' fo (X.tensor Y)).hom.hom
    rw [h1, RightComod.comp_hom', RightComod.comp_hom', rightComod_tensorHom_hom,
      Functor.OplaxMonoidal.comp_δ, RightComod.comp_hom', dualRightComodFunctor_map_hom]
    refine (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hδ rfl)
      (congrArg₂ (· ≫ ·) (congrArg₂ (· ⊗ₘ ·) hX hY) hμ)).trans ?_
    have hrhs : (dualRightComodProjectObjIso H H' fo (X.tensor Y)).hom.hom =
        (Functor.OplaxMonoidal.δ (dualRightComodFunctor H H')
          (FreeMonoidalCategory.projectObj fo X) (FreeMonoidalCategory.projectObj fo Y)).hom ≫
          ((dualRightComodProjectObjIso H H' fo X).hom.hom ⊗ₘ
            (dualRightComodProjectObjIso H H' fo Y).hom.hom) := by
      let eμ := (@Functor.Monoidal.μIso (Mod C H) _ (Mod.instMonoidalCategory H) _ _
        (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
        (dualRightComodFunctor H H') (instMonoidalDualRightComodFunctor H H')
        (FreeMonoidalCategory.projectObj fo X) (FreeMonoidalCategory.projectObj fo Y)).symm
      change (eμ ≪≫ (dualRightComodProjectObjIso H H' fo X ⊗ᵢ
        dualRightComodProjectObjIso H H' fo Y)).hom.hom = _
      rw [Iso.trans_hom, RightComod.comp_hom', Iso.symm_hom, Functor.Monoidal.μIso_inv,
        tensorIso_hom, rightComod_tensorHom_hom (B := H')]
    exact (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.comp_id _)).trans hrhs.symm

/-- A general `TensorSignature` lift into `Mod C H` composed with `dualRightComodFunctor H H'`
is monoidally naturally isomorphic to lifting the dualized coupons into `RightComod C H'`. -/
def tensorSignatureModLiftDualRightComodIso {S : TensorSignature.{u, v}} (H H' : C)
    [HopfObj H] [ExactPairing H H'] (fo : S.Obj → Mod C H)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶
        FreeMonoidalCategory.projectObj fo (S.tgt g)) :
    @Functor.comp S.FreeMonoidal _ (Mod C H) _
        (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) _
        (FreeMonoidal.lift fo fc) (dualRightComodFunctor H H') ≅
      FreeMonoidal.lift (fun a ↦ (dualRightComodFunctor H H').obj (fo a))
        (dualizeSignatureCoupons H H' fo fc) :=
  let _ := dualHopfObj H H'
  let _ : MonoidalCategory (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) :=
    @rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj
  let _ : @Functor.Monoidal (Mod C H) _ (Mod.instMonoidalCategory H) _ _
      (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
      (dualRightComodFunctor H H') := instMonoidalDualRightComodFunctor H H'
  FreeMonoidal.monoidalNatIso (e := dualLiftObjIso H H' fo fc) fun g ↦ by
    have hLmap : (FreeMonoidal.lift fo fc ⋙ dualRightComodFunctor H H').map
          (FreeMonoidal.coupon g) = (dualRightComodFunctor H H').map (fc g) :=
      congrArg (dualRightComodFunctor H H').map (FreeMonoidal.lift_map_coupon fo fc g)
    have hmid : (dualRightComodFunctor H H').map (fc g) ≫
          (dualRightComodProjectObjIso H H' fo (S.tgt g)).hom =
        (dualRightComodProjectObjIso H H' fo (S.src g)).hom ≫
          dualizeSignatureCoupons H H' fo fc g := by
      dsimp only [dualizeSignatureCoupons]; rw [Iso.hom_inv_id_assoc]
    exact (congrArg₂ (· ≫ ·) hLmap (congrArg Iso.hom
      (wordIso_refl_eq_projectObjIso H H' fo fc (S.tgt g)))).trans
      (hmid.trans (congrArg₂ (· ≫ ·) (congrArg Iso.hom
        (wordIso_refl_eq_projectObjIso H H' fo fc (S.src g))).symm
        (FreeMonoidal.lift_map_coupon _ _ g).symm))

/-- Underlying-morphism compatibility in `C` between
`FreeMonoidal.lift fo fc ⋙ dualRightComodFunctor` and the dualized lift into `RightComod C H'`. -/
theorem tensorSignature_modLift_dualRightComod_map_hom {S : TensorSignature.{u, v}} (H H' : C)
    [HopfObj H] [ExactPairing H H'] (fo : S.Obj → Mod C H)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶
        FreeMonoidalCategory.projectObj fo (S.tgt g))
    {X Y : S.FreeMonoidal} (t : X ⟶ Y) :
    @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
        ((FreeMonoidal.lift fo fc ⋙ dualRightComodFunctor H H').map t) ≫
        @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
          (dualRightComodProjectObjIso H H' fo Y.as).hom =
      @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
          (dualRightComodProjectObjIso H H' fo X.as).hom ≫
        @RightComod.Hom.hom C _ _ H' (dualHopfObj H H').toComonObj _ _
          ((FreeMonoidal.lift (fun a ↦ (dualRightComodFunctor H H').obj (fo a))
            (dualizeSignatureCoupons H H' fo fc)).map t) := by
  let _ := dualHopfObj H H'
  let _ : MonoidalCategory (@RightComod C _ _ H' (dualHopfObj H H').toComonObj) :=
    @rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj
  let _ : @Functor.Monoidal (Mod C H) _ (Mod.instMonoidalCategory H) _ _
      (@rightComodMonoidalCategory C _ _ _ H' (dualHopfObj H H').toBimonObj)
      (dualRightComodFunctor H H') := instMonoidalDualRightComodFunctor H H'
  have hhom := congrArg (@RightComod.Hom.hom C _ _ H' _ _ _)
    ((tensorSignatureModLiftDualRightComodIso H H' fo fc).hom.naturality t)
  rw [RightComod.comp_hom', RightComod.comp_hom'] at hhom
  have appHom (w : FreeMonoidalCategory S.Obj) :
      @RightComod.Hom.hom C _ _ H' _ _ _
        ((tensorSignatureModLiftDualRightComodIso H H' fo fc).hom.app ⟨w⟩) =
      @RightComod.Hom.hom C _ _ H' _ _ _ (dualRightComodProjectObjIso H H' fo w).hom := by
    dsimp only [tensorSignatureModLiftDualRightComodIso]
    rw [FreeMonoidal.monoidalNatIso_hom_app]
    exact congrArg (fun (e : _ ≅ _) ↦ @RightComod.Hom.hom C _ _ H' _ _ _ e.hom)
      (wordIso_refl_eq_projectObjIso H H' fo fc w)
  exact (congrArg₂ (· ≫ ·) rfl (appHom Y.as).symm).trans
    (hhom.trans (congrArg₂ (· ≫ ·) (appHom X.as) rfl))

end GeneralTensorSignatureBridge

end FreeMonoidalDoiHopf

/-! ### 4. Single-Generator Signature and Concrete `ℤ[S₃]` Witness -/

section SingleGeneratorWitness

/-- The single-generator tensor signature with one generating object and one binary operation
coupon `() ⊗ () ⟶ ()`. -/
abbrev singleGeneratorSignature : TensorSignature.{0, 0} where
  Obj := PUnit
  Coupon := PUnit
  src _ := .tensor (.of .unit) (.of .unit)
  tgt _ := .of .unit

/-- Port interpretation for `singleGeneratorSignature`. -/
@[expose] def singleGeneratorObj {C : Type u₁} (A : C) : PUnit → C := fun _ ↦ A

/-- Coupon interpretation for `singleGeneratorSignature`. -/
@[expose] def singleGeneratorCouponMap {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    (A : C) (φ : A ⊗ A ⟶ A) :
    ∀ g : singleGeneratorSignature.Coupon,
      FreeMonoidalCategory.projectObj (singleGeneratorObj A) (singleGeneratorSignature.src g) ⟶
        FreeMonoidalCategory.projectObj (singleGeneratorObj A) (singleGeneratorSignature.tgt g)
  | .unit => φ

/-- The strong monoidal functor out of `singleGeneratorSignature.FreeMonoidal` into `C` sending
the generating object to `A` and the binary coupon to `φ : A ⊗ A ⟶ A`. -/
@[expose] def singleGeneratorLift {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    (A : C) (φ : A ⊗ A ⟶ A) : singleGeneratorSignature.FreeMonoidal ⥤ C :=
  FreeMonoidal.lift (S := singleGeneratorSignature)
    (singleGeneratorObj A) (singleGeneratorCouponMap A φ)

@[instance_reducible]
instance instMonoidalSingleGeneratorLift {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    (A : C) (φ : A ⊗ A ⟶ A) : (singleGeneratorLift A φ).Monoidal :=
  inferInstanceAs (FreeMonoidal.lift (S := singleGeneratorSignature)
    (singleGeneratorObj A) (singleGeneratorCouponMap A φ)).Monoidal

section SingleGeneratorAPI

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] (A : C) (φ : A ⊗ A ⟶ A)

theorem singleGeneratorLift_def : singleGeneratorLift A φ =
    FreeMonoidal.lift (S := singleGeneratorSignature)
      (singleGeneratorObj A) (singleGeneratorCouponMap A φ) := rfl

@[simp] theorem singleGeneratorLift_obj_of (u : PUnit) :
    (singleGeneratorLift A φ).obj (FreeMonoidal.of u) = A := rfl

@[simp] theorem singleGeneratorLift_obj_tensor (X Y : singleGeneratorSignature.FreeMonoidal) :
    (singleGeneratorLift A φ).obj (X ⊗ Y) =
      (singleGeneratorLift A φ).obj X ⊗ (singleGeneratorLift A φ).obj Y := rfl

@[simp] theorem singleGeneratorLift_obj_tensorUnit :
    (singleGeneratorLift A φ).obj (𝟙_ singleGeneratorSignature.FreeMonoidal) = 𝟙_ C := rfl

@[simp] theorem singleGeneratorLift_map_coupon (g : PUnit) :
    (singleGeneratorLift A φ).map (FreeMonoidal.coupon (S := singleGeneratorSignature) g) = φ := by
  cases g; exact FreeMonoidal.lift_map_coupon (S := singleGeneratorSignature) _ _ .unit

@[simp] theorem singleGeneratorLift_ε : Functor.LaxMonoidal.ε (singleGeneratorLift A φ) = 𝟙 _ := rfl

@[simp] theorem singleGeneratorLift_η : Functor.OplaxMonoidal.η (singleGeneratorLift A φ) = 𝟙 _ :=
  rfl

@[simp] theorem singleGeneratorLift_μ (X Y : singleGeneratorSignature.FreeMonoidal) :
    Functor.LaxMonoidal.μ (singleGeneratorLift A φ) X Y = 𝟙 _ := rfl

@[simp] theorem singleGeneratorLift_δ (X Y : singleGeneratorSignature.FreeMonoidal) :
    Functor.OplaxMonoidal.δ (singleGeneratorLift A φ) X Y = 𝟙 _ := rfl

end SingleGeneratorAPI

/-- Concrete non-degenerate Doi--Hopf witness via the single-generator lift on the adjoint action
of `H = ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))` in `ModuleCat ℤ`. -/
private theorem singleGeneratorSignature_doiHopf_witness :
    let H : ModuleCat ℤ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
    let _ : HopfObj (Hᘁ) := dualHopfObj H (Hᘁ)
    let _ : ModObj H H := HopfObj.adjointModObj H
    let _ : @RightComodObj (ModuleCat ℤ) _ _ (Hᘁ) (dualHopfObj H (Hᘁ)).toComonObj H :=
      dualRightComodObj H (Hᘁ) H
    have _ : IsLeftModAlgebra H H := HopfObj.isLeftModAlgebra_adjointModObj H
    have _ : @IsRightComodAlgebra (ModuleCat ℤ) _ _ _ (Hᘁ) H
        (dualHopfObj H (Hᘁ)).toBimonObj _ (dualRightComodObj H (Hᘁ) H) :=
      isRightComodAlgebra_dualRightComodObj H (Hᘁ) H
    let F := singleGeneratorLift H (HopfObj.adjointAction H)
    F.obj (.of .unit) = H ∧
    F.map (FreeMonoidal.coupon (S := singleGeneratorSignature) .unit) = HopfObj.adjointAction H ∧
    dualCoactionEquiv H (Hᘁ) H
      (F.map (FreeMonoidal.coupon (S := singleGeneratorSignature) .unit)) =
      (dualRightComodObj H (Hᘁ) H).coaction ∧
    (dualRightComodObj H (Hᘁ) H).coaction ≠
      (@RightComodObj.trivial (ModuleCat ℤ) _ _ _ (Hᘁ) (dualHopfObj H (Hᘁ)).toBimonObj H).coaction ∧
    Nonempty (@DoiHopfMod (ModuleCat ℤ) _ _ _ (Hᘁ) H
      (dualHopfObj H (Hᘁ)).toBimonObj _ (dualRightComodObj H (Hᘁ) H)) := by
  let H : ModuleCat ℤ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj H := HopfAlgebra.toHopfObj ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
  let _ : HopfObj (Hᘁ) := dualHopfObj H (Hᘁ)
  let _ : ModObj H H := HopfObj.adjointModObj H
  let _ : RightComodObj (Hᘁ) H := dualRightComodObj H (Hᘁ) H
  have _ : IsLeftModAlgebra H H := HopfObj.isLeftModAlgebra_adjointModObj H
  have _ : IsRightComodAlgebra (Hᘁ) H := isRightComodAlgebra_dualRightComodObj H (Hᘁ) H
  refine ⟨rfl, singleGeneratorLift_map_coupon H (HopfObj.adjointAction H) .unit, ?_, ?_,
    ⟨DoiHopfMod.regular (Hᘁ) H⟩⟩
  · exact (congrArg (dualCoactionEquiv H (Hᘁ) H)
      (singleGeneratorLift_map_coupon H (HopfObj.adjointAction H) .unit)).trans
      (by rw [dualCoactionEquiv_apply, dualRightComodObj_coaction, HopfObj.adjointModObj_smul])
  · intro hcoact
    have hact := congrArg (dualActionOfCoaction H (Hᘁ) H) hcoact
    rw [dualRightComodObj_coaction, HopfObj.adjointModObj_smul,
      dualActionOfCoaction_dualCoactionOfAction, RightComodObj.trivial_coaction,
      dualHopfObj_one, dualActionOfCoaction_trivial_coaction] at hact
    let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hval := congrArg (fun f : H ⊗ H ⟶ H ↦
      f (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ))) hact
    have hL : (HopfObj.adjointAction H)
          (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
        MonoidAlgebra.single (s₁ * s₂ * s₁) (1 : ℤ) := by
      have htmul : (HopfObj.adjointAction H)
            (MonoidAlgebra.single s₁ (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single s₂ (1 : ℤ)) =
          (LinearMap.mul' ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))))
            ((TensorProduct.map (LinearMap.mul' ℤ _) (HopfAlgebra.antipode ℤ))
              ((TensorProduct.assoc ℤ _ _ _).symm
                ((LinearMap.lTensor _ (TensorProduct.comm ℤ _ _).toLinearMap)
                  ((TensorProduct.assoc ℤ _ _ _)
                    ((Coalgebra.comul (R := ℤ) (MonoidAlgebra.single s₁ (1 : ℤ))) ⊗ₜ[ℤ]
                      MonoidAlgebra.single s₂ (1 : ℤ)))))) := by
        rw [HopfObj.adjointAction_def]; rfl
      rw [htmul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
      simp only [MonoidAlgebra.lsingle_apply, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, MonoidAlgebra.antipode_single,
        HopfAlgebra.antipode_one]
      have hs1 : s₁⁻¹ = s₁ := by decide
      rw [hs1, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        _root_.one_mul, _root_.one_mul]
    have hR : (ε[H] ▷ H ≫ (λ_ H).hom)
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

end SingleGeneratorWitness

end PaperLib.CategoryTheory.AInfTensorDoiInterop
