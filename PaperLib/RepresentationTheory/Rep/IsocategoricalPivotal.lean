module

public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import PaperLib.RepresentationTheory.Rep.Isocategorical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import TauCeti.CategoryTheory.Semisimple.Equivalence
public import TauCeti.RepresentationTheory.FDRep.FrobeniusSchur

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Automatic Pivotality, Higher Frobenius–Schur Invariance, and Shimizu's Theorem

This module develops monoidal pullback of pivotal structures, Grothendieck ring and
Frobenius–Perron dimension invariance under strong monoidal equivalences, automatic pivotality of
`ℂ`-linear strong monoidal equivalences between finite group representation categories, invariance
of all higher Ng–Schauenburg Frobenius–Schur indicators, and Shimizu's theorem on element order
counts for isocategorical finite groups.

## Main declarations

* `CategoryTheory.Functor.instIsMonoidalMapDoubleRightDualNatIso`: monoidality of the bidual
  comparison `F.mapDoubleRightDualNatIso` for any strong monoidal functor between right rigid
  categories.
* `TauCeti.PivotalCategory.pivotalIsoOfMonoidalEquivalence`,
  `TauCeti.PivotalCategory.ofMonoidalEquivalence`,
  `TauCeti.PivotalCategory.isPivotal_ofMonoidalEquivalence`,
  `TauCeti.PivotalCategory.map_leftDim_ofMonoidalEquivalence`,
  `TauCeti.PivotalCategory.leftDim_ofMonoidalEquivalence_eq_smul`: pulling back a pivotal structure
  along a strong monoidal equivalence `E : C ≌ D`.
* `TauCeti.SplitK0.mapRingEquiv`: Grothendieck ring isomorphism `SplitK0 C ≃+* SplitK0 D` induced
  by an additive strong monoidal equivalence `E : C ≌ D`.
* `TauCeti.frobeniusPerronDim_map_of_monoidalEquivalence`: invariance of
  `TauCeti.frobeniusPerronDim` under additive strong monoidal equivalences between fusion
  categories.
* `FDRep.isPivotal_of_monoidalEquivalence`: every `ℂ`-linear strong monoidal equivalence
  `FDRep ℂ G ≌ FDRep ℂ H` between finite groups is automatically pivotal with respect to the
  standard spherical structures.
* `TauCeti.frobeniusSchurIndicator_map_of_pivotalEquivalence`: invariance of all higher
  Frobenius–Schur indicators under `k`-linear pivotal strong monoidal equivalences.
* `FDRep.finrank_map_of_monoidalEquivalence`,
  `FDRep.frobeniusSchurIndicator_map_of_monoidalEquivalence`,
  `FDRep.frobeniusSchurIndicator_two_map_of_monoidalEquivalence`,
  `FDRep.splitK0RingEquivOfMonoidalEquivalence`: dimension invariance, higher and second
  Frobenius–Schur indicator invariance, and Grothendieck ring isomorphism preserving simple classes
  and `ν₂` for `FDRep ℂ G ≌ FDRep ℂ H`.
* `FDRep.card_pow_eq_one_eq_of_areIsocategorical`,
  `FDRep.card_orderOf_eq_of_areIsocategorical`: Shimizu's theorem that isocategorical finite groups
  over `ℂ` have the same number of elements satisfying `g ^ n = 1` and of order `n` for every `n`.
-/

public section

/-! ### Part 1: Monoidal pullback of pivotal structures -/

section PivotalPullback

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open TauCeti

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D]
variable (F : C ⥤ D) [F.Monoidal]

private theorem mapRightDualIso_unit_comp :
    let h1C : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    let h1D : HasRightDual (𝟙_ D) := RightRigidCategory.rightDual (𝟙_ D)
    let hF1 : HasRightDual (F.obj (𝟙_ C)) := RightRigidCategory.rightDual (F.obj (𝟙_ C))
    (@Functor.mapRightDualIso C _ _ D _ _ F _ (𝟙_ C) h1C hF1).inv ≫
        F.map (rightDualIso h1C.exact exactPairingUnit).hom ≫ η F =
      (@rightAdjointMate D _ _ _ _ h1D hF1 (ε F)) ≫
        (rightDualIso h1D.exact exactPairingUnit).hom := by
  intro h1C h1D hF1
  let uC := (rightDualIso h1C.exact exactPairingUnit).hom
  let uD := (rightDualIso h1D.exact exactPairingUnit).hom
  refine @ExactPairing.rightHom_ext D _ _ (𝟙_ D) (𝟙_ D) _ exactPairingUnit _ _ ?_
  have huD : uD ▷ 𝟙_ D ≫ (ρ_ (𝟙_ D)).hom =
      @ExactPairing.evaluation D _ _ (𝟙_ D) _ h1D.exact := by
    simpa [uD, ExactPairing.unit_evaluation] using
      ExactPairing.rightDualIso_hom_whiskerRight_evaluation h1D.exact exactPairingUnit
  have huC : uC ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom =
      @ExactPairing.evaluation C _ _ (𝟙_ C) _ h1C.exact := by
    simpa [uC, ExactPairing.unit_evaluation] using
      ExactPairing.rightDualIso_hom_whiskerRight_evaluation h1C.exact exactPairingUnit
  change ((@Functor.mapRightDualIso C _ _ D _ _ F _ (𝟙_ C) h1C hF1).inv ≫
      F.map uC ≫ η F) ▷ 𝟙_ D ≫ ε_ (𝟙_ D) (𝟙_ D) =
    ((@rightAdjointMate D _ _ _ _ h1D hF1 (ε F)) ≫ uD) ▷ 𝟙_ D ≫ ε_ (𝟙_ D) (𝟙_ D)
  rw [ExactPairing.unit_evaluation]
  simp only [comp_whiskerRight, Category.assoc]
  rw [huD, @rightAdjointMate_comp_evaluation D _ _ _ _ h1D hF1 (ε F)]
  have hid : (F.obj (𝟙_ C))ᘁ ◁ ε F ≫ ε_ (F.obj (𝟙_ C)) (F.obj (𝟙_ C))ᘁ =
      ((@Functor.mapRightDualIso C _ _ D _ _ F _ (𝟙_ C) h1C hF1).inv ▷ 𝟙_ D) ≫
        ((F.obj (𝟙_ C)ᘁ ◁ ε F) ≫
          (@Functor.mapRightDualIso C _ _ D _ _ F _ (𝟙_ C) h1C hF1).hom ▷ F.obj (𝟙_ C) ≫
            ε_ (F.obj (𝟙_ C)) (F.obj (𝟙_ C))ᘁ) := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [hid, @Functor.mapRightDualIso_hom_whiskerRight_evaluation C _ _ D _ _ F _ (𝟙_ C) h1C hF1,
    ← huC, Functor.map_comp, Category.assoc, ← μ_natural_left_assoc]
  congr 1
  calc F.map uC ▷ 𝟙_ D ≫ η F ▷ 𝟙_ D ≫ (ρ_ (𝟙_ D)).hom
      = F.map uC ▷ 𝟙_ D ≫ (ρ_ (F.obj (𝟙_ C))).hom ≫ η F := by
        rw [rightUnitor_naturality]
    _ = F.map uC ▷ 𝟙_ D ≫ (F.obj (𝟙_ C) ◁ ε F ≫ μ F (𝟙_ C) (𝟙_ C) ≫
          F.map (ρ_ (𝟙_ C)).hom) ≫ η F := by
        rw [← Functor.LaxMonoidal.right_unitality]
    _ = (F.obj (𝟙_ C)ᘁ ◁ ε F) ≫ (F.map uC ▷ F.obj (𝟙_ C)) ≫ μ F (𝟙_ C) (𝟙_ C) ≫
          F.map (ρ_ (𝟙_ C)).hom ≫ η F := by
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc]
    _ = _ := by
        rw [μ_natural_left_assoc]

private theorem tensor_evaluation_explicit {E : Type*} [Category E] [MonoidalCategory E]
    (X₁ X₂ Y₁ Y₂ : E) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫
        Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [tensor_evaluation]
  monoidal

private theorem mapRightDualIso_tensor_comp (X Y : C) :
    (F.mapRightDualIso (X ⊗ Y)).inv ≫ F.map (rightDualTensorIso X Y).hom ≫ δ F Yᘁ Xᘁ ≫
        ((F.mapRightDualIso Y).hom ⊗ₘ (F.mapRightDualIso X).hom) =
      (μ F X Y)ᘁ ≫ (rightDualTensorIso (F.obj X) (F.obj Y)).hom := by
  refine @ExactPairing.rightHom_ext D _ _ (F.obj X ⊗ F.obj Y) ((F.obj Y)ᘁ ⊗ (F.obj X)ᘁ)
    _ ExactPairing.tensor _ _ ?_
  simp only [comp_whiskerRight, Category.assoc, rightDualTensorIso_hom_whiskerRight_evaluation,
    rightAdjointMate_comp_evaluation]
  have hid : (F.obj (X ⊗ Y))ᘁ ◁ μ F X Y ≫ ε_ (F.obj (X ⊗ Y)) (F.obj (X ⊗ Y))ᘁ =
      (F.mapRightDualIso (X ⊗ Y)).inv ▷ (F.obj X ⊗ F.obj Y) ≫
        F.obj (X ⊗ Y)ᘁ ◁ μ F X Y ≫
          (F.mapRightDualIso (X ⊗ Y)).hom ▷ F.obj (X ⊗ Y) ≫
            ε_ (F.obj (X ⊗ Y)) (F.obj (X ⊗ Y))ᘁ := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [hid, mapRightDualIso_hom_whiskerRight_evaluation]
  congr 1
  rw [← cancel_epi (F.map (rightDualTensorIso X Y).inv ▷ (F.obj X ⊗ F.obj Y)),
    ← comp_whiskerRight_assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, id_whiskerRight,
    Category.id_comp]
  symm
  calc F.map (rightDualTensorIso X Y).inv ▷ (F.obj X ⊗ F.obj Y) ≫
        F.obj (X ⊗ Y)ᘁ ◁ μ F X Y ≫ μ F (X ⊗ Y)ᘁ (X ⊗ Y) ≫ F.map (ε_ (X ⊗ Y) (X ⊗ Y)ᘁ) ≫ η F
      = F.obj (Yᘁ ⊗ Xᘁ) ◁ μ F X Y ≫ F.map (rightDualTensorIso X Y).inv ▷ F.obj (X ⊗ Y) ≫
          μ F (X ⊗ Y)ᘁ (X ⊗ Y) ≫ F.map (ε_ (X ⊗ Y) (X ⊗ Y)ᘁ) ≫ η F := by
        rw [← whisker_exchange_assoc]
    _ = F.obj (Yᘁ ⊗ Xᘁ) ◁ μ F X Y ≫ μ F (Yᘁ ⊗ Xᘁ) (X ⊗ Y) ≫
          F.map (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) ≫ η F := by
        rw [μ_natural_left_assoc, ← F.map_comp_assoc,
          rightDualTensorIso_inv_whiskerRight_evaluation]
    _ = δ F Yᘁ Xᘁ ▷ (F.obj X ⊗ F.obj Y) ≫
          ((F.mapRightDualIso Y).hom ⊗ₘ (F.mapRightDualIso X).hom) ▷ (F.obj X ⊗ F.obj Y) ≫
            ε_ (F.obj X ⊗ F.obj Y) ((F.obj Y)ᘁ ⊗ (F.obj X)ᘁ) := by
        rw [← cancel_epi (μ F Yᘁ Xᘁ ▷ (F.obj X ⊗ F.obj Y)), ← comp_whiskerRight_assoc, μ_δ,
          id_whiskerRight, Category.id_comp, ← whisker_exchange_assoc]
        have hX := mapRightDualIso_hom_whiskerRight_evaluation (F := F) X
        have hY := mapRightDualIso_hom_whiskerRight_evaluation (F := F) Y
        rw [tensor_evaluation_explicit X Y Xᘁ Yᘁ,
          tensor_evaluation_explicit (F.obj X) (F.obj Y) (F.obj X)ᘁ (F.obj Y)ᘁ]
        simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, Category.assoc, μ_δ_assoc]
        rw [Functor.LaxMonoidal.associativity_assoc F Yᘁ Xᘁ (X ⊗ Y), μ_δ_assoc,
          associator_naturality_right_assoc]
        have hassoc : F.obj Xᘁ ◁ μ F X Y ≫ μ F Xᘁ (X ⊗ Y) ≫ F.map (α_ Xᘁ X Y).inv =
            (α_ (F.obj Xᘁ) (F.obj X) (F.obj Y)).inv ≫ μ F Xᘁ X ▷ F.obj Y ≫ μ F (Xᘁ ⊗ X) Y :=
          Functor.LaxMonoidal.associativity_inv F Xᘁ X Y
        have hassocW := congrArg (F.obj Yᘁ ◁ ·) hassoc
        simp only [MonoidalCategory.whiskerLeft_comp] at hassocW
        rw [reassoc_of% hassocW]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Yᘁ) (μ F (Xᘁ ⊗ X) Y),
          μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        have hmid : μ F Xᘁ X ▷ F.obj Y ≫ F.map (ε_ X Xᘁ) ▷ F.obj Y ≫ μ F (𝟙_ C) Y ≫
              F.map (λ_ Y).hom =
            ((F.mapRightDualIso X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ) ▷ F.obj Y ≫
              (λ_ (F.obj Y)).hom := by
          rw [hX, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
            Functor.LaxMonoidal.left_unitality F Y, whiskerRight_η_ε_assoc]
        have hmidW := congrArg (F.obj Yᘁ ◁ ·) hmid
        simp only [MonoidalCategory.whiskerLeft_comp] at hmidW
        rw [reassoc_of% hmidW, ← hY]
        let gX : F.obj Xᘁ ⊗ F.obj X ⟶ 𝟙_ D :=
          (F.mapRightDualIso X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ
        change (α_ (F.obj Yᘁ) (F.obj Xᘁ) (F.obj X ⊗ F.obj Y)).hom ≫
            F.obj Yᘁ ◁ (α_ (F.obj Xᘁ) (F.obj X) (F.obj Y)).inv ≫
            F.obj Yᘁ ◁ gX ▷ F.obj Y ≫ F.obj Yᘁ ◁ (λ_ (F.obj Y)).hom ≫
            (F.mapRightDualIso Y).hom ▷ F.obj Y ≫ ε_ (F.obj Y) (F.obj Y)ᘁ = _
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
          MonoidalCategory.whiskerLeft_comp_assoc]
        simp only [gX, tensorHom_def, comp_whiskerRight_assoc]
        monoidal

private theorem doubleRightDual_unit_whiskerRight_evaluation (E : Type u₁) [Category.{v₁} E]
    [MonoidalCategory E] [RightRigidCategory E] :
    let h1E : HasRightDual (𝟙_ E) := RightRigidCategory.rightDual (𝟙_ E)
    let uE := rightDualIso h1E.exact exactPairingUnit
    (uE.inv ≫ @rightAdjointMate E _ _ _ _ (RightRigidCategory.rightDual _) h1E uE.hom) ▷ (𝟙_ E)ᘁ ≫
        ε_ ((𝟙_ E)ᘁ : E) (((𝟙_ E)ᘁ : E)ᘁ : E) =
      (λ_ (𝟙_ E)ᘁ).hom ≫ uE.hom := by
  intro h1E uE
  rw [comp_whiskerRight, Category.assoc,
    @rightAdjointMate_comp_evaluation E _ _ _ _ (RightRigidCategory.rightDual _) h1E uE.hom,
    ← whisker_exchange_assoc]
  have huinv : uE.inv ▷ 𝟙_ E ≫ @ExactPairing.evaluation E _ _ (𝟙_ E) _ h1E.exact =
      (λ_ (𝟙_ E)).hom := by
    have h := ExactPairing.rightDualIso_inv_whiskerRight_evaluation h1E.exact exactPairingUnit
    rw [ExactPairing.unit_evaluation, ← unitors_equal] at h
    exact h
  rw [huinv, ← leftUnitor_naturality]

private theorem doubleRightDual_tensor_whiskerRight_evaluation (E : Type u₁) [Category.{v₁} E]
    [MonoidalCategory E] [RightRigidCategory E] (X Y : E) :
    ((rightDualTensorIso (Yᘁ : E) (Xᘁ : E)).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ) ▷ (X ⊗ Y)ᘁ ≫
        ε_ ((X ⊗ Y)ᘁ : E) (((X ⊗ Y)ᘁ : E)ᘁ : E) =
      ((((Xᘁ : E)ᘁ : E) ⊗ ((Yᘁ : E)ᘁ : E)) ◁ (rightDualTensorIso X Y).hom) ≫
        ε_ ((Yᘁ : E) ⊗ (Xᘁ : E)) (((Xᘁ : E)ᘁ : E) ⊗ ((Yᘁ : E)ᘁ : E)) := by
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation]

/-- The bidual comparison natural isomorphism `F.mapDoubleRightDualNatIso` is monoidal for any
strong monoidal functor `F : C ⥤ D` between right rigid categories. -/
instance instIsMonoidalMapDoubleRightDualNatIso :
    F.mapDoubleRightDualNatIso.hom.IsMonoidal where
  unit := by
    let h1C : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    let h1D : HasRightDual (𝟙_ D) := RightRigidCategory.rightDual (𝟙_ D)
    let hF1 : HasRightDual (F.obj (𝟙_ C)) := RightRigidCategory.rightDual (F.obj (𝟙_ C))
    let uC := rightDualIso h1C.exact exactPairingUnit
    let uD := rightDualIso h1D.exact exactPairingUnit
    let eC : 𝟙_ C ⟶ ((𝟙_ C)ᘁ : C)ᘁ :=
      uC.inv ≫ @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _) h1C uC.hom
    let eD : 𝟙_ D ⟶ ((𝟙_ D)ᘁ : D)ᘁ :=
      uD.inv ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _) h1D uD.hom
    have key : (ε F ≫ F.map eC) ≫ (F.mapDoubleRightDualIso (𝟙_ C)).hom =
        eD ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual _) (@rightAdjointMate D _ _ _ _ h1D hF1 (ε F)) := by
      refine @ExactPairing.rightHom_ext D _ _ (F.obj (𝟙_ C))ᘁ _ _
        (RightRigidCategory.rightDual (F.obj (𝟙_ C))ᘁ).exact _ _ ?_
      simp only [comp_whiskerRight, Category.assoc]
      rw [mapDoubleRightDualIso_hom_whiskerRight_evaluation (F := F) (𝟙_ C),
        ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        μ_natural_left_assoc F eC (𝟙_ C)ᘁ, ← F.map_comp_assoc,
        doubleRightDual_unit_whiskerRight_evaluation C, F.map_comp, Category.assoc]
      have hlu : ε F ▷ F.obj (𝟙_ C)ᘁ ≫ μ F (𝟙_ C) (𝟙_ C)ᘁ ≫ F.map (λ_ (𝟙_ C)ᘁ).hom =
          (λ_ (F.obj (𝟙_ C)ᘁ)).hom := (Functor.LaxMonoidal.left_unitality F (𝟙_ C)ᘁ).symm
      rw [reassoc_of% hlu]
      rw [@rightAdjointMate_comp_evaluation D _ _ _ _
          (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)
          (@rightAdjointMate D _ _ _ _ h1D hF1 (ε F)),
        ← whisker_exchange_assoc, doubleRightDual_unit_whiskerRight_evaluation D,
        leftUnitor_naturality_assoc, leftUnitor_naturality_assoc]
      congr 1
      simpa [Category.assoc] using mapRightDualIso_unit_comp F
    have hL : ε (doubleRightDualFunctor C ⋙ F) ≫ F.mapDoubleRightDualNatIso.hom.app (𝟙_ C) =
        (ε F ≫ F.map eC) ≫ (F.mapDoubleRightDualIso (𝟙_ C)).hom := by
      rw [Functor.LaxMonoidal.comp_ε, mapDoubleRightDualNatIso_hom_app,
        doubleRightDualFunctor_ε_eq_rightAdjointMate C]
      rfl
    have hR : ε (F ⋙ doubleRightDualFunctor D) =
        eD ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual _) (@rightAdjointMate D _ _ _ _ h1D hF1 (ε F)) := by
      rw [Functor.LaxMonoidal.comp_ε, doubleRightDualFunctor_map,
        doubleRightDualFunctor_ε_eq_rightAdjointMate D]
      rfl
    exact hL.trans (key.trans hR.symm)
  tensor X Y := by
    let mC : (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) ⟶ (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ
    let mD : ((((F.obj X)ᘁ : D)ᘁ : D) ⊗ (((F.obj Y)ᘁ : D)ᘁ : D)) ⟶
        (((F.obj X ⊗ F.obj Y)ᘁ : D)ᘁ : D) :=
      (rightDualTensorIso ((F.obj Y)ᘁ : D) ((F.obj X)ᘁ : D)).inv ≫
        ((rightDualTensorIso (F.obj X) (F.obj Y)).hom)ᘁ
    have key : (μ F ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ F.map mC) ≫
          (F.mapDoubleRightDualIso (X ⊗ Y)).hom =
        ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
          mD ≫ (μ F X Y)ᘁᘁ := by
      refine @ExactPairing.rightHom_ext D _ _ (F.obj (X ⊗ Y))ᘁ _ _
        (RightRigidCategory.rightDual (F.obj (X ⊗ Y))ᘁ).exact _ _ ?_
      simp only [comp_whiskerRight, Category.assoc]
      rw [mapDoubleRightDualIso_hom_whiskerRight_evaluation (F := F) (X ⊗ Y),
        ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        μ_natural_left_assoc F mC (X ⊗ Y)ᘁ, ← F.map_comp_assoc,
        doubleRightDual_tensor_whiskerRight_evaluation C X Y,
        F.map_comp, Category.assoc, ← μ_natural_right_assoc, whisker_exchange_assoc]
      rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
      have hR : ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ▷
            (F.obj (X ⊗ Y))ᘁ ≫
          mD ▷ (F.obj (X ⊗ Y))ᘁ ≫
          (((F.obj X ⊗ F.obj Y)ᘁ : D)ᘁ : D) ◁ ((μ F X Y)ᘁ) ≫
            ε_ ((F.obj X ⊗ F.obj Y)ᘁ : D) (((F.obj X ⊗ F.obj Y)ᘁ : D)ᘁ : D) =
        (F.obj ((Xᘁ : C)ᘁ : C) ⊗ F.obj ((Yᘁ : C)ᘁ : C)) ◁ ((μ F X Y)ᘁ) ≫
          ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ▷
            (F.obj X ⊗ F.obj Y)ᘁ ≫
          mD ▷ (F.obj X ⊗ F.obj Y)ᘁ ≫
            ε_ ((F.obj X ⊗ F.obj Y)ᘁ : D) (((F.obj X ⊗ F.obj Y)ᘁ : D)ᘁ : D) := by
        rw [← whisker_exchange_assoc mD ((μ F X Y)ᘁ), ← whisker_exchange_assoc _ ((μ F X Y)ᘁ)]
      rw [hR, doubleRightDual_tensor_whiskerRight_evaluation D (F.obj X) (F.obj Y),
        ← whisker_exchange_assoc]
      have hcomp := congrArg ((F.obj ((Xᘁ : C)ᘁ : C) ⊗ F.obj ((Yᘁ : C)ᘁ : C)) ◁ ·)
        (mapRightDualIso_tensor_comp F X Y)
      simp only [MonoidalCategory.whiskerLeft_comp] at hcomp
      rw [← reassoc_of% hcomp]
      congr 2
      rw [← cancel_epi ((F.obj ((Xᘁ : C)ᘁ : C) ⊗ F.obj ((Yᘁ : C)ᘁ : C)) ◁ μ F Yᘁ Xᘁ),
        ← MonoidalCategory.whiskerLeft_comp_assoc, μ_δ, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      have hX := mapDoubleRightDualIso_hom_whiskerRight_evaluation (F := F) X
      have hY := mapDoubleRightDualIso_hom_whiskerRight_evaluation (F := F) Y
      have hX' : F.obj ((Xᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso X).hom ≫
          (F.mapDoubleRightDualIso X).hom ▷ (F.obj X)ᘁ ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ =
          μ F ((Xᘁ : C)ᘁ : C) Xᘁ ≫ F.map (ε_ Xᘁ ((Xᘁ : C)ᘁ : C)) ≫ η F := by
        rw [hX, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      have hY' : F.obj ((Yᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso Y).hom ≫
          (F.mapDoubleRightDualIso Y).hom ▷ (F.obj Y)ᘁ ≫ ε_ (F.obj Y)ᘁ (F.obj Y)ᘁᘁ =
          μ F ((Yᘁ : C)ᘁ : C) Yᘁ ≫ F.map (ε_ Yᘁ ((Yᘁ : C)ᘁ : C)) ≫ η F := by
        rw [hY, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rw [tensor_evaluation_explicit Yᘁ Xᘁ ((Yᘁ : C)ᘁ : C) ((Xᘁ : C)ᘁ : C),
        tensor_evaluation_explicit (F.obj Y)ᘁ (F.obj X)ᘁ
          (((F.obj Y)ᘁ : D)ᘁ : D) (((F.obj X)ᘁ : D)ᘁ : D)]
      simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, Category.assoc, μ_δ_assoc]
      rw [Functor.LaxMonoidal.associativity_assoc F ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) (Yᘁ ⊗ Xᘁ),
        μ_δ_assoc, associator_naturality_right_assoc]
      have hassoc : F.obj ((Yᘁ : C)ᘁ : C) ◁ μ F Yᘁ Xᘁ ≫ μ F ((Yᘁ : C)ᘁ : C) (Yᘁ ⊗ Xᘁ) ≫
            F.map (α_ ((Yᘁ : C)ᘁ : C) Yᘁ Xᘁ).inv =
          (α_ (F.obj ((Yᘁ : C)ᘁ : C)) (F.obj Yᘁ) (F.obj Xᘁ)).inv ≫
            μ F ((Yᘁ : C)ᘁ : C) Yᘁ ▷ F.obj Xᘁ ≫ μ F (((Yᘁ : C)ᘁ : C) ⊗ Yᘁ) Xᘁ :=
        Functor.LaxMonoidal.associativity_inv F ((Yᘁ : C)ᘁ : C) Yᘁ Xᘁ
      have hassocW := congrArg (F.obj ((Xᘁ : C)ᘁ : C) ◁ ·) hassoc
      simp only [MonoidalCategory.whiskerLeft_comp] at hassocW
      rw [reassoc_of% hassocW]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj ((Xᘁ : C)ᘁ : C))
          (μ F (((Yᘁ : C)ᘁ : C) ⊗ Yᘁ) Xᘁ),
        μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      have hmid : μ F ((Yᘁ : C)ᘁ : C) Yᘁ ▷ F.obj Xᘁ ≫ F.map (ε_ Yᘁ ((Yᘁ : C)ᘁ : C)) ▷ F.obj Xᘁ ≫
            μ F (𝟙_ C) Xᘁ ≫ F.map (λ_ Xᘁ).hom =
          (F.obj ((Yᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso Y).hom ≫
            (F.mapDoubleRightDualIso Y).hom ▷ (F.obj Y)ᘁ ≫ ε_ (F.obj Y)ᘁ (F.obj Y)ᘁᘁ) ▷ F.obj Xᘁ ≫
            (λ_ (F.obj Xᘁ)).hom := by
        rw [hY', comp_whiskerRight_assoc, comp_whiskerRight_assoc,
          Functor.LaxMonoidal.left_unitality F Xᘁ, whiskerRight_η_ε_assoc]
      have hmidW := congrArg (F.obj ((Xᘁ : C)ᘁ : C) ◁ ·) hmid
      simp only [MonoidalCategory.whiskerLeft_comp] at hmidW
      rw [reassoc_of% hmidW, ← hX']
      let kY : F.obj ((Yᘁ : C)ᘁ : C) ⊗ F.obj Yᘁ ⟶ 𝟙_ D :=
        F.obj ((Yᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso Y).hom ≫
          (F.mapDoubleRightDualIso Y).hom ▷ (F.obj Y)ᘁ ≫ ε_ (F.obj Y)ᘁ (F.obj Y)ᘁᘁ
      have hmidX : (kY ▷ F.obj Xᘁ ≫ (λ_ (F.obj Xᘁ)).hom) ≫ (F.mapRightDualIso X).hom =
          ((F.obj ((Yᘁ : C)ᘁ : C) ⊗ F.obj Yᘁ) ◁ (F.mapRightDualIso X).hom ≫
            kY ▷ (F.obj X)ᘁ) ≫ (λ_ (F.obj X)ᘁ).hom := by
        rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc, Category.assoc]
      have hLHS : F.obj ((Xᘁ : C)ᘁ : C) ◁ kY ▷ F.obj Xᘁ ≫
            F.obj ((Xᘁ : C)ᘁ : C) ◁ (λ_ (F.obj Xᘁ)).hom ≫
            F.obj ((Xᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso X).hom ≫
            (F.mapDoubleRightDualIso X).hom ▷ (F.obj X)ᘁ ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ =
          F.obj ((Xᘁ : C)ᘁ : C) ◁ ((F.obj ((Yᘁ : C)ᘁ : C) ⊗ F.obj Yᘁ) ◁ (F.mapRightDualIso X).hom) ≫
            F.obj ((Xᘁ : C)ᘁ : C) ◁
              ((F.obj ((Yᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso Y).hom) ▷ (F.obj X)ᘁ) ≫
            F.obj ((Xᘁ : C)ᘁ : C) ◁ ((F.mapDoubleRightDualIso Y).hom ▷ (F.obj Y)ᘁ ▷ (F.obj X)ᘁ) ≫
            (F.mapDoubleRightDualIso X).hom ▷ ((((F.obj Y)ᘁ : D)ᘁ ⊗ (F.obj Y)ᘁ) ⊗ (F.obj X)ᘁ) ≫
            ((F.obj X)ᘁ : D)ᘁ ◁ (ε_ (F.obj Y)ᘁ (F.obj Y)ᘁᘁ ▷ (F.obj X)ᘁ) ≫
            ((F.obj X)ᘁ : D)ᘁ ◁ (λ_ (F.obj X)ᘁ).hom ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          hmidX]
        simp only [kY, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        congr 3
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
          MonoidalCategory.whiskerLeft_comp_assoc]
      change (α_ (F.obj ((Xᘁ : C)ᘁ : C)) (F.obj ((Yᘁ : C)ᘁ : C)) (F.obj Yᘁ ⊗ F.obj Xᘁ)).hom ≫
          F.obj ((Xᘁ : C)ᘁ : C) ◁ (α_ (F.obj ((Yᘁ : C)ᘁ : C)) (F.obj Yᘁ) (F.obj Xᘁ)).inv ≫
          F.obj ((Xᘁ : C)ᘁ : C) ◁ kY ▷ F.obj Xᘁ ≫
          F.obj ((Xᘁ : C)ᘁ : C) ◁ (λ_ (F.obj Xᘁ)).hom ≫
          F.obj ((Xᘁ : C)ᘁ : C) ◁ (F.mapRightDualIso X).hom ≫
          (F.mapDoubleRightDualIso X).hom ▷ (F.obj X)ᘁ ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ = _
      rw [hLHS]
      simp only [tensorHom_def', comp_whiskerRight_assoc,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      monoidal
    have hL : μ (doubleRightDualFunctor C ⋙ F) X Y ≫ F.mapDoubleRightDualNatIso.hom.app (X ⊗ Y) =
        (μ F ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ F.map mC) ≫
          (F.mapDoubleRightDualIso (X ⊗ Y)).hom := by
      rw [Functor.LaxMonoidal.comp_μ, mapDoubleRightDualNatIso_hom_app,
        doubleRightDualFunctor_μ C X Y]
      rfl
    have hR : (F.mapDoubleRightDualNatIso.hom.app X ⊗ₘ F.mapDoubleRightDualNatIso.hom.app Y) ≫
          μ (F ⋙ doubleRightDualFunctor D) X Y =
        ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
          mD ≫ (μ F X Y)ᘁᘁ := by
      rw [Functor.LaxMonoidal.comp_μ, mapDoubleRightDualNatIso_hom_app,
        mapDoubleRightDualNatIso_hom_app, doubleRightDualFunctor_map,
        doubleRightDualFunctor_μ D (F.obj X) (F.obj Y)]
      rfl
    exact hL.trans (key.trans hR.symm)

end CategoryTheory.Functor

namespace TauCeti.PivotalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
variable (E : C ≌ D) [E.functor.Monoidal]

/-- The pulled-back pivotal natural isomorphism `𝟭 C ≅ doubleRightDualFunctor C` obtained from a
pivotal structure on `D` along a strong monoidal equivalence `E : C ≌ D`. -/
noncomputable def pivotalIsoOfMonoidalEquivalence : 𝟭 C ≅ doubleRightDualFunctor C :=
  NatIso.ofComponents
    (fun X ↦ E.fullyFaithfulFunctor.preimageIso
      (pivotalIsoApp (E.functor.obj X) ≪≫ (E.functor.mapDoubleRightDualIso X).symm))
    fun {X Y} f ↦ E.functor.map_injective <| by
      change E.functor.map (f ≫ E.fullyFaithfulFunctor.preimage
          (pivotalIsoApp (E.functor.obj Y) ≪≫ (E.functor.mapDoubleRightDualIso Y).symm).hom) =
        E.functor.map (E.fullyFaithfulFunctor.preimage
          (pivotalIsoApp (E.functor.obj X) ≪≫ (E.functor.mapDoubleRightDualIso X).symm).hom ≫
            fᘁᘁ)
      simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
        Category.assoc]
      rw [← cancel_mono (E.functor.mapDoubleRightDualIso Y).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Functor.mapDoubleRightDualIso_hom_naturality]
      rw [Iso.inv_hom_id_assoc]
      exact pivotalIsoApp_hom_naturality (E.functor.map f)

@[simp]
theorem map_pivotalIsoOfMonoidalEquivalence_hom_app (X : C) :
    E.functor.map ((pivotalIsoOfMonoidalEquivalence E).hom.app X) =
      (pivotalIsoApp (E.functor.obj X)).hom ≫ (E.functor.mapDoubleRightDualIso X).inv := by
  change E.functor.map (E.fullyFaithfulFunctor.preimage
      (pivotalIsoApp (E.functor.obj X) ≪≫ (E.functor.mapDoubleRightDualIso X).symm).hom) = _
  rw [Functor.FullyFaithful.map_preimage]
  rfl

/-- Monoidality of the pulled-back pivotal natural isomorphism. -/
instance instIsMonoidalPivotalIsoOfMonoidalEquivalence :
    (pivotalIsoOfMonoidalEquivalence E).hom.IsMonoidal where
  unit := E.functor.map_injective <| by
    have h1 : E.functor.map (ε (𝟭 C) ≫ (pivotalIsoOfMonoidalEquivalence E).hom.app (𝟙_ C)) =
        (pivotalIsoApp (E.functor.obj (𝟙_ C))).hom ≫
          (E.functor.mapDoubleRightDualIso (𝟙_ C)).inv := by
      rw [Functor.LaxMonoidal.id_ε, Category.id_comp, map_pivotalIsoOfMonoidalEquivalence_hom_app]
    let h1C : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    let h1D : HasRightDual (𝟙_ D) := RightRigidCategory.rightDual (𝟙_ D)
    let hF1 : HasRightDual (E.functor.obj (𝟙_ C)) :=
      RightRigidCategory.rightDual (E.functor.obj (𝟙_ C))
    let uC := rightDualIso h1C.exact exactPairingUnit
    let uD := rightDualIso h1D.exact exactPairingUnit
    let eC : 𝟙_ C ⟶ ((𝟙_ C)ᘁ : C)ᘁ :=
      uC.inv ≫ @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _) h1C uC.hom
    let eD : 𝟙_ D ⟶ ((𝟙_ D)ᘁ : D)ᘁ :=
      uD.inv ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _) h1D uD.hom
    have heC : ε (doubleRightDualFunctor C) = eC := doubleRightDualFunctor_ε_eq_rightAdjointMate C
    have heD : ε (doubleRightDualFunctor D) = eD := doubleRightDualFunctor_ε_eq_rightAdjointMate D
    have hunit : ε E.functor ≫ E.functor.map eC ≫
          (E.functor.mapDoubleRightDualIso (𝟙_ C)).hom =
        eD ≫ @rightAdjointMate D _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual _) (@rightAdjointMate D _ _ _ _ h1D hF1 (ε E.functor)) := by
      have h := NatTrans.IsMonoidal.unit (τ := E.functor.mapDoubleRightDualNatIso.hom)
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
        Functor.mapDoubleRightDualNatIso_hom_app, doubleRightDualFunctor_map, heC, heD] at h
      exact (Category.assoc _ _ _).symm.trans h
    have key : (pivotalIsoApp (E.functor.obj (𝟙_ C))).hom ≫
        (E.functor.mapDoubleRightDualIso (𝟙_ C)).inv = E.functor.map eC := by
      rw [← cancel_epi (ε E.functor),
        ← cancel_mono (E.functor.mapDoubleRightDualIso (𝟙_ C)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hnat := pivotalIsoApp_hom_naturality (ε E.functor)
      have hunitP : (pivotalIsoApp (𝟙_ D)).hom = eD :=
        (pivotalIsoApp_unit_hom (C := D)).trans heD
      exact (hnat.trans (by rw [hunitP])).trans hunit.symm
    have hR : E.functor.map (ε (doubleRightDualFunctor C)) = E.functor.map eC := by
      rw [heC]
      rfl
    exact h1.trans (key.trans hR.symm)
  tensor X Y := E.functor.map_injective <| by
    have h1 : E.functor.map (μ (𝟭 C) X Y ≫ (pivotalIsoOfMonoidalEquivalence E).hom.app (X ⊗ Y)) =
        (pivotalIsoApp (E.functor.obj (X ⊗ Y))).hom ≫
          (E.functor.mapDoubleRightDualIso (X ⊗ Y)).inv := by
      rw [Functor.LaxMonoidal.id_μ, Category.id_comp, map_pivotalIsoOfMonoidalEquivalence_hom_app]
    let φX : X ⟶ ((Xᘁ : C)ᘁ : C) := (pivotalIsoOfMonoidalEquivalence E).hom.app X
    let φY : Y ⟶ ((Yᘁ : C)ᘁ : C) := (pivotalIsoOfMonoidalEquivalence E).hom.app Y
    let mC : (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) ⟶ (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ
    let mD : ((((E.functor.obj X)ᘁ : D)ᘁ : D) ⊗ (((E.functor.obj Y)ᘁ : D)ᘁ : D)) ⟶
        (((E.functor.obj X ⊗ E.functor.obj Y)ᘁ : D)ᘁ : D) :=
      (rightDualTensorIso ((E.functor.obj Y)ᘁ : D) ((E.functor.obj X)ᘁ : D)).inv ≫
        ((rightDualTensorIso (E.functor.obj X) (E.functor.obj Y)).hom)ᘁ
    have hmC : μ (doubleRightDualFunctor C) X Y = mC := doubleRightDualFunctor_μ C X Y
    have hmD : μ (doubleRightDualFunctor D) (E.functor.obj X) (E.functor.obj Y) = mD :=
      doubleRightDualFunctor_μ D (E.functor.obj X) (E.functor.obj Y)
    have hten : μ E.functor ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ E.functor.map mC ≫
          (E.functor.mapDoubleRightDualIso (X ⊗ Y)).hom =
        ((E.functor.mapDoubleRightDualIso X).hom ⊗ₘ (E.functor.mapDoubleRightDualIso Y).hom) ≫
          mD ≫ (μ E.functor X Y)ᘁᘁ := by
      have h := NatTrans.IsMonoidal.tensor (τ := E.functor.mapDoubleRightDualNatIso.hom) X Y
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
        Functor.mapDoubleRightDualNatIso_hom_app, Functor.mapDoubleRightDualNatIso_hom_app,
        Functor.mapDoubleRightDualNatIso_hom_app, doubleRightDualFunctor_map, hmC, hmD] at h
      exact (Category.assoc _ _ _).symm.trans h
    have key : (pivotalIsoApp (E.functor.obj (X ⊗ Y))).hom ≫
        (E.functor.mapDoubleRightDualIso (X ⊗ Y)).inv =
        E.functor.map ((φX ⊗ₘ φY) ≫ mC) := by
      rw [← cancel_epi (μ E.functor X Y),
        ← cancel_mono (E.functor.mapDoubleRightDualIso (X ⊗ Y)).hom]
      simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hnat := pivotalIsoApp_hom_naturality (μ E.functor X Y)
      have htenP : (pivotalIsoApp (E.functor.obj X ⊗ E.functor.obj Y)).hom =
          ((pivotalIsoApp (E.functor.obj X)).hom ⊗ₘ (pivotalIsoApp (E.functor.obj Y)).hom) ≫ mD :=
        (pivotalIsoApp_tensor_hom (E.functor.obj X) (E.functor.obj Y)).trans
          (congrArg (_ ≫ ·) hmD)
      calc μ E.functor X Y ≫ (pivotalIsoApp (E.functor.obj (X ⊗ Y))).hom
          = (pivotalIsoApp (E.functor.obj X ⊗ E.functor.obj Y)).hom ≫ (μ E.functor X Y)ᘁᘁ := hnat
        _ = ((pivotalIsoApp (E.functor.obj X)).hom ⊗ₘ (pivotalIsoApp (E.functor.obj Y)).hom) ≫
              mD ≫ (μ E.functor X Y)ᘁᘁ := by rw [htenP, Category.assoc]
        _ = (((pivotalIsoApp (E.functor.obj X)).hom ≫ (E.functor.mapDoubleRightDualIso X).inv) ⊗ₘ
              ((pivotalIsoApp (E.functor.obj Y)).hom ≫ (E.functor.mapDoubleRightDualIso Y).inv)) ≫
              ((E.functor.mapDoubleRightDualIso X).hom ⊗ₘ (E.functor.mapDoubleRightDualIso Y).hom) ≫
              mD ≫ (μ E.functor X Y)ᘁᘁ := by
            rw [tensorHom_comp_tensorHom_assoc]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (E.functor.map φX ⊗ₘ E.functor.map φY) ≫
              μ E.functor ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ E.functor.map mC ≫
              (E.functor.mapDoubleRightDualIso (X ⊗ Y)).hom := by
            rw [← map_pivotalIsoOfMonoidalEquivalence_hom_app,
              ← map_pivotalIsoOfMonoidalEquivalence_hom_app]
            exact congrArg (_ ≫ ·) hten.symm
        _ = μ E.functor X Y ≫ E.functor.map (φX ⊗ₘ φY) ≫ E.functor.map mC ≫
              (E.functor.mapDoubleRightDualIso (X ⊗ Y)).hom := by
            rw [← μ_natural_assoc]
    have hR : E.functor.map (((pivotalIsoOfMonoidalEquivalence E).hom.app X ⊗ₘ
          (pivotalIsoOfMonoidalEquivalence E).hom.app Y) ≫ μ (doubleRightDualFunctor C) X Y) =
        E.functor.map ((φX ⊗ₘ φY) ≫ mC) := by
      rw [hmC]
      rfl
    exact h1.trans (key.trans hR.symm)

/-- Pullback of a pivotal structure along a strong monoidal equivalence `E : C ≌ D` between rigid
categories. Deliberately not an `instance` to avoid pivotal-structure diamonds. -/
@[instance_reducible]
noncomputable def ofMonoidalEquivalence : PivotalCategory C where
  pivotalIso := pivotalIsoOfMonoidalEquivalence E
  pivotalIso_isMonoidal := instIsMonoidalPivotalIsoOfMonoidalEquivalence E

/-- With the pulled-back pivotal structure `PivotalCategory.ofMonoidalEquivalence E`, the forward
functor `E.functor` is pivotal. -/
theorem isPivotal_ofMonoidalEquivalence :
    @Functor.IsPivotal C _ _ D _ _ _ (ofMonoidalEquivalence E) _ _ E.functor _ := by
  let _ : PivotalCategory C := ofMonoidalEquivalence E
  rw [Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  intro X
  rw [← pivotalIso_hom_app]
  change E.functor.map ((pivotalIsoOfMonoidalEquivalence E).hom.app X) ≫
      (E.functor.mapDoubleRightDualIso X).hom = (pivotalIsoApp (E.functor.obj X)).hom
  have hmap : E.functor.map ((pivotalIsoOfMonoidalEquivalence E).hom.app X) =
      (pivotalIsoApp (E.functor.obj X)).hom ≫ (E.functor.mapDoubleRightDualIso X).inv :=
    map_pivotalIsoOfMonoidalEquivalence_hom_app E X
  exact (congrArg (· ≫ (E.functor.mapDoubleRightDualIso X).hom) hmap).trans
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The left dimension of `X : C` under `PivotalCategory.ofMonoidalEquivalence E` maps under
`E.functor` to the conjugated left dimension of `E.functor.obj X` in `D`. -/
theorem map_leftDim_ofMonoidalEquivalence (X : C) :
    E.functor.map (@leftDim C _ _ _ (ofMonoidalEquivalence E) X) =
      η E.functor ≫ leftDim (E.functor.obj X) ≫ ε E.functor := by
  let _ : PivotalCategory C := ofMonoidalEquivalence E
  have _ : E.functor.IsPivotal := isPivotal_ofMonoidalEquivalence E
  rw [Functor.leftDim_map E.functor X]
  simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.η_ε, Category.comp_id]

/-- When `E.functor` is `R`-linear and `leftDim (E.functor.obj X) = c • 𝟙 (𝟙_ D)`, the pulled-back
left dimension of `X` equals `c • 𝟙 (𝟙_ C)`. -/
theorem leftDim_ofMonoidalEquivalence_eq_smul {R : Type*} [Semiring R] [Preadditive C]
    [Preadditive D] [Linear R C] [Linear R D] [E.functor.Linear R] (X : C) (c : R)
    (h : leftDim (E.functor.obj X) = c • 𝟙 (𝟙_ D)) :
    @leftDim C _ _ _ (ofMonoidalEquivalence E) X = c • 𝟙 (𝟙_ C) :=
  E.functor.map_injective <| by
    rw [map_leftDim_ofMonoidalEquivalence, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.η_ε, E.functor.map_smul, E.functor.map_id]

end TauCeti.PivotalCategory

end PivotalPullback

/-! ### Part 2: Grothendieck ring equivalence, FP-dimension invariance, automatic pivotality,
Frobenius–Schur invariance, and Shimizu's theorem -/

section GrothendieckAndFrobeniusPerron

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w₂ w₃ v₁ v₂ u₁ u₂

namespace TauCeti

namespace SplitK0

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] [HasBinaryBiproducts D] [EssentiallySmall.{w₂} D]

/-- Ring isomorphism `SplitK0 C ≃+* SplitK0 D` induced by an additive strong monoidal equivalence
`E : C ≌ D`, sending `SplitK0.of X` to `SplitK0.of (E.functor.obj X)`. -/
noncomputable def mapRingEquiv (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] :
    SplitK0 C ≃+* SplitK0 D :=
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  { toFun := mapRingHom E.functor
    invFun := mapRingHom E.inverse
    left_inv := fun x ↦ by
      have h : (mapRingHom E.inverse).comp (mapRingHom E.functor) = RingHom.id _ :=
        ringHom_ext fun X ↦ by
          simp only [RingHom.comp_apply, RingHom.id_apply, mapRingHom_of]
          exact of_congr (E.unitIso.app X).symm
      exact RingHom.congr_fun h x
    right_inv := fun y ↦ by
      have h : (mapRingHom E.functor).comp (mapRingHom E.inverse) = RingHom.id _ :=
        ringHom_ext fun Y ↦ by
          simp only [RingHom.comp_apply, RingHom.id_apply, mapRingHom_of]
          exact of_congr (E.counitIso.app Y)
      exact RingHom.congr_fun h y
    map_mul' := (mapRingHom E.functor).map_mul
    map_add' := (mapRingHom E.functor).map_add }

/-- Forward evaluation of `TauCeti.SplitK0.mapRingEquiv` on an object class. -/
@[simp, grind =]
theorem mapRingEquiv_of (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] (X : C) :
    mapRingEquiv E (of X : SplitK0 C) = of (E.functor.obj X) :=
  mapRingHom_of E.functor X

/-- Inverse evaluation of `TauCeti.SplitK0.mapRingEquiv` on an object class. -/
@[simp, grind =]
theorem mapRingEquiv_symm_of (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] (Y : D) :
    (mapRingEquiv E).symm (of Y : SplitK0 D) = of (E.inverse.obj Y) :=
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  mapRingHom_of E.inverse Y

/-- Underlying forward ring homomorphism of `TauCeti.SplitK0.mapRingEquiv`. -/
@[simp]
theorem mapRingEquiv_toRingHom (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] :
    (mapRingEquiv E : SplitK0 C →+* SplitK0 D) = mapRingHom E.functor :=
  (rfl)

/-- `TauCeti.SplitK0.mapRingEquiv` sends the simple basis element of `S` to the simple basis
element of `SimpleClasses.equiv E S`. -/
theorem mapRingEquiv_simpleBasis {C' : Type u₁} [Category.{v₁} C'] [Abelian C']
    [IsFiniteSemisimpleCategory C'] [EssentiallySmall.{w₁} C'] [MonoidalCategory C']
    [MonoidalPreadditive C'] {D' : Type u₂} [Category.{v₂} D'] [Abelian D']
    [IsFiniteSemisimpleCategory D'] [EssentiallySmall.{w₂} D'] [MonoidalCategory D']
    [MonoidalPreadditive D'] (E : C' ≌ D') [E.functor.Additive] [E.functor.Monoidal]
    (S : SimpleClasses C') :
    mapRingEquiv E (simpleBasis C' S) = simpleBasis D' (SimpleClasses.equiv E S) := by
  rw [simpleBasis_apply, simpleBasis_apply, mapRingEquiv_of]
  exact of_congr (SimpleClasses.equivApplyReprIso E S).symm

end SplitK0

/-- An additive strong monoidal equivalence between fusion categories over an algebraically closed
field `k` preserves the Frobenius–Perron character. -/
theorem SplitK0.frobeniusPerronChar_comp_mapRingEquiv (k : Type w₃) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w₁} C]
    [Finite (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{w₂} D]
    [Finite (SimpleClasses D)]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] :
    (SplitK0.frobeniusPerronChar.{w₂} k D).comp (SplitK0.mapRingEquiv E).toRingHom =
      SplitK0.frobeniusPerronChar.{w₁} k C := by
  apply SplitK0.eq_frobeniusPerronChar k
  intro S
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    SplitK0.mapRingEquiv_simpleBasis]
  exact (SplitK0.frobeniusPerronChar_simpleBasis_pos k (SimpleClasses.equiv E S)).le

/-- An additive strong monoidal equivalence `E : C ≌ D` between fusion categories over an
algebraically closed field `k` preserves Frobenius–Perron dimensions. -/
theorem frobeniusPerronDim_map_of_monoidalEquivalence (k : Type w₃) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w₁} C]
    [Finite (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{w₂} D]
    [Finite (SimpleClasses D)]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Monoidal] (X : C) :
    frobeniusPerronDim.{w₂} k (E.functor.obj X) = frobeniusPerronDim.{w₁} k X := by
  have h := congrArg (fun f : SplitK0 C →+* ℝ ↦ f (SplitK0.of X))
    (SplitK0.frobeniusPerronChar_comp_mapRingEquiv k E)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    SplitK0.mapRingEquiv_of, SplitK0.frobeniusPerronChar_of] using h

end TauCeti

end GrothendieckAndFrobeniusPerron

section PivotalFrobeniusSchurInvariance

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open TauCeti

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- Canonical tensor-power comparison `F.obj (tensorPow V n) ≅ tensorPow (F.obj V) n` for any
strong monoidal functor `F : C ⥤ D`. -/
noncomputable def mapTensorPowIso (V : C) : (n : ℕ) → F.obj (tensorPow V n) ≅ tensorPow (F.obj V) n
  | 0 => (Functor.Monoidal.εIso F).symm
  | n + 1 => (Functor.Monoidal.μIso F V (tensorPow V n)).symm ≪≫
      whiskerLeftIso (F.obj V) (mapTensorPowIso V n)

@[simp]
theorem mapTensorPowIso_zero_hom (V : C) :
    (F.mapTensorPowIso V 0).hom = η F := (rfl)

@[simp]
theorem mapTensorPowIso_zero_inv (V : C) :
    (F.mapTensorPowIso V 0).inv = ε F := (rfl)

theorem mapTensorPowIso_succ_hom (V : C) (n : ℕ) :
    (F.mapTensorPowIso V (n + 1)).hom =
      δ F V (tensorPow V n) ≫ F.obj V ◁ (F.mapTensorPowIso V n).hom := (rfl)

theorem mapTensorPowIso_succ_inv (V : C) (n : ℕ) :
    (F.mapTensorPowIso V (n + 1)).inv =
      F.obj V ◁ (F.mapTensorPowIso V n).inv ≫ μ F V (tensorPow V n) := (rfl)

private theorem mapTensorPowIso_comp_tensorPowSuccIso (V : C) (n : ℕ) :
    F.map (tensorPowSuccIso V n).hom ≫ (F.mapTensorPowIso V (n + 1)).hom =
      δ F (tensorPow V n) V ≫ (F.mapTensorPowIso V n).hom ▷ F.obj V ≫
        (tensorPowSuccIso (F.obj V) n).hom := by
  induction n with
  | zero =>
    rw [tensorPowSuccIso_zero_hom, tensorPowSuccIso_zero_hom, mapTensorPowIso_succ_hom,
      mapTensorPowIso_zero_hom, Functor.map_comp,
      Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Category.assoc]
    rw [← cancel_epi (μ F (𝟙_ C) V), ← Category.assoc, ← Category.assoc,
      Functor.Monoidal.μ_δ_assoc, ← Category.assoc, ← cancel_epi (ε F ▷ F.obj V)]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.left_unitality_assoc F V, Functor.Monoidal.μ_δ_assoc,
      whiskerLeft_ε_η, whiskerRight_ε_η_assoc]
    simp
  | succ n ih =>
    rw [tensorPowSuccIso_succ_hom, tensorPowSuccIso_succ_hom, mapTensorPowIso_succ_hom,
      mapTensorPowIso_succ_hom, Functor.map_comp, map_whiskerLeft]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    have hstep : F.obj V ◁ F.map (tensorPowSuccIso V n).hom ≫
          F.obj V ◁ (δ F V (tensorPow V n) ≫ F.obj V ◁ (F.mapTensorPowIso V n).hom) =
        F.obj V ◁ (δ F (tensorPow V n) V ≫ (F.mapTensorPowIso V n).hom ▷ F.obj V ≫
          (tensorPowSuccIso (F.obj V) n).hom) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← mapTensorPowIso_succ_hom, ih]
    rw [hstep]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← cancel_epi (μ F (V ⊗ tensorPow V n) V), Functor.Monoidal.μ_δ_assoc,
      ← cancel_epi (μ F V (tensorPow V n) ▷ F.obj V),
      Functor.LaxMonoidal.associativity_assoc F V (tensorPow V n) V,
      Functor.Monoidal.μ_δ_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ_assoc,
      associator_naturality_middle_assoc]

private theorem map_pivotalExactPairing_coevaluation [RigidCategory C] [PivotalCategory C]
    [RigidCategory D] [PivotalCategory D] [F.IsPivotal] (X : C) :
    ε F ≫ F.map (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X)) ≫ δ F Xᘁ X ≫
        (F.mapRightDualIso X).hom ▷ F.obj X =
      @coevaluation D _ _ (F.obj X)ᘁ (F.obj X) (pivotalExactPairing (F.obj X)) := by
  rw [pivotalExactPairing_coevaluation, pivotalExactPairing_coevaluation,
    Functor.map_comp, map_whiskerLeft]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  have hφinv : F.map (pivotalIsoApp X).inv =
      (F.mapDoubleRightDualIso X).hom ≫ (pivotalIsoApp (F.obj X)).inv := by
    have h := (isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom (F := F)).mp
      inferInstance X
    rw [← cancel_epi (F.map (pivotalIsoApp X).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id,
      ← Category.assoc, h, Iso.hom_inv_id]
  rw [hφinv, MonoidalCategory.whiskerLeft_comp_assoc,
    ← coevaluation_whiskerLeft_mapRightDualIso_inv_assoc (F := F) Xᘁ]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.mapDoubleRightDualIso_hom,
    Iso.inv_hom_id_assoc]
  rw [whisker_exchange, coevaluation_comp_rightAdjointMate_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

private theorem pivotalRotate_eq_explicit [RigidCategory C] [PivotalCategory C] {X Y : C}
    (f : 𝟙_ C ⟶ X ⊗ Y) :
    pivotalRotate f =
      @coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
        ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ f ≫ (α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) ▷ X := by
  rw [pivotalRotate_def]
  monoidal

private theorem pivotalRotate_map [RigidCategory C] [PivotalCategory C] [RigidCategory D]
    [PivotalCategory D] [F.IsPivotal] {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    pivotalRotate (ε F ≫ F.map f ≫ δ F X Y) =
      ε F ≫ F.map (pivotalRotate f) ≫ δ F Y X := by
  rw [pivotalRotate_eq_explicit, pivotalRotate_eq_explicit]
  have hcoe := map_pivotalExactPairing_coevaluation F X
  have hev := mapRightDualIso_hom_whiskerRight_evaluation (F := F) X
  have hcore :
      (F.mapRightDualIso X).hom ≫
          (ρ_ (F.obj X)ᘁ).inv ≫ (F.obj X)ᘁ ◁ (ε F ≫ F.map f ≫ δ F X Y) ≫
          (α_ (F.obj X)ᘁ (F.obj X) (F.obj Y)).inv ≫
          ε_ (F.obj X) (F.obj X)ᘁ ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom =
        F.map ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ f ≫ (α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) := by
    rw [rightUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hev]
    have hru : (ρ_ (F.obj Xᘁ)).inv ≫ F.obj Xᘁ ◁ ε F =
        F.map (ρ_ Xᘁ).inv ≫ δ F Xᘁ (𝟙_ C) := by
      rw [Functor.Monoidal.map_rightUnitor_inv]
      simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    have hnatf : δ F Xᘁ (𝟙_ C) ≫ F.obj Xᘁ ◁ F.map f = F.map (Xᘁ ◁ f) ≫ δ F Xᘁ (X ⊗ Y) := by
      rw [Functor.Monoidal.map_whiskerLeft]
      simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    have hassoc : δ F Xᘁ (X ⊗ Y) ≫ F.obj Xᘁ ◁ δ F X Y ≫
          (α_ (F.obj Xᘁ) (F.obj X) (F.obj Y)).inv =
        F.map (α_ Xᘁ X Y).inv ≫ δ F (Xᘁ ⊗ X) Y ≫ δ F Xᘁ X ▷ F.obj Y := by
      rw [Functor.Monoidal.map_associator_inv]
      simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
      rw [← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight, Category.comp_id]
    have hnatε : δ F (Xᘁ ⊗ X) Y ≫ F.map (ε_ X Xᘁ) ▷ F.obj Y =
        F.map (ε_ X Xᘁ ▷ Y) ≫ δ F (𝟙_ C) Y := by
      rw [Functor.Monoidal.map_whiskerRight]
      simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    have hlu : δ F (𝟙_ C) Y ≫ η F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom = F.map (λ_ Y).hom := by
      rw [← cancel_epi (μ F (𝟙_ C) Y), Functor.Monoidal.μ_δ_assoc,
        ← cancel_epi (ε F ▷ F.obj Y), ← Functor.LaxMonoidal.left_unitality F Y,
        ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp]
    rw [reassoc_of% hru, reassoc_of% hnatf, reassoc_of% hassoc]
    simp only [comp_whiskerRight_assoc]
    rw [← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp,
      reassoc_of% hnatε, hlu]
    simp only [Functor.map_comp]
  rw [← hcoe, Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, hcore]
  have hrhs : F.map (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
        ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ f ≫ (α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) ▷ X) ≫ δ F Y X =
      F.map (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X)) ≫
        δ F Xᘁ X ≫
        F.map ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ f ≫ (α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) ▷ F.obj X := by
    rw [F.map_comp, Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [hrhs]

end CategoryTheory.Functor

namespace TauCeti

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] [RigidCategory D] [PivotalCategory D] [Linear k D] [MonoidalLinear k D]

/-- A `k`-linear pivotal strong monoidal equivalence `E : C ≌ D` preserves all higher
Ng–Schauenburg Frobenius–Schur indicators `TauCeti.frobeniusSchurIndicator k V n`. -/
theorem frobeniusSchurIndicator_map_of_pivotalEquivalence (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear k] [E.functor.Monoidal] [E.functor.IsPivotal] (V : C) (n : ℕ+) :
    frobeniusSchurIndicator k (E.functor.obj V) n = frobeniusSchurIndicator k V n := by
  let m := n.natPred
  let e1 : (𝟙_ C ⟶ tensorPow V (m + 1)) ≃ₗ[k]
      (E.functor.obj (𝟙_ C) ⟶ E.functor.obj (tensorPow V (m + 1))) :=
    LinearEquiv.ofLinearMap (E.functor.mapLinearMap k)
      { toFun := E.fullyFaithfulFunctor.preimage
        map_add' := fun f g ↦ E.functor.map_injective (by simp)
        map_smul' := fun r f ↦ E.functor.map_injective (by simp) }
      (by ext f; exact E.fullyFaithfulFunctor.map_preimage f)
      (by ext f; exact E.fullyFaithfulFunctor.preimage_map f)
  let e2 : (E.functor.obj (𝟙_ C) ⟶ E.functor.obj (tensorPow V (m + 1))) ≃ₗ[k]
      (𝟙_ D ⟶ tensorPow (E.functor.obj V) (m + 1)) :=
    Linear.homCongr k (Functor.Monoidal.εIso E.functor).symm (E.functor.mapTensorPowIso V (m + 1))
  let L : (𝟙_ C ⟶ tensorPow V (m + 1)) ≃ₗ[k] (𝟙_ D ⟶ tensorPow (E.functor.obj V) (m + 1)) :=
    e1.trans e2
  have hL : ∀ f : 𝟙_ C ⟶ tensorPow V (m + 1),
      L (frobeniusSchurEnd k V m f) = frobeniusSchurEnd k (E.functor.obj V) m (L f) := by
    intro f
    have hLapp : ∀ g : 𝟙_ C ⟶ tensorPow V (m + 1),
        L g = ε E.functor ≫ E.functor.map g ≫ (E.functor.mapTensorPowIso V (m + 1)).hom :=
      fun g ↦ by
        simp [L, e1, e2, Linear.homCongr_apply]
    rw [hLapp, hLapp, coe_frobeniusSchurEnd, coe_frobeniusSchurEnd,
      frobeniusSchurRotate_def, frobeniusSchurRotate_def, E.functor.map_comp, Category.assoc,
      Functor.mapTensorPowIso_comp_tensorPowSuccIso,
      Functor.mapTensorPowIso_succ_hom]
    simp only [← Category.assoc]
    rw [Category.assoc (ε E.functor), ← Functor.pivotalRotate_map E.functor f]
    rw [Category.assoc (pivotalRotate _), ← Category.assoc (pivotalRotate _),
      ← pivotalRotate_comp_whiskerLeft]
    simp only [Category.assoc]
  have hconj : L.conj (frobeniusSchurEnd k V m) = frobeniusSchurEnd k (E.functor.obj V) m := by
    ext g
    simpa [LinearEquiv.conj_apply_apply] using hL (L.symm g)
  rw [show n = m.succPNat from (PNat.succPNat_natPred n).symm,
    frobeniusSchurIndicator_succPNat, frobeniusSchurIndicator_succPNat, ← hconj,
    LinearMap.trace_conj']

end TauCeti

end PivotalFrobeniusSchurInvariance

section FDRepComplexIsocategorical

open CategoryTheory MonoidalCategory TauCeti

universe v₁ v₂

namespace FDRep

variable {G : Type v₁} [Group G] {H : Type v₂} [Group H]

private theorem equivalence_functor_additive (E : FDRep ℂ G ≌ FDRep ℂ H) :
    E.functor.Additive := by
  let _ : Limits.PreservesBinaryBiproducts E.functor :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  exact Functor.additive_of_preservesBinaryBiproducts E.functor

/-- Grothendieck ring isomorphism `SplitK0 (FDRep ℂ G) ≃+* SplitK0 (FDRep ℂ H)` induced by a
strong monoidal equivalence, sending simple classes to simple classes and preserving
dimensions and second Frobenius–Schur indicators. -/
noncomputable def splitK0RingEquivOfMonoidalEquivalence (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Monoidal] :
    SplitK0 (FDRep ℂ G) ≃+* SplitK0 (FDRep ℂ H) :=
  have _ : E.functor.Additive := equivalence_functor_additive E
  SplitK0.mapRingEquiv E

@[simp]
theorem splitK0RingEquivOfMonoidalEquivalence_of (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Monoidal] (V : FDRep ℂ G) :
    splitK0RingEquivOfMonoidalEquivalence E (SplitK0.of V) = SplitK0.of (E.functor.obj V) := by
  have _ : E.functor.Additive := equivalence_functor_additive E
  exact SplitK0.mapRingEquiv_of E V

section FiniteGroups

variable [Finite G] [Finite H]

/-- Every strong monoidal equivalence `E : FDRep ℂ G ≌ FDRep ℂ H` between finite groups
preserves vector-space dimension `Module.finrank ℂ`. -/
theorem finrank_map_of_monoidalEquivalence (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Monoidal] (V : FDRep ℂ G) :
    Module.finrank ℂ (E.functor.obj V) = Module.finrank ℂ V := by
  have _ : E.functor.Additive := equivalence_functor_additive E
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hfp := TauCeti.frobeniusPerronDim_map_of_monoidalEquivalence.{v₁, v₂} ℂ E V
  rw [frobeniusPerronDim_eq_finrank, frobeniusPerronDim_eq_finrank] at hfp
  exact_mod_cast hfp

/-- **Automatic pivotality for complex finite-group representation categories**: every `ℂ`-linear
strong monoidal equivalence `E : FDRep ℂ G ≌ FDRep ℂ H` between finite groups is automatically
pivotal with respect to the standard spherical structures on `FDRep ℂ G` and `FDRep ℂ H`. -/
theorem isPivotal_of_monoidalEquivalence (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Linear ℂ] [E.functor.Monoidal] :
    E.functor.IsPivotal := by
  have hP : PivotalCategory.ofMonoidalEquivalence E = TauCeti.symmetricPivotalCategory := by
    apply eq_standardPivotal_of_leftDim_eq_frobeniusPerronDim
    intro X _
    have hdim : TauCeti.leftDim (E.functor.obj X) =
        (TauCeti.frobeniusPerronDim.{v₁} ℂ X : ℂ) • 𝟙 (𝟙_ (FDRep ℂ H)) := by
      have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
      rw [leftDim_eq_finrank_smul, finrank_map_of_monoidalEquivalence E X,
        frobeniusPerronDim_eq_finrank]
      simp
    exact PivotalCategory.leftDim_ofMonoidalEquivalence_eq_smul E X _ hdim
  have h := PivotalCategory.isPivotal_ofMonoidalEquivalence E
  rw [hP] at h
  exact h

/-- Every `ℂ`-linear strong monoidal equivalence `E : FDRep ℂ G ≌ FDRep ℂ H` between finite groups
preserves all higher Ng–Schauenburg Frobenius–Schur indicators `ν_n(V)`. -/
theorem frobeniusSchurIndicator_map_of_monoidalEquivalence (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Linear ℂ] [E.functor.Monoidal] (V : FDRep ℂ G) (n : ℕ+) :
    TauCeti.frobeniusSchurIndicator ℂ (E.functor.obj V) n =
      TauCeti.frobeniusSchurIndicator ℂ V n := by
  have _ : E.functor.Additive := equivalence_functor_additive E
  have _ : E.functor.IsPivotal := isPivotal_of_monoidalEquivalence E
  exact TauCeti.frobeniusSchurIndicator_map_of_pivotalEquivalence E V n

theorem splitK0RingEquivOfMonoidalEquivalence_simpleBasis (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Monoidal] (S : SimpleClasses (FDRep ℂ G)) :
    splitK0RingEquivOfMonoidalEquivalence E (SplitK0.simpleBasis (FDRep ℂ G) S) =
      SplitK0.simpleBasis (FDRep ℂ H) (SimpleClasses.equiv E S) := by
  have _ : E.functor.Additive := equivalence_functor_additive E
  exact SplitK0.mapRingEquiv_simpleBasis E S

private theorem sum_finrank_mul_character_eq_ite [DecidableEq G]
    [Fintype (SimpleClasses (FDRep ℂ G))] (g : G) :
    ∑ S : SimpleClasses (FDRep ℂ G),
        (Module.finrank ℂ S.repr : ℂ) * S.repr.character g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  have _ : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hirr : ∀ S : SimpleClasses (FDRep ℂ G), Representation.IsIrreducible S.repr.ρ :=
    fun S ↦ (FDRep.simple_iff_isIrreducible S.repr).mp S.2
  have hind : Pairwise fun S T : SimpleClasses (FDRep ℂ G) ↦
      IsEmpty (Representation.Equiv S.repr.ρ T.repr.ρ) := fun S T hne ↦
    ⟨fun φ ↦ hne ((SimpleClasses.eq_iff_nonempty_iso S T).mpr
      (TauCeti.nonempty_fdRepIso_iff.mpr ⟨φ⟩))⟩
  have hcol := @TauCeti.ClassFunction.card_conjClass_mul_sum_char_mul_char_inv ℂ G _ _ _ _ _
    (SimpleClasses (FDRep ℂ G)) _ (fun S ↦ S.repr.V) _ _ (fun S ↦ S.repr.ρ) hirr hind
    FDRep.card_simpleClasses_eq_card_conjClasses 1 g⁻¹
  have hconj : IsConj (1 : G) g⁻¹ ↔ g = 1 := by
    rw [isConj_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ inv_eq_one.mp (by simpa using hc), fun h ↦ ⟨1, by simp [h]⟩⟩
  have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    have hcarrier : (ConjClasses.mk (1 : G)).carrier = {1} := by
      ext x
      rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_iff]
      exact ⟨fun ⟨c, hc⟩ ↦ mul_left_cancel (a := c)
        (by simpa [mul_assoc] using congrArg (· * c) hc), fun h ↦ ⟨1, by simp [h]⟩⟩
    rw [hcarrier, Nat.card_unique]
  simp only [hcard1, Nat.cast_one, one_mul, inv_inv, hconj, Representation.char_one] at hcol
  simpa only [FDRep.character_ρ] using hcol

end FiniteGroups

section FintypeGroups

variable [Fintype G] [Fintype H]

/-- Every `ℂ`-linear strong monoidal equivalence `E : FDRep ℂ G ≌ FDRep ℂ H` between finite groups
preserves the classical second Frobenius–Schur indicator `FDRep.frobeniusSchurIndicator`. -/
theorem frobeniusSchurIndicator_two_map_of_monoidalEquivalence
    (E : FDRep ℂ G ≌ FDRep ℂ H) [E.functor.Linear ℂ] [E.functor.Monoidal]
    (V : FDRep ℂ G) :
    FDRep.frobeniusSchurIndicator (E.functor.obj V) = FDRep.frobeniusSchurIndicator V := by
  have _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have _ : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← frobeniusSchurIndicator_fdRep_two, ← frobeniusSchurIndicator_fdRep_two]
  exact frobeniusSchurIndicator_map_of_monoidalEquivalence E V 2

theorem splitK0RingEquivOfMonoidalEquivalence_frobeniusSchurIndicator_two
    (E : FDRep ℂ G ≌ FDRep ℂ H) [E.functor.Linear ℂ] [E.functor.Monoidal]
    (S : SimpleClasses (FDRep ℂ G)) :
    FDRep.frobeniusSchurIndicator (SimpleClasses.equiv E S).repr =
      FDRep.frobeniusSchurIndicator S.repr := by
  have _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have _ : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← frobeniusSchurIndicator_fdRep_two, ← frobeniusSchurIndicator_fdRep_two,
    TauCeti.frobeniusSchurIndicator_congr (k := ℂ) (V := (SimpleClasses.equiv E S).repr)
      (SimpleClasses.equivApplyReprIso E S) 2]
  exact frobeniusSchurIndicator_map_of_monoidalEquivalence E S.repr 2

/-! ### Shimizu's theorem on element order counts for isocategorical finite groups -/

/-- **Frobenius–Schur power-count identity**: for any finite group `G` and `n : ℕ+`, the sum
`∑_{S simple} dim(S) * ν_n(S)` equals `#{g ∈ G | g ^ (n : ℕ) = 1}` cast into `ℂ`. -/
theorem sum_finrank_mul_frobeniusSchurIndicator_eq_card_pow_eq_one [DecidableEq G]
    [Fintype (SimpleClasses (FDRep ℂ G))] (n : ℕ+) :
    ∑ S : SimpleClasses (FDRep ℂ G),
        (Module.finrank ℂ S.repr : ℂ) * TauCeti.frobeniusSchurIndicator ℂ S.repr n =
      ((Finset.univ.filter fun g : G ↦ g ^ (n : ℕ) = 1).card : ℂ) := by
  have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc
    ∑ S : SimpleClasses (FDRep ℂ G),
        (Module.finrank ℂ S.repr : ℂ) * TauCeti.frobeniusSchurIndicator ℂ S.repr n
      = ∑ S : SimpleClasses (FDRep ℂ G),
          (Nat.card G : ℂ)⁻¹ * ∑ g : G,
            (Module.finrank ℂ S.repr : ℂ) * S.repr.character (g ^ (n : ℕ)) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [frobeniusSchurIndicator_fdRep_of_charZero, mul_left_comm, Finset.mul_sum]
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G,
          ∑ S : SimpleClasses (FDRep ℂ G),
            (Module.finrank ℂ S.repr : ℂ) * S.repr.character (g ^ (n : ℕ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, if g ^ (n : ℕ) = 1 then (Nat.card G : ℂ) else 0 := by
        congr 1
        exact Finset.sum_congr rfl fun g _ ↦ sum_finrank_mul_character_eq_ite (g ^ (n : ℕ))
    _ = ((Finset.univ.filter fun g : G ↦ g ^ (n : ℕ) = 1).card : ℂ) := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [mul_left_comm, inv_mul_cancel₀ hG0, mul_one]

/-- **Shimizu's power-root count invariance**: if `G` and `H` are finite isocategorical groups over
`ℂ`, then for every `n : ℕ+`, `#{g ∈ G | g ^ (n : ℕ) = 1} = #{h ∈ H | h ^ (n : ℕ) = 1}`. -/
theorem card_pow_eq_one_eq_of_areIsocategorical [DecidableEq G] [DecidableEq H]
    (hGH : AreIsocategorical ℂ G H) (n : ℕ+) :
    (Finset.univ.filter fun g : G ↦ g ^ (n : ℕ) = 1).card =
      (Finset.univ.filter fun h : H ↦ h ^ (n : ℕ) = 1).card := by
  classical
  rcases (areIsocategorical_iff ℂ G H).mp hGH with ⟨E, _, ⟨_⟩⟩
  let _ : Fintype (SimpleClasses (FDRep ℂ G)) := Fintype.ofFinite _
  let _ : Fintype (SimpleClasses (FDRep ℂ H)) := Fintype.ofFinite _
  have hsum :
      ∑ S : SimpleClasses (FDRep ℂ G),
          (Module.finrank ℂ S.repr : ℂ) * TauCeti.frobeniusSchurIndicator ℂ S.repr n =
        ∑ T : SimpleClasses (FDRep ℂ H),
          (Module.finrank ℂ T.repr : ℂ) * TauCeti.frobeniusSchurIndicator ℂ T.repr n := by
    refine Fintype.sum_equiv (SimpleClasses.equiv E) _ _ fun S ↦ ?_
    have hiso := SimpleClasses.equivApplyReprIso E S
    have hdim : Module.finrank ℂ (SimpleClasses.equiv E S).repr = Module.finrank ℂ S.repr :=
      (FDRep.isoToLinearEquiv hiso).finrank_eq.trans (finrank_map_of_monoidalEquivalence E S.repr)
    have hnu : TauCeti.frobeniusSchurIndicator ℂ (SimpleClasses.equiv E S).repr n =
        TauCeti.frobeniusSchurIndicator ℂ S.repr n :=
      (TauCeti.frobeniusSchurIndicator_congr (k := ℂ) (V := (SimpleClasses.equiv E S).repr)
          hiso n).trans
        (frobeniusSchurIndicator_map_of_monoidalEquivalence E S.repr n)
    rw [hdim, hnu]
  rw [sum_finrank_mul_frobeniusSchurIndicator_eq_card_pow_eq_one,
    sum_finrank_mul_frobeniusSchurIndicator_eq_card_pow_eq_one] at hsum
  exact_mod_cast hsum

private theorem sum_divisors_card_orderOf_eq_card_pow_eq_one [DecidableEq G]
    {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((Finset.univ.filter fun g : G ↦ orderOf g = d).card : ℤ) =
      ((Finset.univ.filter fun g : G ↦ g ^ n = 1).card : ℤ) := by
  norm_cast
  rw [← Finset.card_biUnion]
  · congr 1
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Nat.mem_divisors]
    constructor
    · rintro ⟨d, ⟨hd, _⟩, hord⟩
      rw [← hord] at hd
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    · intro hpow
      exact ⟨orderOf g, ⟨orderOf_dvd_iff_pow_eq_one.mpr hpow, hn.ne'⟩, rfl⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint (Finset.univ.filter fun g : G ↦ orderOf g = d₁)
      (Finset.univ.filter fun g : G ↦ orderOf g = d₂)
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)

/-- **Shimizu's theorem**: if `G` and `H` are finite isocategorical groups over `ℂ`, then `G` and
`H` have the same number of elements of every order `n : ℕ`. -/
theorem card_orderOf_eq_of_areIsocategorical (hGH : AreIsocategorical ℂ G H) (n : ℕ) :
    (Finset.univ.filter fun g : G ↦ orderOf g = n).card =
      (Finset.univ.filter fun h : H ↦ orderOf h = n).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hG : ∀ g : G, orderOf g ≠ 0 := fun g ↦ (orderOf_pos g).ne'
    have hH : ∀ h : H, orderOf h ≠ 0 := fun h ↦ (orderOf_pos h).ne'
    simp [hG, hH]
  · have hinvG := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp
      (fun m hm ↦ sum_divisors_card_orderOf_eq_card_pow_eq_one (G := G) hm) n hn
    have hinvH := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp
      (fun m hm ↦ sum_divisors_card_orderOf_eq_card_pow_eq_one (G := H) hm) n hn
    have hfg : ((Finset.univ.filter fun g : G ↦ orderOf g = n).card : ℤ) =
        ((Finset.univ.filter fun h : H ↦ orderOf h = n).card : ℤ) := by
      rw [← hinvG, ← hinvH]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2 : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      have hpow : ((Finset.univ.filter fun g : G ↦ g ^ x.2 = 1).card : ℤ) =
          ((Finset.univ.filter fun h : H ↦ h ^ x.2 = 1).card : ℤ) := by
        exact_mod_cast card_pow_eq_one_eq_of_areIsocategorical hGH ⟨x.2, hx2⟩
      rw [hpow]
    exact_mod_cast hfg

end FintypeGroups

end FDRep

end FDRepComplexIsocategorical

