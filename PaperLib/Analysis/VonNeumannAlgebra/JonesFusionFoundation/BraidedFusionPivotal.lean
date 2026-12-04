/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Existence
public import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
import TauCeti.CategoryTheory.Semisimple.CatCenter

/-!
# Radford Quadruple-Dual Monoidality and Pivotal-Free ENO Positive Spherical Structure

This module establishes two foundational results for braided fusion categories over `ℂ` under
standard Lean axioms:

1. **Radford quadruple-dual monoidal natural isomorphism**: in any braided right rigid monoidal
   category, the composite `radfordQuadDualIso X : X ≅ Xᘁᘁᘁᘁ` defined from the Drinfeld
   isomorphism `u_X ≫ ((u_{Xᘁ})⁻¹)ᘁ` cancels the double-braiding obstruction and forms a
   monoidal natural isomorphism `𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C`.
2. **Pivotal-free intrinsic squared norm and ENO canonical positive spherical pivotal structure**:
   in any complex fusion category (without an ambient pivotal structure), the intrinsic squared
   norm `intrinsicSqNorm X = tr_L(g⁻¹) * tr_R(g)` of a simple object `X` is independent of the
   choice of isomorphism `g : X ≅ Xᘁᘁ` and equals `1` on invertible simple objects. Every
   braided complex fusion category satisfying `IsIntrinsicallyPseudoUnitary C` — and in
   particular every pointed braided complex fusion category — admits a unique positive spherical
   pivotal structure with left dimensions equal to Frobenius–Perron dimensions.

## Main declarations

* `PaperLib.CategoryTheory.radfordQuadDualIso`, `PaperLib.CategoryTheory.radfordQuadDualNatIso`,
  `PaperLib.CategoryTheory.instIsMonoidalRadfordQuadDualNatIso`: Radford's quadruple-dual monoidal
  natural isomorphism in a braided right rigid category.
* `PaperLib.CategoryTheory.nonempty_iso_doubleRightDual_of_simple`,
  `PaperLib.CategoryTheory.intrinsicSqNorm`, `PaperLib.CategoryTheory.intrinsicSqNorm_eq_of_iso`,
  `PaperLib.CategoryTheory.intrinsicSqNorm_eq_one_of_isInvertibleSimpleClass`,
* `PaperLib.CategoryTheory.IsIntrinsicallyPseudoUnitary`,
  `PaperLib.CategoryTheory.isPseudoUnitary_iff_isIntrinsicallyPseudoUnitary`: pivotal-free
  intrinsic pseudo-unitarity and equivalence with pivotal pseudo-unitarity.
* Canonical positive spherical pivotal structures (`existsUnique_positive_spherical_*`) for
  braided intrinsically pseudo-unitary, pointed braided, and pseudo-unitary fusion categories.
-/

public section

noncomputable section

open CategoryTheory Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject

namespace PaperLib.CategoryTheory

universe w v u

/-! ### 1. Radford Quadruple-Dual Monoidal Natural Isomorphism -/

section RadfordQuadDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The Radford quadruple-dual isomorphism `X ≅ Xᘁᘁᘁᘁ` in a braided monoidal category, defined as
`u_X ≫ ((u_{Xᘁ})⁻¹)ᘁ` from the Drinfeld isomorphism `u_X : X ≅ Xᘁᘁ`. -/
def radfordQuadDualIso (X : C) [HasRightDual X] [HasRightDual Xᘁ] [HasRightDual (Xᘁ)ᘁ]
    [HasRightDual ((Xᘁ)ᘁ)ᘁ] : X ≅ (((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) :=
  (drinfeldIso X).trans (drinfeldIso Xᘁ).rightAdjointMate.symm

/-- Explicit formula for `(radfordQuadDualIso X).hom`. -/
@[simp]
theorem radfordQuadDualIso_hom (X : C) [HasRightDual X] [HasRightDual Xᘁ] [HasRightDual (Xᘁ)ᘁ]
    [HasRightDual ((Xᘁ)ᘁ)ᘁ] :
    (radfordQuadDualIso X).hom = (drinfeldIso X).hom ≫ ((drinfeldIso Xᘁ).inv)ᘁ := by
  simp [radfordQuadDualIso, Iso.rightAdjointMate_inv]

/-- Explicit formula for `(radfordQuadDualIso X).inv`. -/
@[simp]
theorem radfordQuadDualIso_inv (X : C) [HasRightDual X] [HasRightDual Xᘁ] [HasRightDual (Xᘁ)ᘁ]
    [HasRightDual ((Xᘁ)ᘁ)ᘁ] :
    (radfordQuadDualIso X).inv = ((drinfeldIso Xᘁ).hom)ᘁ ≫ (drinfeldIso X).inv := by
  simp [radfordQuadDualIso, Iso.rightAdjointMate_hom]

/-- Naturality of the Radford quadruple-dual isomorphism. -/
@[reassoc]
theorem radfordQuadDualIso_hom_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasRightDual Xᘁ] [HasRightDual Yᘁ] [HasRightDual (Xᘁ)ᘁ] [HasRightDual (Yᘁ)ᘁ]
    [HasRightDual ((Xᘁ)ᘁ)ᘁ] [HasRightDual ((Yᘁ)ᘁ)ᘁ] (f : X ⟶ Y) :
    f ≫ (radfordQuadDualIso Y).hom = (radfordQuadDualIso X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ := by
  simp only [radfordQuadDualIso_hom]
  rw [drinfeldIso_hom_naturality_assoc, Category.assoc]
  have hinv := drinfeldIso_inv_naturality (fᘁ)
  have hmate := congrArg rightAdjointMate hinv
  rw [comp_rightAdjointMate, comp_rightAdjointMate] at hmate
  exact congrArg ((drinfeldIso X).hom ≫ ·) hmate.symm

section RightRigid

variable [RightRigidCategory C]

/-- The Radford quadruple-dual natural isomorphism
`𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C`. -/
def radfordQuadDualNatIso : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  NatIso.ofComponents (fun X ↦ radfordQuadDualIso X) fun f ↦ radfordQuadDualIso_hom_naturality f

/-- Components of `(radfordQuadDualNatIso).hom`. -/
@[simp]
theorem radfordQuadDualNatIso_hom_app (X : C) :
    (radfordQuadDualNatIso (C := C)).hom.app X = (radfordQuadDualIso X).hom := by rfl

/-- Components of `(radfordQuadDualNatIso).inv`. -/
@[simp]
theorem radfordQuadDualNatIso_inv_app (X : C) :
    (radfordQuadDualNatIso (C := C)).inv.app X = (radfordQuadDualIso X).inv := by rfl

private lemma drinfeldIso_unit_dual_inv :
    let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    (drinfeldIso (𝟙_ C)ᘁ).inv =
      @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual (𝟙_ C)) _
        (Functor.LaxMonoidal.ε (doubleRightDualFunctor C)) := by
  let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  let e := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  let εF : 𝟙_ C ⟶ ((𝟙_ C)ᘁ)ᘁ := Functor.LaxMonoidal.ε (doubleRightDualFunctor C)
  have hε : εF = e.inv ≫ (e.hom)ᘁ :=
    doubleRightDualFunctor_ε_eq_rightAdjointMate C
  have hnat : e.hom ≫ (drinfeldIso (𝟙_ C)).hom = (drinfeldIso (𝟙_ C)ᘁ).hom ≫ ((e.hom)ᘁ)ᘁ :=
    drinfeldIso_hom_naturality e.hom
  have hunit : (drinfeldIso (𝟙_ C)).hom = εF := drinfeldIso_unit_hom
  rw [hunit, hε, Iso.hom_inv_id_assoc] at hnat
  have hcancel : (e.hom)ᘁ ≫ (e.inv)ᘁ = 𝟙 ((𝟙_ C)ᘁ) := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  have hstep1 : (drinfeldIso (𝟙_ C)ᘁ).inv =
      (drinfeldIso (𝟙_ C)ᘁ).inv ≫ (e.hom)ᘁ ≫ (e.inv)ᘁ := by
    rw [hcancel, Category.comp_id]
  have hstep2 : (drinfeldIso (𝟙_ C)ᘁ).inv ≫ (e.hom)ᘁ ≫ (e.inv)ᘁ =
      ((e.hom)ᘁ)ᘁ ≫ (e.inv)ᘁ := by
    conv_lhs => rw [hnat]
    rw [← Category.assoc, Iso.inv_hom_id_assoc]
  have hstep3 : ((e.hom)ᘁ)ᘁ ≫ (e.inv)ᘁ = εFᘁ := by
    rw [hε, comp_rightAdjointMate]
  exact hstep1.trans (hstep2.trans hstep3)

/-- Compatibility of `radfordQuadDualIso` with the monoidal unit comparison. -/
theorem radfordQuadDualIso_unit_hom :
    (@radfordQuadDualIso C _ _ _ (𝟙_ C) (RightRigidCategory.rightDual _) _ _ _).hom =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) := by
  let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  rw [radfordQuadDualIso_hom, Functor.LaxMonoidal.comp_ε, doubleRightDualFunctor_map,
    drinfeldIso_unit_hom, drinfeldIso_unit_dual_inv]
  rfl

private lemma rightDualTensorIso_inv_comp_doubleBraiding_mate (A B : C) :
    (rightDualTensorIso A B).inv ≫ ((β_ A B).hom ≫ (β_ B A).hom)ᘁ ≫
      (rightDualTensorIso A B).hom = (β_ Bᘁ Aᘁ).hom ≫ (β_ Aᘁ Bᘁ).hom := by
  refine rightHom_ext (X := A ⊗ B) ?_
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightDualTensorIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
    whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation]

omit [BraidedCategory C] in
private lemma rightDualTensorIso_inv_comp_tensorHom_mate {A A' B B' : C}
    (f : A ⟶ A') (g : B ⟶ B') :
    (rightDualTensorIso A' B').inv ≫ (f ⊗ₘ g)ᘁ =
      (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso A B).inv := by
  rw [← cancel_mono (rightDualTensorIso A B).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, rightDualTensorIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Compatibility of `radfordQuadDualIso` with the tensor product comparison of
`doubleRightDualFunctor C ⋙ doubleRightDualFunctor C`: the double braiding obstructions cancel. -/
theorem radfordQuadDualIso_tensor_hom (X Y : C) :
    (radfordQuadDualIso (X ⊗ Y)).hom =
      ((radfordQuadDualIso X).hom ⊗ₘ (radfordQuadDualIso Y).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) X Y := by
  let μF (A B : C) : ((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C) ⟶ (((A ⊗ B)ᘁ : C)ᘁ : C) :=
    Functor.LaxMonoidal.μ (doubleRightDualFunctor C) A B
  let δF (A B : C) : (((A ⊗ B)ᘁ : C)ᘁ : C) ⟶ ((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C) :=
    Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) A B
  have hμF (A B : C) : μF A B = (rightDualTensorIso Bᘁ Aᘁ).inv ≫ ((rightDualTensorIso A B).hom)ᘁ :=
    doubleRightDualFunctor_μ C A B
  have hδF (A B : C) : δF A B = ((rightDualTensorIso A B).inv)ᘁ ≫ (rightDualTensorIso Bᘁ Aᘁ).hom :=
    doubleRightDualFunctor_δ C A B
  have hμδ (A B : C) : μF A B ≫ δF A B = 𝟙 (((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C)) :=
    Functor.Monoidal.μ_δ (doubleRightDualFunctor C) A B
  set cXY : X ⊗ Y ⟶ X ⊗ Y := (β_ X Y).hom ≫ (β_ Y X).hom
  set cYXd : Yᘁ ⊗ Xᘁ ⟶ Yᘁ ⊗ Xᘁ := (β_ Yᘁ Xᘁ).hom ≫ (β_ Xᘁ Yᘁ).hom
  set cXYdd : (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ ⟶ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ :=
    (β_ (Xᘁ)ᘁ (Yᘁ)ᘁ).hom ≫ (β_ (Yᘁ)ᘁ (Xᘁ)ᘁ).hom
  set τXY := rightDualTensorIso X Y
  set τYXd := rightDualTensorIso Yᘁ Xᘁ
  have h1 : cXY ≫ (drinfeldIso (X ⊗ Y)).hom =
      ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) ≫ τYXd.inv ≫ (τXY.hom)ᘁ := by
    have hraw : cXY ≫ (drinfeldIso (X ⊗ Y)).hom =
        ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) ≫ μF X Y :=
      (Category.assoc _ _ _).trans
        (braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom X Y)
    rw [hraw, hμF X Y]
  have h2_raw : cYXd ≫ (drinfeldIso (Yᘁ ⊗ Xᘁ)).hom =
      ((drinfeldIso Yᘁ).hom ⊗ₘ (drinfeldIso Xᘁ).hom) ≫ μF Yᘁ Xᘁ :=
    (Category.assoc _ _ _).trans
      (braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom Yᘁ Xᘁ)
  have h2 : (drinfeldIso (Yᘁ ⊗ Xᘁ)).inv =
      δF Yᘁ Xᘁ ≫ ((drinfeldIso Yᘁ).inv ⊗ₘ (drinfeldIso Xᘁ).inv) ≫ cYXd := by
    have hmul : (((drinfeldIso Yᘁ).hom ⊗ₘ (drinfeldIso Xᘁ).hom) ≫ μF Yᘁ Xᘁ) ≫
        (δF Yᘁ Xᘁ ≫ ((drinfeldIso Yᘁ).inv ⊗ₘ (drinfeldIso Xᘁ).inv) ≫ cYXd) = cYXd := by
      rw [Category.assoc, ← Category.assoc (μF Yᘁ Xᘁ), hμδ Yᘁ Xᘁ, Category.id_comp,
        tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id,
        id_whiskerRight, Category.id_comp]
    rw [← h2_raw, Category.assoc] at hmul
    have hc_iso : IsIso cYXd := by dsimp only [cYXd]; infer_instance
    have hleft : (drinfeldIso (Yᘁ ⊗ Xᘁ)).hom ≫
        (δF Yᘁ Xᘁ ≫ ((drinfeldIso Yᘁ).inv ⊗ₘ (drinfeldIso Xᘁ).inv) ≫ cYXd) =
        𝟙 (Yᘁ ⊗ Xᘁ) := by
      rw [← cancel_epi cYXd, hmul, Category.comp_id]
    rw [← cancel_epi (drinfeldIso (Yᘁ ⊗ Xᘁ)).hom, Iso.hom_inv_id, hleft]
  have h3 : ((drinfeldIso (X ⊗ Y)ᘁ).inv)ᘁ =
      (τXY.inv)ᘁ ≫ ((drinfeldIso (Yᘁ ⊗ Xᘁ)).inv)ᘁ ≫ (((τXY.hom)ᘁ)ᘁ)ᘁ := by
    have hnat := drinfeldIso_inv_naturality τXY.hom
    have hinv : (drinfeldIso (X ⊗ Y)ᘁ).inv =
        ((τXY.hom)ᘁ)ᘁ ≫ (drinfeldIso (Yᘁ ⊗ Xᘁ)).inv ≫ τXY.inv := by
      rw [← cancel_mono τXY.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, hnat]
    rw [hinv, comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc]
  have hcancel_cXY : cXY ≫ ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) =
      ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) ≫ cXYdd := by
    simp only [cXY, cXYdd, Category.assoc, braiding_naturality_assoc, braiding_naturality]
  have hmate_cYXd : τYXd.inv ≫ cYXdᘁ = cXYdd ≫ τYXd.inv := by
    rw [← cancel_mono τYXd.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact rightDualTensorIso_inv_comp_doubleBraiding_mate Yᘁ Xᘁ
  have hμ2 :
      (rightDualTensorIso ((Yᘁ)ᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ).inv ≫ (δF Yᘁ Xᘁ)ᘁ ≫ (((τXY.hom)ᘁ)ᘁ)ᘁ =
        μF (Xᘁ)ᘁ (Yᘁ)ᘁ ≫ ((μF X Y)ᘁ)ᘁ := by
    rw [hδF Yᘁ Xᘁ, hμF (Xᘁ)ᘁ (Yᘁ)ᘁ, hμF X Y, comp_rightAdjointMate, comp_rightAdjointMate,
      comp_rightAdjointMate, Category.assoc, Category.assoc]
  change (radfordQuadDualIso (X ⊗ Y)).hom =
    ((radfordQuadDualIso X).hom ⊗ₘ (radfordQuadDualIso Y).hom) ≫
      (μF (Xᘁ)ᘁ (Yᘁ)ᘁ ≫ ((μF X Y)ᘁ)ᘁ)
  rw [← hμ2]
  have h_isIso_cXY : IsIso cXY := by dsimp only [cXY]; infer_instance
  rw [← cancel_epi cXY, radfordQuadDualIso_hom, ← Category.assoc, h1, h3]
  have hτ_cancel : (τXY.hom)ᘁ ≫ (τXY.inv)ᘁ = 𝟙 ((Yᘁ ⊗ Xᘁ)ᘁ) := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  rw [Category.assoc, Category.assoc, ← Category.assoc ((τXY.hom)ᘁ), hτ_cancel, Category.id_comp,
    h2, comp_rightAdjointMate, comp_rightAdjointMate]
  simp only [Category.assoc]
  rw [← Category.assoc τYXd.inv, hmate_cYXd, Category.assoc, Category.assoc,
    ← Category.assoc τYXd.inv, rightDualTensorIso_inv_comp_tensorHom_mate]
  have hstep : ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) ≫ cXYdd ≫
      (((drinfeldIso Xᘁ).inv)ᘁ ⊗ₘ ((drinfeldIso Yᘁ).inv)ᘁ) =
      cXY ≫ ((radfordQuadDualIso X).hom ⊗ₘ (radfordQuadDualIso Y).hom) := by
    rw [← Category.assoc, ← hcancel_cXY, Category.assoc, tensorHom_comp_tensorHom]
    simp only [radfordQuadDualIso_hom]
  simpa only [cXYdd, Category.assoc] using
    congrArg (· ≫ (rightDualTensorIso ((Yᘁ)ᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ).inv ≫ (δF Yᘁ Xᘁ)ᘁ ≫ (((τXY.hom)ᘁ)ᘁ)ᘁ)
      hstep

/-- In any braided right rigid monoidal category, `radfordQuadDualNatIso` is a monoidal natural
isomorphism. -/
instance instIsMonoidalRadfordQuadDualNatIso :
    NatTrans.IsMonoidal (radfordQuadDualNatIso (C := C)).hom where
  unit := (Category.id_comp _).trans radfordQuadDualIso_unit_hom
  tensor X Y := (Category.id_comp _).trans (radfordQuadDualIso_tensor_hom X Y)

end RightRigid

end RadfordQuadDual

/-! ### 2. Pivotal-Free Intrinsic Squared Norm and ENO Canonical Pivotal Structure -/

section IntrinsicSqNorm

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
/-- Every simple object in a rigid finite semisimple category is isomorphic to its double right
dual. -/
theorem nonempty_iso_doubleRightDual_of_simple (X : C) [Simple X] :
    Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) :=
  nonempty_iso_rightDual_rightDual X

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] in
private lemma id_ne_zero_of_simple (X : C) [Simple X] : 𝟙 X ≠ 0 := fun h ↦
  Simple.not_isZero X
    ⟨fun Y ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.id_comp f, h, zero_comp] }⟩,
     fun Y ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.comp_id f, h, comp_zero] }⟩⟩

private def rawLeftTrace {X : C} (h : ((Xᘁ : C)ᘁ : C) ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ Xᘁ ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ h ≫ ε_ X Xᘁ

private def rawRightTrace {X : C} (f : X ⟶ ((Xᘁ : C)ᘁ : C)) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ f ▷ Xᘁ ≫ ε_ Xᘁ ((Xᘁ : C)ᘁ : C)

omit [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rawLeftTrace_smul {X : C} (c : ℂ) (h : ((Xᘁ : C)ᘁ : C) ⟶ X) :
    rawLeftTrace (c • h) = c • rawLeftTrace h := by
  simp [rawLeftTrace]

omit [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rawRightTrace_smul {X : C} (c : ℂ) (f : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    rawRightTrace (c • f) = c • rawRightTrace f := by
  simp [rawRightTrace]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rawLeftTrace_add {X : C} (h₁ h₂ : ((Xᘁ : C)ᘁ : C) ⟶ X) :
    rawLeftTrace (h₁ + h₂) = rawLeftTrace h₁ + rawLeftTrace h₂ := by
  simp [rawLeftTrace]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rawLeftTrace_zero (X : C) : rawLeftTrace (0 : ((Xᘁ : C)ᘁ : C) ⟶ X) = 0 := by
  simp [rawLeftTrace]

omit [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rightAdjointMate_smul {X Y : C} (c : ℂ) (f : X ⟶ Y) :
    (c • f)ᘁ = c • (fᘁ) := by
  refine rightHom_ext (X := X) ?_
  rw [rightAdjointMate_comp_evaluation, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
    rightAdjointMate_comp_evaluation]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rawLeftTrace_conj {X Y : C} (f : X ⟶ Y) (h : ((Yᘁ : C)ᘁ : C) ⟶ X) :
    rawLeftTrace ((fᘁ)ᘁ ≫ h) = rawLeftTrace (h ≫ f) := by
  dsimp only [rawLeftTrace]
  rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (η_ Xᘁ _),
    coevaluation_comp_rightAdjointMate (fᘁ), Category.assoc, ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma rawRightTrace_conj {X Y : C} (f : X ⟶ ((Yᘁ : C)ᘁ : C)) (g : Y ⟶ X) :
    rawRightTrace (g ≫ f) = rawRightTrace (f ≫ (gᘁ)ᘁ) := by
  dsimp only [rawRightTrace]
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (η_ Y _),
    ← coevaluation_comp_rightAdjointMate g, Category.assoc, whisker_exchange_assoc,
    comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]

/-- The **intrinsic squared norm** `|X|² = tr_L(g⁻¹) * tr_R(g)` of a simple object `X` in a
complex fusion category, defined without choosing any pivotal structure. -/
def intrinsicSqNorm (X : C) [Simple X] : ℂ :=
  let g : X ≅ ((Xᘁ : C)ᘁ : C) := (nonempty_iso_doubleRightDual_of_simple X).some
  endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace g.inv)) *
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace g.hom))

/-- `intrinsicSqNorm X` equals `tr_L(g⁻¹) * tr_R(g)` for any isomorphism `g : X ≅ Xᘁᘁ`. -/
theorem intrinsicSqNorm_eq_of_iso (X : C) [Simple X] (g : X ≅ ((Xᘁ : C)ᘁ : C)) :
    intrinsicSqNorm X =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (η_ Xᘁ ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ g.inv ≫ ε_ X Xᘁ)) *
        endAlgEquivOfSimple ℂ (𝟙_ C)
          (End.of (η_ X Xᘁ ≫ g.hom ▷ Xᘁ ≫ ε_ Xᘁ ((Xᘁ : C)ᘁ : C))) := by
  change endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace _)) *
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace _)) =
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace g.inv)) *
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace g.hom))
  set g₀ : X ≅ ((Xᘁ : C)ᘁ : C) := (nonempty_iso_doubleRightDual_of_simple X).some
  set c : ℂ := endAlgEquivOfSimple ℂ X (End.of (g₀.hom ≫ g.inv))
  have hc_hom : g₀.hom ≫ g.inv = c • 𝟙 X :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (g₀.hom ≫ g.inv))).symm
  have hc_ne : c ≠ 0 := by
    intro h0
    have hz : g₀.hom ≫ g.inv = 0 := by rw [hc_hom, h0, zero_smul]
    have hid : 𝟙 X = 0 := by
      have := congrArg (· ≫ g.hom ≫ g₀.inv) hz
      simpa using this
    exact id_ne_zero_of_simple X hid
  have hg₀_hom : g₀.hom = c • g.hom := by
    calc
      g₀.hom = (g₀.hom ≫ g.inv) ≫ g.hom := by simp
      _ = (c • 𝟙 X) ≫ g.hom := by rw [hc_hom]
      _ = c • g.hom := by simp
  have hg₀_inv : g₀.inv = c⁻¹ • g.inv := by
    have hmul : g₀.hom ≫ (c⁻¹ • g.inv) = 𝟙 X := by
      rw [hg₀_hom, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc_ne,
        one_smul, Iso.hom_inv_id]
    exact (cancel_epi g₀.hom).mp (by rw [Iso.hom_inv_id, hmul])
  rw [hg₀_inv, hg₀_hom, rawLeftTrace_smul, rawRightTrace_smul]
  have hl : endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (c⁻¹ • rawLeftTrace g.inv)) =
      c⁻¹ * endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace g.inv)) :=
    map_smul (endAlgEquivOfSimple ℂ (𝟙_ C)) c⁻¹ (End.of (rawLeftTrace g.inv))
  have hr : endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (c • rawRightTrace g.hom)) =
      c * endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace g.hom)) :=
    map_smul (endAlgEquivOfSimple ℂ (𝟙_ C)) c (End.of (rawRightTrace g.hom))
  rw [hl, hr]
  field_simp [hc_ne]

/-- The intrinsic squared norm is invariant under isomorphism of simple objects. -/
theorem intrinsicSqNorm_eq_of_obj_iso {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    intrinsicSqNorm X = intrinsicSqNorm Y := by
  obtain ⟨g⟩ := nonempty_iso_doubleRightDual_of_simple Y
  let g' : X ≅ ((Xᘁ : C)ᘁ : C) := e ≪≫ g ≪≫ e.symm.rightAdjointMate.rightAdjointMate
  rw [intrinsicSqNorm_eq_of_iso X g', intrinsicSqNorm_eq_of_iso Y g]
  have h1 : rawLeftTrace g'.inv = rawLeftTrace g.inv := by
    dsimp only [g']
    rw [Iso.trans_inv, Iso.trans_inv, Iso.rightAdjointMate_inv, Iso.rightAdjointMate_inv,
      Iso.symm_inv, Category.assoc, rawLeftTrace_conj e.hom (g.inv ≫ e.inv), Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h2 : rawRightTrace g'.hom = rawRightTrace g.hom := by
    dsimp only [g']
    rw [Iso.trans_hom, Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.rightAdjointMate_hom,
      Iso.symm_hom, rawRightTrace_conj (g.hom ≫ (e.inv)ᘁᘁ) e.hom, Category.assoc,
      ← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]
  change endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace g'.inv)) *
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace g'.hom)) =
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace g.inv)) *
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace g.hom))
  rw [h1, h2]

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] in
private lemma isIso_of_ne_zero_between_simples {A B : C} [Simple A] [Simple B]
    {f : A ⟶ B} (hf : f ≠ 0) : IsIso f := by
  have _ : Mono f := mono_of_ne_zero_from_simple hf
  exact (Simple.mono_isIso_iff_nonzero f).mpr hf

omit [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma coevaluation_ne_zero_of_simple (X : C) [Simple X] :
    η_ X Xᘁ ≠ 0 := by
  intro h0
  have hid : 𝟙 X = 0 := by
    have hz : (λ_ X).inv ≫ (η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ) ≫ (ρ_ X).hom = 𝟙 X := by
      rw [ExactPairing.evaluation_coevaluation X Xᘁ]; simp
    simpa [h0] using hz.symm
  exact id_ne_zero_of_simple X hid

omit [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma evaluation_ne_zero_of_simple (X : C) [Simple X] :
    ε_ X Xᘁ ≠ 0 := by
  intro h0
  have hid : 𝟙 X = 0 := by
    have hz : (λ_ X).inv ≫ (η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ) ≫ (ρ_ X).hom = 𝟙 X := by
      rw [ExactPairing.evaluation_coevaluation X Xᘁ]; simp
    simpa [h0] using hz.symm
  exact id_ne_zero_of_simple X hid

/-- Every invertible simple object in a complex fusion category has intrinsic squared norm `1`. -/
theorem intrinsicSqNorm_eq_one_of_isInvertibleSimpleClass [EssentiallySmall.{w} C]
    [Finite (SimpleClasses C)] (X : C) [Simple X]
    (hX : IsInvertibleSimpleClass.{w} ℂ (SimpleClasses.classOf X)) :
    intrinsicSqNorm X = 1 := by
  obtain ⟨g⟩ := nonempty_iso_doubleRightDual_of_simple X
  rw [intrinsicSqNorm_eq_of_iso X g]
  have hfpX : frobeniusPerronDim.{w} ℂ X = 1 := by
    rw [← frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso X)]
    exact hX
  have _ : Simple (X ⊗ Xᘁ) := simple_of_frobeniusPerronDim_eq_one ℂ <| by
    rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual, hfpX, mul_one]
  have _ : Simple (Xᘁ ⊗ X) := simple_of_frobeniusPerronDim_eq_one ℂ <| by
    rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual, hfpX, mul_one]
  have _ : IsIso (η_ X Xᘁ) := isIso_of_ne_zero_between_simples (coevaluation_ne_zero_of_simple X)
  have _ : IsIso (ε_ X Xᘁ) := isIso_of_ne_zero_between_simples (evaluation_ne_zero_of_simple X)
  set v : 𝟙_ C ⟶ Xᘁ ⊗ X := η_ Xᘁ ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ g.inv
  set u : X ⊗ Xᘁ ⟶ 𝟙_ C := g.hom ▷ Xᘁ ≫ ε_ Xᘁ ((Xᘁ : C)ᘁ : C)
  set b : ℂ := endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (v ≫ ε_ X Xᘁ))
  set a : ℂ := endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (η_ X Xᘁ ≫ u))
  have hv : v = b • inv (ε_ X Xᘁ) := by
    rw [← cancel_mono (ε_ X Xᘁ), Linear.smul_comp, IsIso.inv_hom_id]
    exact (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (v ≫ ε_ X Xᘁ))).symm
  have hu : u = a • inv (η_ X Xᘁ) := by
    rw [← cancel_epi (η_ X Xᘁ), Linear.comp_smul, IsIso.hom_inv_id]
    exact (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (η_ X Xᘁ ≫ u))).symm
  have hway1 :
      (λ_ Xᘁ).inv ≫ v ▷ Xᘁ ≫ (α_ Xᘁ X Xᘁ).hom ≫ Xᘁ ◁ u ≫ (ρ_ Xᘁ).hom = 𝟙 Xᘁ := by
    dsimp only [v, u]
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    have hz := ExactPairing.evaluation_coevaluation Xᘁ ((Xᘁ : C)ᘁ : C)
    calc
      (λ_ Xᘁ).inv ≫ η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ≫ (α_ Xᘁ (Xᘁ)ᘁ Xᘁ).hom ≫ Xᘁ ◁ ε_ Xᘁ (Xᘁ)ᘁ ≫ (ρ_ Xᘁ).hom =
          (λ_ Xᘁ).inv ≫ (η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ≫ (α_ Xᘁ (Xᘁ)ᘁ Xᘁ).hom ≫ Xᘁ ◁ ε_ Xᘁ (Xᘁ)ᘁ) ≫
            (ρ_ Xᘁ).hom := by simp only [Category.assoc]
      _ = 𝟙 Xᘁ := by rw [hz]; simp
  let φ : Xᘁ ⟶ Xᘁ :=
    (λ_ Xᘁ).inv ≫ inv (ε_ X Xᘁ) ▷ Xᘁ ≫ (α_ Xᘁ X Xᘁ).hom ≫ Xᘁ ◁ inv (η_ X Xᘁ) ≫ (ρ_ Xᘁ).hom
  have hφ_id : φ = 𝟙 Xᘁ := by
    have hinv : φ ≫ ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫
        ε_ X Xᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom) = 𝟙 Xᘁ := by
      dsimp only [φ]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc,
        IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
        id_whiskerRight, Iso.inv_hom_id]
    have hzz : (ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫
        ε_ X Xᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom = 𝟙 Xᘁ := by
      have hz := ExactPairing.coevaluation_evaluation X Xᘁ
      calc
        (ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom =
            (ρ_ Xᘁ).inv ≫ (Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ) ≫ (λ_ Xᘁ).hom := by
          simp only [Category.assoc]
        _ = 𝟙 Xᘁ := by rw [hz]; simp
    simpa [hzz] using hinv
  have hway2 :
      (λ_ Xᘁ).inv ≫ v ▷ Xᘁ ≫ (α_ Xᘁ X Xᘁ).hom ≫ Xᘁ ◁ u ≫ (ρ_ Xᘁ).hom = (b * a) • 𝟙 Xᘁ := by
    rw [hv, hu, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, mul_comm a b]
    exact congrArg ((b * a) • ·) hφ_id
  have hba : (b * a) • 𝟙 Xᘁ = (1 : ℂ) • 𝟙 Xᘁ := by
    rw [one_smul, ← hway2, hway1]
  have _ : Simple Xᘁ := simple_rightDual X
  have heq : b * a = 1 := by
    have h1 : endAlgEquivOfSimple ℂ Xᘁ (End.of ((b * a) • 𝟙 Xᘁ)) =
        endAlgEquivOfSimple ℂ Xᘁ (End.of ((1 : ℂ) • 𝟙 Xᘁ)) := congrArg _ (congrArg End.of hba)
    rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
      (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at h1
    exact h1
  simpa only [b, a, v, u, Category.assoc] using heq

variable (C) in
/-- A complex fusion category `C` is **intrinsically pseudo-unitary** if for every simple
isomorphism class `S`, its pivotal-free intrinsic squared norm equals `FPdim(S)²`. -/
def IsIntrinsicallyPseudoUnitary [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] : Prop :=
  ∀ S : SimpleClasses C, intrinsicSqNorm S.repr = (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2

omit [MonoidalLinear ℂ C] in
/-- Definitional unfolding of `IsIntrinsicallyPseudoUnitary`. -/
theorem isIntrinsicallyPseudoUnitary_def [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] :
    IsIntrinsicallyPseudoUnitary.{w} C ↔
      ∀ S : SimpleClasses C,
        intrinsicSqNorm S.repr = (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 := Iff.rfl

omit [MonoidalLinear ℂ C] in
/-- Characterization of `IsIntrinsicallyPseudoUnitary`. -/
@[grind =]
theorem isIntrinsicallyPseudoUnitary_iff [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] :
    IsIntrinsicallyPseudoUnitary.{w} C ↔
      ∀ S : SimpleClasses C,
        intrinsicSqNorm S.repr = (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 := Iff.rfl

/-- Every pointed complex fusion category is intrinsically pseudo-unitary. -/
theorem isIntrinsicallyPseudoUnitary_of_isPointedFusion [EssentiallySmall.{w} C]
    [Finite (SimpleClasses C)] (hPt : IsPointedFusion.{w} ℂ C) :
    IsIntrinsicallyPseudoUnitary.{w} C := fun S ↦ by
  have hS : IsInvertibleSimpleClass.{w} ℂ S := hPt S
  have hnorm : intrinsicSqNorm S.repr = 1 :=
    intrinsicSqNorm_eq_one_of_isInvertibleSimpleClass.{w} S.repr
      (by rwa [SimpleClasses.classOf_repr])
  rw [hnorm, hS, Complex.ofReal_one, one_pow]

/-- When an ambient pivotal structure is present, `IsPseudoUnitary C` is equivalent to
`IsIntrinsicallyPseudoUnitary C`. -/
theorem isPseudoUnitary_iff_isIntrinsicallyPseudoUnitary [EssentiallySmall.{w} C]
    [Fintype (SimpleClasses C)] [PivotalCategory C] :
    IsPseudoUnitary.{w} C ↔ IsIntrinsicallyPseudoUnitary.{w} C := by
  rw [isPseudoUnitary_iff_norm_leftDim_eq, isIntrinsicallyPseudoUnitary_iff]
  have hsq : ∀ (X : C) [Simple X],
      intrinsicSqNorm X =
        ((‖endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X))‖ : ℝ) : ℂ) ^ 2 := by
    intro X _
    rw [intrinsicSqNorm_eq_of_iso X (pivotalIsoApp X)]
    have hL : η_ Xᘁ ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ (pivotalIsoApp X).inv ≫ ε_ X Xᘁ = leftDim X := by
      rw [← leftTrace_id, leftTrace_eq_pivotalIsoApp, whiskerLeft_id, Category.id_comp]
    have hR : η_ X Xᘁ ≫ (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ Xᘁ ((Xᘁ : C)ᘁ : C) = rightDim X := by
      rw [← rightTrace_id, rightTrace_eq_pivotalIsoApp, id_whiskerRight, Category.id_comp]
    rw [hL, hR]
    have hconj : endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rightDim X)) =
        starRingEnd ℂ (endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X))) := by
      rw [← leftDim_rightDual X]
      have h1 := SplitK0.ringHom_apply_simpleBasis_dual ℂ (SplitK0.leftDimChar.{w} ℂ C)
        (SimpleClasses.classOf X)
      rw [SplitK0.simpleBasis_apply, SplitK0.simpleBasis_apply, SplitK0.leftDimChar_of,
        SplitK0.leftDimChar_of,
        leftDim_congr (SimpleClasses.dualReprIso (SimpleClasses.classOf X)),
        leftDim_congr (SimpleClasses.classOfReprIso X).rightAdjointMate.symm,
        leftDim_congr (SimpleClasses.classOfReprIso X)] at h1
      exact h1
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  constructor
  · intro h S
    rw [hsq S.repr, h S.repr]
  · intro h X _
    have hX := h (SimpleClasses.classOf X)
    rw [hsq, leftDim_congr (SimpleClasses.classOfReprIso X),
      frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso X)] at hX
    have hreal : ‖endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X))‖ ^ 2 =
        frobeniusPerronDim.{w} ℂ X ^ 2 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hX)
    nlinarith [norm_nonneg (endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X))),
      frobeniusPerronDim_nonneg ℂ X]

/-- General bridge for pseudo-unitary pivotal fusion categories (wrapping TauCeti's
`IsPseudoUnitary.existsUnique_pivotalCategory`). -/
theorem existsUnique_positive_spherical_pivotalCategory_of_pseudoUnitary
    [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)] [PivotalCategory C]
    [IsPseudoUnitary.{w} C] :
    ∃! P : PivotalCategory C,
      (∀ X : C, @leftDim C _ _ _ P X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
        (let _ := P; SphericalCategory C) :=
  IsPseudoUnitary.existsUnique_pivotalCategory (C := C)

/-! #### Pivotal-Free ENO Canonical Positive Spherical Pivotal Structure in Braided Categories -/

section BraidedENO

variable [BraidedCategory C] [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]

private abbrev appHom (g : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) : X ⟶ ((Xᘁ : C)ᘁ : C) :=
  g.hom.app X

private abbrev appInv (g : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) : ((Xᘁ : C)ᘁ : C) ⟶ X :=
  g.inv.app X

private abbrev appIso (g : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) :=
  g.app X

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma rawLeftTrace_drinfeldIso_unit :
    rawLeftTrace (@drinfeldIso C _ _ _ (𝟙_ C) (RightRigidCategory.rightDual _) _).inv =
      𝟙 (𝟙_ C) := by
  let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  dsimp only [rawLeftTrace]
  rw [← Category.assoc, coevaluation_comp_drinfeldIso_inv, Category.assoc]
  let e := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have hε : ε_ (𝟙_ C) (𝟙_ C)ᘁ = e.hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    have h := rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    simpa only [ExactPairing.unit_evaluation] using h.symm
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ e.inv := by
    have h := coevaluation_comp_rightMate exactPairingUnit
      (RightRigidCategory.rightDual (𝟙_ C)).exact (𝟙 (𝟙_ C))
    rw [ExactPairing.unit_coevaluation, ← rightDualIso_inv, id_whiskerRight,
      Category.comp_id] at h
    have heq : (rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact).inv =
        e.hom := rfl
    rw [heq] at h
    calc
      η_ (𝟙_ C) (𝟙_ C)ᘁ = (η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ 𝟙_ C ◁ e.hom) ≫ 𝟙_ C ◁ e.inv := by
        rw [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
      _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ e.inv := by rw [← h]
  rw [hη, hε]
  simp only [Category.assoc]
  rw [← braiding_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [← cancel_epi (β_ (𝟙_ C) (𝟙_ C)).hom, Iso.hom_inv_id, braiding_tensorUnit_left,
      Category.comp_id]
    monoidal
  rw [hβ, Category.id_comp, Iso.inv_hom_id]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma rawRightTrace_drinfeldIso_rightDual (X : C) :
    rawRightTrace (drinfeldIso Xᘁ).hom = rawRightTrace (drinfeldIso X).hom := by
  dsimp only [rawRightTrace]
  rw [drinfeldIso_hom_comp_evaluation, ← coevaluation_comp_drinfeldIso_hom X,
    Category.assoc, Category.assoc, braiding_naturality_right_assoc, Iso.inv_hom_id_assoc,
    drinfeldIso_hom_comp_evaluation]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma rawLeftTrace_drinfeldIso_inv_eq_rawRightTrace_mate (X : C) :
    rawLeftTrace (drinfeldIso X).inv =
      η_ Xᘁ ((Xᘁ : C)ᘁ : C) ≫ ((drinfeldIso X).inv)ᘁ ▷ ((Xᘁ : C)ᘁ : C) ≫
        ε_ ((Xᘁ : C)ᘁ : C) ((((Xᘁ : C)ᘁ : C)ᘁ : C)) := by
  dsimp only [rawLeftTrace]
  rw [rightAdjointMate_comp_evaluation]

omit [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma drinfeldIso_hom_comp_double_eq_radford_of_traces (X : C) [Simple X]
    {dL dR : ℂ} (hdL : rawLeftTrace (drinfeldIso X).inv = dL • 𝟙 (𝟙_ C))
    (hdR : rawRightTrace (drinfeldIso X).hom = dR • 𝟙 (𝟙_ C)) :
    dL • ((drinfeldIso X).hom ≫ ((drinfeldIso X).hom)ᘁᘁ) =
      dR • (radfordQuadDualIso X).hom := by
  have _ : Simple Xᘁ := simple_rightDual X
  have _ : Simple ((Xᘁ : C)ᘁ : C) := simple_rightDual Xᘁ
  set κ : ℂ := endAlgEquivOfSimple ℂ Xᘁ (End.of (((drinfeldIso X).inv)ᘁ ≫ (drinfeldIso Xᘁ).inv))
  have hκ_eq : ((drinfeldIso X).inv)ᘁ = κ • (drinfeldIso Xᘁ).hom := by
    have h1 : ((drinfeldIso X).inv)ᘁ ≫ (drinfeldIso Xᘁ).inv = κ • 𝟙 Xᘁ :=
      (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of _)).symm
    calc
      ((drinfeldIso X).inv)ᘁ = (((drinfeldIso X).inv)ᘁ ≫ (drinfeldIso Xᘁ).inv) ≫
          (drinfeldIso Xᘁ).hom := by simp
      _ = (κ • 𝟙 Xᘁ) ≫ (drinfeldIso Xᘁ).hom := by rw [h1]
      _ = κ • (drinfeldIso Xᘁ).hom := by simp
  have hdL_κ : dL = κ * dR := by
    have htr := rawLeftTrace_drinfeldIso_inv_eq_rawRightTrace_mate X
    rw [hκ_eq, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul] at htr
    change rawLeftTrace (drinfeldIso X).inv = κ • rawRightTrace (drinfeldIso Xᘁ).hom at htr
    rw [rawRightTrace_drinfeldIso_rightDual, hdL, hdR, smul_smul] at htr
    have hsc : endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (dL • 𝟙 (𝟙_ C))) =
        endAlgEquivOfSimple ℂ (𝟙_ C) (End.of ((κ * dR) • 𝟙 (𝟙_ C))) :=
      congrArg _ (congrArg End.of htr)
    rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
      (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at hsc
    exact hsc
  have hinv_eq : ((drinfeldIso Xᘁ).inv) = κ • ((drinfeldIso X).hom)ᘁ := by
    have hκ_ne : κ ≠ 0 := by
      intro h0
      have hz : ((drinfeldIso X).inv)ᘁ = 0 := by rw [hκ_eq, h0, zero_smul]
      have hinv0 : (drinfeldIso X).inv = 0 :=
        rightAdjointMate_injective (hz.trans rightAdjointMate_zero.symm)
      have hid : 𝟙 X = 0 := by simpa [hinv0] using (drinfeldIso X).hom_inv_id.symm
      exact id_ne_zero_of_simple X hid
    have hmul : ((drinfeldIso X).hom)ᘁ ≫ (drinfeldIso Xᘁ).hom = κ⁻¹ • 𝟙 _ := by
      have hcomp : ((drinfeldIso X).hom)ᘁ ≫ ((drinfeldIso X).inv)ᘁ = 𝟙 _ := by
        rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
      rw [hκ_eq, Linear.comp_smul] at hcomp
      have := congrArg (κ⁻¹ • ·) hcomp
      simpa [smul_smul, inv_mul_cancel₀ hκ_ne] using this
    calc
      (drinfeldIso Xᘁ).inv = κ • (κ⁻¹ • (drinfeldIso Xᘁ).inv) := by
        rw [smul_smul, mul_inv_cancel₀ hκ_ne, one_smul]
      _ = κ • (((drinfeldIso X).hom)ᘁ ≫ (drinfeldIso Xᘁ).hom ≫ (drinfeldIso Xᘁ).inv) := by
        rw [← Category.assoc, hmul, Linear.smul_comp, Category.id_comp]
      _ = κ • ((drinfeldIso X).hom)ᘁ := by simp
  have hmate_eq : ((drinfeldIso Xᘁ).inv)ᘁ = κ • (((drinfeldIso X).hom)ᘁ)ᘁ := by
    rw [hinv_eq, rightAdjointMate_smul]
  rw [radfordQuadDualIso_hom, hmate_eq, Linear.comp_smul, smul_smul, hdL_κ, mul_comm]

private def natIsoLeftTrace (g : 𝟭 C ≅ doubleRightDualFunctor C) {X : C} (f : X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  rawLeftTrace (appInv g X ≫ f)

omit [BraidedCategory C] [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)] in
private lemma natIsoLeftTrace_add (g : 𝟭 C ≅ doubleRightDualFunctor C) {X : C} (f₁ f₂ : X ⟶ X) :
    natIsoLeftTrace g (f₁ + f₂) = natIsoLeftTrace g f₁ + natIsoLeftTrace g f₂ := by
  dsimp only [natIsoLeftTrace]
  rw [Preadditive.comp_add, rawLeftTrace_add]

omit [BraidedCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)] in
private lemma natIsoLeftTrace_smul (g : 𝟭 C ≅ doubleRightDualFunctor C) {X : C} (c : ℂ)
    (f : X ⟶ X) : natIsoLeftTrace g (c • f) = c • natIsoLeftTrace g f := by
  dsimp only [natIsoLeftTrace]
  rw [Linear.comp_smul, rawLeftTrace_smul]

omit [BraidedCategory C] [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma natIsoLeftTrace_comm (g : 𝟭 C ≅ doubleRightDualFunctor C) {X Y : C}
    (f : X ⟶ Y) (h : Y ⟶ X) :
    natIsoLeftTrace g (f ≫ h) = natIsoLeftTrace g (h ≫ f) := by
  dsimp only [natIsoLeftTrace]
  have hnat : (fᘁ)ᘁ ≫ appInv g Y = appInv g X ≫ f := g.inv.naturality f
  rw [← Category.assoc, ← hnat, Category.assoc, rawLeftTrace_conj f (appInv g Y ≫ h),
    Category.assoc]

omit [BraidedCategory C] [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma natIsoLeftTrace_id_iso (g : 𝟭 C ≅ doubleRightDualFunctor C) {X Y : C} (e : X ≅ Y) :
    natIsoLeftTrace g (𝟙 X) = natIsoLeftTrace g (𝟙 Y) := by
  calc
    natIsoLeftTrace g (𝟙 X) = natIsoLeftTrace g (e.hom ≫ e.inv) := by simp
    _ = natIsoLeftTrace g (e.inv ≫ e.hom) := natIsoLeftTrace_comm g e.hom e.inv
    _ = natIsoLeftTrace g (𝟙 Y) := by simp

omit [BraidedCategory C] [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)] in
private lemma natIsoLeftTrace_id_biproduct (g : 𝟭 C ≅ doubleRightDualFunctor C)
    {ι : Type} [Fintype ι] (f : ι → C) [HasBiproduct f] :
    natIsoLeftTrace g (𝟙 (⨁ f)) = ∑ i : ι, natIsoLeftTrace g (𝟙 (f i)) := by
  have hsum : 𝟙 (⨁ f) = ∑ i : ι, biproduct.π f i ≫ biproduct.ι f i := biproduct.total.symm
  rw [hsum]
  dsimp only [natIsoLeftTrace]
  rw [Preadditive.comp_sum]
  have hraw : ∀ (s : Finset ι) (h : ι → (((⨁ f)ᘁ : C)ᘁ ⟶ ⨁ f)),
      rawLeftTrace (∑ i ∈ s, h i) = ∑ i ∈ s, rawLeftTrace (h i) := by
    intro s h
    classical
    induction s using Finset.induction with
    | empty => simp [rawLeftTrace_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, rawLeftTrace_add, ih, Finset.sum_insert ha]
  rw [hraw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change natIsoLeftTrace g (biproduct.π f i ≫ biproduct.ι f i) = natIsoLeftTrace g (𝟙 (f i))
  rw [natIsoLeftTrace_comm g (biproduct.π f i) (biproduct.ι f i), biproduct.ι_π_self]

omit [BraidedCategory C] [MonoidalLinear ℂ C] in
private lemma natIsoLeftTrace_id_eq_fpDim (g : 𝟭 C ≅ doubleRightDualFunctor C)
    (hg : ∀ (S : C) [Simple S],
      rawLeftTrace (appInv g S) = (frobeniusPerronDim.{w} ℂ S : ℂ) • 𝟙 (𝟙_ C)) (X : C) :
    natIsoLeftTrace g (𝟙 X) = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨ι, hι, f, hf, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf
  rw [natIsoLeftTrace_id_iso g e, natIsoLeftTrace_id_biproduct g f,
    frobeniusPerronDim_eq_of_iso ℂ e]
  have hfp_bp : frobeniusPerronDim.{w} ℂ (⨁ f) = ∑ i : ι, frobeniusPerronDim.{w} ℂ (f i) := by
    rw [← SplitK0.frobeniusPerronChar_of ℂ, SplitK0.of_biproduct, map_sum]
    simp only [SplitK0.frobeniusPerronChar_of]
  rw [hfp_bp, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [natIsoLeftTrace]
  rw [Category.comp_id]
  exact hg (f i)

omit [BraidedCategory C] [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)] in
private lemma rawLeftTrace_tensor_delta (g : 𝟭 C ≅ doubleRightDualFunctor C) (S T : C) :
    let δF : (((S ⊗ T)ᘁ : C)ᘁ : C) ⟶ ((Sᘁ : C)ᘁ : C) ⊗ ((Tᘁ : C)ᘁ : C) :=
      Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) S T
    rawLeftTrace (δF ≫ (appInv g S ⊗ₘ appInv g T)) =
      rawLeftTrace (appInv g S) ≫ rawLeftTrace (appInv g T) := by
  let δF : (((S ⊗ T)ᘁ : C)ᘁ : C) ⟶ ((Sᘁ : C)ᘁ : C) ⊗ ((Tᘁ : C)ᘁ : C) :=
    Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) S T
  have hδF : δF = ((rightDualTensorIso S T).inv)ᘁ ≫ (rightDualTensorIso Tᘁ Sᘁ).hom :=
    doubleRightDualFunctor_δ C S T
  let pS : ExactPairing Sᘁ S := exactPairingCongrRight (appIso g S)
  let pT : ExactPairing Tᘁ T := exactPairingCongrRight (appIso g T)
  have hcoevS : @ExactPairing.coevaluation C _ _ Sᘁ S pS =
      η_ Sᘁ ((Sᘁ : C)ᘁ : C) ≫ Sᘁ ◁ appInv g S := rfl
  have hcoevT : @ExactPairing.coevaluation C _ _ Tᘁ T pT =
      η_ Tᘁ ((Tᘁ : C)ᘁ : C) ≫ Tᘁ ◁ appInv g T := rfl
  have hcoev :
      η_ (S ⊗ T)ᘁ ((S ⊗ T)ᘁ)ᘁ ≫ (S ⊗ T)ᘁ ◁ (δF ≫ (appInv g S ⊗ₘ appInv g T)) =
        (@ExactPairing.coevaluation C _ _ (Tᘁ ⊗ Sᘁ) (S ⊗ T)
            (@ExactPairing.tensor C _ _ Tᘁ Sᘁ T S pT pS)) ≫
          (rightDualTensorIso S T).inv ▷ (S ⊗ T) := by
    have hcoev' :
        η_ (Tᘁ ⊗ Sᘁ) ((Sᘁ : C)ᘁ ⊗ (Tᘁ : C)ᘁ) ≫ (Tᘁ ⊗ Sᘁ) ◁ (appInv g S ⊗ₘ appInv g T) =
          @ExactPairing.coevaluation C _ _ (Tᘁ ⊗ Sᘁ) (S ⊗ T)
            (@ExactPairing.tensor C _ _ Tᘁ Sᘁ T S pT pS) := by
      rw [ExactPairing.tensor_coevaluation,
        @ExactPairing.tensor_coevaluation C _ _ _ _ _ _ pT pS, hcoevS, hcoevT, tensorHom_def']
      have hswap : η_ Sᘁ (Sᘁ)ᘁ ▷ ((Tᘁ : C)ᘁ : C) ≫ (Sᘁ ⊗ (Sᘁ)ᘁ) ◁ appInv g T =
          (𝟙_ C) ◁ appInv g T ≫ η_ Sᘁ (Sᘁ)ᘁ ▷ T :=
        (whisker_exchange (η_ Sᘁ (Sᘁ)ᘁ) (appInv g T)).symm
      calc
        _ = η_ Tᘁ (Tᘁ)ᘁ ⊗≫ Tᘁ ◁ ((η_ Sᘁ (Sᘁ)ᘁ ▷ ((Tᘁ : C)ᘁ : C) ≫
              (Sᘁ ⊗ (Sᘁ)ᘁ) ◁ appInv g T) ≫
              (Sᘁ ◁ appInv g S) ▷ T) ⊗≫ 𝟙 _ := by monoidal
        _ = η_ Tᘁ (Tᘁ)ᘁ ⊗≫ Tᘁ ◁ (((𝟙_ C) ◁ appInv g T ≫ η_ Sᘁ (Sᘁ)ᘁ ▷ T) ≫
              (Sᘁ ◁ appInv g S) ▷ T) ⊗≫ 𝟙 _ := by rw [hswap]
        _ = _ := by monoidal
    have hc := coevaluation_comp_rightAdjointMate (rightDualTensorIso S T).inv
    rw [hδF, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, ← Category.assoc (η_ (S ⊗ T)ᘁ _),
      hc, Category.assoc, ← whisker_exchange_assoc,
      coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc, ← whisker_exchange,
      ← Category.assoc, hcoev']
  dsimp only [rawLeftTrace]
  rw [← Category.assoc, hcoev, Category.assoc, rightDualTensorIso_inv_whiskerRight_evaluation]
  have hloop := @ExactPairing.coevaluation_whiskerLeft_tensorHom_evaluation C _ _ _ _ _ _
    pS HasRightDual.exact pT HasRightDual.exact (𝟙 S) (𝟙 T)
  rw [tensorHom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp] at hloop
  rw [hloop]
  set cS : ℂ := endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace (appInv g S)))
  have hcS : @ExactPairing.coevaluation C _ _ Sᘁ S pS ≫ Sᘁ ◁ 𝟙 S ≫ ε_ S Sᘁ =
      cS • 𝟙 (𝟙_ C) := by
    rw [hcoevS, whiskerLeft_id, Category.id_comp, Category.assoc]
    exact (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (rawLeftTrace (appInv g S)))).symm
  rw [hcS, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    hcoevT, Category.assoc, whiskerLeft_id, Category.id_comp]
  have hcS' : rawLeftTrace (appInv g S) = cS • 𝟙 (𝟙_ C) :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (rawLeftTrace (appInv g S)))).symm
  change cS • (η_ Tᘁ (Tᘁ)ᘁ ≫ Tᘁ ◁ appInv g T ≫ ε_ T Tᘁ) =
    rawLeftTrace (appInv g S) ≫ rawLeftTrace (appInv g T)
  rw [hcS', Linear.smul_comp, Category.id_comp]
  rfl

/-- **Unconditional ENO Proposition 8.23 for braided fusion categories without ambient pivotal
structure**: every braided complex fusion category satisfying `IsIntrinsicallyPseudoUnitary C`
admits a unique pivotal structure whose left dimensions equal the Frobenius–Perron dimensions,
and this pivotal structure is spherical. -/
theorem existsUnique_positive_spherical_pivotalCategory_of_braided_intrinsicPseudoUnitary
    (hPU : IsIntrinsicallyPseudoUnitary.{w} C) :
    ∃! P : PivotalCategory C,
      (∀ X : C, @leftDim C _ _ _ P X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
        (let _ := P; SphericalCategory C) := by
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  let dL (S : SimpleClasses C) : ℂ :=
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawLeftTrace (drinfeldIso S.repr).inv))
  let dR (S : SimpleClasses C) : ℂ :=
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rawRightTrace (drinfeldIso S.repr).hom))
  have hprod (S : SimpleClasses C) :
      dL S * dR S = (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 := by
    have h1 := intrinsicSqNorm_eq_of_iso S.repr (drinfeldIso S.repr)
    have h2 : intrinsicSqNorm S.repr = dL S * dR S := h1
    rw [← h2]
    exact hPU S
  have hfp_ne (S : SimpleClasses C) : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
  have hdL_ne (S : SimpleClasses C) : dL S ≠ 0 := by
    intro h0
    have hsq : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 = 0 := by
      rw [← hprod S, h0, zero_mul]
    exact hfp_ne S (sq_eq_zero_iff.mp hsq)
  have hdR_ne (S : SimpleClasses C) : dR S ≠ 0 := by
    intro h0
    have hsq : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 = 0 := by
      rw [← hprod S, h0, mul_zero]
    exact hfp_ne S (sq_eq_zero_iff.mp hsq)
  let c (S : SimpleClasses C) : ℂ := dL S / (frobeniusPerronDim.{w} ℂ S.repr : ℂ)
  have hc_ne (S : SimpleClasses C) : c S ≠ 0 := div_ne_zero (hdL_ne S) (hfp_ne S)
  let z : CatCenter C := simpleScalarsToCatCenter ℂ C c
  let zinv : CatCenter C := simpleScalarsToCatCenter ℂ C (fun S ↦ (c S)⁻¹)
  let ζ : 𝟭 C ≅ 𝟭 C :=
    NatIso.ofComponents
      (fun X ↦
        { hom := z.app X
          inv := zinv.app X
          hom_inv_id := (𝟭 C).hom_ext_of_simple fun S _ s ↦ by
            change s ≫ z.app X ≫ zinv.app X = s ≫ 𝟙 X
            have h1 : s ≫ z.app X = c (SimpleClasses.classOf S) • s :=
              comp_simpleScalarsToCatCenter_app c s
            have h2 : s ≫ zinv.app X = (c (SimpleClasses.classOf S))⁻¹ • s :=
              comp_simpleScalarsToCatCenter_app (fun T ↦ (c T)⁻¹) s
            rw [← Category.assoc, h1, Linear.smul_comp, h2, smul_smul,
              mul_inv_cancel₀ (hc_ne _), one_smul, Category.comp_id]
          inv_hom_id := (𝟭 C).hom_ext_of_simple fun S _ s ↦ by
            change s ≫ zinv.app X ≫ z.app X = s ≫ 𝟙 X
            have h1 : s ≫ zinv.app X = (c (SimpleClasses.classOf S))⁻¹ • s :=
              comp_simpleScalarsToCatCenter_app (fun T ↦ (c T)⁻¹) s
            have h2 : s ≫ z.app X = c (SimpleClasses.classOf S) • s :=
              comp_simpleScalarsToCatCenter_app c s
            rw [← Category.assoc, h1, Linear.smul_comp, h2, smul_smul,
              inv_mul_cancel₀ (hc_ne _), one_smul, Category.comp_id] })
      (fun f ↦ z.naturality f)
  let g : 𝟭 C ≅ doubleRightDualFunctor C := ζ ≪≫ drinfeldNatIso
  have hg_hom_simple (X : C) [Simple X] :
      appHom g X = c (SimpleClasses.classOf X) • (drinfeldIso X).hom := by
    dsimp only [appHom, g]
    rw [Iso.trans_hom, NatTrans.comp_app, drinfeldNatIso_hom_app]
    change z.app X ≫ (drinfeldIso X).hom = _
    rw [simpleScalarsToCatCenter_app_of_simple, Linear.smul_comp, Category.id_comp]
  have hg_inv_simple (X : C) [Simple X] :
      appInv g X = (c (SimpleClasses.classOf X))⁻¹ • (drinfeldIso X).inv := by
    dsimp only [appInv, g]
    rw [Iso.trans_inv, NatTrans.comp_app, drinfeldNatIso_inv_app]
    change (drinfeldIso X).inv ≫ zinv.app X = _
    rw [simpleScalarsToCatCenter_app_of_simple, Linear.comp_smul, Category.comp_id]
  have hdL_obj (X : C) [Simple X] :
      rawLeftTrace (drinfeldIso X).inv = dL (SimpleClasses.classOf X) • 𝟙 (𝟙_ C) := by
    let e := SimpleClasses.classOfReprIso X
    have htr : rawLeftTrace (drinfeldIso X).inv =
        rawLeftTrace (drinfeldIso (SimpleClasses.classOf X).repr).inv := by
      have hinv : (drinfeldIso X).inv =
          (e.inv)ᘁᘁ ≫ (drinfeldIso (SimpleClasses.classOf X).repr).inv ≫ e.hom := by
        rw [← Category.assoc, drinfeldIso_inv_naturality e.inv, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      rw [hinv, rawLeftTrace_conj e.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [htr]
    exact (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of _)).symm
  have hdR_obj (X : C) [Simple X] :
      rawRightTrace (drinfeldIso X).hom = dR (SimpleClasses.classOf X) • 𝟙 (𝟙_ C) := by
    let e := SimpleClasses.classOfReprIso X
    have htr : rawRightTrace (drinfeldIso X).hom =
        rawRightTrace (drinfeldIso (SimpleClasses.classOf X).repr).hom := by
      have hhom : (drinfeldIso X).hom =
          e.inv ≫ (drinfeldIso (SimpleClasses.classOf X).repr).hom ≫ (e.hom)ᘁᘁ := by
        rw [← drinfeldIso_hom_naturality e.hom, Iso.inv_hom_id_assoc]
      rw [hhom, rawRightTrace_conj _ e.inv, Category.assoc, ← comp_rightAdjointMate,
        ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id,
        Category.comp_id]
    rw [htr]
    exact (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of _)).symm
  have hg_leftTrace_simple (X : C) [Simple X] :
      rawLeftTrace (appInv g X) = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C) := by
    rw [hg_inv_simple, rawLeftTrace_smul, hdL_obj, smul_smul]
    have hfp_eq : frobeniusPerronDim.{w} ℂ (SimpleClasses.classOf X).repr =
        frobeniusPerronDim.{w} ℂ X :=
      frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso X)
    congr 1
    dsimp only [c]
    rw [hfp_eq, inv_div, div_mul_cancel₀ _ (hdL_ne (SimpleClasses.classOf X))]
  have hg_sq (X : C) :
      appHom g X ≫ ((appHom g X)ᘁ)ᘁ = (radfordQuadDualIso X).hom := by
    have hnat : (g.hom ≫ Functor.whiskerRight g.hom (doubleRightDualFunctor C)) =
        (radfordQuadDualNatIso (C := C)).hom := by
      refine natTrans_ext_of_simple fun S _ ↦ ?_
      change appHom g S ≫ ((appHom g S)ᘁ)ᘁ = (radfordQuadDualIso S).hom
      rw [hg_hom_simple S, rightAdjointMate_smul, rightAdjointMate_smul, Linear.smul_comp,
        Linear.comp_smul, smul_smul]
      set cls := SimpleClasses.classOf S
      have hrad := drinfeldIso_hom_comp_double_eq_radford_of_traces S (hdL_obj S) (hdR_obj S)
      have hc2 : c cls * c cls = dL cls / dR cls := by
        dsimp only [c]
        have hp := hprod cls
        field_simp [hfp_ne cls, hdR_ne cls]
        linear_combination (dL cls) * hp
      rw [hc2, div_eq_inv_mul, ← smul_smul, hrad, smul_smul,
        inv_mul_cancel₀ (hdR_ne cls), one_smul]
    exact congrArg (fun α ↦ α.app X) hnat
  have hg_unit : g.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε (doubleRightDualFunctor C) := by
    let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    change appHom g (𝟙_ C) = _
    rw [hg_hom_simple (𝟙_ C)]
    have hc1 : c (SimpleClasses.classOf (𝟙_ C)) = 1 := by
      have hdL1 : dL (SimpleClasses.classOf (𝟙_ C)) = 1 := by
        have h1 := hdL_obj (𝟙_ C)
        rw [rawLeftTrace_drinfeldIso_unit] at h1
        have hsc : endAlgEquivOfSimple ℂ (𝟙_ C) (End.of ((1 : ℂ) • 𝟙 (𝟙_ C))) =
            endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (dL (SimpleClasses.classOf (𝟙_ C)) • 𝟙 (𝟙_ C))) :=
          congrArg _ (congrArg End.of (by simpa [one_smul] using h1))
        rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
          (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at hsc
        exact hsc.symm
      have hfp1 : frobeniusPerronDim.{w} ℂ (SimpleClasses.classOf (𝟙_ C)).repr = 1 := by
        rw [frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (𝟙_ C)),
          frobeniusPerronDim_tensorUnit]
      dsimp only [c]; rw [hdL1, hfp1, Complex.ofReal_one, div_one]
    rw [hc1, one_smul]
    exact drinfeldIso_unit_hom
  let μF (A B : C) : ((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C) ⟶ (((A ⊗ B)ᘁ : C)ᘁ : C) :=
    Functor.LaxMonoidal.μ (doubleRightDualFunctor C) A B
  let δF (A B : C) : (((A ⊗ B)ᘁ : C)ᘁ : C) ⟶ ((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C) :=
    Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) A B
  have hg_tensor_simple (S T : C) [Simple S] [Simple T] :
      appHom g (S ⊗ T) = (appHom g S ⊗ₘ appHom g T) ≫ μF S T := by
    let φ : S ⊗ T ⟶ S ⊗ T := (appHom g S ⊗ₘ appHom g T) ≫ μF S T ≫ appInv g (S ⊗ T)
    have hφg : φ ≫ appHom g (S ⊗ T) = (appHom g S ⊗ₘ appHom g T) ≫ μF S T := by
      dsimp only [φ]
      rw [Category.assoc, Category.assoc]
      have hih : appInv g (S ⊗ T) ≫ appHom g (S ⊗ T) = 𝟙 (((S ⊗ T)ᘁ : C)ᘁ : C) :=
        g.inv_hom_id_app (S ⊗ T)
      rw [hih, Category.comp_id]
    have hφ_sq : φ ≫ φ = 𝟙 (S ⊗ T) := by
      rw [← cancel_mono (radfordQuadDualIso (S ⊗ T)).hom, Category.id_comp]
      have hnat_φ : appHom g (S ⊗ T) ≫ (φᘁ)ᘁ = φ ≫ appHom g (S ⊗ T) :=
        (g.hom.naturality φ).symm
      have hmate_φg : (φᘁ)ᘁ ≫ ((appHom g (S ⊗ T))ᘁ)ᘁ =
          ((appHom g S ⊗ₘ appHom g T)ᘁ)ᘁ ≫ ((μF S T)ᘁ)ᘁ := by
        have h1 := congrArg (fun m : S ⊗ T ⟶ (((S ⊗ T)ᘁ : C)ᘁ : C) ↦ (mᘁ)ᘁ) hφg
        simpa only [comp_rightAdjointMate] using h1
      have hμnat : μF S T ≫ ((appHom g S ⊗ₘ appHom g T)ᘁ)ᘁ =
          (((appHom g S)ᘁ)ᘁ ⊗ₘ ((appHom g T)ᘁ)ᘁ) ≫ μF (Sᘁ)ᘁ (Tᘁ)ᘁ :=
        (Functor.LaxMonoidal.μ_natural (doubleRightDualFunctor C) (appHom g S) (appHom g T)).symm
      have hμ2 : μF (Sᘁ)ᘁ (Tᘁ)ᘁ ≫ ((μF S T)ᘁ)ᘁ =
          Functor.LaxMonoidal.μ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) S T := by
        rw [Functor.LaxMonoidal.comp_μ, doubleRightDualFunctor_map]
        rfl
      calc
        (φ ≫ φ) ≫ (radfordQuadDualIso (S ⊗ T)).hom =
            (φ ≫ φ) ≫ appHom g (S ⊗ T) ≫ ((appHom g (S ⊗ T))ᘁ)ᘁ := by rw [hg_sq (S ⊗ T)]
        _ = φ ≫ (φ ≫ appHom g (S ⊗ T)) ≫ ((appHom g (S ⊗ T))ᘁ)ᘁ := by
          simp only [Category.assoc]
        _ = φ ≫ (appHom g (S ⊗ T) ≫ (φᘁ)ᘁ) ≫ ((appHom g (S ⊗ T))ᘁ)ᘁ := by
          rw [hnat_φ]
        _ = (φ ≫ appHom g (S ⊗ T)) ≫ ((φᘁ)ᘁ ≫ ((appHom g (S ⊗ T))ᘁ)ᘁ) := by
          simp only [Category.assoc]
        _ = ((appHom g S ⊗ₘ appHom g T) ≫ μF S T) ≫
              (((appHom g S ⊗ₘ appHom g T)ᘁ)ᘁ ≫ ((μF S T)ᘁ)ᘁ) := by
          rw [hφg, hmate_φg]
        _ = (appHom g S ⊗ₘ appHom g T) ≫
              (μF S T ≫ ((appHom g S ⊗ₘ appHom g T)ᘁ)ᘁ) ≫ ((μF S T)ᘁ)ᘁ := by
          simp only [Category.assoc]
        _ = ((appHom g S ≫ ((appHom g S)ᘁ)ᘁ) ⊗ₘ (appHom g T ≫ ((appHom g T)ᘁ)ᘁ)) ≫
              (μF (Sᘁ)ᘁ (Tᘁ)ᘁ ≫ ((μF S T)ᘁ)ᘁ) := by
          rw [hμnat, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
            Category.assoc]
        _ = (radfordQuadDualIso (S ⊗ T)).hom := by
          rw [hg_sq S, hg_sq T, hμ2, radfordQuadDualIso_tensor_hom]
          rfl
    let eP : S ⊗ T ⟶ S ⊗ T := ((2 : ℂ)⁻¹) • (𝟙 (S ⊗ T) + φ)
    let eM : S ⊗ T ⟶ S ⊗ T := ((2 : ℂ)⁻¹) • (𝟙 (S ⊗ T) - φ)
    have hsum_e : eP + eM = 𝟙 (S ⊗ T) := by
      dsimp only [eP, eM]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (𝟙 (S ⊗ T)), smul_smul]
      norm_num
    have hdiff_e : eP - eM = φ := by
      dsimp only [eP, eM]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ φ, smul_smul]
      norm_num
    have hPM : eP ≫ eM = 0 := by
      dsimp only [eP, eM]
      simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_sub,
        Category.id_comp, Category.comp_id, hφ_sq]
      rw [add_comm φ (𝟙 (S ⊗ T)), sub_self, smul_zero]
    have hMP : eM ≫ eP = 0 := by
      dsimp only [eP, eM]
      simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp, Preadditive.comp_add,
        Category.id_comp, Category.comp_id, hφ_sq]
      rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero, smul_zero]
    let A := kernel eM
    let B := kernel eP
    let iA : A ⟶ S ⊗ T := kernel.ι eM
    let iB : B ⟶ S ⊗ T := kernel.ι eP
    let pA : S ⊗ T ⟶ A := kernel.lift eM eP hPM
    let pB : S ⊗ T ⟶ B := kernel.lift eP eM hMP
    have hiApA : iA ≫ pA = 𝟙 A := by
      rw [← cancel_mono iA, Category.assoc, kernel.lift_ι, Category.id_comp]
      have h1 : iA ≫ (eP + eM) = iA := by rw [hsum_e, Category.comp_id]
      rw [Preadditive.comp_add, kernel.condition, add_zero] at h1
      exact h1
    have hiBpB : iB ≫ pB = 𝟙 B := by
      rw [← cancel_mono iB, Category.assoc, kernel.lift_ι, Category.id_comp]
      have h1 : iB ≫ (eP + eM) = iB := by rw [hsum_e, Category.comp_id]
      rw [Preadditive.comp_add, kernel.condition, zero_add] at h1
      exact h1
    have hiApB : iA ≫ pB = 0 := by
      rw [← cancel_mono iB, Category.assoc, kernel.lift_ι, zero_comp]
      exact kernel.condition eM
    have hiBpA : iB ≫ pA = 0 := by
      rw [← cancel_mono iA, Category.assoc, kernel.lift_ι, zero_comp]
      exact kernel.condition eP
    have htot : pA ≫ iA + pB ≫ iB = 𝟙 (S ⊗ T) := by
      rw [kernel.lift_ι, kernel.lift_ι, hsum_e]
    let eAB : S ⊗ T ≅ A ⊞ B :=
      { hom := biprod.lift pA pB
        inv := biprod.desc iA iB
        hom_inv_id := by rw [biprod.lift_desc, htot]
        inv_hom_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
            simp [hiApA, hiBpB, hiApB, hiBpA] }
    have htr_φ_split :
        natIsoLeftTrace g φ =
          ((frobeniusPerronDim.{w} ℂ A - frobeniusPerronDim.{w} ℂ B : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
      have hφ_eq : φ = pA ≫ iA + (-1 : ℂ) • (pB ≫ iB) := by
        rw [kernel.lift_ι, kernel.lift_ι, neg_smul, one_smul, ← sub_eq_add_neg, hdiff_e]
      rw [hφ_eq, natIsoLeftTrace_add, natIsoLeftTrace_smul, natIsoLeftTrace_comm g pA iA,
        natIsoLeftTrace_comm g pB iB, hiApA, hiBpB,
        natIsoLeftTrace_id_eq_fpDim g hg_leftTrace_simple A,
        natIsoLeftTrace_id_eq_fpDim g hg_leftTrace_simple B]
      rw [smul_smul, ← add_smul]
      congr 1; push_cast; ring
    have htr_φ_direct :
        natIsoLeftTrace g φ =
          ((frobeniusPerronDim.{w} ℂ S * frobeniusPerronDim.{w} ℂ T : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
      have hφ_inv : appInv g (S ⊗ T) ≫ φ = δF S T ≫ (appInv g S ⊗ₘ appInv g T) := by
        have hcomp : (appHom g S ⊗ₘ appHom g T) ≫ μF S T ≫ δF S T ≫
            (appInv g S ⊗ₘ appInv g T) = 𝟙 (S ⊗ T) := by
          have hμδ : μF S T ≫ δF S T = 𝟙 (((Sᘁ : C)ᘁ : C) ⊗ ((Tᘁ : C)ᘁ : C)) :=
            Functor.Monoidal.μ_δ (doubleRightDualFunctor C) S T
          have hhiS : appHom g S ≫ appInv g S = 𝟙 S := g.hom_inv_id_app S
          have hhiT : appHom g T ≫ appInv g T = 𝟙 T := g.hom_inv_id_app T
          rw [← Category.assoc (μF S T), hμδ, Category.id_comp, tensorHom_comp_tensorHom,
            hhiS, hhiT, tensorHom_id, id_whiskerRight]
        have hleft : φ ≫ appHom g (S ⊗ T) ≫ δF S T ≫ (appInv g S ⊗ₘ appInv g T) =
            𝟙 (S ⊗ T) := by
          rw [← Category.assoc φ, hφg, Category.assoc, hcomp]
        have hφ_eq_inv : φ = appHom g (S ⊗ T) ≫ δF S T ≫ (appInv g S ⊗ₘ appInv g T) := by
          calc
            φ = φ ≫ 𝟙 (S ⊗ T) := (Category.comp_id φ).symm
            _ = φ ≫ (φ ≫ appHom g (S ⊗ T) ≫ δF S T ≫ (appInv g S ⊗ₘ appInv g T)) := by
              rw [hleft]
            _ = (φ ≫ φ) ≫ appHom g (S ⊗ T) ≫ δF S T ≫ (appInv g S ⊗ₘ appInv g T) := by
              simp only [Category.assoc]
            _ = appHom g (S ⊗ T) ≫ δF S T ≫ (appInv g S ⊗ₘ appInv g T) := by
              rw [hφ_sq, Category.id_comp]
        have hih : appInv g (S ⊗ T) ≫ appHom g (S ⊗ T) = 𝟙 (((S ⊗ T)ᘁ : C)ᘁ : C) :=
          g.inv_hom_id_app (S ⊗ T)
        rw [hφ_eq_inv, ← Category.assoc, hih, Category.id_comp]
      dsimp only [natIsoLeftTrace]
      rw [hφ_inv, rawLeftTrace_tensor_delta, hg_leftTrace_simple S, hg_leftTrace_simple T,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Complex.ofReal_mul]
    have hfp_sum :
        frobeniusPerronDim.{w} ℂ A + frobeniusPerronDim.{w} ℂ B =
          frobeniusPerronDim.{w} ℂ S * frobeniusPerronDim.{w} ℂ T := by
      rw [← frobeniusPerronDim_biprod ℂ A B, ← frobeniusPerronDim_eq_of_iso ℂ eAB,
        frobeniusPerronDim_tensorObj]
    have hfp_diff :
        frobeniusPerronDim.{w} ℂ A - frobeniusPerronDim.{w} ℂ B =
          frobeniusPerronDim.{w} ℂ S * frobeniusPerronDim.{w} ℂ T := by
      have heq := htr_φ_split.symm.trans htr_φ_direct
      have hsc :
          endAlgEquivOfSimple ℂ (𝟙_ C)
            (End.of (((frobeniusPerronDim.{w} ℂ A - frobeniusPerronDim.{w} ℂ B : ℝ) : ℂ) •
              𝟙 (𝟙_ C))) =
          endAlgEquivOfSimple ℂ (𝟙_ C)
            (End.of (((frobeniusPerronDim.{w} ℂ S * frobeniusPerronDim.{w} ℂ T : ℝ) : ℂ) •
              𝟙 (𝟙_ C))) := congrArg _ (congrArg End.of heq)
      rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
        (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at hsc
      exact Complex.ofReal_injective hsc
    have hB0 : frobeniusPerronDim.{w} ℂ B = 0 := by linarith
    have hBzero : IsZero B := (frobeniusPerronDim_eq_zero_iff.{w} ℂ B).mp hB0
    have heM0 : eM = 0 := by
      have hpB0 : pB = 0 := hBzero.eq_of_tgt pB 0
      rw [← kernel.lift_ι eP eM hMP, show kernel.lift eP eM hMP = pB from rfl, hpB0, zero_comp]
    have hφ1 : φ = 𝟙 (S ⊗ T) := by
      have : eP = 𝟙 (S ⊗ T) := by simpa [heM0] using hsum_e
      rw [← hdiff_e, this, heM0, sub_zero]
    simpa [hφ1] using hφg
  have hg_tensor (X Y : C) :
      g.hom.app (X ⊗ Y) =
        (g.hom.app X ⊗ₘ g.hom.app Y) ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y := by
    change appHom g (X ⊗ Y) = (appHom g X ⊗ₘ appHom g Y) ≫ μF X Y
    refine (tensorRight Y).hom_ext_of_simple fun S _ s ↦ ?_
    change (s ▷ Y) ≫ appHom g (X ⊗ Y) = (s ▷ Y) ≫ (appHom g X ⊗ₘ appHom g Y) ≫ μF X Y
    have hleft : (s ▷ Y) ≫ (appHom g X ⊗ₘ appHom g Y) ≫ μF X Y =
        (appHom g S ⊗ₘ appHom g Y) ≫ μF S Y ≫ ((s ▷ Y)ᘁ)ᘁ := by
      have hnat_s : s ≫ appHom g X = appHom g S ≫ (sᘁ)ᘁ := g.hom.naturality s
      have hμ : ((sᘁ)ᘁ ⊗ₘ 𝟙 ((Yᘁ : C)ᘁ : C)) ≫ μF X Y = μF S Y ≫ ((s ▷ Y)ᘁ)ᘁ := by
        have h := Functor.LaxMonoidal.μ_natural (doubleRightDualFunctor C) s (𝟙 Y)
        rw [doubleRightDualFunctor_map, doubleRightDualFunctor_map, doubleRightDualFunctor_map,
          rightAdjointMate_id, rightAdjointMate_id, tensorHom_id] at h
        exact h
      calc
        (s ▷ Y) ≫ (appHom g X ⊗ₘ appHom g Y) ≫ μF X Y =
            ((s ⊗ₘ 𝟙 Y) ≫ (appHom g X ⊗ₘ appHom g Y)) ≫ μF X Y := by
          rw [tensorHom_id, Category.assoc]
        _ = ((appHom g S ⊗ₘ appHom g Y) ≫ ((sᘁ)ᘁ ⊗ₘ 𝟙 ((Yᘁ : C)ᘁ : C))) ≫ μF X Y := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hnat_s, Category.id_comp,
            Category.comp_id]
        _ = (appHom g S ⊗ₘ appHom g Y) ≫ μF S Y ≫ ((s ▷ Y)ᘁ)ᘁ := by
          rw [Category.assoc, hμ]
    have hnat_sY : (s ▷ Y) ≫ appHom g (X ⊗ Y) = appHom g (S ⊗ Y) ≫ ((s ▷ Y)ᘁ)ᘁ :=
      g.hom.naturality (s ▷ Y)
    rw [hleft, hnat_sY, ← Category.assoc]
    refine congrArg (· ≫ ((s ▷ Y)ᘁ)ᘁ) ?_
    refine (tensorLeft S).hom_ext_of_simple fun T _ t ↦ ?_
    change (S ◁ t) ≫ appHom g (S ⊗ Y) = (S ◁ t) ≫ (appHom g S ⊗ₘ appHom g Y) ≫ μF S Y
    have hnat_t : t ≫ appHom g Y = appHom g T ≫ (tᘁ)ᘁ := g.hom.naturality t
    have hμ : (𝟙 ((Sᘁ : C)ᘁ : C) ⊗ₘ (tᘁ)ᘁ) ≫ μF S Y = μF S T ≫ ((S ◁ t)ᘁ)ᘁ := by
      have h := Functor.LaxMonoidal.μ_natural (doubleRightDualFunctor C) (𝟙 S) t
      rw [doubleRightDualFunctor_map, doubleRightDualFunctor_map, doubleRightDualFunctor_map,
        rightAdjointMate_id, rightAdjointMate_id, id_tensorHom] at h
      exact h
    have hnat_St : (S ◁ t) ≫ appHom g (S ⊗ Y) = appHom g (S ⊗ T) ≫ ((S ◁ t)ᘁ)ᘁ :=
      g.hom.naturality (S ◁ t)
    calc
      (S ◁ t) ≫ appHom g (S ⊗ Y) = appHom g (S ⊗ T) ≫ ((S ◁ t)ᘁ)ᘁ := hnat_St
      _ = (appHom g S ⊗ₘ appHom g T) ≫ μF S T ≫ ((S ◁ t)ᘁ)ᘁ := by
        rw [hg_tensor_simple S T, Category.assoc]
      _ = ((appHom g S ⊗ₘ appHom g T) ≫ (𝟙 ((Sᘁ : C)ᘁ : C) ⊗ₘ (tᘁ)ᘁ)) ≫ μF S Y := by
        rw [← hμ, Category.assoc]
      _ = ((𝟙 S ⊗ₘ t) ≫ (appHom g S ⊗ₘ appHom g Y)) ≫ μF S Y := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hnat_t, Category.id_comp,
          Category.comp_id]
      _ = (S ◁ t) ≫ (appHom g S ⊗ₘ appHom g Y) ≫ μF S Y := by
        rw [id_tensorHom, Category.assoc]
  have _ : NatTrans.IsMonoidal g.hom :=
    { unit := (Category.id_comp _).trans hg_unit
      tensor := fun X Y ↦ (Category.id_comp _).trans (hg_tensor X Y) }
  let P : PivotalCategory C :=
    { pivotalIso := g
      pivotalIso_isMonoidal := inferInstance }
  have hP_simple (X : C) [Simple X] :
      @leftDim C _ _ _ P X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C) := by
    let _ := P
    rw [← leftTrace_id, leftTrace_eq_pivotalIsoApp, whiskerLeft_id, Category.id_comp,
      ← pivotalIso_inv_app]
    exact hg_leftTrace_simple X
  have hP_all (X : C) :
      @leftDim C _ _ _ P X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C) := by
    let _ := P
    have hscalar (S : SimpleClasses C) : SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) =
        (frobeniusPerronDim.{w} ℂ S.repr : ℂ) := by
      rw [SplitK0.leftDimChar_of, endAlgEquivOfSimple_apply_eq_iff]
      exact hP_simple S.repr
    rw [← SplitK0.leftDimChar_of_smul_id.{w} ℂ X, frobeniusPerronDim_eq_sum,
      SplitK0.of_eq_sum, map_finsuppSum, Finsupp.sum_fintype _ _ (by simp)]
    simp [hscalar, Finset.sum_smul]
  refine ⟨P, ⟨hP_all, ?_⟩, fun Q hQ ↦ ?_⟩
  · let _ := P
    exact sphericalCategory_of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hP_all X
  · exact PivotalCategory.eq_of_leftDim_eq_frobeniusPerronDim
      (fun X _ ↦ hQ.1 X) (fun X _ ↦ hP_all X)

/-- Every pointed braided complex fusion category (with no ambient pivotal structure assumed)
admits a unique positive spherical pivotal structure. -/
theorem existsUnique_positive_spherical_pivotalCategory_of_pointed_braided
    (hPt : IsPointedFusion.{w} ℂ C) :
    ∃! P : PivotalCategory C,
      (∀ X : C, @leftDim C _ _ _ P X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
        (let _ := P; SphericalCategory C) :=
  existsUnique_positive_spherical_pivotalCategory_of_braided_intrinsicPseudoUnitary
    (isIntrinsicallyPseudoUnitary_of_isPointedFusion hPt)

end BraidedENO

end IntrinsicSqNorm

end PaperLib.CategoryTheory
