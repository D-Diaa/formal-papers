/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenTilting
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Rigid
public import TauCeti.CategoryTheory.Quotient.Braided
public import TauCeti.CategoryTheory.Semisimple.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Semisimplified Modular Quotient Category `SoEvenModCat`

This module forms the negligible tensor ideal `negligibleIdeal r k hr hk` inside the tilting
ribbon category `SoEvenTilting r k hr hk`, constructs its semisimplified quotient category
`SoEvenModCat r k hr hk := TauCeti.MonoidalQuotient (negligibleIdeal r k hr hk)`, and equips
it with the full `ℂ`-linear abelian finite-semisimple braided rigid pivotal balanced ribbon
spherical structure required by `ExistsModularRealization`.

Abelianity is transferred via `abelianOfEquivalence` along the Yoneda equivalence
`SoEvenModCat r k hr hk ⥤ (Discrete (soEvenAlcove r k) ⥤ FGModuleCat.{0} ℂ)` sending
`X ↦ (v ↦ (alcoveObjQ v ⟶ X))`. Simplicity of every alcove object `alcoveObjQ v`, simplicity
and finite-dimensionality of `𝟙_`, finite semisimplicity, and the bijection
`alcoveSimpleEquiv : soEvenAlcove r k ≃ TauCeti.SimpleClasses (SoEvenModCat r k hr hk)` follow
directly from the tilting decomposition `X ≅ ⨁_v alcoveObjQ v^{⊕ n v}`.
-/

@[expose] public section

open scoped BigOperators

namespace CategoryTheory

open MonoidalCategory BraidedCategory Limits
open scoped MonoidalCategory ZeroObject

/-! ### Section 1: The Negligible Tensor Ideal on `SoEvenTilting` -/

private lemma rightTrace_whiskerRight_pull {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [TauCeti.PivotalCategory C] {X Y W : C} (f : X ⟶ Y)
    (g : Y ⊗ W ⟶ X ⊗ W) :
    TauCeti.rightTrace ((f ▷ W) ≫ g) =
      TauCeti.rightTrace (f ≫ ((ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv ≫ g ▷ Wᘁ ≫
        (α_ X W Wᘁ).hom ≫ X ◁ @ExactPairing.evaluation _ _ _ Wᘁ W (TauCeti.pivotalExactPairing W) ≫
        (ρ_ X).hom)) := by
  rw [TauCeti.rightTrace_tensorObj]
  congr 1
  rw [comp_whiskerRight]
  have h1 : (ρ_ X).inv ≫ X ◁ η_ W Wᘁ ≫ (α_ X W Wᘁ).inv ≫ (f ▷ W) ▷ Wᘁ =
      f ≫ (ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv := by
    calc (ρ_ X).inv ≫ X ◁ η_ W Wᘁ ≫ (α_ X W Wᘁ).inv ≫ (f ▷ W) ▷ Wᘁ
        = (ρ_ X).inv ≫ X ◁ η_ W Wᘁ ≫ f ▷ (W ⊗ Wᘁ) ≫ (α_ Y W Wᘁ).inv := by
            rw [← associator_inv_naturality_left]
      _ = (ρ_ X).inv ≫ (X ◁ η_ W Wᘁ ≫ f ▷ (W ⊗ Wᘁ)) ≫ (α_ Y W Wᘁ).inv := by
            simp only [Category.assoc]
      _ = (ρ_ X).inv ≫ (f ▷ 𝟙_ C ≫ Y ◁ η_ W Wᘁ) ≫ (α_ Y W Wᘁ).inv := by
            rw [← whisker_exchange]
      _ = ((ρ_ X).inv ≫ f ▷ 𝟙_ C) ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv := by
            simp only [Category.assoc]
      _ = f ≫ (ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv := by
            rw [← rightUnitor_inv_naturality, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (· ≫ g ▷ Wᘁ ≫ (α_ X W Wᘁ).hom ≫
      X ◁ @ExactPairing.evaluation _ _ _ Wᘁ W (TauCeti.pivotalExactPairing W) ≫ (ρ_ X).hom) h1

/-- The tensor ideal of negligible morphisms in `SoEvenTilting r k hr hk`: a morphism `f : X ⟶ Y`
is negligible iff `rightTrace (f ≫ g) = 0` for all `g : Y ⟶ X`. -/
noncomputable def negligibleIdeal (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    TauCeti.MonoidalIdeal (SoEvenTilting r k hr hk) where
  hom X Y :=
    { carrier := { f : X ⟶ Y | ∀ g : Y ⟶ X, TauCeti.rightTrace (f ≫ g) = 0 }
      zero_mem' := fun g ↦ by rw [zero_comp, TauCeti.rightTrace_zero]
      add_mem' := fun ha hb g ↦ by
        rw [Preadditive.add_comp, TauCeti.rightTrace_add, ha g, hb g, add_zero]
      neg_mem' := fun ha g ↦ by
        rw [Preadditive.neg_comp, TauCeti.rightTrace_neg, ha g, neg_zero] }
  comp_mem_left := by
    intro X Y Z f g hg k
    rw [Category.assoc, TauCeti.rightTrace_comm f, Category.assoc]
    exact hg (k ≫ f)
  comp_mem_right := by
    intro X Y Z f g hf k
    rw [Category.assoc]
    exact hf (g ≫ k)
  whiskerRight_mem := by
    intro X Y f W hf g
    change TauCeti.rightTrace ((f ▷ W) ≫ g) = 0
    rw [rightTrace_whiskerRight_pull]
    exact hf _
  whiskerLeft_mem := by
    intro W X Y f hf g
    change TauCeti.rightTrace ((W ◁ f) ≫ g) = 0
    have hnat : W ◁ f = (β_ W X).hom ≫ (f ▷ W) ≫ (β_ W Y).inv := by
      have h := BraidedCategory.braiding_naturality_right W f
      rw [← cancel_mono (β_ W Y).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, h]
    rw [hnat, Category.assoc, TauCeti.rightTrace_comm (β_ W X).hom, Category.assoc,
      Category.assoc, rightTrace_whiskerRight_pull]
    exact hf _

@[simp] lemma mem_negligibleIdeal_iff {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {X Y : SoEvenTilting r k hr hk} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal r k hr hk).hom X Y ↔
      ∀ g : Y ⟶ X, TauCeti.rightTrace (f ≫ g) = 0 := Iff.rfl

/-! ### Section 2: Quotient Category and Rigid / Pivotal / Ribbon / Spherical Structure -/

/-- The semisimplified affine $\mathfrak{so}_{2r}$ level-$k$ modular quotient category. -/
abbrev SoEvenModCat (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) : Type 1 :=
  TauCeti.MonoidalQuotient (negligibleIdeal r k hr hk)

/-- The canonical strong monoidal braided linear quotient functor
`SoEvenTilting r k hr hk ⥤ SoEvenModCat r k hr hk`. -/
noncomputable abbrev soEvenQuot (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    SoEvenTilting r k hr hk ⥤ SoEvenModCat r k hr hk :=
  TauCeti.toMonoidalQuotient (negligibleIdeal r k hr hk)

namespace SoEvenModCat

variable {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}

private lemma map_sum_eq {J : Type*} (s : Finset J) {X Y : SoEvenTilting r k hr hk}
    (f : J → (X ⟶ Y)) :
    (soEvenQuot r k hr hk).map (∑ j ∈ s, f j) = ∑ j ∈ s, (soEvenQuot r k hr hk).map (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Functor.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Functor.map_add, ih]

noncomputable instance instHasFiniteBiproducts :
    HasFiniteBiproducts (SoEvenModCat r k hr hk) where
  out n := ⟨fun F ↦ by
    let Q := soEvenQuot r k hr hk
    let G : Fin n → SoEvenTilting r k hr hk := fun j ↦ (F j).as
    refine hasBiproduct_of_total
      { pt := Q.obj (⨁ G)
        π := fun j ↦ Q.map (biproduct.π G j)
        ι := fun j ↦ Q.map (biproduct.ι G j)
        ι_π := fun i j ↦ by
          by_cases h : i = j
          · subst h
            simp only [↓reduceDIte, eqToHom_refl]
            rw [← Functor.map_comp, biproduct.ι_π_self]
            exact Functor.map_id Q (G i)
          · simp only [h, ↓reduceDIte]
            rw [← Functor.map_comp, biproduct.ι_π_ne G h]
            exact Functor.map_zero Q _ _ }
      (by
        dsimp only
        rw [Finset.sum_congr rfl (fun j _ ↦ (Functor.map_comp Q _ _).symm),
          ← map_sum_eq, biproduct.total, Functor.map_id])⟩

instance instHasBinaryBiproducts : HasBinaryBiproducts (SoEvenModCat r k hr hk) :=
  hasBinaryBiproducts_of_finite_biproducts _

instance instHasFiniteProducts : HasFiniteProducts (SoEvenModCat r k hr hk) :=
  ⟨fun _ ↦ inferInstance⟩

private lemma quotientMate_map {X X' Y Y' : SoEvenTilting r k hr hk}
    (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing ((soEvenQuot r k hr hk).obj X) ((soEvenQuot r k hr hk).obj X'))
    (qY : ExactPairing ((soEvenQuot r k hr hk).obj Y) ((soEvenQuot r k hr hk).obj Y'))
    (heX : @ExactPairing.evaluation _ _ _ _ _ qX =
      (soEvenQuot r k hr hk).map (@ExactPairing.evaluation _ _ _ _ _ pX))
    (heY : @ExactPairing.evaluation _ _ _ _ _ qY =
      (soEvenQuot r k hr hk).map (@ExactPairing.evaluation _ _ _ _ _ pY))
    (f : X ⟶ Y) :
    ExactPairing.rightMate qX qY ((soEvenQuot r k hr hk).map f) =
      (soEvenQuot r k hr hk).map (ExactPairing.rightMate pX pY f) := by
  refine @ExactPairing.rightHom_ext _ _ _ _ _ _ qX _ _ ?_
  rw [ExactPairing.rightMate_comp_evaluation, heX, heY,
    CategoryTheory.Quotient.whiskerLeft_map, CategoryTheory.Quotient.map_whiskerRight,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (soEvenQuot r k hr hk).map (ExactPairing.rightMate_comp_evaluation pX pY f).symm

private lemma tensor_evaluation_map (X Y : SoEvenTilting r k hr hk) :
    ε_ ((soEvenQuot r k hr hk).obj X ⊗ (soEvenQuot r k hr hk).obj Y)
        (((soEvenQuot r k hr hk).obj Y)ᘁ ⊗ ((soEvenQuot r k hr hk).obj X)ᘁ) =
      (soEvenQuot r k hr hk).map (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) := by
  let Q := soEvenQuot r k hr hk
  have hL : ε_ (Q.obj X ⊗ Q.obj Y) ((Q.obj Y)ᘁ ⊗ (Q.obj X)ᘁ) =
      (α_ (Q.obj Y)ᘁ (Q.obj X)ᘁ (Q.obj X ⊗ Q.obj Y)).hom ≫
      (Q.obj Y)ᘁ ◁ (α_ (Q.obj X)ᘁ (Q.obj X) (Q.obj Y)).inv ≫
      (Q.obj Y)ᘁ ◁ (ε_ (Q.obj X) (Q.obj X)ᘁ ▷ (Q.obj Y)) ≫
      (Q.obj Y)ᘁ ◁ (λ_ (Q.obj Y)).hom ≫ ε_ (Q.obj Y) (Q.obj Y)ᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  have hR : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫ Yᘁ ◁ (α_ Xᘁ X Y).inv ≫
      Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ≫ Yᘁ ◁ (λ_ Y).hom ≫ ε_ Y Yᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  rw [hL, hR]
  have h1 : (α_ (Q.obj Y)ᘁ (Q.obj X)ᘁ (Q.obj X ⊗ Q.obj Y)).hom =
      Q.map (α_ Yᘁ Xᘁ (X ⊗ Y)).hom :=
    CategoryTheory.Quotient.associator_hom_obj Yᘁ Xᘁ (X ⊗ Y)
  have h2 : (α_ (Q.obj X)ᘁ (Q.obj X) (Q.obj Y)).inv = Q.map (α_ Xᘁ X Y).inv :=
    CategoryTheory.Quotient.associator_inv_obj Xᘁ X Y
  have h3 : ε_ (Q.obj X) (Q.obj X)ᘁ = Q.map (ε_ X Xᘁ) :=
    TauCeti.MonoidalQuotient.evaluation_rightDual_obj X
  have h4 : (λ_ (Q.obj Y)).hom = Q.map (λ_ Y).hom :=
    CategoryTheory.Quotient.leftUnitor_hom_obj Y
  have h5 : ε_ (Q.obj Y) (Q.obj Y)ᘁ = Q.map (ε_ Y Yᘁ) :=
    TauCeti.MonoidalQuotient.evaluation_rightDual_obj Y
  have h2' : (Q.obj Y)ᘁ ◁ (α_ (Q.obj X)ᘁ (Q.obj X) (Q.obj Y)).inv =
      Q.map (Yᘁ ◁ (α_ Xᘁ X Y).inv) := by
    rw [h2]; exact CategoryTheory.Quotient.whiskerLeft_map Yᘁ _
  have h3' : (Q.obj Y)ᘁ ◁ (ε_ (Q.obj X) (Q.obj X)ᘁ ▷ (Q.obj Y)) =
      Q.map (Yᘁ ◁ (ε_ X Xᘁ ▷ Y)) := by
    rw [h3, CategoryTheory.Quotient.map_whiskerRight]
    exact CategoryTheory.Quotient.whiskerLeft_map Yᘁ _
  have h4' : (Q.obj Y)ᘁ ◁ (λ_ (Q.obj Y)).hom = Q.map (Yᘁ ◁ (λ_ Y).hom) := by
    rw [h4]; exact CategoryTheory.Quotient.whiskerLeft_map Yᘁ _
  rw [h1, h2', h3', h4', h5, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp]

/-- Pivotal natural isomorphism on `SoEvenModCat`, descended from `SoEvenTilting`. -/
noncomputable def pivotalIso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    𝟭 (SoEvenModCat r k hr hk) ≅
      TauCeti.doubleRightDualFunctor (SoEvenModCat r k hr hk) :=
  NatIso.ofComponents
    (fun X ↦ (soEvenQuot r k hr hk).mapIso (TauCeti.pivotalIsoApp X.as))
    (fun {X Y} f ↦ by
      obtain ⟨g, rfl⟩ := (soEvenQuot r k hr hk).map_surjective f
      change (soEvenQuot r k hr hk).map g ≫
          (soEvenQuot r k hr hk).map (TauCeti.pivotalIsoApp Y.as).hom =
        (soEvenQuot r k hr hk).map (TauCeti.pivotalIsoApp X.as).hom ≫
          (((soEvenQuot r k hr hk).map g)ᘁ)ᘁ
      rw [TauCeti.MonoidalQuotient.rightAdjointMate_map,
        TauCeti.MonoidalQuotient.rightAdjointMate_map,
        ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (soEvenQuot r k hr hk).map (TauCeti.pivotalIsoApp_hom_naturality g))

noncomputable instance instIsMonoidalPivotalIso :
    NatTrans.IsMonoidal (pivotalIso r k hr hk).hom where
  unit := by
    let Q := soEvenQuot r k hr hk
    rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
      TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
    have h0 := congrArg Q.map (TauCeti.pivotalIsoApp_unit_hom (C := SoEvenTilting r k hr hk))
    rw [TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate, Functor.map_comp] at h0
    let p1 := (RightRigidCategory.rightDual (𝟙_ (SoEvenTilting r k hr hk))).exact
    let p2 : ExactPairing (𝟙_ (SoEvenTilting r k hr hk)) (𝟙_ (SoEvenTilting r k hr hk)) :=
      exactPairingUnit
    let q1 := (RightRigidCategory.rightDual (𝟙_ (SoEvenModCat r k hr hk))).exact
    let q2 : ExactPairing (𝟙_ (SoEvenModCat r k hr hk)) (𝟙_ (SoEvenModCat r k hr hk)) :=
      exactPairingUnit
    have hev1 : @ExactPairing.evaluation _ _ _ _ _ q1 =
        Q.map (@ExactPairing.evaluation _ _ _ _ _ p1) :=
      TauCeti.MonoidalQuotient.evaluation_rightDual_obj _
    have hev2 : @ExactPairing.evaluation _ _ _ _ _ q2 =
        Q.map (@ExactPairing.evaluation _ _ _ _ _ p2) := by
      change (ρ_ (𝟙_ (SoEvenModCat r k hr hk))).hom =
        Q.map (ρ_ (𝟙_ (SoEvenTilting r k hr hk))).hom
      exact CategoryTheory.Quotient.rightUnitor_hom_obj _
    have hinv : (rightDualIso q1 q2).inv = Q.map (rightDualIso p1 p2).inv := by
      rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
      have hid : 𝟙 (𝟙_ (SoEvenModCat r k hr hk)) =
          Q.map (𝟙 (𝟙_ (SoEvenTilting r k hr hk))) := (Functor.map_id Q _).symm
      rw [hid]
      exact quotientMate_map p1 p2 q1 q2 hev1 hev2 (𝟙 _)
    have hhom : (rightDualIso q1 q2).hom = Q.map (rightDualIso p1 p2).hom := by
      rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
      have hid : 𝟙 (𝟙_ (SoEvenModCat r k hr hk)) =
          Q.map (𝟙 (𝟙_ (SoEvenTilting r k hr hk))) := (Functor.map_id Q _).symm
      rw [hid]
      exact quotientMate_map p2 p1 q2 q1 hev2 hev1 (𝟙 _)
    change Q.map (TauCeti.pivotalIsoApp (𝟙_ (SoEvenTilting r k hr hk))).hom =
      (rightDualIso q1 q2).inv ≫ ((rightDualIso q1 q2).hom)ᘁ
    rw [hinv, hhom, TauCeti.MonoidalQuotient.rightAdjointMate_map]
    exact h0
  tensor X Y := by
    let Q := soEvenQuot r k hr hk
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
    have h0_raw := TauCeti.pivotalIsoApp_tensor_hom X.as Y.as
    rw [TauCeti.doubleRightDualFunctor_μ] at h0_raw
    have h0 : Q.map (TauCeti.pivotalIsoApp (X.as ⊗ Y.as)).hom =
        Q.map ((TauCeti.pivotalIsoApp X.as).hom ⊗ₘ (TauCeti.pivotalIsoApp Y.as).hom) ≫
          Q.map (rightDualTensorIso Y.asᘁ X.asᘁ).inv ≫
          Q.map (rightAdjointMate (rightDualTensorIso X.as Y.as).hom) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg Q.map h0_raw
    have h1 : (rightDualTensorIso X Y).hom = Q.map (rightDualTensorIso X.as Y.as).hom := by
      refine @ExactPairing.rightHom_ext _ _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ((X ⊗ Y)ᘁ) inferInstance _ _ ?_
      rw [TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation]
      have hmap := congrArg Q.map
        (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.as Y.as)
      rw [Functor.map_comp] at hmap
      have hev1 : ε_ (X ⊗ Y) (X ⊗ Y)ᘁ = Q.map (ε_ (X.as ⊗ Y.as) (X.as ⊗ Y.as)ᘁ) :=
        TauCeti.MonoidalQuotient.evaluation_rightDual_obj _
      have hev2 : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) = Q.map (ε_ (X.as ⊗ Y.as) (Y.asᘁ ⊗ X.asᘁ)) :=
        tensor_evaluation_map X.as Y.as
      have hwh : Q.map (rightDualTensorIso X.as Y.as).hom ▷ (X ⊗ Y) =
          Q.map ((rightDualTensorIso X.as Y.as).hom ▷ (X.as ⊗ Y.as)) :=
        CategoryTheory.Quotient.map_whiskerRight _ _
      rw [hev1, hev2, hwh]
      exact hmap.symm
    have h2 : (rightDualTensorIso Yᘁ Xᘁ).inv =
        Q.map (rightDualTensorIso Y.asᘁ X.asᘁ).inv := by
      refine @ExactPairing.rightHom_ext _ _ _ (Yᘁ ⊗ Xᘁ) ((Yᘁ ⊗ Xᘁ)ᘁ)
        (((Xᘁ : SoEvenModCat r k hr hk)ᘁ) ⊗ ((Yᘁ : SoEvenModCat r k hr hk)ᘁ))
        inferInstance _ _ ?_
      rw [TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation]
      have hmap := congrArg Q.map
        (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation Y.asᘁ X.asᘁ)
      rw [Functor.map_comp] at hmap
      have hev1 : ε_ (Yᘁ ⊗ Xᘁ) (Yᘁ ⊗ Xᘁ)ᘁ = Q.map (ε_ (Y.asᘁ ⊗ X.asᘁ) (Y.asᘁ ⊗ X.asᘁ)ᘁ) :=
        TauCeti.MonoidalQuotient.evaluation_rightDual_obj _
      have hev2 : ε_ (Yᘁ ⊗ Xᘁ) (((Xᘁ : SoEvenModCat r k hr hk)ᘁ) ⊗
          ((Yᘁ : SoEvenModCat r k hr hk)ᘁ)) =
          Q.map (ε_ (Y.asᘁ ⊗ X.asᘁ) ((X.asᘁ : SoEvenTilting r k hr hk)ᘁ ⊗
            (Y.asᘁ : SoEvenTilting r k hr hk)ᘁ)) :=
        tensor_evaluation_map Y.asᘁ X.asᘁ
      have hwh : Q.map (rightDualTensorIso Y.asᘁ X.asᘁ).inv ▷ (Yᘁ ⊗ Xᘁ) =
          Q.map ((rightDualTensorIso Y.asᘁ X.asᘁ).inv ▷ (Y.asᘁ ⊗ X.asᘁ)) :=
        CategoryTheory.Quotient.map_whiskerRight _ _
      rw [hev1, hev2, hwh]
      exact hmap.symm
    change Q.map (TauCeti.pivotalIsoApp (X.as ⊗ Y.as)).hom =
      (Q.map (TauCeti.pivotalIsoApp X.as).hom ⊗ₘ Q.map (TauCeti.pivotalIsoApp Y.as).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ
    rw [h1, h2, CategoryTheory.Quotient.map_tensorHom_map,
      TauCeti.MonoidalQuotient.rightAdjointMate_map]
    exact h0

noncomputable instance instPivotalCategory :
    TauCeti.PivotalCategory (SoEvenModCat r k hr hk) where
  pivotalIso := pivotalIso r k hr hk
  pivotalIso_isMonoidal := instIsMonoidalPivotalIso

lemma pivotalIsoApp_hom_obj (X : SoEvenTilting r k hr hk) :
    (TauCeti.pivotalIsoApp ((soEvenQuot r k hr hk).obj X)).hom =
      (soEvenQuot r k hr hk).map (TauCeti.pivotalIsoApp X).hom := by
  rw [← TauCeti.pivotalIso_hom_app]
  rfl

lemma pivotalIsoApp_inv_obj (X : SoEvenTilting r k hr hk) :
    (TauCeti.pivotalIsoApp ((soEvenQuot r k hr hk).obj X)).inv =
      (soEvenQuot r k hr hk).map (TauCeti.pivotalIsoApp X).inv := by
  rw [← TauCeti.pivotalIso_inv_app]
  rfl

noncomputable instance instBalancedCategory :
    TauCeti.BalancedCategory (SoEvenModCat r k hr hk) :=
  TauCeti.balancedOfBraidedPivotal (SoEvenModCat r k hr hk)

lemma drinfeldIso_hom_obj (X : SoEvenTilting r k hr hk) :
    (TauCeti.drinfeldIso ((soEvenQuot r k hr hk).obj X)).hom =
      (soEvenQuot r k hr hk).map (TauCeti.drinfeldIso X).hom := by
  let Q := soEvenQuot r k hr hk
  refine @ExactPairing.rightHom_ext _ _ _ (Q.obj X)ᘁ ((Q.obj X)ᘁ)ᘁ (Q.obj X) inferInstance _ _ ?_
  rw [TauCeti.drinfeldIso_hom_comp_evaluation]
  have hmap := congrArg Q.map (TauCeti.drinfeldIso_hom_comp_evaluation X)
  rw [Functor.map_comp] at hmap
  have hev1 : ε_ (Q.obj X) (Q.obj X)ᘁ = Q.map (ε_ X Xᘁ) :=
    TauCeti.MonoidalQuotient.evaluation_rightDual_obj _
  have hev2 : ε_ (Q.obj X)ᘁ (((Q.obj X)ᘁ : SoEvenModCat r k hr hk)ᘁ) =
      Q.map (ε_ Xᘁ ((Xᘁ : SoEvenTilting r k hr hk)ᘁ)) :=
    TauCeti.MonoidalQuotient.evaluation_rightDual_obj _
  have hbr : (β_ (Q.obj X) (Q.obj X)ᘁ).hom = Q.map (β_ X Xᘁ).hom :=
    CategoryTheory.Quotient.braiding_hom _ _ _
  have hwh : Q.map (TauCeti.drinfeldIso X).hom ▷ (Q.obj X)ᘁ =
      Q.map ((TauCeti.drinfeldIso X).hom ▷ Xᘁ) :=
    CategoryTheory.Quotient.map_whiskerRight _ Xᘁ
  rw [hev1, hev2, hbr, hwh, ← Functor.map_comp]
  exact hmap.symm

lemma drinfeldIso_inv_obj (X : SoEvenTilting r k hr hk) :
    (TauCeti.drinfeldIso ((soEvenQuot r k hr hk).obj X)).inv =
      (soEvenQuot r k hr hk).map (TauCeti.drinfeldIso X).inv := by
  let Q := soEvenQuot r k hr hk
  rw [← cancel_mono (TauCeti.drinfeldIso (Q.obj X)).hom, Iso.inv_hom_id, drinfeldIso_hom_obj,
    ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  rfl

lemma twist_hom_app_obj (X : SoEvenTilting r k hr hk) :
    TauCeti.BalancedCategory.twist.hom.app ((soEvenQuot r k hr hk).obj X) =
      (soEvenQuot r k hr hk).map (TauCeti.BalancedCategory.twist.hom.app X) := by
  rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    pivotalIsoApp_hom_obj, drinfeldIso_inv_obj, ← Functor.map_comp]

noncomputable instance instRibbonCategory :
    TauCeti.RibbonCategory (SoEvenModCat r k hr hk) where
  twist_rightDual X := by
    cases X with
    | mk X =>
      change TauCeti.BalancedCategory.twist.hom.app (((soEvenQuot r k hr hk).obj X)ᘁ) =
        (TauCeti.BalancedCategory.twist.hom.app ((soEvenQuot r k hr hk).obj X))ᘁ
      have hL : TauCeti.BalancedCategory.twist.hom.app (((soEvenQuot r k hr hk).obj X)ᘁ) =
          (soEvenQuot r k hr hk).map (TauCeti.BalancedCategory.twist.hom.app Xᘁ) :=
        twist_hom_app_obj Xᘁ
      rw [hL, twist_hom_app_obj X, TauCeti.MonoidalQuotient.rightAdjointMate_map]
      exact congrArg (soEvenQuot r k hr hk).map (TauCeti.RibbonCategory.twist_rightDual X)

noncomputable instance instSphericalCategory :
    TauCeti.SphericalCategory (SoEvenModCat r k hr hk) :=
  TauCeti.sphericalCategory_of_ribbonCategory inferInstance

@[simp] lemma rightTrace_map {X : SoEvenTilting r k hr hk} (f : X ⟶ X) :
    TauCeti.rightTrace ((soEvenQuot r k hr hk).map f) =
      (soEvenQuot r k hr hk).map (TauCeti.rightTrace f) := by
  let Q := soEvenQuot r k hr hk
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, TauCeti.rightTrace_eq_pivotalIsoApp,
    TauCeti.MonoidalQuotient.coevaluation_rightDual_obj, pivotalIsoApp_hom_obj]
  have hev : ε_ (Q.obj X)ᘁ (((Q.obj X)ᘁ : SoEvenModCat r k hr hk)ᘁ) =
      Q.map (ε_ Xᘁ ((Xᘁ : SoEvenTilting r k hr hk)ᘁ)) :=
    TauCeti.MonoidalQuotient.evaluation_rightDual_obj _
  have hw1 : Q.map f ▷ (Q.obj X)ᘁ = Q.map (f ▷ Xᘁ) :=
    CategoryTheory.Quotient.map_whiskerRight f Xᘁ
  have hw2 : Q.map (TauCeti.pivotalIsoApp X).hom ▷ (Q.obj X)ᘁ =
      Q.map ((TauCeti.pivotalIsoApp X).hom ▷ Xᘁ) :=
    CategoryTheory.Quotient.map_whiskerRight _ Xᘁ
  rw [hev, hw1, hw2, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]

@[simp] lemma trace_map {X : SoEvenTilting r k hr hk} (f : X ⟶ X) :
    TauCeti.trace ((soEvenQuot r k hr hk).map f) =
      (soEvenQuot r k hr hk).map (TauCeti.trace f) := by
  rw [TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace, rightTrace_map]

@[simp] lemma quantumDim_obj (X : SoEvenTilting r k hr hk) :
    TauCeti.quantumDim ((soEvenQuot r k hr hk).obj X) =
      (soEvenQuot r k hr hk).map (TauCeti.quantumDim X) := by
  rw [← TauCeti.trace_id, ← TauCeti.trace_id, ← (soEvenQuot r k hr hk).map_id, trace_map]

@[simp] lemma hopfLink_obj (X Y : SoEvenTilting r k hr hk) :
    hopfLink ((soEvenQuot r k hr hk).obj X) ((soEvenQuot r k hr hk).obj Y) =
      (soEvenQuot r k hr hk).map (hopfLink X Y) := by
  rw [hopfLink_def, hopfLink_def]
  have h1 : (β_ ((soEvenQuot r k hr hk).obj X) ((soEvenQuot r k hr hk).obj Y)).hom =
      (soEvenQuot r k hr hk).map (β_ X Y).hom :=
    CategoryTheory.Quotient.braiding_hom _ _ _
  have h2 : (β_ ((soEvenQuot r k hr hk).obj Y) ((soEvenQuot r k hr hk).obj X)).hom =
      (soEvenQuot r k hr hk).map (β_ Y X).hom :=
    CategoryTheory.Quotient.braiding_hom _ _ _
  rw [h1, h2, ← Functor.map_comp, trace_map]

/-! ### Section 3: Canonical Alcove Objects, Negligible Vanishing, and Decomposition -/

/-- Canonical alcove object in `SoEvenModCat r k hr hk`. -/
noncomputable abbrev alcoveObjQ (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenModCat r k hr hk :=
  (soEvenQuot r k hr hk).obj (SoEvenTilting.alcoveObj r k hr hk v)

/-- Negligible objects in `SoEvenTilting` become zero objects in `SoEvenModCat`. -/
lemma isZero_of_negligible {N : SoEvenTilting r k hr hk} (hN : IsNegligibleObj N.obj) :
    IsZero ((soEvenQuot r k hr hk).obj N) := by
  rw [TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff]
  intro g
  apply ObjectProperty.hom_ext
  rw [Category.id_comp, SoEvenTilting.rightTrace_hom]
  exact hN g.hom

/-- Every morphism between distinct alcove objects in `SoEvenModCat` vanishes. -/
lemma alcoveObjQ_hom_eq_zero_of_ne {u v : soEvenAlcove r k} (hne : u ≠ v)
    (f : alcoveObjQ r k hr hk u ⟶ alcoveObjQ r k hr hk v) : f = 0 := by
  obtain ⟨g, rfl⟩ := (soEvenQuot r k hr hk).map_surjective f
  have hg : g = 0 := ObjectProperty.hom_ext _ (alcoveRibbonMod_hom_eq_zero_of_ne hr hk hne g.hom)
  rw [hg]
  exact Functor.map_zero (soEvenQuot r k hr hk) _ _

/-- Every endomorphism of an alcove object in `SoEvenModCat` is a scalar multiple of `𝟙`. -/
lemma alcoveObjQ_end_eq_smul (v : soEvenAlcove r k)
    (f : alcoveObjQ r k hr hk v ⟶ alcoveObjQ r k hr hk v) :
    ∃ c : ℂ, f = c • 𝟙 (alcoveObjQ r k hr hk v) := by
  obtain ⟨g, rfl⟩ := (soEvenQuot r k hr hk).map_surjective f
  obtain ⟨c, hc⟩ := alcoveRibbonMod_end_eq_smul hr hk v g.hom
  have hg : g = c • 𝟙 (SoEvenTilting.alcoveObj r k hr hk v) := ObjectProperty.hom_ext _ hc
  rw [hg, Functor.map_smul, Functor.map_id]
  exact ⟨c, rfl⟩

/-- Scalar multiples of the identity on `alcoveObjQ v` are injected from `ℂ`. -/
lemma alcoveObjQ_smul_id_inj (v : soEvenAlcove r k) {c d : ℂ}
    (h : c • 𝟙 (alcoveObjQ r k hr hk v) = d • 𝟙 (alcoveObjQ r k hr hk v)) : c = d := by
  have hsub : (soEvenQuot r k hr hk).map
      ((c - d) • 𝟙 (SoEvenTilting.alcoveObj r k hr hk v)) = 0 := by
    rw [Functor.map_smul, Functor.map_id, sub_smul, sub_eq_zero]
    exact h
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff] at hsub
  have htr := congrArg
    (fun m : 𝟙_ (SoEvenTilting r k hr hk) ⟶ 𝟙_ (SoEvenTilting r k hr hk) ↦
      SoEvenMod.unitScalar m.hom.hom)
    (hsub (𝟙 _))
  rw [Category.comp_id, SoEvenTilting.rightTrace_hom] at htr
  have hval : SoEvenMod.unitScalar
      (TauCeti.rightTrace ((c - d) • 𝟙 (alcoveRibbonMod r k hr hk v))).hom =
      (c - d) * soEvenSMatrix r k (soEvenUnit r k) v :=
    alcoveRibbonMod_rightTrace_smul hr hk v (c - d)
  have h0 : SoEvenMod.unitScalar
      (0 : 𝟙_ (SoEvenRibbonAt r k hr) ⟶ 𝟙_ (SoEvenRibbonAt r k hr)).hom = 0 := rfl
  change SoEvenMod.unitScalar
      (TauCeti.rightTrace ((c - d) • 𝟙 (alcoveRibbonMod r k hr hk v))).hom =
      SoEvenMod.unitScalar
        (0 : 𝟙_ (SoEvenRibbonAt r k hr) ⟶ 𝟙_ (SoEvenRibbonAt r k hr)).hom at htr
  rw [hval, h0] at htr
  exact sub_eq_zero.mp ((mul_eq_zero.mp htr).resolve_right (soEvenSMatrix_unit_left_ne_zero hr v))

/-- Extract the unique scalar coefficient of an endomorphism of `alcoveObjQ v`. -/
noncomputable def alcoveQScalar (v : soEvenAlcove r k)
    (f : alcoveObjQ r k hr hk v ⟶ alcoveObjQ r k hr hk v) : ℂ :=
  Classical.choose (alcoveObjQ_end_eq_smul (hr := hr) (hk := hk) v f)

lemma alcoveQScalar_spec (v : soEvenAlcove r k)
    (f : alcoveObjQ r k hr hk v ⟶ alcoveObjQ r k hr hk v) :
    f = alcoveQScalar v f • 𝟙 (alcoveObjQ r k hr hk v) :=
  Classical.choose_spec (alcoveObjQ_end_eq_smul (hr := hr) (hk := hk) v f)

@[simp] lemma alcoveQScalar_smul_id (v : soEvenAlcove r k) (c : ℂ) :
    alcoveQScalar (hr := hr) (hk := hk) v (c • 𝟙 (alcoveObjQ r k hr hk v)) = c :=
  alcoveObjQ_smul_id_inj v (alcoveQScalar_spec v _).symm

@[simp] lemma alcoveQScalar_id (v : soEvenAlcove r k) :
    alcoveQScalar (hr := hr) (hk := hk) v (𝟙 (alcoveObjQ r k hr hk v)) = 1 := by
  simpa only [one_smul] using alcoveQScalar_smul_id (hr := hr) (hk := hk) v 1

@[simp] lemma alcoveQScalar_zero (v : soEvenAlcove r k) :
    alcoveQScalar (hr := hr) (hk := hk) v 0 = 0 := by
  simpa only [zero_smul] using alcoveQScalar_smul_id (hr := hr) (hk := hk) v 0

lemma alcoveQScalar_add (v : soEvenAlcove r k)
    (f g : alcoveObjQ r k hr hk v ⟶ alcoveObjQ r k hr hk v) :
    alcoveQScalar v (f + g) = alcoveQScalar v f + alcoveQScalar v g := by
  apply alcoveObjQ_smul_id_inj v
  rw [← alcoveQScalar_spec v (f + g), add_smul, ← alcoveQScalar_spec v f, ← alcoveQScalar_spec v g]

lemma alcoveQScalar_smul (v : soEvenAlcove r k) (a : ℂ)
    (f : alcoveObjQ r k hr hk v ⟶ alcoveObjQ r k hr hk v) :
    alcoveQScalar v (a • f) = a * alcoveQScalar v f := by
  apply alcoveObjQ_smul_id_inj v
  rw [← alcoveQScalar_spec v (a • f), mul_smul, ← alcoveQScalar_spec v f]

lemma alcoveObjQ_id_ne_zero (v : soEvenAlcove r k) :
    𝟙 (alcoveObjQ r k hr hk v) ≠ 0 := by
  intro h
  have h10 : (1 : ℂ) = 0 := alcoveObjQ_smul_id_inj v (by simpa only [one_smul, zero_smul] using h)
  exact one_ne_zero h10

/-- The tensor unit in `SoEvenModCat` is isomorphic to `alcoveObjQ (soEvenUnit r k)`. -/
lemma alcoveObjQ_unit_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    Nonempty (alcoveObjQ r k hr hk (soEvenUnit r k) ≅ 𝟙_ (SoEvenModCat r k hr hk)) := by
  obtain ⟨e⟩ := alcoveRibbonMod_unit_iso r k hr hk
  exact ⟨(soEvenQuot r k hr hk).mapIso ((isTiltingObj r k hr hk).isoMk e)⟩

/-- Scalar projection on `End (𝟙_ (SoEvenModCat r k hr hk))`. -/
lemma unit_map_eq_smul
    (a : 𝟙_ (SoEvenTilting r k hr hk) ⟶ 𝟙_ (SoEvenTilting r k hr hk)) :
    (soEvenQuot r k hr hk).map a =
      SoEvenMod.unitScalar a.hom.hom • 𝟙 (𝟙_ (SoEvenModCat r k hr hk)) := by
  have ha := SoEvenTilting.endUnit_eq_smul a
  conv_lhs => rw [ha]
  rw [Functor.map_smul, Functor.map_id]
  rfl

/-- Every endomorphism of the tensor unit in `SoEvenModCat` is a scalar multiple of `𝟙`. -/
lemma endUnit_eq_smul
    (a : 𝟙_ (SoEvenModCat r k hr hk) ⟶ 𝟙_ (SoEvenModCat r k hr hk)) :
    ∃ c : ℂ, a = c • 𝟙 (𝟙_ (SoEvenModCat r k hr hk)) := by
  obtain ⟨b, rfl⟩ := (soEvenQuot r k hr hk).map_surjective a
  exact ⟨SoEvenMod.unitScalar b.hom.hom, unit_map_eq_smul b⟩

/-- Scalar multiples of `𝟙` on the tensor unit of `SoEvenModCat` are injective. -/
lemma endUnit_smul_id_inj {c d : ℂ}
    (h : c • 𝟙 (𝟙_ (SoEvenModCat r k hr hk)) = d • 𝟙 (𝟙_ (SoEvenModCat r k hr hk))) : c = d := by
  obtain ⟨e⟩ := alcoveObjQ_unit_iso r k hr hk
  have h1 := congrArg (fun g ↦ e.hom ≫ g ≫ e.inv) h
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, e.hom_inv_id] at h1
  exact alcoveObjQ_smul_id_inj (hr := hr) (hk := hk) (soEvenUnit r k) h1

/-- Canonical nested biproduct of alcove objects with multiplicities `n`. -/
noncomputable abbrev alcoveSumQ (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (n : soEvenAlcove r k → ℕ) :
    SoEvenModCat r k hr hk :=
  ⨁ fun v : soEvenAlcove r k ↦ ⨁ fun _ : Fin (n v) ↦ alcoveObjQ r k hr hk v

private noncomputable def biprodZeroRightIsoQ {X Z : SoEvenModCat r k hr hk} (hZ : IsZero Z) :
    X ⊞ Z ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.id_comp]
    · exact hZ.eq_of_tgt _ _
  inv_hom_id := biprod.inl_fst

/-- Every object of `SoEvenModCat` is isomorphic to a finite nested biproduct `alcoveSumQ n`. -/
lemma exists_iso_alcoveSumQ (X : SoEvenModCat r k hr hk) :
    ∃ n : soEvenAlcove r k → ℕ, Nonempty (X ≅ alcoveSumQ r k hr hk n) := by
  let Q := soEvenQuot r k hr hk
  obtain ⟨n, N, hN, ⟨e⟩⟩ := X.as.property
  let S : SoEvenTilting r k hr hk :=
    ⟨alcoveSum r k hr hk n, isTiltingObj_biproduct fun v ↦
      isTiltingObj_biproduct fun _ : Fin (n v) ↦ isTiltingObj_alcove hr hk v⟩
  let Nt : SoEvenTilting r k hr hk := ⟨N, isTiltingObj_negligible hN⟩
  have hbip : isTiltingObj r k hr hk (alcoveSum r k hr hk n ⊞ N) :=
    isTiltingObj_biprod S.property Nt.property
  let SN : SoEvenTilting r k hr hk := ⟨alcoveSum r k hr hk n ⊞ N, hbip⟩
  have eTilt : X.as ≅ SN := (isTiltingObj r k hr hk).isoMk e
  let mfst : SN ⟶ S := ObjectProperty.homMk biprod.fst
  let msnd : SN ⟶ Nt := ObjectProperty.homMk biprod.snd
  let minl : S ⟶ SN := ObjectProperty.homMk biprod.inl
  let minr : Nt ⟶ SN := ObjectProperty.homMk biprod.inr
  have eBip : Q.obj SN ≅ Q.obj S ⊞ Q.obj Nt :=
    { hom := biprod.lift (Q.map mfst) (Q.map msnd)
      inv := biprod.desc (Q.map minl) (Q.map minr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add]
        have htot : mfst ≫ minl + msnd ≫ minr = 𝟙 SN := by
          apply ObjectProperty.hom_ext
          exact biprod.total
        rw [htot, Functor.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp only [Category.assoc, Category.comp_id, biprod.inl_desc_assoc,
            biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd,
            biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
            ← Functor.map_comp]
        · have h : minl ≫ mfst = 𝟙 S := by apply ObjectProperty.hom_ext; exact biprod.inl_fst
          rw [h, Functor.map_id]
        · have h : minl ≫ msnd = 0 := by apply ObjectProperty.hom_ext; exact biprod.inl_snd
          rw [h, Functor.map_zero]
        · have h : minr ≫ mfst = 0 := by apply ObjectProperty.hom_ext; exact biprod.inr_fst
          rw [h, Functor.map_zero]
        · have h : minr ≫ msnd = 𝟙 Nt := by apply ObjectProperty.hom_ext; exact biprod.inr_snd
          rw [h, Functor.map_id] }
  let innerFam (v : soEvenAlcove r k) : Fin (n v) → SoEvenRibbonAt r k hr :=
    fun _ ↦ alcoveRibbonMod r k hr hk v
  let inner (v : soEvenAlcove r k) : SoEvenTilting r k hr hk :=
    ⟨⨁ innerFam v, isTiltingObj_biproduct fun _ : Fin (n v) ↦ isTiltingObj_alcove hr hk v⟩
  let mπIn (v : soEvenAlcove r k) (i : Fin (n v)) :
      inner v ⟶ SoEvenTilting.alcoveObj r k hr hk v :=
    ObjectProperty.homMk (biproduct.π (innerFam v) i)
  let mιIn (v : soEvenAlcove r k) (i : Fin (n v)) :
      SoEvenTilting.alcoveObj r k hr hk v ⟶ inner v :=
    ObjectProperty.homMk (biproduct.ι (innerFam v) i)
  have eInner (v : soEvenAlcove r k) :
      Q.obj (inner v) ≅ ⨁ fun _ : Fin (n v) ↦ alcoveObjQ r k hr hk v :=
    { hom := biproduct.lift fun i ↦ Q.map (mπIn v i)
      inv := biproduct.desc fun i ↦ Q.map (mιIn v i)
      hom_inv_id := by
        rw [biproduct.lift_desc]
        rw [Finset.sum_congr rfl (fun i _ ↦ (Functor.map_comp Q _ _).symm), ← map_sum_eq]
        have htot : (∑ i : Fin (n v), mπIn v i ≫ mιIn v i) = 𝟙 (inner v) := by
          apply ObjectProperty.hom_ext
          have hsum : ∀ (s : Finset (Fin (n v))) (g : Fin (n v) → (inner v ⟶ inner v)),
              (∑ j ∈ s, g j).hom = ∑ j ∈ s, (g j).hom := fun s g ↦ by
            induction s using Finset.induction with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
          rw [hsum]
          exact biproduct.total
        rw [htot, Functor.map_id]
      inv_hom_id := by
        classical
        apply biproduct.hom_ext'; intro i
        apply biproduct.hom_ext; intro j
        simp only [Category.assoc, Category.comp_id]
        rw [biproduct.ι_desc_assoc, biproduct.lift_π, ← Functor.map_comp, biproduct.ι_π]
        split_ifs with h
        · subst h
          have heq : mιIn v i ≫ mπIn v i = 𝟙 (SoEvenTilting.alcoveObj r k hr hk v) := by
            apply ObjectProperty.hom_ext; exact biproduct.ι_π_self (innerFam v) i
          rw [heq, Functor.map_id, eqToHom_refl]
        · have heq : mιIn v i ≫ mπIn v j = 0 := by
            apply ObjectProperty.hom_ext; exact biproduct.ι_π_ne (innerFam v) h
          rw [heq, Functor.map_zero] }
  let outerFam : soEvenAlcove r k → SoEvenRibbonAt r k hr := fun v ↦ ⨁ innerFam v
  let mπOut (v : soEvenAlcove r k) : S ⟶ inner v :=
    ObjectProperty.homMk (biproduct.π outerFam v)
  let mιOut (v : soEvenAlcove r k) : inner v ⟶ S :=
    ObjectProperty.homMk (biproduct.ι outerFam v)
  have eOuter : Q.obj S ≅ ⨁ fun v : soEvenAlcove r k ↦ Q.obj (inner v) :=
    { hom := biproduct.lift fun v ↦ Q.map (mπOut v)
      inv := biproduct.desc fun v ↦ Q.map (mιOut v)
      hom_inv_id := by
        rw [biproduct.lift_desc]
        rw [Finset.sum_congr rfl (fun v _ ↦ (Functor.map_comp Q _ _).symm), ← map_sum_eq]
        have htot : (∑ v : soEvenAlcove r k, mπOut v ≫ mιOut v) = 𝟙 S := by
          apply ObjectProperty.hom_ext
          have hsum : ∀ (s : Finset (soEvenAlcove r k)) (g : soEvenAlcove r k → (S ⟶ S)),
              (∑ v ∈ s, g v).hom = ∑ v ∈ s, (g v).hom := fun s g ↦ by
            classical
            induction s using Finset.induction with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
          rw [hsum]
          exact biproduct.total
        rw [htot, Functor.map_id]
      inv_hom_id := by
        classical
        apply biproduct.hom_ext'; intro u
        apply biproduct.hom_ext; intro v
        simp only [Category.assoc, Category.comp_id]
        rw [biproduct.ι_desc_assoc, biproduct.lift_π, ← Functor.map_comp, biproduct.ι_π]
        split_ifs with h
        · subst h
          have heq : mιOut u ≫ mπOut u = 𝟙 (inner u) := by
            apply ObjectProperty.hom_ext; exact biproduct.ι_π_self outerFam u
          rw [heq, Functor.map_id, eqToHom_refl]
        · have heq : mιOut u ≫ mπOut v = 0 := by
            apply ObjectProperty.hom_ext; exact biproduct.ι_π_ne outerFam h
          rw [heq, Functor.map_zero] }
  have hQ0 : IsZero (Q.obj Nt) := isZero_of_negligible hN
  refine ⟨n, ⟨Q.mapIso eTilt ≪≫ eBip ≪≫ biprodZeroRightIsoQ hQ0 ≪≫
    eOuter ≪≫ biproduct.mapIso eInner⟩⟩

/-- Inner biproduct inclusion for `alcoveSumQ`. -/
noncomputable abbrev alcoveInQ (n : soEvenAlcove r k → ℕ)
    (v : soEvenAlcove r k) (i : Fin (n v)) :
    alcoveObjQ r k hr hk v ⟶ ⨁ fun _ : Fin (n v) ↦ alcoveObjQ r k hr hk v :=
  biproduct.ι (fun _ : Fin (n v) ↦ alcoveObjQ r k hr hk v) i

/-- Outer biproduct inclusion for `alcoveSumQ`. -/
noncomputable abbrev alcoveOutQ (n : soEvenAlcove r k → ℕ) (v : soEvenAlcove r k) :
    (⨁ fun _ : Fin (n v) ↦ alcoveObjQ r k hr hk v) ⟶ alcoveSumQ r k hr hk n :=
  biproduct.ι (fun w : soEvenAlcove r k ↦ ⨁ fun _ : Fin (n w) ↦ alcoveObjQ r k hr hk w) v

/-- Canonical `ℂ`-linear equivalence `(alcoveObjQ v ⟶ alcoveSumQ n) ≃ₗ[ℂ] (Fin (n v) → ℂ)`. -/
noncomputable def homAlcoveSumQEquiv (v : soEvenAlcove r k) (n : soEvenAlcove r k → ℕ) :
    (alcoveObjQ r k hr hk v ⟶ alcoveSumQ r k hr hk n) ≃ₗ[ℂ] (Fin (n v) → ℂ) where
  toFun f i := alcoveQScalar v (f ≫ biproduct.π _ v ≫ biproduct.π _ i)
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, Preadditive.add_comp, alcoveQScalar_add]
  map_smul' a f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Linear.smul_comp, RingHom.id_apply, alcoveQScalar_smul]
  invFun c := (∑ i : Fin (n v), c i • alcoveInQ n v i) ≫ alcoveOutQ n v
  left_inv f := by
    dsimp only
    apply biproduct.hom_ext; intro w
    by_cases h : v = w
    · subst h
      apply biproduct.hom_ext; intro j
      rw [Category.assoc, Category.assoc, biproduct.ι_π_self_assoc, Preadditive.sum_comp]
      rw [Finset.sum_eq_single j]
      · rw [Linear.smul_comp, biproduct.ι_π_self, ← alcoveQScalar_spec v]
        simp only [Category.assoc]
      · intro i _ hij
        rw [Linear.smul_comp, biproduct.ι_π_ne _ hij, smul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · rw [Category.assoc, biproduct.ι_π_ne _ h, comp_zero]
      apply biproduct.hom_ext; intro j
      rw [zero_comp]
      exact (alcoveObjQ_hom_eq_zero_of_ne h _).symm
  right_inv c := by
    ext j
    change alcoveQScalar v
      (((∑ i : Fin (n v), c i • alcoveInQ n v i) ≫ alcoveOutQ n v) ≫
        biproduct.π _ v ≫ biproduct.π _ j) = c j
    rw [Category.assoc, biproduct.ι_π_self_assoc, Preadditive.sum_comp]
    rw [Finset.sum_eq_single j]
    · rw [Linear.smul_comp, biproduct.ι_π_self, alcoveQScalar_smul_id]
    · intro i _ hij
      rw [Linear.smul_comp, biproduct.ι_π_ne _ hij, smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Every hom-space `(alcoveObjQ v ⟶ X)` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalHomFromAlcove (v : soEvenAlcove r k) (X : SoEvenModCat r k hr hk) :
    Module.Finite ℂ (alcoveObjQ r k hr hk v ⟶ X) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ X
  let eLin : (alcoveObjQ r k hr hk v ⟶ X) ≃ₗ[ℂ] (Fin (n v) → ℂ) :=
    { toFun := fun f ↦ homAlcoveSumQEquiv v n (f ≫ e.hom)
      invFun := fun c ↦ (homAlcoveSumQEquiv v n).symm c ≫ e.inv
      map_add' := fun f g ↦ by rw [Preadditive.add_comp, map_add]
      map_smul' := fun a f ↦ by rw [Linear.smul_comp, map_smul]; rfl
      left_inv := fun f ↦ by
        simp only [LinearEquiv.symm_apply_apply, Category.assoc, e.hom_inv_id, Category.comp_id]
      right_inv := fun c ↦ by
        simp only [Category.assoc, e.inv_hom_id, Category.comp_id, LinearEquiv.apply_symm_apply] }
  exact Module.Finite.equiv eLin.symm

/-! ### Section 4: Yoneda Equivalence, Abelianity, Simplicity, and Semisimplicity -/

/-- The Yoneda functor `SoEvenModCat r k hr hk ⥤ (Discrete (soEvenAlcove r k) ⥤ FGModuleCat ℂ)`
sending `X` to the family of finite-dimensional `ℂ`-vector spaces `v ↦ (alcoveObjQ v ⟶ X)`. -/
noncomputable def yonedaFunctor (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    SoEvenModCat r k hr hk ⥤ (Discrete (soEvenAlcove r k) ⥤ FGModuleCat.{0} ℂ) where
  obj X := Discrete.functor fun v ↦ FGModuleCat.of ℂ (alcoveObjQ r k hr hk v ⟶ X)
  map {X Y} f := Discrete.natTrans fun v ↦ FGModuleCat.ofHom
    { toFun := fun g ↦ g ≫ f
      map_add' := fun g₁ g₂ ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun a g ↦ Linear.smul_comp _ _ _ a g f }
  map_id X := by
    ext ⟨v⟩ g
    exact Category.comp_id g
  map_comp {X Y Z} f₁ f₂ := by
    ext ⟨v⟩ g
    exact (Category.assoc g f₁ f₂).symm

instance instFaithfulYonedaFunctor : (yonedaFunctor r k hr hk).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ X
    rw [← cancel_epi e.inv]
    apply biproduct.hom_ext'; intro v
    apply biproduct.hom_ext'; intro i
    have happ := congrArg (fun (α : (yonedaFunctor r k hr hk).obj X ⟶
        (yonedaFunctor r k hr hk).obj Y) ↦
      (α.app ⟨v⟩).hom.hom (alcoveInQ n v i ≫ alcoveOutQ n v ≫ e.inv)) h
    change (alcoveInQ n v i ≫ alcoveOutQ n v ≫ e.inv) ≫ f₁ =
      (alcoveInQ n v i ≫ alcoveOutQ n v ≫ e.inv) ≫ f₂ at happ
    simpa only [Category.assoc] using happ

instance instFullYonedaFunctor : (yonedaFunctor r k hr hk).Full where
  map_surjective {X Y} α := by
    obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ X
    let αmap (v : soEvenAlcove r k) :
        (alcoveObjQ r k hr hk v ⟶ X) →ₗ[ℂ] (alcoveObjQ r k hr hk v ⟶ Y) :=
      (α.app ⟨v⟩).hom.hom
    let f : X ⟶ Y := e.hom ≫ biproduct.desc fun v ↦ biproduct.desc fun i ↦
      αmap v (alcoveInQ n v i ≫ alcoveOutQ n v ≫ e.inv)
    refine ⟨f, ?_⟩
    ext ⟨w⟩ h0
    let h : alcoveObjQ r k hr hk w ⟶ X := h0
    change h ≫ f = αmap w h
    let coeffs : Fin (n w) → ℂ := homAlcoveSumQEquiv w n (h ≫ e.hom)
    have hdecomp : h = ∑ i : Fin (n w), coeffs i • (alcoveInQ n w i ≫ alcoveOutQ n w ≫ e.inv) := by
      have h1 := (homAlcoveSumQEquiv w n).left_inv (h ≫ e.hom)
      have h2 := congrArg (· ≫ e.inv) h1
      simp only [Category.assoc, e.hom_inv_id, Category.comp_id] at h2
      rw [← h2]
      change ((∑ i : Fin (n w), coeffs i • alcoveInQ n w i) ≫ alcoveOutQ n w) ≫ e.inv = _
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Linear.smul_comp, Category.assoc]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    conv_lhs => rw [hdecomp]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Linear.smul_comp]
    congr 1
    dsimp only [f]
    rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc,
      biproduct.ι_desc, biproduct.ι_desc]

instance instEssSurjYonedaFunctor : (yonedaFunctor r k hr hk).EssSurj where
  mem_essImage G := by
    let n : soEvenAlcove r k → ℕ := fun v ↦ Module.finrank ℂ (G.obj ⟨v⟩)
    refine ⟨alcoveSumQ r k hr hk n, ⟨Discrete.natIso fun ⟨v⟩ ↦ ?_⟩⟩
    have hdim : Module.finrank ℂ (alcoveObjQ r k hr hk v ⟶ alcoveSumQ r k hr hk n) =
        Module.finrank ℂ (G.obj ⟨v⟩) := by
      rw [(homAlcoveSumQEquiv (hr := hr) (hk := hk) v n).finrank_eq, Module.finrank_pi,
        Fintype.card_fin]
    have eLin : (alcoveObjQ r k hr hk v ⟶ alcoveSumQ r k hr hk n) ≃ₗ[ℂ] (G.obj ⟨v⟩) :=
      LinearEquiv.ofFinrankEq _ _ hdim
    exact eLin.toFGModuleCatIso

instance instIsEquivalenceYonedaFunctor : (yonedaFunctor r k hr hk).IsEquivalence where

/-- `SoEvenModCat r k hr hk` is an abelian category, transferred from
`Discrete (soEvenAlcove r k) ⥤ FGModuleCat ℂ` along `yonedaFunctor`. -/
noncomputable instance instAbelian : Abelian (SoEvenModCat r k hr hk) :=
  abelianOfEquivalence (yonedaFunctor r k hr hk)

/-- Every canonical alcove object `alcoveObjQ v` is simple in `SoEvenModCat`. -/
instance instSimpleAlcoveObjQ (v : soEvenAlcove r k) : Simple (alcoveObjQ r k hr hk v) where
  mono_isIso_iff_nonzero {Y} f hf := by
    constructor
    · intro hiso h0
      have hid : inv f ≫ (0 : Y ⟶ alcoveObjQ r k hr hk v) = 𝟙 (alcoveObjQ r k hr hk v) :=
        (congrArg (inv f ≫ ·) h0).symm.trans (IsIso.inv_hom_id f)
      rw [comp_zero] at hid
      exact alcoveObjQ_id_ne_zero v hid.symm
    · intro hne
      obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ Y
      let g : alcoveSumQ r k hr hk n ⟶ alcoveObjQ r k hr hk v := e.inv ≫ f
      have hg_mono : Mono g := mono_comp e.inv f
      have hnw : ∀ w : soEvenAlcove r k, w ≠ v → n w = 0 := by
        intro w hw
        by_contra hpos
        have i0 : Fin (n w) := ⟨0, Nat.pos_of_ne_zero hpos⟩
        let ι0 : alcoveObjQ r k hr hk w ⟶ alcoveSumQ r k hr hk n :=
          alcoveInQ n w i0 ≫ alcoveOutQ n w
        have hcomp : ι0 ≫ g = 0 ≫ g := by
          rw [zero_comp]
          exact alcoveObjQ_hom_eq_zero_of_ne hw (ι0 ≫ g)
        have hι0 : ι0 = 0 := hg_mono.right_cancellation _ _ hcomp
        have hret : ι0 ≫ biproduct.π _ w ≫ biproduct.π _ i0 = 𝟙 (alcoveObjQ r k hr hk w) := by
          dsimp only [ι0]
          rw [Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self]
        rw [hι0, zero_comp] at hret
        exact alcoveObjQ_id_ne_zero w hret.symm
      have hnv_le : n v ≤ 1 := by
        by_contra hgt
        push Not at hgt
        let i0 : Fin (n v) := ⟨0, by omega⟩
        let i1 : Fin (n v) := ⟨1, by omega⟩
        have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        let ι0 : alcoveObjQ r k hr hk v ⟶ alcoveSumQ r k hr hk n :=
          alcoveInQ n v i0 ≫ alcoveOutQ n v
        let ι1 : alcoveObjQ r k hr hk v ⟶ alcoveSumQ r k hr hk n :=
          alcoveInQ n v i1 ≫ alcoveOutQ n v
        let c0 : ℂ := alcoveQScalar v (ι0 ≫ g)
        let c1 : ℂ := alcoveQScalar v (ι1 ≫ g)
        by_cases hc : c0 = 0 ∧ c1 = 0
        · have h0g : ι0 ≫ g = 0 ≫ g := by
            rw [zero_comp, alcoveQScalar_spec v (ι0 ≫ g)]
            change c0 • 𝟙 _ = 0
            rw [hc.1, zero_smul]
          have hι0 : ι0 = 0 := hg_mono.right_cancellation _ _ h0g
          have hret : ι0 ≫ biproduct.π _ v ≫ biproduct.π _ i0 = 𝟙 _ := by
            dsimp only [ι0]; rw [Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self]
          rw [hι0, zero_comp] at hret
          exact alcoveObjQ_id_ne_zero v hret.symm
        · let u : alcoveObjQ r k hr hk v ⟶ alcoveSumQ r k hr hk n := c1 • ι0 - c0 • ι1
          have hug : u ≫ g = 0 ≫ g := by
            rw [zero_comp]
            dsimp only [u]
            rw [Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
              alcoveQScalar_spec v (ι0 ≫ g), alcoveQScalar_spec v (ι1 ≫ g)]
            change c1 • (c0 • 𝟙 _) - c0 • (c1 • 𝟙 _) = 0
            rw [smul_smul, smul_smul, mul_comm c1 c0, sub_self]
          have hu0 : u = 0 := hg_mono.right_cancellation _ _ hug
          have hp0 : u ≫ biproduct.π _ v ≫ biproduct.π _ i0 = c1 • 𝟙 _ := by
            dsimp only [u, ι0, ι1]
            rw [Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
              Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self,
              Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_ne _ h01.symm,
              smul_zero, sub_zero]
          have hp1 : u ≫ biproduct.π _ v ≫ biproduct.π _ i1 = -(c0 • 𝟙 _) := by
            dsimp only [u, ι0, ι1]
            rw [Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
              Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_ne _ h01,
              smul_zero, zero_sub,
              Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self]
          rw [hu0, zero_comp] at hp0 hp1
          have hc1 : c1 = 0 :=
            alcoveObjQ_smul_id_inj v (by simpa only [zero_smul] using hp0.symm)
          have hc0 : c0 = 0 :=
            alcoveObjQ_smul_id_inj (hr := hr) (hk := hk) v
              (by simpa only [zero_smul] using neg_eq_zero.mp hp1.symm)
          exact hc ⟨hc0, hc1⟩
      have hnv_ne0 : n v ≠ 0 := by
        intro h0
        have hid0 : 𝟙 (alcoveSumQ r k hr hk n) = 0 := by
          apply biproduct.hom_ext'; intro w
          apply biproduct.hom_ext'; intro i
          by_cases hw : w = v
          · subst hw; exact absurd i.isLt (by omega)
          · exact absurd i.isLt (by have := hnw w hw; omega)
        have hg0 : g = 0 := by rw [← Category.id_comp g, hid0, zero_comp]
        have hf0 : f = 0 := by
          rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc]
          change e.hom ≫ g = 0
          rw [hg0, comp_zero]
        exact hne hf0
      have hnv1 : n v = 1 := by omega
      let i0 : Fin (n v) := ⟨0, by omega⟩
      let eSingle : alcoveSumQ r k hr hk n ≅ alcoveObjQ r k hr hk v :=
        { hom := biproduct.π _ v ≫ biproduct.π _ i0
          inv := alcoveInQ n v i0 ≫ alcoveOutQ n v
          hom_inv_id := by
            apply biproduct.hom_ext'; intro w
            apply biproduct.hom_ext'; intro i
            by_cases hw : w = v
            · subst hw
              have hi : i = i0 := Fin.ext (by omega)
              subst hi
              simp only [Category.comp_id, Category.assoc]
              rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self_assoc]
            · exact absurd i.isLt (by have := hnw w hw; omega)
          inv_hom_id := by
            rw [Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self] }
      let c : ℂ := alcoveQScalar v (eSingle.inv ≫ g)
      have hc0 : c ≠ 0 := by
        intro hc
        have hcomp : eSingle.inv ≫ g = 0 := by
          rw [alcoveQScalar_spec v (eSingle.inv ≫ g)]
          change c • 𝟙 _ = 0
          rw [hc, zero_smul]
        have hg0 : g = 0 := by
          rw [← Category.id_comp g, ← eSingle.hom_inv_id, Category.assoc, hcomp, comp_zero]
        have hf0 : f = 0 := by
          rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc]
          change e.hom ≫ g = 0
          rw [hg0, comp_zero]
        exact hne hf0
      have hfg : f = (e.hom ≫ eSingle.hom) ≫ (c • 𝟙 (alcoveObjQ r k hr hk v)) := by
        rw [← alcoveQScalar_spec v (eSingle.inv ≫ g)]
        dsimp only [g]
        rw [Category.assoc, eSingle.hom_inv_id_assoc, e.hom_inv_id_assoc]
      refine ⟨⟨c⁻¹ • (eSingle.inv ≫ e.inv), ?_, ?_⟩⟩
      · rw [hfg]
        simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.id_comp, Category.assoc,
          eSingle.hom_inv_id_assoc, e.hom_inv_id, inv_mul_cancel₀ hc0, one_smul]
      · rw [hfg]
        simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.comp_id, Category.assoc,
          e.inv_hom_id_assoc, eSingle.inv_hom_id, mul_inv_cancel₀ hc0, one_smul]

/-- The tensor unit `𝟙_` is simple in `SoEvenModCat`. -/
instance instSimpleUnit : Simple (𝟙_ (SoEvenModCat r k hr hk)) := by
  obtain ⟨e⟩ := alcoveObjQ_unit_iso r k hr hk
  exact Simple.of_iso e.symm

/-- `End (𝟙_)` is finite-dimensional (in fact 1-dimensional) over `ℂ`. -/
instance instFiniteDimensionalEndUnit :
    FiniteDimensional ℂ (𝟙_ (SoEvenModCat r k hr hk) ⟶ 𝟙_ (SoEvenModCat r k hr hk)) := by
  let eLin : (𝟙_ (SoEvenModCat r k hr hk) ⟶ 𝟙_ (SoEvenModCat r k hr hk)) ≃ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ Classical.choose (endUnit_eq_smul f)
      invFun := fun c ↦ c • 𝟙 (𝟙_ (SoEvenModCat r k hr hk))
      map_add' := fun f g ↦ by
        apply endUnit_smul_id_inj (hr := hr) (hk := hk)
        rw [← Classical.choose_spec (endUnit_eq_smul (f + g)), add_smul,
          ← Classical.choose_spec (endUnit_eq_smul f),
          ← Classical.choose_spec (endUnit_eq_smul g)]
      map_smul' := fun a f ↦ by
        apply endUnit_smul_id_inj (hr := hr) (hk := hk)
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← Classical.choose_spec (endUnit_eq_smul (a • f)), mul_smul,
          ← Classical.choose_spec (endUnit_eq_smul f)]
      left_inv := fun f ↦ (Classical.choose_spec (endUnit_eq_smul f)).symm
      right_inv := fun c ↦ endUnit_smul_id_inj
        (Classical.choose_spec (endUnit_eq_smul (c • 𝟙 _))).symm }
  exact Module.Finite.equiv eLin.symm

/-- Flattening isomorphism between the nested biproduct `alcoveSumQ n` and the sigma-indexed
biproduct `⨁ p : (Σ v, Fin (n v)), alcoveObjQ p.1`. -/
noncomputable def alcoveSumQSigmaIso (n : soEvenAlcove r k → ℕ) :
    alcoveSumQ r k hr hk n ≅
      ⨁ fun p : (v : soEvenAlcove r k) × Fin (n v) ↦ alcoveObjQ r k hr hk p.1 where
  hom := biproduct.lift fun p ↦ biproduct.π _ p.1 ≫ biproduct.π _ p.2
  inv := biproduct.desc fun p ↦ alcoveInQ n p.1 p.2 ≫ alcoveOutQ n p.1
  hom_inv_id := by
    apply biproduct.hom_ext'; intro v
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro w
    apply biproduct.hom_ext; intro j
    rw [Category.assoc, Category.assoc, biproduct.lift_desc]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.comp_id]
    classical
    rw [Finset.sum_eq_single (⟨v, i⟩ : (v : soEvenAlcove r k) × Fin (n v))]
    · rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self_assoc]
    · rintro ⟨v', i'⟩ _ hp
      by_cases hp1 : v = v'
      · subst v'
        have hp2 : i ≠ i' := fun h ↦ hp (by subst h; rfl)
        rw [biproduct.ι_π_self_assoc, ← Category.assoc (biproduct.ι _ i) (biproduct.π _ i'),
          biproduct.ι_π_ne _ hp2, zero_comp]
      · rw [← Category.assoc (biproduct.ι _ v) (biproduct.π _ v'),
          biproduct.ι_π_ne _ hp1, zero_comp, comp_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  inv_hom_id := by
    classical
    apply biproduct.hom_ext'; intro p
    apply biproduct.hom_ext; intro q
    simp only [Category.assoc, Category.comp_id, biproduct.lift_π, biproduct.ι_desc_assoc,
      biproduct.ι_π]
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨v, i⟩; rcases q with ⟨w, j⟩
      dsimp only at h1; subst w
      rw [← Category.assoc (alcoveOutQ n v), biproduct.ι_π_self, Category.id_comp,
        biproduct.ι_π]
      by_cases h2 : i = j
      · subst j; simp only [↓reduceDIte, eqToHom_refl]
      · have hne : (⟨v, i⟩ : (v : soEvenAlcove r k) × Fin (n v)) ≠ ⟨v, j⟩ :=
          fun h ↦ h2 (by cases h; rfl)
        simp only [h2, hne, ↓reduceDIte]
    · have hne : p ≠ q := fun h ↦ h1 (congrArg Sigma.fst h)
      simp only [hne, ↓reduceDIte]
      rw [← Category.assoc (alcoveOutQ n p.1), biproduct.ι_π_ne _ h1, zero_comp, comp_zero]

/-- `SoEvenModCat r k hr hk` is a finite semisimple abelian category. -/
instance instIsFiniteSemisimpleCategory :
    TauCeti.IsFiniteSemisimpleCategory (SoEvenModCat r k hr hk) where
  exists_biproduct_simples X := by
    obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ X
    refine ⟨(v : soEvenAlcove r k) × Fin (n v), inferInstance,
      fun p ↦ alcoveObjQ r k hr hk p.1, fun p ↦ inferInstance, inferInstance,
      ⟨e ≪≫ alcoveSumQSigmaIso n⟩⟩

/-- Canonical equivalence identifying the alcove set `soEvenAlcove r k` with the isomorphism
classes of simple objects in `SoEvenModCat r k hr hk`. -/
noncomputable def alcoveSimpleEquiv (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    soEvenAlcove r k ≃ TauCeti.SimpleClasses (SoEvenModCat r k hr hk) :=
  Equiv.ofBijective
    (fun v ↦ TauCeti.SimpleClasses.classOf (alcoveObjQ r k hr hk v))
    ⟨fun u v h ↦ by
      by_contra hne
      obtain ⟨e⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h
      have h0 : e.hom = 0 := alcoveObjQ_hom_eq_zero_of_ne hne e.hom
      have hid := e.hom_inv_id
      rw [h0, zero_comp] at hid
      exact alcoveObjQ_id_ne_zero u hid.symm,
     fun c ↦ by
      let S := c.repr
      obtain ⟨n, ⟨e⟩⟩ := exists_iso_alcoveSumQ S
      have hnonempty : ∃ v : soEvenAlcove r k, 0 < n v := by
        by_contra hnone
        push Not at hnone
        have hzero : 𝟙 S = 0 := by
          have hid0 : 𝟙 (alcoveSumQ r k hr hk n) = 0 := by
            apply biproduct.hom_ext'; intro v
            apply biproduct.hom_ext'; intro i
            exact absurd (Nat.lt_of_lt_of_le i.isLt (hnone v)) (Nat.not_lt_zero _)
          rw [← e.hom_inv_id, ← Category.id_comp e.inv, hid0, zero_comp, comp_zero]
        have hne : (𝟙 S : S ⟶ S) ≠ 0 := (Simple.mono_isIso_iff_nonzero (𝟙 S)).mp inferInstance
        exact hne hzero
      obtain ⟨v, hv⟩ := hnonempty
      let i0 : Fin (n v) := ⟨0, hv⟩
      let f : alcoveObjQ r k hr hk v ⟶ S := alcoveInQ n v i0 ≫ alcoveOutQ n v ≫ e.inv
      have hf_ne : f ≠ 0 := by
        intro h0
        have hret : f ≫ e.hom ≫ biproduct.π _ v ≫ biproduct.π _ i0 = 𝟙 _ := by
          dsimp only [f]
          rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc,
            biproduct.ι_π_self_assoc, biproduct.ι_π_self]
        rw [h0, zero_comp] at hret
        exact alcoveObjQ_id_ne_zero v hret.symm
      have hf_iso : IsIso f := isIso_of_hom_simple hf_ne
      refine ⟨v, ?_⟩
      have heq : TauCeti.SimpleClasses.classOf (alcoveObjQ r k hr hk v) =
          TauCeti.SimpleClasses.classOf S :=
        (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso f⟩
      exact heq.trans (TauCeti.SimpleClasses.classOf_repr c)⟩

@[simp] lemma alcoveSimpleEquiv_apply (v : soEvenAlcove r k) :
    alcoveSimpleEquiv r k hr hk v =
      TauCeti.SimpleClasses.classOf (alcoveObjQ r k hr hk v) := rfl

lemma endAlgEquivOfSimple_unit_map
    (a : 𝟙_ (SoEvenTilting r k hr hk) ⟶ 𝟙_ (SoEvenTilting r k hr hk)) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoEvenModCat r k hr hk))
        (End.of ((soEvenQuot r k hr hk).map a)) =
      SoEvenMod.unitScalar a.hom.hom := by
  rw [unit_map_eq_smul a, End.of_smul, map_smul, End.of_id, map_one, smul_eq_mul, mul_one]

end SoEvenModCat

end CategoryTheory
