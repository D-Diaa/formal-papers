module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

import TauCeti.CategoryTheory.Monoidal.Action.StrongTrans

/-!
# Action Adjunctions, Dualizable Actions, and Module-Linear Adjoints

Given a monoidal category `C` acting on the left on a category `M`, any exact pairing
`ExactPairing X Y` in `C` induces an adjunction `actionLeft M Y ⊣ actionLeft M X` on `M`.
Consequently, left/right dualizable objects act by left/right adjoint endofunctors (preserving
all colimits/epimorphisms and limits/monomorphisms respectively, as well as additivity when `M`
is preadditive with binary biproducts), and rigid actions preserve projective and injective
objects.

We also equip Mathlib's orbit functor `actionRight C X : C ⥤ M` (`c ↦ c ⊙ₗ X`) with its canonical
strong left `C`-linear structure, construct the dual oplax left-linear structure
`PaperLib.CategoryTheory.Adjunction.leftAdjointOplaxLeftLinear` on left adjoints of lax
left-linear functors and the resulting mate equivalence
`PaperLib.CategoryTheory.Adjunction.oplaxLeftLinearEquivLaxLeftLinear`, and prove that right/left
rigidity of `C` forces right/left adjoints of strong left `C`-linear functors to be strong left
`C`-linear functors.

Module path: `PaperLib.Algebra.Module.ExactModuleCategories.ActionAdjunction`.

## Main declarations

* `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionLeftHomEquiv`: hom-set
  equivalence `(Y ⊙ₗ A ⟶ B) ≃ (A ⟶ X ⊙ₗ B)` attached to `ExactPairing X Y`.
* `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionLeftAdjunction`: the
  adjunction `actionLeft M Y ⊣ actionLeft M X` attached to `ExactPairing X Y`.
* `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.isRightAdjoint_actionLeft` and
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.isLeftAdjoint_actionLeft`: action by
  an object with a right (resp. left) dual is a right (resp. left) adjoint endofunctor.
* `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.additive_actionLeft_of_hasRightDual`
  and
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.additive_actionLeft_of_hasLeftDual`:
  additivity of dualizable action endofunctors on preadditive categories with binary biproducts.
* `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.projective_actionObj_of_exactPairing`
  and
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.projective_actionObj_of_leftRigid`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.injective_actionObj_of_exactPairing`
  and
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.injective_actionObj_of_rightRigid`:
  preservation of projective and injective objects under dualizable/rigid actions.
* `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.instLaxLeftLinearActionRight`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.instOplaxLeftLinearActionRight`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.instLeftLinearActionRight`:
  canonical strong left `C`-linear structure on the orbit functor `actionRight C X : C ⥤ M`
  (`c ↦ c ⊙ₗ X`).
* `PaperLib.CategoryTheory.Functor.LaxLeftLinear.ext` and
  `PaperLib.CategoryTheory.Functor.OplaxLeftLinear.ext`: extensionality of lax and oplax left
  `C`-linear structures by their lineators.
* `PaperLib.CategoryTheory.Adjunction.leftAdjointOplaxLeftLinear`,
  `PaperLib.CategoryTheory.Adjunction.rightAdjointLaxLeftLinear_leftAdjointOplaxLeftLinear`,
  `PaperLib.CategoryTheory.Adjunction.leftAdjointOplaxLeftLinear_rightAdjointLaxLeftLinear`,
  `PaperLib.CategoryTheory.Adjunction.oplaxLeftLinearEquivLaxLeftLinear`: oplax left-linear
  structure on the left adjoint of a lax left-linear functor and mutually inverse mate bijection
  between `F.OplaxLeftLinear C` and `G.LaxLeftLinear C`.
* `PaperLib.CategoryTheory.Adjunction.isIso_rightAdjointLaxLeftLinear_μₗ`,
  `PaperLib.CategoryTheory.Adjunction.rightAdjointLeftLinear`,
  `PaperLib.CategoryTheory.Adjunction.isIso_leftAdjointOplaxLeftLinear_δₗ`,
  `PaperLib.CategoryTheory.Adjunction.leftAdjointLeftLinear`: invertibility of adjoint lineators
  for dualizable objects and strong left-linearity of adjoints over rigid monoidal categories.
-/

public section

namespace PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

section ActionAdjunction

variable {C : Type*} [Category* C] [MonoidalCategory C]

private lemma actionLeftHomEquiv_left_inv_aux {M : Type*} [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (A : M) :
    Y ⊴ₗ (λₗ[C] A).inv ≫ Y ⊴ₗ (η_ X Y ⊵ₗ A) ≫ Y ⊴ₗ (αₗ X Y A).hom ≫
      (αₗ Y X (Y ⊙ₗ A)).inv ≫ (ε_ X Y ⊵ₗ (Y ⊙ₗ A)) ≫ (λₗ[C] (Y ⊙ₗ A)).hom =
      𝟙 (Y ⊙ₗ A) := by
  have hρ : Y ⊴ₗ (λₗ[C] A).inv = ((ρ_ Y).inv ⊵ₗ A) ≫ (αₗ Y (𝟙_ C) A).hom := by
    rw [← cancel_mono (Y ⊴ₗ (λₗ[C] A).hom), actionHomRight_inv_hom, Category.assoc,
      ← rightUnitor_actionHom, inv_hom_actionHomLeft]
  have hη : (αₗ Y (𝟙_ C) A).hom ≫ Y ⊴ₗ (η_ X Y ⊵ₗ A) =
      ((Y ◁ η_ X Y) ⊵ₗ A) ≫ (αₗ Y (X ⊗ Y) A).hom := by
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hα : (αₗ Y (X ⊗ Y) A).hom ≫ Y ⊴ₗ (αₗ X Y A).hom ≫ (αₗ Y X (Y ⊙ₗ A)).inv =
      ((α_ Y X Y).inv ⊵ₗ A) ≫ (αₗ (Y ⊗ X) Y A).hom := by
    rw [← cancel_epi ((α_ Y X Y).hom ⊵ₗ A), hom_inv_actionHomLeft_assoc,
      associator_actionHom_assoc, Iso.hom_inv_id, Category.comp_id]
  have hε : (αₗ (Y ⊗ X) Y A).hom ≫ (ε_ X Y ⊵ₗ (Y ⊙ₗ A)) =
      ((ε_ X Y ▷ Y) ⊵ₗ A) ≫ (αₗ (𝟙_ C) Y A).hom := by
    rw [actionHomLeft_action, Iso.hom_inv_id_assoc]
  rw [hρ, Category.assoc, reassoc_of% hη, reassoc_of% hα, reassoc_of% hε,
    ← leftUnitor_actionHom]
  simp only [← comp_actionHomLeft, ExactPairing.coevaluation_evaluation_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, id_actionHomLeft]

private lemma actionLeftHomEquiv_right_inv_aux {M : Type*} [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (B : M) :
    (λₗ[C] (X ⊙ₗ B)).inv ≫ (η_ X Y ⊵ₗ (X ⊙ₗ B)) ≫ (αₗ X Y (X ⊙ₗ B)).hom ≫
      X ⊴ₗ (αₗ Y X B).inv ≫ X ⊴ₗ (ε_ X Y ⊵ₗ B) ≫ X ⊴ₗ (λₗ[C] B).hom =
      𝟙 (X ⊙ₗ B) := by
  have hun : (λₗ[C] (X ⊙ₗ B)).inv = ((λ_ X).inv ⊵ₗ B) ≫ (αₗ (𝟙_ C) X B).hom := by
    rw [← cancel_mono (λₗ[C] (X ⊙ₗ B)).hom, Iso.inv_hom_id, Category.assoc,
      ← leftUnitor_actionHom, inv_hom_actionHomLeft]
  have hη : (αₗ (𝟙_ C) X B).hom ≫ (η_ X Y ⊵ₗ (X ⊙ₗ B)) =
      ((η_ X Y ▷ X) ⊵ₗ B) ≫ (αₗ (X ⊗ Y) X B).hom := by
    rw [actionHomLeft_action, Iso.hom_inv_id_assoc]
  have hα : (αₗ (X ⊗ Y) X B).hom ≫ (αₗ X Y (X ⊙ₗ B)).hom ≫ X ⊴ₗ (αₗ Y X B).inv =
      ((α_ X Y X).hom ⊵ₗ B) ≫ (αₗ X (Y ⊗ X) B).hom := by
    rw [← cancel_mono (X ⊴ₗ (αₗ Y X B).hom), Category.assoc, Category.assoc,
      actionHomRight_inv_hom, Category.comp_id, ← associator_actionHom, Category.assoc]
  have hε : (αₗ X (Y ⊗ X) B).hom ≫ X ⊴ₗ (ε_ X Y ⊵ₗ B) =
      ((X ◁ ε_ X Y) ⊵ₗ B) ≫ (αₗ X (𝟙_ C) B).hom := by
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [hun, Category.assoc, reassoc_of% hη, reassoc_of% hα, reassoc_of% hε,
    ← rightUnitor_actionHom]
  simp only [← comp_actionHomLeft, ExactPairing.evaluation_coevaluation_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, id_actionHomLeft]

/-- Given an exact pairing `ExactPairing X Y` in `C` and a left `C`-action on `M`, the
bijection `(Y ⊙ₗ A ⟶ B) ≃ (A ⟶ X ⊙ₗ B)` obtained by bending the action string via the
coevaluation `η_ X Y` and evaluation `ε_ X Y`. -/
@[expose]
def actionLeftHomEquiv (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (A B : M) :
    (Y ⊙ₗ A ⟶ B) ≃ (A ⟶ X ⊙ₗ B) where
  toFun f := (λₗ A).inv ≫ (η_ X Y ⊵ₗ A) ≫ (αₗ X Y A).hom ≫ (X ⊴ₗ f)
  invFun g := (Y ⊴ₗ g) ≫ (αₗ Y X B).inv ≫ (ε_ X Y ⊵ₗ B) ≫ (λₗ B).hom
  left_inv f := by
    have hYX : Y ⊴ₗ (X ⊴ₗ f) ≫ (αₗ Y X B).inv =
        (αₗ Y X (Y ⊙ₗ A)).inv ≫ ((Y ⊗ X) ⊴ₗ f) := by
      rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
    simp only [actionHomRight_comp, Category.assoc]
    rw [reassoc_of% hYX, action_exchange_assoc, ← actionUnitIso_hom_naturality]
    simpa only [← Category.assoc, Category.id_comp] using actionLeftHomEquiv_left_inv_aux X Y A =≫ f
  right_inv g := by
    have hXY : (αₗ X Y A).hom ≫ X ⊴ₗ (Y ⊴ₗ g) =
        ((X ⊗ Y) ⊴ₗ g) ≫ (αₗ X Y (X ⊙ₗ B)).hom := by
      rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    simp only [actionHomRight_comp]
    rw [reassoc_of% hXY, ← action_exchange_assoc, actionUnitIso_inv_naturality_assoc]
    simpa only [Category.comp_id] using g ≫= actionLeftHomEquiv_right_inv_aux X Y B

/-- Definitional unfolding of `actionLeftHomEquiv`. -/
lemma actionLeftHomEquiv_def (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (A B : M) :
    actionLeftHomEquiv M X Y A B =
      { toFun := fun f ↦ (λₗ A).inv ≫ (η_ X Y ⊵ₗ A) ≫ (αₗ X Y A).hom ≫ (X ⊴ₗ f)
        invFun := fun g ↦ (Y ⊴ₗ g) ≫ (αₗ Y X B).inv ≫ (ε_ X Y ⊵ₗ B) ≫ (λₗ B).hom
        left_inv := (actionLeftHomEquiv M X Y A B).left_inv
        right_inv := (actionLeftHomEquiv M X Y A B).right_inv } :=
  rfl

/-- Explicit formula for the forward transpose `actionLeftHomEquiv M X Y A B f`. -/
@[simp, grind =]
lemma actionLeftHomEquiv_apply (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] {A B : M} (f : Y ⊙ₗ A ⟶ B) :
    actionLeftHomEquiv M X Y A B f =
      (λₗ A).inv ≫ (η_ X Y ⊵ₗ A) ≫ (αₗ X Y A).hom ≫ (X ⊴ₗ f) :=
  rfl

/-- Explicit formula for the inverse transpose `(actionLeftHomEquiv M X Y A B).symm g`. -/
@[simp, grind =]
lemma actionLeftHomEquiv_symm_apply (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] {A B : M} (g : A ⟶ X ⊙ₗ B) :
    (actionLeftHomEquiv M X Y A B).symm g =
      (Y ⊴ₗ g) ≫ (αₗ Y X B).inv ≫ (ε_ X Y ⊵ₗ B) ≫ (λₗ B).hom :=
  rfl

/-- An exact pairing `ExactPairing X Y` in `C` induces an adjunction
`actionLeft M Y ⊣ actionLeft M X` on any category `M` with a left `C`-action. -/
def actionLeftAdjunction (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] :
    actionLeft M Y ⊣ actionLeft M X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B ↦ actionLeftHomEquiv M X Y A B
      homEquiv_naturality_left_symm := fun {A' A B} f (g : A ⟶ X ⊙ₗ B) ↦ by
        change (actionLeftHomEquiv M X Y A' B).symm (f ≫ g) =
          Y ⊴ₗ f ≫ (actionLeftHomEquiv M X Y A B).symm g
        simp only [actionLeftHomEquiv_symm_apply, actionHomRight_comp_assoc]
      homEquiv_naturality_right := fun {A B B'} (f : Y ⊙ₗ A ⟶ B) g ↦ by
        change actionLeftHomEquiv M X Y A B' (f ≫ g) =
          actionLeftHomEquiv M X Y A B f ≫ X ⊴ₗ g
        simp only [actionLeftHomEquiv_apply, actionHomRight_comp, Category.assoc] }

/-- Definitional unfolding of `actionLeftAdjunction`. -/
lemma actionLeftAdjunction_def (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] :
    actionLeftAdjunction M X Y =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun A B ↦ actionLeftHomEquiv M X Y A B
          homEquiv_naturality_left_symm := fun {A' A B} f (g : A ⟶ X ⊙ₗ B) ↦ by
            change (actionLeftHomEquiv M X Y A' B).symm (f ≫ g) =
              Y ⊴ₗ f ≫ (actionLeftHomEquiv M X Y A B).symm g
            simp only [actionLeftHomEquiv_symm_apply, actionHomRight_comp_assoc]
          homEquiv_naturality_right := fun {A B B'} (f : Y ⊙ₗ A ⟶ B) g ↦ by
            change actionLeftHomEquiv M X Y A B' (f ≫ g) =
              actionLeftHomEquiv M X Y A B f ≫ X ⊴ₗ g
            simp only [actionLeftHomEquiv_apply, actionHomRight_comp, Category.assoc] } := by
  rfl

/-- The hom-set equivalence of `actionLeftAdjunction M X Y` is `actionLeftHomEquiv M X Y`. -/
@[simp, grind =]
lemma actionLeftAdjunction_homEquiv (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (A B : M) :
    (actionLeftAdjunction M X Y).homEquiv A B = actionLeftHomEquiv M X Y A B := by
  rw [actionLeftAdjunction_def, Adjunction.mkOfHomEquiv_homEquiv]

/-- Explicit formula for the unit component `(actionLeftAdjunction M X Y).unit.app Z`. -/
@[simp, grind =]
lemma actionLeftAdjunction_unit_app (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (Z : M) :
    (actionLeftAdjunction M X Y).unit.app Z =
      (λₗ Z).inv ≫ (η_ X Y ⊵ₗ Z) ≫ (αₗ X Y Z).hom := by
  rw [actionLeftAdjunction_def]
  rw [Adjunction.mkOfHomEquiv_unit_app]
  change actionLeftHomEquiv M X Y Z (Y ⊙ₗ Z) (𝟙 (Y ⊙ₗ Z)) = _
  simp

/-- Explicit formula for the counit component `(actionLeftAdjunction M X Y).counit.app Z`. -/
@[simp, grind =]
lemma actionLeftAdjunction_counit_app (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] (Z : M) :
    (actionLeftAdjunction M X Y).counit.app Z =
      (αₗ Y X Z).inv ≫ (ε_ X Y ⊵ₗ Z) ≫ (λₗ Z).hom := by
  rw [actionLeftAdjunction_def]
  rw [Adjunction.mkOfHomEquiv_counit_app]
  change (actionLeftHomEquiv M X Y (X ⊙ₗ Z) Z).symm (𝟙 (X ⊙ₗ Z)) = _
  simp

/-- Acting on the left by an object `X : C` with a right dual `Xᘁ` defines a right adjoint
endofunctor on `M`. -/
instance isRightAdjoint_actionLeft (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X : C) [HasRightDual X] :
    (actionLeft M X).IsRightAdjoint :=
  (actionLeftAdjunction M X (Xᘁ)).isRightAdjoint

/-- Acting on the left by an object `X : C` with a left dual `ᘁX` defines a left adjoint
endofunctor on `M`. -/
instance isLeftAdjoint_actionLeft (M : Type*) [Category* M] [MonoidalLeftAction C M]
    (X : C) [HasLeftDual X] :
    (actionLeft M X).IsLeftAdjoint :=
  (actionLeftAdjunction M (ᘁX : C) X).isLeftAdjoint

/-- On a preadditive category `M` with binary biproducts, acting by an object `X : C` that has a
right dual defines an additive endofunctor. -/
lemma additive_actionLeft_of_hasRightDual (M : Type*) [Category* M] [MonoidalLeftAction C M]
    [Preadditive M] [Limits.HasBinaryBiproducts M] (X : C) [HasRightDual X] :
    (actionLeft M X).Additive := by
  have : Limits.PreservesBinaryBiproducts (actionLeft M X) :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryProducts (actionLeft M X)
  exact Functor.additive_of_preservesBinaryBiproducts (actionLeft M X)

/-- On a preadditive category `M` with binary biproducts, acting by an object `X : C` that has a
left dual defines an additive endofunctor. -/
lemma additive_actionLeft_of_hasLeftDual (M : Type*) [Category* M] [MonoidalLeftAction C M]
    [Preadditive M] [Limits.HasBinaryBiproducts M] (X : C) [HasLeftDual X] :
    (actionLeft M X).Additive := by
  have : Limits.PreservesBinaryBiproducts (actionLeft M X) :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts (actionLeft M X)
  exact Functor.additive_of_preservesBinaryBiproducts (actionLeft M X)

/-- If `ExactPairing Z X` holds and `actionLeft M Z` preserves epimorphisms, then `X ⊙ₗ P` is
projective whenever `P : M` is projective. -/
theorem projective_actionObj_of_exactPairing {M : Type*} [Category* M] [MonoidalLeftAction C M]
    (Z X : C) [ExactPairing Z X] [(actionLeft M Z).PreservesEpimorphisms]
    (P : M) [Projective P] :
    Projective (X ⊙ₗ P) :=
  (actionLeftAdjunction M Z X).map_projective P ‹Projective P›

/-- Over a left rigid monoidal category `C`, acting by any `X : C` preserves projective objects
in `M`. -/
theorem projective_actionObj_of_leftRigid {M : Type*} [Category* M] [MonoidalLeftAction C M]
    [LeftRigidCategory C] (X : C) (P : M) [Projective P] :
    Projective (X ⊙ₗ P) :=
  projective_actionObj_of_exactPairing (ᘁX : C) X P

/-- If `ExactPairing X Y` holds and `actionLeft M Y` preserves monomorphisms, then `X ⊙ₗ I` is
injective whenever `I : M` is injective. -/
theorem injective_actionObj_of_exactPairing {M : Type*} [Category* M] [MonoidalLeftAction C M]
    (X Y : C) [ExactPairing X Y] [(actionLeft M Y).PreservesMonomorphisms]
    (I : M) [Injective I] :
    Injective (X ⊙ₗ I) :=
  (actionLeftAdjunction M X Y).map_injective I ‹Injective I›

/-- Over a right rigid monoidal category `C`, acting by any `X : C` preserves injective objects
in `M`. -/
theorem injective_actionObj_of_rightRigid {M : Type*} [Category* M] [MonoidalLeftAction C M]
    [RightRigidCategory C] (X : C) (I : M) [Injective I] :
    Injective (X ⊙ₗ I) :=
  injective_actionObj_of_exactPairing X (Xᘁ : C) I

end ActionAdjunction

section ActionOrb

variable (C : Type*) [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalLeftAction C M] (X : M)

/-- The orbit functor `actionRight C X : C ⥤ M` (`c ↦ c ⊙ₗ X`) is lax left `C`-linear with
lineators `μₗ c c' = (αₗ c c' X).inv`. -/
instance instLaxLeftLinearActionRight : (actionRight C X).LaxLeftLinear C where
  μₗ c c' := (αₗ c c' X).inv
  μₗ_naturality_left {c₁ c₂} f c' := by
    change (f ⊵ₗ (c' ⊙ₗ X)) ≫ (αₗ c₂ c' X).inv = (αₗ c₁ c' X).inv ≫ ((f ▷ c') ⊵ₗ X)
    rw [actionHomLeft_action, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  μₗ_naturality_right c {c₁ c₂} g := by
    change (c ⊴ₗ (g ⊵ₗ X)) ≫ (αₗ c c₂ X).inv = (αₗ c c₁ X).inv ≫ ((c ◁ g) ⊵ₗ X)
    rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  μₗ_associativity c₁ c₂ c₃ := by
    change (αₗ (c₁ ⊗ c₂) c₃ X).inv ≫ ((α_ c₁ c₂ c₃).hom ⊵ₗ X) =
      (αₗ c₁ c₂ (c₃ ⊙ₗ X)).hom ≫ (c₁ ⊴ₗ (αₗ c₂ c₃ X).inv) ≫ (αₗ c₁ (c₂ ⊗ c₃) X).inv
    rw [← cancel_epi (αₗ (c₁ ⊗ c₂) c₃ X).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (αₗ c₁ (c₂ ⊗ c₃) X).hom, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← cancel_mono (c₁ ⊴ₗ (αₗ c₂ c₃ X).hom),
      Category.assoc, Category.assoc, Category.assoc, actionHomRight_inv_hom, Category.comp_id,
      associator_actionHom]
  μₗ_unitality c := by
    change (λₗ (c ⊙ₗ X)).hom = (αₗ (𝟙_ C) c X).inv ≫ ((λ_ c).hom ⊵ₗ X)
    rw [leftUnitor_actionHom, Iso.inv_hom_id_assoc]

/-- The orbit functor `actionRight C X : C ⥤ M` (`c ↦ c ⊙ₗ X`) is oplax left `C`-linear with
lineators `δₗ c c' = (αₗ c c' X).hom`. -/
instance instOplaxLeftLinearActionRight : (actionRight C X).OplaxLeftLinear C where
  δₗ c c' := (αₗ c c' X).hom
  δₗ_naturality_left {c₁ c₂} f c' := by
    change ((f ▷ c') ⊵ₗ X) ≫ (αₗ c₂ c' X).hom = (αₗ c₁ c' X).hom ≫ (f ⊵ₗ (c' ⊙ₗ X))
    rw [actionHomLeft_action, Iso.hom_inv_id_assoc]
  δₗ_naturality_right c {c₁ c₂} g := by
    change ((c ◁ g) ⊵ₗ X) ≫ (αₗ c c₂ X).hom = (αₗ c c₁ X).hom ≫ (c ⊴ₗ (g ⊵ₗ X))
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  δₗ_associativity c₁ c₂ c₃ := by
    change (αₗ (c₁ ⊗ c₂) c₃ X).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ X)).hom =
      ((α_ c₁ c₂ c₃).hom ⊵ₗ X) ≫ (αₗ c₁ (c₂ ⊗ c₃) X).hom ≫ (c₁ ⊴ₗ (αₗ c₂ c₃ X).hom)
    exact (associator_actionHom c₁ c₂ c₃ X).symm
  δₗ_unitality_inv c := by
    change (λₗ (c ⊙ₗ X)).inv = ((λ_ c).inv ⊵ₗ X) ≫ (αₗ (𝟙_ C) c X).hom
    rw [← cancel_mono (λₗ (c ⊙ₗ X)).hom, Iso.inv_hom_id, Category.assoc,
      ← leftUnitor_actionHom, inv_hom_actionHomLeft]

/-- The orbit functor `actionRight C X : C ⥤ M` (`c ↦ c ⊙ₗ X`) is a strong left `C`-linear
functor. -/
instance instLeftLinearActionRight : (actionRight C X).LeftLinear C where
  μₗ_comp_δₗ c c' := by
    change (αₗ c c' X).inv ≫ (αₗ c c' X).hom = 𝟙 (c ⊙ₗ c' ⊙ₗ X)
    exact (αₗ c c' X).inv_hom_id
  δₗ_comp_μₗ c c' := by
    change (αₗ c c' X).hom ≫ (αₗ c c' X).inv = 𝟙 ((c ⊗ c') ⊙ₗ X)
    exact (αₗ c c' X).hom_inv_id

/-- The lax lineator of the orbit functor `actionRight C X` is `(αₗ c c' X).inv`. -/
@[simp, grind =]
lemma actionRight_μₗ (c c' : C) :
    Functor.LaxLeftLinear.μₗ (actionRight C X) c c' = (αₗ c c' X).inv := by
  rfl

/-- The oplax lineator of the orbit functor `actionRight C X` is `(αₗ c c' X).hom`. -/
@[simp, grind =]
lemma actionRight_δₗ (c c' : C) :
    Functor.OplaxLeftLinear.δₗ (actionRight C X) c c' = (αₗ c c' X).hom := by
  rfl

end ActionOrb

end PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace PaperLib.CategoryTheory.Functor

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction _root_.CategoryTheory.Functor

section LinearExt

variable {D D' : Type*} [Category* D] [Category* D'] {F : D ⥤ D'}
  {C : Type*} [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction C D] [MonoidalLeftAction C D']

/-- Two lax left `C`-linear structures on `F` are equal if their lineators `μₗ` agree
pointwise. -/
@[ext]
lemma LaxLeftLinear.ext {h₁ h₂ : F.LaxLeftLinear C}
    (h : ∀ (c : C) (d : D),
      @LaxLeftLinear.μₗ D D' _ _ F C _ _ _ _ h₁ c d =
        @LaxLeftLinear.μₗ D D' _ _ F C _ _ _ _ h₂ c d) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  congr
  funext c d
  exact h c d

/-- Two oplax left `C`-linear structures on `F` are equal if their lineators `δₗ` agree
pointwise. -/
@[ext]
lemma OplaxLeftLinear.ext {h₁ h₂ : F.OplaxLeftLinear C}
    (h : ∀ (c : C) (d : D),
      @OplaxLeftLinear.δₗ D D' _ _ F C _ _ _ _ h₁ c d =
        @OplaxLeftLinear.δₗ D D' _ _ F C _ _ _ _ h₂ c d) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  congr
  funext c d
  exact h c d

end LinearExt

end PaperLib.CategoryTheory.Functor

namespace PaperLib.CategoryTheory.Adjunction

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.Functor.LaxLeftLinear _root_.CategoryTheory.Functor.OplaxLeftLinear
  _root_.CategoryTheory.Adjunction
  PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  PaperLib.CategoryTheory.Functor

section OplaxAdjoint

variable {D D' : Type*} [Category* D] [Category* D']
  {F : D ⥤ D'} {G : D' ⥤ D}

/-- The left adjoint `F` of a lax left `C`-linear functor `G` carries a canonical oplax left
`C`-linear structure, with lineators transposed from `(c ⊴ₗ adj.unit.app d) ≫ μₗ G c (F.obj d)`. -/
@[instance_reducible]
def leftAdjointOplaxLeftLinear (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (adj : F ⊣ G) [G.LaxLeftLinear C] :
    F.OplaxLeftLinear C where
  δₗ c d := (adj.homEquiv (c ⊙ₗ d) (c ⊙ₗ F.obj d)).symm ((c ⊴ₗ adj.unit.app d) ≫ μₗ G c (F.obj d))
  δₗ_naturality_left {c c'} f d := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.assoc, ← μₗ_naturality_left G f (F.obj d)]
    have hex : f ⊵ₗ d ≫ c' ⊴ₗ adj.unit.app d = c ⊴ₗ adj.unit.app d ≫ f ⊵ₗ G.obj (F.obj d) :=
      (action_exchange f (adj.unit.app d)).symm
    exact (reassoc_of% hex) (μₗ G c' (F.obj d)))
  δₗ_naturality_right c {x y} f := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.assoc, ← μₗ_naturality_right G c (F.map f),
      ← Category.assoc, ← actionHomRight_comp]
    have hu : f ≫ adj.unit.app y = adj.unit.app x ≫ G.map (F.map f) := adj.unit.naturality f
    rw [hu, actionHomRight_comp, Category.assoc])
  δₗ_associativity c c' d := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_right, Equiv.apply_symm_apply, homEquiv_naturality_left,
      homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc,
      μₗ_associativity G c c' (F.obj d), Category.assoc (c ⊴ₗ _),
      ← μₗ_naturality_right G c, ← Category.assoc (c ⊴ₗ _), ← actionHomRight_comp]
    have htr : adj.unit.app (c' ⊙ₗ d) ≫
        G.map ((adj.homEquiv (c' ⊙ₗ d) (c' ⊙ₗ F.obj d)).symm
          (c' ⊴ₗ adj.unit.app d ≫ μₗ G c' (F.obj d))) =
        c' ⊴ₗ adj.unit.app d ≫ μₗ G c' (F.obj d) :=
      (homEquiv_unit adj _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [htr, actionHomRight_comp]
    have hnat := actionAssocIso_hom_naturality (𝟙 c) (𝟙 c') (adj.unit.app d)
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, id_actionHom,
      id_actionHom, id_actionHom] at hnat
    rw [reassoc_of% hnat]
    simp only [Category.assoc])
  δₗ_unitality_inv d := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, Equiv.apply_symm_apply, homEquiv_unit]
    have hun : (λₗ[C] d).inv ≫ ((𝟙_ C) ⊴ₗ adj.unit.app d) =
        adj.unit.app d ≫ (λₗ[C] (G.obj (F.obj d))).inv :=
      actionUnitIso_inv_naturality (C := C) (adj.unit.app d)
    rw [← μₗ_unitality_inv G (F.obj d), ← Category.assoc, ← hun, Category.assoc])

/-- Formula for the oplax lineators of `leftAdjointOplaxLeftLinear C adj`. -/
lemma leftAdjointOplaxLeftLinear_δₗ {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (adj : F ⊣ G) [G.LaxLeftLinear C]
    (c : C) (d : D) :
    @δₗ D D' _ _ F C _ _ _ _ (leftAdjointOplaxLeftLinear C adj) c d =
      (adj.homEquiv (c ⊙ₗ d) (c ⊙ₗ F.obj d)).symm
        ((c ⊴ₗ adj.unit.app d) ≫ μₗ G c (F.obj d)) := by
  rfl

/-- Passing from a lax left `C`-linear structure `hG` on the right adjoint `G` to the mate oplax
left `C`-linear structure `leftAdjointOplaxLeftLinear C adj` on `F` and back via
`adj.rightAdjointLaxLeftLinear C` recovers `hG`. -/
theorem rightAdjointLaxLeftLinear_leftAdjointOplaxLeftLinear {C : Type*} [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
    (adj : F ⊣ G) [hG : G.LaxLeftLinear C] :
    @rightAdjointLaxLeftLinear C _ _ D _ _ D' _ _ F G adj (leftAdjointOplaxLeftLinear C adj) =
      hG := by
  ext c d
  let _ : F.OplaxLeftLinear C := leftAdjointOplaxLeftLinear C adj
  have hnat : μₗ G c (F.obj (G.obj d)) ≫ G.map (c ⊴ₗ adj.counit.app d) =
      c ⊴ₗ G.map (adj.counit.app d) ≫ μₗ G c d :=
    (μₗ_naturality_right G c (adj.counit.app d)).symm
  have htri : c ⊴ₗ adj.unit.app (G.obj d) ≫ c ⊴ₗ G.map (adj.counit.app d) =
      𝟙 (c ⊙ₗ G.obj d) := by
    rw [← actionHomRight_comp c (adj.unit.app (G.obj d)) (G.map (adj.counit.app d)),
      adj.right_triangle_components d]
    exact actionHomRight_id c (G.obj d)
  rw [@rightAdjointLaxLeftLinear_μₗ C _ _ D _ _ D' _ _ F G adj
    (leftAdjointOplaxLeftLinear C adj) c d, leftAdjointOplaxLeftLinear_δₗ adj c (G.obj d),
    adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, hnat,
    ← Category.assoc, htri, Category.id_comp]

/-- Passing from an oplax left `C`-linear structure `hF` on the left adjoint `F` to the mate lax
left `C`-linear structure `adj.rightAdjointLaxLeftLinear C` on `G` and back via
`leftAdjointOplaxLeftLinear C adj` recovers `hF`. -/
theorem leftAdjointOplaxLeftLinear_rightAdjointLaxLeftLinear {C : Type*} [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
    (adj : F ⊣ G) [hF : F.OplaxLeftLinear C] :
    @leftAdjointOplaxLeftLinear D D' _ _ F G C _ _ _ _ adj (adj.rightAdjointLaxLeftLinear C) =
      hF := by
  ext c d
  let _ : G.LaxLeftLinear C := adj.rightAdjointLaxLeftLinear C
  have hnat : F.map (c ⊴ₗ adj.unit.app d) ≫ δₗ F c (G.obj (F.obj d)) =
      δₗ F c d ≫ c ⊴ₗ F.map (adj.unit.app d) :=
    δₗ_naturality_right F c (adj.unit.app d)
  have htri : c ⊴ₗ F.map (adj.unit.app d) ≫ c ⊴ₗ adj.counit.app (F.obj d) =
      𝟙 (c ⊙ₗ F.obj d) := by
    rw [← actionHomRight_comp c (F.map (adj.unit.app d)) (adj.counit.app (F.obj d)),
      adj.left_triangle_components d]
    exact actionHomRight_id c (F.obj d)
  rw [@leftAdjointOplaxLeftLinear_δₗ D D' _ _ F G C _ _ _ _ adj
    (adj.rightAdjointLaxLeftLinear C) c d, adj.rightAdjointLaxLeftLinear_μₗ c (F.obj d),
    adj.homEquiv_naturality_left_symm]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, reassoc_of% hnat, htri, Category.comp_id]

/-- For an adjunction `adj : F ⊣ G` between categories with left `C`-actions, oplax left
`C`-linear structures on `F` correspond bijectively to lax left `C`-linear structures on `G` via
the mutually inverse mate constructions `adj.rightAdjointLaxLeftLinear C` and
`leftAdjointOplaxLeftLinear C adj`. -/
@[expose]
def oplaxLeftLinearEquivLaxLeftLinear (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (adj : F ⊣ G) :
    F.OplaxLeftLinear C ≃ G.LaxLeftLinear C where
  toFun hF := @rightAdjointLaxLeftLinear C _ _ D _ _ D' _ _ F G adj hF
  invFun hG := @leftAdjointOplaxLeftLinear D D' _ _ F G C _ _ _ _ adj hG
  left_inv hF := by
    let _ : F.OplaxLeftLinear C := hF
    exact leftAdjointOplaxLeftLinear_rightAdjointLaxLeftLinear adj
  right_inv hG := by
    let _ : G.LaxLeftLinear C := hG
    exact rightAdjointLaxLeftLinear_leftAdjointOplaxLeftLinear adj

/-- Definitional unfolding of `oplaxLeftLinearEquivLaxLeftLinear`. -/
lemma oplaxLeftLinearEquivLaxLeftLinear_def (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (adj : F ⊣ G) :
    oplaxLeftLinearEquivLaxLeftLinear C adj =
      { toFun := fun hF ↦ @rightAdjointLaxLeftLinear C _ _ D _ _ D' _ _ F G adj hF
        invFun := fun hG ↦ @leftAdjointOplaxLeftLinear D D' _ _ F G C _ _ _ _ adj hG
        left_inv := (oplaxLeftLinearEquivLaxLeftLinear C adj).left_inv
        right_inv := (oplaxLeftLinearEquivLaxLeftLinear C adj).right_inv } :=
  rfl

/-- Applying `oplaxLeftLinearEquivLaxLeftLinear C adj` sends an oplax left `C`-linear structure on
`F` to `adj.rightAdjointLaxLeftLinear C`. -/
@[simp, grind =]
lemma oplaxLeftLinearEquivLaxLeftLinear_apply (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (adj : F ⊣ G)
    (hF : F.OplaxLeftLinear C) :
    oplaxLeftLinearEquivLaxLeftLinear C adj hF =
      @rightAdjointLaxLeftLinear C _ _ D _ _ D' _ _ F G adj hF :=
  rfl

/-- Applying `(oplaxLeftLinearEquivLaxLeftLinear C adj).symm` sends a lax left `C`-linear structure
on `G` to `leftAdjointOplaxLeftLinear C adj`. -/
@[simp, grind =]
lemma oplaxLeftLinearEquivLaxLeftLinear_symm_apply (C : Type*) [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (adj : F ⊣ G)
    (hG : G.LaxLeftLinear C) :
    (oplaxLeftLinearEquivLaxLeftLinear C adj).symm hG =
      @leftAdjointOplaxLeftLinear D D' _ _ F G C _ _ _ _ adj hG :=
  rfl

end OplaxAdjoint

section RigidAdjoint

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D D' : Type*} [Category* D] [Category* D']
  [MonoidalLeftAction C D] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D}

/-- If `F` is a strong left `C`-linear functor (`F.LeftLinear C`) and `ExactPairing X Y` holds in
`C`, then the lax lineator `μₗ G X d` of `adj.rightAdjointLaxLeftLinear C` is an isomorphism for
every `d : D'`. -/
theorem isIso_rightAdjointLaxLeftLinear_μₗ (adj : F ⊣ G) [F.LeftLinear C] (X Y : C)
    [ExactPairing X Y] (d : D') :
    @IsIso D _ _ _ (@μₗ D' D _ _ G C _ _ _ _ (adj.rightAdjointLaxLeftLinear C) X d) := by
  let _ : G.LaxLeftLinear C := adj.rightAdjointLaxLeftLinear C
  let adj₁ := (actionLeftAdjunction D X Y).comp adj
  let adj₂ := adj.comp (actionLeftAdjunction D' X Y)
  let e : G ⋙ actionLeft D X ≅ actionLeft D' X ⋙ G :=
    conjugateIsoEquiv adj₁ adj₂ (F.commActionLeftIso Y).symm
  have h : (μₗ G X d : (G ⋙ actionLeft D X).obj d ⟶ (actionLeft D' X ⋙ G).obj d) =
      e.hom.app d := by
    apply (adj₂.homEquiv ((G ⋙ actionLeft D X).obj d) d).symm.injective
    have hL : (adj₂.homEquiv ((G ⋙ actionLeft D X).obj d) d).symm (μₗ G X d) =
        ((Y ⊴ₗ δₗ F X (G.obj d)) ≫
          ((αₗ Y X (F.obj (G.obj d))).inv ≫ (ε_ X Y ⊵ₗ F.obj (G.obj d)) ≫
            (λₗ (F.obj (G.obj d))).hom) ≫
          adj.counit.app d :
          Y ⊙ₗ F.obj (X ⊙ₗ G.obj d) ⟶ d) := by
      rw [Adjunction.comp_homEquiv]
      dsimp only [Equiv.symm_trans_apply]
      change ((actionLeftAdjunction D' X Y).homEquiv (F.obj (X ⊙ₗ G.obj d)) d).symm
        ((adj.homEquiv (X ⊙ₗ G.obj d) (X ⊙ₗ d)).symm (μₗ G X d)) = _
      rw [rightAdjointLaxLeftLinear_μₗ]
      change ((actionLeftAdjunction D' X Y).homEquiv (F.obj (X ⊙ₗ G.obj d)) d).symm
        ((adj.homEquiv (X ⊙ₗ G.obj d) (X ⊙ₗ d)).symm
          ((adj.homEquiv (X ⊙ₗ G.obj d) (X ⊙ₗ d)) (δₗ F X (G.obj d) ≫ X ⊴ₗ adj.counit.app d))) = _
      rw [Equiv.symm_apply_apply, actionLeftAdjunction_homEquiv]
      change (actionLeftHomEquiv D' X Y (F.obj (X ⊙ₗ G.obj d)) d).symm
        (δₗ F X (G.obj d) ≫ X ⊴ₗ adj.counit.app d) = _
      rw [actionLeftHomEquiv_symm_apply]
      simp only [actionHomRight_comp, Category.assoc]
      have hnat := actionAssocIso_inv_naturality (𝟙 Y) (𝟙 X) (adj.counit.app d)
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, id_actionHom,
        id_actionHom, id_actionHom] at hnat
      have hnat' : Y ⊴ₗ X ⊴ₗ adj.counit.app d ≫ (αₗ Y X d).inv =
          (αₗ Y X (F.obj (G.obj d))).inv ≫ (Y ⊗ X) ⊴ₗ adj.counit.app d := hnat
      have hex : ((Y ⊗ X) ⊴ₗ adj.counit.app d) ≫ (ε_ X Y ⊵ₗ d) =
          (ε_ X Y ⊵ₗ F.obj (G.obj d)) ≫ ((𝟙_ C) ⊴ₗ adj.counit.app d) :=
        action_exchange (ε_ X Y) (adj.counit.app d)
      have hun : ((𝟙_ C) ⊴ₗ adj.counit.app d) ≫ (λₗ d).hom =
          (λₗ (F.obj (G.obj d))).hom ≫ adj.counit.app d :=
        (actionUnitIso_hom_naturality (adj.counit.app d)).symm
      rw [reassoc_of% hnat', reassoc_of% hex, hun]
    have hR : (adj₂.homEquiv ((G ⋙ actionLeft D X).obj d) d).symm (e.hom.app d) =
        (μₗ F Y (X ⊙ₗ G.obj d) ≫
          F.map ((αₗ Y X (G.obj d)).inv ≫ (ε_ X Y ⊵ₗ G.obj d) ≫ (λₗ (G.obj d)).hom) ≫
          adj.counit.app d :
          Y ⊙ₗ F.obj (X ⊙ₗ G.obj d) ⟶ d) := by
      rw [Adjunction.homEquiv_counit]
      have hc := conjugateEquiv_counit adj₁ adj₂ (F.commActionLeftIso Y).symm.hom d
      have hc_map : (F ⋙ actionLeft D' Y).map (e.hom.app d) =
          (F ⋙ actionLeft D' Y).map
            (((conjugateEquiv adj₁ adj₂) (F.commActionLeftIso Y).symm.hom).app d) := rfl
      have hc_comp : adj₁.counit.app d =
          F.map ((actionLeftAdjunction D X Y).counit.app (G.obj d)) ≫ adj.counit.app d :=
        Adjunction.comp_counit_app (actionLeftAdjunction D X Y) adj d
      have hc_inv : (F.commActionLeftIso Y).symm.hom.app ((G ⋙ actionLeft D X).obj d) =
          μₗ F Y (X ⊙ₗ G.obj d) :=
        Functor.commActionLeftIso_inv_app F Y (X ⊙ₗ G.obj d)
      have hc_counit : F.map ((actionLeftAdjunction D X Y).counit.app (G.obj d)) =
          F.map ((αₗ Y X (G.obj d)).inv ≫ (ε_ X Y ⊵ₗ G.obj d) ≫ (λₗ (G.obj d)).hom) :=
        congrArg (fun k : Y ⊙ₗ X ⊙ₗ G.obj d ⟶ G.obj d ↦ F.map k)
          (actionLeftAdjunction_counit_app D X Y (G.obj d))
      rw [hc_map, hc, hc_inv, hc_comp, hc_counit]
      rfl
    have hmid : (Y ⊴ₗ δₗ F X (G.obj d)) ≫
          ((αₗ Y X (F.obj (G.obj d))).inv ≫ (ε_ X Y ⊵ₗ F.obj (G.obj d)) ≫
            (λₗ (F.obj (G.obj d))).hom) =
        μₗ F Y (X ⊙ₗ G.obj d) ≫
          F.map ((αₗ Y X (G.obj d)).inv ≫ (ε_ X Y ⊵ₗ G.obj d) ≫ (λₗ (G.obj d)).hom) := by
      rw [← cancel_epi (Y ⊴ₗ μₗ F X (G.obj d)), ← actionHomRight_comp_assoc,
        Functor.LeftLinear.μₗ_comp_δₗ, actionHomRight_id, Category.id_comp]
      simp only [Functor.map_comp, μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc,
        ← μₗ_unitality]
    have heq : ((Y ⊴ₗ δₗ F X (G.obj d)) ≫
          ((αₗ Y X (F.obj (G.obj d))).inv ≫ (ε_ X Y ⊵ₗ F.obj (G.obj d)) ≫
            (λₗ (F.obj (G.obj d))).hom)) ≫ adj.counit.app d =
        (μₗ F Y (X ⊙ₗ G.obj d) ≫
          F.map ((αₗ Y X (G.obj d)).inv ≫ (ε_ X Y ⊵ₗ G.obj d) ≫ (λₗ (G.obj d)).hom)) ≫
          adj.counit.app d :=
      hmid =≫ adj.counit.app d
    simp only [Category.assoc] at hL hR heq
    exact hL.trans (heq.trans hR.symm)
  change IsIso (μₗ G X d : (G ⋙ actionLeft D X).obj d ⟶ (actionLeft D' X ⋙ G).obj d)
  rw [h]
  exact NatIso.isIso_app_of_isIso e.hom d

variable (C) in
/-- Over a right rigid monoidal category `C`, the right adjoint `G` of a strong left `C`-linear
functor `F` is a strong left `C`-linear functor. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear [RightRigidCategory C] (adj : F ⊣ G) [F.LeftLinear C] :
    G.LeftLinear C :=
  let _ : G.LaxLeftLinear C := adj.rightAdjointLaxLeftLinear C
  have _ : ∀ (c : C) (d : D'), IsIso (μₗ G c d) :=
    fun c d ↦ isIso_rightAdjointLaxLeftLinear_μₗ adj c (cᘁ) d
  { toLaxLeftLinear := adj.rightAdjointLaxLeftLinear C
    δₗ := fun c d ↦ _root_.CategoryTheory.inv (μₗ G c d)
    δₗ_naturality_left := fun f d ↦ by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μₗ_naturality_left]
    δₗ_naturality_right := fun c _ _ f ↦ by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μₗ_naturality_right]
    δₗ_associativity := fun c c' d ↦ by
      rw [← cancel_epi (μₗ G (c ⊗ c') d)]
      simp
    δₗ_unitality_inv := fun d ↦ by
      rw [IsIso.eq_comp_inv, μₗ_unitality_inv]
    μₗ_comp_δₗ := fun _ _ ↦ IsIso.hom_inv_id _
    δₗ_comp_μₗ := fun _ _ ↦ IsIso.inv_hom_id _ }

/-- Formula for the lax lineators of `rightAdjointLeftLinear C adj`. -/
lemma rightAdjointLeftLinear_μₗ (adj : F ⊣ G) [RightRigidCategory C] [F.LeftLinear C]
    (c : C) (d : D') :
    @μₗ D' D _ _ G C _ _ _ _ (rightAdjointLeftLinear C adj).toLaxLeftLinear c d =
      adj.homEquiv (c ⊙ₗ G.obj d) (c ⊙ₗ d) (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d) := by
  have h := adj.rightAdjointLaxLeftLinear_μₗ (C := C) c d
  exact h

/-- Formula for the oplax lineators of `rightAdjointLeftLinear C adj`. -/
lemma rightAdjointLeftLinear_δₗ (adj : F ⊣ G) [RightRigidCategory C] [F.LeftLinear C]
    (c : C) (d : D') :
    @δₗ D' D _ _ G C _ _ _ _ (rightAdjointLeftLinear C adj).toOplaxLeftLinear c d =
      @_root_.CategoryTheory.inv D _ _ _
        (@μₗ D' D _ _ G C _ _ _ _ (rightAdjointLeftLinear C adj).toLaxLeftLinear c d)
        (@Functor.LeftLinear.instIsIsoμₗ D' D _ _ G C _ _ _ _
          (rightAdjointLeftLinear C adj) c d) := by
  let _ : G.LeftLinear C := rightAdjointLeftLinear C adj
  exact (Functor.LeftLinear.inv_μₗ G c d).symm

/-- If `G` is a strong left `C`-linear functor (`G.LeftLinear C`) and `ExactPairing Z X` holds in
`C`, then the oplax lineator `δₗ F X d` of `leftAdjointOplaxLeftLinear C adj` is an isomorphism
for every `d : D`. -/
theorem isIso_leftAdjointOplaxLeftLinear_δₗ (adj : F ⊣ G) [G.LeftLinear C] (Z X : C)
    [ExactPairing Z X] (d : D) :
    @IsIso D' _ _ _ (@δₗ D D' _ _ F C _ _ _ _ (leftAdjointOplaxLeftLinear C adj) X d) := by
  let _ : F.OplaxLeftLinear C := leftAdjointOplaxLeftLinear C adj
  let adj₁ := (actionLeftAdjunction D Z X).comp adj
  let adj₂ := adj.comp (actionLeftAdjunction D' Z X)
  let e : actionLeft D X ⋙ F ≅ F ⋙ actionLeft D' X :=
    (conjugateIsoEquiv adj₂ adj₁).symm (G.commActionLeftIso Z)
  have h : (δₗ F X d : (actionLeft D X ⋙ F).obj d ⟶ (F ⋙ actionLeft D' X).obj d) =
      e.hom.app d := by
    apply (adj₁.homEquiv d ((F ⋙ actionLeft D' X).obj d)).injective
    have hL : adj₁.homEquiv d ((F ⋙ actionLeft D' X).obj d) (δₗ F X d) =
        (adj.unit.app d ≫
          ((λₗ (G.obj (F.obj d))).inv ≫ (η_ Z X ⊵ₗ G.obj (F.obj d)) ≫
            (αₗ Z X (G.obj (F.obj d))).hom) ≫
          (Z ⊴ₗ μₗ G X (F.obj d)) :
          d ⟶ Z ⊙ₗ G.obj (X ⊙ₗ F.obj d)) := by
      rw [Adjunction.comp_homEquiv]
      dsimp only [Equiv.trans_apply]
      change (actionLeftAdjunction D Z X).homEquiv d (G.obj (X ⊙ₗ F.obj d))
        (adj.homEquiv (X ⊙ₗ d) (X ⊙ₗ F.obj d)
          (@δₗ D D' _ _ F C _ _ _ _ (leftAdjointOplaxLeftLinear C adj) X d)) = _
      rw [leftAdjointOplaxLeftLinear_δₗ, Equiv.apply_symm_apply,
        actionLeftAdjunction_homEquiv]
      change actionLeftHomEquiv D Z X d (G.obj (X ⊙ₗ F.obj d))
        ((X ⊴ₗ adj.unit.app d) ≫ μₗ G X (F.obj d)) = _
      rw [actionLeftHomEquiv_apply, actionHomRight_comp]
      have hun : (λₗ[C] d).inv ≫ ((𝟙_ C) ⊴ₗ adj.unit.app d) =
          adj.unit.app d ≫ (λₗ[C] (G.obj (F.obj d))).inv :=
        actionUnitIso_inv_naturality (C := C) (adj.unit.app d)
      have hex : (η_ Z X ⊵ₗ d) ≫ ((Z ⊗ X) ⊴ₗ adj.unit.app d) =
          ((𝟙_ C) ⊴ₗ adj.unit.app d) ≫ (η_ Z X ⊵ₗ G.obj (F.obj d)) :=
        (action_exchange (η_ Z X) (adj.unit.app d)).symm
      have hnat := actionAssocIso_hom_naturality (𝟙 Z) (𝟙 X) (adj.unit.app d)
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, id_actionHom,
        id_actionHom, id_actionHom] at hnat
      have hnat' : (αₗ Z X d).hom ≫ (Z ⊴ₗ X ⊴ₗ adj.unit.app d) =
          ((Z ⊗ X) ⊴ₗ adj.unit.app d) ≫ (αₗ Z X (G.obj (F.obj d))).hom := hnat.symm
      rw [Category.assoc, Category.assoc, reassoc_of% hnat',
        reassoc_of% hex, reassoc_of% hun]
    have hR : adj₁.homEquiv d ((F ⋙ actionLeft D' X).obj d) (e.hom.app d) =
        (adj.unit.app d ≫
          G.map ((λₗ (F.obj d)).inv ≫ (η_ Z X ⊵ₗ F.obj d) ≫ (αₗ Z X (F.obj d)).hom) ≫
          δₗ G Z (X ⊙ₗ F.obj d) :
          d ⟶ Z ⊙ₗ G.obj (X ⊙ₗ F.obj d)) := by
      rw [Adjunction.homEquiv_unit]
      have hu := (unit_conjugateEquiv_symm adj₂ adj₁ (G.commActionLeftIso Z).hom d).symm
      have hu_map : (G ⋙ actionLeft D Z).map (e.hom.app d) =
          (G ⋙ actionLeft D Z).map
            (((conjugateEquiv adj₂ adj₁).symm (G.commActionLeftIso Z).hom).app d) := rfl
      have hu_comp : adj₂.unit.app d =
          adj.unit.app d ≫ G.map ((actionLeftAdjunction D' Z X).unit.app (F.obj d)) :=
        Adjunction.comp_unit_app adj (actionLeftAdjunction D' Z X) d
      have hu_hom : (G.commActionLeftIso Z).hom.app ((F ⋙ actionLeft D' X).obj d) =
          δₗ G Z (X ⊙ₗ F.obj d) :=
        Functor.commActionLeftIso_hom_app G Z (X ⊙ₗ F.obj d)
      have hu_unit : G.map ((actionLeftAdjunction D' Z X).unit.app (F.obj d)) =
          G.map ((λₗ (F.obj d)).inv ≫ (η_ Z X ⊵ₗ F.obj d) ≫ (αₗ Z X (F.obj d)).hom) :=
        congrArg (fun k : F.obj d ⟶ Z ⊙ₗ X ⊙ₗ F.obj d ↦ G.map k)
          (actionLeftAdjunction_unit_app D' Z X (F.obj d))
      rw [hu_map, hu, hu_comp, hu_hom, hu_unit]
      exact Category.assoc _ _ _
    have hmid : ((λₗ (G.obj (F.obj d))).inv ≫ (η_ Z X ⊵ₗ G.obj (F.obj d)) ≫
          (αₗ Z X (G.obj (F.obj d))).hom) ≫ (Z ⊴ₗ μₗ G X (F.obj d)) =
        G.map ((λₗ (F.obj d)).inv ≫ (η_ Z X ⊵ₗ F.obj d) ≫ (αₗ Z X (F.obj d)).hom) ≫
          δₗ G Z (X ⊙ₗ F.obj d) := by
      rw [← cancel_mono (Z ⊴ₗ δₗ G X (F.obj d)), Category.assoc,
        ← actionHomRight_comp, Functor.LeftLinear.μₗ_comp_δₗ, actionHomRight_id, Category.comp_id]
      simp only [Functor.map_comp, Category.assoc,
        ← δₗ_associativity, δₗ_naturality_left_assoc, ← δₗ_unitality_inv_assoc]
    have heq := adj.unit.app d ≫= hmid
    simp only [Category.assoc] at hL hR heq
    exact hL.trans (heq.trans hR.symm)
  change IsIso (δₗ F X d : (actionLeft D X ⋙ F).obj d ⟶ (F ⋙ actionLeft D' X).obj d)
  rw [h]
  exact NatIso.isIso_app_of_isIso e.hom d

variable (C) in
/-- Over a left rigid monoidal category `C`, the left adjoint `F` of a strong left `C`-linear
functor `G` is a strong left `C`-linear functor. -/
@[instance_reducible]
noncomputable def leftAdjointLeftLinear [LeftRigidCategory C] (adj : F ⊣ G) [G.LeftLinear C] :
    F.LeftLinear C :=
  let _ : F.OplaxLeftLinear C := leftAdjointOplaxLeftLinear C adj
  have _ : ∀ (c : C) (d : D), IsIso (δₗ F c d) :=
    fun c d ↦ isIso_leftAdjointOplaxLeftLinear_δₗ adj (ᘁc : C) c d
  { toOplaxLeftLinear := leftAdjointOplaxLeftLinear C adj
    μₗ := fun c d ↦ _root_.CategoryTheory.inv (δₗ F c d)
    μₗ_naturality_left := fun f d ↦ by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, δₗ_naturality_left]
    μₗ_naturality_right := fun c _ _ f ↦ by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, δₗ_naturality_right]
    μₗ_associativity := fun c c' d ↦ by
      rw [← cancel_epi (δₗ F (c ⊗ c') d)]
      simp [← actionHomRight_comp_assoc, -actionHomRight_comp]
    μₗ_unitality := fun d ↦ by
      rw [IsIso.eq_inv_comp, δₗ_unitality_hom]
    μₗ_comp_δₗ := fun _ _ ↦ IsIso.inv_hom_id _
    δₗ_comp_μₗ := fun _ _ ↦ IsIso.hom_inv_id _ }

/-- Formula for the oplax lineators of `leftAdjointLeftLinear C adj`. -/
lemma leftAdjointLeftLinear_δₗ (adj : F ⊣ G) [LeftRigidCategory C] [G.LeftLinear C]
    (c : C) (d : D) :
    @δₗ D D' _ _ F C _ _ _ _ (leftAdjointLeftLinear C adj).toOplaxLeftLinear c d =
      (adj.homEquiv (c ⊙ₗ d) (c ⊙ₗ F.obj d)).symm
        ((c ⊴ₗ adj.unit.app d) ≫ μₗ G c (F.obj d)) := by
  exact leftAdjointOplaxLeftLinear_δₗ adj c d

/-- Formula for the lax lineators of `leftAdjointLeftLinear C adj`. -/
lemma leftAdjointLeftLinear_μₗ (adj : F ⊣ G) [LeftRigidCategory C] [G.LeftLinear C]
    (c : C) (d : D) :
    @μₗ D D' _ _ F C _ _ _ _ (leftAdjointLeftLinear C adj).toLaxLeftLinear c d =
      @_root_.CategoryTheory.inv D' _ _ _
        (@δₗ D D' _ _ F C _ _ _ _ (leftAdjointLeftLinear C adj).toOplaxLeftLinear c d)
        (@Functor.LeftLinear.instIsIsoδₗ D D' _ _ F C _ _ _ _
          (leftAdjointLeftLinear C adj) c d) := by
  let _ : F.LeftLinear C := leftAdjointLeftLinear C adj
  exact (Functor.LeftLinear.inv_δₗ F c d).symm

end RigidAdjoint

end PaperLib.CategoryTheory.Adjunction
