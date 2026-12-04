module

public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Right Rigid and Compact Closed Lifting for Hopf Monads

Following Bruguières and Virelizier (*Hopf monads*, Theorem 3.8), whenever `C` is a right rigid
monoidal category and `T : Monad C` is a Hopf monad, the Eilenberg–Moore category `Monad.Algebra T`
inherits right duals (`Monad.Algebra.dual`, `Monad.Algebra.instRightRigidCategory`) via the
inverse left fusion operator `inv (T.leftFusion X.Aᘁ X.A)`, strictly preserved by the forgetful
functor `Monad.forget T`. When `C` is symmetric and `T` is a symmetric Hopf monad,
`Monad.Algebra T` is therefore compact closed.

## Main declarations

* `CategoryTheory.Monad.Algebra.dualAction`, `CategoryTheory.Monad.Algebra.dual`,
  `CategoryTheory.Monad.Algebra.instExactPairingDual`,
  `CategoryTheory.Monad.Algebra.instHasRightDual`,
  `CategoryTheory.Monad.Algebra.instRightRigidCategory`.
* `CategoryTheory.Monad.forget_obj_rightDual`, `CategoryTheory.Monad.forget_map_coevaluation`,
  `CategoryTheory.Monad.forget_map_evaluation`.

## References

* A. Bruguières and A. Virelizier, *Hopf monads*, Adv. Math. 215 (2007), 679–733.
* A. Bruguières, S. Lack, and A. Virelizier, *Hopf monads on monoidal categories*,
  Adv. Math. 227 (2011), 745–800.
-/

@[expose] public section

universe v₁ u₁

open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal CategoryTheory.ExactPairing

namespace CategoryTheory

section RigidLifting

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

private lemma mate_eq_iff {Z A : C} [HasRightDual A] (g₁ g₂ : Z ⟶ Aᘁ) :
    g₁ = g₂ ↔ g₁ ▷ A ≫ ε_ A Aᘁ = g₂ ▷ A ≫ ε_ A Aᘁ := by
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  have heq := congrArg (tensorRightHomEquiv Z A Aᘁ (𝟙_ C)) h
  simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at heq
  exact (cancel_mono (λ_ Aᘁ).inv).1 heq

private lemma coeval_eval_eq_iff {Z A : C} [HasRightDual A] (g₁ g₂ : Z ⟶ A ⊗ Aᘁ) :
    g₁ = g₂ ↔
      g₁ ▷ A ≫ (α_ A Aᘁ A).hom ≫ A ◁ ε_ A Aᘁ =
        g₂ ▷ A ≫ (α_ A Aᘁ A).hom ≫ A ◁ ε_ A Aᘁ := by
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  apply (tensorRightHomEquiv Z A Aᘁ A).symm.injective
  dsimp [tensorRightHomEquiv]
  rw [← Category.assoc _ (A ◁ ε_ A Aᘁ), ← Category.assoc (g₁ ▷ A), h,
    Category.assoc, Category.assoc]

namespace Monad.Algebra

variable (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [T.IsHopfMonad]

private noncomputable def dualActionPairing (X : Monad.Algebra T) [HasRightDual X.A] :
    T.obj X.Aᘁ ⊗ X.A ⟶ 𝟙_ C :=
  (T.obj X.Aᘁ ◁ T.η.app X.A) ≫ inv (T.leftFusion X.Aᘁ X.A) ≫
    T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C)

/-- Dual `T`-algebra action morphism `T.obj X.Aᘁ ⟶ X.Aᘁ` constructed from the inverse left
fusion operator `inv (T.leftFusion X.Aᘁ X.A)`. -/
noncomputable def dualAction (X : Monad.Algebra T) [HasRightDual X.A] :
    T.obj X.Aᘁ ⟶ X.Aᘁ :=
  (ρ_ (T.obj X.Aᘁ)).inv ≫ T.obj X.Aᘁ ◁ η_ X.A X.Aᘁ ≫ (α_ (T.obj X.Aᘁ) X.A X.Aᘁ).inv ≫
    (T.obj X.Aᘁ ◁ T.η.app X.A) ▷ X.Aᘁ ≫ inv (T.leftFusion X.Aᘁ X.A) ▷ X.Aᘁ ≫
      T.map (X.Aᘁ ◁ X.a) ▷ X.Aᘁ ≫ T.map (ε_ X.A X.Aᘁ) ▷ X.Aᘁ ≫
        OplaxMonoidal.η (T : C ⥤ C) ▷ X.Aᘁ ≫ (λ_ X.Aᘁ).hom

/-- Definitional unfolding of `Monad.Algebra.dualAction`. -/
lemma dualAction_def (X : Monad.Algebra T) [HasRightDual X.A] :
    dualAction T X =
      (ρ_ (T.obj X.Aᘁ)).inv ≫ T.obj X.Aᘁ ◁ η_ X.A X.Aᘁ ≫ (α_ (T.obj X.Aᘁ) X.A X.Aᘁ).inv ≫
        (T.obj X.Aᘁ ◁ T.η.app X.A) ▷ X.Aᘁ ≫ inv (T.leftFusion X.Aᘁ X.A) ▷ X.Aᘁ ≫
          T.map (X.Aᘁ ◁ X.a) ▷ X.Aᘁ ≫ T.map (ε_ X.A X.Aᘁ) ▷ X.Aᘁ ≫
            OplaxMonoidal.η (T : C ⥤ C) ▷ X.Aᘁ ≫ (λ_ X.Aᘁ).hom := rfl

private lemma dualAction_whiskerRight_comp_evaluation (X : Monad.Algebra T) [HasRightDual X.A] :
    dualAction T X ▷ X.A ≫ ε_ X.A X.Aᘁ = dualActionPairing T X := by
  have hdef : dualAction T X =
      (tensorRightHomEquiv (T.obj X.Aᘁ) X.A X.Aᘁ (𝟙_ C)) (dualActionPairing T X) ≫
        (λ_ X.Aᘁ).hom := by
    dsimp [tensorRightHomEquiv, dualActionPairing]
    simp only [dualAction_def, comp_whiskerRight, Category.assoc]
  apply (tensorRightHomEquiv (T.obj X.Aᘁ) X.A X.Aᘁ (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, hdef, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

private lemma whiskerLeft_action_comp_dualActionPairing (X : Monad.Algebra T) [HasRightDual X.A] :
    (T.obj X.Aᘁ ◁ X.a) ≫ dualActionPairing T X =
      inv (T.leftFusion X.Aᘁ X.A) ≫ T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫
        OplaxMonoidal.η (T : C ⥤ C) := by
  dsimp only [dualActionPairing]
  have hηnat : X.a ≫ T.η.app X.A = T.η.app (T.obj X.A) ≫ T.map X.a := T.η.naturality X.a
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hηnat,
    MonoidalCategory.whiskerLeft_comp_assoc, Monad.inv_leftFusion_natural_right_assoc,
    ← T.map_comp_assoc, ← T.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, ← X.assoc,
    MonoidalCategory.whiskerLeft_comp, T.map_comp, T.map_comp, Category.assoc, Category.assoc,
    ← Monad.whiskerLeft_μ_comp_inv_leftFusion_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    T.left_unit, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Unit axiom for `Monad.Algebra.dualAction`. -/
theorem dualAction_unit (X : Monad.Algebra T) [HasRightDual X.A] :
    T.η.app X.Aᘁ ≫ dualAction T X = 𝟙 X.Aᘁ := by
  rw [mate_eq_iff, comp_whiskerRight_assoc, dualAction_whiskerRight_comp_evaluation]
  have hid : 𝟙 X.Aᘁ ▷ X.A ≫ ε_ X.A X.Aᘁ = ε_ X.A X.Aᘁ := by
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [hid]
  dsimp only [dualActionPairing]
  rw [← whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [Monad.η_whiskerRight_comp_inv_leftFusion_assoc]
  have hη1 : T.η.app (X.Aᘁ ⊗ T.obj X.A) ≫ T.map (X.Aᘁ ◁ X.a) =
      (X.Aᘁ ◁ X.a) ≫ T.η.app (X.Aᘁ ⊗ X.A) := (T.η.naturality (X.Aᘁ ◁ X.a)).symm
  have hη2 : T.η.app (X.Aᘁ ⊗ X.A) ≫ T.map (ε_ X.A X.Aᘁ) =
      ε_ X.A X.Aᘁ ≫ T.η.app (𝟙_ C) := (T.η.naturality (ε_ X.A X.Aᘁ)).symm
  rw [reassoc_of% hη1, reassoc_of% hη2, Monad.η_app_unit_comp_η, Category.comp_id,
    ← MonoidalCategory.whiskerLeft_comp_assoc, X.unit, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Associativity axiom for `Monad.Algebra.dualAction`. -/
theorem dualAction_assoc (X : Monad.Algebra T) [HasRightDual X.A] :
    T.μ.app X.Aᘁ ≫ dualAction T X = (T : C ⥤ C).map (dualAction T X) ≫ dualAction T X := by
  rw [mate_eq_iff, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    dualAction_whiskerRight_comp_evaluation]
  dsimp only [dualActionPairing]
  have hμ1 : T.map (T.map (X.Aᘁ ◁ X.a)) ≫ T.μ.app (X.Aᘁ ⊗ X.A) =
      T.μ.app (X.Aᘁ ⊗ T.obj X.A) ≫ T.map (X.Aᘁ ◁ X.a) := T.μ.naturality (X.Aᘁ ◁ X.a)
  have hμ2 : T.map (T.map (ε_ X.A X.Aᘁ)) ≫ T.μ.app (𝟙_ C) =
      T.μ.app (X.Aᘁ ⊗ X.A) ≫ T.map (ε_ X.A X.Aᘁ) := T.μ.naturality (ε_ X.A X.Aᘁ)
  have hLHS :
      (T.μ.app X.Aᘁ ▷ X.A) ≫ (T.obj X.Aᘁ ◁ T.η.app X.A) ≫ inv (T.leftFusion X.Aᘁ X.A) ≫
          T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C) =
        (T.obj (T.obj X.Aᘁ) ◁ T.η.app X.A) ≫ inv (T.leftFusion (T.obj X.Aᘁ) X.A) ≫
          T.map (inv (T.leftFusion X.Aᘁ X.A)) ≫
            T.map (T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C)) ≫
              OplaxMonoidal.η (T : C ⥤ C) := by
    rw [← whisker_exchange_assoc, Monad.μ_whiskerRight_comp_inv_leftFusion_assoc]
    congr 3
    rw [T.map_comp, T.map_comp, Category.assoc, Category.assoc, ← Monad.μ_app_unit_comp_η,
      reassoc_of% hμ2, reassoc_of% hμ1]
  have hRHS :
      ((T : C ⥤ C).map (dualAction T X) ▷ X.A) ≫ (T.obj X.Aᘁ ◁ T.η.app X.A) ≫
          inv (T.leftFusion X.Aᘁ X.A) ≫ T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫
            OplaxMonoidal.η (T : C ⥤ C) =
        (T.obj (T.obj X.Aᘁ) ◁ T.η.app X.A) ≫ inv (T.leftFusion (T.obj X.Aᘁ) X.A) ≫
          T.map (inv (T.leftFusion X.Aᘁ X.A)) ≫
            T.map (T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C)) ≫
              OplaxMonoidal.η (T : C ⥤ C) := by
    rw [← whisker_exchange_assoc, Monad.inv_leftFusion_natural_left_assoc,
      ← T.map_comp_assoc, ← T.map_comp_assoc, ← whisker_exchange, Category.assoc,
      dualAction_whiskerRight_comp_evaluation,
      whiskerLeft_action_comp_dualActionPairing,
      T.map_comp, T.map_comp, T.map_comp, Category.assoc, Category.assoc, Category.assoc]
  exact hLHS.trans hRHS.symm

/-- The right-dual `T`-algebra `dual T X` on carrier `X.Aᘁ`. -/
noncomputable def dual (X : Monad.Algebra T) [HasRightDual X.A] : Monad.Algebra T where
  A := X.Aᘁ
  a := dualAction T X
  unit := dualAction_unit T X
  assoc := dualAction_assoc T X

/-- Evaluation `ε_ X.A X.Aᘁ` is a `T`-algebra morphism `(dual T X ⊗ X) ⟶ 𝟙_ (Monad.Algebra T)`. -/
theorem evaluation_h (X : Monad.Algebra T) [HasRightDual X.A] :
    (T : C ⥤ C).map (ε_ X.A X.Aᘁ) ≫ (𝟙_ (Monad.Algebra T)).a =
      (dual T X ⊗ X).a ≫ ε_ X.A X.Aᘁ := by
  rw [tensorUnit_a, tensorObj_a]
  dsimp only [dual]
  rw [tensorHom_def', Category.assoc, Category.assoc, dualAction_whiskerRight_comp_evaluation]
  change _ = δ (T : C ⥤ C) X.Aᘁ X.A ≫ (T.obj X.Aᘁ ◁ X.a) ≫ dualActionPairing T X
  rw [whiskerLeft_action_comp_dualActionPairing,
    ← Monad.map_whiskerLeft_η_comp_leftFusion_assoc T X.Aᘁ X.A,
    IsIso.hom_inv_id_assoc, ← T.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    X.unit, MonoidalCategory.whiskerLeft_id, T.map_id, Category.id_comp]

/-- Coevaluation `η_ X.A X.Aᘁ` is a `T`-algebra morphism `𝟙_ (Monad.Algebra T) ⟶ X ⊗ dual T X`. -/
theorem coevaluation_h (X : Monad.Algebra T) [HasRightDual X.A] :
    (T : C ⥤ C).map (η_ X.A X.Aᘁ) ≫ (X ⊗ dual T X).a =
      (𝟙_ (Monad.Algebra T)).a ≫ η_ X.A X.Aᘁ := by
  rw [tensorUnit_a, tensorObj_a]
  dsimp only [dual]
  apply (coeval_eval_eq_iff _ _).2
  have hRHS :
      ((OplaxMonoidal.η (T : C ⥤ C) ≫ η_ X.A X.Aᘁ) ▷ X.A) ≫
          (α_ X.A X.Aᘁ X.A).hom ≫ X.A ◁ ε_ X.A X.Aᘁ =
        (OplaxMonoidal.η (T : C ⥤ C) ▷ X.A) ≫ (λ_ X.A).hom ≫ (ρ_ X.A).inv := by
    rw [comp_whiskerRight_assoc, evaluation_coevaluation]
  rw [hRHS, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  have hmid :
      ((X.a ⊗ₘ dualAction T X) ▷ X.A) ≫ (α_ X.A X.Aᘁ X.A).hom ≫ X.A ◁ ε_ X.A X.Aᘁ =
        (α_ (T.obj X.A) (T.obj X.Aᘁ) X.A).hom ≫ (X.a ▷ (T.obj X.Aᘁ ⊗ X.A)) ≫
          X.A ◁ (dualAction T X ▷ X.A ≫ ε_ X.A X.Aᘁ) := by
    rw [tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp]
  rw [hmid, dualAction_whiskerRight_comp_evaluation]
  dsimp only [dualActionPairing]
  have hslideη :
      (δ (T : C ⥤ C) X.A X.Aᘁ ▷ X.A) ≫ (α_ (T.obj X.A) (T.obj X.Aᘁ) X.A).hom ≫
          (X.a ▷ (T.obj X.Aᘁ ⊗ X.A)) ≫ X.A ◁ (T.obj X.Aᘁ ◁ T.η.app X.A) =
        ((T.obj (X.A ⊗ X.Aᘁ) ◁ T.η.app X.A) ≫ (δ (T : C ⥤ C) X.A X.Aᘁ ▷ T.obj X.A) ≫
          (α_ (T.obj X.A) (T.obj X.Aᘁ) (T.obj X.A)).hom) ≫
            X.a ▷ (T.obj X.Aᘁ ⊗ T.obj X.A) := by
    rw [← whisker_exchange, ← associator_naturality_right_assoc]
    simp only [← Category.assoc]
    rw [← whisker_exchange]
  have hx :
      (X.a ▷ (T.obj X.Aᘁ ⊗ T.obj X.A)) ≫
          (X.A ◁ (inv (T.leftFusion X.Aᘁ X.A) ≫ T.map (X.Aᘁ ◁ X.a) ≫
            T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C))) =
        (T.obj X.A ◁ (inv (T.leftFusion X.Aᘁ X.A) ≫ T.map (X.Aᘁ ◁ X.a) ≫
          T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C))) ≫ (X.a ▷ 𝟙_ C) := by
    rw [whisker_exchange]
  have h1 :
      (T.map (η_ X.A X.Aᘁ) ▷ X.A) ≫ (δ (T : C ⥤ C) X.A X.Aᘁ ▷ X.A) ≫
          (α_ (T.obj X.A) (T.obj X.Aᘁ) X.A).hom ≫ (X.a ▷ (T.obj X.Aᘁ ⊗ X.A)) ≫
          X.A ◁ (T.obj X.Aᘁ ◁ T.η.app X.A ≫ inv (T.leftFusion X.Aᘁ X.A) ≫
            T.map (X.Aᘁ ◁ X.a) ≫ T.map (ε_ X.A X.Aᘁ) ≫ OplaxMonoidal.η (T : C ⥤ C)) =
        (T.obj (𝟙_ C) ◁ T.η.app X.A) ≫
          ((T.map (η_ X.A X.Aᘁ) ▷ T.obj X.A) ≫ inv (T.leftFusion (X.A ⊗ X.Aᘁ) X.A)) ≫
          T.map (α_ X.A X.Aᘁ (T.obj X.A)).hom ≫
          (δ (T : C ⥤ C) X.A (X.Aᘁ ⊗ T.obj X.A) ≫
            (T.obj X.A ◁ T.map (X.Aᘁ ◁ X.a ≫ ε_ X.A X.Aᘁ))) ≫
            (T.obj X.A ◁ OplaxMonoidal.η (T : C ⥤ C)) ≫ (X.a ▷ 𝟙_ C) := by
    rw [MonoidalCategory.whiskerLeft_comp (X.A) (T.obj X.Aᘁ ◁ T.η.app X.A)]
    simp only [Category.assoc] at hslideη ⊢
    rw [reassoc_of% hslideη, hx]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hηex : (T.map (η_ X.A X.Aᘁ) ▷ X.A) ≫ (T.obj (X.A ⊗ X.Aᘁ) ◁ T.η.app X.A) =
        (T.obj (𝟙_ C) ◁ T.η.app X.A) ≫ (T.map (η_ X.A X.Aᘁ) ▷ T.obj X.A) :=
      (whisker_exchange (T.map (η_ X.A X.Aᘁ)) (T.η.app X.A)).symm
    rw [reassoc_of% hηex]
    simp only [Monad.δ_whiskerRight_comp_associator_comp_inv_leftFusion_assoc,
      T.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h2 :
      (T.map (η_ X.A X.Aᘁ) ▷ T.obj X.A) ≫ inv (T.leftFusion (X.A ⊗ X.Aᘁ) X.A) ≫
          T.map (α_ X.A X.Aᘁ (T.obj X.A)).hom ≫
          (δ (T : C ⥤ C) X.A (X.Aᘁ ⊗ T.obj X.A) ≫
            (T.obj X.A ◁ T.map (X.Aᘁ ◁ X.a ≫ ε_ X.A X.Aᘁ))) ≫
            (T.obj X.A ◁ OplaxMonoidal.η (T : C ⥤ C)) =
        inv (T.leftFusion (𝟙_ C) X.A) ≫
          T.map ((η_ X.A X.Aᘁ ▷ T.obj X.A) ≫ (α_ X.A X.Aᘁ (T.obj X.A)).hom ≫
            (X.A ◁ (X.Aᘁ ◁ X.a ≫ ε_ X.A X.Aᘁ)) ≫ (ρ_ X.A).hom) ≫
          (ρ_ (T.obj X.A)).inv := by
    have hru : δ (T : C ⥤ C) X.A (𝟙_ C) ≫ (T.obj X.A ◁ OplaxMonoidal.η (T : C ⥤ C)) =
        T.map (ρ_ X.A).hom ≫ (ρ_ (T.obj X.A)).inv := by
      rw [← cancel_epi (T.map (ρ_ X.A).inv), ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id,
        Category.id_comp, right_unitality]
    simp only [Category.assoc]
    rw [Monad.inv_leftFusion_natural_left_assoc, δ_natural_right_assoc, hru,
      ← T.map_comp_assoc, ← T.map_comp_assoc, ← T.map_comp_assoc]
    simp only [Category.assoc]
  have hsnake :
      (η_ X.A X.Aᘁ ▷ T.obj X.A) ≫ (α_ X.A X.Aᘁ (T.obj X.A)).hom ≫
          (X.A ◁ (X.Aᘁ ◁ X.a ≫ ε_ X.A X.Aᘁ)) ≫ (ρ_ X.A).hom =
        (λ_ (T.obj X.A)).hom ≫ X.a := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id,
      leftUnitor_naturality]
  have hμ : inv (T.leftFusion (𝟙_ C) X.A) ≫ T.map (λ_ (T.obj X.A)).hom ≫ T.μ.app X.A =
      (OplaxMonoidal.η (T : C ⥤ C) ▷ T.obj X.A) ≫ (λ_ (T.obj X.A)).hom := by
    rw [IsIso.inv_comp_eq, ← cancel_epi (T.map (λ_ (T.obj X.A)).inv), ← T.map_comp_assoc,
      Iso.inv_hom_id, T.map_id, Category.id_comp,
      T.map_leftUnitor_inv_comp_leftFusion_comp_η]
  simp only [Category.assoc] at h1 h2 ⊢
  rw [h1, reassoc_of% h2, hsnake, ← rightUnitor_inv_naturality, T.map_comp,
    Category.assoc, ← X.assoc_assoc, reassoc_of% hμ,
    whisker_exchange_assoc, leftUnitor_naturality_assoc, X.unit_assoc]
  rfl

/-- Exact pairing between `X` and `dual T X` in `Monad.Algebra T`. -/
noncomputable instance instExactPairingDual (X : Monad.Algebra T) [HasRightDual X.A] :
    ExactPairing X (dual T X) where
  coevaluation' := { f := η_ X.A X.Aᘁ, h := coevaluation_h T X }
  evaluation' := { f := ε_ X.A X.Aᘁ, h := evaluation_h T X }
  coevaluation_evaluation' := by ext; exact coevaluation_evaluation X.A X.Aᘁ
  evaluation_coevaluation' := by ext; exact evaluation_coevaluation X.A X.Aᘁ

/-- Every `T`-algebra whose carrier has a right dual admits a right dual in `Monad.Algebra T`. -/
noncomputable instance instHasRightDual (X : Monad.Algebra T) [HasRightDual X.A] :
    HasRightDual X where
  rightDual := dual T X
  exact := instExactPairingDual T X

/-- For any Hopf monad `T` on a right rigid monoidal category `C`, the Eilenberg–Moore category
`Monad.Algebra T` is right rigid (and compact closed when `C` is symmetric and `T` is a symmetric
Hopf monad). -/
noncomputable instance instRightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (Monad.Algebra T) where
  rightDual X := instHasRightDual T X

/-- The underlying object of the right dual `Xᘁ` in `Monad.Algebra T` is `X.Aᘁ`. -/
@[simp]
lemma rightDual_A (X : Monad.Algebra T) [HasRightDual X.A] : (Xᘁ).A = X.Aᘁ := rfl

/-- The action of the right dual `Xᘁ` in `Monad.Algebra T` is `dualAction T X`. -/
lemma rightDual_a (X : Monad.Algebra T) [HasRightDual X.A] : (Xᘁ).a = dualAction T X := rfl

/-- Coevaluation in `Monad.Algebra T` lifts `η_ X.A X.Aᘁ` strictly from `C`. -/
@[simp]
lemma exactPairing_coevaluation_f (X : Monad.Algebra T) [HasRightDual X.A] :
    (η_ X Xᘁ).f = η_ X.A X.Aᘁ := rfl

/-- Evaluation in `Monad.Algebra T` lifts `ε_ X.A X.Aᘁ` strictly from `C`. -/
@[simp]
lemma exactPairing_evaluation_f (X : Monad.Algebra T) [HasRightDual X.A] :
    (ε_ X Xᘁ).f = ε_ X.A X.Aᘁ := rfl

/-- The right adjoint mate in `Monad.Algebra T` lifts the right adjoint mate of `C` strictly. -/
@[simp]
lemma rightAdjointMate_f {X Y : Monad.Algebra T} [HasRightDual X.A] [HasRightDual Y.A]
    (g : X ⟶ Y) : (gᘁ).f = (g.f)ᘁ := rfl

end Monad.Algebra

/-- The forgetful functor `Monad.forget T` strictly preserves right duals. -/
lemma Monad.forget_obj_rightDual [RightRigidCategory C] (T : Monad C) [(T : C ⥤ C).OplaxMonoidal]
    [T.IsBimonad] [T.IsHopfMonad] (X : Monad.Algebra T) :
    (Monad.forget T).obj (Xᘁ) = ((Monad.forget T).obj X)ᘁ := rfl

/-- The forgetful functor `Monad.forget T` strictly preserves right coevaluations. -/
lemma Monad.forget_map_coevaluation [RightRigidCategory C] (T : Monad C)
    [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad] [T.IsHopfMonad] (X : Monad.Algebra T) :
    (Monad.forget T).map (η_ X Xᘁ) = η_ ((Monad.forget T).obj X) ((Monad.forget T).obj X)ᘁ := rfl

/-- The forgetful functor `Monad.forget T` strictly preserves right evaluations. -/
lemma Monad.forget_map_evaluation [RightRigidCategory C] (T : Monad C) [(T : C ⥤ C).OplaxMonoidal]
    [T.IsBimonad] [T.IsHopfMonad] (X : Monad.Algebra T) :
    (Monad.forget T).map (ε_ X Xᘁ) = ε_ ((Monad.forget T).obj X) ((Monad.forget T).obj X)ᘁ := rfl

end RigidLifting

end CategoryTheory
