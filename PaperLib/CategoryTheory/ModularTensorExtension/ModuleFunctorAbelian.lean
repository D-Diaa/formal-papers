module

public import PaperLib.CategoryTheory.ModularTensorExtension.AlphaInduction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Semisimple.DualBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Abelian Structure, Automatic Linearity, and Adjoints of Module Functors

Establishes foundational properties of strong left `B`-module functors `LeftLinearFunctor B M₁ M₂`
over a rigid `ℂ`-linear category `B`:

* Hom-space finite-dimensionality of `B` from `FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)`.
* Exactness of the left action `actionLeft M X` via rigid adjunctions, and automatic invertibility
  of lax lineators `μₗ F c d` over a right rigid category.
* Automatic additivity and `ℂ`-linearity of any `LeftLinearFunctor B M₁ M₂` between module
  categories with bilinear left actions (`IsBilinearLeftAction ℂ B M₁` and `M₂`).
* Preadditive, `ℂ`-linear, Hom-finite, and abelian structure on `LeftLinearFunctor B M₁ M₂`, with
  finite limits and colimits created by the forgetful functor to `M₁ ⥤ M₂`.
* Existence of strong left `B`-linear right adjoints for every `LeftLinearFunctor B M₁ M₂` between
  finite semisimple `ℂ`-linear abelian module categories with finitely many simple classes, together
  with the action-right module functor `actionRightLeftLinear`.
-/

public section

noncomputable section

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction TauCeti Module
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-! ### Finite-Dimensional Hom Spaces in a Rigid Semisimple Category -/

section HomFinite

variable {B : Type*} [Category* B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RightRigidCategory B] [Simple (𝟙_ B)]
  [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B] in
private lemma finiteDimensional_hom_unit_simple (S : B) [Simple S] :
    FiniteDimensional ℂ (𝟙_ B ⟶ S) := by
  by_cases h : Nonempty (𝟙_ B ≅ S)
  · rcases h with ⟨e⟩
    let equiv : (𝟙_ B ⟶ 𝟙_ B) ≃ₗ[ℂ] (𝟙_ B ⟶ S) :=
      { toFun := fun f ↦ f ≫ e.hom
        invFun := fun g ↦ g ≫ e.inv
        left_inv := fun f ↦ by simp
        right_inv := fun g ↦ by simp
        map_add' := fun f g ↦ Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun r f ↦ Linear.smul_comp _ _ _ _ _ _ }
    exact equiv.finiteDimensional
  · have _ : Subsingleton (𝟙_ B ⟶ S) := ⟨fun f g ↦ by
      have hzero : ∀ u : 𝟙_ B ⟶ S, u = 0 := fun u ↦ by
        by_contra hu
        have _ := isSplitMono_of_nonzero_from_simple hu
        have _ := isIso_of_mono_of_ne_zero hu
        exact h ⟨asIso u⟩
      rw [hzero f, hzero g]⟩
    infer_instance

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B] in
private lemma finiteDimensional_hom_unit (Z : B) : FiniteDimensional ℂ (𝟙_ B ⟶ Z) := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z
  have _ : ∀ i, FiniteDimensional ℂ (𝟙_ B ⟶ f i) := fun i ↦
    let _ := hf i
    finiteDimensional_hom_unit_simple (f i)
  let equiv : (𝟙_ B ⟶ Z) ≃ₗ[ℂ] (∀ i : ι, 𝟙_ B ⟶ f i) :=
    { toFun := fun g i ↦ g ≫ e.hom ≫ biproduct.π f i
      invFun := fun u ↦ biproduct.lift u ≫ e.inv
      left_inv := fun g ↦ by
        rw [← cancel_mono e.hom, assoc, e.inv_hom_id, comp_id]
        exact biproduct.hom_ext _ _ fun i ↦ by simp
      right_inv := fun u ↦ by
        funext i
        simp
      map_add' := fun g₁ g₂ ↦ by funext i; simp
      map_smul' := fun r g ↦ by funext i; simp }
  exact equiv.symm.finiteDimensional

/-- Every Hom space in a `ℂ`-linear abelian finite semisimple right-rigid monoidal category with
simple tensor unit and finite-dimensional `End (𝟙_ B)` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_hom_of_rightRigid (X Y : B) : FiniteDimensional ℂ (X ⟶ Y) := by
  have _ : FiniteDimensional ℂ (𝟙_ B ⟶ Y ⊗ Xᘁ) := finiteDimensional_hom_unit (Y ⊗ Xᘁ)
  let e₁ : (X ⟶ Y) ≃ₗ[ℂ] (𝟙_ B ⊗ X ⟶ Y) :=
    { toFun := fun f ↦ (λ_ X).hom ≫ f
      invFun := fun g ↦ (λ_ X).inv ≫ g
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ by simp
      map_add' := fun f g ↦ by simp
      map_smul' := fun r f ↦ by simp }
  let e₂ : (𝟙_ B ⊗ X ⟶ Y) ≃ₗ[ℂ] (𝟙_ B ⟶ Y ⊗ Xᘁ) :=
    TauCeti.tensorRightHomLinearEquiv ℂ (𝟙_ B) X Xᘁ Y
  exact (e₁.trans e₂).symm.finiteDimensional

end HomFinite

/-! ### Exactness of Left Actions and Automatic Strong Left-Linearity -/

section ActionAdjunctions

variable {B M N : Type*} [Category* B] [MonoidalCategory B] [Category* M] [Category* N]
  [MonoidalLeftAction B M] [MonoidalLeftAction B N]

private lemma inv_assoc_act {X Y Z : B} {m : M} :
    (α_ X Y Z).inv ⊵ₗ m ≫ (αₗ (X ⊗ Y) Z m).hom =
      (αₗ X (Y ⊗ Z) m).hom ≫ (X ⊴ₗ (αₗ Y Z m).hom) ≫ (αₗ X Y (Z ⊙ₗ m)).inv := by
  rw [← cancel_epi ((α_ X Y Z).hom ⊵ₗ m), hom_inv_actionHomLeft_assoc,
    associator_actionHom_assoc]
  simp

private lemma rightUnitor_inv_actionHom (X : B) (m : M) :
    (ρ_ X).inv ⊵ₗ m = (X ⊴ₗ (λₗ m).inv) ≫ (αₗ X (𝟙_ B) m).inv := by
  rw [← cancel_mono ((αₗ X (𝟙_ B) m).hom ≫ X ⊴ₗ (λₗ m).hom), assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id, ← rightUnitor_actionHom,
    inv_hom_actionHomLeft]

private lemma leftUnitor_inv_actionHom (X : B) (m : M) :
    (λ_ X).inv ⊵ₗ m = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ B) X m).inv := by
  rw [← cancel_mono ((αₗ (𝟙_ B) X m).hom ≫ (λₗ (X ⊙ₗ m)).hom), assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, ← leftUnitor_actionHom, inv_hom_actionHomLeft]

/-- For an exact pairing `(X, Y)` in `B`, acting on the left by `Y` is left adjoint to acting on
the left by `X`. -/
def actionLeftAdjOfExactPairing (X Y : B) [ExactPairing X Y] :
    actionLeft M Y ⊣ actionLeft M X :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun m ↦ (λₗ m).inv ≫ (η_ X Y ⊵ₗ m) ≫ (αₗ X Y m).hom
          naturality := fun {m m'} g ↦ by
            dsimp [actionLeft, curriedAction]
            rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
              tensor_actionHomRight, assoc, assoc, Iso.inv_hom_id, comp_id, assoc, assoc] }
      counit :=
        { app := fun m ↦ (αₗ Y X m).inv ≫ (ε_ X Y ⊵ₗ m) ≫ (λₗ m).hom
          naturality := fun {m m'} g ↦ by
            dsimp [actionLeft, curriedAction]
            have ht : Y ⊴ₗ X ⊴ₗ g ≫ (αₗ Y X m').inv = (αₗ Y X m).inv ≫ (Y ⊗ X) ⊴ₗ g := by
              rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
            rw [← assoc, ht, assoc, action_exchange_assoc, ← actionUnitIso_hom_naturality,
              assoc, assoc] }
      left_triangle := by
        refine NatTrans.ext (funext fun m ↦ ?_)
        dsimp [actionLeft, curriedAction]
        have hz0 : (ρ_ Y).inv ≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ≫ (λ_ Y).hom = 𝟙 Y := by
          rw [ExactPairing.coevaluation_evaluation, assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id]
        have hz := congrArg (· ⊵ₗ m) hz0
        rw [id_actionHomLeft] at hz
        simp only [comp_actionHomLeft, rightUnitor_inv_actionHom, whiskerLeft_actionHomLeft,
          whiskerRight_actionHomLeft, leftUnitor_actionHom, assoc] at hz
        rw [reassoc_of% inv_assoc_act] at hz
        simp only [Iso.inv_hom_id_assoc] at hz
        simpa only [actionHomRight_comp, id_comp, assoc] using hz
      right_triangle := by
        refine NatTrans.ext (funext fun m ↦ ?_)
        dsimp [actionLeft, curriedAction]
        have hz0 : (λ_ X).inv ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫ (ρ_ X).hom = 𝟙 X := by
          rw [ExactPairing.evaluation_coevaluation, assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id]
        have hz := congrArg (· ⊵ₗ m) hz0
        rw [id_actionHomLeft] at hz
        simp only [comp_actionHomLeft, leftUnitor_inv_actionHom, whiskerLeft_actionHomLeft,
          whiskerRight_actionHomLeft, rightUnitor_actionHom, assoc] at hz
        have ha : (αₗ (X ⊗ Y) X m).inv ≫ (α_ X Y X).hom ⊵ₗ m ≫ (αₗ X (Y ⊗ X) m).hom =
            (αₗ X Y (X ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y X m).inv := by
          rw [← cancel_epi (αₗ (X ⊗ Y) X m).hom, Iso.hom_inv_id_assoc,
            ← cancel_mono (X ⊴ₗ (αₗ Y X m).hom), assoc, assoc, assoc, ← actionHomRight_comp,
            Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]
        rw [reassoc_of% ha] at hz
        simp only [Iso.inv_hom_id_assoc] at hz
        simpa only [actionHomRight_comp, id_comp, assoc] using hz }

/-- In a right rigid monoidal category `B`, `actionLeft M X` preserves limits of any shape `J`. -/
theorem preservesLimitsOfShape_actionLeft {J : Type*} [Category* J] [RightRigidCategory B]
    (X : B) : PreservesLimitsOfShape J (actionLeft M X) :=
  let _ := (actionLeftAdjOfExactPairing (M := M) X Xᘁ).rightAdjoint_preservesLimits
  inferInstance

/-- In a left rigid monoidal category `B`, `actionLeft M X` preserves colimits of any shape `J`. -/
theorem preservesColimitsOfShape_actionLeft {J : Type*} [Category* J] [LeftRigidCategory B]
    (X : B) : PreservesColimitsOfShape J (actionLeft M X) :=
  let _ := (actionLeftAdjOfExactPairing (M := M) (ᘁX) X).leftAdjoint_preservesColimits
  inferInstance

/-- Over a right rigid monoidal category `B`, every lax left `B`-linear functor has invertible
lineators `μₗ F c d`. -/
theorem isIso_μₗ_of_rightRigid [RightRigidCategory B] (F : M ⥤ N) [F.LaxLeftLinear B]
    (c : B) (d : M) : IsIso (μₗ F c d) := by
  let invMap : F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d :=
    (λₗ (F.obj (c ⊙ₗ d))).inv ≫ (η_ c cᘁ ⊵ₗ F.obj (c ⊙ₗ d)) ≫ (αₗ c cᘁ (F.obj (c ⊙ₗ d))).hom ≫
      (c ⊴ₗ μₗ F cᘁ (c ⊙ₗ d)) ≫
      (c ⊴ₗ F.map ((αₗ cᘁ c d).inv ≫ (ε_ c cᘁ ⊵ₗ d) ≫ (λₗ d).hom))
  refine ⟨invMap, ?_, ?_⟩
  · -- `μₗ F c d ≫ invMap = 𝟙 (c ⊙ₗ F.obj d)`
    dsimp only [invMap]
    rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
      tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
      ← actionHomRight_comp]
    have hμ : (cᘁ ⊴ₗ μₗ F c d) ≫ μₗ F cᘁ (c ⊙ₗ d) =
        (αₗ cᘁ c (F.obj d)).inv ≫ μₗ F (cᘁ ⊗ c) d ≫ F.map (αₗ cᘁ c d).hom := by
      rw [← cancel_epi (αₗ cᘁ c (F.obj d)).hom, Iso.hom_inv_id_assoc,
        ← μₗ_associativity F cᘁ c d]
    rw [hμ, assoc, assoc, ← F.map_comp, Iso.hom_inv_id_assoc, F.map_comp,
      ← μₗ_naturality_left_assoc, ← μₗ_unitality]
    have hz0 : (λ_ c).inv ≫ (η_ c cᘁ ▷ c ≫ (α_ c cᘁ c).hom ≫ c ◁ ε_ c cᘁ) ≫ (ρ_ c).hom = 𝟙 c := by
      rw [ExactPairing.evaluation_coevaluation, assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id]
    have hz := congrArg (· ⊵ₗ F.obj d) hz0
    rw [id_actionHomLeft] at hz
    simp only [comp_actionHomLeft, leftUnitor_inv_actionHom, whiskerLeft_actionHomLeft,
      whiskerRight_actionHomLeft, rightUnitor_actionHom, assoc] at hz
    have ha : (αₗ (c ⊗ cᘁ) c (F.obj d)).inv ≫ (α_ c cᘁ c).hom ⊵ₗ F.obj d ≫
        (αₗ c (cᘁ ⊗ c) (F.obj d)).hom =
        (αₗ c cᘁ (c ⊙ₗ F.obj d)).hom ≫ c ⊴ₗ (αₗ cᘁ c (F.obj d)).inv := by
      rw [← cancel_epi (αₗ (c ⊗ cᘁ) c (F.obj d)).hom, Iso.hom_inv_id_assoc,
        ← cancel_mono (c ⊴ₗ (αₗ cᘁ c (F.obj d)).hom), assoc, assoc, assoc, ← actionHomRight_comp,
        Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]
    rw [reassoc_of% ha] at hz
    simpa only [actionHomRight_comp, Iso.inv_hom_id_assoc, assoc] using hz
  · -- `invMap ≫ μₗ F c d = 𝟙 (F.obj (c ⊙ₗ d))`
    dsimp only [invMap]
    rw [assoc, assoc, assoc, assoc, μₗ_naturality_right]
    rw [← μₗ_associativity_assoc, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc]
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
    have hact : (αₗ c cᘁ (c ⊙ₗ d)).hom ≫ c ⊴ₗ (αₗ cᘁ c d).inv ≫
        c ⊴ₗ (ε_ c cᘁ ⊵ₗ d) ≫ c ⊴ₗ (λₗ d).hom =
        (αₗ (c ⊗ cᘁ) c d).inv ≫ ((α_ c cᘁ c).hom ⊵ₗ d) ≫ ((c ◁ ε_ c cᘁ) ⊵ₗ d) ≫
          ((ρ_ c).hom ⊵ₗ d) := by
      simp only [whiskerLeft_actionHomLeft, rightUnitor_actionHom, assoc, Iso.inv_hom_id_assoc]
      rw [← cancel_epi (αₗ (c ⊗ cᘁ) c d).hom, Iso.hom_inv_id_assoc,
        ← associator_actionHom_assoc]
      simp only [← actionHomRight_comp_assoc, Iso.hom_inv_id_assoc]
    rw [actionHomRight_comp, actionHomRight_comp, hact]
    have hz0 : (λ_ c).inv ≫ (η_ c cᘁ ▷ c ≫ (α_ c cᘁ c).hom ≫ c ◁ ε_ c cᘁ) ≫ (ρ_ c).hom = 𝟙 c := by
      rw [ExactPairing.evaluation_coevaluation, assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id]
    have hz := congrArg (· ⊵ₗ d) hz0
    rw [id_actionHomLeft] at hz
    simp only [comp_actionHomLeft, leftUnitor_inv_actionHom, whiskerRight_actionHomLeft,
      assoc, Iso.inv_hom_id_assoc] at hz
    rw [hz, F.map_id]

/-- Upgrade any lax left `B`-linear functor over a right rigid category `B` to a strong left
`B`-linear functor, preserving `toLaxLeftLinear` definitionally. -/
@[expose, instance_reducible]
def leftLinearOfLaxLeftLinear [RightRigidCategory B] (F : M ⥤ N) [hF : F.LaxLeftLinear B] :
    F.LeftLinear B where
  toLaxLeftLinear := hF
  δₗ c d :=
    let _ : IsIso (μₗ F c d) := isIso_μₗ_of_rightRigid F c d
    CategoryTheory.inv (μₗ F c d)
  δₗ_naturality_left {c₁ c₂} f d := by
    let _ := isIso_μₗ_of_rightRigid F c₁ d
    let _ := isIso_μₗ_of_rightRigid F c₂ d
    rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, μₗ_naturality_left]
  δₗ_naturality_right c {d₁ d₂} f := by
    let _ := isIso_μₗ_of_rightRigid F c d₁
    let _ := isIso_μₗ_of_rightRigid F c d₂
    rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, μₗ_naturality_right]
  δₗ_associativity c c' d := by
    let _ := isIso_μₗ_of_rightRigid F (c ⊗ c') d
    let _ := isIso_μₗ_of_rightRigid F c' d
    let _ := isIso_μₗ_of_rightRigid F c (c' ⊙ₗ d)
    rw [← cancel_epi (μₗ F (c ⊗ c') d)]
    simp
  δₗ_unitality_inv d := by
    let _ := isIso_μₗ_of_rightRigid F (𝟙_ B) d
    rw [IsIso.eq_comp_inv, μₗ_unitality_inv]
  μₗ_comp_δₗ c d := by
    let _ := isIso_μₗ_of_rightRigid F c d
    exact IsIso.hom_inv_id _
  δₗ_comp_μₗ c d := by
    let _ := isIso_μₗ_of_rightRigid F c d
    exact IsIso.inv_hom_id _

end ActionAdjunctions

/-! ### Automatic Additivity and `ℂ`-Linearity of Module Functors -/

section AutomaticLinearity

variable {B M₁ M₂ : Type*} [Category* B] [Abelian B] [Linear ℂ B]
  [MonoidalCategory B]
  [Category* M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalLeftAction B M₁]
  [Category* M₂] [Preadditive M₂] [Linear ℂ M₂] [MonoidalLeftAction B M₂]

/-- Any strong left `B`-module functor between module categories with bilinear left actions is
automatically additive. -/
theorem leftLinearFunctor_additive (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    F.toFunctor.Additive := by
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  refine ⟨fun {m n} f g ↦ ?_⟩
  let _ : (actionRight B m).Additive := (hb₁.2 m).1
  let _ : (actionRight B (F.toFunctor.obj m)).Additive := (hb₂.2 (F.toFunctor.obj m)).1
  let U : B := 𝟙_ B ⊞ 𝟙_ B
  let Δ : 𝟙_ B ⟶ U := biprod.inl + biprod.inr
  let u : U ⊙ₗ m ⟶ n :=
    (biprod.fst ⊵ₗ m) ≫ (λₗ m).hom ≫ f + (biprod.snd ⊵ₗ m) ≫ (λₗ m).hom ≫ g
  have hact1 (a b : 𝟙_ B ⟶ U) : (a + b) ⊵ₗ m = (a ⊵ₗ m) + (b ⊵ₗ m) :=
    (actionRight B m).map_add (f := a) (g := b)
  have hact2 (a b : 𝟙_ B ⟶ U) :
      (a + b) ⊵ₗ F.toFunctor.obj m = (a ⊵ₗ F.toFunctor.obj m) + (b ⊵ₗ F.toFunctor.obj m) :=
    (actionRight B (F.toFunctor.obj m)).map_add (f := a) (g := b)
  have hzero1 : (0 : 𝟙_ B ⟶ 𝟙_ B) ⊵ₗ m = 0 := (actionRight B m).map_zero (𝟙_ B) (𝟙_ B)
  have hinl : (λₗ m).inv ≫ (biprod.inl ⊵ₗ m) ≫ u = f := by
    simp only [u, Preadditive.comp_add, ← comp_actionHomLeft_assoc, biprod.inl_fst,
      biprod.inl_snd, id_actionHomLeft, hzero1, zero_comp, add_zero, id_comp,
      Iso.inv_hom_id_assoc]
  have hinr : (λₗ m).inv ≫ (biprod.inr ⊵ₗ m) ≫ u = g := by
    simp only [u, Preadditive.comp_add, ← comp_actionHomLeft_assoc, biprod.inr_fst,
      biprod.inr_snd, id_actionHomLeft, hzero1, zero_comp, zero_add, id_comp,
      Iso.inv_hom_id_assoc]
  have hsum : f + g = (λₗ m).inv ≫ (Δ ⊵ₗ m) ≫ u := by
    simp only [Δ, hact1, Preadditive.add_comp, Preadditive.comp_add, hinl, hinr]
  have hnat (a : 𝟙_ B ⟶ U) :
      F.toFunctor.map (a ⊵ₗ m) =
        δₗ F.toFunctor (𝟙_ B) m ≫ (a ⊵ₗ F.toFunctor.obj m) ≫ μₗ F.toFunctor U m := by
    rw [μₗ_naturality_left, reassoc_of% (Functor.LeftLinear.δₗ_comp_μₗ F.toFunctor (𝟙_ B) m)]
  rw [hsum, F.toFunctor.map_comp, F.toFunctor.map_comp, hnat Δ]
  simp only [Δ, hact2, Preadditive.add_comp, Preadditive.comp_add, ← hnat,
    ← F.toFunctor.map_comp, hinl, hinr]

/-- Any strong left `B`-module functor between module categories with bilinear left actions is
automatically `ℂ`-linear. -/
theorem leftLinearFunctor_linear (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    Functor.Linear ℂ F.toFunctor := by
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  refine ⟨fun {m n} f r ↦ ?_⟩
  let _ : (actionRight B m).Additive := (hb₁.2 m).1
  let _ : Functor.Linear ℂ (actionRight B m) := (hb₁.2 m).2
  let _ : (actionRight B (F.toFunctor.obj m)).Additive := (hb₂.2 (F.toFunctor.obj m)).1
  let _ : Functor.Linear ℂ (actionRight B (F.toFunctor.obj m)) := (hb₂.2 (F.toFunctor.obj m)).2
  have hsmul1 : ((r • 𝟙 (𝟙_ B)) ⊵ₗ m) = r • 𝟙 (𝟙_ B ⊙ₗ m) := by
    change (actionRight B m).map (r • 𝟙 (𝟙_ B)) = _
    rw [Functor.map_smul, Functor.map_id]
    rfl
  have hsmul2 : ((r • 𝟙 (𝟙_ B)) ⊵ₗ F.toFunctor.obj m) = r • 𝟙 (𝟙_ B ⊙ₗ F.toFunctor.obj m) := by
    change (actionRight B (F.toFunctor.obj m)).map (r • 𝟙 (𝟙_ B)) = _
    rw [Functor.map_smul, Functor.map_id]
    rfl
  have hf : r • f = (λₗ m).inv ≫ ((r • 𝟙 (𝟙_ B)) ⊵ₗ m) ≫ (λₗ m).hom ≫ f := by
    rw [hsmul1, Linear.smul_comp, Linear.comp_smul, id_comp, Iso.inv_hom_id_assoc]
  have hnat : F.toFunctor.map ((r • 𝟙 (𝟙_ B)) ⊵ₗ m) =
      δₗ F.toFunctor (𝟙_ B) m ≫ ((r • 𝟙 (𝟙_ B)) ⊵ₗ F.toFunctor.obj m) ≫
        μₗ F.toFunctor (𝟙_ B) m := by
    rw [μₗ_naturality_left, reassoc_of% (Functor.LeftLinear.δₗ_comp_μₗ F.toFunctor (𝟙_ B) m)]
  rw [hf, F.toFunctor.map_comp, F.toFunctor.map_comp, hnat, hsmul2]
  simp only [Linear.smul_comp, Linear.comp_smul, id_comp,
    Functor.LeftLinear.δₗ_comp_μₗ, ← F.toFunctor.map_comp, Iso.inv_hom_id_assoc]

end AutomaticLinearity

end CategoryTheory

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction TauCeti Module
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-! ### Preadditive, Linear, Hom-Finite, and Abelian Structure on `LeftLinearFunctor` -/

section AbelianLeftLinear

variable {B M₁ M₂ : Type*} [Category* B] [MonoidalCategory B]
  [Category* M₁] [MonoidalLeftAction B M₁]
  [Category* M₂] [MonoidalLeftAction B M₂]

/-- Forgetful functor from strong left `B`-module functors to bare functors `M₁ ⥤ M₂`. -/
@[expose]
def LeftLinearFunctor.forgetToFunctor : LeftLinearFunctor B M₁ M₂ ⥤ (M₁ ⥤ M₂) where
  obj F := F.toFunctor
  map τ := τ.hom

@[simp]
lemma LeftLinearFunctor.forgetToFunctor_obj (F : LeftLinearFunctor B M₁ M₂) :
    (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)).obj F = F.toFunctor := rfl

@[simp]
lemma LeftLinearFunctor.forgetToFunctor_map {F G : LeftLinearFunctor B M₁ M₂} (τ : F ⟶ G) :
    (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)).map τ = τ.hom := rfl

instance LeftLinearFunctor.faithful_forgetToFunctor :
    (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)).Faithful where
  map_injective h := by
    ext m
    exact congrArg (fun η ↦ η.app m) h

instance LeftLinearFunctor.reflectsIsomorphisms_forgetToFunctor :
    (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)).ReflectsIsomorphisms where
  reflects {F G} τ h := by
    have _ : IsIso τ.hom := h
    let e : F.toFunctor ≅ G.toFunctor := asIso τ.hom
    have _ : NatTrans.IsLeftLinear e.hom B := τ.isLeftLinear
    exact ⟨(LeftLinearFunctor.isoMk (F := F) (G := G) e).inv,
      by ext m; simp [e], by ext m; simp [e]⟩

section PreadditiveLinear

variable [Preadditive B] [Linear ℂ B] [Preadditive M₂] [Linear ℂ M₂]

private lemma actionHomRight_zero (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) (y z : M₂) :
    X ⊴ₗ (0 : y ⟶ z) = 0 :=
  let _ := (hb₂.1 X).1; (actionLeft M₂ X).map_zero y z

private lemma actionHomRight_add (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) {y z : M₂}
    (f g : y ⟶ z) : X ⊴ₗ (f + g) = (X ⊴ₗ f) + (X ⊴ₗ g) :=
  let _ := (hb₂.1 X).1; (actionLeft M₂ X).map_add (f := f) (g := g)

private lemma actionHomRight_neg (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) {y z : M₂}
    (f : y ⟶ z) : X ⊴ₗ (-f) = -(X ⊴ₗ f) :=
  let _ := (hb₂.1 X).1; (actionLeft M₂ X).map_neg

private lemma actionHomRight_sub (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) {y z : M₂}
    (f g : y ⟶ z) : X ⊴ₗ (f - g) = (X ⊴ₗ f) - (X ⊴ₗ g) :=
  let _ := (hb₂.1 X).1; (actionLeft M₂ X).map_sub

private lemma actionHomRight_nsmul (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) {y z : M₂}
    (n : ℕ) (f : y ⟶ z) : X ⊴ₗ (n • f) = n • (X ⊴ₗ f) :=
  let _ := (hb₂.1 X).1; (actionLeft M₂ X).map_nsmul

private lemma actionHomRight_zsmul (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) {y z : M₂}
    (n : ℤ) (f : y ⟶ z) : X ⊴ₗ (n • f) = n • (X ⊴ₗ f) :=
  let _ := (hb₂.1 X).1; (actionLeft M₂ X).map_zsmul

private lemma actionHomRight_smul (hb₂ : IsBilinearLeftAction ℂ B M₂) (X : B) {y z : M₂}
    (r : ℂ) (f : y ⟶ z) : X ⊴ₗ (r • f) = r • (X ⊴ₗ f) :=
  let _ := (hb₂.1 X).1; let _ := (hb₂.1 X).2; (actionLeft M₂ X).map_smul r f

/-- Pointwise preadditive structure on `LeftLinearFunctor B M₁ M₂` under a bilinear action on
`M₂`. -/
@[expose, instance_reducible]
def LeftLinearFunctor.preadditiveOfBilinear (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    Preadditive (LeftLinearFunctor B M₁ M₂) where
  homGroup F G :=
    { zero := { hom := 0, isLeftLinear := ⟨fun X m ↦ by
        change μₗ F.toFunctor X m ≫ 0 = (X ⊴ₗ 0) ≫ μₗ G.toFunctor X m
        rw [actionHomRight_zero hb₂, comp_zero, zero_comp]⟩ }
      add := fun α β ↦ { hom := α.hom + β.hom, isLeftLinear := ⟨fun X m ↦ by
        change μₗ F.toFunctor X m ≫ (α.hom.app (X ⊙ₗ m) + β.hom.app (X ⊙ₗ m)) =
          (X ⊴ₗ (α.hom.app m + β.hom.app m)) ≫ μₗ G.toFunctor X m
        rw [actionHomRight_add hb₂, Preadditive.comp_add, Preadditive.add_comp]
        exact congrArg₂ (· + ·) (NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m)
          (NatTrans.IsLeftLinear.μₗ_comp_app β.hom X m)⟩ }
      neg := fun α ↦ { hom := -α.hom, isLeftLinear := ⟨fun X m ↦ by
        change μₗ F.toFunctor X m ≫ (-α.hom.app (X ⊙ₗ m)) =
          (X ⊴ₗ (-α.hom.app m)) ≫ μₗ G.toFunctor X m
        rw [actionHomRight_neg hb₂, Preadditive.comp_neg, Preadditive.neg_comp]
        exact congrArg (- ·) (NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m)⟩ }
      sub := fun α β ↦ { hom := α.hom - β.hom, isLeftLinear := ⟨fun X m ↦ by
        change μₗ F.toFunctor X m ≫ (α.hom.app (X ⊙ₗ m) - β.hom.app (X ⊙ₗ m)) =
          (X ⊴ₗ (α.hom.app m - β.hom.app m)) ≫ μₗ G.toFunctor X m
        rw [actionHomRight_sub hb₂, Preadditive.comp_sub, Preadditive.sub_comp]
        exact congrArg₂ (· - ·) (NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m)
          (NatTrans.IsLeftLinear.μₗ_comp_app β.hom X m)⟩ }
      nsmul := fun n α ↦ { hom := n • α.hom, isLeftLinear := ⟨fun X m ↦ by
        change μₗ F.toFunctor X m ≫ (n • α.hom.app (X ⊙ₗ m)) =
          (X ⊴ₗ (n • α.hom.app m)) ≫ μₗ G.toFunctor X m
        rw [actionHomRight_nsmul hb₂, Preadditive.comp_nsmul, Preadditive.nsmul_comp]
        exact congrArg (n • ·) (NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m)⟩ }
      zsmul := fun n α ↦ { hom := n • α.hom, isLeftLinear := ⟨fun X m ↦ by
        change μₗ F.toFunctor X m ≫ (n • α.hom.app (X ⊙ₗ m)) =
          (X ⊴ₗ (n • α.hom.app m)) ≫ μₗ G.toFunctor X m
        rw [actionHomRight_zsmul hb₂, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
        exact congrArg (n • ·) (NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m)⟩ }
      add_assoc := fun _ _ _ ↦ by ext m; exact add_assoc _ _ _
      zero_add := fun _ ↦ by ext m; exact zero_add _
      add_zero := fun _ ↦ by ext m; exact add_zero _
      nsmul_zero := fun _ ↦ by ext m; exact zero_smul ℕ _
      nsmul_succ := fun n _ ↦ by ext m; exact succ_nsmul _ n
      zsmul_zero' := fun _ ↦ by ext m; exact zero_smul ℤ _
      zsmul_succ' := fun n α ↦ by ext m; exact SubNegMonoid.zsmul_succ' n (α.hom.app m)
      zsmul_neg' := fun n α ↦ by ext m; exact SubNegMonoid.zsmul_neg' n (α.hom.app m)
      sub_eq_add_neg := fun _ _ ↦ by ext m; exact sub_eq_add_neg _ _
      neg_add_cancel := fun _ ↦ by ext m; exact neg_add_cancel _
      add_comm := fun _ _ ↦ by ext m; exact add_comm _ _ }
  add_comp := fun _ _ _ f g h ↦ by
    ext m
    exact Preadditive.add_comp _ _ _ (f.hom.app m) (g.hom.app m) (h.hom.app m)
  comp_add := fun _ _ _ f g h ↦ by
    ext m
    exact Preadditive.comp_add _ _ _ (f.hom.app m) (g.hom.app m) (h.hom.app m)

/-- Pointwise `ℂ`-linear structure on `LeftLinearFunctor B M₁ M₂` under a bilinear action on
`M₂`. -/
@[expose, instance_reducible]
def LeftLinearFunctor.linearOfBilinear (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    Linear ℂ (LeftLinearFunctor B M₁ M₂) :=
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  { homModule := fun F G ↦
      { smul := fun r α ↦
          { hom :=
              { app := fun m ↦ r • α.hom.app m
                naturality := fun {m m'} g ↦ by
                  simp only [Linear.comp_smul, Linear.smul_comp, α.hom.naturality] }
            isLeftLinear := ⟨fun X m ↦ by
              change μₗ F.toFunctor X m ≫ (r • α.hom.app (X ⊙ₗ m)) =
                (X ⊴ₗ (r • α.hom.app m)) ≫ μₗ G.toFunctor X m
              rw [actionHomRight_smul hb₂, Linear.comp_smul, Linear.smul_comp]
              exact congrArg (r • ·) (NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m)⟩ }
        one_smul := fun _ ↦ by ext m; exact one_smul ℂ _
        mul_smul := fun _ _ _ ↦ by ext m; exact mul_smul _ _ _
        smul_zero := fun _ ↦ by ext m; exact smul_zero _
        smul_add := fun _ _ _ ↦ by ext m; exact smul_add _ _ _
        add_smul := fun _ _ _ ↦ by ext m; exact add_smul _ _ _
        zero_smul := fun _ ↦ by ext m; exact zero_smul ℂ _ }
    smul_comp := fun _ _ _ r f g ↦ by
      ext m
      exact Linear.smul_comp _ _ _ r (f.hom.app m) (g.hom.app m)
    comp_smul := fun _ _ _ f r g ↦ by
      ext m
      exact Linear.comp_smul _ _ _ (f.hom.app m) r (g.hom.app m) }

@[simp]
lemma LeftLinearFunctor.zero_hom_app (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (F G : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    (0 : F ⟶ G).hom.app m = 0 := rfl

@[simp]
lemma LeftLinearFunctor.add_hom_app (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {F G : LeftLinearFunctor B M₁ M₂} (α β : F ⟶ G) (m : M₁) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    (α + β).hom.app m = α.hom.app m + β.hom.app m := rfl

@[simp]
lemma LeftLinearFunctor.smul_hom_app (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {F G : LeftLinearFunctor B M₁ M₂} (r : ℂ) (α : F ⟶ G) (m : M₁) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    (r • α).hom.app m = r • α.hom.app m := rfl

lemma LeftLinearFunctor.additive_forgetToFunctor (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)).Additive :=
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  ⟨fun {_ _} _ _ ↦ rfl⟩

end PreadditiveLinear

/-- Every Hom space in `LeftLinearFunctor B M₁ M₂` is finite-dimensional over `ℂ` when `M₁` is
finite semisimple with finitely many simple classes and `M₂` has finite-dimensional Hom spaces. -/
theorem LeftLinearFunctor.finiteDimensional_hom [Abelian B] [Linear ℂ B]
    [Abelian M₁] [Linear ℂ M₁]
    [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
    [Preadditive M₂] [Linear ℂ M₂] [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)]
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (F G : LeftLinearFunctor B M₁ M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    FiniteDimensional ℂ (F ⟶ G) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let ev : (F ⟶ G) →ₗ[ℂ]
      (∀ a : SimpleClasses M₁, F.toFunctor.obj a.repr ⟶ G.toFunctor.obj a.repr) :=
    { toFun := fun τ a ↦ τ.hom.app a.repr
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev := fun α β h ↦ by
    have hnat : α.hom = β.hom := TauCeti.natTrans_ext_of_simple fun S _ ↦ by
      let e := SimpleClasses.classOfReprIso S
      have ha : α.hom.app (SimpleClasses.classOf S).repr =
          β.hom.app (SimpleClasses.classOf S).repr := congrFun h (SimpleClasses.classOf S)
      have h1 := α.hom.naturality e.hom
      have h2 := β.hom.naturality e.hom
      rw [← cancel_epi (F.toFunctor.map e.hom), h1, h2, ha]
    ext m
    exact congrArg (fun η ↦ η.app m) hnat
  exact FiniteDimensional.of_injective ev hinj

section LimitsAndAbelian

variable [RigidCategory B] [Abelian M₂]

/-- Left `B`-linearity on the limit cone point of a diagram in `LeftLinearFunctor B M₁ M₂`,
together with left-linearity of the cone projections. -/
private def conePointLift {J : Type} [Category.{0} J] [HasLimitsOfShape J M₂]
    {K : J ⥤ LeftLinearFunctor B M₁ M₂}
    {c : Cone (K ⋙ LeftLinearFunctor.forgetToFunctor)} (hc : IsLimit c) :
    Σ' (_ : c.pt.LeftLinear B),
      ∀ j : J, let π : c.pt ⟶ (K.obj j).toFunctor := c.π.app j; NatTrans.IsLeftLinear π B := by
  have hlim (m : M₁) : IsLimit (((evaluation M₁ M₂).obj m).mapCone c) :=
    isLimitOfPreserves ((evaluation M₁ M₂).obj m) hc
  have hlimAct (X : B) (m : M₁) :
      IsLimit ((actionLeft M₂ X).mapCone (((evaluation M₁ M₂).obj m).mapCone c)) :=
    let _ := preservesLimitsOfShape_actionLeft (J := J) (M := M₂) X
    isLimitOfPreserves (actionLeft M₂ X) (hlim m)
  let πj (j : J) : c.pt ⟶ (K.obj j).toFunctor := c.π.app j
  let μIso (X : B) (m : M₁) : X ⊙ₗ c.pt.obj m ≅ c.pt.obj (X ⊙ₗ m) :=
    IsLimit.conePointsIsoOfNatIso (hlimAct X m) (hlim (X ⊙ₗ m))
      (NatIso.ofComponents
        (fun j ↦ Functor.LeftLinear.μₗIso (K.obj j).toFunctor X m)
        (fun {i j} f ↦ by
          dsimp [actionLeft, curriedAction]
          exact (NatTrans.IsLeftLinear.μₗ_comp_app (K.map f).hom X m).symm))
  have hμπ (X : B) (m : M₁) (j : J) :
      (μIso X m).hom ≫ (πj j).app (X ⊙ₗ m) =
        (X ⊴ₗ (πj j).app m) ≫ μₗ (K.obj j).toFunctor X m :=
    IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ j
  let hlax : c.pt.LaxLeftLinear B :=
    { μₗ := fun X m ↦ (μIso X m).hom
      μₗ_naturality_left := fun {X Y} f m ↦ (hlim (Y ⊙ₗ m)).hom_ext fun j ↦ by
        change (f ⊵ₗ c.pt.obj m ≫ (μIso Y m).hom) ≫ (πj j).app (Y ⊙ₗ m) =
          ((μIso X m).hom ≫ c.pt.map (f ⊵ₗ m)) ≫ (πj j).app (Y ⊙ₗ m)
        rw [assoc, hμπ, assoc, (πj j).naturality, ← assoc (μIso X m).hom, hμπ, assoc,
          ← μₗ_naturality_left, action_exchange_assoc]
      μₗ_naturality_right := fun X {m m'} g ↦ (hlim (X ⊙ₗ m')).hom_ext fun j ↦ by
        change (X ⊴ₗ c.pt.map g ≫ (μIso X m').hom) ≫ (πj j).app (X ⊙ₗ m') =
          ((μIso X m).hom ≫ c.pt.map (X ⊴ₗ g)) ≫ (πj j).app (X ⊙ₗ m')
        rw [assoc, hμπ, assoc, (πj j).naturality, ← assoc (μIso X m).hom, hμπ, assoc,
          ← μₗ_naturality_right, ← actionHomRight_comp_assoc, (πj j).naturality,
          actionHomRight_comp_assoc]
      μₗ_associativity := fun X Y m ↦ (hlim (X ⊙ₗ Y ⊙ₗ m)).hom_ext fun j ↦ by
        change ((μIso (X ⊗ Y) m).hom ≫ c.pt.map (αₗ X Y m).hom) ≫ (πj j).app (X ⊙ₗ Y ⊙ₗ m) =
          ((αₗ X Y (c.pt.obj m)).hom ≫ X ⊴ₗ (μIso Y m).hom ≫ (μIso X (Y ⊙ₗ m)).hom) ≫
            (πj j).app (X ⊙ₗ Y ⊙ₗ m)
        rw [assoc, (πj j).naturality, ← assoc (μIso (X ⊗ Y) m).hom, hμπ, assoc,
          μₗ_associativity, assoc, assoc, hμπ, ← actionHomRight_comp_assoc, hμπ,
          actionHomRight_comp_assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc]
      μₗ_unitality := fun m ↦ (hlim m).hom_ext fun j ↦ by
        change (λₗ (c.pt.obj m)).hom ≫ (πj j).app m =
          ((μIso (𝟙_ B) m).hom ≫ c.pt.map (λₗ m).hom) ≫ (πj j).app m
        rw [assoc, (πj j).naturality, ← assoc (μIso (𝟙_ B) m).hom, hμπ, assoc,
          ← μₗ_unitality, actionUnitIso_hom_naturality] }
  let hlin : c.pt.LeftLinear B := @leftLinearOfLaxLeftLinear B M₁ M₂ _ _ _ _ _ _ _ c.pt hlax
  exact ⟨hlin, fun j ↦ ⟨fun X m ↦ hμπ X m j⟩⟩

/-- `LeftLinearFunctor.forgetToFunctor` creates limits of shape `J` whenever `M₂` has them. -/
@[instance_reducible]
def LeftLinearFunctor.createsLimitForget {J : Type} [Category.{0} J] [HasLimitsOfShape J M₂]
    (K : J ⥤ LeftLinearFunctor B M₁ M₂) :
    CreatesLimit K (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
  createsLimitOfReflectsIso fun c hc ↦
    let lifted := conePointLift hc
    let _ := lifted.1
    let pt : LeftLinearFunctor B M₁ M₂ := { toFunctor := c.pt }
    let πLin (j : J) : pt ⟶ K.obj j := { hom := c.π.app j, isLeftLinear := lifted.2 j }
    let cone : Cone K :=
      { pt := pt
        π :=
          { app := πLin
            naturality := fun {i j} f ↦ by
              ext m
              exact congrArg (fun η ↦ η.app m) (c.π.naturality f) } }
    { liftedCone := cone
      validLift := Cone.ext (Iso.refl _) fun j ↦ (id_comp (c.π.app j)).symm
      makesLimit :=
        { lift := fun s ↦
            let f : s.pt.toFunctor ⟶ c.pt :=
              hc.lift (LeftLinearFunctor.forgetToFunctor.mapCone s)
            { hom := f
              isLeftLinear := ⟨fun X m ↦ by
                have hlim : IsLimit (((evaluation M₁ M₂).obj (X ⊙ₗ m)).mapCone c) :=
                  isLimitOfPreserves ((evaluation M₁ M₂).obj (X ⊙ₗ m)) hc
                refine hlim.hom_ext fun j ↦ ?_
                let cj : c.pt ⟶ (K.obj j).toFunctor := c.π.app j
                let sj : s.pt.toFunctor ⟶ (K.obj j).toFunctor := (s.π.app j).hom
                have hfac : f ≫ cj = sj := hc.fac _ j
                have hfac_app (n : M₁) : f.app n ≫ cj.app n = sj.app n :=
                  congrArg (fun η ↦ η.app n) hfac
                change (μₗ s.pt.toFunctor X m ≫ f.app (X ⊙ₗ m)) ≫ cj.app (X ⊙ₗ m) =
                  ((X ⊴ₗ f.app m) ≫ μₗ pt.toFunctor X m) ≫ cj.app (X ⊙ₗ m)
                have hπ : μₗ pt.toFunctor X m ≫ cj.app (X ⊙ₗ m) =
                    (X ⊴ₗ cj.app m) ≫ μₗ (K.obj j).toFunctor X m :=
                  (lifted.2 j).μₗ_comp_app X m
                have hs : μₗ s.pt.toFunctor X m ≫ sj.app (X ⊙ₗ m) =
                    (X ⊴ₗ sj.app m) ≫ μₗ (K.obj j).toFunctor X m :=
                  (s.π.app j).isLeftLinear.μₗ_comp_app X m
                rw [assoc, hfac_app, hs, assoc, hπ, ← actionHomRight_comp_assoc, hfac_app]⟩ }
          fac := fun s j ↦ by
            ext m
            exact congrArg (fun η ↦ η.app m)
              (hc.fac (LeftLinearFunctor.forgetToFunctor.mapCone s) j)
          uniq := fun s m hm ↦ by
            ext x
            have heq : m.hom = hc.lift (LeftLinearFunctor.forgetToFunctor.mapCone s) :=
              hc.uniq (LeftLinearFunctor.forgetToFunctor.mapCone s) m.hom fun j ↦
                congrArg LeftLinearFunctor.Hom.hom (hm j)
            exact congrArg (fun η ↦ η.app x) heq } }

/-- Left `B`-linearity on the colimit cocone point of a diagram in `LeftLinearFunctor B M₁ M₂`,
together with left-linearity of the cocone inclusions. -/
private def coconePointLift {J : Type} [Category.{0} J] [HasColimitsOfShape J M₂]
    {K : J ⥤ LeftLinearFunctor B M₁ M₂}
    {c : Cocone (K ⋙ LeftLinearFunctor.forgetToFunctor)} (hc : IsColimit c) :
    Σ' (_ : c.pt.LeftLinear B),
      ∀ j : J, let ι : (K.obj j).toFunctor ⟶ c.pt := c.ι.app j; NatTrans.IsLeftLinear ι B := by
  have hcolim (m : M₁) : IsColimit (((evaluation M₁ M₂).obj m).mapCocone c) :=
    isColimitOfPreserves ((evaluation M₁ M₂).obj m) hc
  have hcolimAct (X : B) (m : M₁) :
      IsColimit ((actionLeft M₂ X).mapCocone (((evaluation M₁ M₂).obj m).mapCocone c)) :=
    let _ := preservesColimitsOfShape_actionLeft (J := J) (M := M₂) X
    isColimitOfPreserves (actionLeft M₂ X) (hcolim m)
  let ιj (j : J) : (K.obj j).toFunctor ⟶ c.pt := c.ι.app j
  let αNat (X : B) (m : M₁) :
      (K ⋙ LeftLinearFunctor.forgetToFunctor ⋙ (evaluation M₁ M₂).obj m ⋙ actionLeft M₂ X) ≅
        (K ⋙ LeftLinearFunctor.forgetToFunctor ⋙ (evaluation M₁ M₂).obj (X ⊙ₗ m)) :=
    NatIso.ofComponents
      (fun j ↦ Functor.LeftLinear.μₗIso (K.obj j).toFunctor X m)
      (fun {i j} f ↦ by
        dsimp [actionLeft, curriedAction]
        exact (NatTrans.IsLeftLinear.μₗ_comp_app (K.map f).hom X m).symm)
  let μIso (X : B) (m : M₁) : X ⊙ₗ c.pt.obj m ≅ c.pt.obj (X ⊙ₗ m) :=
    IsColimit.coconePointsIsoOfNatIso (hcolimAct X m) (hcolim (X ⊙ₗ m)) (αNat X m)
  have hμi (X : B) (m : M₁) (j : J) :
      (X ⊴ₗ (ιj j).app m) ≫ (μIso X m).hom =
        μₗ (K.obj j).toFunctor X m ≫ (ιj j).app (X ⊙ₗ m) :=
    IsColimit.comp_coconePointsIsoOfNatIso_hom (hcolimAct X m) (hcolim (X ⊙ₗ m)) (αNat X m) j
  let hlax : c.pt.LaxLeftLinear B :=
    { μₗ := fun X m ↦ (μIso X m).hom
      μₗ_naturality_left := fun {X Y} f m ↦ (hcolimAct X m).hom_ext fun j ↦ by
        change (X ⊴ₗ (ιj j).app m) ≫ f ⊵ₗ c.pt.obj m ≫ (μIso Y m).hom =
          (X ⊴ₗ (ιj j).app m) ≫ (μIso X m).hom ≫ c.pt.map (f ⊵ₗ m)
        rw [action_exchange_assoc, hμi, ← assoc (X ⊴ₗ (ιj j).app m), hμi, assoc,
          ← (ιj j).naturality, μₗ_naturality_left_assoc]
      μₗ_naturality_right := fun X {m m'} g ↦ (hcolimAct X m).hom_ext fun j ↦ by
        change (X ⊴ₗ (ιj j).app m) ≫ X ⊴ₗ c.pt.map g ≫ (μIso X m').hom =
          (X ⊴ₗ (ιj j).app m) ≫ (μIso X m).hom ≫ c.pt.map (X ⊴ₗ g)
        rw [← actionHomRight_comp_assoc, ← (ιj j).naturality, actionHomRight_comp_assoc,
          hμi, ← assoc (X ⊴ₗ (ιj j).app m), hμi, assoc, ← (ιj j).naturality,
          μₗ_naturality_right_assoc]
      μₗ_associativity := fun X Y m ↦ (hcolimAct (X ⊗ Y) m).hom_ext fun j ↦ by
        change ((X ⊗ Y) ⊴ₗ (ιj j).app m) ≫ (μIso (X ⊗ Y) m).hom ≫ c.pt.map (αₗ X Y m).hom =
          ((X ⊗ Y) ⊴ₗ (ιj j).app m) ≫
            (αₗ X Y (c.pt.obj m)).hom ≫ X ⊴ₗ (μIso Y m).hom ≫ (μIso X (Y ⊙ₗ m)).hom
        rw [← assoc, hμi, assoc, ← (ιj j).naturality, μₗ_associativity_assoc,
          tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hμi,
          actionHomRight_comp_assoc, hμi]
      μₗ_unitality := fun m ↦ (hcolimAct (𝟙_ B) m).hom_ext fun j ↦ by
        change (𝟙_ B ⊴ₗ (ιj j).app m) ≫ (λₗ (c.pt.obj m)).hom =
          (𝟙_ B ⊴ₗ (ιj j).app m) ≫ (μIso (𝟙_ B) m).hom ≫ c.pt.map (λₗ m).hom
        rw [← assoc, hμi, assoc, ← (ιj j).naturality, ← μₗ_unitality_assoc,
          actionUnitIso_hom_naturality] }
  let hlin : c.pt.LeftLinear B := @leftLinearOfLaxLeftLinear B M₁ M₂ _ _ _ _ _ _ _ c.pt hlax
  exact ⟨hlin, fun j ↦ ⟨fun X m ↦ (hμi X m j).symm⟩⟩

/-- `LeftLinearFunctor.forgetToFunctor` creates colimits of shape `J` whenever `M₂` has them. -/
@[instance_reducible]
def LeftLinearFunctor.createsColimitForget {J : Type} [Category.{0} J] [HasColimitsOfShape J M₂]
    (K : J ⥤ LeftLinearFunctor B M₁ M₂) :
    CreatesColimit K (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
  createsColimitOfReflectsIso fun c hc ↦
    let lifted := coconePointLift hc
    let _ := lifted.1
    let pt : LeftLinearFunctor B M₁ M₂ := { toFunctor := c.pt }
    let ιLin (j : J) : K.obj j ⟶ pt := { hom := c.ι.app j, isLeftLinear := lifted.2 j }
    let cocone : Cocone K :=
      { pt := pt
        ι :=
          { app := ιLin
            naturality := fun {i j} f ↦ by
              ext m
              exact congrArg (fun η ↦ η.app m) (c.ι.naturality f) } }
    { liftedCocone := cocone
      validLift := Cocone.ext (Iso.refl _) fun j ↦ comp_id (c.ι.app j)
      makesColimit :=
        { desc := fun s ↦
            let f : c.pt ⟶ s.pt.toFunctor :=
              hc.desc (LeftLinearFunctor.forgetToFunctor.mapCocone s)
            { hom := f
              isLeftLinear := ⟨fun X m ↦ by
                have hcolim : IsColimit (((evaluation M₁ M₂).obj m).mapCocone c) :=
                  isColimitOfPreserves ((evaluation M₁ M₂).obj m) hc
                have hcolimAct :
                    IsColimit ((actionLeft M₂ X).mapCocone
                      (((evaluation M₁ M₂).obj m).mapCocone c)) :=
                  let _ := preservesColimitsOfShape_actionLeft (J := J) (M := M₂) X
                  isColimitOfPreserves (actionLeft M₂ X) hcolim
                refine hcolimAct.hom_ext fun j ↦ ?_
                let cj : (K.obj j).toFunctor ⟶ c.pt := c.ι.app j
                let sj : (K.obj j).toFunctor ⟶ s.pt.toFunctor := (s.ι.app j).hom
                have hfac : cj ≫ f = sj := hc.fac _ j
                have hfac_app (n : M₁) : cj.app n ≫ f.app n = sj.app n :=
                  congrArg (fun η ↦ η.app n) hfac
                change (X ⊴ₗ cj.app m) ≫ μₗ pt.toFunctor X m ≫ f.app (X ⊙ₗ m) =
                  (X ⊴ₗ cj.app m) ≫ (X ⊴ₗ f.app m) ≫ μₗ s.pt.toFunctor X m
                have hι : μₗ (K.obj j).toFunctor X m ≫ cj.app (X ⊙ₗ m) =
                    (X ⊴ₗ cj.app m) ≫ μₗ pt.toFunctor X m :=
                  (lifted.2 j).μₗ_comp_app X m
                have hs : μₗ (K.obj j).toFunctor X m ≫ sj.app (X ⊙ₗ m) =
                    (X ⊴ₗ sj.app m) ≫ μₗ s.pt.toFunctor X m :=
                  (s.ι.app j).isLeftLinear.μₗ_comp_app X m
                rw [← assoc, ← hι, assoc, hfac_app, hs, ← actionHomRight_comp_assoc, hfac_app]⟩ }
          fac := fun s j ↦ by
            ext m
            exact congrArg (fun η ↦ η.app m)
              (hc.fac (LeftLinearFunctor.forgetToFunctor.mapCocone s) j)
          uniq := fun s m hm ↦ by
            ext x
            have heq : m.hom = hc.desc (LeftLinearFunctor.forgetToFunctor.mapCocone s) :=
              hc.uniq (LeftLinearFunctor.forgetToFunctor.mapCocone s) m.hom fun j ↦
                congrArg LeftLinearFunctor.Hom.hom (hm j)
            exact congrArg (fun η ↦ η.app x) heq } }

/-- `LeftLinearFunctor B M₁ M₂` has finite limits, and `forgetToFunctor` preserves them. -/
theorem LeftLinearFunctor.hasFiniteLimits :
    HasFiniteLimits (LeftLinearFunctor B M₁ M₂) :=
  ⟨fun J _ _ ↦
    let _ : CreatesLimitsOfShape J
        (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
      ⟨fun {K} ↦ LeftLinearFunctor.createsLimitForget K⟩
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
      (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂))⟩

/-- `LeftLinearFunctor B M₁ M₂` has finite colimits, and `forgetToFunctor` preserves them. -/
theorem LeftLinearFunctor.hasFiniteColimits :
    HasFiniteColimits (LeftLinearFunctor B M₁ M₂) :=
  ⟨fun J _ _ ↦
    let _ : CreatesColimitsOfShape J
        (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
      ⟨fun {K} ↦ LeftLinearFunctor.createsColimitForget K⟩
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
      (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂))⟩

theorem LeftLinearFunctor.preservesFiniteLimits_forget :
    PreservesFiniteLimits (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
  ⟨fun J _ _ ↦
    let _ : CreatesLimitsOfShape J
        (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
      ⟨fun {K} ↦ LeftLinearFunctor.createsLimitForget K⟩
    inferInstance⟩

theorem LeftLinearFunctor.preservesFiniteColimits_forget :
    PreservesFiniteColimits (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
  ⟨fun J _ _ ↦
    let _ : CreatesColimitsOfShape J
        (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) :=
      ⟨fun {K} ↦ LeftLinearFunctor.createsColimitForget K⟩
    inferInstance⟩

theorem LeftLinearFunctor.isIso_coimageImageComparison [Preadditive B] [Linear ℂ B]
    [Linear ℂ M₂] (hb₂ : IsBilinearLeftAction ℂ B M₂)
    {X Y : LeftLinearFunctor B M₁ M₂} (f : X ⟶ Y) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ : HasFiniteLimits (LeftLinearFunctor B M₁ M₂) := LeftLinearFunctor.hasFiniteLimits
    let _ : HasFiniteColimits (LeftLinearFunctor B M₁ M₂) := LeftLinearFunctor.hasFiniteColimits
    IsIso (Abelian.coimageImageComparison f) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ : HasFiniteLimits (LeftLinearFunctor B M₁ M₂) := LeftLinearFunctor.hasFiniteLimits
  let _ : HasFiniteColimits (LeftLinearFunctor B M₁ M₂) := LeftLinearFunctor.hasFiniteColimits
  let _ := LeftLinearFunctor.preservesFiniteLimits_forget (B := B) (M₁ := M₁) (M₂ := M₂)
  let _ := LeftLinearFunctor.preservesFiniteColimits_forget (B := B) (M₁ := M₁) (M₂ := M₂)
  let _ := LeftLinearFunctor.additive_forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂) hb₂
  have _ := IsIso.of_isIso_fac_right
    (Abelian.PreservesCoimage.hom_coimageImageComparison
      (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂)) f).symm
  exact isIso_of_reflects_iso _ (LeftLinearFunctor.forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂))

/-- `LeftLinearFunctor B M₁ M₂` is an abelian category when `B` is rigid, `M₂` is abelian, and
`B` acts bilinearly on `M₂`. -/
@[expose, instance_reducible]
def LeftLinearFunctor.abelianOfBilinear [Preadditive B] [Linear ℂ B] [Linear ℂ M₂]
    (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    Abelian (LeftLinearFunctor B M₁ M₂) :=
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ : HasFiniteLimits (LeftLinearFunctor B M₁ M₂) := LeftLinearFunctor.hasFiniteLimits
  let _ : HasFiniteColimits (LeftLinearFunctor B M₁ M₂) := LeftLinearFunctor.hasFiniteColimits
  let _ (X Y : LeftLinearFunctor B M₁ M₂) (f : X ⟶ Y) :
      IsIso (Abelian.coimageImageComparison f) :=
    LeftLinearFunctor.isIso_coimageImageComparison hb₂ f
  Abelian.ofCoimageImageComparisonIsIso

end LimitsAndAbelian

end AbelianLeftLinear

end PaperLib.CategoryTheory

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction TauCeti Module
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-! ### Right Adjoints in Finite Semisimple Categories and Left-Linear Adjoints -/

section RightAdjoint

section GeneralSemisimple

variable {C D : Type*} [Category* C] [Abelian C] [Linear ℂ C] [IsFiniteSemisimpleCategory C]
  [Finite (SimpleClasses C)] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Category* D] [Abelian D] [Linear ℂ D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)]

private lemma biproduct_ι_desc_lift_π {E : Type*} [Category* E] [Preadditive E]
    [HasFiniteBiproducts E] {J K : Type*} [Finite J] [Finite K]
    {f : J → E} {g : K → E} (m : ∀ j k, f j ⟶ g k) (j : J) (k : K) :
    biproduct.ι f j ≫ (biproduct.desc fun a ↦ biproduct.lift fun b ↦ m a b) ≫ biproduct.π g k =
      m j k := by
  rw [biproduct.ι_desc_assoc, biproduct.lift_π]

private lemma biproduct_ι_desc_lift_comp_π {E : Type*} [Category* E] [Preadditive E]
    [HasFiniteBiproducts E] {J K L : Type*} [Finite J] [Fintype K] [Finite L]
    {f : J → E} {g : K → E} {h : L → E}
    (m₁ : ∀ j k, f j ⟶ g k) (m₂ : ∀ k l, g k ⟶ h l) (j : J) (l : L) :
    biproduct.ι f j ≫
      ((biproduct.desc fun a ↦ biproduct.lift fun b ↦ m₁ a b) ≫
        (biproduct.desc fun b ↦ biproduct.lift fun c ↦ m₂ b c)) ≫ biproduct.π h l =
      ∑ k : K, m₁ j k ≫ m₂ k l := by
  rw [← assoc, biproduct.ι_desc_assoc]
  have hd : (biproduct.desc fun b ↦ biproduct.lift fun c ↦ m₂ b c) ≫ biproduct.π h l =
      biproduct.desc fun b ↦ m₂ b l :=
    biproduct.hom_ext' _ _ fun b ↦ by
      rw [biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_desc]
  rw [assoc, hd, biproduct.lift_desc]

/-- Explicit right adjoint of any additive `ℂ`-linear functor `G : C ⥤ D` out of a finite
semisimple `ℂ`-linear abelian category with finitely many simple classes and finite-dimensional
Hom spaces. -/
def rightAdjointOfSemisimple (G : C ⥤ D) : D ⥤ C :=
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := Fintype.ofFinite (SimpleClasses C)
  let _ := Classical.decEq (SimpleClasses C)
  let idx (d : D) := Σ a : SimpleClasses C, Fin (Module.finrank ℂ (G.obj a.repr ⟶ d))
  let bas (d : D) (a : SimpleClasses C) :
      Basis (Fin (Module.finrank ℂ (G.obj a.repr ⟶ d))) ℂ (G.obj a.repr ⟶ d) :=
    Module.finBasis ℂ (G.obj a.repr ⟶ d)
  { obj := fun d ↦ ⨁ fun p : idx d ↦ p.1.repr
    map := fun {d d'} f ↦
      biproduct.desc fun (p : idx d) ↦ biproduct.lift fun (q : idx d') ↦
        if h : p.1 = q.1 then
          ((bas d' q.1).repr
            (G.map (eqToHom (congrArg SimpleClasses.repr h.symm)) ≫ bas d p.1 p.2 ≫ f) q.2) •
            eqToHom (congrArg SimpleClasses.repr h)
        else 0
    map_id := fun d ↦ by
      classical
      refine biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ ?_
      rw [assoc, biproduct_ι_desc_lift_π, comp_id, comp_id, biproduct.ι_π]
      rcases p with ⟨a, i⟩
      rcases q with ⟨b, j⟩
      dsimp only
      by_cases h : a = b
      · subst h
        simp only [dite_true, eqToHom_refl, G.map_id, id_comp, Basis.repr_self,
          Finsupp.single_apply]
        by_cases h2 : i = j
        · subst h2
          simp
        · have hpq : (⟨a, i⟩ : idx d) ≠ ⟨a, j⟩ := fun he ↦ h2 (by cases he; rfl)
          simp [hpq, h2]
      · have hpq : (⟨a, i⟩ : idx d) ≠ ⟨b, j⟩ := fun he ↦ h (congrArg Sigma.fst he)
        simp [h, hpq]
    map_comp := fun {d₁ d₂ d₃} f g ↦ by
      classical
      refine biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun r ↦ ?_
      rw [assoc, assoc, biproduct_ι_desc_lift_π, biproduct_ι_desc_lift_comp_π]
      rcases p with ⟨a, i⟩
      rcases r with ⟨c, l⟩
      dsimp only
      by_cases hpr : a = c
      · subst hpr
        simp only [dite_true, eqToHom_refl, G.map_id, id_comp]
        have hsum :
            ∑ q : idx d₂,
              (if h1 : a = q.1 then
                  ((bas d₂ q.1).repr
                    (G.map (eqToHom (congrArg SimpleClasses.repr h1.symm)) ≫ bas d₁ a i ≫ f) q.2) •
                    eqToHom (congrArg SimpleClasses.repr h1)
                else 0) ≫
              (if h2 : q.1 = a then
                  ((bas d₃ a).repr
                    (G.map (eqToHom (congrArg SimpleClasses.repr h2.symm)) ≫
                      bas d₂ q.1 q.2 ≫ g) l) •
                    eqToHom (congrArg SimpleClasses.repr h2)
                else 0) =
            ∑ k : Fin (Module.finrank ℂ (G.obj a.repr ⟶ d₂)),
              (((bas d₂ a).repr (bas d₁ a i ≫ f) k) *
                ((bas d₃ a).repr (bas d₂ a k ≫ g) l)) • 𝟙 a.repr := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [smul_smul, mul_comm]
          · intro b _ hb
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [Ne.symm hb]
          · simp
        rw [hsum, ← Finset.sum_smul]
        congr 1
        have hexp := ((bas d₂ a).sum_repr (bas d₁ a i ≫ f)).symm
        calc
          ((bas d₃ a).repr (bas d₁ a i ≫ f ≫ g) l)
            = ((bas d₃ a).repr ((bas d₁ a i ≫ f) ≫ g) l) := by rw [assoc]
          _ = ((bas d₃ a).repr ((∑ k, (bas d₂ a).repr (bas d₁ a i ≫ f) k •
                bas d₂ a k) ≫ g) l) := by rw [← hexp]
          _ = ∑ k, (bas d₂ a).repr (bas d₁ a i ≫ f) k *
                (bas d₃ a).repr (bas d₂ a k ≫ g) l := by
            simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
              Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      · simp only [hpr, dite_false]
        symm
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases h1 : a = q.1
        · have h2 : q.1 ≠ c := h1 ▸ hpr
          simp [h1, h2]
        · simp [h1] }

/-- Adjunction `G ⊣ rightAdjointOfSemisimple G` for any additive `ℂ`-linear functor `G : C ⥤ D`. -/
def adjunctionOfSemisimple (G : C ⥤ D) [G.Additive] [Functor.Linear ℂ G] :
    G ⊣ rightAdjointOfSemisimple G := by
  classical
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := Fintype.ofFinite (SimpleClasses C)
  let R := rightAdjointOfSemisimple G
  let idx (d : D) := Σ a : SimpleClasses C, Fin (Module.finrank ℂ (G.obj a.repr ⟶ d))
  let bas (d : D) (a : SimpleClasses C) :
      Basis (Fin (Module.finrank ℂ (G.obj a.repr ⟶ d))) ℂ (G.obj a.repr ⟶ d) :=
    Module.finBasis ℂ (G.obj a.repr ⟶ d)
  let cbas (c : C) (a : SimpleClasses C) := Module.finBasis ℂ (a.repr ⟶ c)
  let RObj (d : D) : C := ⨁ fun p : idx d ↦ p.1.repr
  let RMap {d₁ d₂ : D} (f : d₁ ⟶ d₂) : RObj d₁ ⟶ RObj d₂ := R.map f
  have hR_comp {d₁ d₂ : D} (f : d₁ ⟶ d₂) (p : idx d₁) (q : idx d₂) :
      biproduct.ι (fun r : idx d₁ ↦ r.1.repr) p ≫ RMap f ≫
          biproduct.π (fun r : idx d₂ ↦ r.1.repr) q =
        if h : p.1 = q.1 then
          ((bas d₂ q.1).repr
            (G.map (eqToHom (congrArg SimpleClasses.repr h.symm)) ≫ bas d₁ p.1 p.2 ≫ f) q.2) •
            eqToHom (congrArg SimpleClasses.repr h)
        else 0 := by
    change biproduct.ι (fun r : idx d₁ ↦ r.1.repr) p ≫
        (biproduct.desc fun (a : idx d₁) ↦ biproduct.lift fun (b : idx d₂) ↦ _) ≫
        biproduct.π (fun r : idx d₂ ↦ r.1.repr) q = _
    rw [biproduct_ι_desc_lift_π]
    split_ifs <;> rfl
  let εApp (d : D) : G.obj (RObj d) ⟶ d :=
    ∑ p : idx d, G.map (biproduct.π (fun q : idx d ↦ q.1.repr) p) ≫ bas d p.1 p.2
  let ηApp (c : C) : c ⟶ RObj (G.obj c) :=
    biproduct.lift fun p : idx (G.obj c) ↦
      ∑ i, ((bas (G.obj c) p.1).repr (G.map (cbas c p.1 i)) p.2) • (cbas c p.1).homDual i
  have hε (d : D) (p : idx d) :
      G.map (biproduct.ι (fun q : idx d ↦ q.1.repr) p) ≫ εApp d = bas d p.1 p.2 := by
    simp only [εApp, Preadditive.comp_sum, ← G.map_comp_assoc]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rw [biproduct.ι_π_ne _ (Ne.symm hq), G.map_zero, zero_comp]
    · simp
  have hη (c : C) (a : SimpleClasses C) (s : a.repr ⟶ c) (p : idx (G.obj c)) :
      s ≫ ηApp c ≫ biproduct.π (fun q : idx (G.obj c) ↦ q.1.repr) p =
        if h : a = p.1 then
          ((bas (G.obj c) p.1).repr (G.map (eqToHom (congrArg SimpleClasses.repr h.symm) ≫ s))
            p.2) • eqToHom (congrArg SimpleClasses.repr h)
        else 0 := by
    rcases p with ⟨b, j⟩
    dsimp only
    simp only [ηApp, biproduct.lift_π, Preadditive.comp_sum, Linear.comp_smul]
    by_cases h : a = b
    · subst h
      simp only [dite_true, eqToHom_refl, id_comp]
      have hexp := ((cbas c a).sum_repr s).symm
      calc
        ∑ i, ((bas (G.obj c) a).repr (G.map (cbas c a i)) j) • (s ≫ (cbas c a).homDual i)
          = ∑ i, (((bas (G.obj c) a).repr (G.map (cbas c a i)) j) *
              ((cbas c a).repr s i)) • 𝟙 a.repr := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [(cbas c a).comp_homDual, smul_smul]
        _ = (∑ i, ((cbas c a).repr s i) *
              ((bas (G.obj c) a).repr (G.map (cbas c a i)) j)) • 𝟙 a.repr := by
            rw [← Finset.sum_smul]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = ((bas (G.obj c) a).repr (G.map s) j) • 𝟙 a.repr := by
            congr 1
            conv_rhs => rw [hexp]
            simp only [G.map_sum, Functor.map_smul, map_sum, map_smul,
              Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    · simp only [h, dite_false]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have _ := SimpleClasses.homOrthogonal_repr (D := C) h
      rw [Subsingleton.elim (s ≫ (cbas c b).homDual i) 0, smul_zero]
  refine Adjunction.mkOfUnitCounit
    { unit :=
        { app := ηApp
          naturality := fun {c₁ c₂} f ↦ by
            change f ≫ ηApp c₂ = ηApp c₁ ≫ RMap (G.map f)
            refine (𝟭 C).hom_ext_of_simple fun S _ s ↦ ?_
            let e := SimpleClasses.classOfReprIso S
            suffices ∀ (a : SimpleClasses C) (t : a.repr ⟶ c₁),
                t ≫ f ≫ ηApp c₂ = t ≫ ηApp c₁ ≫ RMap (G.map f) by
              simpa [← assoc] using
                congrArg (e.inv ≫ ·) (this (SimpleClasses.classOf S) (e.hom ≫ s))
            intro a t
            refine biproduct.hom_ext _ _ fun p ↦ ?_
            simp only [assoc]
            rw [← assoc t f, hη c₂ a (t ≫ f) p]
            have hR : ηApp c₁ ≫ RMap (G.map f) ≫
                biproduct.π (fun q : idx (G.obj c₂) ↦ q.1.repr) p =
                ∑ q : idx (G.obj c₁),
                  (ηApp c₁ ≫ biproduct.π (fun q' : idx (G.obj c₁) ↦ q'.1.repr) q) ≫
                  (if h : q.1 = p.1 then
                    ((bas (G.obj c₂) p.1).repr
                      (G.map (eqToHom (congrArg SimpleClasses.repr h.symm)) ≫
                        bas (G.obj c₁) q.1 q.2 ≫ G.map f) p.2) •
                      eqToHom (congrArg SimpleClasses.repr h)
                  else 0) := by
              rw [← Category.id_comp (RMap (G.map f)),
                ← biproduct.total (f := fun q : idx (G.obj c₁) ↦ q.1.repr)]
              simp only [Preadditive.sum_comp, Preadditive.comp_sum, assoc]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              congr 2
              exact hR_comp (G.map f) q p
            rw [hR, Preadditive.comp_sum]
            simp only [← assoc, hη c₁ a t]
            rcases p with ⟨b, j⟩
            dsimp only
            by_cases hap : a = b
            · subst hap
              simp only [dite_true, eqToHom_refl, id_comp]
              rw [Fintype.sum_sigma, Finset.sum_eq_single a]
              · simp only [dite_true, eqToHom_refl, G.map_id, id_comp, Linear.smul_comp,
                  Linear.comp_smul, smul_smul, ← Finset.sum_smul]
                congr 1
                have hexp := ((bas (G.obj c₁) a).sum_repr (G.map t)).symm
                conv_lhs => rw [G.map_comp, hexp]
                simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
                  Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
                exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
              · intro c _ hc
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                simp [Ne.symm hc]
              · simp
            · simp only [hap, dite_false]
              symm
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              by_cases h1 : a = q.1
              · have h2 : q.1 ≠ b := h1 ▸ hap
                simp [h1, h2]
              · simp [h1] }
      counit :=
        { app := εApp
          naturality := fun {d₁ d₂} f ↦ by
            change G.map (RMap f) ≫ εApp d₂ = εApp d₁ ≫ f
            have hid : 𝟙 (RObj d₁) = ∑ p : idx d₁,
                biproduct.π (fun q : idx d₁ ↦ q.1.repr) p ≫
                  biproduct.ι (fun q : idx d₁ ↦ q.1.repr) p :=
              (biproduct.total (f := fun q : idx d₁ ↦ q.1.repr)).symm
            rw [← id_comp (G.map (RMap f) ≫ εApp d₂), ← id_comp (εApp d₁ ≫ f), ← G.map_id, hid,
              G.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [G.map_comp, assoc]
            congr 1
            rw [reassoc_of% (hε d₁ p), ← G.map_comp_assoc]
            have hcol : biproduct.ι (fun q : idx d₁ ↦ q.1.repr) p ≫ RMap f =
                ∑ k : Fin (Module.finrank ℂ (G.obj p.1.repr ⟶ d₂)),
                  ((bas d₂ p.1).repr (bas d₁ p.1 p.2 ≫ f) k) •
                    biproduct.ι (fun q : idx d₂ ↦ q.1.repr) ⟨p.1, k⟩ := by
              refine biproduct.hom_ext _ _ fun q ↦ ?_
              rw [assoc, hR_comp f p q, Preadditive.sum_comp]
              simp only [Linear.smul_comp]
              rcases p with ⟨a, i⟩
              rcases q with ⟨b, j⟩
              dsimp only
              by_cases h : a = b
              · subst h
                simp only [dite_true, eqToHom_refl, G.map_id, id_comp]
                rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hk
                  rw [biproduct.ι_π_ne _ (fun he ↦ hk (by cases he; rfl)), smul_zero]
                · simp
              · simp only [h, dite_false]
                symm
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                rw [biproduct.ι_π_ne _ (fun he ↦ h (congrArg Sigma.fst he)), smul_zero]
            rw [hcol, G.map_sum, Preadditive.sum_comp]
            simp only [Functor.map_smul, Linear.smul_comp, hε d₂]
            exact ((bas d₂ p.1).sum_repr (bas d₁ p.1 p.2 ≫ f)) }
      left_triangle := by
        ext c
        dsimp
        change G.map (ηApp c) ≫ 𝟙 (G.obj (RObj (G.obj c))) ≫ εApp (G.obj c) = 𝟙 (G.obj c)
        rw [id_comp]
        refine G.hom_ext_of_simple fun S _ s ↦ ?_
        let e := SimpleClasses.classOfReprIso S
        suffices ∀ (a : SimpleClasses C) (t : a.repr ⟶ c),
            G.map t ≫ G.map (ηApp c) ≫ εApp (G.obj c) = G.map t by
          have h1 := congrArg (G.map e.inv ≫ ·) (this (SimpleClasses.classOf S) (e.hom ≫ s))
          rw [← G.map_comp_assoc, e.inv_hom_id_assoc, ← G.map_comp, e.inv_hom_id_assoc] at h1
          simpa [comp_id] using h1
        intro a t
        rw [← G.map_comp_assoc, ← Category.comp_id (t ≫ ηApp c),
          ← biproduct.total (f := fun q : idx (G.obj c) ↦ q.1.repr)]
        simp only [Preadditive.comp_sum, G.map_sum, Preadditive.sum_comp]
        have hterm (p : idx (G.obj c)) :
            G.map ((t ≫ ηApp c) ≫ biproduct.π (fun q : idx (G.obj c) ↦ q.1.repr) p ≫
              biproduct.ι (fun q : idx (G.obj c) ↦ q.1.repr) p) ≫ εApp (G.obj c) =
            G.map (if h : a = p.1 then
              ((bas (G.obj c) p.1).repr (G.map (eqToHom (congrArg SimpleClasses.repr h.symm) ≫ t))
                p.2) • eqToHom (congrArg SimpleClasses.repr h) else 0) ≫
              bas (G.obj c) p.1 p.2 := by
          rw [← assoc (t ≫ ηApp c), G.map_comp, assoc, hε (G.obj c) p, assoc t, hη c a t p]
        simp_rw [hterm]
        rw [Fintype.sum_sigma, Finset.sum_eq_single a]
        · simp only [dite_true, eqToHom_refl, id_comp, Functor.map_smul, G.map_id,
            Linear.smul_comp]
          exact (bas (G.obj c) a).sum_repr (G.map t)
        · intro b _ hb
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [Ne.symm hb]
        · simp
      right_triangle := by
        ext d
        dsimp
        change ηApp (RObj d) ≫ 𝟙 (RObj (G.obj (RObj d))) ≫ RMap (εApp d) = 𝟙 (RObj d)
        rw [id_comp]
        refine biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ ?_
        have hrhs : (biproduct.ι (fun r : idx d ↦ r.1.repr) p ≫ 𝟙 (RObj d)) ≫
            biproduct.π (fun r : idx d ↦ r.1.repr) q =
            biproduct.ι (fun r : idx d ↦ r.1.repr) p ≫
            biproduct.π (fun r : idx d ↦ r.1.repr) q := by
          dsimp only [RObj]
          rw [comp_id]
        rw [hrhs]
        simp only [assoc]
        have hR : ηApp (RObj d) ≫ RMap (εApp d) ≫
            biproduct.π (fun r : idx d ↦ r.1.repr) q =
            ∑ r : idx (G.obj (RObj d)),
              (ηApp (RObj d) ≫ biproduct.π (fun r' : idx (G.obj (RObj d)) ↦ r'.1.repr) r) ≫
              (if h : r.1 = q.1 then
                ((bas d q.1).repr
                  (G.map (eqToHom (congrArg SimpleClasses.repr h.symm)) ≫
                    bas (G.obj (RObj d)) r.1 r.2 ≫ εApp d) q.2) •
                  eqToHom (congrArg SimpleClasses.repr h)
              else 0) := by
          rw [← Category.id_comp (RMap (εApp d)),
            ← biproduct.total (f := fun r : idx (G.obj (RObj d)) ↦ r.1.repr)]
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, assoc]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 2
          exact hR_comp (εApp d) r q
        rw [hR, Preadditive.comp_sum]
        simp only [← assoc, hη (RObj d) p.1 (biproduct.ι (fun r : idx d ↦ r.1.repr) p)]
        rcases p with ⟨a, i⟩
        rcases q with ⟨b, j⟩
        dsimp only
        by_cases hpq : a = b
        · subst hpq
          rw [Fintype.sum_sigma, Finset.sum_eq_single a]
          · simp only [dite_true, eqToHom_refl, G.map_id, id_comp, Linear.smul_comp,
              Linear.comp_smul, smul_smul, ← Finset.sum_smul]
            have hval :
                ∑ k : Fin (Module.finrank ℂ (G.obj a.repr ⟶ G.obj (RObj d))),
                  ((bas d a).repr (bas (G.obj (RObj d)) a k ≫ εApp d) j) *
                  ((bas (G.obj (RObj d)) a).repr
                    (G.map (biproduct.ι (fun r : idx d ↦ r.1.repr) ⟨a, i⟩)) k) =
                if i = j then 1 else 0 := by
              have hexp := ((bas (G.obj (RObj d)) a).sum_repr
                (G.map (biproduct.ι (fun r : idx d ↦ r.1.repr) ⟨a, i⟩))).symm
              calc
                _ = ∑ k, ((bas (G.obj (RObj d)) a).repr
                      (G.map (biproduct.ι (fun r : idx d ↦ r.1.repr) ⟨a, i⟩)) k) *
                      ((bas d a).repr (bas (G.obj (RObj d)) a k ≫ εApp d) j) :=
                  Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
                _ = (bas d a).repr
                      ((∑ k, (bas (G.obj (RObj d)) a).repr
                        (G.map (biproduct.ι (fun r : idx d ↦ r.1.repr) ⟨a, i⟩)) k •
                        bas (G.obj (RObj d)) a k) ≫ εApp d) j := by
                  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
                    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
                _ = (bas d a).repr
                      (G.map (biproduct.ι (fun r : idx d ↦ r.1.repr) ⟨a, i⟩) ≫ εApp d) j := by
                  rw [← hexp]
                _ = (bas d a).repr (bas d a i) j := by rw [hε d ⟨a, i⟩]
                _ = if i = j then 1 else 0 := by simp [Basis.repr_self, Finsupp.single_apply]
            rw [hval]
            by_cases h2 : i = j
            · subst h2
              simp
            · have hne : (⟨a, i⟩ : idx d) ≠ ⟨a, j⟩ := fun he ↦ h2 (by cases he; rfl)
              rw [biproduct.ι_π_ne _ hne]
              simp [h2]
          · intro c _ hc
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [Ne.symm hc]
          · simp
        · have hne : (⟨a, i⟩ : idx d) ≠ ⟨b, j⟩ := fun he ↦ hpq (congrArg Sigma.fst he)
          rw [biproduct.ι_π_ne _ hne]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases h1 : a = r.1
          · have h2 : r.1 ≠ b := h1 ▸ hpq
            simp [h1, h2]
          · simp [h1] }

end GeneralSemisimple

section LeftLinearAdjoint

variable {B M₁ M₂ : Type*} [Category* B] [Abelian B] [Linear ℂ B]
  [MonoidalCategory B] [RightRigidCategory B]
  [Category* M₁] [Abelian M₁] [Linear ℂ M₁] [IsFiniteSemisimpleCategory M₁]
  [Finite (SimpleClasses M₁)] [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]
  [Category* M₂] [Abelian M₂] [Linear ℂ M₂] [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)]
  [MonoidalLeftAction B M₂]

/-- Strong left `B`-linear right adjoint of a `LeftLinearFunctor B M₁ M₂`. -/
@[expose]
def leftLinearRightAdjoint (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    LeftLinearFunctor B M₂ M₁ :=
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let adj := adjunctionOfSemisimple F.toFunctor
  let _ := adj.rightAdjointLaxLeftLinear B
  let _ := leftLinearOfLaxLeftLinear (B := B) (rightAdjointOfSemisimple F.toFunctor)
  { toFunctor := rightAdjointOfSemisimple F.toFunctor }

/-- Underlying functor adjunction `F.toFunctor ⊣ (leftLinearRightAdjoint hb₁ hb₂ F).toFunctor`. -/
def leftLinearRightAdjointAdj (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    F.toFunctor ⊣ (leftLinearRightAdjoint hb₁ hb₂ F).toFunctor :=
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  adjunctionOfSemisimple F.toFunctor

/-- Left `B`-linear unit `id B M₁ ⟶ F.comp F^R` of the module functor adjunction. -/
def leftLinearRightAdjointUnit (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    LeftLinearFunctor.id B M₁ ⟶ F.comp (leftLinearRightAdjoint hb₁ hb₂ F) :=
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let adj := adjunctionOfSemisimple F.toFunctor
  { hom := adj.unit
    isLeftLinear := adj.isLeftLinear_unit B }

/-- Left `B`-linear counit `F^R.comp F ⟶ id B M₂` of the module functor adjunction. -/
def leftLinearRightAdjointCounit (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    (leftLinearRightAdjoint hb₁ hb₂ F).comp F ⟶ LeftLinearFunctor.id B M₂ :=
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let adj := adjunctionOfSemisimple F.toFunctor
  { hom := adj.counit
    isLeftLinear := adj.isLeftLinear_counit B }

@[simp]
lemma leftLinearRightAdjointUnit_hom (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    (leftLinearRightAdjointUnit hb₁ hb₂ F).hom =
      (leftLinearRightAdjointAdj hb₁ hb₂ F).unit := by rfl

@[simp]
lemma leftLinearRightAdjointCounit_hom (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    (leftLinearRightAdjointCounit hb₁ hb₂ F).hom =
      (leftLinearRightAdjointAdj hb₁ hb₂ F).counit := by rfl

end LeftLinearAdjoint

/-- Action on a fixed object `n₀ : M₂`, `X ↦ X ⊙ₗ n₀`, bundled as a strong left `B`-module functor
`B ⥤ M₂`. -/
@[expose]
def actionRightLeftLinear {B M₂ : Type*} [Category* B] [MonoidalCategory B] [Category* M₂]
    [MonoidalLeftAction B M₂] (n₀ : M₂) : LeftLinearFunctor B B M₂ where
  toFunctor := actionRight B n₀
  leftLinear :=
    { μₗ := fun W X ↦ (αₗ W X n₀).inv
      δₗ := fun W X ↦ (αₗ W X n₀).hom
      μₗ_naturality_left := fun f X ↦ by
        dsimp [actionRight, curriedAction]
        rw [whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
      μₗ_naturality_right := fun W {_ _} g ↦ by
        dsimp [actionRight, curriedAction]
        rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
      μₗ_associativity := fun W₁ W₂ X ↦ by
        dsimp [actionRight, curriedAction]
        rw [← cancel_mono (αₗ W₁ (W₂ ⊗ X) n₀).hom, ← cancel_mono (W₁ ⊴ₗ (αₗ W₂ X n₀).hom)]
        simp [associator_actionHom]
      μₗ_unitality := fun X ↦ by
        dsimp [actionRight, curriedAction]
        rw [leftUnitor_actionHom, Iso.inv_hom_id_assoc]
      δₗ_naturality_left := fun f X ↦ by
        dsimp [actionRight, curriedAction]
        rw [whiskerRight_actionHomLeft, assoc, assoc, Iso.inv_hom_id, comp_id]
      δₗ_naturality_right := fun W {_ _} g ↦ by
        dsimp [actionRight, curriedAction]
        rw [whiskerLeft_actionHomLeft, assoc, assoc, Iso.inv_hom_id, comp_id]
      δₗ_associativity := fun W₁ W₂ X ↦ by
        dsimp [actionRight, curriedAction]
        rw [associator_actionHom]
      δₗ_unitality_inv := fun X ↦ by
        dsimp [actionRight, curriedAction]
        rw [leftUnitor_inv_actionHom, assoc, Iso.inv_hom_id, comp_id]
      μₗ_comp_δₗ := fun _ _ ↦ Iso.inv_hom_id _
      δₗ_comp_μₗ := fun _ _ ↦ Iso.hom_inv_id _ }

@[simp]
lemma actionRightLeftLinear_obj {B M₂ : Type*} [Category* B] [MonoidalCategory B] [Category* M₂]
    [MonoidalLeftAction B M₂] (n₀ : M₂) (X : B) :
    (actionRightLeftLinear (B := B) n₀).toFunctor.obj X = X ⊙ₗ n₀ := rfl

@[simp]
lemma actionRightLeftLinear_map {B M₂ : Type*} [Category* B] [MonoidalCategory B] [Category* M₂]
    [MonoidalLeftAction B M₂] (n₀ : M₂) {X Y : B} (f : X ⟶ Y) :
    (actionRightLeftLinear (B := B) n₀).toFunctor.map f = (f ⊵ₗ n₀) := rfl

end RightAdjoint

end CategoryTheory
