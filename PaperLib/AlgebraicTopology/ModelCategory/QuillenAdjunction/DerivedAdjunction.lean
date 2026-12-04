module

public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant

/-!
# Quillen's Total Derived Adjunction Theorem

This module constructs pointwise total left and right derived functors (`totalLeftDerived`,
`totalRightDerived`), proves their absoluteness via the Kahn–Maltsiniotis cofibrant and fibrant
derivability structures on closed model categories, and establishes Quillen's canonical total
derived adjunction `𝐋F ⊣ 𝐑G` (`derivedAdjunction`) together with universal uniqueness of its
derived unit and counit across arbitrary localizations.

## Main declarations

- `CategoryTheory.Adjunction.totalLeftDerived`, `CategoryTheory.Adjunction.totalLeftDerivedCounit`,
  `CategoryTheory.Adjunction.totalRightDerived`, `CategoryTheory.Adjunction.totalRightDerivedUnit`,
  `CategoryTheory.Adjunction.derivedAdjunction`,
  `CategoryTheory.Adjunction.derivedAdjunction_unit_app_comp`,
  `CategoryTheory.Adjunction.derivedAdjunction_counit_app_comp`,
  `CategoryTheory.Adjunction.derivedAdjunction_unit_unique`,
  `CategoryTheory.Adjunction.derivedAdjunction_counit_unique`.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

open CategoryTheory Category MorphismProperty HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]

/-- If `F : C ⥤ D` is left Quillen and `L₂ : D ⥤ H₂` is a localization for `weakEquivalences D`,
then `CofibrantObject.localizerMorphism C` derives `F ⋙ L₂`. -/
theorem IsLeftQuillen.derives_cofibrant_comp {H₂ : Type u₄} [Category.{v₄} H₂]
    (F : C ⥤ D) [F.IsLeftQuillen] (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)] :
    (CofibrantObject.localizerMorphism C).Derives (F ⋙ L₂) := fun _ _ f hf ↦ by
  have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).mpr hf
  exact Localization.inverts L₂ (weakEquivalences D) (F.map f.hom)
    (IsLeftQuillen.map_weakEquivalence_of_isCofibrant F f.hom).mem

/-- Every left Quillen `F : C ⥤ D` composed with a localization `L₂ : D ⥤ H₂` admits a pointwise
total left derived functor with respect to `weakEquivalences C`. -/
theorem IsLeftQuillen.hasPointwiseLeftDerivedFunctor_comp {H₂ : Type u₄} [Category.{v₄} H₂]
    (F : C ⥤ D) [F.IsLeftQuillen] (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)] :
    (F ⋙ L₂).HasPointwiseLeftDerivedFunctor (weakEquivalences C) :=
  (IsLeftQuillen.derives_cofibrant_comp F L₂).hasPointwiseLeftDerivedFunctor

/-- If `G : D ⥤ C` is right Quillen and `L₁ : C ⥤ H₁` is a localization for `weakEquivalences C`,
then `FibrantObject.localizerMorphism D` derives `G ⋙ L₁`. -/
theorem IsRightQuillen.derives_fibrant_comp {H₁ : Type u₃} [Category.{v₃} H₁]
    (G : D ⥤ C) [G.IsRightQuillen] (L₁ : C ⥤ H₁) [L₁.IsLocalization (weakEquivalences C)] :
    (FibrantObject.localizerMorphism D).Derives (G ⋙ L₁) := fun _ _ g hg ↦ by
  have : WeakEquivalence g.hom := (weakEquivalence_iff g.hom).mpr hg
  exact Localization.inverts L₁ (weakEquivalences C) (G.map g.hom)
    (IsRightQuillen.map_weakEquivalence_of_isFibrant G g.hom).mem

/-- Every right Quillen `G : D ⥤ C` composed with a localization `L₁ : C ⥤ H₁` admits a pointwise
total right derived functor with respect to `weakEquivalences D`. -/
theorem IsRightQuillen.hasPointwiseRightDerivedFunctor_comp {H₁ : Type u₃} [Category.{v₃} H₁]
    (G : D ⥤ C) [G.IsRightQuillen] (L₁ : C ⥤ H₁) [L₁.IsLocalization (weakEquivalences C)] :
    (G ⋙ L₁).HasPointwiseRightDerivedFunctor (weakEquivalences D) :=
  (IsRightQuillen.derives_fibrant_comp G L₁).hasPointwiseRightDerivedFunctor

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

section TotalDerivedAdjunction

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
variable {H₁ : Type u₃} [Category.{v₃} H₁] {H₂ : Type u₄} [Category.{v₄} H₂]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- `CofibrantObject.localizerMorphism C` derives `F ⋙ L₂` for any Quillen adjunction `adj`. -/
theorem derives_left_comp (adj : F ⊣ G) [adj.IsQuillen]
    (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)] :
    (CofibrantObject.localizerMorphism C).Derives (F ⋙ L₂) := by
  have := adj.isLeftQuillen; exact Functor.IsLeftQuillen.derives_cofibrant_comp F L₂

/-- `FibrantObject.localizerMorphism D` derives `G ⋙ L₁` for any Quillen adjunction `adj`. -/
theorem derives_right_comp (adj : F ⊣ G) [adj.IsQuillen]
    (L₁ : C ⥤ H₁) [L₁.IsLocalization (weakEquivalences C)] :
    (FibrantObject.localizerMorphism D).Derives (G ⋙ L₁) := by
  have := adj.isRightQuillen; exact Functor.IsRightQuillen.derives_fibrant_comp G L₁

/-- `F ⋙ L₂` admits a pointwise total left derived functor with respect to `weakEquivalences C`. -/
theorem hasPointwiseLeftDerivedFunctor_left_comp (adj : F ⊣ G) [adj.IsQuillen]
    (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)] :
    (F ⋙ L₂).HasPointwiseLeftDerivedFunctor (weakEquivalences C) :=
  (adj.derives_left_comp L₂).hasPointwiseLeftDerivedFunctor

/-- `G ⋙ L₁` admits a pointwise total right derived functor with respect to `weakEquivalences D`. -/
theorem hasPointwiseRightDerivedFunctor_right_comp (adj : F ⊣ G) [adj.IsQuillen]
    (L₁ : C ⥤ H₁) [L₁.IsLocalization (weakEquivalences C)] :
    (G ⋙ L₁).HasPointwiseRightDerivedFunctor (weakEquivalences D) :=
  (adj.derives_right_comp L₁).hasPointwiseRightDerivedFunctor

section WithLocalizations

variable (adj : F ⊣ G) [adj.IsQuillen]
variable (L₁ : C ⥤ H₁) [L₁.IsLocalization (weakEquivalences C)]
variable (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)]

/-- The total left derived functor `𝐋F : H₁ ⥤ H₂` of a Quillen adjunction `adj : F ⊣ G`. -/
noncomputable def totalLeftDerived : H₁ ⥤ H₂ :=
  have := adj.hasPointwiseLeftDerivedFunctor_left_comp L₂
  (F ⋙ L₂).totalLeftDerived L₁ (weakEquivalences C)

/-- Definitional unfolding of `adj.totalLeftDerived L₁ L₂`. -/
lemma totalLeftDerived_def :
    adj.totalLeftDerived L₁ L₂ =
      (have := adj.hasPointwiseLeftDerivedFunctor_left_comp L₂
       (F ⋙ L₂).totalLeftDerived L₁ (weakEquivalences C)) := rfl

/-- The universal counit `α : L₁ ⋙ adj.totalLeftDerived L₁ L₂ ⟶ F ⋙ L₂` of `totalLeftDerived`. -/
noncomputable def totalLeftDerivedCounit : L₁ ⋙ adj.totalLeftDerived L₁ L₂ ⟶ F ⋙ L₂ :=
  have := adj.hasPointwiseLeftDerivedFunctor_left_comp L₂
  (F ⋙ L₂).totalLeftDerivedCounit L₁ (weakEquivalences C)

/-- Definitional unfolding of `adj.totalLeftDerivedCounit L₁ L₂`. -/
lemma totalLeftDerivedCounit_def :
    adj.totalLeftDerivedCounit L₁ L₂ =
      (have := adj.hasPointwiseLeftDerivedFunctor_left_comp L₂
       (F ⋙ L₂).totalLeftDerivedCounit L₁ (weakEquivalences C)) := rfl

/-- `adj.totalLeftDerived L₁ L₂` is a left derived functor of `F ⋙ L₂`. -/
instance instIsLeftDerivedFunctorTotalLeftDerived :
    (adj.totalLeftDerived L₁ L₂).IsLeftDerivedFunctor
      (adj.totalLeftDerivedCounit L₁ L₂) (weakEquivalences C) := by
  have := adj.hasPointwiseLeftDerivedFunctor_left_comp L₂
  dsimp only [totalLeftDerived, totalLeftDerivedCounit]; infer_instance

/-- For cofibrant `X : C`, `(adj.totalLeftDerivedCounit L₁ L₂).app X` is an isomorphism in `H₂`. -/
instance instIsIsoTotalLeftDerivedCounitApp (X : C) [IsCofibrant X] :
    IsIso ((adj.totalLeftDerivedCounit L₁ L₂).app X) :=
  (adj.derives_left_comp L₂).isIso' (adj.totalLeftDerivedCounit L₁ L₂) (CofibrantObject.mk X)

/-- **Absoluteness of the total left derived functor**: `adj.totalLeftDerived L₁ L₂` remains a left
derived functor after postcomposition with any functor `K : H₂ ⥤ E`. -/
instance instIsLeftDerivedFunctorTotalLeftDerivedComp {E : Type u₅} [Category.{v₅} E]
    (K : H₂ ⥤ E) :
    (adj.totalLeftDerived L₁ L₂ ⋙ K).IsLeftDerivedFunctor
      ((L₁.associator (adj.totalLeftDerived L₁ L₂) K).inv ≫
        Functor.whiskerRight (adj.totalLeftDerivedCounit L₁ L₂) K)
      (weakEquivalences C) := by
  have hDer : (CofibrantObject.localizerMorphism C).Derives ((F ⋙ L₂) ⋙ K) := fun _ _ f hf ↦ by
    have : IsIso ((F ⋙ L₂).map ((CofibrantObject.localizerMorphism C).functor.map f)) :=
      adj.derives_left_comp L₂ f hf
    change IsIso (K.map ((F ⋙ L₂).map ((CofibrantObject.localizerMorphism C).functor.map f)))
    infer_instance
  refine hDer.isLeftDerivedFunctor_of_isIso _ fun _ ↦ ?_; dsimp; rw [id_comp]; infer_instance

/-- The total right derived functor `𝐑G : H₂ ⥤ H₁` of a Quillen adjunction `adj : F ⊣ G`. -/
noncomputable def totalRightDerived : H₂ ⥤ H₁ :=
  have := adj.hasPointwiseRightDerivedFunctor_right_comp L₁
  (G ⋙ L₁).totalRightDerived L₂ (weakEquivalences D)

/-- Definitional unfolding of `adj.totalRightDerived L₁ L₂`. -/
lemma totalRightDerived_def :
    adj.totalRightDerived L₁ L₂ =
      (have := adj.hasPointwiseRightDerivedFunctor_right_comp L₁
       (G ⋙ L₁).totalRightDerived L₂ (weakEquivalences D)) := rfl

/-- The universal unit `β : G ⋙ L₁ ⟶ L₂ ⋙ adj.totalRightDerived L₁ L₂` of `totalRightDerived`. -/
noncomputable def totalRightDerivedUnit : G ⋙ L₁ ⟶ L₂ ⋙ adj.totalRightDerived L₁ L₂ :=
  have := adj.hasPointwiseRightDerivedFunctor_right_comp L₁
  (G ⋙ L₁).totalRightDerivedUnit L₂ (weakEquivalences D)

/-- Definitional unfolding of `adj.totalRightDerivedUnit L₁ L₂`. -/
lemma totalRightDerivedUnit_def :
    adj.totalRightDerivedUnit L₁ L₂ =
      (have := adj.hasPointwiseRightDerivedFunctor_right_comp L₁
       (G ⋙ L₁).totalRightDerivedUnit L₂ (weakEquivalences D)) := rfl

/-- `adj.totalRightDerived L₁ L₂` is a right derived functor of `G ⋙ L₁`. -/
instance instIsRightDerivedFunctorTotalRightDerived :
    (adj.totalRightDerived L₁ L₂).IsRightDerivedFunctor
      (adj.totalRightDerivedUnit L₁ L₂) (weakEquivalences D) := by
  have := adj.hasPointwiseRightDerivedFunctor_right_comp L₁
  dsimp only [totalRightDerived, totalRightDerivedUnit]; infer_instance

/-- For fibrant `Y : D`, `(adj.totalRightDerivedUnit L₁ L₂).app Y` is an isomorphism in `H₁`. -/
instance instIsIsoTotalRightDerivedUnitApp (Y : D) [IsFibrant Y] :
    IsIso ((adj.totalRightDerivedUnit L₁ L₂).app Y) :=
  (adj.derives_right_comp L₁).isIso_of_isRightDerivedFunctor
    (adj.totalRightDerivedUnit L₁ L₂) (FibrantObject.mk Y)

/-- **Absoluteness of the total right derived functor**: `adj.totalRightDerived L₁ L₂` remains a
right derived functor after postcomposition with any functor `K : H₁ ⥤ E`. -/
instance instIsRightDerivedFunctorTotalRightDerivedComp {E : Type u₅} [Category.{v₅} E]
    (K : H₁ ⥤ E) :
    (adj.totalRightDerived L₁ L₂ ⋙ K).IsRightDerivedFunctor
      (Functor.whiskerRight (adj.totalRightDerivedUnit L₁ L₂) K ≫
        (L₂.associator (adj.totalRightDerived L₁ L₂) K).hom)
      (weakEquivalences D) := by
  have hDer : (FibrantObject.localizerMorphism D).Derives ((G ⋙ L₁) ⋙ K) := fun _ _ g hg ↦ by
    have : IsIso ((G ⋙ L₁).map ((FibrantObject.localizerMorphism D).functor.map g)) :=
      adj.derives_right_comp L₁ g hg
    change IsIso (K.map ((G ⋙ L₁).map ((FibrantObject.localizerMorphism D).functor.map g)))
    infer_instance
  refine hDer.isRightDerivedFunctor_of_isIso _ fun _ ↦ ?_; dsimp; rw [comp_id]; infer_instance

/-- **Quillen's total derived adjunction**: any Quillen adjunction `adj : F ⊣ G` between model
categories `C` and `D` descends across localizations `L₁ : C ⥤ H₁` and `L₂ : D ⥤ H₂` to a canonical
adjunction `adj.totalLeftDerived L₁ L₂ ⊣ adj.totalRightDerived L₁ L₂`. -/
noncomputable def derivedAdjunction :
    adj.totalLeftDerived L₁ L₂ ⊣ adj.totalRightDerived L₁ L₂ :=
  adj.derived (weakEquivalences C) (weakEquivalences D)
    (adj.totalLeftDerivedCounit L₁ L₂) (adj.totalRightDerivedUnit L₁ L₂)

/-- Definitional unfolding of `adj.derivedAdjunction L₁ L₂`. -/
lemma derivedAdjunction_def :
    adj.derivedAdjunction L₁ L₂ =
      adj.derived (weakEquivalences C) (weakEquivalences D)
        (adj.totalLeftDerivedCounit L₁ L₂) (adj.totalRightDerivedUnit L₁ L₂) := rfl

/-- Defining compatibility equation of the derived unit `(adj.derivedAdjunction L₁ L₂).unit`. -/
@[reassoc (attr := simp)]
theorem derivedAdjunction_unit_app_comp (X : C) :
    (adj.derivedAdjunction L₁ L₂).unit.app (L₁.obj X) ≫
        (adj.totalRightDerived L₁ L₂).map ((adj.totalLeftDerivedCounit L₁ L₂).app X) =
      L₁.map (adj.unit.app X) ≫ (adj.totalRightDerivedUnit L₁ L₂).app (F.obj X) :=
  adj.derivedη_fac_app (weakEquivalences C)
    (adj.totalLeftDerivedCounit L₁ L₂) (adj.totalRightDerivedUnit L₁ L₂) X

/-- Defining compatibility equation of the derived counit `(adj.derivedAdjunction L₁ L₂).counit`. -/
@[reassoc (attr := simp)]
theorem derivedAdjunction_counit_app_comp (Y : D) :
    (adj.totalLeftDerived L₁ L₂).map ((adj.totalRightDerivedUnit L₁ L₂).app Y) ≫
        (adj.derivedAdjunction L₁ L₂).counit.app (L₂.obj Y) =
      (adj.totalLeftDerivedCounit L₁ L₂).app (G.obj Y) ≫ L₂.map (adj.counit.app Y) :=
  adj.derivedε_fac_app (weakEquivalences D)
    (adj.totalLeftDerivedCounit L₁ L₂) (adj.totalRightDerivedUnit L₁ L₂) Y

/-- Universal uniqueness of the unit of `adj.derivedAdjunction L₁ L₂`. -/
theorem derivedAdjunction_unit_unique
    (η' : 𝟭 H₁ ⟶ adj.totalLeftDerived L₁ L₂ ⋙ adj.totalRightDerived L₁ L₂)
    (hη' : ∀ X : C,
      η'.app (L₁.obj X) ≫
          (adj.totalRightDerived L₁ L₂).map ((adj.totalLeftDerivedCounit L₁ L₂).app X) =
        L₁.map (adj.unit.app X) ≫ (adj.totalRightDerivedUnit L₁ L₂).app (F.obj X)) :
    η' = (adj.derivedAdjunction L₁ L₂).unit := by
  refine (adj.totalLeftDerived L₁ L₂ ⋙ adj.totalRightDerived L₁ L₂).leftDerived_ext
    ((L₁.associator _ _).inv ≫
      Functor.whiskerRight (adj.totalLeftDerivedCounit L₁ L₂) (adj.totalRightDerived L₁ L₂))
    (weakEquivalences C) (𝟭 H₁) η' (adj.derivedAdjunction L₁ L₂).unit ?_
  ext X; dsimp; simp only [id_comp, hη' X, adj.derivedAdjunction_unit_app_comp L₁ L₂ X]

/-- Universal uniqueness of the counit of `adj.derivedAdjunction L₁ L₂`. -/
theorem derivedAdjunction_counit_unique
    (ε' : adj.totalRightDerived L₁ L₂ ⋙ adj.totalLeftDerived L₁ L₂ ⟶ 𝟭 H₂)
    (hε' : ∀ Y : D,
      (adj.totalLeftDerived L₁ L₂).map ((adj.totalRightDerivedUnit L₁ L₂).app Y) ≫
          ε'.app (L₂.obj Y) =
        (adj.totalLeftDerivedCounit L₁ L₂).app (G.obj Y) ≫ L₂.map (adj.counit.app Y)) :
    ε' = (adj.derivedAdjunction L₁ L₂).counit := by
  refine (adj.totalRightDerived L₁ L₂ ⋙ adj.totalLeftDerived L₁ L₂).rightDerived_ext
    (Functor.whiskerRight (adj.totalRightDerivedUnit L₁ L₂) (adj.totalLeftDerived L₁ L₂) ≫
      (L₂.associator _ _).hom)
    (weakEquivalences D) (𝟭 H₂) ε' (adj.derivedAdjunction L₁ L₂).counit ?_
  ext Y; dsimp; simp only [comp_id, hε' Y, adj.derivedAdjunction_counit_app_comp L₁ L₂ Y]

end WithLocalizations

end TotalDerivedAdjunction

end CategoryTheory.Adjunction
