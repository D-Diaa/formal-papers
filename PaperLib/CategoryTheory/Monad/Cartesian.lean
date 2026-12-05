module

public import PaperLib.CategoryTheory.RegularCategory.Coslice

import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Cartesian Monads, Essentially Nullary and Nullary Monads, and Regularity of Algebras

This module develops cartesian, essentially nullary, and nullary monads, Carboni--Janelidze's
characterization of nullary monads via coslice categories, Janelidze's unique algebra lifting to
reflexive relations, and Vitale's regularity theorem for Eilenberg--Moore algebras:

1. **Cartesian natural transformations and monads** (`IsCartesianNatTrans`, `IsCartesianMonad`):
   pullback preservation together with cartesian `T.η` and `T.μ`, invariance under monad
   isomorphism, and verification for `Monad.id C`.
2. **Comparison morphisms, essentially nullary, and nullary monads** (`Monad.coprodComparison`,
   `Monad.IsEssentiallyNullary`, `Monad.IsNullary`): over a category with an initial object and
   binary coproducts, naturality, transfer along monad isomorphism,
   `IsNullary.isEssentiallyNullary`, and verification for `Monad.id C`.
3. **Carboni--Janelidze theorem** (`Monad.algebraToUnderInit`,
   `Monad.isNullary_iff_isEquivalence_algebraToUnderInit`,
   `Monad.isNullary_iff_exists_under_equiv_over_forget`): `T` is nullary iff
   `T.algebraToUnderInit : T.Algebra ⥤ Under (T.obj (⊥_ C))` is an equivalence, iff `T.Algebra` is
   equivalent over `T.forget` to some coslice category `Under X₀`.
4. **Unique algebra lifting to reflexive relations**
   (`Monad.IsEssentiallyNullary.liftReflexiveRelation`,
   `existsUnique_algebra_of_reflexiveRelation`, `existsUnique_algebra_of_mono_prodLift`).
5. **Vitale's regularity theorem and protomodularity reflection** (`Monad.isRegularEpi_algebra_iff`,
   `Monad.regularAlgebraOfPreservesRegularEpi`, `Regular.of_equivalence`,
   `regularOfMonadicRightAdjoint`, `isBournProtomodular_of_monadicRightAdjoint`).
6. **Non-vacuity and separating witnesses on `Type 0`**: `Monad.id (Type 0)`, `constPUnitMonad`
   (essentially nullary, neither nullary nor cartesian), and `diagPairMonad` (not essentially
   nullary).

## Main declarations
- `CategoryTheory.IsCartesianNatTrans`, `CategoryTheory.IsCartesianMonad`,
  `CategoryTheory.MonadIso.isCartesianMonad_iff`, `CategoryTheory.isCartesianMonad_id`.
- `CategoryTheory.Monad.coprodComparison`, `CategoryTheory.Monad.IsEssentiallyNullary`,
  `CategoryTheory.Monad.IsNullary`, `CategoryTheory.Monad.IsNullary.coprodComparisonIso`,
  `CategoryTheory.MonadIso.isEssentiallyNullary_iff`, `CategoryTheory.MonadIso.isNullary_iff`,
  `CategoryTheory.Monad.isNullary_id`.
- `CategoryTheory.Monad.algebraToUnderInit`,
  `CategoryTheory.Monad.algebraToUnderInitCompForgetIso`,
  `CategoryTheory.Monad.underInitToAlgebra`,
  `CategoryTheory.Monad.algebraEquivUnderInitOfIsNullary`,
  `CategoryTheory.Monad.isNullary_iff_isEquivalence_algebraToUnderInit`,
  `CategoryTheory.Monad.isNullary_iff_exists_under_equiv_over_forget`.
- `CategoryTheory.Monad.IsEssentiallyNullary.liftReflexiveRelationMap`,
  `liftReflexiveRelation`, `liftReflexiveRelationFst`, `liftReflexiveRelationSnd`,
  `liftReflexiveRelationRefl`, `liftReflexiveRelation_unique`,
  `existsUnique_algebra_of_reflexiveRelation`, `existsUnique_algebra_of_mono_prodLift`.
- `CategoryTheory.Monad.isRegularEpi_algebra_iff`,
  `CategoryTheory.Monad.regularAlgebraOfPreservesRegularEpi`,
  `CategoryTheory.Regular.of_equivalence`, `CategoryTheory.regularOfMonadicRightAdjoint`,
  `CategoryTheory.Monad.isBournProtomodular_algebra`,
  `CategoryTheory.isBournProtomodular_of_monadicRightAdjoint`.
- `CategoryTheory.Monad.constPUnitMonad`, `CategoryTheory.Monad.diagPairMonad`,
  `exists_isCartesianMonad_isNullary_type`, `exists_isEssentiallyNullary_not_isNullary_type`,
  `exists_not_isCartesianMonad_type`, `exists_not_isEssentiallyNullary_type`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory

section CartesianNatTrans
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A natural transformation `α : F ⟶ G` is cartesian if every naturality square is a pullback. -/
def IsCartesianNatTrans {F G : C ⥤ D} (α : F ⟶ G) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsPullback (α.app X) (F.map f) (G.map f) (α.app Y)

/-- Definitional unfolding of `CategoryTheory.IsCartesianNatTrans`. -/
lemma isCartesianNatTrans_def {F G : C ⥤ D} (α : F ⟶ G) : IsCartesianNatTrans α =
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsPullback (α.app X) (F.map f) (G.map f) (α.app Y) := rfl

/-- Characterization of `CategoryTheory.IsCartesianNatTrans`. -/
@[grind =] lemma isCartesianNatTrans_iff {F G : C ⥤ D} (α : F ⟶ G) : IsCartesianNatTrans α ↔
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsPullback (α.app X) (F.map f) (G.map f) (α.app Y) := Iff.rfl

/-- Extract the pullback naturality square of a cartesian natural transformation at `f`. -/
lemma IsCartesianNatTrans.isPullback {F G : C ⥤ D} {α : F ⟶ G}
    (hα : IsCartesianNatTrans α) {X Y : C} (f : X ⟶ Y) :
    IsPullback (α.app X) (F.map f) (G.map f) (α.app Y) := hα f

/-- Every natural isomorphism is a cartesian natural transformation. -/
lemma IsCartesianNatTrans.of_isIso {F G : C ⥤ D} (α : F ⟶ G) [IsIso α] :
    IsCartesianNatTrans α := fun _ _ f ↦ IsPullback.of_horiz_isIso ⟨(α.naturality f).symm⟩

/-- The identity natural transformation on any functor is cartesian. -/
lemma isCartesianNatTrans_id (F : C ⥤ D) : IsCartesianNatTrans (𝟙 F) :=
  IsCartesianNatTrans.of_isIso (𝟙 F)

/-- Vertical composition of cartesian natural transformations is cartesian. -/
lemma IsCartesianNatTrans.comp {F G H : C ⥤ D} {α : F ⟶ G} {β : G ⟶ H}
    (hα : IsCartesianNatTrans α) (hβ : IsCartesianNatTrans β) :
    IsCartesianNatTrans (α ≫ β) := fun _ _ f ↦ (hα f).paste_horiz (hβ f)

/-- Cartesianness of a natural transformation transfers along conjugate natural isomorphisms. -/
lemma IsCartesianNatTrans.of_iso {F₁ F₂ G₁ G₂ : C ⥤ D} {α₁ : F₁ ⟶ G₁} {α₂ : F₂ ⟶ G₂}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) (hw : α₁ ≫ eG.hom = eF.hom ≫ α₂)
    (hα₁ : IsCartesianNatTrans α₁) : IsCartesianNatTrans α₂ := fun X Y f ↦
  (hα₁ f).of_iso (eF.app X) (eG.app X) (eF.app Y) (eG.app Y)
    (congrFun (congrArg NatTrans.app hw) X) (eF.hom.naturality f)
    (eG.hom.naturality f) (congrFun (congrArg NatTrans.app hw) Y)

end CartesianNatTrans

section CartesianMonad
universe v u
variable {C : Type u} [Category.{v} C]

/-- A monad `T` on `C` is cartesian if its endofunctor preserves pullbacks and both `T.η` and `T.μ`
are cartesian natural transformations. -/
def IsCartesianMonad (T : Monad C) : Prop :=
  PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) ∧
    IsCartesianNatTrans T.η ∧ IsCartesianNatTrans T.μ

/-- Definitional unfolding of `CategoryTheory.IsCartesianMonad`. -/
lemma isCartesianMonad_def (T : Monad C) : IsCartesianMonad T =
    (PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) ∧
      IsCartesianNatTrans T.η ∧ IsCartesianNatTrans T.μ) := rfl

/-- Definitional characterization of `CategoryTheory.IsCartesianMonad`. -/
@[simp, grind =] lemma isCartesianMonad_iff (T : Monad C) : IsCartesianMonad T ↔
    PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) ∧
      IsCartesianNatTrans T.η ∧ IsCartesianNatTrans T.μ := Iff.rfl

/-- The underlying endofunctor of a cartesian monad preserves pullbacks. -/
lemma IsCartesianMonad.preservesPullbacks {T : Monad C} (hT : IsCartesianMonad T) :
    PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) := hT.1

/-- The unit natural transformation of a cartesian monad is cartesian. -/
lemma IsCartesianMonad.isCartesian_η {T : Monad C} (hT : IsCartesianMonad T) :
    IsCartesianNatTrans T.η := hT.2.1

/-- The multiplication natural transformation of a cartesian monad is cartesian. -/
lemma IsCartesianMonad.isCartesian_μ {T : Monad C} (hT : IsCartesianMonad T) :
    IsCartesianNatTrans T.μ := hT.2.2

/-- Every naturality square of the unit `T.η` of a cartesian monad is a pullback. -/
lemma IsCartesianMonad.isPullback_η {T : Monad C} (hT : IsCartesianMonad T)
    {X Y : C} (f : X ⟶ Y) : IsPullback (T.η.app X) f (T.map f) (T.η.app Y) := hT.isCartesian_η f

/-- Every naturality square of the multiplication `T.μ` of a cartesian monad is a pullback. -/
lemma IsCartesianMonad.isPullback_μ {T : Monad C} (hT : IsCartesianMonad T)
    {X Y : C} (f : X ⟶ Y) :
    IsPullback (T.μ.app X) (T.map (T.map f)) (T.map f) (T.μ.app Y) := hT.isCartesian_μ f

/-- The underlying endofunctor of a cartesian monad maps pullback squares to pullback squares. -/
lemma IsCartesianMonad.map_isPullback {T : Monad C} (hT : IsCartesianMonad T)
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) : IsPullback (T.map fst) (T.map snd) (T.map f) (T.map g) := by
  have := hT.preservesPullbacks
  exact h.map (T : C ⥤ C)

/-- A cartesian monad transfers along any monad isomorphism `e : T₁ ≅ T₂`. -/
lemma IsCartesianMonad.of_iso {T₁ T₂ : Monad C} (hT₁ : IsCartesianMonad T₁) (e : T₁ ≅ T₂) :
    IsCartesianMonad T₂ := by
  let eF : (T₁ : C ⥤ C) ≅ (T₂ : C ⥤ C) := MonadIso.toNatIso e
  have : PreservesLimitsOfShape WalkingCospan (T₁ : C ⥤ C) := hT₁.preservesPullbacks
  let eFF : (T₁ : C ⥤ C) ⋙ (T₁ : C ⥤ C) ≅ (T₂ : C ⥤ C) ⋙ (T₂ : C ⥤ C) :=
    Functor.isoWhiskerLeft (T₁ : C ⥤ C) eF ≪≫ Functor.isoWhiskerRight eF (T₂ : C ⥤ C)
  exact ⟨preservesLimitsOfShape_of_natIso eF,
    hT₁.isCartesian_η.of_iso (Iso.refl (𝟭 C)) eF
      (by ext X; exact (e.hom.app_η X).trans (id_comp (T₂.η.app X)).symm),
    hT₁.isCartesian_μ.of_iso eFF eF (by ext X; simp [eFF, eF, MonadIso.toNatIso])⟩

/-- Being a cartesian monad is invariant under monad isomorphism. -/
theorem MonadIso.isCartesianMonad_iff {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    IsCartesianMonad T₁ ↔ IsCartesianMonad T₂ := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The identity monad `Monad.id C` on any category `C` is cartesian. -/
theorem isCartesianMonad_id (C : Type u) [Category.{v} C] : IsCartesianMonad (Monad.id C) := by
  have : IsIso (Monad.id C).η := (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦
    inferInstanceAs (IsIso (𝟙 X))
  have : IsIso (Monad.id C).μ := (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦
    inferInstanceAs (IsIso (𝟙 X))
  exact ⟨inferInstanceAs (PreservesLimitsOfShape WalkingCospan (𝟭 C)),
    IsCartesianNatTrans.of_isIso (Monad.id C).η, IsCartesianNatTrans.of_isIso (Monad.id C).μ⟩

end CartesianMonad

section EssentiallyNullaryAndNullary
universe v u
variable {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]

namespace Monad

/-- The canonical comparison morphism `T(⊥) ⨿ X ⟶ T(X)` induced by `initial.to X` and
`T.η.app X`. -/
noncomputable def coprodComparison (T : Monad C) (X : C) : T.obj (⊥_ C) ⨿ X ⟶ T.obj X :=
  coprod.desc (T.map (initial.to X)) (T.η.app X)

/-- Definitional unfolding of `CategoryTheory.Monad.coprodComparison`. -/
lemma coprodComparison_def (T : Monad C) (X : C) :
    T.coprodComparison X = coprod.desc (T.map (initial.to X)) (T.η.app X) := rfl

/-- Left coproduct injection composed with `coprodComparison` equals `T.map (initial.to X)`. -/
@[reassoc (attr := simp, grind =)]
lemma inl_coprodComparison (T : Monad C) (X : C) :
    coprod.inl ≫ T.coprodComparison X = T.map (initial.to X) := coprod.inl_desc _ _

/-- Right coproduct injection composed with `coprodComparison` equals `T.η.app X`. -/
@[reassoc (attr := simp, grind =)]
lemma inr_coprodComparison (T : Monad C) (X : C) :
    coprod.inr ≫ T.coprodComparison X = T.η.app X := coprod.inr_desc _ _

/-- Naturality of `CategoryTheory.Monad.coprodComparison` in `f : X ⟶ Y`. -/
@[reassoc] lemma coprodComparison_naturality (T : Monad C) {X Y : C} (f : X ⟶ Y) :
    coprod.map (𝟙 (T.obj (⊥_ C))) f ≫ T.coprodComparison Y = T.coprodComparison X ≫ T.map f := by
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_map_assoc, id_comp, inl_coprodComparison, inl_coprodComparison_assoc,
      ← T.map_comp, initial.hom_ext (initial.to X ≫ f) (initial.to Y)]
  · rw [coprod.inr_map_assoc, inr_coprodComparison, inr_coprodComparison_assoc, T.unit_naturality]

/-- Compatibility of `CategoryTheory.Monad.coprodComparison` with a monad morphism `φ : T₁ ⟶ T₂`. -/
@[reassoc] lemma coprodComparison_map_monadHom {T₁ T₂ : Monad C} (φ : T₁ ⟶ T₂) (X : C) :
    coprod.map (φ.app (⊥_ C)) (𝟙 X) ≫ T₂.coprodComparison X = T₁.coprodComparison X ≫ φ.app X := by
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_map_assoc, inl_coprodComparison, inl_coprodComparison_assoc]
    exact (φ.toNatTrans.naturality (initial.to X)).symm
  · rw [coprod.inr_map_assoc, id_comp, inr_coprodComparison, inr_coprodComparison_assoc, φ.app_η X]

/-- Arrow isomorphism identifying `T₁.coprodComparison X` and `T₂.coprodComparison X` along a
monad isomorphism `e : T₁ ≅ T₂`. -/
noncomputable def coprodComparisonArrowIso {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) (X : C) :
    Arrow.mk (T₁.coprodComparison X) ≅ Arrow.mk (T₂.coprodComparison X) :=
  Arrow.isoMk
    (coprod.mapIso ((MonadIso.toNatIso e).app (⊥_ C)) (Iso.refl X))
    ((MonadIso.toNatIso e).app X)
    (coprodComparison_map_monadHom e.hom X)

/-- Definitional unfolding of `coprodComparisonArrowIso` on its left component. -/
lemma coprodComparisonArrowIso_def {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) (X : C) :
    coprodComparisonArrowIso e X =
      Arrow.isoMk (coprod.mapIso ((MonadIso.toNatIso e).app (⊥_ C)) (Iso.refl X))
        ((MonadIso.toNatIso e).app X) (coprodComparison_map_monadHom e.hom X) := rfl

/-- A monad `T` is essentially nullary if every `T.coprodComparison X` is a strong epimorphism. -/
def IsEssentiallyNullary (T : Monad C) : Prop := ∀ X : C, StrongEpi (T.coprodComparison X)

/-- Definitional unfolding of `CategoryTheory.Monad.IsEssentiallyNullary`. -/
lemma isEssentiallyNullary_def (T : Monad C) :
    T.IsEssentiallyNullary = ∀ X : C, StrongEpi (T.coprodComparison X) := rfl

/-- Characterization of `CategoryTheory.Monad.IsEssentiallyNullary`. -/
@[simp, grind =] lemma isEssentiallyNullary_iff (T : Monad C) :
    T.IsEssentiallyNullary ↔ ∀ X : C, StrongEpi (T.coprodComparison X) := Iff.rfl

/-- For an essentially nullary monad `T`, each comparison morphism is a strong epimorphism. -/
lemma IsEssentiallyNullary.strongEpi {T : Monad C} (hT : T.IsEssentiallyNullary) (X : C) :
    StrongEpi (T.coprodComparison X) := hT X

/-- Transfer of `IsEssentiallyNullary` along a monad isomorphism `e : T₁ ≅ T₂`. -/
lemma IsEssentiallyNullary.of_iso {T₁ T₂ : Monad C} (h : T₁.IsEssentiallyNullary) (e : T₁ ≅ T₂) :
    T₂.IsEssentiallyNullary := fun X ↦
  (StrongEpi.iff_of_arrow_iso (coprodComparisonArrowIso e X)).mp (h X)

/-- A monad `T` is nullary if every `T.coprodComparison X` is an isomorphism. -/
def IsNullary (T : Monad C) : Prop := ∀ X : C, IsIso (T.coprodComparison X)

/-- Definitional unfolding of `CategoryTheory.Monad.IsNullary`. -/
lemma isNullary_def (T : Monad C) : T.IsNullary = ∀ X : C, IsIso (T.coprodComparison X) := rfl

/-- Characterization of `CategoryTheory.Monad.IsNullary`. -/
@[simp, grind =] lemma isNullary_iff (T : Monad C) :
    T.IsNullary ↔ ∀ X : C, IsIso (T.coprodComparison X) := Iff.rfl

/-- For a nullary monad `T`, each comparison morphism is an isomorphism. -/
lemma IsNullary.isIso {T : Monad C} (hT : T.IsNullary) (X : C) :
    IsIso (T.coprodComparison X) := hT X

/-- The comparison isomorphism `T.obj (⊥_ C) ⨿ X ≅ T.obj X` for a nullary monad `T`. -/
noncomputable def IsNullary.coprodComparisonIso {T : Monad C} (hT : T.IsNullary) (X : C) :
    T.obj (⊥_ C) ⨿ X ≅ T.obj X := @asIso _ _ _ _ (T.coprodComparison X) (hT X)

/-- Definitional unfolding of `IsNullary.coprodComparisonIso`. -/
lemma IsNullary.coprodComparisonIso_def {T : Monad C} (hT : T.IsNullary) (X : C) :
    hT.coprodComparisonIso X = @asIso _ _ _ _ (T.coprodComparison X) (hT X) := rfl

/-- The forward morphism of `IsNullary.coprodComparisonIso` is `T.coprodComparison X`. -/
@[simp, grind =] lemma IsNullary.coprodComparisonIso_hom {T : Monad C} (hT : T.IsNullary) (X : C) :
    (hT.coprodComparisonIso X).hom = T.coprodComparison X := rfl

/-- Every nullary monad is essentially nullary. -/
lemma IsNullary.isEssentiallyNullary {T : Monad C} (hT : T.IsNullary) :
    T.IsEssentiallyNullary := fun X ↦ by have := hT X; infer_instance

/-- Transfer of `IsNullary` along a monad isomorphism `e : T₁ ≅ T₂`. -/
lemma IsNullary.of_iso {T₁ T₂ : Monad C} (h : T₁.IsNullary) (e : T₁ ≅ T₂) :
    T₂.IsNullary := fun X ↦ by
  have := h X
  let eL := coprod.mapIso ((MonadIso.toNatIso e).app (⊥_ C)) (Iso.refl X)
  let eR := (MonadIso.toNatIso e).app X
  have hnat : eL.hom ≫ T₂.coprodComparison X = T₁.coprodComparison X ≫ eR.hom :=
    coprodComparison_map_monadHom e.hom X
  have hw : eL.inv ≫ T₁.coprodComparison X ≫ eR.hom = T₂.coprodComparison X := by
    rw [← hnat, Iso.inv_hom_id_assoc]
  rw [← hw]; infer_instance

/-- The identity monad `Monad.id C` is nullary on any category with initial object and binary
coproducts. -/
theorem isNullary_id : (Monad.id C).IsNullary := fun X ↦ by
  let r : (Monad.id C).obj X ⟶ (Monad.id C).obj (⊥_ C) ⨿ X := coprod.inr
  refine ⟨⟨r, coprod.hom_ext ?_ ?_, coprod.inr_desc _ _⟩⟩
  · rw [inl_coprodComparison_assoc, comp_id]; exact initial.hom_ext _ _
  · rw [inr_coprodComparison_assoc, comp_id]; exact id_comp r

/-- The identity monad `Monad.id C` is essentially nullary. -/
theorem isEssentiallyNullary_id : (Monad.id C).IsEssentiallyNullary :=
  isNullary_id.isEssentiallyNullary

end Monad

/-- Being essentially nullary is invariant under monad isomorphism. -/
theorem MonadIso.isEssentiallyNullary_iff {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    T₁.IsEssentiallyNullary ↔ T₂.IsEssentiallyNullary :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Being nullary is invariant under monad isomorphism. -/
theorem MonadIso.isNullary_iff {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    T₁.IsNullary ↔ T₂.IsNullary := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end EssentiallyNullaryAndNullary

section CarboniJanelidze
universe v u
variable {C : Type u} [Category.{v} C]

namespace Monad

/-- The canonical comparison functor `T.Algebra ⥤ Under (T.obj (⊥_ C))` sending a `T`-algebra `A`
to `T.map (initial.to A.A) ≫ A.a : T.obj (⊥_ C) ⟶ A.A`. -/
@[simps] noncomputable def algebraToUnderInit [HasInitial C] (T : Monad C) :
    T.Algebra ⥤ Under (T.obj (⊥_ C)) where
  obj A := Under.mk (T.map (initial.to A.A) ≫ A.a)
  map {A B} f := Under.homMk f.f (by
    dsimp [Under.mk]
    rw [Category.assoc, ← f.h, ← T.map_comp_assoc,
      initial.hom_ext (initial.to A.A ≫ f.f) (initial.to B.A)])
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

/-- Definitional characterization of `CategoryTheory.Monad.algebraToUnderInit` on objects. -/
lemma algebraToUnderInit_def [HasInitial C] (T : Monad C) (A : T.Algebra) :
    T.algebraToUnderInit.obj A = Under.mk (T.map (initial.to A.A) ≫ A.a) := rfl

/-- Natural isomorphism `T.algebraToUnderInit ⋙ Under.forget (T.obj (⊥_ C)) ≅ T.forget`. -/
noncomputable def algebraToUnderInitCompForgetIso [HasInitial C] (T : Monad C) :
    T.algebraToUnderInit ⋙ Under.forget (T.obj (⊥_ C)) ≅ T.forget :=
  NatIso.ofComponents (fun A ↦ Iso.refl A.A) fun f ↦ by
    change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f; rw [comp_id, id_comp]

/-- Definitional characterization of `algebraToUnderInitCompForgetIso`. -/
lemma algebraToUnderInitCompForgetIso_def [HasInitial C] (T : Monad C) :
    T.algebraToUnderInitCompForgetIso = NatIso.ofComponents (fun A ↦ Iso.refl A.A)
      (fun f ↦ by change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f; rw [comp_id, id_comp]) := rfl

/-- Forward component of `algebraToUnderInitCompForgetIso` at `A` is `𝟙 A.A`. -/
@[simp, grind =] lemma algebraToUnderInitCompForgetIso_hom_app [HasInitial C] (T : Monad C)
    (A : T.Algebra) : T.algebraToUnderInitCompForgetIso.hom.app A = 𝟙 A.A := rfl

/-- Inverse component of `algebraToUnderInitCompForgetIso` at `A` is `𝟙 A.A`. -/
@[simp, grind =] lemma algebraToUnderInitCompForgetIso_inv_app [HasInitial C] (T : Monad C)
    (A : T.Algebra) : T.algebraToUnderInitCompForgetIso.inv.app A = 𝟙 A.A := rfl

/-- On a free algebra `T.free.obj X`, the comparison map to `Under (T.obj (⊥_ C))` has underlying
coslice morphism `T.map (initial.to X)`. -/
lemma algebraToUnderInit_free_obj_hom [HasInitial C] (T : Monad C) (X : C) :
    (T.algebraToUnderInit.obj (T.free.obj X)).hom = T.map (initial.to X) := by
  dsimp [algebraToUnderInit, Monad.free]
  rw [initial.hom_ext (initial.to (T.obj X)) (initial.to X ≫ T.η.app X), T.map_comp,
    Category.assoc, T.right_unit, comp_id]

variable [HasInitial C] [HasBinaryCoproducts C]

/-- For a nullary monad `T`, the inverse functor `Under (T.obj (⊥_ C)) ⥤ T.Algebra` equipping a
coslice object `U` with `(hT.coprodComparisonIso U.right).inv ≫ coprod.desc U.hom (𝟙 U.right)`. -/
noncomputable def underInitToAlgebra {T : Monad C} (hT : T.IsNullary) :
    Under (T.obj (⊥_ C)) ⥤ T.Algebra where
  obj U :=
    { A := U.right
      a := (hT.coprodComparisonIso U.right).inv ≫ coprod.desc U.hom (𝟙 U.right)
      unit := by
        rw [← inr_coprodComparison, Category.assoc, ← hT.coprodComparisonIso_hom U.right,
          Iso.hom_inv_id_assoc, coprod.inr_desc]
      assoc := by
        have := hT (T.obj U.right)
        set a := (hT.coprodComparisonIso U.right).inv ≫ coprod.desc U.hom (𝟙 U.right)
        have hUnit : T.η.app U.right ≫ a = 𝟙 U.right := by
          dsimp [a]; rw [← inr_coprodComparison, Category.assoc,
            ← hT.coprodComparisonIso_hom U.right, Iso.hom_inv_id_assoc, coprod.inr_desc]
        rw [← cancel_epi (T.coprodComparison (T.obj U.right))]
        refine coprod.hom_ext ?_ ?_
        · rw [inl_coprodComparison_assoc, inl_coprodComparison_assoc, ← T.map_comp_assoc,
            initial.hom_ext (initial.to (T.obj U.right) ≫ a) (initial.to U.right),
            initial.hom_ext (initial.to (T.obj U.right)) (initial.to U.right ≫ T.η.app U.right),
            T.map_comp, Category.assoc, T.right_unit_assoc]
        · rw [inr_coprodComparison_assoc, inr_coprodComparison_assoc, T.left_unit_assoc,
            ← Category.assoc, ← T.unit_naturality, Category.assoc, hUnit, comp_id] }
  map {U V} g :=
    { f := g.right
      h := by
        have := hT U.right; dsimp
        have hInl (W : Under (T.obj (⊥_ C))) : T.map (initial.to W.right) ≫
            (hT.coprodComparisonIso W.right).inv ≫ coprod.desc W.hom (𝟙 W.right) = W.hom := by
          rw [← inl_coprodComparison, Category.assoc, ← hT.coprodComparisonIso_hom W.right,
            Iso.hom_inv_id_assoc, coprod.inl_desc]
        have hUnit (W : Under (T.obj (⊥_ C))) : T.η.app W.right ≫
            (hT.coprodComparisonIso W.right).inv ≫ coprod.desc W.hom (𝟙 W.right) = 𝟙 W.right := by
          rw [← inr_coprodComparison, Category.assoc, ← hT.coprodComparisonIso_hom W.right,
            Iso.hom_inv_id_assoc, coprod.inr_desc]
        rw [← cancel_epi (T.coprodComparison U.right)]
        refine coprod.hom_ext ?_ ?_
        · rw [inl_coprodComparison_assoc, inl_coprodComparison_assoc, ← T.map_comp_assoc,
            initial.hom_ext (initial.to U.right ≫ g.right) (initial.to V.right), hInl V,
            ← Category.assoc, hInl U, Under.w g]
        · rw [inr_coprodComparison_assoc, inr_coprodComparison_assoc, ← Category.assoc,
            ← T.unit_naturality, Category.assoc, hUnit V, comp_id, ← Category.assoc, hUnit U,
            id_comp] }
  map_id _ := Monad.Algebra.Hom.ext rfl
  map_comp _ _ := Monad.Algebra.Hom.ext rfl

/-- The underlying object of `(underInitToAlgebra hT).obj U` is `U.right`. -/
@[simp, grind =] lemma underInitToAlgebra_obj_A {T : Monad C} (hT : T.IsNullary)
    (U : Under (T.obj (⊥_ C))) : ((underInitToAlgebra hT).obj U).A = U.right := rfl

/-- The underlying morphism of `(underInitToAlgebra hT).map g` is `g.right`. -/
@[simp, grind =] lemma underInitToAlgebra_map_f {T : Monad C} (hT : T.IsNullary)
    {U V : Under (T.obj (⊥_ C))} (g : U ⟶ V) : ((underInitToAlgebra hT).map g).f = g.right := rfl

/-- Definitional unfolding of the structure morphism of `(underInitToAlgebra hT).obj U`. -/
lemma underInitToAlgebra_def {T : Monad C} (hT : T.IsNullary) (U : Under (T.obj (⊥_ C))) :
    ((underInitToAlgebra hT).obj U).a =
      (hT.coprodComparisonIso U.right).inv ≫ coprod.desc U.hom (𝟙 U.right) := rfl

/-- Explicit equivalence `T.Algebra ≌ Under (T.obj (⊥_ C))` whose forward functor is
`T.algebraToUnderInit` whenever `T` is a nullary monad. -/
noncomputable def algebraEquivUnderInitOfIsNullary {T : Monad C} (hT : T.IsNullary) :
    T.Algebra ≌ Under (T.obj (⊥_ C)) where
  functor := T.algebraToUnderInit
  inverse := underInitToAlgebra hT
  unitIso := NatIso.ofComponents
    (fun A ↦ Monad.Algebra.isoMk (Iso.refl A.A) (by
      have := hT A.A; dsimp [underInitToAlgebra, algebraToUnderInit]
      rw [T.map_id, id_comp, comp_id, ← cancel_epi (T.coprodComparison A.A)]
      refine coprod.hom_ext ?_ ?_
      · change coprod.inl ≫ (hT.coprodComparisonIso A.A).hom ≫
            (hT.coprodComparisonIso A.A).inv ≫ coprod.desc _ _ = _
        rw [Iso.hom_inv_id_assoc, coprod.inl_desc, inl_coprodComparison_assoc]
      · change coprod.inr ≫ (hT.coprodComparisonIso A.A).hom ≫
            (hT.coprodComparisonIso A.A).inv ≫ coprod.desc _ _ = _
        rw [Iso.hom_inv_id_assoc, coprod.inr_desc, inr_coprodComparison_assoc, A.unit]))
    (fun f ↦ Monad.Algebra.Hom.ext (by change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f; rw [comp_id, id_comp]))
  counitIso := NatIso.ofComponents
    (fun U ↦ Under.isoMk (Iso.refl U.right) (by
      dsimp [underInitToAlgebra, algebraToUnderInit]
      rw [comp_id, ← inl_coprodComparison, Category.assoc,
        ← hT.coprodComparisonIso_hom U.right, Iso.hom_inv_id_assoc, coprod.inl_desc]))
    (fun f ↦ Under.UnderMorphism.ext (by
      change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right; rw [comp_id, id_comp]))
  functor_unitIso_comp _ := Under.UnderMorphism.ext (comp_id _)

/-- Definitional characterization of `algebraEquivUnderInitOfIsNullary` on functor and inverse. -/
lemma algebraEquivUnderInitOfIsNullary_def {T : Monad C} (hT : T.IsNullary) :
    (algebraEquivUnderInitOfIsNullary hT).functor = T.algebraToUnderInit ∧
      (algebraEquivUnderInitOfIsNullary hT).inverse = underInitToAlgebra hT := ⟨rfl, rfl⟩

/-- The forward functor of `algebraEquivUnderInitOfIsNullary` is `T.algebraToUnderInit`. -/
@[simp, grind =] lemma algebraEquivUnderInitOfIsNullary_functor {T : Monad C} (hT : T.IsNullary) :
    (algebraEquivUnderInitOfIsNullary hT).functor = T.algebraToUnderInit := rfl

/-- The inverse functor of `algebraEquivUnderInitOfIsNullary` is `underInitToAlgebra hT`. -/
@[simp, grind =] lemma algebraEquivUnderInitOfIsNullary_inverse {T : Monad C} (hT : T.IsNullary) :
    (algebraEquivUnderInitOfIsNullary hT).inverse = underInitToAlgebra hT := rfl

/-- Carboni--Janelidze characterization: a monad `T` is nullary if and only if the canonical
comparison functor `T.algebraToUnderInit : T.Algebra ⥤ Under (T.obj (⊥_ C))` is an equivalence. -/
theorem isNullary_iff_isEquivalence_algebraToUnderInit (T : Monad C) :
    T.IsNullary ↔ T.algebraToUnderInit.IsEquivalence := by
  refine ⟨fun hT ↦ (algebraEquivUnderInitOfIsNullary hT).isEquivalence_functor, fun _ X ↦ ?_⟩
  let U : Under (T.obj (⊥_ C)) := Under.mk (coprod.inl : T.obj (⊥_ C) ⟶ T.obj (⊥_ C) ⨿ X)
  let A : T.Algebra := T.algebraToUnderInit.objPreimage U
  let e : T.algebraToUnderInit.obj A ≅ U := T.algebraToUnderInit.objObjPreimageIso U
  let eR : A.A ≅ T.obj (⊥_ C) ⨿ X :=
    (T.algebraToUnderInitCompForgetIso.symm.app A) ≪≫ (Under.forget _).mapIso e
  let B : T.Algebra :=
    { A := T.obj (⊥_ C) ⨿ X
      a := T.map eR.inv ≫ A.a ≫ eR.hom
      unit := by
        rw [← Category.assoc, ← T.unit_naturality, Category.assoc, A.unit_assoc, eR.inv_hom_id]
      assoc := by
        calc T.μ.app _ ≫ T.map eR.inv ≫ A.a ≫ eR.hom
            = (T.map (T.map eR.inv) ≫ T.μ.app A.A) ≫ A.a ≫ eR.hom := by
                rw [← Category.assoc, ← T.mu_naturality]
          _ = T.map (T.map eR.inv) ≫ T.map A.a ≫ A.a ≫ eR.hom := by
                rw [Category.assoc, ← Category.assoc (T.μ.app A.A), A.assoc, Category.assoc]
          _ = T.map (T.map eR.inv) ≫ T.map A.a ≫ T.map (eR.hom ≫ eR.inv) ≫ A.a ≫ eR.hom := by
                rw [eR.hom_inv_id, T.map_id, id_comp]
          _ = T.map (T.map eR.inv ≫ A.a ≫ eR.hom) ≫ T.map eR.inv ≫ A.a ≫ eR.hom := by
                simp only [T.map_comp, Category.assoc] }
  have hB_inl : T.map (initial.to B.A) ≫ B.a = coprod.inl := by
    have hw : (T.algebraToUnderInit.obj A).hom ≫ e.hom.right = U.hom := Under.w e.hom
    have heH : eR.hom = e.hom.right := id_comp _
    calc T.map (initial.to B.A) ≫ B.a
        = T.map (initial.to B.A ≫ eR.inv) ≫ A.a ≫ eR.hom := by
            change T.map (initial.to B.A) ≫ T.map eR.inv ≫ A.a ≫ eR.hom = _
            rw [T.map_comp, Category.assoc]
      _ = (T.map (initial.to A.A) ≫ A.a) ≫ eR.hom := by
            rw [initial.hom_ext (initial.to B.A ≫ eR.inv) (initial.to A.A), Category.assoc]
      _ = coprod.inl := by rw [heH]; exact hw
  let invX : T.obj X ⟶ T.obj (⊥_ C) ⨿ X := T.map coprod.inr ≫ B.a
  let invXAlg : T.free.obj X ⟶ B :=
    { f := invX
      h := by
        dsimp [Monad.free, invX]
        rw [T.map_comp, Category.assoc, ← B.assoc, ← Category.assoc, T.mu_naturality,
          Category.assoc] }
  let cmpU : T.algebraToUnderInit.obj B ⟶ T.algebraToUnderInit.obj (T.free.obj X) :=
    Under.homMk (T.coprodComparison X) (by
      rw [algebraToUnderInit_free_obj_hom]; dsimp [algebraToUnderInit]
      rw [hB_inl, inl_coprodComparison])
  let cmpAlg : B ⟶ T.free.obj X := T.algebraToUnderInit.preimage cmpU
  have hcmp_f : cmpAlg.f = T.coprodComparison X :=
    congrArg Under.Hom.right (T.algebraToUnderInit.map_preimage cmpU)
  refine ⟨⟨invX, coprod.hom_ext ?_ ?_, ?_⟩⟩
  · rw [inl_coprodComparison_assoc, comp_id]; dsimp [invX]
    rw [← T.map_comp_assoc, initial.hom_ext (initial.to X ≫ coprod.inr) (initial.to B.A)]
    exact hB_inl
  · rw [inr_coprodComparison_assoc, comp_id]; dsimp [invX]
    rw [← Category.assoc, ← T.unit_naturality, Category.assoc, B.unit, comp_id]
  · let ψ : T.free.obj X ⟶ T.free.obj X := invXAlg ≫ cmpAlg
    have hψ_f : ψ.f = invX ≫ T.coprodComparison X := by dsimp [ψ, invXAlg]; rw [hcmp_f]
    have hηψ : T.η.app X ≫ ψ.f = T.η.app X := by
      rw [hψ_f]; dsimp [invX]
      calc T.η.app X ≫ (T.map coprod.inr ≫ B.a) ≫ T.coprodComparison X
          = (T.η.app X ≫ T.map coprod.inr) ≫ B.a ≫ T.coprodComparison X := by
              simp only [Category.assoc]
        _ = (coprod.inr ≫ T.η.app B.A) ≫ B.a ≫ T.coprodComparison X := by rw [← T.unit_naturality]
        _ = coprod.inr ≫ T.coprodComparison X := by rw [Category.assoc, B.unit_assoc]
        _ = T.η.app X := inr_coprodComparison T X
    calc invX ≫ T.coprodComparison X = ψ.f := hψ_f.symm
      _ = (T.map (T.η.app X) ≫ T.μ.app X) ≫ ψ.f :=
          (id_comp ψ.f).symm.trans (congrArg (· ≫ ψ.f) (T.right_unit X).symm)
      _ = T.map (T.η.app X) ≫ T.map ψ.f ≫ T.μ.app X := by
          rw [Category.assoc]; exact congrArg _ ψ.h.symm
      _ = T.map (T.η.app X ≫ ψ.f) ≫ T.μ.app X := by rw [← T.map_comp_assoc]
      _ = 𝟙 (T.obj X) := by rw [hηψ]; exact T.right_unit X

/-- Carboni--Janelidze Theorem: a monad `T` on a category `C` with an initial object and binary
coproducts is nullary if and only if `T.Algebra` is equivalent over `T.forget` to a coslice
category `Under X₀` for some object `X₀ : C`. -/
theorem isNullary_iff_exists_under_equiv_over_forget (T : Monad C) :
    T.IsNullary ↔ ∃ (X₀ : C) (E : T.Algebra ≌ Under X₀),
      Nonempty (E.functor ⋙ Under.forget X₀ ≅ T.forget) := by
  refine ⟨fun hT ↦ ⟨T.obj (⊥_ C), algebraEquivUnderInitOfIsNullary hT,
    ⟨algebraToUnderInitCompForgetIso T⟩⟩, ?_⟩
  rintro ⟨X₀, E, ⟨α⟩⟩
  have hInitI₀ : IsInitial (T.free.obj (⊥_ C)) :=
    @IsInitial.isInitialObj _ _ _ _ T.free (⊥_ C)
      (T.adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit)
      initialIsInitial
  have hInitMk : IsInitial (Under.mk (𝟙 X₀)) :=
    IsInitial.ofUniqueHom (fun U ↦ Under.homMk U.hom (id_comp U.hom))
      (fun U m ↦ Under.UnderMorphism.ext ((id_comp m.right).symm.trans (Under.w m)))
  let j : Under.mk (𝟙 X₀) ≅ E.functor.obj (T.free.obj (⊥_ C)) :=
    hInitMk.uniqueUpToIso (IsInitial.isInitialObj E.functor _ hInitI₀)
  let αH (B : T.Algebra) : (E.functor.obj B).right ⟶ B.A := α.hom.app B
  let αI (B : T.Algebra) : B.A ⟶ (E.functor.obj B).right := α.inv.app B
  have hαHI (B : T.Algebra) : αH B ≫ αI B = 𝟙 (E.functor.obj B).right := α.hom_inv_id_app B
  have hαIH (B : T.Algebra) : αI B ≫ αH B = 𝟙 B.A := α.inv_hom_id_app B
  let u₀ : T.obj (⊥_ C) ⟶ X₀ := αI (T.free.obj (⊥_ C)) ≫ j.inv.right
  let v₀ : X₀ ⟶ T.obj (⊥_ C) := j.hom.right ≫ αH (T.free.obj (⊥_ C))
  have hj_ih : j.inv.right ≫ j.hom.right = 𝟙 _ := congrArg Under.Hom.right j.inv_hom_id
  have hj_hi : j.hom.right ≫ j.inv.right = 𝟙 X₀ := congrArg Under.Hom.right j.hom_inv_id
  have huv₀ : u₀ ≫ v₀ = 𝟙 (T.obj (⊥_ C)) := by
    change (αI _ ≫ j.inv.right) ≫ (j.hom.right ≫ αH _) = 𝟙 _
    rw [Category.assoc, ← Category.assoc j.inv.right, hj_ih, id_comp, hαIH]
  have hvu₀ : v₀ ≫ u₀ = 𝟙 X₀ := by
    change (j.hom.right ≫ αH _) ≫ (αI _ ≫ j.inv.right) = 𝟙 X₀
    rw [Category.assoc, ← Category.assoc (αH _), hαHI, id_comp, hj_hi]
  let mapEqv : Under X₀ ≌ Under (T.obj (⊥_ C)) :=
    Equivalence.mk (Under.map u₀) (Under.map v₀)
      (NatIso.ofComponents
        (fun U ↦ Under.isoMk (Iso.refl _)
          (by dsimp; rw [comp_id]; symm; rw [← Category.assoc, hvu₀, id_comp]))
        (fun f ↦ Under.UnderMorphism.ext ((comp_id f.right).trans (id_comp f.right).symm)))
      (NatIso.ofComponents
        (fun U ↦ Under.isoMk (Iso.refl _)
          (by dsimp; rw [comp_id, ← Category.assoc, huv₀, id_comp]))
        (fun f ↦ Under.UnderMorphism.ext ((comp_id f.right).trans (id_comp f.right).symm)))
  have hComp (B : T.Algebra) :
      (u₀ ≫ (E.functor.obj B).hom) ≫ αH B = T.map (initial.to B.A) ≫ B.a := by
    let iB : T.free.obj (⊥_ C) ⟶ B :=
      { f := T.map (initial.to B.A) ≫ B.a
        h := by
          dsimp [Monad.free]
          rw [T.map_comp, Category.assoc, ← B.assoc, ← Category.assoc, T.mu_naturality,
            Category.assoc] }
    have hj_inv : j.inv.right ≫ (E.functor.obj (T.free.obj (⊥_ C))).hom = 𝟙 _ := by
      rw [← (id_comp j.hom.right).symm.trans (Under.w j.hom)]; exact hj_ih
    have hαNat : (E.functor.map iB).right ≫ αH B =
        αH (T.free.obj (⊥_ C)) ≫ (T.map (initial.to B.A) ≫ B.a) := α.hom.naturality iB
    change ((αI _ ≫ j.inv.right) ≫ (E.functor.obj B).hom) ≫ αH B = _
    rw [← Under.w (E.functor.map iB), Category.assoc (αI _), ← Category.assoc j.inv.right,
      hj_inv, id_comp, Category.assoc, hαNat, ← Category.assoc, hαIH, id_comp]
  have hCompIso : E.functor ⋙ mapEqv.functor ≅ T.algebraToUnderInit :=
    NatIso.ofComponents
      (fun B ↦ Under.isoMk
        ({ hom := αH B, inv := αI B, hom_inv_id := hαHI B, inv_hom_id := hαIH B } :
          ((E.functor ⋙ mapEqv.functor).obj B).right ≅ (T.algebraToUnderInit.obj B).right)
        (hComp B))
      (fun g ↦ Under.UnderMorphism.ext (α.hom.naturality g))
  have : (E.functor ⋙ mapEqv.functor).IsEquivalence := inferInstance
  have : T.algebraToUnderInit.IsEquivalence := Functor.isEquivalence_of_iso hCompIso
  exact (isNullary_iff_isEquivalence_algebraToUnderInit T).mpr inferInstance

end Monad
end CarboniJanelidze

section ReflexiveRelationLifting
universe v u

namespace Monad.IsEssentiallyNullary
variable {C : Type u} [Category.{v} C]

/-- Jointly monic morphisms `r₀, r₁ : R ⟶ X` yield a monomorphism `prod.lift r₀ r₁`. -/
lemma mono_prodLift_of_jointly_monic {R X : C} [HasBinaryProduct X X] (r₀ r₁ : R ⟶ X)
    (hjm : ∀ {W : C} {u v : W ⟶ R}, u ≫ r₀ = v ≫ r₀ → u ≫ r₁ = v ≫ r₁ → u = v) :
    Mono (prod.lift r₀ r₁) where
  right_cancellation {W} u v h :=
    hjm (by simpa [Category.assoc] using congrArg (· ≫ prod.fst) h)
      (by simpa [Category.assoc] using congrArg (· ≫ prod.snd) h)

section WithCoproducts
variable [HasInitial C] [HasBinaryCoproducts C] {T : Monad C}

/-- The canonical commutative square lifting `T.coprodComparison R` against `prod.lift r₀ r₁`
for a reflexive relation `(R, r₀, r₁, e)` on a `T`-algebra `A`. -/
lemma reflexiveRelation_commSq (A : T.Algebra) [HasBinaryProduct A.A A.A]
    {R : C} (r₀ r₁ : R ⟶ A.A) (e : A.A ⟶ R)
    (he₀ : e ≫ r₀ = 𝟙 A.A) (he₁ : e ≫ r₁ = 𝟙 A.A) :
    CommSq (coprod.desc (T.map (initial.to A.A) ≫ A.a ≫ e) (𝟙 R)) (T.coprodComparison R)
      (prod.lift r₀ r₁) (prod.lift (T.map r₀ ≫ A.a) (T.map r₁ ≫ A.a)) where
  w := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, inl_coprodComparison_assoc]
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.lift_fst, Category.assoc, Category.assoc, he₀, comp_id,
          Category.assoc, prod.lift_fst, ← T.map_comp_assoc,
          initial.hom_ext (initial.to R ≫ r₀) (initial.to A.A)]
      · rw [Category.assoc, prod.lift_snd, Category.assoc, Category.assoc, he₁, comp_id,
          Category.assoc, prod.lift_snd, ← T.map_comp_assoc,
          initial.hom_ext (initial.to R ≫ r₁) (initial.to A.A)]
    · rw [coprod.inr_desc_assoc, id_comp, inr_coprodComparison_assoc]
      refine prod.hom_ext ?_ ?_
      · rw [prod.lift_fst, Category.assoc, prod.lift_fst, ← Category.assoc, ← T.unit_naturality,
          Category.assoc, A.unit, comp_id]
      · rw [prod.lift_snd, Category.assoc, prod.lift_snd, ← Category.assoc, ← T.unit_naturality,
          Category.assoc, A.unit, comp_id]

section WithRel
variable (hT : T.IsEssentiallyNullary) (A : T.Algebra) [HasBinaryProduct A.A A.A]
variable {R : C} (r₀ r₁ : R ⟶ A.A) (e : A.A ⟶ R)
variable (he₀ : e ≫ r₀ = 𝟙 A.A) (he₁ : e ≫ r₁ = 𝟙 A.A)
variable (hjm : ∀ {W : C} {u v : W ⟶ R}, u ≫ r₀ = v ≫ r₀ → u ≫ r₁ = v ≫ r₁ → u = v)

include hT A r₀ r₁ e he₀ he₁ hjm in
/-- Diagonal fill-in structure morphism `T.obj R ⟶ R` obtained by lifting `T.coprodComparison R`
against `prod.lift r₀ r₁` for a jointly monic reflexive relation `(R, r₀, r₁, e)` on `A.A`. -/
noncomputable def liftReflexiveRelationMap : T.obj R ⟶ R :=
  have := hT R
  have := mono_prodLift_of_jointly_monic r₀ r₁ hjm
  (reflexiveRelation_commSq A r₀ r₁ e he₀ he₁).lift

/-- Definitional unfolding of `liftReflexiveRelationMap`. -/
lemma liftReflexiveRelationMap_def :
    hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm =
      (have := hT R
       have := mono_prodLift_of_jointly_monic r₀ r₁ hjm
       (reflexiveRelation_commSq A r₀ r₁ e he₀ he₁).lift) := rfl

/-- Compatibility of `liftReflexiveRelationMap` with the first relation projection `r₀`. -/
@[reassoc (attr := simp, grind =)]
lemma liftReflexiveRelationMap_r₀ :
    hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm ≫ r₀ = T.map r₀ ≫ A.a := by
  have := hT R
  have := mono_prodLift_of_jointly_monic r₀ r₁ hjm
  have hfac : hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm ≫ prod.lift r₀ r₁ =
      prod.lift (T.map r₀ ≫ A.a) (T.map r₁ ≫ A.a) :=
    (reflexiveRelation_commSq A r₀ r₁ e he₀ he₁).fac_right
  simpa [Category.assoc] using congrArg (· ≫ prod.fst) hfac

/-- Compatibility of `liftReflexiveRelationMap` with the second relation projection `r₁`. -/
@[reassoc (attr := simp, grind =)]
lemma liftReflexiveRelationMap_r₁ :
    hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm ≫ r₁ = T.map r₁ ≫ A.a := by
  have := hT R
  have := mono_prodLift_of_jointly_monic r₀ r₁ hjm
  have hfac : hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm ≫ prod.lift r₀ r₁ =
      prod.lift (T.map r₀ ≫ A.a) (T.map r₁ ≫ A.a) :=
    (reflexiveRelation_commSq A r₀ r₁ e he₀ he₁).fac_right
  simpa [Category.assoc] using congrArg (· ≫ prod.snd) hfac

/-- Unit law for `liftReflexiveRelationMap`. -/
@[reassoc (attr := simp, grind =)]
lemma liftReflexiveRelationMap_unit :
    T.η.app R ≫ hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm = 𝟙 R :=
  hjm
    (by rw [Category.assoc, liftReflexiveRelationMap_r₀, ← Category.assoc, ← T.unit_naturality,
          Category.assoc, A.unit, comp_id]; exact (id_comp r₀).symm)
    (by rw [Category.assoc, liftReflexiveRelationMap_r₁, ← Category.assoc, ← T.unit_naturality,
          Category.assoc, A.unit, comp_id]; exact (id_comp r₁).symm)

/-- Associativity law for `liftReflexiveRelationMap`. -/
@[reassoc] lemma liftReflexiveRelationMap_assoc :
    T.μ.app R ≫ hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm =
      T.map (hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm) ≫
        hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm :=
  hjm
    (by rw [Category.assoc, liftReflexiveRelationMap_r₀, ← T.mu_naturality_assoc, A.assoc,
          ← T.map_comp_assoc, Category.assoc, liftReflexiveRelationMap_r₀, ← T.map_comp_assoc,
          liftReflexiveRelationMap_r₀])
    (by rw [Category.assoc, liftReflexiveRelationMap_r₁, ← T.mu_naturality_assoc, A.assoc,
          ← T.map_comp_assoc, Category.assoc, liftReflexiveRelationMap_r₁, ← T.map_comp_assoc,
          liftReflexiveRelationMap_r₁])

/-- Compatibility of `liftReflexiveRelationMap` with the reflexivity section `e`. -/
@[reassoc (attr := simp, grind =)]
lemma liftReflexiveRelationMap_refl :
    T.map e ≫ hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm = A.a ≫ e :=
  hjm
    (by rw [Category.assoc, liftReflexiveRelationMap_r₀, ← T.map_comp_assoc, he₀, T.map_id,
          id_comp, Category.assoc, he₀, comp_id])
    (by rw [Category.assoc, liftReflexiveRelationMap_r₁, ← T.map_comp_assoc, he₁, T.map_id,
          id_comp, Category.assoc, he₁, comp_id])

/-- Uniqueness of the lifted `T`-algebra structure morphism on a jointly monic reflexive
relation. -/
theorem liftReflexiveRelation_unique
    (ρ : T.obj R ⟶ R) (hρ₀ : T.map r₀ ≫ A.a = ρ ≫ r₀) (hρ₁ : T.map r₁ ≫ A.a = ρ ≫ r₁) :
    ρ = hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm :=
  hjm (hρ₀.symm.trans (hT.liftReflexiveRelationMap_r₀ A r₀ r₁ e he₀ he₁ hjm).symm)
    (hρ₁.symm.trans (hT.liftReflexiveRelationMap_r₁ A r₀ r₁ e he₀ he₁ hjm).symm)

/-- The unique `T`-algebra structure lifted to a jointly monic reflexive relation `(R, r₀, r₁, e)`
on `A.A`. -/
@[simps] noncomputable def liftReflexiveRelation : T.Algebra where
  A := R
  a := hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm
  unit := hT.liftReflexiveRelationMap_unit A r₀ r₁ e he₀ he₁ hjm
  assoc := hT.liftReflexiveRelationMap_assoc A r₀ r₁ e he₀ he₁ hjm

attribute [grind =] liftReflexiveRelation_A liftReflexiveRelation_a

/-- Definitional unfolding of `liftReflexiveRelation`. -/
lemma liftReflexiveRelation_def : hT.liftReflexiveRelation A r₀ r₁ e he₀ he₁ hjm =
    { A := R, a := hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm
      unit := hT.liftReflexiveRelationMap_unit A r₀ r₁ e he₀ he₁ hjm
      assoc := hT.liftReflexiveRelationMap_assoc A r₀ r₁ e he₀ he₁ hjm } := rfl

/-- The first projection `r₀` lifted to a `T`-algebra morphism from `liftReflexiveRelation` to
`A`. -/
@[simps] noncomputable def liftReflexiveRelationFst :
    hT.liftReflexiveRelation A r₀ r₁ e he₀ he₁ hjm ⟶ A where
  f := r₀
  h := (hT.liftReflexiveRelationMap_r₀ A r₀ r₁ e he₀ he₁ hjm).symm

attribute [grind =] liftReflexiveRelationFst_f

/-- Definitional unfolding of `liftReflexiveRelationFst`. -/
lemma liftReflexiveRelationFst_def : hT.liftReflexiveRelationFst A r₀ r₁ e he₀ he₁ hjm =
    { f := r₀, h := (hT.liftReflexiveRelationMap_r₀ A r₀ r₁ e he₀ he₁ hjm).symm } := rfl

/-- The second projection `r₁` lifted to a `T`-algebra morphism from `liftReflexiveRelation` to
`A`. -/
@[simps] noncomputable def liftReflexiveRelationSnd :
    hT.liftReflexiveRelation A r₀ r₁ e he₀ he₁ hjm ⟶ A where
  f := r₁
  h := (hT.liftReflexiveRelationMap_r₁ A r₀ r₁ e he₀ he₁ hjm).symm

attribute [grind =] liftReflexiveRelationSnd_f

/-- Definitional unfolding of `liftReflexiveRelationSnd`. -/
lemma liftReflexiveRelationSnd_def : hT.liftReflexiveRelationSnd A r₀ r₁ e he₀ he₁ hjm =
    { f := r₁, h := (hT.liftReflexiveRelationMap_r₁ A r₀ r₁ e he₀ he₁ hjm).symm } := rfl

/-- The reflexivity section `e` lifted to a `T`-algebra morphism from `A` to
`liftReflexiveRelation`. -/
@[simps] noncomputable def liftReflexiveRelationRefl :
    A ⟶ hT.liftReflexiveRelation A r₀ r₁ e he₀ he₁ hjm where
  f := e
  h := hT.liftReflexiveRelationMap_refl A r₀ r₁ e he₀ he₁ hjm

attribute [grind =] liftReflexiveRelationRefl_f

/-- Definitional unfolding of `liftReflexiveRelationRefl`. -/
lemma liftReflexiveRelationRefl_def : hT.liftReflexiveRelationRefl A r₀ r₁ e he₀ he₁ hjm =
    { f := e, h := hT.liftReflexiveRelationMap_refl A r₀ r₁ e he₀ he₁ hjm } := rfl

include hT A r₀ r₁ e he₀ he₁ hjm in
/-- Janelidze's unique algebra lifting theorem for reflexive relations: for an essentially nullary
monad `T` and a `T`-algebra `A` admitting `A.A ⨯ A.A`, every jointly monic reflexive relation
`(R, r₀, r₁, e)` on `A.A` admits a unique compatible `T`-algebra structure making `r₀`, `r₁`, and
`e` algebra morphisms. -/
theorem existsUnique_algebra_of_reflexiveRelation :
    ∃! ρ : T.obj R ⟶ R,
      (T.η.app R ≫ ρ = 𝟙 R ∧ T.μ.app R ≫ ρ = T.map ρ ≫ ρ) ∧
        T.map r₀ ≫ A.a = ρ ≫ r₀ ∧ T.map r₁ ≫ A.a = ρ ≫ r₁ ∧ T.map e ≫ ρ = A.a ≫ e := by
  let RAlg := hT.liftReflexiveRelation A r₀ r₁ e he₀ he₁ hjm
  let r₀Hom := hT.liftReflexiveRelationFst A r₀ r₁ e he₀ he₁ hjm
  let r₁Hom := hT.liftReflexiveRelationSnd A r₀ r₁ e he₀ he₁ hjm
  let eHom := hT.liftReflexiveRelationRefl A r₀ r₁ e he₀ he₁ hjm
  refine ⟨hT.liftReflexiveRelationMap A r₀ r₁ e he₀ he₁ hjm,
    ⟨⟨RAlg.unit, RAlg.assoc⟩, r₀Hom.h, r₁Hom.h, eHom.h⟩, fun ρ ⟨_, hρ₀, hρ₁, _⟩ ↦
      hT.liftReflexiveRelation_unique A r₀ r₁ e he₀ he₁ hjm ρ hρ₀ hρ₁⟩

end WithRel

/-- Variant of `existsUnique_algebra_of_reflexiveRelation` assuming `Mono (prod.lift r₀ r₁)` in
place of explicit joint monicity. -/
theorem existsUnique_algebra_of_mono_prodLift (hT : T.IsEssentiallyNullary) (A : T.Algebra)
    [HasBinaryProduct A.A A.A] {R : C} (r₀ r₁ : R ⟶ A.A) (e : A.A ⟶ R)
    (he₀ : e ≫ r₀ = 𝟙 A.A) (he₁ : e ≫ r₁ = 𝟙 A.A) [Mono (prod.lift r₀ r₁)] :
    ∃! ρ : T.obj R ⟶ R,
      (T.η.app R ≫ ρ = 𝟙 R ∧ T.μ.app R ≫ ρ = T.map ρ ≫ ρ) ∧
        T.map r₀ ≫ A.a = ρ ≫ r₀ ∧ T.map r₁ ≫ A.a = ρ ≫ r₁ ∧ T.map e ≫ ρ = A.a ≫ e :=
  hT.existsUnique_algebra_of_reflexiveRelation A r₀ r₁ e he₀ he₁ fun h₀ h₁ ↦
    (cancel_mono (prod.lift r₀ r₁)).mp <| prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst, h₀])
      (by rw [Category.assoc, prod.lift_snd, Category.assoc, prod.lift_snd, h₁])

end WithCoproducts
end Monad.IsEssentiallyNullary
end ReflexiveRelationLifting

section VitaleRegularityAndProtomodularity
universe v v₁ v₂ u u₁ u₂

namespace Monad
variable {C : Type u} [Category.{v} C]

private lemma hasFiniteLimits_algebra [HasFiniteLimits C] (T : Monad C) :
    HasFiniteLimits T.Algebra := by
  let : CreatesFiniteLimits T.forget := ⟨fun _ _ _ ↦ inferInstance⟩
  exact hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits T.forget

private lemma exists_algebra_regularEpi_mono_factorisation [Regular C] {T : Monad C}
    (hT : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f))
    {A B : T.Algebra} (f : A ⟶ B) :
    ∃ (IAlg : T.Algebra) (eA : A ⟶ IAlg) (mA : IAlg ⟶ B),
      IsRegularEpi eA.f ∧ Mono mA ∧ eA ≫ mA = f := by
  let fac := Regular.strongEpiMonoFactorisation f.f
  have hTe : IsRegularEpi (T.map fac.e) := hT fac.e inferInstance
  have : StrongEpi (T.map fac.e) := inferInstance
  have : Mono fac.m := inferInstance
  have hsq : CommSq (A.a ≫ fac.e) (T.map fac.e) fac.m (T.map fac.m ≫ B.a) :=
    ⟨by rw [Category.assoc, fac.fac, ← f.h, ← T.map_comp_assoc, fac.fac]⟩
  let aI : T.obj fac.I ⟶ fac.I := hsq.lift
  have haI_e : T.map fac.e ≫ aI = A.a ≫ fac.e := hsq.fac_left
  have haI_m : aI ≫ fac.m = T.map fac.m ≫ B.a := hsq.fac_right
  let IAlg : T.Algebra :=
    { A := fac.I, a := aI
      unit := (cancel_mono fac.m).mp (by
        rw [Category.assoc, haI_m, ← Category.assoc, ← T.unit_naturality, Category.assoc,
          B.unit, comp_id]; exact (id_comp fac.m).symm)
      assoc := (cancel_mono fac.m).mp (by
        rw [Category.assoc, haI_m, ← T.mu_naturality_assoc, B.assoc, ← T.map_comp_assoc,
          Category.assoc, haI_m, ← T.map_comp_assoc, haI_m]) }
  exact ⟨IAlg, { f := fac.e, h := haI_e }, { f := fac.m, h := haI_m.symm },
    inferInstanceAs (IsRegularEpi fac.e),
    T.forget.mono_of_mono_map (inferInstanceAs (Mono fac.m)), Monad.Algebra.Hom.ext fac.fac⟩

/-- In `T.Algebra` over a regular category `C`, whenever `T` preserves regular epimorphisms, a
morphism of `T`-algebras is a regular epimorphism iff its underlying morphism in `C` is one. -/
theorem isRegularEpi_algebra_iff [Regular C] {T : Monad C}
    (hT : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f))
    {A B : T.Algebra} (f : A ⟶ B) : IsRegularEpi f ↔ IsRegularEpi f.f := by
  have : HasFiniteLimits T.Algebra := hasFiniteLimits_algebra T
  constructor
  · rintro ⟨⟨rf⟩⟩
    obtain ⟨IAlg, eA, mA, heF, hmA, hfac⟩ := exists_algebra_regularEpi_mono_factorisation hT f
    have hw : rf.left ≫ eA = rf.right ≫ eA :=
      (cancel_mono mA).mp (by rw [Category.assoc, Category.assoc, hfac, rf.w])
    let lA : B ⟶ IAlg := rf.isColimit.desc (Cofork.ofπ eA hw)
    have hfl : f ≫ lA = eA := Cofork.IsColimit.π_desc rf.isColimit
    have : Epi f := rf.epi
    have hlm : lA ≫ mA = 𝟙 B := (cancel_epi f).mp (by rw [← Category.assoc, hfl, hfac, comp_id])
    have hml : mA ≫ lA = 𝟙 IAlg :=
      (cancel_mono mA).mp (by rw [Category.assoc, hlm, comp_id, id_comp])
    exact ⟨⟨RegularEpi.ofArrowIso
      (Arrow.isoMk (Iso.refl A.A)
        { hom := mA.f, inv := lA.f, hom_inv_id := congrArg Monad.Algebra.Hom.f hml
          inv_hom_id := congrArg Monad.Algebra.Hom.f hlm }
        ((id_comp f.f).trans (congrArg Monad.Algebra.Hom.f hfac).symm)) heF.getStruct⟩⟩
  · intro hf
    have : IsRegularEpi f.f := hf
    have : Epi f.f := (IsRegularEpi.getStruct f.f).epi
    have hTf : IsRegularEpi (T.map f.f) := hT f.f hf
    have : Epi (T.map f.f) := (IsRegularEpi.getStruct (T.map f.f)).epi
    let k₁ := pullback.fst f f; let k₂ := pullback.snd f f
    have hkC : IsPullback k₁.f k₂.f f.f f.f := (IsPullback.of_hasPullback f f).map T.forget
    let hcC : IsColimit (Cofork.ofπ f.f hkC.w) :=
      (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct f.f)).isColimitCoforkOfIsPullback hkC
    have hcond (s : Cofork k₁ k₂) : k₁.f ≫ s.π.f = k₂.f ≫ s.π.f :=
      congrArg Monad.Algebra.Hom.f s.condition
    have hfac (s : Cofork k₁ k₂) : f.f ≫ hcC.desc (Cofork.ofπ s.π.f (hcond s)) = s.π.f :=
      Cofork.IsColimit.π_desc hcC
    exact ⟨⟨{
      W := Limits.pullback f f, left := k₁, right := k₂, w := pullback.condition
      isColimit := Cofork.IsColimit.mk _
        (fun s ↦
          let d : B.A ⟶ s.pt.A := hcC.desc (Cofork.ofπ s.π.f (hcond s))
          { f := d
            h := (cancel_epi (T.map f.f)).mp (by
              have hd : f.f ≫ d = s.π.f := hfac s
              rw [← T.map_comp_assoc, hd, s.π.h, ← hd, ← Category.assoc, ← f.h, Category.assoc]
              rfl) })
        (fun s ↦ Monad.Algebra.Hom.ext (hfac s))
        (fun s m hm ↦ Monad.Algebra.Hom.ext <| (cancel_epi f.f).mp <|
          (congrArg Monad.Algebra.Hom.f hm).trans (hfac s).symm) }⟩⟩

/-- **Vitale's Regularity Theorem**: if `C` is a regular category and `T : Monad C` preserves
regular epimorphisms, then the Eilenberg--Moore category `T.Algebra` is regular. -/
theorem regularAlgebraOfPreservesRegularEpi [Regular C] {T : Monad C}
    (hT : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) :
    Regular T.Algebra := by
  have : HasFiniteLimits T.Algebra := hasFiniteLimits_algebra T
  exact
    { hasCoequalizer_of_isKernelPair := fun {_ _ _ f g₁ g₂} hkp ↦ by
        obtain ⟨_, eA, mA, heF, _, hfac⟩ := exists_algebra_regularEpi_mono_factorisation hT f
        have : IsRegularEpi eA := (isRegularEpi_algebra_iff hT eA).mpr heF
        have hke : IsKernelPair eA g₁ g₂ :=
          IsKernelPair.cancel_right_of_mono (by rwa [hfac] : IsKernelPair (eA ≫ mA) g₁ g₂)
        exact ⟨⟨⟨Cofork.ofπ eA hke.w, hke.toCoequalizer'⟩⟩⟩
      regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ f _ b} hpb hreg ↦ by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_algebra_iff hT] at hreg ⊢
        exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback
          (hpb.map T.forget) hreg⟩ }

/-- Whenever `C` has pullbacks, the Eilenberg--Moore category `T.Algebra` has pullbacks. -/
instance hasPullbacksAlgebra [HasPullbacks C] (T : Monad C) : HasPullbacks T.Algebra :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape T.forget

/-- The Eilenberg--Moore category `T.Algebra` of a monad on a Bourn-protomodular category with
pullbacks is Bourn-protomodular. -/
theorem isBournProtomodular_algebra [HasPullbacks C] (hC : IsBournProtomodular C) (T : Monad C) :
    IsBournProtomodular T.Algebra :=
  IsBournProtomodular.of_reflectsIsomorphisms T.forget hC

end Monad

private lemma isRegularEpi_map_of_equivalence {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B) [F.IsEquivalence]
    {X Y : A} {f : X ⟶ Y} (hf : IsRegularEpi f) : IsRegularEpi (F.map f) := by
  rcases hf with ⟨⟨rf⟩⟩
  let hc := isColimitOfPreserves F rf.isColimit
  let mkCocone (s : Cofork (F.map rf.left) (F.map rf.right)) :
      Cocone (parallelPair rf.left rf.right ⋙ F) :=
    { pt := s.pt
      ι := { app := fun | .zero => F.map rf.left ≫ s.π | .one => s.π
             naturality j₁ j₂ g := by cases j₁ <;> cases j₂ <;> cases g <;> simp [s.condition] } }
  have : Epi f := rf.epi; have : Epi (F.map f) := inferInstance
  exact ⟨⟨{
    W := F.obj rf.W, left := F.map rf.left, right := F.map rf.right
    w := by rw [← F.map_comp, ← F.map_comp, rf.w]
    isColimit := Cofork.IsColimit.mk _ (fun s ↦ hc.desc (mkCocone s))
      (fun s ↦ by simpa [mkCocone] using hc.fac (mkCocone s) .one)
      (fun s m hm ↦ (cancel_epi (F.map f)).mp (hm.trans (by
        simpa [mkCocone] using (hc.fac (mkCocone s) .one).symm))) }⟩⟩

private lemma isRegularEpi_iff_map_equivalence {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (e : A ≌ B) {X Y : A} (f : X ⟶ Y) :
    IsRegularEpi f ↔ IsRegularEpi (e.functor.map f) :=
  ⟨isRegularEpi_map_of_equivalence e.functor, fun hf ↦
    ⟨⟨RegularEpi.ofArrowIso
      (Arrow.isoMk (e.unitIso.app X).symm (e.unitIso.app Y).symm (by
        change e.unitIso.inv.app X ≫ f = e.inverse.map (e.functor.map f) ≫ e.unitIso.inv.app Y
        exact (e.unitIso.inv.naturality f).symm))
      (isRegularEpi_map_of_equivalence e.inverse hf).getStruct⟩⟩⟩

/-- Transfer of `Regular` across an equivalence of categories `e : A ≌ B`. -/
theorem Regular.of_equivalence {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] [Regular B] (e : A ≌ B) : Regular A := by
  have : HasFiniteLimits A := ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact
    { hasCoequalizer_of_isKernelPair := fun {_ _ _ f g₁ g₂} hkp ↦ by
        have : HasCoequalizer (e.functor.map g₁) (e.functor.map g₂) :=
          Regular.hasCoequalizer_of_isKernelPair (hkp.map e.functor)
        let πB := coequalizer.π (e.functor.map g₁) (e.functor.map g₂)
        let hcol := isColimitOfPreserves e.inverse
          (colimit.isColimit (parallelPair (e.functor.map g₁) (e.functor.map g₂)))
        let πA := e.unitIso.hom.app _ ≫ e.inverse.map πB
        have hnat₁ : g₁ ≫ e.unitIso.hom.app _ =
            e.unitIso.hom.app _ ≫ e.inverse.map (e.functor.map g₁) := e.unitIso.hom.naturality g₁
        have hnat₂ : g₂ ≫ e.unitIso.hom.app _ =
            e.unitIso.hom.app _ ≫ e.inverse.map (e.functor.map g₂) := e.unitIso.hom.naturality g₂
        have hw : g₁ ≫ πA = g₂ ≫ πA := by
          dsimp [πA]
          rw [← Category.assoc, hnat₁, Category.assoc, ← e.inverse.map_comp, ← Category.assoc g₂,
            hnat₂, Category.assoc, ← e.inverse.map_comp, coequalizer.condition]
        let mkC (s : Cofork g₁ g₂) :
            Cocone (parallelPair (e.functor.map g₁) (e.functor.map g₂) ⋙ e.inverse) :=
          { pt := s.pt
            ι :=
              { app := fun | .zero => e.unitIso.inv.app _ ≫ g₁ ≫ s.π
                           | .one => e.unitIso.inv.app _ ≫ s.π
                naturality j₁ j₂ u := by
                  cases j₁ <;> cases j₂ <;> cases u
                  · simp
                  · have hn : e.inverse.map (e.functor.map g₁) ≫ e.unitIso.inv.app _ =
                        e.unitIso.inv.app _ ≫ g₁ := e.unitIso.inv.naturality g₁
                    dsimp; rw [comp_id, ← Category.assoc, hn, Category.assoc]
                  · have hn : e.inverse.map (e.functor.map g₂) ≫ e.unitIso.inv.app _ =
                        e.unitIso.inv.app _ ≫ g₂ := e.unitIso.inv.naturality g₂
                    dsimp; rw [comp_id, ← Category.assoc, hn, Category.assoc, s.condition]
                  · simp } }
        exact ⟨⟨⟨Cofork.ofπ πA hw, Cofork.IsColimit.mk _ (fun s ↦ hcol.desc (mkC s))
          (fun s ↦ by
            have hfac : e.inverse.map πB ≫ hcol.desc (mkC s) = e.unitIso.inv.app _ ≫ s.π := by
              simpa [mkC, πB] using hcol.fac (mkC s) .one
            dsimp [πA]; rw [Category.assoc, hfac, Iso.hom_inv_id_app_assoc])
          (fun s m hm ↦ by
            have : Epi (e.inverse.map πB) := inferInstance
            refine (cancel_epi (e.inverse.map πB)).mp ?_
            have hfac : e.inverse.map πB ≫ hcol.desc (mkC s) = e.unitIso.inv.app _ ≫ s.π := by
              simpa [mkC, πB] using hcol.fac (mkC s) .one
            have hm' : e.unitIso.hom.app _ ≫ e.inverse.map πB ≫ m = s.π := by
              simpa [πA, Category.assoc] using hm
            rw [hfac, ← Iso.inv_hom_id_app_assoc e.unitIso _ (e.inverse.map πB ≫ m), hm'])⟩⟩⟩
      regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ f _ b} hpb hreg ↦ by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff_map_equivalence e] at hreg ⊢
        exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback
          (hpb.map e.functor) hreg⟩ }

/-- If `U : A ⥤ X` is a monadic right adjoint into a regular category `X` whose induced monad
preserves regular epimorphisms, then `A` is a regular category. -/
theorem regularOfMonadicRightAdjoint {A : Type u₁} [Category.{v₁} A]
    {X : Type u₂} [Category.{v₂} X] [Regular X] (U : A ⥤ X) [MonadicRightAdjoint U]
    (hReg : ∀ ⦃Y Z : X⦄ (g : Y ⟶ Z),
      IsRegularEpi g → IsRegularEpi ((monadicAdjunction U).toMonad.map g)) : Regular A := by
  have : Regular (monadicAdjunction U).toMonad.Algebra :=
    Monad.regularAlgebraOfPreservesRegularEpi hReg
  exact Regular.of_equivalence (Monad.comparison (monadicAdjunction U)).asEquivalence

/-- Every monadic right adjoint between categories with pullbacks reflects Bourn
protomodularity. -/
theorem isBournProtomodular_of_monadicRightAdjoint {A : Type u₁} [Category.{v₁} A]
    {X : Type u₂} [Category.{v₂} X] [HasPullbacks A] [HasPullbacks X]
    (U : A ⥤ X) [MonadicRightAdjoint U] (hX : IsBournProtomodular X) :
    IsBournProtomodular A := by
  have : U.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (Monad.comparisonForget (monadicAdjunction U))
  exact IsBournProtomodular.of_reflectsIsomorphisms U hX

end VitaleRegularityAndProtomodularity

section SeparatingWitnesses
namespace Monad

/-- The constant terminal monad `X ↦ PUnit` on `Type 0`. -/
@[simps! obj η_app μ_app]
def constPUnitMonad : Monad (Type 0) where
  toFunctor := (Functor.const (Type 0)).obj PUnit
  η := { app _ := ↾fun _ ↦ PUnit.unit }
  μ := { app _ := 𝟙 PUnit }

attribute [grind =] constPUnitMonad_obj constPUnitMonad_η_app constPUnitMonad_μ_app

/-- Definitional characterization of `constPUnitMonad` on objects. -/
lemma constPUnitMonad_def :
    (constPUnitMonad : Type 0 ⥤ Type 0) = (Functor.const (Type 0)).obj PUnit := rfl

/-- `constPUnitMonad` is essentially nullary: every comparison map `PUnit ⨿ X ⟶ PUnit` is a split
epimorphism with section `coprod.inl`. -/
theorem isEssentiallyNullary_constPUnitMonad : constPUnitMonad.IsEssentiallyNullary := fun X ↦ by
  have : IsSplitEpi (constPUnitMonad.coprodComparison X) :=
    ⟨⟨{ section_ := (coprod.inl : constPUnitMonad.obj (⊥_ Type 0) ⟶
          constPUnitMonad.obj (⊥_ Type 0) ⨿ X)
        id := by ext ⟨⟩; rfl }⟩⟩
  infer_instance

/-- `constPUnitMonad` is not nullary, witnessed at the nontrivial type `Bool`. -/
theorem not_isNullary_constPUnitMonad : ¬ constPUnitMonad.IsNullary := fun hNull ↦ by
  have : IsIso (constPUnitMonad.coprodComparison Bool) := hNull Bool
  let t : PUnit ⟶ Bool := ↾fun _ ↦ true
  let f : PUnit ⟶ Bool := ↾fun _ ↦ false
  let i : Bool ⟶ constPUnitMonad.obj (⊥_ Type 0) ⨿ Bool := coprod.inr
  let d : constPUnitMonad.obj (⊥_ Type 0) ⨿ Bool ⟶ Bool :=
    coprod.desc (↾fun _ : PUnit ↦ false) (𝟙 Bool)
  have hEq : t ≫ i = f ≫ i := (cancel_mono (constPUnitMonad.coprodComparison Bool)).mp (by ext; rfl)
  have htf : t = f := by
    calc t = (t ≫ i) ≫ d := by rw [Category.assoc, coprod.inr_desc, comp_id]
      _ = (f ≫ i) ≫ d := by rw [hEq]
      _ = f := by rw [Category.assoc, coprod.inr_desc, comp_id]
  exact Bool.false_ne_true (types_congr_hom htf PUnit.unit).symm

/-- `constPUnitMonad` is not cartesian, witnessed by `PUnit ⟶ Bool` sending `unit` to `true`. -/
theorem not_isCartesianMonad_constPUnitMonad : ¬ IsCartesianMonad constPUnitMonad := fun hCart ↦ by
  let f : PUnit ⟶ Bool := ↾fun _ ↦ true
  have hpb := hCart.isPullback_η f
  have hSnd : hpb.lift (𝟙 PUnit) (↾fun _ ↦ false) (by ext; rfl) ≫ f = ↾fun _ ↦ false :=
    hpb.lift_snd _ _ _
  exact Bool.false_ne_true (types_congr_hom hSnd PUnit.unit).symm

/-- The diagonal/pair monad `X ↦ X × X` on `Type 0` with unit `x ↦ (x, x)` and multiplication
`((a, _), (_, d)) ↦ (a, d)`. -/
@[simps! obj map η_app μ_app]
def diagPairMonad : Monad (Type 0) where
  toFunctor :=
    { obj X := X × X
      map {X Y} f := ↾fun p ↦ (f p.1, f p.2)
      map_id _ := by ext ⟨_, _⟩ <;> rfl
      map_comp _ _ := by ext ⟨_, _⟩ <;> rfl }
  η := { app X := ↾fun x ↦ (x, x), naturality _ _ _ := by ext _ <;> rfl }
  μ := { app X := ↾fun p ↦ (p.1.1, p.2.2), naturality _ _ _ := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> rfl }
  assoc _ := by ext ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ <;> rfl
  left_unit _ := by ext ⟨_, _⟩ <;> rfl
  right_unit _ := by ext ⟨_, _⟩ <;> rfl

attribute [grind =] diagPairMonad_obj diagPairMonad_map diagPairMonad_η_app diagPairMonad_μ_app

/-- On morphisms, `diagPairMonad.map f` acts componentwise on pairs. -/
lemma diagPairMonad_map_apply {X Y : Type 0} (f : X ⟶ Y) (p : X × X) :
    diagPairMonad.map f p = (f p.1, f p.2) := rfl

/-- The unit of `diagPairMonad` is the diagonal map `x ↦ (x, x)`. -/
lemma diagPairMonad_η_app_apply (X : Type 0) (x : X) :
    diagPairMonad.η.app X x = (x, x) := rfl

/-- The multiplication of `diagPairMonad` maps `((a, _), (_, d))` to `(a, d)`. -/
lemma diagPairMonad_μ_app_apply (X : Type 0) (p : (X × X) × (X × X)) :
    diagPairMonad.μ.app X p = (p.1.1, p.2.2) := rfl

/-- Definitional characterization of `diagPairMonad` on objects and unit. -/
lemma diagPairMonad_def (X : Type 0) :
    diagPairMonad.obj X = (X × X) ∧ (∀ x : X, diagPairMonad.η.app X x = (x, x)) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- `diagPairMonad` is not essentially nullary: at `Bool`, `(true, false)` is separated from the
image of `diagPairMonad.coprodComparison Bool`. -/
theorem not_isEssentiallyNullary_diagPairMonad :
    ¬ diagPairMonad.IsEssentiallyNullary := fun hEN ↦ by
  have : Epi (diagPairMonad.coprodComparison Bool) := (hEN Bool).epi
  let g₁ : diagPairMonad.obj Bool ⟶ Bool := ↾fun p ↦ p.1 == p.2
  let g₂ : diagPairMonad.obj Bool ⟶ Bool := ↾fun _ ↦ true
  have heq : diagPairMonad.coprodComparison Bool ≫ g₁ =
      diagPairMonad.coprodComparison Bool ≫ g₂ := by
    refine coprod.hom_ext ?_ ?_
    · rw [inl_coprodComparison_assoc, inl_coprodComparison_assoc]
      ext p; exact (Types.initialIso.hom p.1).elim
    · rw [inr_coprodComparison_assoc, inr_coprodComparison_assoc]
      ext b; cases b <;> rfl
  exact Bool.false_ne_true
    (types_congr_hom ((cancel_epi (diagPairMonad.coprodComparison Bool)).mp heq) (true, false))

/-- `diagPairMonad` is not nullary. -/
theorem not_isNullary_diagPairMonad : ¬ diagPairMonad.IsNullary := fun hNull ↦
  not_isEssentiallyNullary_diagPairMonad hNull.isEssentiallyNullary

/-- Positive non-vacuity witness on `Type 0`: there exists a cartesian, nullary, and essentially
nullary monad. -/
theorem exists_isCartesianMonad_isNullary_type :
    ∃ T : Monad (Type 0), IsCartesianMonad T ∧ T.IsNullary ∧ T.IsEssentiallyNullary :=
  ⟨Monad.id (Type 0), isCartesianMonad_id (Type 0), isNullary_id, isEssentiallyNullary_id⟩

/-- Separating witness on `Type 0`: an essentially nullary monad that is not nullary. -/
theorem exists_isEssentiallyNullary_not_isNullary_type :
    ∃ T : Monad (Type 0), T.IsEssentiallyNullary ∧ ¬ T.IsNullary :=
  ⟨constPUnitMonad, isEssentiallyNullary_constPUnitMonad, not_isNullary_constPUnitMonad⟩

/-- Negative non-vacuity witness on `Type 0`: there exists a non-cartesian monad. -/
theorem exists_not_isCartesianMonad_type : ∃ T : Monad (Type 0), ¬ IsCartesianMonad T :=
  ⟨constPUnitMonad, not_isCartesianMonad_constPUnitMonad⟩

/-- Negative non-vacuity witness on `Type 0`: there exists a non-essentially-nullary monad. -/
theorem exists_not_isEssentiallyNullary_type : ∃ T : Monad (Type 0), ¬ T.IsEssentiallyNullary :=
  ⟨diagPairMonad, not_isEssentiallyNullary_diagPairMonad⟩

end Monad
end SeparatingWitnesses

end CategoryTheory
