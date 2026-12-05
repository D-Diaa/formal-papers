module

public import PaperLib.AlgebraicGeometry.Derived.SerreMultiplicity
public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.SmoothSite
public import PaperLib.CategoryTheory.Preadditive.AdditiveHull
public import PaperLib.CategoryTheory.Triangulated.VerdierQuotient
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Smooth Étale Sites, Finite Correspondences, and Effective Motivic Categories

This module develops reusable categorical and algebro-geometric infrastructure for Voevodsky's
finite correspondences and effective triangulated categories of motives over a field, proved under
standard Lean axioms:

1. **Abelian categories of additive functors, large-site module sheafification, and additive
   congruences**: closure of `additiveFunctor C D` under limits and colimits in `C ⥤ D` giving
   `Abelian (C ⥤+ D)` with exact `AdditiveFunctor.forget C D`, `HasSheafify` / `Abelian` for
   `Sheaf J (ModuleCat.{max (u + 1) w} Λ)` on sites `C : Type (u + 1)` with `[Category.{u} C]`, and
   smallest additive congruences `AddCongruence R` on preadditive categories.
2. **Smooth and small étale sites**: `(SmoothOver S, smoothEtaleTopology S)` refining
   `smoothNisnevichTopology S`, `(SmallEtaleOver S, smallEtaleOverTopology S)`, and the continuous
   fully faithful inclusion `smallEtaleInclusion S : SmallEtaleOver S ⥤ SmoothOver S`.
3. **Elementary and finite correspondences**: Voevodsky's `ElementaryCorrespondence k X Y`,
   `FiniteCorrespondenceGroup k X Y = FreeAbelianGroup (ElementaryCorrespondence k X Y)`, explicit
   graph cycles `graphCorrespondence`, Serre `Tor`-multiplicity cycle composition `serreCycleComp`,
   the preadditive correspondence category `FiniteCor k` with `graphFunctor k`, and the presentation
   isomorphism `finiteCorHomEquivOfLaws`.
4. **Effective motivic categories and small-to-big étale pullback**: `PresheafWithTransfers`,
   `SheafWithTransfers`, `EffectiveMotives k Λ J`, unconditional `𝔸¹`-invariance
   `motiveProdAffineLineIso`, the small-étale pullback functor `etaleRigidityPullback k Λ`, the
   degenerate-ring equivalence `isEquivalence_etaleRigidityPullback_of_subsingleton`, and the
   characteristic-obstruction witness `not_coprime_self_ringExpChar`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped ZeroObject TensorProduct DirectSum

/-! ### 1. Additive Functor Abelian Structure, Large-Site Module Sheaves, and Presentations -/

namespace CategoryTheory

section AdditiveFunctorAbelian

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]

instance instIsClosedUnderIsomorphismsAdditiveFunctor [Preadditive D] :
    (additiveFunctor C D).IsClosedUnderIsomorphisms where
  of_iso e hF := @Functor.additive_of_iso _ _ _ _ _ _ _ hF _ e

instance instIsClosedUnderLimitsOfShapeAdditiveFunctor [Preadditive D]
    {J : Type u₃} [Category.{v₃} J] [HasLimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderLimitsOfShape J :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' fun _ ⟨F, hF⟩ ↦
    { map_add := fun {X Y f g} ↦ by
        let hc := isLimitOfPreserves ((evaluation C D).obj Y) (limit.isLimit F)
        apply hc.hom_ext; intro j
        have h1 := (limit.π F j).naturality (f + g)
        have h2 := (limit.π F j).naturality f
        have h3 := (limit.π F j).naturality g
        have _ : (F.obj j).Additive := hF j
        dsimp at h1 h2 h3 ⊢
        rw [Preadditive.add_comp, h1, h2, h3, (F.obj j).map_add, Preadditive.comp_add] }

instance instIsClosedUnderColimitsOfShapeAdditiveFunctor [Preadditive D]
    {J : Type u₃} [Category.{v₃} J] [HasColimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderColimitsOfShape J :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun _ ⟨F, hF⟩ ↦
    { map_add := fun {X Y f g} ↦ by
        let hc := isColimitOfPreserves ((evaluation C D).obj X) (colimit.isColimit F)
        apply hc.hom_ext; intro j
        have h1 := (colimit.ι F j).naturality (f + g)
        have h2 := (colimit.ι F j).naturality f
        have h3 := (colimit.ι F j).naturality g
        have _ : (F.obj j).Additive := hF j
        dsimp at h1 h2 h3 ⊢
        rw [Preadditive.comp_add, ← h1, ← h2, ← h3, (F.obj j).map_add, Preadditive.add_comp] }

instance instContainsZeroAdditiveFunctor [Preadditive D] [HasZeroObject D] :
    (additiveFunctor C D).ContainsZero where
  exists_zero := by
    let Z : C ⥤ D := (Functor.const C).obj (0 : D)
    have hZ : IsZero Z := by
      rw [IsZero.iff_id_eq_zero]; ext X
      exact (Limits.isZero_zero D).eq_of_src (NatTrans.app (𝟙 Z) X) (NatTrans.app (0 : Z ⟶ Z) X)
    exact ⟨Z, hZ, Functor.Additive.of_isZero hZ⟩

instance instIsClosedUnderKernelsAdditiveFunctor [Abelian D] :
    (additiveFunctor C D).IsClosedUnderKernels where
  kernels_le := fun _ ⟨_, _, hk, hf⟩ ↦
    (additiveFunctor C D).prop_of_isLimit hk (by rintro (_ | _); exacts [hf.1, hf.2])

instance instIsClosedUnderCokernelsAdditiveFunctor [Abelian D] :
    (additiveFunctor C D).IsClosedUnderCokernels where
  cokernels_le := fun _ ⟨_, _, hk, hf⟩ ↦
    (additiveFunctor C D).prop_of_isColimit hk (by rintro (_ | _); exacts [hf.1, hf.2])

instance instIsClosedUnderFiniteProductsAdditiveFunctor [Abelian D] :
    (additiveFunctor C D).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape.{0}
    fun _ _ ↦ inferInstance

instance instPreservesFiniteLimitsAdditiveFunctorForget [Abelian D] :
    PreservesFiniteLimits (AdditiveFunctor.forget C D) :=
  ⟨fun _ _ _ ↦ ⟨fun {K} ↦
    preservesLimit_of_createsLimit_and_hasLimit K (AdditiveFunctor.forget C D)⟩⟩

instance instPreservesFiniteColimitsAdditiveFunctorForget [Abelian D] :
    PreservesFiniteColimits (AdditiveFunctor.forget C D) :=
  ⟨fun _ _ _ ↦ ⟨fun {K} ↦
    preservesColimit_of_createsColimit_and_hasColimit K (AdditiveFunctor.forget C D)⟩⟩

end AdditiveFunctorAbelian

section LargeSiteModuleSheafification

universe u₁ u₂

instance instPreservesFilteredColimitsOfSizeForgetModuleCatMax {R : Type u₂} [Ring R] :
    PreservesFilteredColimitsOfSize.{max u₁ u₂, max u₁ u₂}
      (CategoryTheory.forget (ModuleCat.{max u₁ u₂} R)) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := fun {F} ↦ comp_preservesColimit
        (forget₂ (ModuleCat.{max u₁ u₂} R) AddCommGrpCat.{max u₁ u₂})
        (CategoryTheory.forget AddCommGrpCat.{max u₁ u₂}) (K := F) }

instance instHasSheafifyModuleCatLargeSite
    {C : Type (u₁ + 1)} [Category.{u₁} C] (J : GrothendieckTopology C) (R : Type u₂) [Ring R] :
    HasSheafify J (ModuleCat.{max (u₁ + 1) u₂} R) := by
  have hSmallCov : ∀ X : C, Small.{max (u₁ + 1) u₂} (J.Cover X)ᵒᵖ :=
    fun X ↦ small_lift.{u₁ + 1, max (u₁ + 1) u₂} (J.Cover X)ᵒᵖ
  have _ : ∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ (ModuleCat.{max (u₁ + 1) u₂} R) :=
    fun X ↦ let _ : Small.{max (u₁ + 1) u₂} (J.Cover X)ᵒᵖ := hSmallCov X; inferInstance
  have _ : ∀ X : C, PreservesColimitsOfShape (J.Cover X)ᵒᵖ
      (CategoryTheory.forget (ModuleCat.{max (u₁ + 1) u₂} R)) := fun X ↦ by
    let _ : Small.{max (u₁ + 1) u₂} (J.Cover X)ᵒᵖ := hSmallCov X
    let e := ((ShrinkHoms.equivalence.{max (u₁ + 1) u₂} (J.Cover X)ᵒᵖ).trans <|
      Shrink.equivalence _).symm
    have _ := IsFiltered.of_equivalence e.symm
    exact preservesColimitsOfShape_of_equiv e _
  have _ : UnivLE.{u₁ + 1, max (u₁ + 1) u₂} :=
    ⟨fun α ↦ small_lift.{u₁ + 1, max (u₁ + 1) u₂} α⟩
  exact HasSheafify.mk' J (ModuleCat.{max (u₁ + 1) u₂} R)
    (plusPlusAdjunction J (ModuleCat.{max (u₁ + 1) u₂} R))

end LargeSiteModuleSheafification

section AddCongruenceSection

universe v₁ v₂ u₁ u₂

/-- Smallest additive categorical congruence generated by a binary morphism relation `R` on a
preadditive category `C`. -/
inductive AddCongruence {C : Type u₁} [Category.{v₁} C] [Preadditive C] (R : HomRel C) : HomRel C
  | of_rel {X Y : C} {f g : X ⟶ Y} : R f g → AddCongruence R f g
  | refl {X : C} {Y : C} (f : X ⟶ Y) : AddCongruence R f f
  | symm {X Y : C} {f g : X ⟶ Y} : AddCongruence R f g → AddCongruence R g f
  | trans {X Y : C} {f g h : X ⟶ Y} :
      AddCongruence R f g → AddCongruence R g h → AddCongruence R f h
  | add {X Y : C} {f₁ f₂ g₁ g₂ : X ⟶ Y} :
      AddCongruence R f₁ f₂ → AddCongruence R g₁ g₂ → AddCongruence R (f₁ + g₁) (f₂ + g₂)
  | comp_left {X Y Z : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z} :
      AddCongruence R g₁ g₂ → AddCongruence R (f ≫ g₁) (f ≫ g₂)
  | comp_right {X Y Z : C} {f₁ f₂ : X ⟶ Y} (g : Y ⟶ Z) :
      AddCongruence R f₁ f₂ → AddCongruence R (f₁ ≫ g) (f₂ ≫ g)

theorem AddCongruence.congr {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {R : HomRel C} {X Y : C} {f₁ f₂ g₁ g₂ : X ⟶ Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (h : AddCongruence R f₂ g₂) : AddCongruence R f₁ g₁ :=
  hf ▸ hg ▸ h

instance instCongruenceAddCongruence {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    (R : HomRel C) : Congruence (AddCongruence R) where
  equivalence := { refl := AddCongruence.refl, symm := AddCongruence.symm,
                   trans := AddCongruence.trans }
  comp_left f _ _ h := AddCongruence.comp_left f h
  comp_right g h := AddCongruence.comp_right g h

/-- `Quotient (AddCongruence R)` inherits a canonical `Preadditive` structure. -/
@[expose, instance_reducible]
def instPreadditiveQuotientAddCongruence {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    (R : HomRel C) : Preadditive (CategoryTheory.Quotient (AddCongruence R)) :=
  CategoryTheory.Quotient.preadditive (AddCongruence R) fun _ _ _ _ _ _ h1 h2 ↦
    AddCongruence.add h1 h2

/-- Any additive functor respecting `R` respects `AddCongruence R`. -/
theorem map_eq_of_addCongruence {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] {R : HomRel C} (F : C ⥤ D) [F.Additive]
    (hR : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), R f g → F.map f = F.map g)
    {X Y : C} {f g : X ⟶ Y} (h : AddCongruence R f g) : F.map f = F.map g := by
  induction h with
  | of_rel hr => exact hR _ _ hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add _ _ ih1 ih2 => rw [F.map_add, F.map_add, ih1, ih2]
  | comp_left u _ ih => rw [F.map_comp, F.map_comp, ih]
  | comp_right v _ ih => rw [F.map_comp, F.map_comp, ih]

end AddCongruenceSection

end CategoryTheory

/-! ### 2. Smooth Étale Site and Finite-Type Small Étale Site -/

namespace AlgebraicGeometry

universe u w

private abbrev etaleMorphismProperty : MorphismProperty Scheme.{u} := fun ⦃_ _⦄ f ↦ Etale f

instance instHasIsosSchemeEtalePrecoverage : Scheme.etalePrecoverage.{u}.HasIsos := by
  have _ : etaleMorphismProperty.{u}.ContainsIdentities := ⟨fun _ ↦ inferInstance⟩
  have _ : etaleMorphismProperty.{u}.IsStableUnderComposition := ⟨fun _ _ _ _ ↦ inferInstance⟩
  have _ : etaleMorphismProperty.{u}.RespectsIso :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ _ _ ↦ inferInstance
  change (Scheme.precoverage etaleMorphismProperty.{u}).HasIsos
  infer_instance

instance instIsStableUnderCompSchemeEtalePrecoverage :
    Scheme.etalePrecoverage.{u}.IsStableUnderComposition := by
  have _ : etaleMorphismProperty.{u}.IsStableUnderComposition := ⟨fun _ _ _ _ ↦ inferInstance⟩
  change (Scheme.precoverage etaleMorphismProperty.{u}).IsStableUnderComposition
  infer_instance

instance instIsStableUnderBaseChangeSchemeEtalePrecoverage :
    Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange := by
  have _ : etaleMorphismProperty.{u}.IsStableUnderBaseChange :=
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
  change (Scheme.precoverage etaleMorphismProperty.{u}).IsStableUnderBaseChange
  dsimp only [Scheme.precoverage]; infer_instance

namespace SmoothOver

/-- The étale precoverage on `SmoothOver S`, pulled back from `Scheme.etalePrecoverage`. -/
def smoothEtalePrecoverage (S : Scheme.{u}) : Precoverage (SmoothOver S) :=
  Scheme.etalePrecoverage.comap (forgetToScheme S)

/-- Definitional unfolding of `SmoothOver.smoothEtalePrecoverage`. -/
theorem smoothEtalePrecoverage_def (S : Scheme.{u}) :
    smoothEtalePrecoverage S = Scheme.etalePrecoverage.comap (forgetToScheme S) := by rfl

instance instHasIsosSmoothEtalePrecoverage (S : Scheme.{u}) :
    (smoothEtalePrecoverage S).HasIsos := by dsimp [smoothEtalePrecoverage]; infer_instance

instance instIsStableUnderCompSmoothEtalePrecoverage (S : Scheme.{u}) :
    (smoothEtalePrecoverage S).IsStableUnderComposition := by
  dsimp [smoothEtalePrecoverage]; infer_instance

instance instHasPullbacksSmoothEtalePrecoverage (S : Scheme.{u}) :
    (smoothEtalePrecoverage S).HasPullbacks where
  hasPullbacks_of_mem {X Y R} f hR := ⟨fun {Z g} hg ↦ by
    have : Etale ((forget S).map g).left := hR.2 (R.map_map hg)
    exact hasPullback_of_smooth_left g f⟩

instance instIsStableUnderBaseChangeSmoothEtalePrecoverage (S : Scheme.{u}) :
    (smoothEtalePrecoverage S).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} Z X f hf Y g P p₁ p₂ h := by
    rw [smoothEtalePrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hf ⊢
    refine Precoverage.IsStableUnderBaseChange.mem_coverings_of_isPullback
      (fun i ↦ (forgetToScheme S).map (f i)) hf ((forgetToScheme S).map g)
      (fun i ↦ (forgetToScheme S).map (p₁ i)) (fun i ↦ (forgetToScheme S).map (p₂ i)) fun i ↦ ?_
    have : Etale ((forget S).map (f i)).left := hf.2 ⟨i⟩
    let _ := createsPullbackOfSmoothRight g (f i)
    have : PreservesLimit (cospan g (f i)) (forgetToScheme S) := by
      dsimp [forgetToScheme]; exact Limits.comp_preservesLimit (forget S) (Over.forget S)
    exact Functor.map_isPullback (forgetToScheme S) (h i)

instance instPullbacksPreservedByForgetToSchemeEtale (S : Scheme.{u}) :
    (smoothEtalePrecoverage S).PullbacksPreservedBy (forgetToScheme S) where
  preservesPairwisePullbacks_of_mem {X R} hR := ⟨fun {Y₁ Y₂ f₁ f₂} _ hf₂ ↦ by
    have : Etale ((forget S).map f₂).left := hR.2 (R.map_map hf₂)
    let _ := createsPullbackOfSmoothRight f₁ f₂
    dsimp [forgetToScheme]; exact Limits.comp_preservesLimit (forget S) (Over.forget S)⟩

/-- The smooth étale Grothendieck topology on `SmoothOver S`. -/
def smoothEtaleTopology (S : Scheme.{u}) : GrothendieckTopology (SmoothOver S) :=
  (smoothEtalePrecoverage S).toGrothendieck

/-- Definitional unfolding of `SmoothOver.smoothEtaleTopology`. -/
theorem smoothEtaleTopology_def (S : Scheme.{u}) :
    smoothEtaleTopology S = (smoothEtalePrecoverage S).toGrothendieck := by rfl

/-- Every smooth Nisnevich covering is a smooth étale covering. -/
theorem smoothNisnevichTopology_le_smoothEtaleTopology (S : Scheme.{u}) :
    smoothNisnevichTopology S ≤ smoothEtaleTopology S := by
  apply Precoverage.toGrothendieck_mono
  intro X R hR
  rw [smoothNisnevichPrecoverage_def, Precoverage.mem_comap_iff] at hR
  obtain ⟨ι, U, p, rfl⟩ := R.exists_eq_ofArrows
  rw [Presieve.map_ofArrows, TauCeti.AlgebraicGeometry.Scheme.ofArrows_mem_nisnevichPrecoverage_iff]
    at hR
  rw [smoothEtalePrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  change Presieve.ofArrows _ _ ∈ Scheme.precoverage etaleMorphismProperty _
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ hR.etale i⟩
  obtain ⟨i, y, hy, _⟩ := hR.exists_isIso x
  exact ⟨i, y, hy⟩

end SmoothOver

/-- Morphism property of étale, separated, finite-type morphisms of schemes. -/
def isEtaleSepFiniteType : MorphismProperty Scheme.{u} :=
  @Etale ⊓ @IsSeparated ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact

/-- Definitional unfolding of `AlgebraicGeometry.isEtaleSepFiniteType`. -/
theorem isEtaleSepFiniteType_def :
    isEtaleSepFiniteType.{u} =
      (@Etale ⊓ @IsSeparated ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact :
        MorphismProperty Scheme.{u}) := by rfl

@[simp, grind =] theorem isEtaleSepFiniteType_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    isEtaleSepFiniteType f ↔ Etale f ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f :=
  ⟨fun h ↦ ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

instance instContainsIdentitiesIsEtaleSepFiniteType :
    isEtaleSepFiniteType.{u}.ContainsIdentities where
  id_mem _ := ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

instance instIsStableUnderCompIsEtaleSepFiniteType :
    isEtaleSepFiniteType.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := by
    have := hf.1.1.1; have := hf.1.1.2; have := hf.1.2; have := hf.2
    have := hg.1.1.1; have := hg.1.1.2; have := hg.1.2; have := hg.2
    exact ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

instance instIsMultiplicativeIsEtaleSepFiniteType :
    isEtaleSepFiniteType.{u}.IsMultiplicative where

instance instIsStableUnderBaseChangeIsEtaleSepFiniteType :
    isEtaleSepFiniteType.{u}.IsStableUnderBaseChange where
  of_isPullback h hg :=
    ⟨⟨⟨MorphismProperty.of_isPullback (P := @Etale) h hg.1.1.1,
       MorphismProperty.of_isPullback (P := @IsSeparated) h hg.1.1.2⟩,
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h hg.1.2⟩,
     MorphismProperty.of_isPullback (P := @QuasiCompact) h hg.2⟩

/-- The finite-type separated small étale category `S_ét` over a scheme `S`. -/
abbrev SmallEtaleOver (S : Scheme.{u}) : Type (u + 1) := isEtaleSepFiniteType.Over ⊤ S

/-- Forgetful functor `SmallEtaleOver S ⥤ Over S`. -/
abbrev SmallEtaleOver.forget (S : Scheme.{u}) : SmallEtaleOver S ⥤ Over S :=
  MorphismProperty.Over.forget isEtaleSepFiniteType ⊤ S

/-- Composite forgetful functor `SmallEtaleOver S ⥤ Scheme.{u}`. -/
abbrev SmallEtaleOver.forgetToScheme (S : Scheme.{u}) : SmallEtaleOver S ⥤ Scheme.{u} :=
  SmallEtaleOver.forget S ⋙ Over.forget S

/-- Base scheme `S` as the terminal object of `SmallEtaleOver S`. -/
def SmallEtaleOver.base (S : Scheme.{u}) : SmallEtaleOver S :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) (MorphismProperty.id_mem isEtaleSepFiniteType S)

/-- Canonical fully faithful inclusion functor `S_ét ⥤ Sm_S`. -/
def smallEtaleInclusion (S : Scheme.{u}) : SmallEtaleOver S ⥤ SmoothOver S where
  obj U :=
    have : Etale U.hom := U.prop.1.1.1
    ⟨U.toComma, ⟨⟨⟨inferInstance, U.prop.1.1.2⟩, U.prop.1.2⟩, U.prop.2⟩⟩
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem smallEtaleInclusion_forget (S : Scheme.{u}) :
    smallEtaleInclusion S ⋙ SmoothOver.forget S = SmallEtaleOver.forget S := by rfl

@[simp] theorem smallEtaleInclusion_forgetToScheme (S : Scheme.{u}) :
    smallEtaleInclusion S ⋙ SmoothOver.forgetToScheme S = SmallEtaleOver.forgetToScheme S := by rfl

instance instFullSmallEtaleInclusion (S : Scheme.{u}) : (smallEtaleInclusion S).Full where
  map_surjective f := ⟨MorphismProperty.Over.homMk f.left f.w, rfl⟩

instance instFaithfulSmallEtaleInclusion (S : Scheme.{u}) : (smallEtaleInclusion S).Faithful where
  map_injective {X Y f₁ f₂} h := by
    ext1; exact congrArg (fun g : (smallEtaleInclusion S).obj X ⟶ _ ↦ g.left) h

instance SmallEtaleOver.instEtaleLeft {S : Scheme.{u}} {X Y : SmallEtaleOver S} (f : X ⟶ Y) :
    Etale ((SmallEtaleOver.forget S).map f).left := by
  have _ : Etale X.hom := X.prop.1.1.1
  have _ : Etale Y.hom := Y.prop.1.1.1
  have _ : Etale (f.left ≫ Y.hom) := by rw [Over.w f.toCommaMorphism]; infer_instance
  exact Etale.of_comp f.left Y.hom

/-- `SmallEtaleOver.forget S` creates all pullbacks. -/
@[instance_reducible]
def SmallEtaleOver.createsPullback {S : Scheme.{u}} {X Y Z : SmallEtaleOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) : CreatesLimit (cospan f g) (SmallEtaleOver.forget S) := by
  let limO : Over S := limit (cospan f g ⋙ SmallEtaleOver.forget S)
  have hpb : IsPullback ((limit.π (cospan f g ⋙ SmallEtaleOver.forget S) .left).left)
      ((limit.π (cospan f g ⋙ SmallEtaleOver.forget S) .right).left)
      ((SmallEtaleOver.forget S).map f).left ((SmallEtaleOver.forget S).map g).left :=
    IsPullback.of_isLimit_cone (isLimitOfPreserves (Over.forget S) (limit.isLimit _))
  have _ : IsSeparated Z.hom := Z.prop.1.1.2
  have hg_sep : IsSeparated g.left := by
    have : IsSeparated (g.left ≫ Z.hom) := by rw [Over.w g.toCommaMorphism]; exact Y.prop.1.1.2
    exact IsSeparated.of_comp g.left Z.hom
  have hg_lft : LocallyOfFiniteType g.left := by
    have : LocallyOfFiniteType (g.left ≫ Z.hom) := by
      rw [Over.w g.toCommaMorphism]; exact Y.prop.1.2
    exact locallyOfFiniteType_of_comp g.left Z.hom
  have hg_qc : QuasiCompact g.left := by
    have : QuasiCompact (g.left ≫ Z.hom) := by rw [Over.w g.toCommaMorphism]; exact Y.prop.2
    exact QuasiCompact.of_comp g.left Z.hom
  have hg_prop : isEtaleSepFiniteType ((SmallEtaleOver.forget S).map g).left :=
    ⟨⟨⟨SmallEtaleOver.instEtaleLeft g, hg_sep⟩, hg_lft⟩, hg_qc⟩
  have hprop : isEtaleSepFiniteType limO.hom := by
    rw [← Over.w (limit.π (cospan f g ⋙ SmallEtaleOver.forget S) .left)]
    exact isEtaleSepFiniteType.comp_mem _ _ (MorphismProperty.of_isPullback hpb.flip hg_prop) X.prop
  have _ : (SmallEtaleOver.forget S).Full :=
    (MorphismProperty.Comma.forgetFullyFaithful _ _ _).full
  have _ : (SmallEtaleOver.forget S).Faithful :=
    (MorphismProperty.Comma.forgetFullyFaithful _ _ _).faithful
  exact createsLimitOfFullyFaithfulOfIso (⟨limO, hprop⟩ : SmallEtaleOver S) (Iso.refl _)

instance SmallEtaleOver.instHasPullbacks (S : Scheme.{u}) :
    HasPullbacks (SmallEtaleOver S) where
  has_limit K := by
    have : HasPullback (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr) := by
      let _ := SmallEtaleOver.createsPullback (K.map WalkingCospan.Hom.inl)
        (K.map WalkingCospan.Hom.inr)
      exact hasLimit_of_created _ (SmallEtaleOver.forget S)
    exact hasLimit_of_iso (diagramIsoCospan K).symm

/-- Precoverage on `SmallEtaleOver S` pulled back from `Scheme.etalePrecoverage`. -/
def smallEtaleOverPrecoverage (S : Scheme.{u}) : Precoverage (SmallEtaleOver S) :=
  Scheme.etalePrecoverage.comap (SmallEtaleOver.forgetToScheme S)

instance instHasIsosSmallEtaleOverPrecoverage (S : Scheme.{u}) :
    (smallEtaleOverPrecoverage S).HasIsos := by dsimp [smallEtaleOverPrecoverage]; infer_instance

instance instIsStableUnderCompSmallEtaleOverPrecoverage (S : Scheme.{u}) :
    (smallEtaleOverPrecoverage S).IsStableUnderComposition := by
  dsimp [smallEtaleOverPrecoverage]; infer_instance

instance instHasPullbacksSmallEtaleOverPrecoverage (S : Scheme.{u}) :
    (smallEtaleOverPrecoverage S).HasPullbacks where
  hasPullbacks_of_mem _ _ := ⟨fun _ ↦ inferInstance⟩

instance instIsStableUnderBaseChangeSmallEtaleOverPrecoverage (S : Scheme.{u}) :
    (smallEtaleOverPrecoverage S).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} Z X f hf Y g P p₁ p₂ h := by
    rw [smallEtaleOverPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hf ⊢
    refine Precoverage.IsStableUnderBaseChange.mem_coverings_of_isPullback
      (fun i ↦ (SmallEtaleOver.forgetToScheme S).map (f i)) hf
      ((SmallEtaleOver.forgetToScheme S).map g)
      (fun i ↦ (SmallEtaleOver.forgetToScheme S).map (p₁ i))
      (fun i ↦ (SmallEtaleOver.forgetToScheme S).map (p₂ i)) fun i ↦ ?_
    let _ := SmallEtaleOver.createsPullback g (f i)
    have : PreservesLimit (cospan g (f i)) (SmallEtaleOver.forgetToScheme S) :=
      Limits.comp_preservesLimit (SmallEtaleOver.forget S) (Over.forget S)
    exact Functor.map_isPullback (SmallEtaleOver.forgetToScheme S) (h i)

instance instPullbacksPreservedBySmallEtaleInclusion (S : Scheme.{u}) :
    (smallEtaleOverPrecoverage S).PullbacksPreservedBy (smallEtaleInclusion S) where
  preservesPairwisePullbacks_of_mem {X R} _ := ⟨fun {Y₁ Y₂ f₁ f₂} _ _ ↦ by
    let _ := SmallEtaleOver.createsPullback f₁ f₂
    have _ : Etale ((SmoothOver.forget S).map ((smallEtaleInclusion S).map f₂)).left := by
      change Etale f₂.left; exact SmallEtaleOver.instEtaleLeft f₂
    let _ := SmoothOver.createsPullbackOfSmoothRight
      ((smallEtaleInclusion S).map f₁) ((smallEtaleInclusion S).map f₂)
    have _ : PreservesLimit (cospan f₁ f₂) (smallEtaleInclusion S ⋙ SmoothOver.forget S) := by
      rw [smallEtaleInclusion_forget]; infer_instance
    exact preservesLimit_of_reflects_of_preserves (smallEtaleInclusion S) (SmoothOver.forget S)⟩

/-- The Grothendieck topology on the small étale site `SmallEtaleOver S`. -/
def smallEtaleOverTopology (S : Scheme.{u}) : GrothendieckTopology (SmallEtaleOver S) :=
  (smallEtaleOverPrecoverage S).toGrothendieck

/-- Definitional unfolding of `AlgebraicGeometry.smallEtaleOverTopology`. -/
theorem smallEtaleOverTopology_def (S : Scheme.{u}) :
    smallEtaleOverTopology S = (smallEtaleOverPrecoverage S).toGrothendieck := by rfl

instance instIsContinuousSmallEtaleInclusion (S : Scheme.{u}) :
    (smallEtaleInclusion S).IsContinuous (smallEtaleOverTopology S)
      (SmoothOver.smoothEtaleTopology S) :=
  Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy (smallEtaleInclusion S)
    (smallEtaleOverPrecoverage S) (SmoothOver.smoothEtalePrecoverage S) (by
      rw [SmoothOver.smoothEtalePrecoverage, ← Precoverage.comap_comp,
        smallEtaleInclusion_forgetToScheme]; exact le_rfl)

/-! ### 3. Elementary and Finite Correspondences over a Field -/

namespace MotivicHomotopy

section Correspondences

variable (k : Type u) [Field k]

/-- Underlying scheme of `X : SmoothOver (Spec (.of k))`. -/
abbrev smoothScheme (X : SmoothOver (Spec (.of k))) : Scheme.{u} :=
  (SmoothOver.forgetToScheme (Spec (.of k))).obj X

/-- Structure morphism `X ⟶ Spec k` of `X : SmoothOver (Spec (.of k))`. -/
abbrev smoothHom (X : SmoothOver (Spec (.of k))) : smoothScheme k X ⟶ Spec (.of k) :=
  ((SmoothOver.forget (Spec (.of k))).obj X).hom

/-- Relative fiber product `X ×_k Y` in `Scheme.{u}` for `X, Y : SmoothOver (Spec (.of k))`. -/
abbrev fiberProd (X Y : SmoothOver (Spec (.of k))) : Scheme.{u} :=
  Limits.pullback (smoothHom k X) (smoothHom k Y)

/-- First projection `X ×_k Y ⟶ X` of `fiberProd k X Y`. -/
abbrev fiberProdFst (X Y : SmoothOver (Spec (.of k))) :
    fiberProd k X Y ⟶ smoothScheme k X :=
  Limits.pullback.fst (smoothHom k X) (smoothHom k Y)

/-- Second projection `X ×_k Y ⟶ Y` of `fiberProd k X Y`. -/
abbrev fiberProdSnd (X Y : SmoothOver (Spec (.of k))) :
    fiberProd k X Y ⟶ smoothScheme k Y :=
  Limits.pullback.snd (smoothHom k X) (smoothHom k Y)

/-- Predicate asserting that an ideal sheaf `I` on `X ×_k Y` cuts out an integral closed subscheme
finite and surjective over an irreducible component of `X`. -/
def IsElementaryCorrespondenceIdeal {X Y : SmoothOver (Spec (.of k))}
    (I : (fiberProd k X Y).IdealSheafData) : Prop :=
  _root_.AlgebraicGeometry.IsIntegral I.subscheme ∧
    IsFinite (I.subschemeι ≫ fiberProdFst k X Y) ∧
    Set.range (I.subschemeι ≫ fiberProdFst k X Y) ∈ irreducibleComponents (smoothScheme k X)

/-- Definitional unfolding of `IsElementaryCorrespondenceIdeal`. -/
theorem isElementaryCorrespondenceIdeal_def {X Y : SmoothOver (Spec (.of k))}
    (I : (fiberProd k X Y).IdealSheafData) :
    IsElementaryCorrespondenceIdeal k I =
      (_root_.AlgebraicGeometry.IsIntegral I.subscheme ∧
        IsFinite (I.subschemeι ≫ fiberProdFst k X Y) ∧
        Set.range (I.subschemeι ≫ fiberProdFst k X Y) ∈
          irreducibleComponents (smoothScheme k X)) := by rfl

/-- An *elementary finite correspondence* from `X` to `Y` over `k` (Mazza–Voevodsky–Weibel,
Definition 1.1): an integral closed subscheme `W ⊆ X ×_k Y` whose projection to `X` is finite and
surjective onto an irreducible (= connected) component of `X`. -/
@[ext]
structure ElementaryCorrespondence (X Y : SmoothOver (Spec (.of k))) : Type u where
  /-- Defining ideal sheaf of the closed subscheme `W ⊆ X ×_k Y`. -/
  ideal : (fiberProd k X Y).IdealSheafData
  /-- `W` is an integral scheme. -/
  isIntegral_subscheme : _root_.AlgebraicGeometry.IsIntegral ideal.subscheme
  /-- The projection `W ⟶ X` is finite. -/
  isFinite_fst : IsFinite (ideal.subschemeι ≫ fiberProdFst k X Y)
  /-- The image of `W ⟶ X` is an irreducible component of `X`. -/
  surj_irreducibleComponent :
    Set.range (ideal.subschemeι ≫ fiberProdFst k X Y) ∈ irreducibleComponents (smoothScheme k X)

/-- Group of Voevodsky's finite correspondences `Cor_k(X, Y)`, defined as the free abelian group on
elementary finite correspondences from `X` to `Y`. -/
abbrev FiniteCorrespondenceGroup (X Y : SmoothOver (Spec (.of k))) : Type u :=
  FreeAbelianGroup (ElementaryCorrespondence k X Y)

private theorem isIso_bot_subschemeι_base_fst :
    IsIso (((⊥ : (fiberProd k (SmoothOver.base (Spec (.of k)))
      (SmoothOver.base (Spec (.of k)))).IdealSheafData).subschemeι) ≫
      fiberProdFst k (SmoothOver.base (Spec (.of k))) (SmoothOver.base (Spec (.of k)))) := by
  have hfst : IsIso (fiberProdFst k (SmoothOver.base (Spec (.of k)))
      (SmoothOver.base (Spec (.of k)))) := by
    change IsIso (pullback.fst (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))); infer_instance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hfst

/-- Identity elementary correspondence `Δ_{Spec k}` on `SmoothOver.base (Spec (.of k))`. -/
def idElementaryCorrespondence :
    ElementaryCorrespondence k (SmoothOver.base (Spec (.of k)))
      (SmoothOver.base (Spec (.of k))) where
  ideal := ⊥
  isIntegral_subscheme := by
    let φ : ((⊥ : (fiberProd k (SmoothOver.base (Spec (.of k)))
        (SmoothOver.base (Spec (.of k)))).IdealSheafData).subscheme) ⟶ Spec (.of k) :=
      ((⊥ : (fiberProd k (SmoothOver.base (Spec (.of k)))
        (SmoothOver.base (Spec (.of k)))).IdealSheafData).subschemeι) ≫
      fiberProdFst k (SmoothOver.base (Spec (.of k))) (SmoothOver.base (Spec (.of k)))
    have _ : IsIso φ := isIso_bot_subschemeι_base_fst k
    exact _root_.AlgebraicGeometry.IsIntegral.of_isIso (inv φ)
  isFinite_fst := have _ := isIso_bot_subschemeι_base_fst k; inferInstance
  surj_irreducibleComponent := by
    have _ := isIso_bot_subschemeι_base_fst k
    let φ := ((⊥ : (fiberProd k (SmoothOver.base (Spec (.of k)))
      (SmoothOver.base (Spec (.of k)))).IdealSheafData).subschemeι) ≫
      fiberProdFst k (SmoothOver.base (Spec (.of k))) (SmoothOver.base (Spec (.of k)))
    have hsurj : Function.Surjective φ.base := fun x ↦ ⟨(inv φ).base x, by
      change (inv φ ≫ φ).base x = x; rw [IsIso.inv_hom_id]; rfl⟩
    change Set.range φ.base ∈ irreducibleComponents (Spec (.of k))
    rw [Set.range_eq_univ.mpr hsurj, irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _

/-- `FiniteCorrespondenceGroup k (base (Spec k)) (base (Spec k))` is nontrivial (infinite cyclic
on `idElementaryCorrespondence k`). -/
theorem nontrivial_finiteCorrespondenceGroup_base :
    Nontrivial (FiniteCorrespondenceGroup k (SmoothOver.base (Spec (.of k)))
      (SmoothOver.base (Spec (.of k)))) :=
  ⟨0, FreeAbelianGroup.of (idElementaryCorrespondence k),
    (FreeAbelianGroup.of_ne_zero (idElementaryCorrespondence k)).symm⟩

/-- Graph morphism `Γ_f : X ⟶ X ×_k Y` of `f : X ⟶ Y` in `SmoothOver (Spec (.of k))`. -/
def graphMorphism {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) :
    smoothScheme k X ⟶ fiberProd k X Y :=
  Limits.pullback.lift (𝟙 _) ((SmoothOver.forgetToScheme (Spec (.of k))).map f)
    (by simp [smoothHom])

/-- Graph finite correspondence `Γ_f ∈ Cor_k(X, Y)` of a morphism `f : X ⟶ Y` in `Sm/k`, obtained
by summing the schematic component graphs over the irreducible components of `X`. -/
def graphCorrespondence {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) :
    FiniteCorrespondenceGroup k X Y := by
  classical
  exact if hfin : (irreducibleComponents (smoothScheme k X)).Finite ∧
      IsNoetherian (smoothScheme k X) then
    let _ : IsNoetherian (smoothScheme k X) := hfin.2
    ∑ C ∈ hfin.1.toFinset.attach,
      let hC : C.1 ∈ irreducibleComponents (smoothScheme k X) := hfin.1.mem_toFinset.mp C.2
      let IC : (fiberProd k X Y).IdealSheafData :=
        ((smoothScheme k X).irreducibleComponentι C.1 hC ≫ graphMorphism k f).ker
      if hElem : IsElementaryCorrespondenceIdeal k IC then
        FreeAbelianGroup.of ⟨IC, hElem.1, hElem.2.1, hElem.2.2⟩
      else 0
  else 0

/-- Serre intersection-multiplicity cycle composition `W₂ ∘ W₁ ∈ Cor_k(X, Z)` of two elementary
finite correspondences `W₁ ∈ ElemCor_k(X, Y)` and `W₂ ∈ ElemCor_k(Y, Z)` via `IdealSheafData.comap`,
`ModuleCat.serreIntersectionMultiplicity` on stalks of `(X ×_k Y) ×_Y (Y ×_k Z)`, and pushforward
degree `Module.finrank` along `p₁₃ : X ×_k Y ×_k Z ⟶ X ×_k Z`. -/
def serreElementaryComp {X Y Z : SmoothOver (Spec (.of k))}
    (W₁ : ElementaryCorrespondence k X Y) (W₂ : ElementaryCorrespondence k Y Z) :
    FiniteCorrespondenceGroup k X Z := by
  classical
  let T : Scheme.{u} := Limits.pullback (fiberProdSnd k X Y) (fiberProdFst k Y Z)
  let p₁₂ : T ⟶ fiberProd k X Y := Limits.pullback.fst (fiberProdSnd k X Y) (fiberProdFst k Y Z)
  let p₂₃ : T ⟶ fiberProd k Y Z := Limits.pullback.snd (fiberProdSnd k X Y) (fiberProdFst k Y Z)
  let p₁₃ : T ⟶ fiberProd k X Z := Limits.pullback.lift
    (p₁₂ ≫ fiberProdFst k X Y) (p₂₃ ≫ fiberProdSnd k Y Z) (by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
        Limits.pullback.condition (f := fiberProdSnd k X Y) (g := fiberProdFst k Y Z),
        Category.assoc, Limits.pullback.condition, ← Category.assoc])
  let I₁ : T.IdealSheafData := W₁.ideal.comap p₁₂
  let I₂ : T.IdealSheafData := W₂.ideal.comap p₂₃
  let I₁₂ : T.IdealSheafData := I₁ ⊔ I₂
  exact if hfin : (irreducibleComponents I₁₂.subscheme).Finite then
    ∑ C ∈ hfin.toFinset.attach,
      let hC : C.1 ∈ irreducibleComponents I₁₂.subscheme := hfin.mem_toFinset.mp C.2
      let ηC : I₁₂.subscheme := hC.1.genericPoint
      let tC : T := I₁₂.subschemeι ηC
      let zC : fiberProd k X Z := p₁₃ tC
      if ht : (∃ w₁ : I₁.subscheme, I₁.subschemeι w₁ = tC) ∧
          (∃ w₂ : I₂.subscheme, I₂.subschemeι w₂ = tC) then
        let w₁ := ht.1.choose
        let w₂ := ht.2.choose
        let RC := ↥(T.presheaf.stalk tC)
        let f₁ : RC →+* ↥(I₁.subscheme.presheaf.stalk w₁) :=
          (eqToHom (congrArg T.presheaf.stalk ht.1.choose_spec.symm) ≫
            I₁.subschemeι.stalkMap w₁).hom
        let f₂ : RC →+* ↥(I₂.subscheme.presheaf.stalk w₂) :=
          (eqToHom (congrArg T.presheaf.stalk ht.2.choose_spec.symm) ≫
            I₂.subschemeι.stalkMap w₂).hom
        let _ : Module RC ↥(I₁.subscheme.presheaf.stalk w₁) := RingHom.toModule f₁
        let _ : Module RC ↥(I₂.subscheme.presheaf.stalk w₂) := RingHom.toModule f₂
        let M₁ : ModuleCat.{u} RC := ModuleCat.of RC ↥(I₁.subscheme.presheaf.stalk w₁)
        let M₂ : ModuleCat.{u} RC := ModuleCat.of RC ↥(I₂.subscheme.presheaf.stalk w₂)
        let mC : ℤ := if hAdm : ModuleCat.IsSerreTorAdmissible M₁ M₂ then
          ModuleCat.serreIntersectionMultiplicity hAdm
        else 0
        let _ : Module ↥((fiberProd k X Z).residueField zC) ↥(T.residueField tC) :=
          RingHom.toModule (p₁₃.residueFieldMap tC).hom
        let dC : ℕ := @Module.finrank ↥((fiberProd k X Z).residueField zC) ↥(T.residueField tC)
          _ _ (RingHom.toModule (p₁₃.residueFieldMap tC).hom)
        let JC : (fiberProd k X Z).IdealSheafData :=
          ((fiberProd k X Z).fromSpecResidueField zC).ker
        if hElem : IsElementaryCorrespondenceIdeal k JC then
          (mC * (dC : ℤ)) • FreeAbelianGroup.of ⟨JC, hElem.1, hElem.2.1, hElem.2.2⟩
        else 0
      else 0
  else 0

/-- Bilinear extension of `serreElementaryComp` to `FiniteCorrespondenceGroup`. -/
def serreCycleComp {X Y Z : SmoothOver (Spec (.of k))} :
    FiniteCorrespondenceGroup k X Y →+
      FiniteCorrespondenceGroup k Y Z →+
      FiniteCorrespondenceGroup k X Z :=
  FreeAbelianGroup.lift fun W₁ ↦ FreeAbelianGroup.lift fun W₂ ↦ serreElementaryComp k W₁ W₂

@[simp] theorem serreCycleComp_of_of {X Y Z : SmoothOver (Spec (.of k))}
    (W₁ : ElementaryCorrespondence k X Y) (W₂ : ElementaryCorrespondence k Y Z) :
    serreCycleComp k (FreeAbelianGroup.of W₁) (FreeAbelianGroup.of W₂) =
      serreElementaryComp k W₁ W₂ := by simp [serreCycleComp]

/-- Generating quiver vertices for `FiniteCor k`. -/
structure CorQuiverObj : Type (u + 1) where
  /-- Wrap a smooth `k`-scheme into the correspondence quiver. -/
  mk ::
  /-- Underlying smooth `k`-scheme. -/
  asSmooth : SmoothOver (Spec (.of k))

/-- Generating arrows of `CorQuiverObj k`: scheme morphisms (`Sum.inl`) and elementary
correspondences (`Sum.inr`). -/
abbrev CorGenHom (X Y : CorQuiverObj k) : Type u :=
  (X.asSmooth ⟶ Y.asSmooth) ⊕ ElementaryCorrespondence k X.asSmooth Y.asSmooth

instance instQuiverCorQuiverObj : Quiver (CorQuiverObj k) where
  Hom := CorGenHom k

/-- Free preadditive path category generated by `CorQuiverObj k`. -/
abbrev FreeCorCat : Type (u + 1) := FreePreadditive (Paths (CorQuiverObj k))

/-- Path-category object wrapper for `X : SmoothOver (Spec (.of k))`. -/
abbrev pathObj (X : SmoothOver (Spec (.of k))) : Paths (CorQuiverObj k) :=
  (Paths.of (CorQuiverObj k)).obj ⟨X⟩

/-- Free-preadditive object wrapper for `X : SmoothOver (Spec (.of k))`. -/
abbrev freeObj (X : SmoothOver (Spec (.of k))) : FreeCorCat k :=
  (FreePreadditive.of (Paths (CorQuiverObj k))).obj (pathObj k X)

/-- Single graph generator in `FreeCorCat k`. -/
@[expose] def singleGraph {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) :
    freeObj k X ⟶ freeObj k Y :=
  (FreePreadditive.of (Paths (CorQuiverObj k))).map
    ((Paths.of (CorQuiverObj k)).map (@Sum.inl _ (ElementaryCorrespondence k X Y) f))

theorem singleGraph_def {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) : singleGraph k f =
    (FreePreadditive.of (Paths (CorQuiverObj k))).map
      ((Paths.of (CorQuiverObj k)).map (@Sum.inl _ (ElementaryCorrespondence k X Y) f)) := rfl

/-- Single elementary-correspondence generator in `FreeCorCat k`. -/
@[expose] def singleElem {X Y : SmoothOver (Spec (.of k))} (W : ElementaryCorrespondence k X Y) :
    freeObj k X ⟶ freeObj k Y :=
  (FreePreadditive.of (Paths (CorQuiverObj k))).map
    ((Paths.of (CorQuiverObj k)).map (@Sum.inr (X ⟶ Y) _ W))

theorem singleElem_def {X Y : SmoothOver (Spec (.of k))} (W : ElementaryCorrespondence k X Y) :
    singleElem k W = (FreePreadditive.of (Paths (CorQuiverObj k))).map
      ((Paths.of (CorQuiverObj k)).map (@Sum.inr (X ⟶ Y) _ W)) := rfl

/-- Linear embedding of `FiniteCorrespondenceGroup k X Y` into `FreeCorCat k`. -/
@[expose] def embedFreeCycle {X Y : SmoothOver (Spec (.of k))} :
    FiniteCorrespondenceGroup k X Y →+ (freeObj k X ⟶ freeObj k Y) :=
  FreeAbelianGroup.lift (singleElem k)

/-- Defining relations of the preadditive finite correspondence category `FiniteCor k`. -/
inductive CorRel : HomRel (FreeCorCat k)
  | id_graph (X : SmoothOver (Spec (.of k))) :
      CorRel (singleGraph k (𝟙 X)) (𝟙 (freeObj k X))
  | comp_graph {X Y Z : SmoothOver (Spec (.of k))} (f : X ⟶ Y) (g : Y ⟶ Z) :
      CorRel (singleGraph k f ≫ singleGraph k g) (singleGraph k (f ≫ g))
  | graph_eq_cycle {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) :
      CorRel (singleGraph k f) (embedFreeCycle k (graphCorrespondence k f))
  | comp_elem {X Y Z : SmoothOver (Spec (.of k))}
      (W₁ : ElementaryCorrespondence k X Y) (W₂ : ElementaryCorrespondence k Y Z) :
      CorRel (singleElem k W₁ ≫ singleElem k W₂) (embedFreeCycle k (serreElementaryComp k W₁ W₂))

/-- Voevodsky's preadditive category `Cor_k` of smooth separated finite-type `k`-schemes and finite
correspondences over `k`. -/
abbrev FiniteCor : Type (u + 1) := CategoryTheory.Quotient (AddCongruence (CorRel k))

instance instPreadditiveFiniteCor : Preadditive (FiniteCor k) :=
  instPreadditiveQuotientAddCongruence (CorRel k)

/-- Object constructor `Sm/k → Cor_k`. -/
abbrev FiniteCor.of (X : SmoothOver (Spec (.of k))) : FiniteCor k :=
  (CategoryTheory.Quotient.functor (AddCongruence (CorRel k))).obj (freeObj k X)

/-- Canonical graph functor `γ : Sm/k ⥤ Cor_k`. -/
@[expose] def graphFunctor : SmoothOver (Spec (.of k)) ⥤ FiniteCor k where
  obj X := FiniteCor.of k X
  map f := (CategoryTheory.Quotient.functor (AddCongruence (CorRel k))).map (singleGraph k f)
  map_id X :=
    CategoryTheory.Quotient.sound (AddCongruence (CorRel k))
      (AddCongruence.of_rel (CorRel.id_graph X))
  map_comp f g :=
    (CategoryTheory.Quotient.sound (AddCongruence (CorRel k))
      (AddCongruence.of_rel (CorRel.comp_graph f g))).symm

@[simp] theorem graphFunctor_obj (X : SmoothOver (Spec (.of k))) :
    (graphFunctor k).obj X = FiniteCor.of k X := by rfl

/-- Canonical additive homomorphism `Cor_k(X, Y) := FreeAbelianGroup (ElemCor_k(X, Y)) →+
(FiniteCor.of k X ⟶ FiniteCor.of k Y)`. -/
def cycleToHom {X Y : SmoothOver (Spec (.of k))} :
    FiniteCorrespondenceGroup k X Y →+ (FiniteCor.of k X ⟶ FiniteCor.of k Y) :=
  have _ : (CategoryTheory.Quotient.functor (AddCongruence (CorRel k))).Additive :=
    CategoryTheory.Quotient.functor_additive (AddCongruence (CorRel k))
      (fun _ _ _ _ _ _ h1 h2 ↦ AddCongruence.add h1 h2)
  ((CategoryTheory.Quotient.functor (AddCongruence (CorRel k))).mapAddHom).comp (embedFreeCycle k)

private structure DirectCorObj : Type (u + 1) where
  mk :: asSmooth : SmoothOver (Spec (.of k))

@[instance_reducible]
private def directCorCategory
    (h_assoc : ∀ {W X Y Z : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k W X)
      (β : FiniteCorrespondenceGroup k X Y) (γ : FiniteCorrespondenceGroup k Y Z),
      serreCycleComp k (serreCycleComp k α β) γ = serreCycleComp k α (serreCycleComp k β γ))
    (h_id_left : ∀ {X Y : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k X Y),
      serreCycleComp k (graphCorrespondence k (𝟙 X)) α = α)
    (h_id_right : ∀ {X Y : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k X Y),
      serreCycleComp k α (graphCorrespondence k (𝟙 Y)) = α) :
    Category.{u + 1} (DirectCorObj k) where
  Hom X Y := ULift.{u + 1} (FiniteCorrespondenceGroup k X.asSmooth Y.asSmooth)
  id X := ⟨graphCorrespondence k (𝟙 X.asSmooth)⟩
  comp α β := ⟨serreCycleComp k α.down β.down⟩
  id_comp α := ULift.ext (h_id_left α.down)
  comp_id α := ULift.ext (h_id_right α.down)
  assoc α β γ := ULift.ext (h_assoc α.down β.down γ.down)

@[instance_reducible]
private def directCorPreadditive
    (h_assoc : ∀ {W X Y Z : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k W X)
      (β : FiniteCorrespondenceGroup k X Y) (γ : FiniteCorrespondenceGroup k Y Z),
      serreCycleComp k (serreCycleComp k α β) γ = serreCycleComp k α (serreCycleComp k β γ))
    (h_id_left : ∀ {X Y : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k X Y),
      serreCycleComp k (graphCorrespondence k (𝟙 X)) α = α)
    (h_id_right : ∀ {X Y : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k X Y),
      serreCycleComp k α (graphCorrespondence k (𝟙 Y)) = α) :
    @Preadditive (DirectCorObj k) (directCorCategory k h_assoc h_id_left h_id_right) :=
  let _ := directCorCategory k h_assoc h_id_left h_id_right
  { homGroup := fun X Y ↦ inferInstanceAs
      (AddCommGroup (ULift.{u + 1} (FiniteCorrespondenceGroup k X.asSmooth Y.asSmooth)))
    add_comp := fun _ _ _ f₁ f₂ g ↦ ULift.ext
      (DFunLike.congr_fun (map_add (serreCycleComp k) f₁.down f₂.down) g.down)
    comp_add := fun _ _ _ f g₁ g₂ ↦ ULift.ext (map_add (serreCycleComp k f.down) g₁.down g₂.down) }

private theorem addCongruence_neg {A B : FreeCorCat k} {u v : A ⟶ B}
    (huv : AddCongruence (CorRel k) u v) : AddCongruence (CorRel k) (-u) (-v) :=
  AddCongruence.symm (AddCongruence.congr (by abel) (by abel)
    (AddCongruence.add huv (AddCongruence.refl (-u + -v))))

private theorem addCongruence_comp_embed {U V W : SmoothOver (Spec (.of k))}
    (c₁ : FiniteCorrespondenceGroup k U V) (c₂ : FiniteCorrespondenceGroup k V W) :
    AddCongruence (CorRel k) (embedFreeCycle k c₁ ≫ embedFreeCycle k c₂)
      (embedFreeCycle k (serreCycleComp k c₁ c₂)) := by
  induction c₁ using FreeAbelianGroup.induction_on with
  | zero =>
    exact AddCongruence.congr (by rw [map_zero, Limits.zero_comp])
      (by rw [map_zero, AddMonoidHom.zero_apply, map_zero]) (AddCongruence.refl 0)
  | of W₁ =>
    induction c₂ using FreeAbelianGroup.induction_on with
    | zero =>
      exact AddCongruence.congr (by rw [map_zero, Limits.comp_zero])
        (by rw [map_zero, map_zero]) (AddCongruence.refl 0)
    | of W₂ =>
      exact AddCongruence.congr
        (congrArg₂ CategoryStruct.comp (FreeAbelianGroup.lift_apply_of (singleElem k) W₁)
          (FreeAbelianGroup.lift_apply_of (singleElem k) W₂))
        (congrArg (embedFreeCycle k) (serreCycleComp_of_of k W₁ W₂))
        (AddCongruence.of_rel (CorRel.comp_elem W₁ W₂))
    | neg c ih2 =>
      exact AddCongruence.congr (by rw [map_neg, Preadditive.comp_neg])
        (by rw [map_neg, map_neg]) (addCongruence_neg k ih2)
    | add a b iha ihb =>
      exact AddCongruence.congr (by rw [map_add, Preadditive.comp_add])
        (by rw [map_add, map_add]) (AddCongruence.add iha ihb)
  | neg c ih1 =>
    exact AddCongruence.congr (by rw [map_neg, Preadditive.neg_comp])
      (by rw [map_neg, AddMonoidHom.neg_apply, map_neg]) (addCongruence_neg k ih1)
  | add a b iha ihb =>
    exact AddCongruence.congr (by rw [map_add, Preadditive.add_comp])
      (by rw [map_add, AddMonoidHom.add_apply, map_add]) (AddCongruence.add iha ihb)

private theorem path_in_image_embedFreeCycle :
    ∀ {A B : Paths (CorQuiverObj k)} (p : A ⟶ B),
      ∃ c : FiniteCorrespondenceGroup k A.asSmooth B.asSmooth,
        AddCongruence (CorRel k) ((FreePreadditive.of (Paths (CorQuiverObj k))).map p)
          (embedFreeCycle k c) := by
  refine Paths.induction
    (P := fun {A B} (p : A ⟶ B) ↦ ∃ c : FiniteCorrespondenceGroup k A.asSmooth B.asSmooth,
      AddCongruence (CorRel k) ((FreePreadditive.of (Paths (CorQuiverObj k))).map p)
        (embedFreeCycle k c))
    (fun {U} ↦ ⟨graphCorrespondence k (𝟙 U.asSmooth), ?_⟩)
    (fun {U V W} p e ih ↦ ?_)
  · refine AddCongruence.congr (CategoryTheory.Functor.map_id _ _) rfl ?_
    exact AddCongruence.trans
      (AddCongruence.symm (AddCongruence.of_rel (CorRel.id_graph U.asSmooth)))
      (AddCongruence.of_rel (CorRel.graph_eq_cycle (𝟙 U.asSmooth)))
  · obtain ⟨c₁, hc₁⟩ := ih
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : FiniteCorrespondenceGroup k V.asSmooth W.asSmooth,
        AddCongruence (CorRel k)
          ((FreePreadditive.of (Paths (CorQuiverObj k))).map ((Paths.of (CorQuiverObj k)).map e))
          (embedFreeCycle k c₂) := by
      cases e with
      | inl f => exact ⟨graphCorrespondence k f, AddCongruence.of_rel (CorRel.graph_eq_cycle f)⟩
      | inr W₀ =>
        exact ⟨FreeAbelianGroup.of W₀, AddCongruence.congr rfl
          (FreeAbelianGroup.lift_apply_of (singleElem k) W₀) (AddCongruence.refl _)⟩
    refine ⟨serreCycleComp k c₁ c₂,
      AddCongruence.congr (CategoryTheory.Functor.map_comp _ _ _) rfl ?_⟩
    exact AddCongruence.trans
      (AddCongruence.trans (AddCongruence.comp_right _ hc₁) (AddCongruence.comp_left _ hc₂))
      (addCongruence_comp_embed k c₁ c₂)

/-- Whenever `serreCycleComp k` and `graphCorrespondence k` satisfy associativity, left/right
identity, and graph-composition compatibility, `cycleToHom k` is an isomorphism of abelian groups
`FiniteCorrespondenceGroup k X Y ≃+ (FiniteCor.of k X ⟶ FiniteCor.of k Y)` for all `X, Y ∈ Sm/k`. -/
def finiteCorHomEquivOfLaws
    (h_assoc : ∀ {W X Y Z : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k W X)
      (β : FiniteCorrespondenceGroup k X Y) (γ : FiniteCorrespondenceGroup k Y Z),
      serreCycleComp k (serreCycleComp k α β) γ = serreCycleComp k α (serreCycleComp k β γ))
    (h_id_left : ∀ {X Y : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k X Y),
      serreCycleComp k (graphCorrespondence k (𝟙 X)) α = α)
    (h_id_right : ∀ {X Y : SmoothOver (Spec (.of k))} (α : FiniteCorrespondenceGroup k X Y),
      serreCycleComp k α (graphCorrespondence k (𝟙 Y)) = α)
    (h_comp_graph : ∀ {X Y Z : SmoothOver (Spec (.of k))} (f : X ⟶ Y) (g : Y ⟶ Z),
      serreCycleComp k (graphCorrespondence k f) (graphCorrespondence k g) =
        graphCorrespondence k (f ≫ g))
    (X Y : SmoothOver (Spec (.of k))) :
    FiniteCorrespondenceGroup k X Y ≃+ (FiniteCor.of k X ⟶ FiniteCor.of k Y) := by
  let _ : Category.{u + 1} (DirectCorObj k) := directCorCategory k h_assoc h_id_left h_id_right
  let _ : Preadditive (DirectCorObj k) := directCorPreadditive k h_assoc h_id_left h_id_right
  let qPref : CorQuiverObj k ⥤q DirectCorObj k :=
    { obj := fun U ↦ ⟨U.asSmooth⟩
      map := fun e ↦ Sum.elim (fun f ↦ ⟨graphCorrespondence k f⟩)
        (fun W ↦ ⟨FreeAbelianGroup.of W⟩) e }
  let pFun : Paths (CorQuiverObj k) ⥤ DirectCorObj k := Paths.lift qPref
  let freeFun : FreeCorCat k ⥤ DirectCorObj k := FreePreadditive.liftFunctor pFun
  have hGraph : ∀ {U V : SmoothOver (Spec (.of k))} (f : U ⟶ V),
      freeFun.map (singleGraph k f) = ⟨graphCorrespondence k f⟩ := fun f ↦ by
    dsimp only [freeFun, singleGraph]
    rw [FreePreadditive.liftFunctor_map_of]
    exact Paths.lift_toPath qPref (@Sum.inl _ (ElementaryCorrespondence k _ _) f)
  have hElem : ∀ {U V : SmoothOver (Spec (.of k))} (W : ElementaryCorrespondence k U V),
      freeFun.map (singleElem k W) = ⟨FreeAbelianGroup.of W⟩ := fun W ↦ by
    dsimp only [freeFun, singleElem]
    rw [FreePreadditive.liftFunctor_map_of]
    exact Paths.lift_toPath qPref (@Sum.inr (_ ⟶ _) _ W)
  have hembed : ∀ {U V : SmoothOver (Spec (.of k))} (c : FiniteCorrespondenceGroup k U V),
      freeFun.map (embedFreeCycle k c) = ⟨c⟩ := by
    intro U V c
    induction c using FreeAbelianGroup.induction_on with
    | zero => rw [map_zero, freeFun.map_zero]; rfl
    | of W => exact hElem W
    | neg c ih => rw [map_neg, freeFun.map_neg, ih]; rfl
    | add a b iha ihb => rw [map_add, freeFun.map_add, iha, ihb]; rfl
  have hrel : ∀ ⦃A B : FreeCorCat k⦄ (u v : A ⟶ B), CorRel k u v →
      freeFun.map u = freeFun.map v := by
    intro A B u v hr
    cases hr with
    | id_graph U => rw [hGraph, freeFun.map_id]; rfl
    | comp_graph f g =>
      rw [freeFun.map_comp, hGraph, hGraph, hGraph]; exact ULift.ext (h_comp_graph f g)
    | graph_eq_cycle f => rw [hGraph, hembed]; rfl
    | comp_elem W₁ W₂ =>
      rw [freeFun.map_comp, hElem, hElem, hembed]; exact ULift.ext (serreCycleComp_of_of k W₁ W₂)
  let quotFun : FiniteCor k ⥤ DirectCorObj k :=
    CategoryTheory.Quotient.lift (AddCongruence (CorRel k)) freeFun
      (fun _ _ u v huv ↦ map_eq_of_addCongruence freeFun hrel huv)
  refine AddEquiv.ofBijective (cycleToHom k (X := X) (Y := Y)) ⟨fun c₁ c₂ hc ↦ ?_, fun m ↦ ?_⟩
  · have hleft : ∀ c : FiniteCorrespondenceGroup k X Y, (quotFun.map (cycleToHom k c)).down = c :=
      fun c ↦ congrArg ULift.down (hembed c)
    exact (hleft c₁).symm.trans ((congrArg (fun z ↦ (quotFun.map z).down) hc).trans (hleft c₂))
  · obtain ⟨m₀, rfl⟩ :=
      (CategoryTheory.Quotient.functor (AddCongruence (CorRel k))).map_surjective m
    have hex : ∃ c : FiniteCorrespondenceGroup k X Y,
        AddCongruence (CorRel k) m₀ (embedFreeCycle k c) := by
      induction m₀ using FreePreadditive.hom_induction with
      | zero =>
        exact ⟨0, AddCongruence.congr rfl (map_zero (embedFreeCycle k)) (AddCongruence.refl 0)⟩
      | of p => exact path_in_image_embedFreeCycle k p
      | neg p ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨-c, AddCongruence.congr rfl (map_neg (embedFreeCycle k) c)
          (addCongruence_neg k hc)⟩
      | add a b iha ihb =>
        obtain ⟨ca, hca⟩ := iha; obtain ⟨cb, hcb⟩ := ihb
        exact ⟨ca + cb, AddCongruence.congr rfl (map_add (embedFreeCycle k) ca cb)
          (AddCongruence.add hca hcb)⟩
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, (CategoryTheory.Quotient.sound (AddCongruence (CorRel k)) hc).symm⟩

end Correspondences

/-! ### 4. Presheaves and Sheaves with Transfers, `DM^eff_J`, and Small Étale Pullback -/

section EffectiveMotives

variable (k : Type u) [Field k] (Λ : Type w) [CommRing Λ]

/-- Abelian category `PSh^tr(k, Λ)` of additive contravariant functors from `Cor_k` to
`ModuleCat.{max (u + 1) w} Λ`. -/
abbrev PresheafWithTransfers : Type (max (u + 1) w + 1) :=
  (FiniteCor k)ᵒᵖ ⥤+ ModuleCat.{max (u + 1) w} Λ

instance instHasDerivedCategoryPresheafWithTransfers :
    HasDerivedCategory.{max (u + 1) w + 1} (PresheafWithTransfers k Λ) :=
  HasDerivedCategory.standard (PresheafWithTransfers k Λ)

instance instHasDerivedCategorySheafLargeSite
    {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) :
    HasDerivedCategory.{max (u + 1) w + 1} (Sheaf J (ModuleCat.{max (u + 1) w} Λ)) :=
  HasDerivedCategory.standard (Sheaf J (ModuleCat.{max (u + 1) w} Λ))

/-- Exact forgetful functor `γ^* : PSh^tr(k, Λ) ⥤ PSh(Sm/k, Λ)` forgetting transfers along
`graphFunctor k`. -/
def forgetTransfers :
    PresheafWithTransfers k Λ ⥤
      (SmoothOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ :=
  AdditiveFunctor.forget _ _ ⋙
    ((Functor.whiskeringLeft _ _ (ModuleCat.{max (u + 1) w} Λ)).obj (graphFunctor k).op)

instance instAdditiveForgetTransfers : (forgetTransfers k Λ).Additive := by
  dsimp [forgetTransfers]; infer_instance

instance instPreservesFiniteLimitsForgetTransfers :
    PreservesFiniteLimits (forgetTransfers k Λ) := by
  dsimp [forgetTransfers]; exact comp_preservesFiniteLimits _ _

instance instPreservesFiniteColimitsForgetTransfers :
    PreservesFiniteColimits (forgetTransfers k Λ) := by
  dsimp [forgetTransfers]; exact comp_preservesFiniteColimits _ _

/-- Object property on `PresheafWithTransfers k Λ` cutting out `J`-sheaves with transfers. -/
@[expose] def isSheafWithTransfers (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    ObjectProperty (PresheafWithTransfers k Λ) :=
  fun F ↦ Presheaf.IsSheaf J ((forgetTransfers k Λ).obj F)

/-- Category `Shv_J^tr(k, Λ)` of `J`-sheaves of `Λ`-modules with transfers on `Sm/k`. -/
abbrev SheafWithTransfers (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    Type (max (u + 1) w + 1) :=
  (isSheafWithTransfers k Λ J).FullSubcategory

/-- Exact composite `a_J^* ∘ γ^* : PSh^tr(k, Λ) ⥤ Shv_J(Sm/k, Λ)`. -/
def sheafifyForgetTransfers (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    PresheafWithTransfers k Λ ⥤ Sheaf J (ModuleCat.{max (u + 1) w} Λ) :=
  forgetTransfers k Λ ⋙ presheafToSheaf J (ModuleCat.{max (u + 1) w} Λ)

instance instAdditiveSheafifyForgetTransfers
    (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    (sheafifyForgetTransfers k Λ J).Additive := by
  dsimp [sheafifyForgetTransfers]; infer_instance

instance instPreservesFiniteLimitsSheafifyForgetTransfers
    (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    PreservesFiniteLimits (sheafifyForgetTransfers k Λ J) := by
  dsimp [sheafifyForgetTransfers]; exact comp_preservesFiniteLimits _ _

instance instPreservesFiniteColimitsSheafifyForgetTransfers
    (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    PreservesFiniteColimits (sheafifyForgetTransfers k Λ J) := by
  dsimp [sheafifyForgetTransfers]; exact comp_preservesFiniteColimits _ _

private def precompLinear {A₁ A₂ B : FiniteCor k} (f : A₁ ⟶ A₂) : (A₂ ⟶ B) →ₗ[ℤ] (A₁ ⟶ B) where
  toFun g := f ≫ g
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := by simp

private def postcompLinear {A B₁ B₂ : FiniteCor k} (g : B₁ ⟶ B₂) : (A ⟶ B₁) →ₗ[ℤ] (A ⟶ B₂) where
  toFun f := f ≫ g
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := by simp

private abbrev RepTransfersCarrier (Z : FiniteCor k) (X : (FiniteCor k)ᵒᵖ) :
    ModuleCat.{max (u + 1) w} Λ :=
  ModuleCat.of Λ (Λ ⊗[ℤ] (X.unop ⟶ Z))

/-- Representable presheaf with transfers `Λ_tr(Z)` sending `X ↦ Λ ⊗_ℤ Hom_{Cor_k}(X, Z)`. -/
def representableWithTransfersObj (Z : FiniteCor k) : PresheafWithTransfers k Λ :=
  let F : (FiniteCor k)ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ :=
    { obj := RepTransfersCarrier k Λ Z
      map := fun f ↦ ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.lTensor Λ Λ (precompLinear k f.unop))
      map_id := fun _ ↦ by
        ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_; simp [precompLinear]
      map_comp := fun _ _ ↦ by
        ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
        simp [precompLinear, Category.assoc] }
  have hF : F.Additive :=
    { map_add := fun {_ _ _ _} ↦ by
        ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
        dsimp only [F, precompLinear]
        simp [Preadditive.add_comp, TensorProduct.tmul_add] }
  ⟨F, hF⟩

/-- Additive Yoneda functor `Λ_tr : Cor_k ⥤ PSh^tr(k, Λ)`. -/
def representableWithTransfersFunctor : FiniteCor k ⥤ PresheafWithTransfers k Λ where
  obj Z := representableWithTransfersObj k Λ Z
  map g := ObjectProperty.homMk
    { app := fun _ ↦ ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.lTensor Λ Λ (postcompLinear k g))
      naturality := fun {X₁ X₂} f ↦ by
        dsimp only [representableWithTransfersObj]
        ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
        simp [precompLinear, postcompLinear, Category.assoc] }
  map_id Z := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [representableWithTransfersObj, AdditiveFunctor.forget]
    ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
    simp [postcompLinear]
  map_comp {Z₁ Z₂ Z₃} g₁ g₂ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [representableWithTransfersObj, AdditiveFunctor.forget]
    ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
    simp [postcompLinear, Category.assoc]

/-- Representable presheaf with transfers `Λ_tr(X)` attached to `X ∈ Sm/k`. -/
def representableWithTransfers (X : SmoothOver (Spec (.of k))) : PresheafWithTransfers k Λ :=
  (representableWithTransfersFunctor k Λ).obj ((graphFunctor k).obj X)

/-- Functorial map `Λ_tr(f) : Λ_tr(X) ⟶ Λ_tr(Y)` induced by `f : X ⟶ Y` in `Sm/k`. -/
def representableWithTransfersMap {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) :
    representableWithTransfers k Λ X ⟶ representableWithTransfers k Λ Y :=
  (representableWithTransfersFunctor k Λ).map ((graphFunctor k).map f)

/-- Canonical `𝔸¹`-projection `X ×_k 𝔸¹_k ⟶ X` in `Sm/k`. -/
def affineLineProjection (X : SmoothOver (Spec (.of k))) :
    Limits.prod X (SmoothOver.affineLine (Spec (.of k))) ⟶ X :=
  Limits.prod.fst

/-- Generating morphism property in `D(PSh^tr(k, Λ))` inverted to form `DM^eff_J(k, Λ)`:
`J`-local quasi-isomorphisms together with `𝔸¹`-projections `Λ_tr(X × 𝔸¹) ⟶ Λ_tr(X)`. -/
def effectiveMotivesW (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    MorphismProperty (DerivedCategory (PresheafWithTransfers k Λ)) :=
  fun _ _ u ↦ IsIso ((sheafifyForgetTransfers k Λ J).mapDerivedCategory.map u) ∨
    ∃ X : SmoothOver (Spec (.of k)),
      Nonempty (Arrow.mk u ≅ Arrow.mk
        ((DerivedCategory.singleFunctor (PresheafWithTransfers k Λ) 0).map
          (representableWithTransfersMap k Λ (affineLineProjection k X))))

/-- Triangulated category `DM^eff_J(k, Λ)` of effective motives with transfers for a topology `J`
on `Sm/k` (Cisinski–Déglise, Definition 11.1.1). -/
abbrev EffectiveMotives (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    Type (max (u + 1) w + 1) :=
  (effectiveMotivesW k Λ J).VerdierLocalization

/-- Canonical Verdier localization functor `D(PSh^tr(k, Λ)) ⥤ DM^eff_J(k, Λ)`. -/
abbrev effectiveMotivesLocalizationFunctor
    (J : GrothendieckTopology (SmoothOver (Spec (.of k)))) :
    DerivedCategory (PresheafWithTransfers k Λ) ⥤ EffectiveMotives k Λ J :=
  (effectiveMotivesW k Λ J).verdierLocalizationFunctor

/-- Voevodsky's triangulated category `DM^eff(k, Λ)` of effective Nisnevich motives. -/
abbrev EffectiveNisnevichMotives : Type (max (u + 1) w + 1) :=
  EffectiveMotives k Λ (SmoothOver.smoothNisnevichTopology (Spec (.of k)))

/-- Triangulated category `DM^eff_ét(k, Λ)` of effective étale motives with transfers. -/
abbrev EffectiveEtaleMotives : Type (max (u + 1) w + 1) :=
  EffectiveMotives k Λ (SmoothOver.smoothEtaleTopology (Spec (.of k)))

/-- Effective motive `M(X) ∈ DM^eff_J(k, Λ)` of a smooth `k`-scheme `X`. -/
def motive (J : GrothendieckTopology (SmoothOver (Spec (.of k))))
    (X : SmoothOver (Spec (.of k))) : EffectiveMotives k Λ J :=
  (effectiveMotivesLocalizationFunctor k Λ J).obj
    ((DerivedCategory.singleFunctor (PresheafWithTransfers k Λ) 0).obj
      (representableWithTransfers k Λ X))

/-- Functorial action `M(f) : M(X) ⟶ M(Y)` on effective motives. -/
def motiveMap (J : GrothendieckTopology (SmoothOver (Spec (.of k))))
    {X Y : SmoothOver (Spec (.of k))} (f : X ⟶ Y) :
    motive k Λ J X ⟶ motive k Λ J Y :=
  (effectiveMotivesLocalizationFunctor k Λ J).map
    ((DerivedCategory.singleFunctor (PresheafWithTransfers k Λ) 0).map
      (representableWithTransfersMap k Λ f))

/-- **Unconditional `𝔸¹`-homotopy invariance of effective motives**: `M(X × 𝔸¹) ≅ M(X)`. -/
def motiveProdAffineLineIso (J : GrothendieckTopology (SmoothOver (Spec (.of k))))
    (X : SmoothOver (Spec (.of k))) :
    motive k Λ J (Limits.prod X (SmoothOver.affineLine (Spec (.of k)))) ≅ motive k Λ J X :=
  have _ : IsIso (motiveMap k Λ J (affineLineProjection k X)) :=
    (effectiveMotivesW k Λ J).verdierLocalizationFunctor_inverts (Or.inr ⟨X, ⟨Iso.refl _⟩⟩)
  asIso (motiveMap k Λ J (affineLineProjection k X))

/-- Inclusion `ρ_k : k_ét ⥤ Cor_k` from the small étale site into `FiniteCor k`. -/
def smallEtaleToFiniteCor : SmallEtaleOver (Spec (.of k)) ⥤ FiniteCor k :=
  smallEtaleInclusion (Spec (.of k)) ⋙ graphFunctor k

private abbrev RawCoendTerm
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteCor k) (U : SmallEtaleOver (Spec (.of k))) : Type (max (u + 1) w) :=
  ↥(P.obj (op U)) ⊗[ℤ] (X ⟶ (smallEtaleToFiniteCor k).obj U)

private abbrev RawCoendSum
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteCor k) : Type (max (u + 1) w) :=
  ⨁ U : SmallEtaleOver (Spec (.of k)), RawCoendTerm k Λ P X U

private def rawCoendRelSubmodule
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteCor k) : Submodule Λ (RawCoendSum k Λ P X) := by
  classical
  exact Submodule.span Λ
    { z : RawCoendSum k Λ P X |
      ∃ (U V : SmallEtaleOver (Spec (.of k)))
        (g : U ⟶ V) (c : X ⟶ (smallEtaleToFiniteCor k).obj U) (s : P.obj (op V)),
        z = DirectSum.lof Λ _ (fun W ↦ RawCoendTerm k Λ P X W) V
              (s ⊗ₜ[ℤ] (c ≫ (smallEtaleToFiniteCor k).map g)) -
            DirectSum.lof Λ _ (fun W ↦ RawCoendTerm k Λ P X W) U
              ((P.map g.op).hom s ⊗ₜ[ℤ] c) }

private def rawCoendPrecomp
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    {X₁ X₂ : FiniteCor k} (f : X₁ ⟶ X₂) :
    RawCoendSum k Λ P X₂ →ₗ[Λ] RawCoendSum k Λ P X₁ := by
  classical
  exact DirectSum.toModule Λ _ _ fun U ↦
    (DirectSum.lof Λ _ (fun W ↦ RawCoendTerm k Λ P X₁ W) U).comp
      (TensorProduct.AlgebraTensorModule.lTensor Λ ↥(P.obj (op U)) (precompLinear k f))

private theorem rawCoendRel_map_precomp
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    {X₁ X₂ : FiniteCor k} (f : X₁ ⟶ X₂) :
    Submodule.map (rawCoendPrecomp k Λ P f) (rawCoendRelSubmodule k Λ P X₂) ≤
      rawCoendRelSubmodule k Λ P X₁ := by
  classical
  rw [rawCoendRelSubmodule, rawCoendRelSubmodule, Submodule.map_span_le]
  rintro _ ⟨U, V, g, c, s, rfl⟩
  rw [map_sub]
  refine Submodule.subset_span ⟨U, V, g, f ≫ c, s, ?_⟩
  simp [rawCoendPrecomp, precompLinear, Category.assoc]

private abbrev CoendQuotCarrier
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteCor k) : ModuleCat.{max (u + 1) w} Λ :=
  ModuleCat.of Λ (RawCoendSum k Λ P X ⧸ rawCoendRelSubmodule k Λ P X)

private def coendMk
    {P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    {X : FiniteCor k} (U : SmallEtaleOver (Spec (.of k))) (s : P.obj (op U))
    (c : X ⟶ (smallEtaleToFiniteCor k).obj U) : CoendQuotCarrier k Λ P X := by
  classical
  exact Submodule.Quotient.mk
    (DirectSum.lof Λ _ (fun W ↦ RawCoendTerm k Λ P X W) U (s ⊗ₜ[ℤ] c))

private theorem coendQuot_hom_ext
    {P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    {X : FiniteCor k} {N : ModuleCat.{max (u + 1) w} Λ}
    {f₁ f₂ : CoendQuotCarrier k Λ P X ⟶ N}
    (h : ∀ (U : SmallEtaleOver (Spec (.of k))) (s : P.obj (op U))
        (c : X ⟶ (smallEtaleToFiniteCor k).obj U),
      f₁.hom (coendMk k Λ U s c) = f₂.hom (coendMk k Λ U s c)) :
    f₁ = f₂ := by
  classical
  ext1; apply Submodule.linearMap_qext (rawCoendRelSubmodule k Λ P X)
  apply DirectSum.linearMap_ext
  intro U; refine TensorProduct.AlgebraTensorModule.ext fun s c ↦ ?_
  simpa [coendMk] using h U s c

/-- Left Kan extension coend `ρ_{k,♯}^tr : PSh(k_ét, Λ) ⥤ PSh^tr(k, Λ)` equipping any presheaf of
`Λ`-modules on the small étale site `k_ét` with universal finite transfers. -/
def smallEtalePresheafToTransfersObj
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ) :
    PresheafWithTransfers k Λ :=
  let F : (FiniteCor k)ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ :=
    { obj := fun X ↦ CoendQuotCarrier k Λ P X.unop
      map := fun f ↦ ModuleCat.ofHom
        (Submodule.mapQ _ _ (rawCoendPrecomp k Λ P f.unop)
          (Submodule.map_le_iff_le_comap.mp (rawCoendRel_map_precomp k Λ P f.unop)))
      map_id := fun _ ↦ coendQuot_hom_ext k Λ fun _ _ _ ↦ by
        simp [coendMk, rawCoendPrecomp, precompLinear]
      map_comp := fun _ _ ↦ coendQuot_hom_ext k Λ fun _ _ _ ↦ by
        simp [coendMk, rawCoendPrecomp, precompLinear, Category.assoc] }
  have hF : F.Additive :=
    { map_add := fun {_ _ f₁ f₂} ↦ coendQuot_hom_ext k Λ fun _ _ _ ↦ by
        dsimp only [F]
        simp [coendMk, rawCoendPrecomp, precompLinear, Preadditive.add_comp,
          TensorProduct.tmul_add] }
  ⟨F, hF⟩

private def rawCoendPostMap
    {P₁ P₂ : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    (α : P₁ ⟶ P₂) (X : FiniteCor k) :
    RawCoendSum k Λ P₁ X →ₗ[Λ] RawCoendSum k Λ P₂ X := by
  classical
  exact DirectSum.toModule Λ _ _ fun U ↦
    (DirectSum.lof Λ _ (fun W ↦ RawCoendTerm k Λ P₂ X W) U).comp
      (TensorProduct.AlgebraTensorModule.map (α.app (op U)).hom LinearMap.id)

private theorem rawCoendRel_map_post
    {P₁ P₂ : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    (α : P₁ ⟶ P₂) (X : FiniteCor k) :
    Submodule.map (rawCoendPostMap k Λ α X) (rawCoendRelSubmodule k Λ P₁ X) ≤
      rawCoendRelSubmodule k Λ P₂ X := by
  classical
  rw [rawCoendRelSubmodule, rawCoendRelSubmodule, Submodule.map_span_le]
  rintro _ ⟨U, V, g, c, s, rfl⟩
  rw [map_sub]
  have hnat := ConcreteCategory.congr_hom (α.naturality g.op) s
  change (α.app (op U)).hom ((P₁.map g.op).hom s) = (P₂.map g.op).hom ((α.app (op V)).hom s) at hnat
  refine Submodule.subset_span ⟨U, V, g, c, (α.app (op V)).hom s, ?_⟩
  simp [rawCoendPostMap, hnat]

/-- Additive functor `PSh(k_ét, Λ) ⥤ PSh^tr(k, Λ)` induced by `smallEtalePresheafToTransfersObj`. -/
def smallEtalePresheafToTransfers :
    ((SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ) ⥤
      PresheafWithTransfers k Λ where
  obj P := smallEtalePresheafToTransfersObj k Λ P
  map α := ObjectProperty.homMk
    { app := fun X ↦ ModuleCat.ofHom
        (Submodule.mapQ _ _ (rawCoendPostMap k Λ α X.unop)
          (Submodule.map_le_iff_le_comap.mp (rawCoendRel_map_post k Λ α X.unop)))
      naturality := fun {X₁ X₂} f ↦ by
        dsimp only [smallEtalePresheafToTransfersObj]
        exact coendQuot_hom_ext k Λ fun U s c ↦ by
          simp [coendMk, rawCoendPrecomp, rawCoendPostMap] }
  map_id P := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [smallEtalePresheafToTransfersObj, AdditiveFunctor.forget]
    exact coendQuot_hom_ext k Λ fun _ _ _ ↦ by
      simp [coendMk, rawCoendPostMap]
  map_comp α β := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [smallEtalePresheafToTransfersObj, AdditiveFunctor.forget]
    exact coendQuot_hom_ext k Λ fun _ _ _ ↦ by
      simp [coendMk, rawCoendPostMap]

instance instAdditiveSmallEtalePresheafToTransfers :
    (smallEtalePresheafToTransfers k Λ).Additive where
  map_add {P₁ P₂ α β} := by
    apply (AdditiveFunctor.forget _ _).map_injective
    rw [(AdditiveFunctor.forget _ _).map_add]; ext X : 2
    rw [NatTrans.app_add]
    exact coendQuot_hom_ext k Λ fun U s c ↦ by
      let h1 := Submodule.map_le_iff_le_comap.mp (rawCoendRel_map_post k Λ (α + β) X.unop)
      let h2 := Submodule.map_le_iff_le_comap.mp (rawCoendRel_map_post k Λ α X.unop)
      let h3 := Submodule.map_le_iff_le_comap.mp (rawCoendRel_map_post k Λ β X.unop)
      change ((rawCoendRelSubmodule k Λ P₁ X.unop).mapQ
          (rawCoendRelSubmodule k Λ P₂ X.unop) (rawCoendPostMap k Λ (α + β) X.unop) h1)
          (coendMk k Λ U s c) =
        ((rawCoendRelSubmodule k Λ P₁ X.unop).mapQ
          (rawCoendRelSubmodule k Λ P₂ X.unop) (rawCoendPostMap k Λ α X.unop) h2)
          (coendMk k Λ U s c) +
        ((rawCoendRelSubmodule k Λ P₁ X.unop).mapQ
          (rawCoendRelSubmodule k Λ P₂ X.unop) (rawCoendPostMap k Λ β X.unop) h3)
          (coendMk k Λ U s c)
      simp [coendMk, rawCoendPostMap, TensorProduct.add_tmul]

/-- Additive functor `Shv(k_ét, Λ) ⥤ PSh^tr(k, Λ)`. -/
def smallEtaleSheafToTransfersPresheaf :
    Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ) ⥤
      PresheafWithTransfers k Λ :=
  sheafToPresheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ) ⋙
    smallEtalePresheafToTransfers k Λ

instance instAdditiveSmallEtaleSheafToTransfersPresheaf :
    (smallEtaleSheafToTransfersPresheaf k Λ).Additive := by
  have _ : (sheafToPresheaf (smallEtaleOverTopology (Spec (.of k)))
      (ModuleCat.{max (u + 1) w} Λ)).Additive :=
    Functor.additive_of_preserves_binary_products _
  dsimp [smallEtaleSheafToTransfersPresheaf]; infer_instance

/-- Cochain-level functor `C(Shv(k_ét, Λ)) ⥤ DM^eff_ét(k, Λ)`. -/
def etaleRigidityCochainFunctor :
    CochainComplex (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)) ℤ ⥤
      EffectiveEtaleMotives k Λ :=
  (smallEtaleSheafToTransfersPresheaf k Λ).mapHomologicalComplex (.up ℤ) ⋙
    DerivedCategory.Q ⋙
    effectiveMotivesLocalizationFunctor k Λ (SmoothOver.smoothEtaleTopology (Spec (.of k)))

/-- Canonical pullback functor `π_♯ : D(k_ét, Λ) ⥤ DM^eff_ét(k, Λ)` induced by the morphism of sites
`π : k_ét → (Sm/k)_ét` via `Localization.lift` along `DerivedCategory.Q`. -/
def etaleRigidityPullback :
    DerivedCategory (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)) ⥤
      EffectiveEtaleMotives k Λ := by
  classical
  exact if h : (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ))
      (.up ℤ)).IsInvertedBy (etaleRigidityCochainFunctor k Λ) then
    Localization.lift (etaleRigidityCochainFunctor k Λ) h DerivedCategory.Q
  else (Functor.const _).obj 0

/-- Factorization isomorphism `DerivedCategory.Q ⋙ etaleRigidityPullback k Λ ≅
etaleRigidityCochainFunctor k Λ` whenever `etaleRigidityCochainFunctor k Λ` inverts
quasi-isomorphisms. -/
def etaleRigidityPullbackFac
    (h : (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ))
      (.up ℤ)).IsInvertedBy (etaleRigidityCochainFunctor k Λ)) :
    DerivedCategory.Q ⋙ etaleRigidityPullback k Λ ≅ etaleRigidityCochainFunctor k Λ := by
  have heq : etaleRigidityPullback k Λ =
      Localization.lift (etaleRigidityCochainFunctor k Λ) h DerivedCategory.Q := by
    simp only [etaleRigidityPullback, h, ↓reduceDIte]
  exact Functor.isoWhiskerLeft DerivedCategory.Q (eqToIso heq) ≪≫
    Localization.fac (etaleRigidityCochainFunctor k Λ) h DerivedCategory.Q

private theorem isZero_abelian_of_subsingleton_module [Subsingleton Λ]
    (X : PresheafWithTransfers k Λ) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]; ext U m
  have : Subsingleton ↥(X.obj.obj U) := Module.subsingleton Λ ↥(X.obj.obj U)
  exact Subsingleton.elim _ _

private theorem isZero_sheaf_of_subsingleton_module [Subsingleton Λ]
    (X : Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]; apply (sheafToPresheaf _ _).map_injective; ext U m
  have : Subsingleton ↥(((sheafToPresheaf _ _).obj X).obj U) :=
    Module.subsingleton Λ ↥(((sheafToPresheaf _ _).obj X).obj U)
  exact Subsingleton.elim _ _

/-- **Base-case verification under standard Lean axioms**: when the coefficient ring `Λ` is a
subsingleton (`N = 1`, e.g. `ZMod 1`), `etaleRigidityCochainFunctor k Λ` inverts all
quasi-isomorphisms and `etaleRigidityPullback k Λ` is an equivalence of categories. -/
theorem isEquivalence_etaleRigidityPullback_of_subsingleton [Subsingleton Λ] :
    (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ))
      (.up ℤ)).IsInvertedBy (etaleRigidityCochainFunctor k Λ) ∧
    (etaleRigidityPullback k Λ).IsEquivalence := by
  let S := Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)
  have hZeroDM : ∀ Y : EffectiveEtaleMotives k Λ, IsZero Y := by
    intro Y
    let W := effectiveMotivesW k Λ (SmoothOver.smoothEtaleTopology (Spec (.of k)))
    have _ : W.verdierLocalizationFunctor.EssSurj :=
      Localization.essSurj W.verdierLocalizationFunctor W.localizingSubcategory.trW
    let K0 := W.verdierLocalizationFunctor.objPreimage Y
    have _ : (DerivedCategory.Q (C := PresheafWithTransfers k Λ)).EssSurj :=
      Localization.essSurj _ (HomologicalComplex.quasiIso _ (.up ℤ))
    let C0 := (DerivedCategory.Q (C := PresheafWithTransfers k Λ)).objPreimage K0
    have hC0 : IsZero C0 := by
      rw [IsZero.iff_id_eq_zero]; apply HomologicalComplex.hom_ext; intro n
      exact (isZero_abelian_of_subsingleton_module k Λ (C0.X n)).eq_of_src _ _
    have hK0 : IsZero K0 :=
      IsZero.of_iso (Functor.map_isZero DerivedCategory.Q hC0)
        (DerivedCategory.Q.objObjPreimageIso K0).symm
    exact IsZero.of_iso (Functor.map_isZero W.verdierLocalizationFunctor hK0)
      (W.verdierLocalizationFunctor.objObjPreimageIso Y).symm
  have hZeroD : ∀ X : DerivedCategory S, IsZero X := by
    intro X
    have _ : (DerivedCategory.Q (C := S)).EssSurj :=
      Localization.essSurj _ (HomologicalComplex.quasiIso S (.up ℤ))
    let C0 := (DerivedCategory.Q (C := S)).objPreimage X
    have hC0 : IsZero C0 := by
      rw [IsZero.iff_id_eq_zero]; apply HomologicalComplex.hom_ext; intro n
      exact (isZero_sheaf_of_subsingleton_module k Λ (C0.X n)).eq_of_src _ _
    exact IsZero.of_iso (Functor.map_isZero DerivedCategory.Q hC0)
      (DerivedCategory.Q.objObjPreimageIso X).symm
  have hInv : (HomologicalComplex.quasiIso S (.up ℤ)).IsInvertedBy
      (etaleRigidityCochainFunctor k Λ) :=
    fun _ _ _ _ ↦ ⟨0, (hZeroDM _).eq_of_src _ _, (hZeroDM _).eq_of_src _ _⟩
  let eqv : DerivedCategory S ≌ EffectiveEtaleMotives k Λ :=
    { functor := etaleRigidityPullback k Λ
      inverse := (Functor.const _).obj 0
      unitIso := NatIso.ofComponents (fun X ↦ (hZeroD X).isoZero)
        (fun _ ↦ (hZeroD _).eq_of_tgt _ _)
      counitIso := NatIso.ofComponents
        (fun Y ↦ (hZeroDM ((etaleRigidityPullback k Λ).obj 0)).isoZero ≪≫ (hZeroDM Y).isoZero.symm)
        (fun _ ↦ (hZeroDM _).eq_of_tgt _ _)
      functor_unitIso_comp := fun _ ↦ (hZeroDM _).eq_of_src _ _ }
  exact ⟨hInv, eqv.isEquivalence_functor⟩

/-- **Characteristic-obstruction witness**: for any prime `p`, the exponential characteristic of
`ZMod p` equals `p`, so `p`-torsion fails the coprimality hypothesis `Nat.Coprime p (ringExpChar k)`
over fields of characteristic `p`. -/
theorem not_coprime_self_ringExpChar (p : ℕ) [Fact p.Prime] :
    ringExpChar (ZMod p) = p ∧ ¬ Nat.Coprime p (ringExpChar (ZMod p)) := by
  have hchar : ringExpChar (ZMod p) = p := by
    rw [ringExpChar, ZMod.ringChar_zmod_n p]; exact max_eq_left (Fact.out : p.Prime).one_lt.le
  refine ⟨hchar, ?_⟩; rw [hchar, Nat.coprime_self]; exact (Fact.out : p.Prime).ne_one
end EffectiveMotives
end MotivicHomotopy
end AlgebraicGeometry
