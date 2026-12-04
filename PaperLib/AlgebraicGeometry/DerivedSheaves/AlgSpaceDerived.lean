module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.DerivedTensor.Basic
public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import PaperLib.AlgebraicGeometry.Sites.AlgSpaceEtale
public import PaperLib.CategoryTheory.Triangulated.DerivedCategory.GrothendieckSmall
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Derived Categories, Derived Six-Functor Interfaces, and Support on Algebraic Spaces

Building on `PaperLib.AlgebraicGeometry.Sites.AlgSpaceEtale`, this module constructs the
unbounded derived category `DerivedCat X` (`D(X) := D(Mod(X))`) of module sheaves on the small
étale site of an algebraic space `X : AlgSpace.{u}`, its six-functor interfaces (`derivedTensor`,
`derivedInternalHomObj`, `derivedPushforward`, `derivedPullback`, `derivedUpperTimes`,
`dqcCohomologator`, `twistedInverseImage`), unconditional equivalence/adjoint instances along
isomorphisms and at `derivedStructureSheaf X`, standard derived subcategories (`isDerivedQcoh`,
`isDerivedBoundedQcoh`, `isDerivedPerfect`, `isDerivedPseudocoherent`,
`isDerivedBoundedPseudocoherentQcoh`, and its legacy alias `isDerivedCohBounded`,
`isInvertibleDerived`), étale-stalk support (`suppMod`, `suppObj`, `IsSupportedOn`,
`isDerivedQcohSupported`), and concrete examples over `Spec k`.

## Main declarations

- `AlgebraicGeometry.AlgSpace.DerivedCat`, `AlgebraicGeometry.AlgSpace.derivedSingle`,
  `AlgebraicGeometry.AlgSpace.derivedStructureSheaf`, `AlgebraicGeometry.AlgSpace.cohomologySheaf`,
  `AlgebraicGeometry.AlgSpace.derivedTensor`,
  `AlgebraicGeometry.AlgSpace.derivedTensorUnitLeftIso`,
  `AlgebraicGeometry.AlgSpace.derivedTensorSymmNatIso`,
  `AlgebraicGeometry.AlgSpace.derivedTensorUnitRightIso`,
  `AlgebraicGeometry.AlgSpace.derivedTensorShiftLeftIso`,
  `AlgebraicGeometry.AlgSpace.derivedInternalHomObj`,
  `AlgebraicGeometry.AlgSpace.derivedTensorInternalHomAdjunction`,
  `AlgebraicGeometry.AlgSpace.derivedPushforward`, `AlgebraicGeometry.AlgSpace.derivedPullback`,
  `AlgebraicGeometry.AlgSpace.derivedPullbackPushforwardAdjunction`,
  `AlgebraicGeometry.AlgSpace.derivedUpperTimes`,
  `AlgebraicGeometry.AlgSpace.derivedPushforwardUpperTimesAdjunction`.
- `AlgebraicGeometry.AlgSpace.derivedPushforwardExactIso`,
  `AlgebraicGeometry.AlgSpace.derivedPushforwardEquivalenceOfIsIso`,
  `AlgebraicGeometry.AlgSpace.instIsEquivalenceDerivedPushforwardOfIsIso`,
  `AlgebraicGeometry.AlgSpace.instIsRightAdjointDerivedPushforwardOfIsIso`,
  `AlgebraicGeometry.AlgSpace.derivedPushforwardIdIso`,
  `AlgebraicGeometry.AlgSpace.derivedPullbackIdIso`,
  `AlgebraicGeometry.AlgSpace.instIsLeftAdjointDerivedTensorFlipStructureSheaf`,
  `AlgebraicGeometry.AlgSpace.derivedInternalHomStructureSheafIso`.
- `AlgebraicGeometry.AlgSpace.isDerivedQcoh`, `AlgebraicGeometry.AlgSpace.DerivedQcohCat`,
  `AlgebraicGeometry.AlgSpace.dqcInclusion`, `AlgebraicGeometry.AlgSpace.dqcCohomologator`,
  `AlgebraicGeometry.AlgSpace.dqcInclusionAdjunction`,
  `AlgebraicGeometry.AlgSpace.dqcDerivedPushforward`,
  `AlgebraicGeometry.AlgSpace.twistedInverseImage`,
  `AlgebraicGeometry.AlgSpace.dqcPushforwardTwistedAdjunction`,
  `AlgebraicGeometry.AlgSpace.isDerivedBoundedQcoh`,
  `AlgebraicGeometry.AlgSpace.etaleOverRestrictDerived`,
  `AlgebraicGeometry.AlgSpace.IsFiniteFreeSliceMod`,
  `AlgebraicGeometry.AlgSpace.IsStrictlyPerfectSliceComplex`,
  `AlgebraicGeometry.AlgSpace.isDerivedPerfect`,
  `AlgebraicGeometry.AlgSpace.isDerivedPseudocoherent`,
  `AlgebraicGeometry.AlgSpace.isDerivedBoundedPseudocoherentQcoh`,
  `AlgebraicGeometry.AlgSpace.isDerivedCohBounded`,
  `AlgebraicGeometry.AlgSpace.isInvertibleDerived`,
  `AlgebraicGeometry.AlgSpace.suppMod`, `AlgebraicGeometry.AlgSpace.suppObj`,
  `AlgebraicGeometry.AlgSpace.IsSupportedOn`, `AlgebraicGeometry.AlgSpace.isDerivedQcohSupported`.
- `AlgebraicGeometry.AlgSpace.isDerivedPerfect_derivedStructureSheaf`,
  `AlgebraicGeometry.AlgSpace.isDerivedPseudocoherent_derivedStructureSheaf`,
  `AlgebraicGeometry.AlgSpace.isDerivedBoundedPseudocoherentQcoh_derivedStructureSheaf`,
  `AlgebraicGeometry.AlgSpace.isDerivedCohBounded_derivedStructureSheaf`,
  `AlgebraicGeometry.AlgSpace.isInvertibleDerived_derivedStructureSheaf`,
  `AlgebraicGeometry.AlgSpace.not_isInvertibleDerived_zero_ofScheme_spec`,
  `AlgebraicGeometry.AlgSpace.suppObj_derivedStructureSheaf_ofScheme_spec`.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite Pretriangulated
  Triangulated ZeroObject
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped AlgebraicGeometry.AlgSpace PaperLib.DerivedCategory.Small

namespace AlgebraicGeometry.AlgSpace

universe u

/-! ### 1. Unbounded derived category `DerivedCat X` and derived six-functor interfaces -/

section DerivedSixFunctors

/-- Scoped `HasKInjectiveResolutions` instance on `Modules X`. -/
scoped instance instHasKInjectiveResolutionsModules (X : AlgSpace.{u}) :
    TauCeti.HasKInjectiveResolutions (Modules X) :=
  PaperLib.CategoryTheory.IsGrothendieckAbelian.instHasKInjectiveResolutions

/-- Scoped `(u + 1)`-locally-small `HasDerivedCategory` instance on `Modules X`. -/
scoped instance instHasDerivedCategoryModules (X : AlgSpace.{u}) :
    HasDerivedCategory.{u + 1} (Modules X) :=
  PaperLib.CategoryTheory.hasDerivedCategoryOfHasKInjectiveResolutions

/-- The unbounded derived category `D(X) := D(Mod(X))` of `𝒪_X`-modules on the small étale site
`EtaleSite X` (Stacks Tag 03LT). -/
abbrev DerivedCat (X : AlgSpace.{u}) : Type (u + 2) :=
  DerivedCategory (Modules X)

/-- Scoped arbitrary `(u + 1)`-indexed coproducts in `DerivedCat X`. -/
scoped instance instHasCoproductsDerivedCat (X : AlgSpace.{u}) :
    HasCoproducts.{u + 1} (DerivedCat X) :=
  PaperLib.DerivedCategory.hasCoproducts

/-- Scoped totalized tensor products of cochain complexes in `Modules X`. -/
scoped instance instHasTensorModules (X : AlgSpace.{u})
    (K L : CochainComplex (Modules X) ℤ) : HomologicalComplex.HasTensor K L :=
  SheafOfModules.instHasTensor (commRingCatSheaf X) K L

/-- Scoped unbounded `K`-flat resolutions on `Modules X`. -/
scoped instance instHasKFlatResolutionsModules (X : AlgSpace.{u}) :
    CochainComplex.HasKFlatResolutions (Modules X) :=
  CochainComplex.instHasKFlatResolutionsSheafOfModules (commRingCatSheaf X)

/-- Degree-`n` single-complex embedding `Mod(X) ⥤ D(X)`. -/
abbrev derivedSingle (X : AlgSpace.{u}) (n : ℤ) : Modules X ⥤ DerivedCat X :=
  DerivedCategory.singleFunctor (Modules X) n

/-- The derived structure sheaf `𝒪_X[0] ∈ D(X)`. -/
def derivedStructureSheaf (X : AlgSpace.{u}) : DerivedCat X :=
  (derivedSingle X 0).obj (structureModule X)

/-- Degree-`n` cohomology sheaf functor `ℋ^n : D(X) ⥤ Mod(X)`. -/
abbrev cohomologySheaf (X : AlgSpace.{u}) (n : ℤ) : DerivedCat X ⥤ Modules X :=
  DerivedCategory.homologyFunctor (Modules X) n

/-- Canonical isomorphism `ℋ^n((derivedSingle X n).obj M) ≅ M`. -/
def derivedSingleCohomologyIso (X : AlgSpace.{u}) (n : ℤ) (M : Modules X) :
    (cohomologySheaf X n).obj ((derivedSingle X n).obj M) ≅ M :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso (Modules X) n).app M

/-- Model-independent derived tensor bifunctor `- ⊗^L_X - : D(X) ⥤ D(X) ⥤ D(X)`. -/
abbrev derivedTensor (X : AlgSpace.{u}) : DerivedCat X ⥤ DerivedCat X ⥤ DerivedCat X :=
  DerivedCategory.derivedTensor (Modules X)

/-- Scoped shift compatibility of `(derivedTensor X).obj K`. -/
scoped instance instCommShiftDerivedTensorObj {X : AlgSpace.{u}} (K : DerivedCat X) :
    ((derivedTensor X).obj K).CommShift ℤ :=
  DerivedCategory.commShiftDerivedTensorObj K

/-- Koszul symmetry `derivedTensor X ≅ (derivedTensor X).flip`. -/
def derivedTensorSymmNatIso (X : AlgSpace.{u}) :
    derivedTensor X ≅ (derivedTensor X).flip :=
  DerivedCategory.derivedTensorSymmNatIso (Modules X)

private lemma isZero_derivedTensorObj_zero {X : AlgSpace.{u}} (K : DerivedCat X) :
    IsZero (((derivedTensor X).obj K).obj (0 : DerivedCat X)) := by
  obtain ⟨P, π, hπ, hKFlat⟩ :=
    CochainComplex.HasKFlatResolutions.exists_quasiIso_isKFlat (DerivedCategory.Q.objPreimage K)
  have : QuasiIso π := hπ
  have : P.IsKFlat := hKFlat
  let eK : DerivedCategory.Q.obj P ≅ K :=
    asIso (DerivedCategory.Q.map π) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let B : CochainComplex (Modules X) ℤ := 0
  have hBZ : IsZero (DerivedCategory.Q.obj B) :=
    DerivedCategory.Q.map_isZero (Limits.isZero_zero _)
  let eZ : (0 : DerivedCat X) ≅ DerivedCategory.Q.obj B :=
    (Limits.isZero_zero _).iso hBZ
  have hTensorHom0 : HomologicalComplex.tensorHom (𝟙 P) (0 : B ⟶ B) = 0 := by
    ext j : 1
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q _ ↦ ?_
    simp [HomologicalComplex.tensorHom]
  have hNat := DerivedCategory.derivedTensorModelIso_hom_naturality (𝟙 P) (0 : B ⟶ B)
  have hLHS :
      ((DerivedCategory.derivedTensor (Modules X)).map (DerivedCategory.Q.map (𝟙 P))).app
          (DerivedCategory.Q.obj B) ≫
        ((DerivedCategory.derivedTensor (Modules X)).obj (DerivedCategory.Q.obj P)).map
          (DerivedCategory.Q.map (0 : B ⟶ B)) =
      𝟙 (((DerivedCategory.derivedTensor (Modules X)).obj (DerivedCategory.Q.obj P)).obj
          (DerivedCategory.Q.obj B)) := by
    have h0Id : DerivedCategory.Q.map (0 : B ⟶ B) = 𝟙 (DerivedCategory.Q.obj B) :=
      hBZ.eq_of_src _ _
    rw [h0Id, DerivedCategory.Q.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  have hRHS :
      (DerivedCategory.derivedTensorModelIso P B).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 P) (0 : B ⟶ B)) = 0 := by
    rw [hTensorHom0, Functor.map_zero, Limits.comp_zero]
  rw [hLHS, hRHS, Category.id_comp] at hNat
  have hModelZero : IsZero (((derivedTensor X).obj (DerivedCategory.Q.obj P)).obj
      (DerivedCategory.Q.obj B)) := by
    rw [IsZero.iff_id_eq_zero]
    rw [← (DerivedCategory.derivedTensorModelIso P B).hom_inv_id, hNat, Limits.zero_comp]
  exact hModelZero.of_iso
    (((derivedTensor X).mapIso eK.symm).app (0 : DerivedCat X) ≪≫
      ((derivedTensor X).obj (DerivedCategory.Q.obj P)).mapIso eZ)

/-- Scoped zero-morphism preservation on `((derivedTensor X).obj K)`. -/
scoped instance instPreservesZeroMorphismsDerivedTensorObj {X : AlgSpace.{u}}
    (K : DerivedCat X) : ((derivedTensor X).obj K).PreservesZeroMorphisms where
  map_zero A B := by
    have hfac : (0 : A ⟶ B) = (0 : A ⟶ (0 : DerivedCat X)) ≫ (0 : (0 : DerivedCat X) ⟶ B) := by
      simp
    rw [hfac, Functor.map_comp]
    have h0 : ((derivedTensor X).obj K).map (0 : (0 : DerivedCat X) ⟶ B) = 0 :=
      (isZero_derivedTensorObj_zero K).eq_of_src _ _
    rw [h0, Limits.comp_zero]

/-- Scoped zero-morphism preservation on `((derivedTensor X).flip.obj K)`. -/
scoped instance instPreservesZeroMorphismsDerivedTensorFlipObj {X : AlgSpace.{u}}
    (K : DerivedCat X) : ((derivedTensor X).flip.obj K).PreservesZeroMorphisms where
  map_zero A B := by
    have hZ : IsZero (((derivedTensor X).flip.obj K).obj (0 : DerivedCat X)) :=
      (isZero_derivedTensorObj_zero K).of_iso
        (((derivedTensorSymmNatIso X).symm.app K).app (0 : DerivedCat X))
    have hfac : (0 : A ⟶ B) = (0 : A ⟶ (0 : DerivedCat X)) ≫ (0 : (0 : DerivedCat X) ⟶ B) := by
      simp
    rw [hfac, Functor.map_comp]
    have h0 : ((derivedTensor X).flip.obj K).map (0 : (0 : DerivedCat X) ⟶ B) = 0 :=
      hZ.eq_of_src _ _
    rw [h0, Limits.comp_zero]

/-- Left unitality `𝒪_X[0] ⊗^L_X (-) ≅ 𝟭 D(X)`. -/
def derivedTensorUnitLeftIso (X : AlgSpace.{u}) :
    (derivedTensor X).obj (derivedStructureSheaf X) ≅ 𝟭 (DerivedCat X) :=
  DerivedCategory.derivedTensorUnitLeftIso (Modules X)

/-- Right unitality `(-) ⊗^L_X 𝒪_X[0] ≅ 𝟭 D(X)`. -/
def derivedTensorUnitRightIso (X : AlgSpace.{u}) :
    (derivedTensor X).flip.obj (derivedStructureSheaf X) ≅ 𝟭 (DerivedCat X) :=
  (derivedTensorSymmNatIso X).symm.app (derivedStructureSheaf X) ≪≫ derivedTensorUnitLeftIso X

/-- Left shift compatibility `(K⟦n⟧) ⊗^L_X (-) ≅ (K ⊗^L_X (-)) ⋙ ⟦n⟧`. -/
def derivedTensorShiftLeftIso {X : AlgSpace.{u}} (K : DerivedCat X) (n : ℤ) :
    (derivedTensor X).obj (K⟦n⟧) ≅
      (derivedTensor X).obj K ⋙ CategoryTheory.shiftFunctor (DerivedCat X) n :=
  DerivedCategory.derivedTensorShiftLeftIso K n

/-- Derived internal Hom functor `ℝℋom_X(E, -) : D(X) ⥤ D(X)`, defined as the right adjoint to
`(-) ⊗^L_X E` whenever `((derivedTensor X).flip.obj E).IsLeftAdjoint` holds. -/
def derivedInternalHomObj {X : AlgSpace.{u}} (E : DerivedCat X)
    [((derivedTensor X).flip.obj E).IsLeftAdjoint] : DerivedCat X ⥤ DerivedCat X :=
  ((derivedTensor X).flip.obj E).rightAdjoint

/-- Canonical tensor--internal-Hom adjunction `((-) ⊗^L_X E) ⊣ ℝℋom_X(E, -)`. -/
def derivedTensorInternalHomAdjunction {X : AlgSpace.{u}} (E : DerivedCat X)
    [((derivedTensor X).flip.obj E).IsLeftAdjoint] :
    (derivedTensor X).flip.obj E ⊣ derivedInternalHomObj E :=
  Adjunction.ofIsLeftAdjoint ((derivedTensor X).flip.obj E)

/-- Unconditional `IsLeftAdjoint` instance for right tensoring with `𝒪_X[0]`. -/
scoped instance instIsLeftAdjointDerivedTensorFlipStructureSheaf (X : AlgSpace.{u}) :
    ((derivedTensor X).flip.obj (derivedStructureSheaf X)).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (derivedTensorUnitRightIso X).symm

/-- Canonical identification `ℝℋom_X(𝒪_X[0], -) ≅ 𝟭 D(X)`. -/
def derivedInternalHomStructureSheafIso (X : AlgSpace.{u}) :
    derivedInternalHomObj (derivedStructureSheaf X) ≅ 𝟭 (DerivedCat X) :=
  Adjunction.rightAdjointUniq
    (derivedTensorInternalHomAdjunction (derivedStructureSheaf X))
    (Adjunction.id.ofNatIsoLeft (derivedTensorUnitRightIso X).symm)

/-- Unconditional `IsLeftAdjoint` instance for right tensoring with `ℝℋom_X(𝒪_X[0], 𝒪_X[0])`. -/
scoped instance instIsLeftAdjointDerivedTensorFlipInternalHomStructureSheaf (X : AlgSpace.{u}) :
    ((derivedTensor X).flip.obj
      ((derivedInternalHomObj (derivedStructureSheaf X)).obj
        (derivedStructureSheaf X))).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso
    ((derivedTensorUnitRightIso X).symm ≪≫
      ((derivedTensor X).flip.mapIso
        ((derivedInternalHomStructureSheafIso X).app (derivedStructureSheaf X))).symm)

/-- Unbounded right derived direct image `Rf_* : D(Y) ⥤ D(X)` along any morphism `f : Y ⟶ X` of
algebraic spaces, computed via `K`-injective replacements. -/
def derivedPushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) : DerivedCat Y ⥤ DerivedCat X :=
  TauCeti.kInjectiveReplacement (Modules Y) ⋙
    (modulePushforward f).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

/-- Scoped additive structure on `derivedPushforward f`. -/
scoped instance instAdditiveDerivedPushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    (derivedPushforward f).Additive := by
  have : PreservesLimitsOfSize.{0, 0} (TauCeti.kInjectiveReplacement (Modules Y)) :=
    (TauCeti.kInjectiveReplacementAdjunction (Modules Y)).rightAdjoint_preservesLimits
  have : PreservesBinaryBiproducts (TauCeti.kInjectiveReplacement (Modules Y)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  have : (TauCeti.kInjectiveReplacement (Modules Y)).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact inferInstanceAs
    (TauCeti.kInjectiveReplacement (Modules Y) ⋙
      (modulePushforward f).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).Additive

/-- Unbounded left derived pullback `Lf^* : D(X) ⥤ D(Y)` along `f : Y ⟶ X`, defined as the left
adjoint to `derivedPushforward f` whenever `(derivedPushforward f).IsRightAdjoint` holds
(Stacks Tag 07A6). -/
def derivedPullback {Y X : AlgSpace.{u}} (f : Y ⟶ X) [(derivedPushforward f).IsRightAdjoint] :
    DerivedCat X ⥤ DerivedCat Y :=
  (derivedPushforward f).leftAdjoint

/-- Canonical derived pullback--pushforward adjunction `Lf^* ⊣ Rf_*`. -/
def derivedPullbackPushforwardAdjunction {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    [(derivedPushforward f).IsRightAdjoint] :
    derivedPullback f ⊣ derivedPushforward f :=
  Adjunction.ofIsRightAdjoint (derivedPushforward f)

/-- Right adjoint `f^× : D(X) ⥤ D(Y)` to `derivedPushforward f` on ambient derived categories
whenever `(derivedPushforward f).IsLeftAdjoint` holds (Stacks Tag 0E55). -/
def derivedUpperTimes {Y X : AlgSpace.{u}} (f : Y ⟶ X) [(derivedPushforward f).IsLeftAdjoint] :
    DerivedCat X ⥤ DerivedCat Y :=
  (derivedPushforward f).rightAdjoint

/-- Canonical adjunction `Rf_* ⊣ f^×` on ambient derived categories. -/
def derivedPushforwardUpperTimesAdjunction {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    [(derivedPushforward f).IsLeftAdjoint] :
    derivedPushforward f ⊣ derivedUpperTimes f :=
  Adjunction.ofIsLeftAdjoint (derivedPushforward f)

private def natIsoMapDerivedCategory {C₁ C₂ : Type (u + 2)} [Category.{u + 1} C₁]
    [Category.{u + 1} C₂] [Abelian C₁] [Abelian C₂] [HasDerivedCategory.{u + 1} C₁]
    [HasDerivedCategory.{u + 1} C₂] {F G : C₁ ⥤ C₂} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory where
  hom := NatTrans.mapDerivedCategory α.hom
  inv := NatTrans.mapDerivedCategory α.inv
  hom_inv_id := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    intro K
    simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.mapDerivedCategory_app_Q_obj,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc]
    have hcomp : (α.hom.mapHomologicalComplex (.up ℤ)).app K ≫
        (α.inv.mapHomologicalComplex (.up ℤ)).app K = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, α.hom_inv_id,
        NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
    rw [hcomp, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  inv_hom_id := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    intro K
    simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.mapDerivedCategory_app_Q_obj,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc]
    have hcomp : (α.inv.mapHomologicalComplex (.up ℤ)).app K ≫
        (α.hom.mapHomologicalComplex (.up ℤ)).app K = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, α.inv_hom_id,
        NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
    rw [hcomp, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl

/-- Whenever `modulePushforward f` preserves finite limits and colimits, `derivedPushforward f` is
canonically naturally isomorphic to `(modulePushforward f).mapDerivedCategory`. -/
def derivedPushforwardExactIso {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    [PreservesFiniteLimits (modulePushforward f)]
    [PreservesFiniteColimits (modulePushforward f)] :
    derivedPushforward f ≅ (modulePushforward f).mapDerivedCategory :=
  Functor.isoWhiskerLeft (TauCeti.kInjectiveReplacement (Modules Y))
      (modulePushforward f).mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (TauCeti.kInjectiveReplacementAdjunction (Modules Y)).counit)
      (modulePushforward f).mapDerivedCategory ≪≫
    Functor.leftUnitor _

/-- Canonical natural isomorphism `derivedPushforward (𝟙 X) ≅ 𝟭 (DerivedCat X)`. -/
def derivedPushforwardIdIso (X : AlgSpace.{u}) :
    derivedPushforward (𝟙 X) ≅ 𝟭 (DerivedCat X) :=
  derivedPushforwardExactIso (𝟙 X) ≪≫
    natIsoMapDerivedCategory (modulePushforwardIdIso X) ≪≫
    Functor.mapDerivedCategoryIdIso (Modules X)

/-- Every isomorphism `f : Y ⟶ X` of algebraic spaces induces an equivalence of unbounded derived
categories `DerivedCat Y ≌ DerivedCat X` whose forward functor is `derivedPushforward f`. -/
def derivedPushforwardEquivalenceOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    DerivedCat Y ≌ DerivedCat X :=
  CategoryTheory.Equivalence.mk (derivedPushforward f) (derivedPushforward (inv f))
    ((Functor.mapDerivedCategoryIdIso (Modules Y)).symm ≪≫
      natIsoMapDerivedCategory (modulePushforwardUnitIso f) ≪≫
      (Functor.mapDerivedCategoryCompIso (modulePushforward f) (modulePushforward (inv f))).symm ≪≫
      Functor.isoWhiskerLeft (modulePushforward f).mapDerivedCategory
        (derivedPushforwardExactIso (inv f)).symm ≪≫
      Functor.isoWhiskerRight (derivedPushforwardExactIso f).symm (derivedPushforward (inv f)))
    (Functor.isoWhiskerRight (derivedPushforwardExactIso (inv f)) (derivedPushforward f) ≪≫
      Functor.isoWhiskerLeft _ (derivedPushforwardExactIso f) ≪≫
      Functor.mapDerivedCategoryCompIso (modulePushforward (inv f)) (modulePushforward f) ≪≫
      natIsoMapDerivedCategory (modulePushforwardCounitIso f) ≪≫
      Functor.mapDerivedCategoryIdIso (Modules X))

/-- Along any isomorphism `f : Y ⟶ X`, `derivedPushforward f` is an equivalence of categories. -/
scoped instance instIsEquivalenceDerivedPushforwardOfIsIso {Y X : AlgSpace.{u}}
    (f : Y ⟶ X) [IsIso f] : (derivedPushforward f).IsEquivalence :=
  inferInstanceAs (derivedPushforwardEquivalenceOfIsIso f).functor.IsEquivalence

/-- Along any isomorphism `f : Y ⟶ X` (in particular `𝟙 X` and base-change projections along `𝟙`),
`derivedPushforward f` is unconditionally a right adjoint. -/
scoped instance instIsRightAdjointDerivedPushforwardOfIsIso {Y X : AlgSpace.{u}}
    (f : Y ⟶ X) [IsIso f] : (derivedPushforward f).IsRightAdjoint :=
  (derivedPushforwardEquivalenceOfIsIso f).symm.toAdjunction.isRightAdjoint

/-- Along any isomorphism `f : Y ⟶ X`, `derivedPullback f` is an equivalence of categories. -/
scoped instance instIsEquivalenceDerivedPullbackOfIsIso {Y X : AlgSpace.{u}}
    (f : Y ⟶ X) [IsIso f] : (derivedPullback f).IsEquivalence :=
  (derivedPullbackPushforwardAdjunction f).isEquivalence_left_of_isEquivalence_right

/-- Canonical isomorphism `Rf_* 𝒪_Y[0] ≅ 𝒪_X[0]` along an isomorphism `f : Y ⟶ X`. -/
def derivedPushforwardStructureSheafIsoOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    (derivedPushforward f).obj (derivedStructureSheaf Y) ≅ derivedStructureSheaf X :=
  (derivedPushforwardExactIso f).app (derivedStructureSheaf Y) ≪≫
    ((modulePushforward f).mapDerivedCategorySingleFunctor 0).app (structureModule Y) ≪≫
    (derivedSingle X 0).mapIso (modulePushforwardStructureIsoOfIsIso f)

/-- Canonical isomorphism `Lf^* 𝒪_X[0] ≅ 𝒪_Y[0]` along an isomorphism `f : Y ⟶ X`. -/
def derivedPullbackStructureSheafIsoOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    (derivedPullback f).obj (derivedStructureSheaf X) ≅ derivedStructureSheaf Y :=
  (derivedPullback f).mapIso (derivedPushforwardStructureSheafIsoOfIsIso f).symm ≪≫
    (asIso (derivedPullbackPushforwardAdjunction f).counit).app (derivedStructureSheaf Y)

/-- Canonical natural isomorphism `derivedPullback (𝟙 X) ≅ 𝟭 (DerivedCat X)`. -/
def derivedPullbackIdIso (X : AlgSpace.{u}) :
    derivedPullback (𝟙 X) ≅ 𝟭 (DerivedCat X) :=
  Adjunction.leftAdjointUniq
    (derivedPullbackPushforwardAdjunction (𝟙 X))
    (Adjunction.id.ofNatIsoRight (derivedPushforwardIdIso X).symm)

end DerivedSixFunctors

/-! ### 2. Derived subcategories (`D_qc`, `D^b_qc`, `Perf`, `D_pc`, `D^b_{pc,qc}`) and support -/

section SubcategoriesAndSupport

/-- The quasi-coherent derived object property `D_qc(X)` on `DerivedCat X`: every cohomology sheaf
`ℋ^n(E)` is a quasi-coherent `𝒪_X`-module (Stacks Tag 06YZ). -/
def isDerivedQcoh (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  DerivedCategory.cohomological (C := Modules X) (SheafOfModules.isQuasicoherent (ringCatSheaf X))

/-- Characterization of `isDerivedQcoh X` via quasi-coherence of all cohomology sheaves. -/
theorem isDerivedQcoh_iff {X : AlgSpace.{u}} (E : DerivedCat X) :
    isDerivedQcoh X E ↔ ∀ n : ℤ, ((cohomologySheaf X n).obj E).IsQuasicoherent :=
  DerivedCategory.cohomological_iff (C := Modules X)
    (SheafOfModules.isQuasicoherent (ringCatSheaf X)) E

/-- The full subcategory `D_qc(X)` of complexes in `D(X)` with quasi-coherent cohomology. -/
abbrev DerivedQcohCat (X : AlgSpace.{u}) : Type (u + 2) :=
  (isDerivedQcoh X).FullSubcategory

/-- Canonical full inclusion functor `i_X : D_qc(X) ⥤ D(X)`. -/
abbrev dqcInclusion (X : AlgSpace.{u}) : DerivedQcohCat X ⥤ DerivedCat X :=
  (isDerivedQcoh X).ι

/-- Quasi-coherent cohomologator `Q_X : D(X) ⥤ D_qc(X)`, defined as the right adjoint to
`dqcInclusion X` whenever `(dqcInclusion X).IsLeftAdjoint` holds. -/
def dqcCohomologator (X : AlgSpace.{u}) [(dqcInclusion X).IsLeftAdjoint] :
    DerivedCat X ⥤ DerivedQcohCat X :=
  (dqcInclusion X).rightAdjoint

/-- Canonical adjunction `i_X ⊣ Q_X` between `D_qc(X)` and `D(X)`. -/
def dqcInclusionAdjunction (X : AlgSpace.{u}) [(dqcInclusion X).IsLeftAdjoint] :
    dqcInclusion X ⊣ dqcCohomologator X :=
  Adjunction.ofIsLeftAdjoint (dqcInclusion X)

/-- Restricted derived pushforward `Rf_* : D_qc(Y) ⥤ D_qc(X)` whenever `derivedPushforward f`
preserves `isDerivedQcoh`. -/
def dqcDerivedPushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    (hpush : ∀ E : DerivedCat Y, isDerivedQcoh Y E →
      isDerivedQcoh X ((derivedPushforward f).obj E)) :
    DerivedQcohCat Y ⥤ DerivedQcohCat X :=
  ObjectProperty.lift (isDerivedQcoh X) (dqcInclusion Y ⋙ derivedPushforward f)
    (fun E ↦ hpush E.obj E.property)

/-- Twisted inverse image / upper shriek functor `f^! : D_qc(X) ⥤ D_qc(Y)`, defined as the right
adjoint to `dqcDerivedPushforward f hpush` whenever it is a left adjoint. -/
def twistedInverseImage {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    (hpush : ∀ E : DerivedCat Y, isDerivedQcoh Y E → isDerivedQcoh X ((derivedPushforward f).obj E))
    [(dqcDerivedPushforward f hpush).IsLeftAdjoint] :
    DerivedQcohCat X ⥤ DerivedQcohCat Y :=
  (dqcDerivedPushforward f hpush).rightAdjoint

/-- Canonical Grothendieck duality adjunction `Rf_* ⊣ f^!` on `D_qc`. -/
def dqcPushforwardTwistedAdjunction {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    (hpush : ∀ E : DerivedCat Y, isDerivedQcoh Y E → isDerivedQcoh X ((derivedPushforward f).obj E))
    [(dqcDerivedPushforward f hpush).IsLeftAdjoint] :
    dqcDerivedPushforward f hpush ⊣ twistedInverseImage f hpush :=
  Adjunction.ofIsLeftAdjoint (dqcDerivedPushforward f hpush)

/-- The bounded quasi-coherent derived object property `D^b_qc(X) = D_qc(X) ⊓ D^b(X)`. -/
def isDerivedBoundedQcoh (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  DerivedCategory.cohomologicalBounded (C := Modules X)
    (SheafOfModules.isQuasicoherent (ringCatSheaf X))

/-- Characterization of `isDerivedBoundedQcoh X`. -/
@[simp]
theorem isDerivedBoundedQcoh_iff {X : AlgSpace.{u}} (E : DerivedCat X) :
    isDerivedBoundedQcoh X E ↔
      isDerivedQcoh X E ∧ (DerivedCategory.TStructure.t (C := Modules X)).bounded E :=
  DerivedCategory.cohomologicalBounded_iff (C := Modules X)
    (SheafOfModules.isQuasicoherent (ringCatSheaf X)) E

private instance instHasDerivedCategorySliceModules {X : AlgSpace.{u}} (U : EtaleSite X) :
    HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} ((ringCatSheaf X).over U)) :=
  let _ : TauCeti.HasKInjectiveResolutions
      (SheafOfModules.{u + 1} ((ringCatSheaf X).over U)) :=
    PaperLib.CategoryTheory.IsGrothendieckAbelian.instHasKInjectiveResolutions
  PaperLib.CategoryTheory.hasDerivedCategoryOfHasKInjectiveResolutions

private instance instPreservesFiniteLimitsOverFunctor {X : AlgSpace.{u}} (U : EtaleSite X) :
    PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U) := by
  let φ : (ringCatSheaf X).over U ⟶
      ((Over.forget U).sheafPushforwardContinuous RingCat
        ((etaleSiteTopology X).over U) (etaleSiteTopology X)).obj (ringCatSheaf X) := 𝟙 _
  have : (PresheafOfModules.pushforward.{u + 1} φ.hom).IsRightAdjoint :=
    inferInstanceAs (PresheafOfModules.pushforward.{u + 1} (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ (ringCatSheaf X).obj))).IsRightAdjoint
  have : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1} φ).isRightAdjoint
  have := (Adjunction.ofIsRightAdjoint
    (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U)).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

private instance instPreservesFiniteColimitsOverFunctor {X : AlgSpace.{u}} (U : EtaleSite X) :
    PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U) := by
  have : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U).IsLeftAdjoint :=
    inferInstanceAs
      (SheafOfModules.pushforward.{u + 1} (𝟙 ((ringCatSheaf X).over U))).IsLeftAdjoint
  have := (Adjunction.ofIsLeftAdjoint
    (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U)).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- Exact derived restriction functor `(-)|_U : D(X) ⥤ D(𝒪_X|_U)` onto the slice étale site
`Over U` for any `U : EtaleSite X`. -/
def etaleOverRestrictDerived {X : AlgSpace.{u}} (U : EtaleSite X) :
    DerivedCat X ⥤ DerivedCategory (SheafOfModules.{u + 1} ((ringCatSheaf X).over U)) :=
  (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) U).mapDerivedCategory

/-- A sheaf of modules on the slice site `Over U` is finite free if it is isomorphic to
`SheafOfModules.free I` for some finite index type `I : Type (u + 1)`. -/
def IsFiniteFreeSliceMod {X : AlgSpace.{u}} {U : EtaleSite X}
    (M : SheafOfModules.{u + 1} ((ringCatSheaf X).over U)) : Prop :=
  ∃ (I : Type (u + 1)) (_ : Finite I),
    Nonempty (M ≅ SheafOfModules.free (R := (ringCatSheaf X).over U) I)

/-- A cochain complex on the slice site `Over U` is strictly perfect (Stacks Tag 08G4) if it is
strictly bounded and every term is a retract of a finite free `𝒪_X|_U`-module. -/
def IsStrictlyPerfectSliceComplex {X : AlgSpace.{u}} {U : EtaleSite X}
    (F : CochainComplex (SheafOfModules.{u + 1} ((ringCatSheaf X).over U)) ℤ) : Prop :=
  (∃ a b : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE b) ∧
    ∀ i : ℤ, ∃ (I : Type (u + 1)) (_ : Finite I),
      Nonempty (Retract (F.X i) (SheafOfModules.free (R := (ringCatSheaf X).over U) I))

/-- Perfect complexes `Perf(X)` on `X_ét` (Stacks Tag 08G5): locally on `EtaleSite X`, the derived
restriction `E|_V` is isomorphic in `D(𝒪_X|_V)` to a strictly perfect complex. -/
def isDerivedPerfect (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  fun E ↦ ∀ U : EtaleSite X, ∃ S ∈ etaleSiteTopology X U,
    ∀ ⦃V : EtaleSite X⦄ (g : V ⟶ U), S g →
      ∃ F : CochainComplex (SheafOfModules.{u + 1} ((ringCatSheaf X).over V)) ℤ,
        IsStrictlyPerfectSliceComplex F ∧
          Nonempty (DerivedCategory.Q.obj F ≅ (etaleOverRestrictDerived V).obj E)

/-- Pseudo-coherent complexes `D_pc(X)` on `X_ét` (Stacks Tag 08FT): for every `U : EtaleSite X`
and every `m : ℤ`, locally on `EtaleSite X` over `U` there exists a strictly bounded-above complex
`F` of finite free modules and a morphism `Q(F) ⟶ E|_V` inducing isomorphisms on `ℋ^n` for `n > m`
and an epimorphism on `ℋ^m`. -/
def isDerivedPseudocoherent (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  fun E ↦ ∀ (U : EtaleSite X) (m : ℤ), ∃ S ∈ etaleSiteTopology X U,
    ∀ ⦃V : EtaleSite X⦄ (g : V ⟶ U), S g →
      ∃ (F : CochainComplex (SheafOfModules.{u + 1} ((ringCatSheaf X).over V)) ℤ) (b : ℤ)
        (_ : F.IsStrictlyLE b) (_ : ∀ i : ℤ, IsFiniteFreeSliceMod (F.X i))
        (φ : DerivedCategory.Q.obj F ⟶ (etaleOverRestrictDerived V).obj E),
        (∀ n > m, IsIso ((DerivedCategory.homologyFunctor _ n).map φ)) ∧
          Epi ((DerivedCategory.homologyFunctor _ m).map φ)

/-- Bounded pseudo-coherent quasi-coherent complexes `D^b_{pc,qc}(X) := D_pc(X) ⊓ D^b_qc(X)`.
On locally Noetherian algebraic spaces this coincides with `D^b_coh(X)` (Stacks Tag 08E8);
on a general algebraic space it is the intersection of pseudo-coherent and bounded
quasi-coherent complexes rather than complexes with coherent cohomology sheaves. -/
def isDerivedBoundedPseudocoherentQcoh (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  fun E ↦ isDerivedPseudocoherent X E ∧ isDerivedBoundedQcoh X E

/-- Characterization of `isDerivedBoundedPseudocoherentQcoh X`. -/
theorem isDerivedBoundedPseudocoherentQcoh_iff {X : AlgSpace.{u}} (E : DerivedCat X) :
    isDerivedBoundedPseudocoherentQcoh X E ↔
      isDerivedPseudocoherent X E ∧ isDerivedBoundedQcoh X E :=
  Iff.rfl

/-- Legacy alias for `isDerivedBoundedPseudocoherentQcoh X` (`D_pc(X) ⊓ D^b_qc(X)`).
This coincides with `D^b_coh(X)` on locally Noetherian algebraic spaces (Stacks Tag 08E8),
whereas on a general algebraic space it denotes `D_pc(X) ⊓ D^b_qc(X)` rather than complexes
with coherent cohomology sheaves. -/
def isDerivedCohBounded (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  isDerivedBoundedPseudocoherentQcoh X

/-- Characterization of `isDerivedCohBounded X`. -/
@[simp]
theorem isDerivedCohBounded_iff {X : AlgSpace.{u}} (E : DerivedCat X) :
    isDerivedCohBounded X E ↔ isDerivedPseudocoherent X E ∧ isDerivedBoundedQcoh X E :=
  Iff.rfl

/-- Derived-invertible objects in `D(X)`: objects `L` admitting a tensor inverse `M` with
`L ⊗^L_X M ≅ 𝒪_X[0]`. -/
def isInvertibleDerived (X : AlgSpace.{u}) : ObjectProperty (DerivedCat X) :=
  fun L ↦ ∃ M : DerivedCat X,
    Nonempty (((derivedTensor X).obj L).obj M ≅ derivedStructureSheaf X)

/-- Étale-stalk support `Supp(M) ⊆ |X|` of a module sheaf `M : Modules X` (Stacks Tags 04K7 &
07TY): points `p ∈ |X|` over which some étale local section `s ∈ M(U)` remains nonzero over all
étale refinements of `(U, q)`. -/
def suppMod {X : AlgSpace.{u}} (M : Modules X) : Set (Point X) :=
  {p : Point X |
    ∃ (U : EtaleSite X) (q : Point U.space) (_ : homPointMap U.hom q = p)
      (s : M.val.obj (op U)),
      ∀ (V : EtaleSite X) (g : V ⟶ U) (r : Point V.space),
        homPointMap g.mor r = q → M.val.map g.op s ≠ 0}

/-- Cohomological support `Supp(E) := ⋃ n : ℤ, Supp(ℋ^n(E)) ⊆ |X|` of `E : DerivedCat X`. -/
def suppObj {X : AlgSpace.{u}} (E : DerivedCat X) : Set (Point X) :=
  ⋃ n : ℤ, suppMod ((cohomologySheaf X n).obj E)

/-- Support containment `Supp(E) ⊆ Z` for a subset `Z ⊆ |X|`. -/
def IsSupportedOn {X : AlgSpace.{u}} (Z : Set (Point X)) (E : DerivedCat X) : Prop :=
  suppObj E ⊆ Z

/-- Subcategory `D_{qc, Z}(X)` of quasi-coherent complexes supported on `Z ⊆ |X|`. -/
def isDerivedQcohSupported {X : AlgSpace.{u}} (Z : Set (Point X)) :
    ObjectProperty (DerivedCat X) :=
  fun E ↦ isDerivedQcoh X E ∧ IsSupportedOn Z E

end SubcategoriesAndSupport

/-! ### 3. Closure properties, hierarchy, and field-point witnesses -/

section PropertiesAndWitnesses

private instance instContainsZeroIsQuasicoherentAlgSpace (X : AlgSpace.{u}) :
    ObjectProperty.ContainsZero (C := Modules X)
      (SheafOfModules.isQuasicoherent (ringCatSheaf X)) where
  exists_zero := by
    let zeroCofan : Cofan (fun _ : PEmpty.{u + 2} ↦ structureModule X) :=
      Cofan.mk (0 : Modules X) (fun j ↦ j.elim)
    let eFreeZero : SheafOfModules.free (R := ringCatSheaf X) PEmpty.{u + 2} ≅ (0 : Modules X) :=
      (SheafOfModules.isColimitFreeCofan (R := ringCatSheaf X)
        PEmpty.{u + 2}).coconePointUniqueUpToIso
        (Cofan.IsColimit.mk zeroCofan (fun s ↦ (Limits.isZero_zero (Modules X)).to_ s.pt)
          (fun _ j ↦ j.elim)
          (fun _ _ _ ↦ (Limits.isZero_zero (Modules X)).eq_of_src _ _))
    exact ⟨0, Limits.isZero_zero (Modules X),
      (SheafOfModules.isQuasicoherent (ringCatSheaf X)).prop_of_iso eFreeZero inferInstance⟩

private lemma isQuasicoherent_structureModule (X : AlgSpace.{u}) :
    (structureModule X).IsQuasicoherent := by
  let trivCofan : Cofan (fun _ : PUnit.{u + 2} ↦ structureModule X) :=
    Cofan.mk (structureModule X) (fun _ ↦ 𝟙 (structureModule X))
  let eUnit : SheafOfModules.free (R := ringCatSheaf X) PUnit.{u + 2} ≅ structureModule X :=
    (SheafOfModules.isColimitFreeCofan (R := ringCatSheaf X)
      PUnit.{u + 2}).coconePointUniqueUpToIso
      (Cofan.IsColimit.mk trivCofan (fun s ↦ s.inj PUnit.unit)
        (fun _ ⟨⟩ ↦ Category.id_comp _)
        (fun _ m hm ↦ (Category.id_comp m).symm.trans (hm PUnit.unit)))
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf X)).prop_of_iso eUnit inferInstance

/-- `isDerivedQcoh X` is closed under isomorphisms in `DerivedCat X`. -/
theorem isDerivedQcoh_of_iso {X : AlgSpace.{u}} {E₁ E₂ : DerivedCat X} (e : E₁ ≅ E₂)
    (h : isDerivedQcoh X E₁) : isDerivedQcoh X E₂ := by
  rw [isDerivedQcoh_iff] at h ⊢
  intro n
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf X)).prop_of_iso
    ((cohomologySheaf X n).mapIso e) (h n)

/-- `(0 : DerivedCat X)` belongs to `isDerivedQcoh X`. -/
theorem isDerivedQcoh_zero (X : AlgSpace.{u}) : isDerivedQcoh X (0 : DerivedCat X) := by
  rw [isDerivedQcoh_iff]
  intro n
  have hHn : IsZero ((cohomologySheaf X n).obj (0 : DerivedCat X)) :=
    (cohomologySheaf X n).map_isZero (Limits.isZero_zero _)
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf X)).prop_of_iso
    (hHn.iso (Limits.isZero_zero (Modules X))).symm
    ((SheafOfModules.isQuasicoherent (ringCatSheaf X)).prop_zero)

/-- Shift invariance of `isDerivedQcoh X`. -/
theorem isDerivedQcoh_shift_iff {X : AlgSpace.{u}} (E : DerivedCat X) (k : ℤ) :
    isDerivedQcoh X (E⟦k⟧) ↔ isDerivedQcoh X E :=
  DerivedCategory.cohomological_shift_iff
    (SheafOfModules.isQuasicoherent (ringCatSheaf X)) E k

/-- `derivedStructureSheaf X` belongs to `isDerivedQcoh X`. -/
theorem isDerivedQcoh_derivedStructureSheaf (X : AlgSpace.{u}) :
    isDerivedQcoh X (derivedStructureSheaf X) := by
  rw [isDerivedQcoh, derivedStructureSheaf, derivedSingle,
    DerivedCategory.cohomological_singleFunctor_obj_iff]
  exact isQuasicoherent_structureModule X

/-- `isDerivedBoundedQcoh X` is closed under isomorphisms in `DerivedCat X`. -/
theorem isDerivedBoundedQcoh_of_iso {X : AlgSpace.{u}} {E₁ E₂ : DerivedCat X} (e : E₁ ≅ E₂)
    (h : isDerivedBoundedQcoh X E₁) : isDerivedBoundedQcoh X E₂ :=
  ⟨isDerivedQcoh_of_iso e h.1,
    (DerivedCategory.TStructure.t (C := Modules X)).bounded.prop_of_iso e h.2⟩

/-- `(0 : DerivedCat X)` belongs to `isDerivedBoundedQcoh X`. -/
theorem isDerivedBoundedQcoh_zero (X : AlgSpace.{u}) :
    isDerivedBoundedQcoh X (0 : DerivedCat X) :=
  ⟨isDerivedQcoh_zero X, (DerivedCategory.TStructure.t (C := Modules X)).bounded.prop_zero⟩

/-- Shift invariance of `isDerivedBoundedQcoh X`. -/
theorem isDerivedBoundedQcoh_shift_iff {X : AlgSpace.{u}} (E : DerivedCat X) (k : ℤ) :
    isDerivedBoundedQcoh X (E⟦k⟧) ↔ isDerivedBoundedQcoh X E := by
  rw [isDerivedBoundedQcoh_iff, isDerivedBoundedQcoh_iff, isDerivedQcoh_shift_iff,
    (DerivedCategory.TStructure.t (C := Modules X)).bounded.prop_shift_iff_of_isStableUnderShift]

/-- `isDerivedQcoh X` is closed under isomorphisms in `DerivedCat X`. -/
scoped instance instIsClosedUnderIsomorphismsIsDerivedQcoh (X : AlgSpace.{u}) :
    (isDerivedQcoh X).IsClosedUnderIsomorphisms where
  of_iso e h := isDerivedQcoh_of_iso e h

/-- `isDerivedQcoh X` is stable under shifts, equipping `DerivedQcohCat X` with `HasShift _ ℤ`. -/
scoped instance instIsStableUnderShiftIsDerivedQcoh (X : AlgSpace.{u}) :
    (isDerivedQcoh X).IsStableUnderShift ℤ where
  isStableUnderShiftBy k := ⟨fun E hE ↦ (isDerivedQcoh_shift_iff E k).2 hE⟩

/-- `isDerivedBoundedQcoh X` is closed under isomorphisms in `DerivedCat X`. -/
scoped instance instIsClosedUnderIsomorphismsIsDerivedBoundedQcoh (X : AlgSpace.{u}) :
    (isDerivedBoundedQcoh X).IsClosedUnderIsomorphisms where
  of_iso e h := isDerivedBoundedQcoh_of_iso e h

/-- `isDerivedBoundedQcoh X` is stable under shifts. -/
scoped instance instIsStableUnderShiftIsDerivedBoundedQcoh (X : AlgSpace.{u}) :
    (isDerivedBoundedQcoh X).IsStableUnderShift ℤ where
  isStableUnderShiftBy k := ⟨fun E hE ↦ (isDerivedBoundedQcoh_shift_iff E k).2 hE⟩

/-- `isDerivedPerfect X` is closed under isomorphisms in `DerivedCat X`. -/
scoped instance instIsClosedUnderIsomorphismsIsDerivedPerfect (X : AlgSpace.{u}) :
    (isDerivedPerfect X).IsClosedUnderIsomorphisms where
  of_iso {E₁ E₂} e h := by
    intro U
    obtain ⟨S, hS, hcov⟩ := h U
    refine ⟨S, hS, fun V g hg ↦ ?_⟩
    obtain ⟨F, hF, ⟨eF⟩⟩ := hcov g hg
    exact ⟨F, hF, ⟨eF ≪≫ (etaleOverRestrictDerived V).mapIso e⟩⟩

/-- `isDerivedPseudocoherent X` is closed under isomorphisms in `DerivedCat X`. -/
scoped instance instIsClosedUnderIsomorphismsIsDerivedPseudocoherent (X : AlgSpace.{u}) :
    (isDerivedPseudocoherent X).IsClosedUnderIsomorphisms where
  of_iso {E₁ E₂} e h := by
    intro U m
    obtain ⟨S, hS, hcov⟩ := h U m
    refine ⟨S, hS, fun V g hg ↦ ?_⟩
    obtain ⟨F, b, hb, hfree, φ, hiso, hepi⟩ := hcov g hg
    let eV := (etaleOverRestrictDerived V).mapIso e
    refine ⟨F, b, hb, hfree, φ ≫ eV.hom, fun n hn ↦ ?_, ?_⟩
    · rw [Functor.map_comp]
      have : IsIso ((DerivedCategory.homologyFunctor _ n).map φ) := hiso n hn
      infer_instance
    · rw [Functor.map_comp]
      have : Epi ((DerivedCategory.homologyFunctor _ m).map φ) := hepi
      exact epi_comp _ _

/-- `isDerivedBoundedPseudocoherentQcoh X` is closed under isomorphisms in `DerivedCat X`. -/
scoped instance instIsClosedUnderIsomorphismsIsDerivedBoundedPseudocoherentQcoh
    (X : AlgSpace.{u}) :
    (isDerivedBoundedPseudocoherentQcoh X).IsClosedUnderIsomorphisms where
  of_iso e h :=
    ⟨(isDerivedPseudocoherent X).prop_of_iso e h.1, isDerivedBoundedQcoh_of_iso e h.2⟩

/-- `isDerivedCohBounded X` is closed under isomorphisms in `DerivedCat X`. -/
scoped instance instIsClosedUnderIsomorphismsIsDerivedCohBounded (X : AlgSpace.{u}) :
    (isDerivedCohBounded X).IsClosedUnderIsomorphisms where
  of_iso e h :=
    ⟨(isDerivedPseudocoherent X).prop_of_iso e h.1, isDerivedBoundedQcoh_of_iso e h.2⟩

/-- `derivedStructureSheaf X` belongs to `isDerivedBoundedQcoh X`. -/
theorem isDerivedBoundedQcoh_derivedStructureSheaf (X : AlgSpace.{u}) :
    isDerivedBoundedQcoh X (derivedStructureSheaf X) :=
  DerivedCategory.cohomologicalBounded_singleFunctor_obj
    (SheafOfModules.isQuasicoherent (ringCatSheaf X)) 0
    (isQuasicoherent_structureModule X)

/-- Derived pullback along an isomorphism `f : Y ⟶ X` preserves `isDerivedBoundedQcoh`. -/
theorem isDerivedBoundedQcoh_derivedPullback_of_isIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f]
    {A : DerivedCat X} (hA : isDerivedBoundedQcoh X A) :
    isDerivedBoundedQcoh Y ((derivedPullback f).obj A) := by
  let ePull : derivedPullback f ≅ derivedPushforward (inv f) :=
    Adjunction.leftAdjointUniq (derivedPullbackPushforwardAdjunction f)
      (derivedPushforwardEquivalenceOfIsIso f).symm.toAdjunction
  have hMap : isDerivedBoundedQcoh Y (((modulePushforward (inv f)).mapDerivedCategory).obj A) :=
    DerivedCategory.cohomologicalBounded_mapDerivedCategory (modulePushforward (inv f))
      (fun M hM ↦ @isQuasicoherent_modulePushforward_of_isIso _ _ (inv f) _ M hM) hA
  exact isDerivedBoundedQcoh_of_iso ((derivedPushforwardExactIso (inv f)).symm.app A ≪≫
    ePull.symm.app A) hMap

private def sliceUnitIsoFreePUnit {X : AlgSpace.{u}} (V : EtaleSite X) :
    (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) V).obj (structureModule X) ≅
      SheafOfModules.free (R := (ringCatSheaf X).over V) PUnit.{u + 2} := by
  let unitV : SheafOfModules.{u + 1} ((ringCatSheaf X).over V) :=
    SheafOfModules.unit ((ringCatSheaf X).over V)
  let trivCofan : Cofan (fun _ : PUnit.{u + 2} ↦ unitV) :=
    Cofan.mk unitV (fun _ ↦ 𝟙 unitV)
  have hFreeIso : SheafOfModules.free (R := (ringCatSheaf X).over V) PUnit.{u + 2} ≅ unitV :=
    (SheafOfModules.isColimitFreeCofan (R := (ringCatSheaf X).over V)
      PUnit.{u + 2}).coconePointUniqueUpToIso
      (Cofan.IsColimit.mk trivCofan (fun s ↦ s.inj PUnit.unit)
        (fun _ ⟨⟩ ↦ Category.id_comp _)
        (fun _ m hm ↦ (Category.id_comp m).symm.trans (hm PUnit.unit)))
  exact hFreeIso.symm

private lemma isFiniteFreeSliceMod_zero {X : AlgSpace.{u}} (V : EtaleSite X) :
    IsFiniteFreeSliceMod (0 : SheafOfModules.{u + 1} ((ringCatSheaf X).over V)) := by
  let Z := (0 : SheafOfModules.{u + 1} ((ringCatSheaf X).over V))
  let zCofan : Cofan (fun _ : PEmpty.{u + 2} ↦ SheafOfModules.unit ((ringCatSheaf X).over V)) :=
    Cofan.mk Z (fun j ↦ j.elim)
  let eZero : SheafOfModules.free (R := (ringCatSheaf X).over V) PEmpty.{u + 2} ≅ Z :=
    (SheafOfModules.isColimitFreeCofan (R := (ringCatSheaf X).over V)
      PEmpty.{u + 2}).coconePointUniqueUpToIso
      (Cofan.IsColimit.mk zCofan (fun s ↦ (Limits.isZero_zero _).to_ s.pt)
        (fun _ j ↦ j.elim)
        (fun _ _ _ ↦ (Limits.isZero_zero _).eq_of_src _ _))
  exact ⟨PEmpty.{u + 2}, inferInstance, ⟨eZero.symm⟩⟩

private def sliceSingleZeroStructureIso {X : AlgSpace.{u}} (V : EtaleSite X) :
    DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor _ 0).obj
        ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) V).obj (structureModule X))) ≅
      (etaleOverRestrictDerived V).obj (derivedStructureSheaf X) :=
  ((DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u + 1} ((ringCatSheaf X).over V)) 0).app _).symm ≪≫
    ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) V).mapDerivedCategorySingleFunctor
      0).symm.app (structureModule X)

/-- `derivedStructureSheaf X` belongs to `isDerivedPerfect X` (`Perf(X)`). -/
theorem isDerivedPerfect_derivedStructureSheaf (X : AlgSpace.{u}) :
    isDerivedPerfect X (derivedStructureSheaf X) := by
  intro U
  refine ⟨⊤, (etaleSiteTopology X).top_mem U, ?_⟩
  intro V _ _
  let M₀ := (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) V).obj (structureModule X)
  let F := (CochainComplex.singleFunctor _ 0).obj M₀
  refine ⟨F, ⟨⟨0, 0, inferInstance, inferInstance⟩, fun i ↦ ?_⟩, ⟨sliceSingleZeroStructureIso V⟩⟩
  by_cases hi : i = 0
  · subst hi
    let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 M₀ ≪≫ sliceUnitIsoFreePUnit V
    exact ⟨PUnit.{u + 2}, inferInstance, ⟨{ i := e.hom, r := e.inv, retract := e.hom_inv_id }⟩⟩
  · obtain ⟨I, hI, ⟨e0⟩⟩ := isFiniteFreeSliceMod_zero V
    have hZ : IsZero (F.X i) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M₀ i hi
    let e := hZ.isoZero ≪≫ e0
    exact ⟨I, hI, ⟨{ i := e.hom, r := e.inv, retract := e.hom_inv_id }⟩⟩

/-- `derivedStructureSheaf X` belongs to `isDerivedPseudocoherent X` (`D_pc(X)`). -/
theorem isDerivedPseudocoherent_derivedStructureSheaf (X : AlgSpace.{u}) :
    isDerivedPseudocoherent X (derivedStructureSheaf X) := by
  intro U m
  refine ⟨⊤, (etaleSiteTopology X).top_mem U, ?_⟩
  intro V _ _
  let M₀ := (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf X) V).obj (structureModule X)
  let F := (CochainComplex.singleFunctor _ 0).obj M₀
  let e := sliceSingleZeroStructureIso V
  refine ⟨F, 0, inferInstance, fun i ↦ ?_, e.hom, fun n _ ↦ inferInstance, inferInstance⟩
  by_cases hi : i = 0
  · subst hi
    exact ⟨PUnit.{u + 2}, inferInstance,
      ⟨HomologicalComplex.singleObjXSelf (.up ℤ) 0 M₀ ≪≫ sliceUnitIsoFreePUnit V⟩⟩
  · obtain ⟨I, hI, ⟨e0⟩⟩ := isFiniteFreeSliceMod_zero V
    have hZ : IsZero (F.X i) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M₀ i hi
    exact ⟨I, hI, ⟨hZ.isoZero ≪≫ e0⟩⟩

/-- `derivedStructureSheaf X` belongs to `isDerivedBoundedPseudocoherentQcoh X`
(`D_pc(X) ⊓ D^b_qc(X)`). -/
theorem isDerivedBoundedPseudocoherentQcoh_derivedStructureSheaf (X : AlgSpace.{u}) :
    isDerivedBoundedPseudocoherentQcoh X (derivedStructureSheaf X) :=
  ⟨isDerivedPseudocoherent_derivedStructureSheaf X,
    isDerivedBoundedQcoh_derivedStructureSheaf X⟩

/-- `derivedStructureSheaf X` belongs to `isDerivedCohBounded X` (`D_pc(X) ⊓ D^b_qc(X)`). -/
theorem isDerivedCohBounded_derivedStructureSheaf (X : AlgSpace.{u}) :
    isDerivedCohBounded X (derivedStructureSheaf X) :=
  isDerivedBoundedPseudocoherentQcoh_derivedStructureSheaf X

/-- `derivedStructureSheaf X` is derived invertible on every algebraic space `X`. -/
theorem isInvertibleDerived_derivedStructureSheaf (X : AlgSpace.{u}) :
    isInvertibleDerived X (derivedStructureSheaf X) :=
  ⟨derivedStructureSheaf X, ⟨(derivedTensorUnitLeftIso X).app (derivedStructureSheaf X)⟩⟩

/-- Over `Spec k` for any field `k`, `(0 : DerivedCat S)` is not derived invertible. -/
theorem not_isInvertibleDerived_zero_ofScheme_spec (k : Type u) [Field k] :
    let S := AlgSpace.ofScheme.obj (Spec (.of k))
    ¬ isInvertibleDerived S (0 : DerivedCat S) := by
  intro S ⟨M, ⟨e⟩⟩
  have hModNotZero := (nontrivial_structureModule_ofScheme_spec k).1
  have hZeroTensor : IsZero (((derivedTensor S).obj (0 : DerivedCat S)).obj M) :=
    ((derivedTensor S).flip.obj M).map_isZero (Limits.isZero_zero _)
  have hStrZero : IsZero (derivedStructureSheaf S) := hZeroTensor.of_iso e.symm
  have hH0Zero : IsZero ((cohomologySheaf S 0).obj (derivedStructureSheaf S)) :=
    (cohomologySheaf S 0).map_isZero hStrZero
  exact hModNotZero (hH0Zero.of_iso (derivedSingleCohomologyIso S 0 (structureModule S)).symm)

/-- The zero module sheaf has empty support. -/
@[simp]
theorem suppMod_zero (X : AlgSpace.{u}) : suppMod (0 : Modules X) = ∅ := by
  ext p
  simp only [suppMod, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_exists]
  intro U q _ s h
  have hs0 : s = 0 := by
    have hIdZero : (𝟙 (0 : Modules X)) = (0 : (0 : Modules X) ⟶ (0 : Modules X)) :=
      (Limits.isZero_zero (Modules X)).eq_of_src _ _
    exact congrArg (fun φ : (0 : Modules X) ⟶ (0 : Modules X) ↦ φ.val.app (op U) s) hIdZero
  have hid := h U (𝟙 U) q (by simp)
  rw [hs0, map_zero] at hid
  exact hid rfl

private lemma suppMod_congr_iso {X : AlgSpace.{u}} {M₁ M₂ : Modules X} (e : M₁ ≅ M₂) :
    suppMod M₁ = suppMod M₂ := by
  have hle : ∀ {A B : Modules X} (i : A ≅ B), suppMod A ⊆ suppMod B := by
    intro A B i p ⟨U, q, hq, s, hs⟩
    refine ⟨U, q, hq, i.hom.val.app (op U) s, fun V g r hr hzero ↦ hs V g r hr ?_⟩
    let t : A.val.obj (op V) := A.val.map g.op s
    have hnat : B.val.map g.op (i.hom.val.app (op U) s) = i.hom.val.app (op V) t :=
      (PresheafOfModules.naturality_apply i.hom.val g.op s).symm
    have ht0 : i.hom.val.app (op V) t = 0 := hnat.symm.trans hzero
    have hinj : i.inv.val.app (op V) (i.hom.val.app (op V) t) = t :=
      congrArg (fun φ : A ⟶ A ↦ φ.val.app (op V) t) i.hom_inv_id
    rw [ht0, map_zero] at hinj
    exact hinj.symm
  exact Set.Subset.antisymm (hle e) (hle e.symm)

/-- The zero derived object has empty support. -/
@[simp]
theorem suppObj_zero (X : AlgSpace.{u}) : suppObj (0 : DerivedCat X) = ∅ := by
  simp only [suppObj, Set.iUnion_eq_empty]
  intro n
  have hZ : IsZero ((cohomologySheaf X n).obj (0 : DerivedCat X)) :=
    (cohomologySheaf X n).map_isZero (Limits.isZero_zero _)
  rw [suppMod_congr_iso (hZ.iso (Limits.isZero_zero (Modules X))), suppMod_zero]

/-- Support in `DerivedCat X` is invariant under all integer shifts. -/
@[simp]
theorem suppObj_shift {X : AlgSpace.{u}} (E : DerivedCat X) (k : ℤ) :
    suppObj (E⟦k⟧) = suppObj E := by
  ext p
  simp only [suppObj, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + k, ?_⟩
    let eShift : (cohomologySheaf X n).obj (E⟦k⟧) ≅ (cohomologySheaf X (n + k)).obj E :=
      (((DerivedCategory.homologyFunctor (Modules X) 0).shiftIso k n (n + k) (by lia)).app E)
    rwa [← suppMod_congr_iso eShift]
  · rintro ⟨m, hm⟩
    refine ⟨m - k, ?_⟩
    let eShift : (cohomologySheaf X (m - k)).obj (E⟦k⟧) ≅ (cohomologySheaf X m).obj E :=
      (((DerivedCategory.homologyFunctor (Modules X) 0).shiftIso k (m - k) m (by lia)).app E)
    rwa [suppMod_congr_iso eShift]

/-- Over `S = Spec k` for any field `k`, `suppObj (derivedStructureSheaf S) = Set.univ` and is
nonempty. -/
theorem suppObj_derivedStructureSheaf_ofScheme_spec (k : Type u) [Field k] :
    let S := AlgSpace.ofScheme.obj (Spec (.of k))
    suppObj (derivedStructureSheaf S) = Set.univ ∧
      (suppObj (derivedStructureSheaf S)).Nonempty := by
  intro S
  have hUniv : suppObj (derivedStructureSheaf S) = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, suppObj, Set.mem_iUnion]
    refine ⟨0, ?_⟩
    dsimp only [derivedStructureSheaf]
    rw [suppMod_congr_iso (derivedSingleCohomologyIso S 0 (structureModule S))]
    let topU : EtaleSite S :=
      { space := S
        hom := 𝟙 S
        isEtale := (isEtaleHom_iff (𝟙 S)).2 (isEtaleLocalHom_id le_rfl S) }
    refine ⟨topU, p, by simp [topU],
      (1 : (ringCatSheaf S).obj.obj (op topU)), ?_⟩
    intro V g r _
    rw [show (structureModule S).val.map g.op
          (1 : (ringCatSheaf S).obj.obj (op topU)) =
        (1 : (ringCatSheaf S).obj.obj (op V)) from
      PresheafOfModules.unit_map_one (ringCatSheaf S).obj g.op]
    induction r using Point.ind with
    | h K x =>
      let φ : GlobalSections V.space →+* K :=
        (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toRingHom.comp
          ((globalSectionsOfSchemeRingEquiv (Spec (.of K))).toRingHom.comp (globalSectionsMap x))
      have : Nontrivial (GlobalSections V.space) := φ.domain_nontrivial
      have : Nontrivial ((ringCatSheaf S).obj.obj (op V)) :=
        (commRingCatSheafObjRingEquiv S V).toEquiv.nontrivial
      exact (one_ne_zero : (1 : (ringCatSheaf S).obj.obj (op V)) ≠ 0)
  refine ⟨hUniv, ?_⟩
  rw [hUniv]
  exact ⟨mkPoint k (𝟙 S), trivial⟩

end PropertiesAndWitnesses

end AlgebraicGeometry.AlgSpace
