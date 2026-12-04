module

public import PaperLib.AlgebraicGeometry.DerivedCategory.ExceptionalCollection
public import PaperLib.AlgebraicGeometry.DerivedCategory.KawataniOkawa
public import PaperLib.AlgebraicGeometry.DerivedFourierMukai.GrothendieckDualityExt
public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.CategoryTheory.Triangulated.Spherical
public import PaperLib.Meta.Megatheorem

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Fourier–Mukai Transforms, Orlov Representability, Spherical Twists, and Beilinson–Kapranov SODs

Completes the derived algebraic geometry foundation trilogy
(`DerivedCohPerf`, `GrothendieckDualityExt`, `FourierMukaiSOD`):

1. **Scheme-level Fourier–Mukai transforms and Orlov's representability theorem**:
   canonical triangulated embedding
   `PaperLib.AlgebraicGeometry.Scheme.boundedDerivedCohToPlus : Dᵇ_coh(X) ⥤ D⁺(𝒪_X)`,
   derived pullback–tensor functor `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiPullTensor` and
   bounded-coherent Fourier–Mukai transform
   `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiBoundedCohToPlus`, global `D⁺` vector-bundle
   Fourier–Mukai functor `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiVectorBundlePlus` with
   degree-`0` / pushforward / diagonal identity isomorphisms under standard Lean axioms, and
   Orlov's published Fourier–Mukai representability and kernel-uniqueness theorem
   (`PaperLib.AlgebraicGeometry.orlov_fourier_mukai_representability`, Orlov 1997, Theorem 2.2;
   Huybrechts 2006, Theorem 5.14; Lunts–Orlov 2010, Corollary 9.13) with equivalence corollary
   `PaperLib.AlgebraicGeometry.orlov_derived_equivalence_fourier_mukai_kernel`.
2. **Spanning classes, Bridgeland's equivalence criterion, and Seidel–Thomas spherical twists**:
   two-sided spanning classes (`PaperLib.CategoryTheory.Triangulated.IsSpanningClass`),
   Serre-functor one-sided reduction (`isSpanningClass_of_serreFunctor`), unconditional spanning of
   any semiorthogonal decomposition (`isSpanningClass_sup_of_isSemiorthogonalDecomposition`),
   **Bridgeland's full-faithfulness and equivalence criteria** (`bridgelandFullyFaithful`,
   `bridgelandIsEquivalenceOfReflectsIsZero`, `bridgelandIsEquivalence`) proved in full generality
   under standard Lean axioms, and Seidel–Thomas spherical twist self-shift
   `T_E(E) ≅ E⟦1 - d⟧` (`seidelThomasSelfTwistIso`, `isSpherical_seidelThomasSelfTwist`) and
   orthogonal-complement identity `T_E(X) ≅ X` (`seidelThomasOrthogonalTwistIso`).
3. **Tilting bundles, Beilinson's collection on `ℙ^{n+1}_k`, and Kapranov's Grassmannian index**:
   biproduct pretilting and tilting criteria for strong exceptional collections
   (`isPretilting_biproduct_of_strongExceptionalCollection`,
   `isTilting_biproduct_of_strongExceptionalCollection`), scheme-level tilting vector bundles
   (`PaperLib.AlgebraicGeometry.Scheme.Modules.IsTiltingBundle`), **Beilinson's `(n + 2)`-term
   strong exceptional collection**
   `i ↦ 𝒪_{ℙ^{n+1}_k}(d + i)[0]` (`i : Fin (n + 2)`) on `ℙ^{n+1}_k` for all `n : ℕ` and `d : ℤ` in
   `D(ℙ^{n+1}_k)`, `Dᵇ(ℙ^{n+1}_k)`, and `Dᵇ_coh(ℙ^{n+1}_k)` proved unconditionally under standard
   Lean axioms (plus reversed-order sharpness witness), and Kapranov's Grassmannian `BoxDiagram`
   projective-space specialization `BoxDiagram 1 (n + 1) ≃o Fin (n + 2)`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Scheme.boundedDerivedCohToPlus`,
  `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiPullTensor`,
  `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiBoundedCohToPlus`,
  `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiVectorBundlePlus`,
  `PaperLib.AlgebraicGeometry.orlov_fourier_mukai_representability`,
  `PaperLib.AlgebraicGeometry.orlov_derived_equivalence_fourier_mukai_kernel`.
* `PaperLib.CategoryTheory.Triangulated.IsSpanningClass`,
  `PaperLib.CategoryTheory.Triangulated.isSpanningClass_of_serreFunctor`,
  `PaperLib.CategoryTheory.Triangulated.isSpanningClass_sup_of_isSemiorthogonalDecomposition`,
  `PaperLib.CategoryTheory.Triangulated.bridgelandFullyFaithful`,
  `PaperLib.CategoryTheory.Triangulated.bridgelandIsEquivalence`,
  `PaperLib.CategoryTheory.Triangulated.seidelThomasSelfTwistIso`,
  `PaperLib.CategoryTheory.Triangulated.isSpherical_seidelThomasSelfTwist`,
  `PaperLib.CategoryTheory.Triangulated.seidelThomasOrthogonalTwistIso`.
* `PaperLib.CategoryTheory.Triangulated.isPretilting_biproduct_of_strongExceptionalCollection`,
  `PaperLib.CategoryTheory.Triangulated.isTilting_biproduct_of_strongExceptionalCollection`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.IsTiltingBundle`,
  `PaperLib.AlgebraicGeometry.isStrongExceptionalCollection_beilinsonTwisting`,
  `PaperLib.AlgebraicGeometry.isStrongExceptionalCollection_bounded_beilinsonTwisting`,
  `PaperLib.AlgebraicGeometry.isStrongExceptionalCollection_boundedCoh_beilinsonTwisting`,
  `PaperLib.AlgebraicGeometry.not_isExceptionalCollection_reverse_beilinsonTwisting`,
  `PaperLib.YoungDiagram.BoxDiagram.kapranovProjectiveOrderIso`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated CategoryTheory.Abelian
open Opposite TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe w w' v v' u u'

/-! ### 1. Scheme-level Fourier–Mukai transforms and Orlov representability -/

namespace PaperLib.AlgebraicGeometry.Scheme

section FourierMukaiTransforms

open _root_.AlgebraicGeometry.Scheme

/-- Canonical fully faithful triangulated inclusion `Dᵇ_coh(X) ⥤ D⁺(𝒪_X)` lifting
`(Modules.derivedCoherentBounded X).ι` into `DerivedCategory.Plus X.Modules`. -/
@[expose] noncomputable def boundedDerivedCohToPlus (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    X.BoundedDerivedCoh ⥤ DerivedCategory.Plus X.Modules :=
  DerivedCategory.TStructure.t.plus.lift (Modules.derivedCoherentBounded X).ι
    (fun E ↦ E.property.2.1)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.boundedDerivedCohToPlus`. -/
theorem boundedDerivedCohToPlus_def (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    boundedDerivedCohToPlus X =
      DerivedCategory.TStructure.t.plus.lift (Modules.derivedCoherentBounded X).ι
        (fun E ↦ E.property.2.1) :=
  rfl

noncomputable instance instCommShiftBoundedDerivedCohToPlus
    (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (boundedDerivedCohToPlus X).CommShift ℤ :=
  ObjectProperty.commShiftLift ..

instance instIsTriangulatedBoundedDerivedCohToPlus (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (boundedDerivedCohToPlus X).IsTriangulated := by
  dsimp [boundedDerivedCohToPlus, instCommShiftBoundedDerivedCohToPlus]
  infer_instance

/-- `boundedDerivedCohToPlus X` is fully faithful. -/
noncomputable def boundedDerivedCohToPlusFullyFaithful (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (boundedDerivedCohToPlus X).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
  map_preimage _ := by ext; rfl
  preimage_map _ := by ext; rfl

instance instFullBoundedDerivedCohToPlus (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (boundedDerivedCohToPlus X).Full :=
  (boundedDerivedCohToPlusFullyFaithful X).full

instance instFaithfulBoundedDerivedCohToPlus (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (boundedDerivedCohToPlus X).Faithful :=
  (boundedDerivedCohToPlusFullyFaithful X).faithful

/-- The derived pullback–tensor stage `E ↦ P ⊗^L_{𝒪_Z} pr₁^* E` (`D(𝒪_X) ⥤ D(𝒪_Z)`) along a flat
projection `pr₁ : Z ⟶ X` with kernel `P : DerivedCategory Z.Modules`. -/
@[expose] noncomputable def fourierMukaiPullTensor {X Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (P : DerivedCategory Z.Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules :=
  (Modules.pullback pr₁).mapDerivedCategory ⋙ (Modules.derivedTensor Z).obj P

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiPullTensor`. -/
theorem fourierMukaiPullTensor_def {X Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (P : DerivedCategory Z.Modules) :
    fourierMukaiPullTensor pr₁ P =
      (Modules.pullback pr₁).mapDerivedCategory ⋙ (Modules.derivedTensor Z).obj P :=
  rfl

/-- **Bounded-coherent scheme Fourier–Mukai transform**
`Φ_P(-) = Rpr_{2,*}(P ⊗^L_{𝒪_Z} pr₁^*(-)) : Dᵇ_coh(X) ⥤ D⁺(𝒪_Y)` associated to a correspondence
`X ←^{pr₁} Z →^{pr₂} Y` with `pr₁` flat and a kernel `P : DerivedCategory Z.Modules` of
bounded-below pullback-tensor amplitude on `Dᵇ_coh(X)`. -/
@[expose] noncomputable def fourierMukaiBoundedCohToPlus
    {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (pr₂ : Z ⟶ Y) (P : DerivedCategory Z.Modules)
    (hPlus : ∀ E : X.BoundedDerivedCoh,
      DerivedCategory.TStructure.t.plus ((fourierMukaiPullTensor pr₁ P).obj E.obj)) :
    X.BoundedDerivedCoh ⥤ DerivedCategory.Plus Y.Modules :=
  DerivedCategory.TStructure.t.plus.lift
    ((Modules.derivedCoherentBounded X).ι ⋙ fourierMukaiPullTensor pr₁ P) hPlus ⋙
      pr₂.derivedPushforwardPlus

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiBoundedCohToPlus`. -/
theorem fourierMukaiBoundedCohToPlus_def {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (pr₂ : Z ⟶ Y) (P : DerivedCategory Z.Modules)
    (hPlus : ∀ E : X.BoundedDerivedCoh,
      DerivedCategory.TStructure.t.plus ((fourierMukaiPullTensor pr₁ P).obj E.obj)) :
    fourierMukaiBoundedCohToPlus pr₁ pr₂ P hPlus =
      DerivedCategory.TStructure.t.plus.lift
        ((Modules.derivedCoherentBounded X).ι ⋙ fourierMukaiPullTensor pr₁ P) hPlus ⋙
          pr₂.derivedPushforwardPlus :=
  rfl

/-- **Global `D⁺` vector-bundle Fourier–Mukai transform**
`Φ_{V⟦d⟧}(-) = Rpr_{2,*}((V ⊗ pr₁^*(-))⟦d⟧) : D⁺(𝒪_X) ⥤ D⁺(𝒪_Y)` for any flat morphism
`pr₁ : Z ⟶ X`, any morphism `pr₂ : Z ⟶ Y`, any finite locally free sheaf `V` on `Z`, and `d : ℤ`. -/
@[expose] noncomputable def fourierMukaiVectorBundlePlus
    {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (pr₂ : Z ⟶ Y) (V : FiniteLocallyFreeSheaf Z) (d : ℤ) :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus Y.Modules :=
  have _ : PreservesFiniteLimits (tensorLeft V.obj) :=
    Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree V.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft V.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft V.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft V.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft V.obj)
  have _ : (tensorLeft V.obj).Additive :=
    (tensorLeft V.obj).additive_of_preserves_binary_products
  (Modules.pullback pr₁).mapDerivedCategoryPlus ⋙
    (tensorLeft V.obj).mapDerivedCategoryPlus ⋙
      shiftFunctor (DerivedCategory.Plus Z.Modules) d ⋙
        pr₂.derivedPushforwardPlus

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.fourierMukaiVectorBundlePlus`. -/
theorem fourierMukaiVectorBundlePlus_def {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (pr₂ : Z ⟶ Y) (V : FiniteLocallyFreeSheaf Z) (d : ℤ) :
    have _ : PreservesFiniteLimits (tensorLeft V.obj) :=
      Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree V.property
    have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft V.obj) :=
      (Adjunction.ofIsLeftAdjoint (tensorLeft V.obj)).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (tensorLeft V.obj) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft V.obj)
    have _ : (tensorLeft V.obj).Additive :=
      (tensorLeft V.obj).additive_of_preserves_binary_products
    fourierMukaiVectorBundlePlus pr₁ pr₂ V d =
      (Modules.pullback pr₁).mapDerivedCategoryPlus ⋙
        (tensorLeft V.obj).mapDerivedCategoryPlus ⋙
          shiftFunctor (DerivedCategory.Plus Z.Modules) d ⋙
            pr₂.derivedPushforwardPlus :=
  rfl

/-- Unshifted (`d = 0`) simplification of `fourierMukaiVectorBundlePlus`. -/
noncomputable def fourierMukaiVectorBundlePlusZeroIso {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] [HasDerivedCategory Z.Modules]
    (pr₁ : Z ⟶ X) [Flat pr₁] (pr₂ : Z ⟶ Y) (V : FiniteLocallyFreeSheaf Z) :
    have _ : PreservesFiniteLimits (tensorLeft V.obj) :=
      Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree V.property
    have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft V.obj) :=
      (Adjunction.ofIsLeftAdjoint (tensorLeft V.obj)).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (tensorLeft V.obj) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft V.obj)
    have _ : (tensorLeft V.obj).Additive :=
      (tensorLeft V.obj).additive_of_preserves_binary_products
    fourierMukaiVectorBundlePlus pr₁ pr₂ V 0 ≅
      (Modules.pullback pr₁).mapDerivedCategoryPlus ⋙
        (tensorLeft V.obj).mapDerivedCategoryPlus ⋙
          pr₂.derivedPushforwardPlus := by
  have _ : PreservesFiniteLimits (tensorLeft V.obj) :=
    Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree V.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft V.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft V.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft V.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft V.obj)
  have _ : (tensorLeft V.obj).Additive :=
    (tensorLeft V.obj).additive_of_preserves_binary_products
  exact Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (shiftFunctorZero (DerivedCategory.Plus Z.Modules) ℤ)
      pr₂.derivedPushforwardPlus ≪≫ Functor.leftUnitor _))

private noncomputable def mapDerivedCategoryPlusIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {G₁ G₂ : C ⥤ D} [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (e : G₁ ≅ G₂) :
    G₁.mapDerivedCategoryPlus ≅ G₂.mapDerivedCategoryPlus :=
  ((DerivedCategory.TStructure.t (C := D)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (ObjectProperty.liftCompιIso _ _ _ ≪≫
      Functor.isoWhiskerLeft DerivedCategory.Plus.ι (NatIso.mapDerivedCategory e) ≪≫
      (ObjectProperty.liftCompιIso _ _ _).symm)

private noncomputable def mapDerivedCategoryPlusIdIso (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] :
    (𝟭 C).mapDerivedCategoryPlus ≅ 𝟭 (DerivedCategory.Plus C) :=
  ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (ObjectProperty.liftCompιIso _ _ _ ≪≫
      Functor.isoWhiskerLeft DerivedCategory.Plus.ι (Functor.mapDerivedCategoryIdIso C) ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

/-- **Graph / pushforward Fourier–Mukai identity**: on `Z = X` with `pr₁ = 𝟙 X`, `pr₂ = f : X ⟶ Y`,
and the trivial line bundle `𝒪_X` in degree `0`, `fourierMukaiVectorBundlePlus` is canonically
isomorphic to `f.derivedPushforwardPlus` (`Rf_*`). -/
noncomputable def fourierMukaiVectorBundlePlusPushforwardIso
    {X Y : _root_.AlgebraicGeometry.Scheme.{u}}
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] (f : X ⟶ Y) :
    fourierMukaiVectorBundlePlus (𝟙 X) f
      ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)) 0 ≅
      f.derivedPushforwardPlus := by
  let E₀ : FiniteLocallyFreeSheaf X :=
    (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)
  have _ : PreservesFiniteLimits (tensorLeft E₀.obj) :=
    Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E₀.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E₀.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E₀.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E₀.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E₀.obj)
  have _ : (tensorLeft E₀.obj).Additive :=
    (tensorLeft E₀.obj).additive_of_preserves_binary_products
  let ePullId : Modules.pullback (𝟙 X) ≅ 𝟭 X.Modules := Modules.pullbackId X
  let eTriv : tensorLeft E₀.obj ≅ 𝟭 X.Modules :=
    NatIso.ofComponents (fun M ↦ whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) M ≪≫ λ_ M)
      (fun g ↦ by
        dsimp [E₀, whiskerRightIso]
        rw [MonoidalCategory.whisker_exchange_assoc, leftUnitor_naturality]
        simp only [Category.assoc])
  exact fourierMukaiVectorBundlePlusZeroIso (𝟙 X) f E₀ ≪≫
    Functor.isoWhiskerRight (mapDerivedCategoryPlusIso ePullId ≪≫
      mapDerivedCategoryPlusIdIso X.Modules) _ ≪≫
    Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerRight (mapDerivedCategoryPlusIso eTriv ≪≫
      mapDerivedCategoryPlusIdIso X.Modules) _ ≪≫
    Functor.leftUnitor _

/-- **Diagonal / identity Fourier–Mukai identity**: on `Z = X` with `pr₁ = 𝟙 X`, `pr₂ = 𝟙 X`, and
trivial kernel `𝒪_X` in degree `0`, `fourierMukaiVectorBundlePlus` is canonically isomorphic to
`𝟭 (DerivedCategory.Plus X.Modules)`. -/
noncomputable def fourierMukaiVectorBundlePlusIdIso (X : _root_.AlgebraicGeometry.Scheme.{u})
    [HasDerivedCategory X.Modules] :
    fourierMukaiVectorBundlePlus (𝟙 X) (𝟙 X)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)) 0 ≅
      𝟭 (DerivedCategory.Plus X.Modules) := by
  have _ : PreservesFiniteLimits (Modules.pushforward (𝟙 X)) :=
    Functor.preservesFiniteLimits_of_preservesHomology (Modules.pushforward (𝟙 X))
  have _ : PreservesColimitsOfSize.{0, 0} (Modules.pushforward (𝟙 X)) :=
    (SerreDualityProof.closedPushforwardShriekAdj (𝟙 X)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (Modules.pushforward (𝟙 X)) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (Modules.pushforward (𝟙 X))
  exact fourierMukaiVectorBundlePlusPushforwardIso (𝟙 X) ≪≫
    _root_.AlgebraicGeometry.Scheme.Hom.closedDerivedPushforwardIsoMapPlus (𝟙 X) ≪≫
    mapDerivedCategoryPlusIso (Modules.pushforwardId X) ≪≫
    mapDerivedCategoryPlusIdIso X.Modules

end FourierMukaiTransforms

end PaperLib.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry

/-- **Orlov's Fourier–Mukai Representability and Kernel Uniqueness Theorem** (Orlov 1997,
*Equivalences of derived categories and K3 surfaces*, J. Math. Sci. 84 (1997), no. 5, 1361–1381,
Theorem 2.2; Huybrechts 2006, *Fourier–Mukai Transforms in Algebraic Geometry*, Oxford University
Press, Theorem 5.14; Lunts–Orlov 2010, *Uniqueness of enhancement for triangulated categories*,
J. Amer. Math. Soc. 23 (2010), 853–908, Corollary 9.13):
let `X` and `Y` be smooth projective schemes of relative dimensions `dX` and `dY` over a field `k`,
and let `F : Dᵇ_coh(X) ⥤ Dᵇ_coh(Y)` be a fully faithful `k`-linear triangulated functor admitting
both right and left adjoints. Then there exists an object `P ∈ Dᵇ_coh(X ×_{Spec k} Y)`, unique up
to isomorphism, representing `F` as the Fourier–Mukai transform `Φ_P`. -/
megatheorem orlov_fourier_mukai_representability (k : Type u) [Field k]
    (X Y : _root_.AlgebraicGeometry.Scheme.{u})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of k))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of k))]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension dY (Y ↘ Spec (.of k))]
    [_root_.AlgebraicGeometry.Scheme.IsProjectiveOver k (X := X)]
    [_root_.AlgebraicGeometry.Scheme.IsProjectiveOver k (X := Y)]
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
    [HasDerivedCategory (Limits.pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).Modules]
    (F : X.BoundedDerivedCoh ⥤ Y.BoundedDerivedCoh)
    [F.Full] [F.Faithful] [F.Additive] [F.Linear k] [F.CommShift ℤ] [F.IsTriangulated]
    [F.IsRightAdjoint] [F.IsLeftAdjoint] :
    let +zeta pr₁ := Limits.pullback.fst (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
    let +zeta pr₂ := Limits.pullback.snd (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
    let +zeta _ : Smooth pr₁ := SmoothOfRelativeDimension.smooth dY pr₁
    ∃ (P : (Limits.pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).BoundedDerivedCoh)
      (hPlus : ∀ E : X.BoundedDerivedCoh,
        DerivedCategory.TStructure.t.plus ((Scheme.fourierMukaiPullTensor pr₁ P.obj).obj E.obj)),
      Nonempty (F ⋙ Scheme.boundedDerivedCohToPlus Y ≅
        Scheme.fourierMukaiBoundedCohToPlus pr₁ pr₂ P.obj hPlus) ∧
      ∀ (Q : (Limits.pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).BoundedDerivedCoh)
        (hPlusQ : ∀ E : X.BoundedDerivedCoh,
          DerivedCategory.TStructure.t.plus ((Scheme.fourierMukaiPullTensor pr₁ Q.obj).obj E.obj)),
        Nonempty (F ⋙ Scheme.boundedDerivedCohToPlus Y ≅
          Scheme.fourierMukaiBoundedCohToPlus pr₁ pr₂ Q.obj hPlusQ) →
          Nonempty (P ≅ Q)

/-- **Orlov's Derived-Equivalence Kernel Corollary**: every `k`-linear triangulated equivalence
`e : Dᵇ_coh(X) ≌ Dᵇ_coh(Y)` between smooth projective `k`-schemes `X` and `Y` is represented by a
Fourier–Mukai kernel `P ∈ Dᵇ_coh(X ×_{Spec k} Y)`, unique up to isomorphism. -/
@[megatheorem_corollary]
theorem orlov_derived_equivalence_fourier_mukai_kernel (k : Type u) [Field k]
    (X Y : _root_.AlgebraicGeometry.Scheme.{u})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of k))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of k))]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension dY (Y ↘ Spec (.of k))]
    [_root_.AlgebraicGeometry.Scheme.IsProjectiveOver k (X := X)]
    [_root_.AlgebraicGeometry.Scheme.IsProjectiveOver k (X := Y)]
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
    [HasDerivedCategory (Limits.pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).Modules]
    (e : X.BoundedDerivedCoh ≌ Y.BoundedDerivedCoh)
    [e.functor.Additive] [e.functor.Linear k] [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    let +zeta pr₁ := Limits.pullback.fst (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
    let +zeta pr₂ := Limits.pullback.snd (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
    let +zeta _ : Smooth pr₁ := SmoothOfRelativeDimension.smooth dY pr₁
    ∃ (P : (Limits.pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).BoundedDerivedCoh)
      (hPlus : ∀ E : X.BoundedDerivedCoh,
        DerivedCategory.TStructure.t.plus ((Scheme.fourierMukaiPullTensor pr₁ P.obj).obj E.obj)),
      Nonempty (e.functor ⋙ Scheme.boundedDerivedCohToPlus Y ≅
        Scheme.fourierMukaiBoundedCohToPlus pr₁ pr₂ P.obj hPlus) ∧
      ∀ (Q : (Limits.pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).BoundedDerivedCoh)
        (hPlusQ : ∀ E : X.BoundedDerivedCoh,
          DerivedCategory.TStructure.t.plus ((Scheme.fourierMukaiPullTensor pr₁ Q.obj).obj E.obj)),
        Nonempty (e.functor ⋙ Scheme.boundedDerivedCohToPlus Y ≅
          Scheme.fourierMukaiBoundedCohToPlus pr₁ pr₂ Q.obj hPlusQ) →
          Nonempty (P ≅ Q) := by
  have _ : e.functor.IsRightAdjoint := e.symm.toAdjunction.isRightAdjoint
  have _ : e.functor.IsLeftAdjoint := e.toAdjunction.isLeftAdjoint
  exact orlov_fourier_mukai_representability k X Y dX dY e.functor

end PaperLib.AlgebraicGeometry

/-! ### 2. Spanning classes, Bridgeland's criterion, and Seidel–Thomas spherical twists -/

namespace PaperLib.CategoryTheory.Triangulated

section SpanningClassesAndBridgeland

/-- A class of objects `Ω : ObjectProperty C` in a preadditive category `C` with `ℤ`-shifts is a
**spanning class** (Bridgeland 1999; Huybrechts 2006, Definition 1.47) if both its right and left
shifted-`Hom` orthogonals consist solely of zero objects. -/
@[expose] def IsSpanningClass {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    (Ω : ObjectProperty C) : Prop :=
  (∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : Y ⟶ X⟦n⟧, f = 0) → IsZero X) ∧
    (∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : X ⟶ Y⟦n⟧, f = 0) → IsZero X)

/-- Definitional unfolding of `PaperLib.CategoryTheory.Triangulated.IsSpanningClass`. -/
theorem isSpanningClass_def {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    (Ω : ObjectProperty C) :
    IsSpanningClass Ω =
      ((∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : Y ⟶ X⟦n⟧, f = 0) → IsZero X) ∧
        (∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : X ⟶ Y⟦n⟧, f = 0) → IsZero X)) :=
  rfl

/-- Equivalence characterization of `PaperLib.CategoryTheory.Triangulated.IsSpanningClass`. -/
@[grind =]
theorem isSpanningClass_iff {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    (Ω : ObjectProperty C) :
    IsSpanningClass Ω ↔
      (∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : Y ⟶ X⟦n⟧, f = 0) → IsZero X) ∧
        (∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : X ⟶ Y⟦n⟧, f = 0) → IsZero X) :=
  Iff.rfl

/-- The whole category `⊤ : ObjectProperty C` is always a spanning class. -/
theorem isSpanningClass_top (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ] :
    IsSpanningClass (⊤ : ObjectProperty C) := by
  refine ⟨fun {X} hR ↦ ?_, fun {X} hL ↦ ?_⟩
  · have h0 := hR (Y := X) trivial 0 ((shiftFunctorZero C ℤ).inv.app X)
    exact (IsZero.iff_id_eq_zero X).mpr <| by
      simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app X) h0
  · have h0 := hL (Y := X) trivial 0 ((shiftFunctorZero C ℤ).inv.app X)
    exact (IsZero.iff_id_eq_zero X).mpr <| by
      simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app X) h0

/-- **Serre-functor spanning reduction**: if `C` carries a Bondal–Kapranov `SerreFunctor k C`
over a field `k` whose underlying functor commutes with `ℤ`-shifts, then right-orthogonal vanishing
alone suffices for `IsSpanningClass Ω`. -/
theorem isSpanningClass_of_serreFunctor {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (S : SerreFunctor k C) [S.functor.CommShift ℤ] {Ω : ObjectProperty C}
    (hR : ∀ ⦃X : C⦄, (∀ ⦃Y : C⦄, Ω Y → ∀ n : ℤ, ∀ f : Y ⟶ X⟦n⟧, f = 0) → IsZero X) :
    IsSpanningClass Ω := by
  refine ⟨hR, fun {X} hL ↦ ?_⟩
  have hSX : IsZero (S.functor.obj X) := hR fun {Y} hY n g ↦ by
    have _ : Subsingleton (X ⟶ Y⟦-n⟧) := subsingleton_of_forall_eq 0 (hL hY (-n))
    let eShift : (X⟦n⟧ ⟶ Y) ≃ₗ[k] (X ⟶ Y⟦-n⟧) :=
      ((shiftFunctor C (-n)).homLinearEquiv k (X⟦n⟧) Y).trans
        (Linear.homCongr k ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app X)
          (Iso.refl _))
    have hSubDom : Subsingleton (X⟦n⟧ ⟶ Y) := eShift.toEquiv.subsingleton
    have _ : Subsingleton (Module.Dual k (X⟦n⟧ ⟶ Y)) :=
      ⟨fun φ ψ ↦ LinearMap.ext fun u ↦ by rw [hSubDom.elim u 0, map_zero, map_zero]⟩
    have hSubCod : Subsingleton (Y ⟶ (S.functor.obj X)⟦n⟧) :=
      ((S.homEquiv (X⟦n⟧) Y).trans
        (Linear.homCongr k (Iso.refl Y)
          ((S.functor.commShiftIso n).app X))).symm.toEquiv.subsingleton
    exact hSubCod.elim g 0
  exact (S.inverse.map_isZero hSX).of_iso (S.unitIso.app X)

/-- **Semiorthogonal-decomposition spanning**: in any pretriangulated category `C`, if `(A, B)`
forms a semiorthogonal decomposition `IsSemiorthogonalDecomposition A B`, then `A ⊔ B` is
unconditionally a two-sided spanning class of `C`. -/
theorem isSpanningClass_sup_of_isSemiorthogonalDecomposition {C : Type u} [Category.{v} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (A B : ObjectProperty C)
    [ObjectProperty.IsSemiorthogonalDecomposition A B] :
    IsSpanningClass (A ⊔ B) := by
  refine ⟨fun {X} hR ↦ ?_, fun {X} hL ↦ ?_⟩
  · obtain ⟨BX, AX, u, v, w, hB, hA, hT⟩ :=
      ObjectProperty.IsSemiorthogonalDecomposition.exists_distTriang (A := A) (B := B) X
    have hu : u = 0 := by
      have h0 := hR (Y := BX) (Or.inr hB) 0 (u ≫ (shiftFunctorZero C ℤ).inv.app X)
      simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app X) h0
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 X) (by dsimp; rw [hu, zero_comp])
    dsimp at r hr
    have hr0 : r = 0 := by
      have h0 := hR (Y := AX) (Or.inl hA) 0 (r ≫ (shiftFunctorZero C ℤ).inv.app X)
      simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app X) h0
    exact (IsZero.iff_id_eq_zero X).mpr (hr.trans (by rw [hr0, comp_zero]))
  · obtain ⟨BX, AX, u, v, w, hB, hA, hT⟩ :=
      ObjectProperty.IsSemiorthogonalDecomposition.exists_distTriang (A := A) (B := B) X
    have hv : v = 0 := by
      have h0 := hL (Y := AX) (Or.inl hA) 0 (v ≫ (shiftFunctorZero C ℤ).inv.app AX)
      simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app AX) h0
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X) (by dsimp; rw [hv, comp_zero])
    dsimp at s hs
    have hs0 : s = 0 := by
      have h0 := hL (Y := BX) (Or.inr hB) 0 (s ≫ (shiftFunctorZero C ℤ).inv.app BX)
      simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app BX) h0
    exact (IsZero.iff_id_eq_zero X).mpr (hs.trans (by rw [hs0, zero_comp]))

private lemma precomp_counit_bijective_iff {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {H : D ⥤ C} {F : C ⥤ D} (adjL : H ⊣ F) (U V : C) :
    Function.Bijective (fun f : U ⟶ V ↦ adjL.counit.app U ≫ f) ↔
      Function.Bijective (F.map : (U ⟶ V) → (F.obj U ⟶ F.obj V)) := by
  have hEq : (fun f : U ⟶ V ↦ adjL.counit.app U ≫ f) =
      (adjL.homEquiv (F.obj U) V).symm ∘ (F.map : (U ⟶ V) → (F.obj U ⟶ F.obj V)) := by
    funext f
    dsimp
    rw [Adjunction.homEquiv_counit]
    exact (adjL.counit.naturality f).symm
  rw [hEq]
  exact Function.Bijective.of_comp_iff' (adjL.homEquiv (F.obj U) V).symm.bijective _

private lemma postcomp_unit_bijective_iff {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C} (adjR : F ⊣ G) (U V : C) :
    Function.Bijective (fun f : U ⟶ V ↦ f ≫ adjR.unit.app V) ↔
      Function.Bijective (F.map : (U ⟶ V) → (F.obj U ⟶ F.obj V)) := by
  have hEq : (fun f : U ⟶ V ↦ f ≫ adjR.unit.app V) =
      adjR.homEquiv U (F.obj V) ∘ (F.map : (U ⟶ V) → (F.obj U ⟶ F.obj V)) := by
    funext f
    dsimp
    rw [Adjunction.homEquiv_unit]
    exact adjR.unit.naturality f
  rw [hEq]
  exact Function.Bijective.of_comp_iff' (adjR.homEquiv U (F.obj V)).bijective _

section BridgelandCriterion

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasShift D ℤ]

/-- First step of Bridgeland's criterion: if `adjL : H ⊣ F` is a shift-commuting adjunction and `F`
is shifted-`Hom` bijective on a spanning class `Ω`, then the counit
`adjL.counit.app X : H(F(X)) ⟶ X` is an isomorphism for every `X ∈ Ω`. -/
theorem bridgeland_isIso_counit_of_mem {H : D ⥤ C} {F : C ⥤ D} (adjL : H ⊣ F)
    [Functor.CommShift H ℤ] [Functor.CommShift F ℤ] [Adjunction.CommShift adjL ℤ]
    {Ω : ObjectProperty C} (hΩ : IsSpanningClass Ω)
    (hBij : ∀ ⦃X Y : C⦄, Ω X → Ω Y → F.IsShiftedHomBijective X Y)
    {X : C} (hX : Ω X) : IsIso (adjL.counit.app X) := by
  obtain ⟨K, g, h, hTK⟩ := distinguished_cocone_triangle (adjL.counit.app X)
  have h12 : adjL.counit.app X ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hTK
  have h31 : h ≫ (adjL.counit.app X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hTK
  have hK0 : IsZero K := hΩ.2 fun {Y} hY n φ ↦ by
    have hBij0 : Function.Bijective (fun f : X ⟶ Y⟦n⟧ ↦ adjL.counit.app X ≫ f) :=
      (precomp_counit_bijective_iff adjL X (Y⟦n⟧)).2 (((hBij hX hY).shift_right n).map_bijective)
    have hBij1' : Function.Bijective (fun f : X⟦(1 : ℤ)⟧ ⟶ Y⟦n⟧ ↦
        adjL.counit.app (X⟦(1 : ℤ)⟧) ≫ f) :=
      (precomp_counit_bijective_iff adjL (X⟦(1 : ℤ)⟧) (Y⟦n⟧)).2
        ((((hBij hX hY).shift_left 1).shift_right n).map_bijective)
    have hBij1 : Function.Bijective
        (fun f : X⟦(1 : ℤ)⟧ ⟶ Y⟦n⟧ ↦ (adjL.counit.app X)⟦(1 : ℤ)⟧' ≫ f) := by
      refine ⟨fun f₁ f₂ hEq ↦ hBij1'.1 ?_, fun u ↦ ?_⟩
      · apply (cancel_epi (((F ⋙ H).commShiftIso (1 : ℤ)).inv.app X)).mp
        rwa [Adjunction.commShiftIso_inv_app_counit_app_assoc adjL ℤ (1 : ℤ) X,
          Adjunction.commShiftIso_inv_app_counit_app_assoc adjL ℤ (1 : ℤ) X]
      · obtain ⟨f, hf⟩ := hBij1'.2 (((F ⋙ H).commShiftIso (1 : ℤ)).hom.app X ≫ u)
        refine ⟨f, ?_⟩
        dsimp only at hf ⊢
        rw [← Adjunction.commShiftIso_inv_app_counit_app_assoc adjL ℤ (1 : ℤ) X f, hf,
          Iso.inv_hom_id_app_assoc]
    have hgφ : g ≫ φ = 0 := hBij0.1 <| by
      dsimp only
      rw [← Category.assoc, h12, zero_comp, comp_zero]
    obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ hTK φ hgφ
    dsimp at ψ hψ
    obtain ⟨ξ, hξ⟩ := hBij1.2 ψ
    dsimp only at hξ
    rw [hψ, ← hξ, ← Category.assoc, h31, zero_comp]
  exact (Triangle.isZero₃_iff_isIso₁ _ hTK).mp hK0

/-- **Bridgeland's unit isomorphism theorem** (Bridgeland 1999, Theorem 2.3; Huybrechts 2006,
Proposition 1.49): if `F : C ⥤ D` admits both a left adjoint `adjL : H ⊣ F` and a right adjoint
`adjR : F ⊣ G` compatible with `ℤ`-shifts, and `F` is shifted-`Hom` bijective on a spanning class
`Ω`, then `adjR.unit.app Z : Z ⟶ G(F(Z))` is an isomorphism for every `Z : C`. -/
theorem bridgeland_isIso_unit {H : D ⥤ C} {F : C ⥤ D} {G : D ⥤ C}
    (adjL : H ⊣ F) (adjR : F ⊣ G)
    [Functor.CommShift H ℤ] [Functor.CommShift F ℤ] [Functor.CommShift G ℤ]
    [Adjunction.CommShift adjL ℤ] [Adjunction.CommShift adjR ℤ]
    {Ω : ObjectProperty C} (hΩ : IsSpanningClass Ω)
    (hBij : ∀ ⦃X Y : C⦄, Ω X → Ω Y → F.IsShiftedHomBijective X Y)
    (Z : C) : IsIso (adjR.unit.app Z) := by
  have hPostUnit : ∀ {X : C}, Ω X → ∀ (m : ℤ) (W : C),
      Function.Bijective (fun f : X⟦m⟧ ⟶ W ↦ f ≫ adjR.unit.app W) := fun {X} hX m W ↦ by
    have _ : IsIso (adjL.counit.app X) := bridgeland_isIso_counit_of_mem adjL hΩ hBij hX
    have hSh : ((F ⋙ H).commShiftIso m).inv.app X ≫ adjL.counit.app (X⟦m⟧) =
        (adjL.counit.app X)⟦m⟧' := adjL.commShiftIso_inv_app_counit_app ℤ m X
    have _ : IsIso (adjL.counit.app (X⟦m⟧)) := IsIso.of_isIso_fac_left hSh
    have hPre : Function.Bijective (fun f : X⟦m⟧ ⟶ W ↦ adjL.counit.app (X⟦m⟧) ≫ f) :=
      ⟨fun _ _ h ↦ (cancel_epi (adjL.counit.app (X⟦m⟧))).mp h,
        fun g ↦ ⟨inv (adjL.counit.app (X⟦m⟧)) ≫ g, IsIso.hom_inv_id_assoc _ g⟩⟩
    exact (postcomp_unit_bijective_iff adjR (X⟦m⟧) W).2
      ((precomp_counit_bijective_iff adjL (X⟦m⟧) W).1 hPre)
  obtain ⟨CZ, p, q, hTC⟩ := distinguished_cocone_triangle (adjR.unit.app Z)
  have h12 : adjR.unit.app Z ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hTC
  have h31 : q ≫ (adjR.unit.app Z)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hTC
  have hCZ0 : IsZero CZ := hΩ.1 fun {X} hX n φ ↦ by
    let X' := X⟦-n⟧
    have hZeroX' : ∀ φ' : X' ⟶ CZ, φ' = 0 := fun φ' ↦ by
      have hBij0 : Function.Bijective (fun f : X' ⟶ Z ↦ f ≫ adjR.unit.app Z) :=
        hPostUnit hX (-n) Z
      have hBij1' : Function.Bijective
          (fun f : X' ⟶ Z⟦(1 : ℤ)⟧ ↦ f ≫ adjR.unit.app (Z⟦(1 : ℤ)⟧)) :=
        hPostUnit hX (-n) (Z⟦(1 : ℤ)⟧)
      have hBij1 : Function.Bijective
          (fun f : X' ⟶ Z⟦(1 : ℤ)⟧ ↦ f ≫ (adjR.unit.app Z)⟦(1 : ℤ)⟧') := by
        refine ⟨fun f₁ f₂ hEq ↦ hBij1'.1 ?_, fun u ↦ ?_⟩
        · apply (cancel_mono (((F ⋙ G).commShiftIso (1 : ℤ)).hom.app Z)).mp
          rwa [Category.assoc, Category.assoc,
            Adjunction.unit_app_commShiftIso_hom_app adjR ℤ (1 : ℤ) Z]
        · obtain ⟨f, hf⟩ := hBij1'.2 (u ≫ ((F ⋙ G).commShiftIso (1 : ℤ)).inv.app Z)
          refine ⟨f, ?_⟩
          dsimp only at hf ⊢
          rw [← Adjunction.unit_app_commShiftIso_hom_app adjR ℤ (1 : ℤ) Z, ← Category.assoc, hf,
            Category.assoc, Iso.inv_hom_id_app]
          exact Category.comp_id u
      have hφ'q : φ' ≫ q = 0 := hBij1.1 <| by
        dsimp only
        rw [Category.assoc, h31, comp_zero, zero_comp]
      obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₃ _ hTC φ' hφ'q
      dsimp at ψ hψ
      obtain ⟨ξ, hξ⟩ := hBij0.2 ψ
      dsimp only at hξ
      rw [hψ, ← hξ, Category.assoc, h12, comp_zero]
    let eCancel := (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app CZ
    have hMap0 : (shiftFunctor C (-n)).map φ = 0 :=
      (cancel_mono eCancel.hom).mp ((hZeroX' _).trans zero_comp.symm)
    exact (shiftFunctor C (-n)).map_injective
      (hMap0.trans ((shiftFunctor C (-n)).map_zero _ _).symm)
  exact (Triangle.isZero₃_iff_isIso₁ _ hTC).mp hCZ0

/-- **Bridgeland's full-faithfulness theorem**: under the hypotheses of `bridgeland_isIso_unit`,
`F` is globally fully faithful (`F.FullyFaithful`). -/
noncomputable def bridgelandFullyFaithful {H : D ⥤ C} {F : C ⥤ D} {G : D ⥤ C}
    (adjL : H ⊣ F) (adjR : F ⊣ G)
    [Functor.CommShift H ℤ] [Functor.CommShift F ℤ] [Functor.CommShift G ℤ]
    [Adjunction.CommShift adjL ℤ] [Adjunction.CommShift adjR ℤ]
    {Ω : ObjectProperty C} (hΩ : IsSpanningClass Ω)
    (hBij : ∀ ⦃X Y : C⦄, Ω X → Ω Y → F.IsShiftedHomBijective X Y) :
    F.FullyFaithful := by
  have hUnit : ∀ Z : C, IsIso (adjR.unit.app Z) := bridgeland_isIso_unit adjL adjR hΩ hBij
  have _ : IsIso adjR.unit := (NatTrans.isIso_iff_isIso_app adjR.unit).mpr hUnit
  exact adjR.fullyFaithfulLOfIsIsoUnit

variable [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- **Bridgeland's equivalence criterion via zero-reflecting right adjoint**: if in addition to
the hypotheses of `bridgelandFullyFaithful`, `F` is triangulated and `G` reflects zero objects
(`IsZero (G.obj Y) → IsZero Y`), then `F` is an equivalence of categories (`F.IsEquivalence`). -/
theorem bridgelandIsEquivalenceOfReflectsIsZero {H : D ⥤ C} {F : C ⥤ D} {G : D ⥤ C}
    (adjL : H ⊣ F) (adjR : F ⊣ G)
    [Functor.CommShift H ℤ] [Functor.CommShift F ℤ] [Functor.CommShift G ℤ]
    [Adjunction.CommShift adjL ℤ] [Adjunction.CommShift adjR ℤ] [F.IsTriangulated]
    {Ω : ObjectProperty C} (hΩ : IsSpanningClass Ω)
    (hBij : ∀ ⦃X Y : C⦄, Ω X → Ω Y → F.IsShiftedHomBijective X Y)
    (hCons : ∀ ⦃Y : D⦄, IsZero (G.obj Y) → IsZero Y) :
    F.IsEquivalence := by
  have _ : G.IsTriangulated := adjR.isTriangulated_rightAdjoint
  have hUnit : ∀ Z : C, IsIso (adjR.unit.app Z) := bridgeland_isIso_unit adjL adjR hΩ hBij
  have _ : IsIso adjR.unit := (NatTrans.isIso_iff_isIso_app adjR.unit).mpr hUnit
  have hCounit : ∀ Y : D, IsIso (adjR.counit.app Y) := fun Y ↦ by
    obtain ⟨QY, u, v, hTQ⟩ := distinguished_cocone_triangle (adjR.counit.app Y)
    have hGTQ := G.map_distinguished _ hTQ
    have _ : IsIso (adjR.unit.app (G.obj Y)) := hUnit (G.obj Y)
    have _ : IsIso (G.map (adjR.counit.app Y)) :=
      IsIso.of_isIso_fac_left (adjR.right_triangle_components Y)
    have hGQ0 : IsZero (G.obj QY) := (Triangle.isZero₃_iff_isIso₁ _ hGTQ).mpr ‹_›
    have hQ0 : IsZero QY := hCons hGQ0
    exact (Triangle.isZero₃_iff_isIso₁ _ hTQ).mp hQ0
  have _ : IsIso adjR.counit := (NatTrans.isIso_iff_isIso_app adjR.counit).mpr hCounit
  exact adjR.toEquivalence.isEquivalence_functor

/-- **Bridgeland's Equivalence Criterion on Semiorthogonally Indecomposable Targets** (Bridgeland
1999, Theorem 3.3; Huybrechts 2006, Proposition 1.50): let `F : C ⥤ D` satisfy the hypotheses of
`bridgelandFullyFaithful`, assume `C` contains at least one nonzero object, and assume `D` admits
no nontrivial semiorthogonal decomposition (`¬ HasNontrivialSemiorthogonalDecomposition D`, e.g.
any connected Calabi–Yau variety with trivial canonical bundle). Then `F` is a triangulated
equivalence (`F.IsEquivalence`). -/
theorem bridgelandIsEquivalence {H : D ⥤ C} {F : C ⥤ D} {G : D ⥤ C}
    (adjL : H ⊣ F) (adjR : F ⊣ G)
    [Functor.CommShift H ℤ] [Functor.CommShift F ℤ] [Functor.CommShift G ℤ]
    [Adjunction.CommShift adjL ℤ] [Adjunction.CommShift adjR ℤ] [F.IsTriangulated]
    {Ω : ObjectProperty C} (hΩ : IsSpanningClass Ω)
    (hBij : ∀ ⦃X Y : C⦄, Ω X → Ω Y → F.IsShiftedHomBijective X Y)
    (hNonzeroC : ∃ X₀ : C, ¬ IsZero X₀)
    (hIndecD : ¬ HasNontrivialSemiorthogonalDecomposition D) :
    F.IsEquivalence := by
  have hFF : F.FullyFaithful := bridgelandFullyFaithful adjL adjR hΩ hBij
  have _ : F.Full := hFF.full
  have _ : F.Faithful := hFF.faithful
  have _ : G.Additive := adjR.right_adjoint_additive
  have _ : F.Additive := adjR.left_adjoint_additive
  have _ : G.IsTriangulated := adjR.isTriangulated_rightAdjoint
  have hUnit : ∀ Z : C, IsIso (adjR.unit.app Z) := bridgeland_isIso_unit adjL adjR hΩ hBij
  refine bridgelandIsEquivalenceOfReflectsIsZero adjL adjR hΩ hBij fun {Y₀} hGY₀ ↦ ?_
  by_contra hNotZeroY₀
  let P : ObjectProperty D := F.essImage
  have hGY_orth : ∀ {W : D}, IsZero (G.obj W) → P.rightOrthogonal W :=
    fun {W} hGW Z f ⟨X, ⟨eX⟩⟩ ↦ by
      have hFX : ∀ g : F.obj X ⟶ W, g = 0 := fun g ↦
        (adjR.homEquiv X W).injective (hGW.eq_of_tgt _ (adjR.homEquiv X W 0))
      have h0 : eX.hom ≫ f = 0 := hFX (eX.hom ≫ f)
      exact (cancel_epi eX.hom).mp (h0.trans comp_zero.symm)
  have hSOD : ObjectProperty.IsSemiorthogonalDecomposition P.rightOrthogonal P :=
    { toIsSemiorthogonalPair := inferInstance
      exists_distTriang := fun W ↦ by
        obtain ⟨QW, u, v, hTW⟩ := distinguished_cocone_triangle (adjR.counit.app W)
        have hGTW := G.map_distinguished _ hTW
        have _ : IsIso (adjR.unit.app (G.obj W)) := hUnit (G.obj W)
        have _ : IsIso (G.map (adjR.counit.app W)) :=
          IsIso.of_isIso_fac_left (adjR.right_triangle_components W)
        have hGQ0 : IsZero (G.obj QW) := (Triangle.isZero₃_iff_isIso₁ _ hGTW).mpr ‹_›
        exact ⟨F.obj (G.obj W), QW, adjR.counit.app W, u, v,
          ⟨G.obj W, ⟨Iso.refl _⟩⟩, hGY_orth hGQ0, hTW⟩ }
  obtain ⟨X₀, hX₀⟩ := hNonzeroC
  have hFX₀ : ¬ IsZero (F.obj X₀) := fun hz ↦
    hX₀ (IsZero.of_full_of_faithful_of_isZero F X₀ hz)
  apply hIndecD
  exact ⟨P.rightOrthogonal, P, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨hSOD, ⟨Y₀, hGY_orth hGY₀, hNotZeroY₀⟩, ⟨F.obj X₀, ⟨X₀, ⟨Iso.refl _⟩⟩, hFX₀⟩⟩⟩

end BridgelandCriterion

end SpanningClassesAndBridgeland

section SeidelThomasSphericalTwist

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Canonical Seidel–Thomas self-evaluation morphism `ev_{E, E} : E ⊞ E⟦-d⟧ ⟶ E` sending the
identity component by `𝟙 E` and the top-degree generator by `τ : E⟦-d⟧ ⟶ E`. -/
@[expose] noncomputable def seidelThomasSelfEval (E : D) {d : ℤ} (τ : E⟦-d⟧ ⟶ E) :
    E ⊞ E⟦-d⟧ ⟶ E :=
  biprod.desc (𝟙 E) τ

/-- **Seidel–Thomas spherical twist self-shift** (Seidel–Thomas 2001, Proposition 2.10; Huybrechts
2006, Lemma 8.4): for any object `E : D`, integer `d : ℤ`, morphism `τ : E⟦-d⟧ ⟶ E`, and
distinguished Seidel–Thomas twist triangle
`E ⊞ E⟦-d⟧ --(biprod.desc (𝟙 E) τ)--> E ⟶ TE ⟶ (E ⊞ E⟦-d⟧)⟦1⟧`,
there exists an isomorphism `TE ≅ E⟦1 - d⟧`. -/
theorem seidelThomasSelfTwistIso (E : D) {d : ℤ} (τ : E⟦-d⟧ ⟶ E) {TE : D}
    {p : E ⟶ TE} {q : TE ⟶ (E ⊞ E⟦-d⟧)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (seidelThomasSelfEval E τ) p q ∈ distTriang D) :
    Nonempty (TE ≅ E⟦1 - d⟧) := by
  let σ : E ⊞ E⟦-d⟧ ≅ E ⊞ E⟦-d⟧ :=
    { hom := biprod.lift (biprod.fst + biprod.snd ≫ τ) biprod.snd
      inv := biprod.lift (biprod.fst - biprod.snd ≫ τ) biprod.snd
      hom_inv_id := by
        apply biprod.hom_ext
        · simp [Preadditive.comp_sub, add_sub_cancel_right]
        · simp
      inv_hom_id := by
        apply biprod.hom_ext
        · simp [Preadditive.comp_add, sub_add_cancel]
        · simp }
  let eBraid : E⟦-d⟧ ⊞ E ≅ E ⊞ E⟦-d⟧ := biprod.braiding (E⟦-d⟧) E
  have hComm : (binaryBiproductTriangle (E⟦-d⟧) E).rotate.mor₁ ≫ 𝟙 E =
      (eBraid ≪≫ σ.symm).hom ≫ seidelThomasSelfEval E τ := by
    refine Eq.trans (Category.comp_id (biprod.snd : E⟦-d⟧ ⊞ E ⟶ E)) ?_
    dsimp [eBraid, σ, seidelThomasSelfEval]
    apply biprod.hom_ext' <;> simp
  have hRot : (binaryBiproductTriangle (E⟦-d⟧) E).rotate ∈ distTriang D :=
    rot_of_distTriang _ (binaryBiproductTriangle_distinguished (E⟦-d⟧) E)
  let eTri := isoTriangleOfIso₁₂ _ _ hRot hT (eBraid ≪≫ σ.symm) (Iso.refl E) hComm
  let eObj₃ : (E⟦-d⟧)⟦(1 : ℤ)⟧ ≅ TE := Triangle.π₃.mapIso eTri
  exact ⟨eObj₃.symm ≪≫ ((shiftFunctorAdd' D (-d) 1 (1 - d) (by ring)).symm.app E)⟩

/-- Preservation of `$d$-sphericality` under the Seidel–Thomas self-twist: if `E` is `$d$-spherical`
with respect to a shift-commuting endofunctor `ω : D ⥤ D`, then any cone `TE` of
`seidelThomasSelfEval E τ` is again `$d$-spherical`. -/
theorem isSpherical_seidelThomasSelfTwist (k : Type w) [Field k] [Linear k D]
    [∀ n : ℤ, (shiftFunctor D n).Linear k]
    {d : ℤ} {ω : D ⥤ D} [ω.CommShift ℤ] {E : D}
    (hE : IsSpherical k d ω E) (τ : E⟦-d⟧ ⟶ E) {TE : D}
    {p : E ⟶ TE} {q : TE ⟶ (E ⊞ E⟦-d⟧)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (seidelThomasSelfEval E τ) p q ∈ distTriang D) :
    IsSpherical k d ω TE := by
  obtain ⟨eTE⟩ := seidelThomasSelfTwistIso E τ hT
  exact (isSpherical_congr k (Iso.refl ω) eTE).mpr
    ((isSpherical_shift_iff k d ω E (1 - d)).mpr hE)

/-- **Seidel–Thomas spherical twist on the orthogonal complement**: for any object `X : D` whose
shifted evaluation source `Z` is zero (`IsZero Z`, corresponding to `Hom*(E, X) = 0`), any
distinguished twist triangle `Z ⟶ X ⟶ TX ⟶ Z⟦1⟧` yields an isomorphism `X ≅ TX`. -/
noncomputable def seidelThomasOrthogonalTwistIso {Z X TX : D} (hZ : IsZero Z)
    {ev : Z ⟶ X} {p : X ⟶ TX} {q : TX ⟶ Z⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ev p q ∈ distTriang D) : X ≅ TX :=
  have _ : IsIso p := (Triangle.isZero₁_iff_isIso₂ _ hT).mp hZ
  asIso p

end SeidelThomasSphericalTwist

end PaperLib.CategoryTheory.Triangulated

/-! ### 3. Tilting bundles, Beilinson's `ℙ^{n+1}_k` collection, and Kapranov's index -/

namespace PaperLib.CategoryTheory.Triangulated

section StrongExceptionalToTilting

/-- The finite biproduct `⨁ i : Fin m, E i` of any `k`-strong exceptional collection `E` is a
pretilting object (`Hom(⨁ E, (⨁ E)⟦n⟧) = 0` for all `n ≠ 0`). -/
theorem isPretilting_biproduct_of_strongExceptionalCollection {k : Type w} [Semiring k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C]
    {m : ℕ} {E : Fin m → C} (hE : IsStrongExceptionalCollection k E) :
    IsPretilting (⨁ E) := by
  intro n hn f
  refine biproduct.hom_ext' _ _ fun i ↦ ?_
  rw [comp_zero]
  have htot : (shiftFunctor C n).map (∑ j : Fin m, biproduct.π E j ≫ biproduct.ι E j) =
      𝟙 ((⨁ E)⟦n⟧) := by
    rw [biproduct.total, CategoryTheory.Functor.map_id]
  calc biproduct.ι E i ≫ f
      = biproduct.ι E i ≫ f ≫ 𝟙 ((⨁ E)⟦n⟧) := by rw [Category.comp_id]
    _ = biproduct.ι E i ≫ f ≫
          (shiftFunctor C n).map (∑ j : Fin m, biproduct.π E j ≫ biproduct.ι E j) := by
        rw [htot]
    _ = ∑ j : Fin m, (biproduct.ι E i ≫ f ≫ (shiftFunctor C n).map (biproduct.π E j)) ≫
          (shiftFunctor C n).map (biproduct.ι E j) := by
        rw [CategoryTheory.Functor.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hj0 : biproduct.ι E i ≫ f ≫ (shiftFunctor C n).map (biproduct.π E j) = 0 :=
          (hE.2 i j hn).elim _ 0
        rw [hj0, zero_comp]

/-- A full `k`-strong exceptional collection `E : Fin m → C` (one whose biproduct generates `C` as
a classical triangulated generator) has tilting biproduct `IsTilting (⨁ E)`. -/
theorem isTilting_biproduct_of_strongExceptionalCollection {k : Type w} [Semiring k]
    {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {m : ℕ} {E : Fin m → C} (hE : IsStrongExceptionalCollection k E)
    (hGen : (ObjectProperty.singleton (⨁ E)).IsClassicalTriangulatedGenerator) :
    IsTilting (⨁ E) :=
  ⟨isPretilting_biproduct_of_strongExceptionalCollection hE, hGen⟩

end StrongExceptionalToTilting

end PaperLib.CategoryTheory.Triangulated

namespace PaperLib.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

/-- A finite locally free sheaf `T : FiniteLocallyFreeSheaf X` on an Oka-coherent quasi-compact
scheme `X` is a **tilting bundle** on `Dᵇ_coh(X)` if its degree-`0` bounded coherent object
`(X.perfToBoundedDerivedCoh).obj ⟨(singleFunctor X.Modules 0).obj T.obj, ...⟩` is a tilting object
in `X.BoundedDerivedCoh`. -/
@[expose] def IsTiltingBundle {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.IsOkaCoherent]
    [CompactSpace X] [HasDerivedCategory.{w} X.Modules] (T : FiniteLocallyFreeSheaf X) : Prop :=
  CategoryTheory.Triangulated.IsTilting
    (X.perfToBoundedDerivedCoh.obj
      ⟨(DerivedCategory.singleFunctor X.Modules 0).obj T.obj,
        derivedPerfect_singleFunctor_obj 0 T.property⟩)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.Modules.IsTiltingBundle`. -/
theorem isTiltingBundle_def {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.IsOkaCoherent]
    [CompactSpace X] [HasDerivedCategory.{w} X.Modules] (T : FiniteLocallyFreeSheaf X) :
    IsTiltingBundle T =
      CategoryTheory.Triangulated.IsTilting
        (X.perfToBoundedDerivedCoh.obj
          ⟨(DerivedCategory.singleFunctor X.Modules 0).obj T.obj,
            derivedPerfect_singleFunctor_obj 0 T.property⟩) :=
  rfl

/-- Characterization of `PaperLib.AlgebraicGeometry.Scheme.Modules.IsTiltingBundle`. -/
@[simp, grind =]
theorem isTiltingBundle_iff {X : _root_.AlgebraicGeometry.Scheme.{u}} [X.IsOkaCoherent]
    [CompactSpace X] [HasDerivedCategory.{w} X.Modules] (T : FiniteLocallyFreeSheaf X) :
    IsTiltingBundle T ↔
      CategoryTheory.Triangulated.IsTilting
        (X.perfToBoundedDerivedCoh.obj
          ⟨(DerivedCategory.singleFunctor X.Modules 0).obj T.obj,
            derivedPerfect_singleFunctor_obj 0 T.property⟩) :=
  Iff.rfl

end PaperLib.AlgebraicGeometry.Scheme.Modules

namespace PaperLib.AlgebraicGeometry

section BeilinsonProjectiveSpaceCollection

/-- Projective `(n + 1)`-space `ℙ^{n+1}_R = Proj (Sym(R^{n+2}))` over a commutative ring `R`. -/
noncomputable abbrev projectiveSpaceScheme (R : Type u) [CommRing R] (n : ℕ) :
    _root_.AlgebraicGeometry.Scheme.{u} :=
  Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))

/-- The twisting sheaf `𝒪_{ℙ^{n+1}_R}(m)` (`m : ℤ`) on `projectiveSpaceScheme R n`. -/
noncomputable abbrev projectiveSpaceTwistingSheaf (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) :
    (projectiveSpaceScheme R n).Modules :=
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R)) m

/-- Degree-`0` twisting complex `𝒪_{ℙ^{n+1}_R}(m)[0]` in
`DerivedCategory (projectiveSpaceScheme R n).Modules`. -/
noncomputable abbrev projectiveSpaceTwistingComplex (R : Type u) [CommRing R] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme R n).Modules] (m : ℤ) :
    DerivedCategory (projectiveSpaceScheme R n).Modules :=
  (DerivedCategory.singleFunctor (projectiveSpaceScheme R n).Modules 0).obj
    (projectiveSpaceTwistingSheaf R n m)

/-- Degree-`0` twisting complex `𝒪_{ℙ^{n+1}_R}(m)[0]` in
`DerivedCategory.Bounded (projectiveSpaceScheme R n).Modules`. -/
noncomputable abbrev projectiveSpaceBoundedTwistingComplex (R : Type u) [CommRing R] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme R n).Modules] (m : ℤ) :
    DerivedCategory.Bounded (projectiveSpaceScheme R n).Modules :=
  (TauCeti.DerivedCategory.Bounded.singleFunctor (projectiveSpaceScheme R n).Modules 0).obj
    (projectiveSpaceTwistingSheaf R n m)

private noncomputable def projectiveSpaceTwistingInvertible (R : Type u) [CommRing R] (n : ℕ)
    (m : ℤ) : InvertibleSheaf (projectiveSpaceScheme R n) :=
  ⟨projectiveSpaceTwistingSheaf R n m, inferInstance⟩

/-- Degree-`0` twisting complex `𝒪_{ℙ^{n+1}_k}(m)[0]` in
`(projectiveSpaceScheme k n).BoundedDerivedCoh` over a field `k`. -/
noncomputable def projectiveSpaceBoundedCohTwistingComplex (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (m : ℤ) :
    (projectiveSpaceScheme k n).BoundedDerivedCoh :=
  have _ : IsNoetherian (projectiveSpaceScheme k n) :=
    isNoetherian_of_finiteType (projectiveSpaceScheme k n ↘ Spec (.of k))
  let L : FiniteLocallyFreeSheaf (projectiveSpaceScheme k n) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveSpaceScheme k n)).obj
      (projectiveSpaceTwistingInvertible k n m)
  (projectiveSpaceScheme k n).perfToBoundedDerivedCoh.obj
    ⟨projectiveSpaceTwistingComplex k n m,
      _root_.AlgebraicGeometry.Scheme.Modules.derivedPerfect_singleFunctor_obj 0 L.property⟩

private noncomputable def projectiveSpaceTwistingTensorIso (k : Type u) [Field k] (n : ℕ)
    (a b : ℤ) :
    projectiveSpaceTwistingSheaf k n a ⊗ projectiveSpaceTwistingSheaf k n b ≅
      projectiveSpaceTwistingSheaf k n (a + b) :=
  let L := projectiveSpaceTwistingInvertible k n a
  let K := projectiveSpaceTwistingInvertible k n b
  (InvertibleSheaf.tensorProductObjIso L K).symm ≪≫
    eqToIso (InvertibleSheaf.tensorProduct_obj L K) ≪≫
    _root_.AlgebraicGeometry.Scheme.Modules.isoOfSheafIso (projectiveSpaceScheme k n)
      (Proj.twistingSheaf.tensorProductIso
        (_root_.SymmetricAlgebra.ι k (Fin (n + 2) → k))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (n + 2) → k))
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k (Fin (n + 2) → k) id (by simp))
        a b)

private noncomputable def projectiveSpaceTwistingHomShiftUnitLinearEquiv (k : Type u) [Field k]
    (n : ℕ) [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (a b s : ℤ) :
    (projectiveSpaceTwistingComplex k n a ⟶ (projectiveSpaceTwistingComplex k n b)⟦s⟧) ≃ₗ[k]
      ((DerivedCategory.singleFunctor (projectiveSpaceScheme k n).Modules 0).obj
        (structureModule (projectiveSpaceScheme k n)) ⟶
        (projectiveSpaceTwistingComplex k n (b - a))⟦s⟧) :=
  let S0 := DerivedCategory.singleFunctor (projectiveSpaceScheme k n).Modules 0
  let eL := projectiveSpaceTwistingTensorIso k n a (-a) ≪≫
    eqToIso (congrArg (projectiveSpaceTwistingSheaf k n) (add_neg_cancel a)) ≪≫
    (Proj.unitIsoTwistingSheafZero _).symm
  let eR := projectiveSpaceTwistingTensorIso k n b (-a) ≪≫
    eqToIso (congrArg (projectiveSpaceTwistingSheaf k n) (sub_eq_add_neg b a).symm)
  (invertibleTensorHomShiftLinearEquiv k (projectiveSpaceTwistingInvertible k n (-a))
    (projectiveSpaceTwistingSheaf k n a) (projectiveSpaceTwistingSheaf k n b) s).trans
    (Linear.homCongr k (S0.mapIso eL) ((shiftFunctor _ s).mapIso (S0.mapIso eR)))

private theorem subsingleton_unit_to_projectiveSpaceTwisting_shift_of_pos (k : Type u) [Field k]
    (n : ℕ) [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules]
    {d : ℤ} (hd : -((n : ℤ) + 1) ≤ d) {s : ℤ} (hs : 0 < s) :
    Subsingleton ((DerivedCategory.singleFunctor (projectiveSpaceScheme k n).Modules 0).obj
      (structureModule (projectiveSpaceScheme k n)) ⟶
      (projectiveSpaceTwistingComplex k n d)⟦s⟧) := by
  have _ : Subsingleton (Cohomology (projectiveSpaceTwistingSheaf k n d) s.toNat) :=
    (Pi.basisFun k (Fin (n + 2))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by rw [Fintype.card_fin]; omega) (by omega)
  exact (structureComplexHomShiftLinearEquiv k (projectiveSpaceTwistingSheaf k n d)
    (le_of_lt hs)).toEquiv.subsingleton

/-- Every degree-`0` twisting complex `𝒪_{ℙ^{n+1}_k}(a)[0]` (`a : ℤ`) on `ℙ^{n+1}_k` is
`k`-exceptional in `D(ℙ^{n+1}_k)`. -/
theorem isExceptional_projectiveSpaceTwistingComplex (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (a : ℤ) :
    Triangulated.IsExceptional k (projectiveSpaceTwistingComplex k n a) := by
  rw [Triangulated.isExceptional_iff_finrank_eq_one]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · let eEnd : (projectiveSpaceTwistingComplex k n a ⟶ projectiveSpaceTwistingComplex k n a) ≃ₗ[k]
        Cohomology (projectiveSpaceTwistingSheaf k n ((0 : ℕ) : ℤ)) 0 :=
      (Linear.homCongr k (Iso.refl _)
        (((shiftFunctorZero _ ℤ).app (projectiveSpaceTwistingComplex k n a)).symm)).trans
        ((projectiveSpaceTwistingHomShiftUnitLinearEquiv k n a a 0).trans
          ((structureComplexHomShiftNatLinearEquiv k
            (projectiveSpaceTwistingSheaf k n (a - a)) 0).trans
            (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso k
              (eqToIso (congrArg (projectiveSpaceTwistingSheaf k n) (sub_self a))) 0)))
    rw [eEnd.finrank_eq,
      TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 0
        (Pi.basisFun k (Fin (n + 2))),
      Nat.multichoose_zero_right]
  · rcases lt_or_gt_of_ne hs with hneg | hpos
    · exact subsingleton_single_hom_shift_of_neg _ _ hneg
    · have _ := subsingleton_unit_to_projectiveSpaceTwisting_shift_of_pos.{w} k n
        (d := a - a) (by omega) hpos
      exact (projectiveSpaceTwistingHomShiftUnitLinearEquiv k n a a s).toEquiv.subsingleton

/-- **Beilinson's `(n + 2)`-term strong exceptional collection on `ℙ^{n+1}_k`** (Beilinson 1978,
*Coherent sheaves on `ℙ^n` and problems of linear algebra*, Funct. Anal. Appl. 12, 214–216):
for every dimension `n + 1 ≥ 1` (`n : ℕ`), every field `k`, and every integer twist `d : ℤ`,
`i ↦ 𝒪_{ℙ^{n+1}_k}(d + i)[0]` (`i : Fin (n + 2)`) is a `k`-strong exceptional collection in
`DerivedCategory (projectiveSpaceScheme k n).Modules`. -/
theorem isStrongExceptionalCollection_beilinsonTwisting (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (d : ℤ) :
    IsStrongExceptionalCollection k
      (fun i : Fin (n + 2) ↦ projectiveSpaceTwistingComplex.{w} k n (d + (i : ℕ))) := by
  refine ⟨⟨fun i ↦ isExceptional_projectiveSpaceTwistingComplex k n (d + (i : ℕ)),
    fun i j hij s ↦ ?_⟩, fun i j s hs ↦ ?_⟩
  · have hij' : (i : ℕ) < (j : ℕ) := hij
    have hj_lt : (j : ℕ) < n + 2 := j.isLt
    have _ : Subsingleton ((DerivedCategory.singleFunctor (projectiveSpaceScheme k n).Modules 0).obj
        (structureModule (projectiveSpaceScheme k n)) ⟶
        (projectiveSpaceTwistingComplex k n ((d + (i : ℕ)) - (d + (j : ℕ))))⟦s⟧) := by
      rcases lt_trichotomy s 0 with hneg | rfl | hpos
      · exact subsingleton_structureComplex_hom_shift_of_neg _ hneg
      · have _ : Subsingleton
            (Cohomology (projectiveSpaceTwistingSheaf k n ((d + (i : ℕ)) - (d + (j : ℕ)))) 0) :=
          TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by omega)
            (Pi.basisFun k (Fin (n + 2)))
        exact (structureComplexHomShiftNatLinearEquiv k _ 0).toEquiv.subsingleton
      · exact subsingleton_unit_to_projectiveSpaceTwisting_shift_of_pos k n (by omega) hpos
    exact (projectiveSpaceTwistingHomShiftUnitLinearEquiv k n (d + (j : ℕ)) (d + (i : ℕ))
      s).toEquiv.subsingleton
  · rcases lt_or_gt_of_ne hs with hneg | hpos
    · exact subsingleton_single_hom_shift_of_neg _ _ hneg
    · have hi_lt : (i : ℕ) < n + 2 := i.isLt
      have _ := subsingleton_unit_to_projectiveSpaceTwisting_shift_of_pos.{w} k n
        (d := (d + (j : ℕ)) - (d + (i : ℕ))) (by omega) hpos
      exact (projectiveSpaceTwistingHomShiftUnitLinearEquiv k n (d + (i : ℕ)) (d + (j : ℕ))
        s).toEquiv.subsingleton

/-- **Beilinson's `(n + 2)`-term strong exceptional collection in `Dᵇ(ℙ^{n+1}_k)`**. -/
theorem isStrongExceptionalCollection_bounded_beilinsonTwisting (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (d : ℤ) :
    IsStrongExceptionalCollection k
      (fun i : Fin (n + 2) ↦ projectiveSpaceBoundedTwistingComplex.{w} k n (d + (i : ℕ))) :=
  (Functor.isStrongExceptionalCollection_comp_iff k DerivedCategory.Bounded.ι _).mp
    (isStrongExceptionalCollection_beilinsonTwisting k n d)

/-- **Beilinson's `(n + 2)`-term strong exceptional collection in `Dᵇ_coh(ℙ^{n+1}_k)`**. -/
theorem isStrongExceptionalCollection_boundedCoh_beilinsonTwisting (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (d : ℤ) :
    let _ : CategoryTheory.Linear k (projectiveSpaceScheme k n).BoundedDerivedCoh :=
      inferInstanceAs (CategoryTheory.Linear k
        (_root_.AlgebraicGeometry.Scheme.Modules.derivedCoherentBounded
          (projectiveSpaceScheme k n)).FullSubcategory)
    IsStrongExceptionalCollection k
      (fun i : Fin (n + 2) ↦ projectiveSpaceBoundedCohTwistingComplex.{w} k n (d + (i : ℕ))) := by
  let _ : CategoryTheory.Linear k (projectiveSpaceScheme k n).BoundedDerivedCoh :=
    inferInstanceAs (CategoryTheory.Linear k
      (_root_.AlgebraicGeometry.Scheme.Modules.derivedCoherentBounded
        (projectiveSpaceScheme k n)).FullSubcategory)
  have _ : ((_root_.AlgebraicGeometry.Scheme.Modules.derivedCoherentBounded
      (projectiveSpaceScheme k n)).ι).Linear k :=
    ⟨fun _ _ ↦ rfl⟩
  exact (Functor.isStrongExceptionalCollection_comp_iff k
    (_root_.AlgebraicGeometry.Scheme.Modules.derivedCoherentBounded
      (projectiveSpaceScheme k n)).ι _).mp
    (isStrongExceptionalCollection_beilinsonTwisting k n d)

/-- **Ordering-sharpness witness on `ℙ^{n+1}_k`**: the reversed twisting sequence
`i ↦ 𝒪_{ℙ^{n+1}_k}(d + (n + 1 - i))[0]` is NOT an exceptional collection in `D(ℙ^{n+1}_k)`. -/
theorem not_isExceptionalCollection_reverse_beilinsonTwisting (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w} (projectiveSpaceScheme k n).Modules] (d : ℤ) :
    ¬ IsExceptionalCollection k
      (fun i : Fin (n + 2) ↦
        projectiveSpaceTwistingComplex.{w} k n (d + ((n + 1 - (i : ℕ) : ℕ) : ℤ))) := by
  intro hRev
  let i₀ : Fin (n + 2) := ⟨0, by omega⟩
  let i₁ : Fin (n + 2) := ⟨1, by omega⟩
  have hlt : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have hSub0 : Subsingleton (projectiveSpaceTwistingComplex.{w} k n
      (d + ((n + 1 - (i₁ : ℕ) : ℕ) : ℤ)) ⟶
      (projectiveSpaceTwistingComplex.{w} k n (d + ((n + 1 - (i₀ : ℕ) : ℕ) : ℤ)))⟦(0 : ℤ)⟧) :=
    hRev.subsingleton_hom_shift hlt 0
  let a := d + ((n : ℤ))
  let b := d + ((n : ℤ) + 1)
  have ha : d + ((n + 1 - (i₁ : ℕ) : ℕ) : ℤ) = a := by
    have hi₁ : (i₁ : ℕ) = 1 := rfl
    rw [hi₁]; dsimp [a]
  have hb : d + ((n + 1 - (i₀ : ℕ) : ℕ) : ℤ) = b := by
    have hi₀ : (i₀ : ℕ) = 0 := rfl
    rw [hi₀]; dsimp [b]
  rw [ha, hb] at hSub0
  have _ : Subsingleton (projectiveSpaceTwistingComplex.{w} k n a ⟶
      projectiveSpaceTwistingComplex.{w} k n b) :=
    @Equiv.subsingleton _ _
      (Linear.homCongr k (Iso.refl (projectiveSpaceTwistingComplex.{w} k n a))
        (((shiftFunctorZero _ ℤ).app (projectiveSpaceTwistingComplex.{w} k n b)).symm)).toEquiv
      hSub0
  let eHom : (projectiveSpaceTwistingComplex.{w} k n a ⟶
      projectiveSpaceTwistingComplex.{w} k n b) ≃ₗ[k]
      Cohomology (projectiveSpaceTwistingSheaf k n ((1 : ℕ) : ℤ)) 0 :=
    (Linear.homCongr k (Iso.refl _)
      (((shiftFunctorZero _ ℤ).app (projectiveSpaceTwistingComplex k n b)).symm)).trans
      ((projectiveSpaceTwistingHomShiftUnitLinearEquiv k n a b 0).trans
        ((structureComplexHomShiftNatLinearEquiv k
          (projectiveSpaceTwistingSheaf k n (b - a)) 0).trans
          (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso k
            (eqToIso (congrArg (projectiveSpaceTwistingSheaf k n) (by dsimp [a, b]; ring))) 0)))
  have h0 : Module.finrank k (projectiveSpaceTwistingComplex.{w} k n a ⟶
      projectiveSpaceTwistingComplex.{w} k n b) = 0 := Module.finrank_zero_of_subsingleton
  have hpos := eHom.finrank_eq.trans
    (TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 1
      (Pi.basisFun k (Fin (n + 2))))
  rw [h0, Fintype.card_fin, Nat.multichoose_one_right] at hpos
  omega

end BeilinsonProjectiveSpaceCollection

end PaperLib.AlgebraicGeometry

namespace PaperLib.YoungDiagram.BoxDiagram

open _root_.YoungDiagram _root_.YoungDiagram.BoxDiagram

/-- **Kapranov's Grassmannian-to-Beilinson index order isomorphism** (Kapranov 1988, *On the
derived categories of coherent sheaves on some homogeneous spaces*, Invent. Math. 92, 479–508):
for `r = 1` (`Gr(1, n + 2) = ℙ^{n+1}`), the poset `BoxDiagram 1 (n + 1)` of Young diagrams inside
the `1 × (n + 1)` rectangle ordered by diagram inclusion is canonically order-isomorphic to
Beilinson's index chain `Fin (n + 2)` via `λ ↦ λ.1.rowLen 0`. -/
@[expose] def kapranovProjectiveOrderIso (n : ℕ) :
    _root_.YoungDiagram.BoxDiagram 1 (n + 1) ≃o Fin (n + 2) where
  toFun lam := ⟨lam.1.rowLen 0, Nat.lt_succ_of_le (lam.rowLen_le 0)⟩
  invFun i := ⟨ofRowLensFin (fun _ : Fin 1 ↦ (i : ℕ)) antitone_const,
    fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _,
      by simpa using (rowLen_ofRowLensFin (fun _ : Fin 1 ↦ (i : ℕ)) antitone_const ⟨0, zero_lt_one⟩
        ).trans_le (Nat.le_of_lt_succ i.isLt)⟩⟩
  left_inv lam := by
    refine Subtype.ext (rowLen_injective (funext fun r ↦ ?_))
    rcases r with _ | r
    · exact rowLen_ofRowLensFin (fun _ : Fin 1 ↦ lam.1.rowLen 0) antitone_const ⟨0, zero_lt_one⟩
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.succ_pos r),
        rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.succ_pos r))]
  right_inv i := Fin.ext <|
    rowLen_ofRowLensFin (fun _ : Fin 1 ↦ (i : ℕ)) antitone_const ⟨0, zero_lt_one⟩
  map_rel_iff' {lam μ} := by
    change lam.1.rowLen 0 ≤ μ.1.rowLen 0 ↔ lam.1 ≤ μ.1
    refine ⟨fun h0 ↦ le_of_forall_rowLen_le fun r ↦ ?_, fun h ↦ rowLen_le_of_le h 0⟩
    rcases r with _ | r
    · exact h0
    · rw [rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.succ_pos r))]
      exact Nat.zero_le _

/-- Under `kapranovProjectiveOrderIso n`, the `i`-th diagram in `BoxDiagram 1 (n + 1)` has total
box count `(i : ℕ)`. -/
@[simp, grind =]
theorem card_kapranovProjectiveOrderIso_symm (n : ℕ) (i : Fin (n + 2)) :
    ((kapranovProjectiveOrderIso n).symm i).1.card = (i : ℕ) := by
  change (ofRowLensFin (fun _ : Fin 1 ↦ (i : ℕ)) antitone_const).card = (i : ℕ)
  rw [card_ofRowLensFin, Fin.sum_univ_one]

end PaperLib.YoungDiagram.BoxDiagram
