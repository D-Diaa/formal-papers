module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections

import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Mates
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Slice Adjoint Triples, Locally Cartesian Closed Categories, and Lattice Characterizations

Conjugate characterizations of pullback and pushforward composition isomorphisms, slice adjoint
triples `Over.map p ⊣ pullback p ⊣ pushforward p`, the equivalence between exponentiability of
morphisms into `X` and Cartesian closure (`MonoidalClosed`) of slice categories `Over X`,
conjugacy of slice product and exponential natural transformations, and order-theoretic
characterizations and witnesses on Heyting algebras and lattices.

## Main definitions

- `PaperLib.CategoryTheory.IsLocallyCartesianClosed`: locally Cartesian closed predicate on a
  category with chosen pullbacks.
- `PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceAdjointTriple`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceProd`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceExp`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceProdExpAdj`: slice adjoint triples, slice
  binary product and exponential endofunctors, and their adjunction.
- `PaperLib.CategoryTheory.ChosenPullbacksAlong.closedOver`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.monoidalClosedOver`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.exponentiableMorphismOfClosed`: explicit
  constructions between exponentiable morphisms and slice `Closed` / `MonoidalClosed` structures.
- `PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceProdMap`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceExpMap`: induced slice product and exponential
  natural transformations.
- `PaperLib.CategoryTheory.SemilatticeInf.chosenPullbacksAlong`,
  `PaperLib.CategoryTheory.SemilatticeInf.chosenPullbacks`,
  `PaperLib.CategoryTheory.HeytingAlgebra.exponentiableMorphism`,
  `PaperLib.CategoryTheory.DiamondLattice`: poset chosen pullbacks, Heyting pushforwards, and the
  five-element diamond lattice $M_3$.

## Main results

- `PaperLib.CategoryTheory.ChosenPullbacksAlong.pullbackId_eq_conjugateIsoEquiv`,
  `PaperLib.CategoryTheory.ChosenPullbacksAlong.pullbackComp_eq_conjugateIsoEquiv`,
  `PaperLib.CategoryTheory.ExponentiableMorphism.pushforwardId_eq_conjugateIsoEquiv`,
  `PaperLib.CategoryTheory.ExponentiableMorphism.pushforwardComp_eq_conjugateIsoEquiv`: pullback
  and pushforward identity and composition isomorphisms as `CategoryTheory.conjugateIsoEquiv`.
- `PaperLib.CategoryTheory.ChosenPullbacksAlong.isExponentiable_iff_nonempty_closed`,
  `PaperLib.CategoryTheory.isLocallyCartesianClosed_iff_forall_nonempty_monoidalClosed_over`, and
  `ChosenPullbacksAlong.forall_isExponentiable_over_iff_nonempty_monoidalClosed`: equivalence
  between exponentiability and slice `Closed` / `MonoidalClosed` structure.
- `PaperLib.CategoryTheory.ChosenPullbacksAlong.conjugateEquiv_sliceProdMap`: conjugacy of induced
  slice product and exponential natural transformations.
- `PaperLib.CategoryTheory.HeytingAlgebra.isLocallyCartesianClosed`,
  `PaperLib.CategoryTheory.Lattice.inf_sup_left_of_isLocallyCartesianClosed`,
  `PaperLib.CategoryTheory.isLocallyCartesianClosed_bool`,
  `PaperLib.CategoryTheory.not_isLocallyCartesianClosed_diamondLattice`: local Cartesian closure of
  Heyting algebras, lattice distributivity from local Cartesian closure, and nontrivial positive
  and negative witnesses.

## References

- R. A. G. Seely, *Locally cartesian closed categories and type theory*, Mathematical Proceedings
  of the Cambridge Philosophical Society **95** (1984), 33–48, DOI: `10.1017/s0305004100061284`.
- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides,
  Oxford University Press, 2002, DOI: `10.1093/oso/9780198515982.001.0001`.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Universitext, Springer-Verlag, New York, 1992.
- A. Carboni and G. Rosolini, *Locally cartesian closed exact completions*, Journal of Pure and
  Applied Algebra **154** (2000), 103–116, DOI: `10.1016/s0022-4049(99)00192-9`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.ChosenPullbacksAlong
  _root_.CategoryTheory.ExponentiableMorphism

section ConjugateCompositionIsos

variable {C : Type*} [Category* C]

/-- `ChosenPullbacksAlong.pullbackId X` coincides with the conjugate isomorphism of
`(Over.mapId X).symm` across `(mapPullbackAdj (𝟙 X), Adjunction.id)`. -/
theorem ChosenPullbacksAlong.pullbackId_eq_conjugateIsoEquiv (X : C)
    [ChosenPullbacksAlong (𝟙 X)] :
    pullbackId X =
      conjugateIsoEquiv (mapPullbackAdj (𝟙 X)) Adjunction.id (Over.mapId X).symm :=
  Adjunction.rightAdjointUniq_ofNatIsoLeft _ _ _

/-- `ChosenPullbacksAlong.pullbackComp f g` coincides with the conjugate isomorphism of
`(Over.mapComp f g).symm` across
`(mapPullbackAdj (f ≫ g), (mapPullbackAdj f).comp (mapPullbackAdj g))`. -/
theorem ChosenPullbacksAlong.pullbackComp_eq_conjugateIsoEquiv {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    [ChosenPullbacksAlong f] [ChosenPullbacksAlong g] [ChosenPullbacksAlong (f ≫ g)] :
    pullbackComp f g =
      conjugateIsoEquiv (mapPullbackAdj (f ≫ g)) ((mapPullbackAdj f).comp (mapPullbackAdj g))
        (Over.mapComp f g).symm :=
  Adjunction.rightAdjointUniq_ofNatIsoLeft _ _ _

/-- `ExponentiableMorphism.pushforwardId I` coincides with the conjugate isomorphism of
`(ChosenPullbacksAlong.pullbackId I).symm` across
`(pullbackPushforwardAdj (𝟙 I), Adjunction.id)`. -/
theorem ExponentiableMorphism.pushforwardId_eq_conjugateIsoEquiv (I : C)
    [ChosenPullbacksAlong (𝟙 I)] [ExponentiableMorphism (𝟙 I)] :
    pushforwardId I =
      conjugateIsoEquiv (pullbackPushforwardAdj (𝟙 I)) Adjunction.id (pullbackId I).symm :=
  Adjunction.rightAdjointUniq_ofNatIsoLeft _ _ _

/-- `ExponentiableMorphism.pushforwardComp f g` coincides with the conjugate isomorphism of
`(ChosenPullbacksAlong.pullbackComp f g).symm` across
`(pullbackPushforwardAdj (f ≫ g), (pullbackPushforwardAdj g).comp (pullbackPushforwardAdj f))`. -/
theorem ExponentiableMorphism.pushforwardComp_eq_conjugateIsoEquiv {I J K : C}
    (f : I ⟶ J) (g : J ⟶ K)
    [ChosenPullbacksAlong f] [ChosenPullbacksAlong g] [ChosenPullbacksAlong (f ≫ g)]
    [ExponentiableMorphism f] [ExponentiableMorphism g] [ExponentiableMorphism (f ≫ g)] :
    pushforwardComp f g =
      conjugateIsoEquiv (pullbackPushforwardAdj (f ≫ g))
        ((pullbackPushforwardAdj g).comp (pullbackPushforwardAdj f))
        (pullbackComp f g).symm :=
  Adjunction.rightAdjointUniq_ofNatIsoLeft _ _ _

end ConjugateCompositionIsos

/-- A category `C` with chosen pullbacks is locally Cartesian closed if every morphism `f : Y ⟶ X`
in `C` is exponentiable (`IsExponentiable f`, i.e., `ChosenPullbacksAlong.pullback f` admits a
right adjoint). -/
def IsLocallyCartesianClosed (C : Type*) [Category* C] [ChosenPullbacks C] : Prop :=
  ∀ ⦃Y X : C⦄ (f : Y ⟶ X), IsExponentiable f

/-- Definitional unfolding of `IsLocallyCartesianClosed`. -/
lemma isLocallyCartesianClosed_def {C : Type*} [Category* C] [ChosenPullbacks C] :
    IsLocallyCartesianClosed C = ∀ ⦃Y X : C⦄ (f : Y ⟶ X), IsExponentiable f := by rfl

/-- A category `C` with chosen pullbacks satisfies `IsLocallyCartesianClosed C` if and only if
every morphism in `C` satisfies `IsExponentiable`. -/
@[grind =]
theorem isLocallyCartesianClosed_iff {C : Type*} [Category* C] [ChosenPullbacks C] :
    IsLocallyCartesianClosed C ↔ ∀ ⦃Y X : C⦄ (f : Y ⟶ X), IsExponentiable f := by rfl

namespace ChosenPullbacksAlong

variable {C : Type*} [Category* C]

/-- Bundled adjoint triple `Over.map p ⊣ pullback p ⊣ pushforward p` associated to an
exponentiable morphism `p : A ⟶ X` with chosen pullbacks. -/
def sliceAdjointTriple {A X : C} (p : A ⟶ X)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    Adjunction.Triple (Over.map p) (pullback p) (pushforward p) where
  adj₁ := mapPullbackAdj p
  adj₂ := pullbackPushforwardAdj p

/-- Explicit constructor formula for `sliceAdjointTriple`. -/
lemma sliceAdjointTriple_def {A X : C} (p : A ⟶ X)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    sliceAdjointTriple p = ⟨mapPullbackAdj p, pullbackPushforwardAdj p⟩ := by rfl

/-- Left adjunction field `adj₁` of `sliceAdjointTriple p` is `mapPullbackAdj p`. -/
@[simp, grind =]
lemma sliceAdjointTriple_adj₁ {A X : C} (p : A ⟶ X)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    (sliceAdjointTriple p).adj₁ = mapPullbackAdj p := by rfl

/-- Right adjunction field `adj₂` of `sliceAdjointTriple p` is `pullbackPushforwardAdj p`. -/
@[simp, grind =]
lemma sliceAdjointTriple_adj₂ {A X : C} (p : A ⟶ X)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    (sliceAdjointTriple p).adj₂ = pullbackPushforwardAdj p := by rfl

/-- The slice binary product endofunctor `pullback p ⋙ Over.map p` on `Over X` associated to a
morphism `p : A ⟶ X` with chosen pullbacks. -/
abbrev sliceProd {A X : C} (p : A ⟶ X) [ChosenPullbacksAlong p] : Over X ⥤ Over X :=
  pullback p ⋙ Over.map p

/-- The slice exponential endofunctor `pullback p ⋙ pushforward p` on `Over X` associated to an
exponentiable morphism `p : A ⟶ X`. -/
abbrev sliceExp {A X : C} (p : A ⟶ X)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] : Over X ⥤ Over X :=
  pullback p ⋙ pushforward p

/-- The exponential adjunction `sliceProd p ⊣ sliceExp p` on `Over X` associated to an
exponentiable morphism `p : A ⟶ X`. -/
abbrev sliceProdExpAdj {A X : C} (p : A ⟶ X)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    sliceProd p ⊣ sliceExp p :=
  (pullbackPushforwardAdj p).comp (mapPullbackAdj p)

section SliceCartesianClosed

variable [ChosenPullbacks C]

attribute [local instance] cartesianMonoidalCategoryOver
  BraidedCategory.ofCartesianMonoidalCategory

/-- Componentwise isomorphism `(Y ⊗ A) ≅ (sliceProd A.hom).obj Y` in `Over X` equipped with
`ChosenPullbacksAlong.cartesianMonoidalCategoryOver`. -/
def tensorRightIsoSliceProdApp {X : C} (A Y : Over X) :
    (tensorRight A).obj Y ≅ (sliceProd A.hom).obj Y :=
  Over.isoMk
    (eqToIso (by
      cases Y; rename_i l r h; cases r
      rfl))
    (by
      cases Y; rename_i l r h; cases r
      dsimp [Over.mk]
      exact id_comp _)

/-- Explicit formula for `tensorRightIsoSliceProdApp`. -/
lemma tensorRightIsoSliceProdApp_def {X : C} (A Y : Over X) :
    tensorRightIsoSliceProdApp A Y =
      Over.isoMk
        (eqToIso (by cases Y; rename_i l r h; cases r; rfl))
        (by cases Y; rename_i l r h; cases r; dsimp [Over.mk]; exact id_comp _) := by rfl

/-- Underlying morphism of `(tensorRightIsoSliceProdApp A (Over.mk h)).hom` is the identity. -/
@[simp, grind =]
lemma tensorRightIsoSliceProdApp_hom_left {X : C} (A : Over X) {l : C} (h : l ⟶ X) :
    (tensorRightIsoSliceProdApp A (Over.mk h)).hom.left = 𝟙 _ := by rfl

/-- Underlying morphism of `(tensorRightIsoSliceProdApp A (Over.mk h)).inv` is the identity. -/
@[simp, grind =]
lemma tensorRightIsoSliceProdApp_inv_left {X : C} (A : Over X) {l : C} (h : l ⟶ X) :
    (tensorRightIsoSliceProdApp A (Over.mk h)).inv.left = 𝟙 _ := by rfl

/-- In `Over X` equipped with `ChosenPullbacksAlong.cartesianMonoidalCategoryOver`, right tensoring
`tensorRight A` is naturally isomorphic to `sliceProd A.hom`. -/
@[expose]
noncomputable def tensorRightIsoSliceProd {X : C} (A : Over X) :
    tensorRight A ≅ sliceProd A.hom :=
  NatIso.ofComponents (tensorRightIsoSliceProdApp A)
    (fun {Y Z} f ↦ by
      ext
      cases Y; rename_i lY rY hY; cases rY
      cases Z; rename_i lZ rZ hZ; cases rZ
      change (f ▷ A).left ≫
          (tensorRightIsoSliceProdApp A (Over.mk hZ)).hom.left =
        (tensorRightIsoSliceProdApp A (Over.mk hY)).hom.left ≫ ((pullback A.hom).map f).left
      rw [tensorRightIsoSliceProdApp_hom_left, tensorRightIsoSliceProdApp_hom_left]
      dsimp [Over.mk]
      rw [comp_id, id_comp]
      apply ChosenPullbacksAlong.hom_ext hZ A.hom
      · rw [Over.whiskerRight_left_fst]
        exact (congrArg CommaMorphism.left
          ((mapPullbackAdj A.hom).counit.naturality f)).symm
      · rw [Over.whiskerRight_left_snd]
        exact (Over.w ((pullback A.hom).map f)).symm)

/-- Forward component of `tensorRightIsoSliceProd A` at `Y : Over X`. -/
@[simp, grind =]
lemma tensorRightIsoSliceProd_hom_app {X : C} (A Y : Over X) :
    (tensorRightIsoSliceProd A).hom.app Y = (tensorRightIsoSliceProdApp A Y).hom := by rfl

/-- Inverse component of `tensorRightIsoSliceProd A` at `Y : Over X`. -/
@[simp, grind =]
lemma tensorRightIsoSliceProd_inv_app {X : C} (A Y : Over X) :
    (tensorRightIsoSliceProd A).inv.app Y = (tensorRightIsoSliceProdApp A Y).inv := by rfl

/-- Explicit `NatIso.ofComponents` characterization of `tensorRightIsoSliceProd`. -/
lemma tensorRightIsoSliceProd_def {X : C} (A : Over X) :
    tensorRightIsoSliceProd A =
      NatIso.ofComponents (tensorRightIsoSliceProdApp A)
        (fun f ↦ (tensorRightIsoSliceProd A).hom.naturality f) := by rfl

/-- Left tensoring `tensorLeft A` in `Over X` is naturally isomorphic to `sliceProd A.hom` via the
Cartesian symmetry braiding followed by `tensorRightIsoSliceProd A`. -/
noncomputable def tensorLeftIsoSliceProd {X : C} (A : Over X) :
    tensorLeft A ≅ sliceProd A.hom :=
  BraidedCategory.tensorLeftIsoTensorRight A ≪≫ tensorRightIsoSliceProd A

/-- Explicit composition formula for `tensorLeftIsoSliceProd`. -/
lemma tensorLeftIsoSliceProd_def {X : C} (A : Over X) :
    tensorLeftIsoSliceProd A =
      BraidedCategory.tensorLeftIsoTensorRight A ≪≫ tensorRightIsoSliceProd A := by rfl

/-- Forward component of `tensorLeftIsoSliceProd A` at `Y : Over X`. -/
@[simp, grind =]
lemma tensorLeftIsoSliceProd_hom_app {X : C} (A Y : Over X) :
    (tensorLeftIsoSliceProd A).hom.app Y =
      (β_ A Y).hom ≫ (tensorRightIsoSliceProdApp A Y).hom := by rfl

/-- Inverse component of `tensorLeftIsoSliceProd A` at `Y : Over X`. -/
@[simp, grind =]
lemma tensorLeftIsoSliceProd_inv_app {X : C} (A Y : Over X) :
    (tensorLeftIsoSliceProd A).inv.app Y =
      (tensorRightIsoSliceProdApp A Y).inv ≫ (β_ A Y).inv := by rfl

/-- An exponentiable object `A : Over X` (meaning `[ExponentiableMorphism A.hom]`) is `Closed` in
`Over X` equipped with `ChosenPullbacksAlong.cartesianMonoidalCategoryOver`, with internal hom
functor `sliceExp A.hom`. -/
@[expose, instance_reducible]
noncomputable def closedOver {X : C} (A : Over X) [ExponentiableMorphism A.hom] : Closed A where
  rightAdj := sliceExp A.hom
  adj := (sliceProdExpAdj A.hom).ofNatIsoLeft (tensorLeftIsoSliceProd A).symm

/-- Explicit constructor formula for `closedOver`. -/
lemma closedOver_def {X : C} (A : Over X) [ExponentiableMorphism A.hom] :
    closedOver A =
      ⟨sliceExp A.hom,
        (sliceProdExpAdj A.hom).ofNatIsoLeft (tensorLeftIsoSliceProd A).symm⟩ := by rfl

/-- The internal hom right adjoint of `closedOver A` is `sliceExp A.hom`. -/
@[simp, grind =]
lemma closedOver_rightAdj {X : C} (A : Over X) [ExponentiableMorphism A.hom] :
    (closedOver A).rightAdj = sliceExp A.hom := by rfl

/-- The tensor-hom adjunction of `closedOver A` is `sliceProdExpAdj A.hom` transported along
`(tensorLeftIsoSliceProd A).symm`. -/
@[simp, grind =]
lemma closedOver_adj {X : C} (A : Over X) [ExponentiableMorphism A.hom] :
    (closedOver A).adj =
      (sliceProdExpAdj A.hom).ofNatIsoLeft (tensorLeftIsoSliceProd A).symm := by rfl

/-- If every morphism into `X` is exponentiable, then the slice category `Over X` equipped with
`ChosenPullbacksAlong.cartesianMonoidalCategoryOver` is Cartesian closed (`MonoidalClosed`). -/
@[instance_reducible]
noncomputable def monoidalClosedOver (X : C) [∀ {A : C} (p : A ⟶ X), ExponentiableMorphism p] :
    MonoidalClosed (Over X) where
  closed A := closedOver A

/-- Explicit constructor formula for `monoidalClosedOver`. -/
lemma monoidalClosedOver_def (X : C) [∀ {A : C} (p : A ⟶ X), ExponentiableMorphism p] :
    monoidalClosedOver X = ⟨fun A ↦ closedOver A⟩ := by rfl

/-- The `Closed` structure assigned to `A : Over X` by `monoidalClosedOver X` is `closedOver A`. -/
@[simp, grind =]
lemma monoidalClosedOver_closed (X : C) [∀ {A : C} (p : A ⟶ X), ExponentiableMorphism p]
    (A : Over X) :
    (monoidalClosedOver X).closed A = closedOver A := by rfl

/-- Converse construction: if `Over.mk f` is `Closed` in `Over X` (equipped with
`ChosenPullbacksAlong.cartesianMonoidalCategoryOver`), then `f : Y ⟶ X` is an exponentiable
morphism whose pushforward functor sends `V : Over Y` to the sections object of `V` viewed in
`Over (Over.mk f)`. -/
@[instance_reducible]
noncomputable def exponentiableMorphismOfClosed {Y X : C} (f : Y ⟶ X) [Closed (Over.mk f)] :
    ExponentiableMorphism f :=
  have : Limits.HasPullbacksAlong (curryRightUnitorHom (Over.mk f)) := by infer_instance
  let instCP : ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f)) :=
    ofHasPullbacksAlong (curryRightUnitorHom (Over.mk f))
  { pushforward :=
      (Over.mk f).iteratedSliceBackward ⋙
        @CategoryTheory.Over.sections (Over X) _ _ (Over.mk f) _ instCP
    pullbackPushforwardAdj :=
      ((@CategoryTheory.Over.toOverSectionsAdj (Over X) _ _ (Over.mk f) _ instCP _).comp
        (Over.mk f).iteratedSliceEquiv.toAdjunction).ofNatIsoLeft
        (toOverIteratedSliceForwardIsoPullback f) }

/-- Explicit formula for the pushforward functor of `exponentiableMorphismOfClosed f` via the
iterated slice equivalence and `CategoryTheory.Over.sections`. -/
theorem exponentiableMorphismOfClosed_pushforward {Y X : C} (f : Y ⟶ X) [Closed (Over.mk f)] :
    (exponentiableMorphismOfClosed f).pushforward =
      have : Limits.HasPullbacksAlong (curryRightUnitorHom (Over.mk f)) := by infer_instance
      let instCP : ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f)) :=
        ofHasPullbacksAlong (curryRightUnitorHom (Over.mk f))
      (Over.mk f).iteratedSliceBackward ⋙
        @CategoryTheory.Over.sections (Over X) _ _ (Over.mk f) _ instCP := by rfl

/-- In a category with chosen pullbacks, a morphism `f : Y ⟶ X` is exponentiable if and only if
`Over.mk f` is a `Closed` object in `Over X` (equipped with
`ChosenPullbacksAlong.cartesianMonoidalCategoryOver`). -/
theorem isExponentiable_iff_nonempty_closed {Y X : C} (f : Y ⟶ X) :
    IsExponentiable f ↔ Nonempty (Closed (Over.mk f)) := by
  constructor
  · intro h
    have : (pullback f).IsLeftAdjoint := h
    exact ⟨@closedOver _ _ _ _ (Over.mk f)
      ⟨(pullback f).rightAdjoint, Adjunction.ofIsLeftAdjoint (pullback f)⟩⟩
  · rintro ⟨instClosed⟩
    exact @ExponentiableMorphism.isExponentiable _ _ _ _ _ f
      (@exponentiableMorphismOfClosed _ _ _ _ _ f instClosed)

/-- In a category with chosen pullbacks, every morphism with codomain `X` is exponentiable if and
only if the slice category `Over X` (equipped with
`ChosenPullbacksAlong.cartesianMonoidalCategoryOver`) is Cartesian closed (`MonoidalClosed`). -/
theorem forall_isExponentiable_over_iff_nonempty_monoidalClosed (X : C) :
    (∀ ⦃Y : C⦄ (f : Y ⟶ X), IsExponentiable f) ↔ Nonempty (MonoidalClosed (Over X)) := by
  constructor
  · intro h
    refine ⟨@monoidalClosedOver _ _ _ X fun {A} p ↦ ?_⟩
    have : (pullback p).IsLeftAdjoint := h p
    exact ⟨(pullback p).rightAdjoint, Adjunction.ofIsLeftAdjoint (pullback p)⟩
  · rintro ⟨instMC⟩ Y f
    exact (isExponentiable_iff_nonempty_closed f).mpr ⟨instMC.closed (Over.mk f)⟩

end SliceCartesianClosed

section SliceProductAndExponentialMaps

/-- Given `p : A ⟶ X` and `q : B ⟶ A`, the induced natural transformation
`sliceProd (q ≫ p) ⟶ sliceProd p` on `Over X` obtained by whiskering `(mapPullbackAdj q).counit`
between `pullbackComp q p` and `Over.mapComp q p`. -/
def sliceProdMap {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)] :
    sliceProd (q ≫ p) ⟶ sliceProd p :=
  Functor.whiskerRight (pullbackComp q p).hom (Over.map (q ≫ p)) ≫
    Functor.whiskerLeft (pullback p ⋙ pullback q) (Over.mapComp q p).hom ≫
    ((Functor.associator (pullback p) (pullback q) (Over.map q ⋙ Over.map p)).hom ≫
      Functor.whiskerLeft (pullback p)
        ((Functor.associator (pullback q) (Over.map q) (Over.map p)).inv ≫
          Functor.whiskerRight (mapPullbackAdj q).counit (Over.map p) ≫
          (Functor.leftUnitor (Over.map p)).hom))

/-- Given exponentiable `p : A ⟶ X`, `q : B ⟶ A`, and `q ≫ p : B ⟶ X`, the induced restriction
natural transformation `sliceExp p ⟶ sliceExp (q ≫ p)` on `Over X` obtained by whiskering
`(pullbackPushforwardAdj q).unit` between `(pullbackComp q p).inv` and
`(pushforwardComp q p).inv`. -/
def sliceExpMap {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)]
    [ExponentiableMorphism p] [ExponentiableMorphism q] [ExponentiableMorphism (q ≫ p)] :
    sliceExp p ⟶ sliceExp (q ≫ p) :=
  (Functor.whiskerLeft (pullback p)
      ((Functor.leftUnitor (pushforward p)).inv ≫
        Functor.whiskerRight (pullbackPushforwardAdj q).unit (pushforward p) ≫
        (Functor.associator (pullback q) (pushforward q) (pushforward p)).hom) ≫
    (Functor.associator (pullback p) (pullback q) (pushforward q ⋙ pushforward p)).inv) ≫
    Functor.whiskerRight (pullbackComp q p).inv (pushforward q ⋙ pushforward p) ≫
    Functor.whiskerLeft (pullback (q ≫ p)) (pushforwardComp q p).inv

/-- Explicit whiskered formula for `sliceProdMap`. -/
lemma sliceProdMap_def {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)] :
    sliceProdMap p q =
      Functor.whiskerRight (pullbackComp q p).hom (Over.map (q ≫ p)) ≫
        Functor.whiskerLeft (pullback p ⋙ pullback q) (Over.mapComp q p).hom ≫
        ((Functor.associator (pullback p) (pullback q) (Over.map q ⋙ Over.map p)).hom ≫
          Functor.whiskerLeft (pullback p)
            ((Functor.associator (pullback q) (Over.map q) (Over.map p)).inv ≫
              Functor.whiskerRight (mapPullbackAdj q).counit (Over.map p) ≫
              (Functor.leftUnitor (Over.map p)).hom)) := by rfl

/-- Explicit whiskered formula for `sliceExpMap`. -/
lemma sliceExpMap_def {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)]
    [ExponentiableMorphism p] [ExponentiableMorphism q] [ExponentiableMorphism (q ≫ p)] :
    sliceExpMap p q =
      (Functor.whiskerLeft (pullback p)
          ((Functor.leftUnitor (pushforward p)).inv ≫
            Functor.whiskerRight (pullbackPushforwardAdj q).unit (pushforward p) ≫
            (Functor.associator (pullback q) (pushforward q) (pushforward p)).hom) ≫
        (Functor.associator (pullback p) (pullback q) (pushforward q ⋙ pushforward p)).inv) ≫
        Functor.whiskerRight (pullbackComp q p).inv (pushforward q ⋙ pushforward p) ≫
        Functor.whiskerLeft (pullback (q ≫ p)) (pushforwardComp q p).inv := by rfl

/-- Componentwise evaluation of `sliceExpMap p q` at `Y : Over X`. -/
@[simp, grind =]
lemma sliceExpMap_app {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)]
    [ExponentiableMorphism p] [ExponentiableMorphism q] [ExponentiableMorphism (q ≫ p)]
    (Y : Over X) :
    (sliceExpMap p q).app Y =
      (pushforward p).map ((pullbackPushforwardAdj q).unit.app ((pullback p).obj Y)) ≫
        (pushforward p).map ((pushforward q).map ((pullbackComp q p).inv.app Y)) ≫
        (pushforwardComp q p).inv.app ((pullback (q ≫ p)).obj Y) := by
  simp [sliceExpMap]

/-- Componentwise evaluation of `sliceProdMap p q` at `Y : Over X`. -/
@[simp, grind =]
lemma sliceProdMap_app {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)]
    (Y : Over X) :
    (sliceProdMap p q).app Y =
      (Over.map (q ≫ p)).map ((pullbackComp q p).hom.app Y) ≫
        (Over.mapComp q p).hom.app ((pullback q).obj ((pullback p).obj Y)) ≫
        (Over.map p).map ((mapPullbackAdj q).counit.app ((pullback p).obj Y)) := by
  simp [sliceProdMap]

/-- Under the exponential adjunctions `sliceProdExpAdj p` and `sliceProdExpAdj (q ≫ p)`, the slice
product transformation `sliceProdMap p q` and the slice exponential transformation
`sliceExpMap p q` are conjugates. -/
@[simp, grind =]
theorem conjugateEquiv_sliceProdMap {B A X : C} (p : A ⟶ X) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q] [ChosenPullbacksAlong (q ≫ p)]
    [ExponentiableMorphism p] [ExponentiableMorphism q] [ExponentiableMorphism (q ≫ p)] :
    conjugateEquiv (sliceProdExpAdj p) (sliceProdExpAdj (q ≫ p)) (sliceProdMap p q) =
      sliceExpMap p q := by
  let adj₀ := (pullbackPushforwardAdj (q ≫ p)).comp (mapPullbackAdj (q ≫ p))
  let adj₁ := ((pullbackPushforwardAdj p).comp (pullbackPushforwardAdj q)).comp
    (mapPullbackAdj (q ≫ p))
  let adj₂ := ((pullbackPushforwardAdj p).comp (pullbackPushforwardAdj q)).comp
    ((mapPullbackAdj q).comp (mapPullbackAdj p))
  let adj₃ := (pullbackPushforwardAdj p).comp (mapPullbackAdj p)
  have h₁ : conjugateEquiv adj₁ adj₀
      (Functor.whiskerRight (pullbackComp q p).hom (Over.map (q ≫ p))) =
      Functor.whiskerLeft (pullback (q ≫ p)) (pushforwardComp q p).inv := by
    rw [conjugateEquiv_whiskerRight, ExponentiableMorphism.pushforwardComp_eq_conjugateIsoEquiv]
    rfl
  have h₂ : conjugateEquiv adj₂ adj₁
      (Functor.whiskerLeft (pullback p ⋙ pullback q) (Over.mapComp q p).hom) =
      Functor.whiskerRight (pullbackComp q p).inv (pushforward q ⋙ pushforward p) := by
    rw [conjugateEquiv_whiskerLeft, pullbackComp_eq_conjugateIsoEquiv]
    rfl
  have h₃ : conjugateEquiv adj₃ adj₂
      ((Functor.associator (pullback p) (pullback q) (Over.map q ⋙ Over.map p)).hom ≫
        Functor.whiskerLeft (pullback p)
          ((Functor.associator (pullback q) (Over.map q) (Over.map p)).inv ≫
            Functor.whiskerRight (mapPullbackAdj q).counit (Over.map p) ≫
            (Functor.leftUnitor (Over.map p)).hom)) =
      Functor.whiskerLeft (pullback p)
        ((Functor.leftUnitor (pushforward p)).inv ≫
          Functor.whiskerRight (pullbackPushforwardAdj q).unit (pushforward p) ≫
          (Functor.associator (pullback q) (pushforward q) (pushforward p)).hom) ≫
      (Functor.associator (pullback p) (pullback q) (pushforward q ⋙ pushforward p)).inv := by
    refine NatTrans.ext (funext fun Y ↦ ?_)
    rw [conjugateEquiv_apply_app]
    dsimp [adj₂, adj₃]
    rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Adjunction.comp_unit_app,
      Adjunction.comp_counit_app]
    simp only [Functor.comp_obj, Functor.comp_map, id_comp, comp_id, Functor.map_comp, assoc]
    let W := (pushforward p).obj ((pullback p).obj Y)
    have step1 : (mapPullbackAdj p).unit.app
          ((Over.map q).obj ((pullback q).obj ((pullback p).obj W))) ≫
        (pullback p).map ((Over.map p).map ((mapPullbackAdj q).counit.app ((pullback p).obj W)) ≫
          ((Over.map p).map ((pullbackPushforwardAdj p).counit.app ((pullback p).obj Y)) ≫
            (mapPullbackAdj p).counit.app Y)) =
        ((mapPullbackAdj q).counit.app ((pullback p).obj W) ≫
          (pullbackPushforwardAdj p).counit.app ((pullback p).obj Y)) := by
      rw [← assoc ((Over.map p).map _), ← (Over.map p).map_comp, (pullback p).map_comp,
        ← assoc]
      have hun := ((mapPullbackAdj p).unit_naturality
        ((mapPullbackAdj q).counit.app ((pullback p).obj W) ≫
          (pullbackPushforwardAdj p).counit.app ((pullback p).obj Y))).symm
      dsimp at hun
      rw [← hun, assoc, (mapPullbackAdj p).right_triangle_components]
      exact comp_id _
    have step2 : (mapPullbackAdj q).unit.app ((pullback q).obj ((pullback p).obj W)) ≫
        (pullback q).map ((mapPullbackAdj q).counit.app ((pullback p).obj W) ≫
          (pullbackPushforwardAdj p).counit.app ((pullback p).obj Y)) =
        (pullback q).map ((pullbackPushforwardAdj p).counit.app ((pullback p).obj Y)) := by
      rw [(pullback q).map_comp, ← assoc, (mapPullbackAdj q).right_triangle_components]
      exact id_comp _
    have step3 : (pullbackPushforwardAdj q).unit.app ((pullback p).obj W) ≫
        (pushforward q).map ((pullback q).map
          ((pullbackPushforwardAdj p).counit.app ((pullback p).obj Y))) =
        (pullbackPushforwardAdj p).counit.app ((pullback p).obj Y) ≫
          (pullbackPushforwardAdj q).unit.app ((pullback p).obj Y) :=
      (pullbackPushforwardAdj q).unit_naturality
        ((pullbackPushforwardAdj p).counit.app ((pullback p).obj Y))
    simp only [← (pushforward p).map_comp, ← (pushforward q).map_comp,
      ← (pullback q).map_comp, ← (pullback p).map_comp]
    change (pullbackPushforwardAdj p).unit.app W ≫
        (pushforward p).map ((pullbackPushforwardAdj q).unit.app ((pullback p).obj W) ≫
          (pushforward q).map ((mapPullbackAdj q).unit.app ((pullback q).obj ((pullback p).obj W)) ≫
            (pullback q).map ((mapPullbackAdj p).unit.app
              ((Over.map q).obj ((pullback q).obj ((pullback p).obj W))) ≫
              (pullback p).map ((Over.map p).map
                ((mapPullbackAdj q).counit.app ((pullback p).obj W)) ≫
                ((Over.map p).map ((pullbackPushforwardAdj p).counit.app ((pullback p).obj Y)) ≫
                  (mapPullbackAdj p).counit.app Y))))) =
        (pushforward p).map ((pullbackPushforwardAdj q).unit.app ((pullback p).obj Y))
    rw [step1, step2, step3, (pushforward p).map_comp, ← assoc,
      (pullbackPushforwardAdj p).right_triangle_components]
    exact id_comp _
  change conjugateEquiv adj₃ adj₀ (sliceProdMap p q) = sliceExpMap p q
  rw [sliceProdMap_def, ← conjugateEquiv_comp adj₃ adj₁ adj₀,
    ← conjugateEquiv_comp adj₃ adj₂ adj₁, h₁, h₂, h₃]
  simp only [sliceExpMap_def, assoc]

end SliceProductAndExponentialMaps

end ChosenPullbacksAlong

section LocallyCartesianClosedOver

variable {C : Type*} [Category* C] [ChosenPullbacks C]

attribute [local instance] ChosenPullbacksAlong.cartesianMonoidalCategoryOver

/-- Fundamental characterization of locally Cartesian closed categories: a category `C` with chosen
pullbacks is locally Cartesian closed if and only if every slice category `Over X` (equipped with
`ChosenPullbacksAlong.cartesianMonoidalCategoryOver`) is Cartesian closed (`MonoidalClosed`). -/
theorem isLocallyCartesianClosed_iff_forall_nonempty_monoidalClosed_over :
    IsLocallyCartesianClosed C ↔ ∀ X : C, Nonempty (MonoidalClosed (Over X)) := by
  simp only [isLocallyCartesianClosed_iff,
    ← ChosenPullbacksAlong.forall_isExponentiable_over_iff_nonempty_monoidalClosed]
  exact ⟨fun h X Y f ↦ h f, fun h Y X f ↦ h X f⟩

end LocallyCartesianClosedOver

section OrderLocallyCartesianClosed

/-- In a meet-semilattice `L` viewed as a thin category, every morphism `f : b ⟶ x` (`b ≤ x`) has
chosen pullbacks given on `U : Over x` by binary meet `U.left ⊓ b` over `b`. -/
@[instance_reducible]
def SemilatticeInf.chosenPullbacksAlong {L : Type*} [SemilatticeInf L] {b x : L} (f : b ⟶ x) :
    ChosenPullbacksAlong f where
  pullback :=
    { obj := fun U ↦ Over.mk (homOfLE (inf_le_right : U.left ⊓ b ≤ b))
      map := fun g ↦
        Over.homMk (homOfLE (inf_le_inf_right b (leOfHom g.left))) (Subsingleton.elim _ _)
      map_id := fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _)
      map_comp := fun _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }
  mapPullbackAdj :=
    { unit :=
        { app := fun T ↦
            Over.homMk (homOfLE (le_inf le_rfl (leOfHom T.hom))) (Subsingleton.elim _ _)
          naturality := fun _ _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }
      counit :=
        { app := fun U ↦ Over.homMk (homOfLE (inf_le_left : U.left ⊓ b ≤ U.left))
            (Subsingleton.elim _ _)
          naturality := fun _ _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }
      left_triangle_components := fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _)
      right_triangle_components := fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }

/-- Underlying element of the meet-semilattice pullback `(chosenPullbacksAlong f).pullback.obj U` is
`U.left ⊓ b`. -/
@[simp, grind =]
lemma SemilatticeInf.chosenPullbacksAlong_pullback_obj_left
    {L : Type*} [SemilatticeInf L] {b x : L} (f : b ⟶ x) (U : Over x) :
    ((SemilatticeInf.chosenPullbacksAlong f).pullback.obj U).left = U.left ⊓ b := by rfl

/-- Canonical `ChosenPullbacks L` structure on any meet-semilattice `L` viewed as a category,
given by `SemilatticeInf.chosenPullbacksAlong` along each inequality morphism. -/
@[instance_reducible]
def SemilatticeInf.chosenPullbacks (L : Type*) [SemilatticeInf L] : ChosenPullbacks L :=
  fun f ↦ SemilatticeInf.chosenPullbacksAlong f

/-- Definitional unfolding of `SemilatticeInf.chosenPullbacks`. -/
lemma SemilatticeInf.chosenPullbacks_def (L : Type*) [SemilatticeInf L] :
    @SemilatticeInf.chosenPullbacks L _ =
      fun {_ _} f ↦ SemilatticeInf.chosenPullbacksAlong f := by rfl

/-- Evaluating `SemilatticeInf.chosenPullbacks L` on a morphism `f : b ⟶ x` yields
`SemilatticeInf.chosenPullbacksAlong f`. -/
@[simp, grind =]
lemma SemilatticeInf.chosenPullbacks_apply {L : Type*} [SemilatticeInf L] {b x : L} (f : b ⟶ x) :
    SemilatticeInf.chosenPullbacks L f = SemilatticeInf.chosenPullbacksAlong f := by rfl

/-- In a Heyting algebra `H` viewed as a category with `SemilatticeInf.chosenPullbacksAlong`,
every morphism `f : b ⟶ x` (`b ≤ x`) is exponentiable, with dependent pushforward sending
`V : Over b` to `(b ⇨ V.left) ⊓ x` over `x`. -/
@[instance_reducible]
def HeytingAlgebra.exponentiableMorphism {H : Type*} [HeytingAlgebra H] {b x : H} (f : b ⟶ x) :
    @ExponentiableMorphism H _ _ _ f (SemilatticeInf.chosenPullbacksAlong f) :=
  @ExponentiableMorphism.mk H _ b x f (SemilatticeInf.chosenPullbacksAlong f)
    { obj := fun V ↦ Over.mk (homOfLE (inf_le_right : (b ⇨ V.left) ⊓ x ≤ x))
      map := fun g ↦ Over.homMk
        (homOfLE (inf_le_inf_right x
          (le_himp_iff.mpr ((le_himp_iff.mp le_rfl).trans (leOfHom g.left)))))
        (Subsingleton.elim _ _)
      map_id := fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _)
      map_comp := fun _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }
    { unit :=
        { app := fun U ↦ Over.homMk
            (homOfLE (le_inf (le_himp_iff.mpr le_rfl) (leOfHom U.hom)))
            (Subsingleton.elim _ _)
          naturality := fun _ _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }
      counit :=
        { app := fun V ↦ Over.homMk
            (homOfLE ((inf_le_inf_right b inf_le_left).trans
              (le_himp_iff.mp (le_rfl : b ⇨ V.left ≤ b ⇨ V.left))))
            (Subsingleton.elim _ _)
          naturality := fun _ _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }
      left_triangle_components := fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _)
      right_triangle_components := fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _) }

/-- Underlying element of the Heyting-algebra pushforward
`(exponentiableMorphism f).pushforward.obj V` is `(b ⇨ V.left) ⊓ x`. -/
@[simp, grind =]
lemma HeytingAlgebra.exponentiableMorphism_pushforward_obj_left
    {H : Type*} [HeytingAlgebra H] {b x : H} (f : b ⟶ x) (V : Over b) :
    ((HeytingAlgebra.exponentiableMorphism f).pushforward.obj V).left = (b ⇨ V.left) ⊓ x := by rfl

/-- Every Heyting algebra `H`, viewed as a thin category with `SemilatticeInf.chosenPullbacks H`,
is locally Cartesian closed. -/
theorem HeytingAlgebra.isLocallyCartesianClosed (H : Type*) [HeytingAlgebra H] :
    @IsLocallyCartesianClosed H _ (SemilatticeInf.chosenPullbacks H) := by
  intro _ _ f
  exact @ExponentiableMorphism.isExponentiable H _ (SemilatticeInf.chosenPullbacks H) _ _ f
    (HeytingAlgebra.exponentiableMorphism f)

/-- Positive nontrivial witness: the two-element Boolean algebra `Bool` (`[Nontrivial Bool]`) is
locally Cartesian closed as a poset category. -/
theorem isLocallyCartesianClosed_bool :
    @IsLocallyCartesianClosed Bool _ (SemilatticeInf.chosenPullbacks Bool) :=
  @HeytingAlgebra.isLocallyCartesianClosed Bool
    (LinearOrder.toBiheytingAlgebra Bool).toHeytingAlgebra

/-- Any lattice `L` whose thin poset category is locally Cartesian closed (with respect to any
choice of pullbacks `ChosenPullbacks L`) satisfies the distributive law
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem Lattice.inf_sup_left_of_isLocallyCartesianClosed
    {L : Type*} [Lattice L] [ChosenPullbacks L] (h : IsLocallyCartesianClosed L) (a b c : L) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right))
  let x : L := a ⊔ (b ⊔ c)
  let p : a ⟶ x := homOfLE le_sup_left
  let w : L := (a ⊓ b) ⊔ (a ⊓ c)
  let W : Over a := Over.mk (homOfLE (sup_le inf_le_left inf_le_left : w ≤ a))
  have : (ChosenPullbacksAlong.pullback p).IsLeftAdjoint := h p
  let R := (ChosenPullbacksAlong.pullback p).rightAdjoint
  let adj : ChosenPullbacksAlong.pullback p ⊣ R :=
    Adjunction.ofIsLeftAdjoint (ChosenPullbacksAlong.pullback p)
  have hpull : ∀ (u : L) (hu : u ≤ x),
      ((ChosenPullbacksAlong.pullback p).obj (Over.mk (homOfLE hu))).left = u ⊓ a := by
    intro u hu
    refine le_antisymm
      (le_inf (leOfHom (ChosenPullbacksAlong.fst (homOfLE hu) p))
        (leOfHom (ChosenPullbacksAlong.snd (homOfLE hu) p)))
      (leOfHom (ChosenPullbacksAlong.lift
        (homOfLE (inf_le_left : u ⊓ a ≤ u))
        (homOfLE (inf_le_right : u ⊓ a ≤ a))
        (Subsingleton.elim _ _)))
  have hequiv : ∀ (u : L), u ≤ x → (u ⊓ a ≤ w ↔ u ≤ (R.obj W).left) := by
    intro u hu
    let U : Over x := Over.mk (homOfLE hu)
    have hL : Nonempty ((ChosenPullbacksAlong.pullback p).obj U ⟶ W) ↔ u ⊓ a ≤ w := by
      rw [← hpull u hu]
      exact ⟨fun ⟨φ⟩ ↦ leOfHom φ.left,
        fun hle ↦ ⟨Over.homMk (homOfLE hle) (Subsingleton.elim _ _)⟩⟩
    have hR : Nonempty (U ⟶ R.obj W) ↔ u ≤ (R.obj W).left :=
      ⟨fun ⟨ψ⟩ ↦ leOfHom ψ.left,
        fun hle ↦ ⟨Over.homMk (homOfLE hle) (Subsingleton.elim _ _)⟩⟩
    exact hL.symm.trans ((Equiv.nonempty_congr (adj.homEquiv U W)).trans hR)
  have hb : b ≤ (R.obj W).left :=
    (hequiv b (le_sup_of_le_right le_sup_left)).mp (inf_comm b a ▸ le_sup_left)
  have hc : c ≤ (R.obj W).left :=
    (hequiv c (le_sup_of_le_right le_sup_right)).mp (inf_comm c a ▸ le_sup_right)
  have hbc : (b ⊔ c) ⊓ a ≤ w :=
    (hequiv (b ⊔ c) le_sup_right).mpr (sup_le hb hc)
  exact inf_comm a (b ⊔ c) ▸ hbc

/-- The five-element modular non-distributive diamond lattice $M_3$, consisting of a bottom element
`bot`, three pairwise incomparable atoms `a`, `b`, `c`, and a top element `top`. -/
inductive DiamondLattice : Type
  /-- Least element of the diamond lattice $M_3$. -/
  | bot
  /-- First atom of the diamond lattice $M_3$. -/
  | a
  /-- Second atom of the diamond lattice $M_3$. -/
  | b
  /-- Third atom of the diamond lattice $M_3$. -/
  | c
  /-- Greatest element of the diamond lattice $M_3$. -/
  | top
  deriving DecidableEq

namespace DiamondLattice

/-- `DiamondLattice` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial DiamondLattice where
  exists_pair_ne := ⟨.bot, .top, by decide⟩

/-- Binary join (`⊔`) on the five-element diamond lattice $M_3$. -/
instance instMax : Max DiamondLattice where
  max x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top

/-- Binary meet (`⊓`) on the five-element diamond lattice $M_3$. -/
instance instMin : Min DiamondLattice where
  min x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot

/-- Lattice structure on the five-element diamond lattice $M_3$, where `bot` is least, `top` is
greatest, and any two distinct atoms among `a`, `b`, `c` have meet `bot` and join `top`. -/
instance instLattice : Lattice DiamondLattice :=
  Lattice.mk'
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

end DiamondLattice

/-- Negative nontrivial witness: the five-element diamond lattice `DiamondLattice` ($M_3$) has all
chosen pullbacks (`SemilatticeInf.chosenPullbacks DiamondLattice`) and finite joins, yet is not
locally Cartesian closed because `a ⊓ (b ⊔ c) = a ≠ bot = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem not_isLocallyCartesianClosed_diamondLattice :
    ¬ @IsLocallyCartesianClosed DiamondLattice _
      (SemilatticeInf.chosenPullbacks DiamondLattice) := by
  intro h
  have hdist := @Lattice.inf_sup_left_of_isLocallyCartesianClosed DiamondLattice _
    (SemilatticeInf.chosenPullbacks DiamondLattice) h .a .b .c
  cases hdist

end OrderLocallyCartesianClosed

end PaperLib.CategoryTheory
