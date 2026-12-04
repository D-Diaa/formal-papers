module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism

import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Mates

/-!
# Left and Right Beck–Chevalley Transformations and Pullback Criteria

For a commutative square `sq : CommSq q s p x` in a category `C`, we construct the postcomposition
2-square on slice categories, its vertical mate `CommSq.leftBeckChevalley sq`, the conjugate
pullback-commutation isomorphism `CommSq.pullbackCommIso sq`, the right (pushforward)
Beck–Chevalley 2-square `CommSq.rightBeckChevalley sq` for exponentiable vertical morphisms, and
the conjugate pushforward-commutation isomorphism `CommSq.pushforwardCommIso sq`. We establish
rectangle pasting coherence, prove that both the left and right Beck–Chevalley transformations are
natural isomorphisms if and only if `sq` is a pullback square, derive pushforward–counit
interchange identities and section–retraction formulas, and provide positive and nontrivial
negative invertibility witnesses on `ULift Bool`.

## Main definitions

- `PaperLib.CategoryTheory.CommSq.overMapIso`, `PaperLib.CategoryTheory.CommSq.overMapTwoSquare`,
  `PaperLib.CategoryTheory.CommSq.leftBeckChevalley`,
  `PaperLib.CategoryTheory.CommSq.pullbackCommIso`,
  `PaperLib.CategoryTheory.CommSq.pullbackCommTwoSquare`,
  `PaperLib.CategoryTheory.CommSq.rightBeckChevalley`,
  `PaperLib.CategoryTheory.CommSq.pushforwardCommIso`: Beck–Chevalley 2-squares and commutation
  isomorphisms.
- `PaperLib.CategoryTheory.IsPullback.leftBeckChevalleyNatIso`,
  `PaperLib.CategoryTheory.IsPullback.rightBeckChevalleyNatIso`: left and right Beck–Chevalley
  natural isomorphisms on a pullback square.
- `PaperLib.CategoryTheory.IsPullback.leftBeckChevalleySection`,
  `PaperLib.CategoryTheory.IsPullback.rightBeckChevalleyRetraction`: Beck–Chevalley section and
  retraction induced by a pullback section.

## Main results

- `PaperLib.CategoryTheory.ChosenPullbacksAlong.isPullback_obj`: chosen pullback square for
  `U : Over X`.
- `PaperLib.CategoryTheory.CommSq.pullbackCommTwoSquare_eq_hom`,
  `PaperLib.CategoryTheory.CommSq.conjugateEquiv_leftBeckChevalley`: unconditional invertibility of
  `pullbackCommTwoSquare` and conjugacy of left and right Beck–Chevalley transformations.
- `PaperLib.CategoryTheory.CommSq.leftBeckChevalley_vComp`,
  `PaperLib.CategoryTheory.CommSq.pullbackCommTwoSquare_hComp`,
  `PaperLib.CategoryTheory.CommSq.rightBeckChevalley_hComp`: rectangle pasting coherence.
- `PaperLib.CategoryTheory.CommSq.isIso_leftBeckChevalley_iff`,
  `PaperLib.CategoryTheory.CommSq.isIso_rightBeckChevalley_iff`: sharp pullback criteria for left
  and right Beck–Chevalley invertibility.
- `PaperLib.CategoryTheory.CommSq.map_pushforwardCommIso_hom_comp_counit_app`,
`PaperLib.CategoryTheory.CommSq.map_pushforwardCommIso_inv_comp_rightBeckChevalley_comp_counit_app`,
  and
`PaperLib.CategoryTheory.IsPullback.rightBeckChevalleyNatIso_inv_comp_pushforwardCommIso_counit_app`
  (pushforward–counit interchange and counit factorizations).
- `PaperLib.CategoryTheory.IsPullback.leftBeckChevalleySection_comp`,
  `PaperLib.CategoryTheory.IsPullback.rightBeckChevalley_comp_retraction`: section and retraction
  identities induced by a pullback section.
- `PaperLib.CategoryTheory.not_isIso_leftBeckChevalley_of_eq_comp`,
  `PaperLib.CategoryTheory.not_isIso_rightBeckChevalley_of_eq_comp`,
  `PaperLib.CategoryTheory.isIso_leftBeckChevalley_id_uliftBool`,
  `PaperLib.CategoryTheory.isIso_rightBeckChevalley_id_uliftBool`,
  `PaperLib.CategoryTheory.exists_uliftBool_commSq_not_isIso_leftBeckChevalley`,
  `PaperLib.CategoryTheory.exists_uliftBool_commSq_not_isIso_rightBeckChevalley`: positive and
  nontrivial negative Beck–Chevalley invertibility witnesses.

## References

- R. A. G. Seely, *Locally cartesian closed categories and type theory*, Mathematical Proceedings
  of the Cambridge Philosophical Society **95** (1984), 33–48,
  DOI: `10.1017/s0305004100061284`.
- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides,
  Oxford University Press, 2002, DOI: `10.1093/oso/9780198515982.001.0001`.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Universitext, Springer-Verlag, New York, 1992.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.TwoSquare
  _root_.CategoryTheory.ChosenPullbacksAlong _root_.CategoryTheory.ExponentiableMorphism

/-- For any morphism `g : Y ⟶ X` with chosen pullbacks and any `U : Over X`, the counit component
`((mapPullbackAdj g).counit.app U).left` and `((pullback g).obj U).hom` form a pullback square over
`U.hom` and `g`. -/
theorem ChosenPullbacksAlong.isPullback_obj {C : Type*} [Category* C] {Y X : C} (g : Y ⟶ X)
    [ChosenPullbacksAlong g] (U : Over X) :
    IsPullback (((mapPullbackAdj g).counit.app U).left)
      (((_root_.CategoryTheory.ChosenPullbacksAlong.pullback g).obj U).hom) U.hom g :=
  _root_.CategoryTheory.ChosenPullbacksAlong.isPullback U.hom g

section CommSqMates

variable {C : Type*} [Category* C] {B A Y X : C}
  {q : B ⟶ A} {s : B ⟶ Y} {p : A ⟶ X} {x : Y ⟶ X}

/-- Canonical natural isomorphism `Over.map q ⋙ Over.map p ≅ Over.map s ⋙ Over.map x` induced by a
commutative square `sq : CommSq q s p x`. -/
def CommSq.overMapIso (sq : CommSq q s p x) :
    Over.map q ⋙ Over.map p ≅ Over.map s ⋙ Over.map x :=
  (Over.mapComp q p).symm ≪≫ Over.mapCongr (q ≫ p) (s ≫ x) sq.w ≪≫ Over.mapComp s x

/-- Explicit formula for `CommSq.overMapIso` in terms of `Over.mapComp` and `Over.mapCongr`. -/
lemma CommSq.overMapIso_def (sq : CommSq q s p x) :
    CommSq.overMapIso sq =
      (Over.mapComp q p).symm ≪≫ Over.mapCongr (q ≫ p) (s ≫ x) sq.w ≪≫ Over.mapComp s x := by
  rfl

/-- Underlying morphism of `(CommSq.overMapIso sq).hom` at any `U : Over B` is `𝟙 U.left`. -/
@[simp, grind =]
lemma CommSq.overMapIso_hom_app_left (sq : CommSq q s p x) (U : Over B) :
    ((CommSq.overMapIso sq).hom.app U).left = 𝟙 U.left := by
  simp [CommSq.overMapIso]

/-- Underlying morphism of `(CommSq.overMapIso sq).inv` at any `U : Over B` is `𝟙 U.left`. -/
@[simp, grind =]
lemma CommSq.overMapIso_inv_app_left (sq : CommSq q s p x) (U : Over B) :
    ((CommSq.overMapIso sq).inv.app U).left = 𝟙 U.left := by
  simp [CommSq.overMapIso]

/-- Postcomposition `TwoSquare` packaging `(CommSq.overMapIso sq).hom` for
`sq : CommSq q s p x`. -/
def CommSq.overMapTwoSquare (sq : CommSq q s p x) :
    TwoSquare (Over.map q) (Over.map s) (Over.map p) (Over.map x) :=
  TwoSquare.mk (Over.map q) (Over.map s) (Over.map p) (Over.map x) (CommSq.overMapIso sq).hom

/-- Explicit formula for `CommSq.overMapTwoSquare` as `TwoSquare.mk` of
`(CommSq.overMapIso sq).hom`. -/
lemma CommSq.overMapTwoSquare_def (sq : CommSq q s p x) :
    CommSq.overMapTwoSquare sq =
      TwoSquare.mk (Over.map q) (Over.map s) (Over.map p) (Over.map x)
        (CommSq.overMapIso sq).hom := by
  rfl

/-- The left Beck–Chevalley 2-square `pullback s ⋙ Over.map q ⟶ Over.map x ⋙ pullback p` of
`sq : CommSq q s p x`, obtained as the vertical mate of `CommSq.overMapTwoSquare sq` across
`mapPullbackAdj s` and `mapPullbackAdj p`. -/
def CommSq.leftBeckChevalley [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    (sq : CommSq q s p x) :
    TwoSquare (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s) (Over.map x)
      (Over.map q) (_root_.CategoryTheory.ChosenPullbacksAlong.pullback p) :=
  mateEquiv (mapPullbackAdj s) (mapPullbackAdj p) (CommSq.overMapTwoSquare sq)

/-- Explicit formula for `CommSq.leftBeckChevalley` as a vertical mate across `mapPullbackAdj s`
and `mapPullbackAdj p`. -/
lemma CommSq.leftBeckChevalley_def [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    (sq : CommSq q s p x) :
    CommSq.leftBeckChevalley sq =
      mateEquiv (mapPullbackAdj s) (mapPullbackAdj p) (CommSq.overMapTwoSquare sq) := by
  rfl

/-- Compatibility of `CommSq.leftBeckChevalley sq` with the pullback counits of `p` and `s` on
underlying objects. -/
@[reassoc (attr := simp), grind =]
lemma CommSq.leftBeckChevalley_app_left_counit_left
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (sq : CommSq q s p x) (U : Over Y) :
    dsimp% ((CommSq.leftBeckChevalley sq).app U).left ≫
        ((mapPullbackAdj p).counit.app ((Over.map x).obj U)).left =
      ((mapPullbackAdj s).counit.app U).left := by
  have hc := congrArg CommaMorphism.left
    (mateEquiv_counit (mapPullbackAdj s) (mapPullbackAdj p) (CommSq.overMapTwoSquare sq) U)
  change ((CommSq.leftBeckChevalley sq).app U).left ≫
      ((mapPullbackAdj p).counit.app ((Over.map x).obj U)).left =
    ((CommSq.overMapIso sq).hom.app
        ((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s).obj U)).left ≫
      ((mapPullbackAdj s).counit.app U).left at hc
  rw [CommSq.overMapIso_hom_app_left sq] at hc
  exact hc.trans (id_comp _)

/-- Compatibility of `CommSq.leftBeckChevalley sq` with the slice base projections over `A`. -/
@[reassoc]
lemma CommSq.leftBeckChevalley_app_left_hom
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (sq : CommSq q s p x) (U : Over Y) :
    dsimp% ((CommSq.leftBeckChevalley sq).app U).left ≫
        ((_root_.CategoryTheory.ChosenPullbacksAlong.pullback p).obj ((Over.map x).obj U)).hom =
      ((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s).obj U).hom ≫ q :=
  Over.w ((CommSq.leftBeckChevalley sq).app U)

/-- Canonical pullback-commutation natural isomorphism
`pullback x ⋙ pullback s ≅ pullback p ⋙ pullback q` induced by `sq : CommSq q s p x` as the
conjugate of `CommSq.overMapIso sq`. -/
def CommSq.pullbackCommIso
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    _root_.CategoryTheory.ChosenPullbacksAlong.pullback x ⋙
        _root_.CategoryTheory.ChosenPullbacksAlong.pullback s ≅
      _root_.CategoryTheory.ChosenPullbacksAlong.pullback p ⋙
        _root_.CategoryTheory.ChosenPullbacksAlong.pullback q :=
  conjugateIsoEquiv ((mapPullbackAdj s).comp (mapPullbackAdj x))
    ((mapPullbackAdj q).comp (mapPullbackAdj p)) (CommSq.overMapIso sq)

/-- Explicit formula for `CommSq.pullbackCommIso` via `conjugateIsoEquiv`. -/
lemma CommSq.pullbackCommIso_def
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    CommSq.pullbackCommIso sq =
      conjugateIsoEquiv ((mapPullbackAdj s).comp (mapPullbackAdj x))
        ((mapPullbackAdj q).comp (mapPullbackAdj p)) (CommSq.overMapIso sq) := by
  rfl

/-- Forward morphism of `CommSq.pullbackCommIso` as `conjugateEquiv` of
`(CommSq.overMapIso sq).hom`. -/
lemma CommSq.pullbackCommIso_hom
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    (CommSq.pullbackCommIso sq).hom =
      conjugateEquiv ((mapPullbackAdj s).comp (mapPullbackAdj x))
        ((mapPullbackAdj q).comp (mapPullbackAdj p)) (CommSq.overMapIso sq).hom := by
  rfl

/-- Iterated horizontal-after-vertical mate 2-square
`TwoSquare (pullback x) (pullback p) (pullback s) (pullback q)` associated to
`sq : CommSq q s p x`. -/
def CommSq.pullbackCommTwoSquare
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    TwoSquare (_root_.CategoryTheory.ChosenPullbacksAlong.pullback x)
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback p)
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s)
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback q) :=
  mateEquiv (mapPullbackAdj x) (mapPullbackAdj q) (CommSq.leftBeckChevalley sq)

/-- Explicit formula for `CommSq.pullbackCommTwoSquare` as the horizontal mate of
`CommSq.leftBeckChevalley sq`. -/
lemma CommSq.pullbackCommTwoSquare_def
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    CommSq.pullbackCommTwoSquare sq =
      mateEquiv (mapPullbackAdj x) (mapPullbackAdj q) (CommSq.leftBeckChevalley sq) := by
  rfl

/-- The iterated mate `CommSq.pullbackCommTwoSquare sq` coincides with
`(CommSq.pullbackCommIso sq).hom`, hence is always an isomorphism for any commutative square `sq`
without any pullback assumption. -/
@[simp, grind =]
theorem CommSq.pullbackCommTwoSquare_eq_hom
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    CommSq.pullbackCommTwoSquare sq = (CommSq.pullbackCommIso sq).hom := by
  rw [CommSq.pullbackCommTwoSquare_def, CommSq.leftBeckChevalley_def,
    iterated_mateEquiv_conjugateEquiv]
  rfl

namespace CommSq

/-- Instance form of `CommSq.pullbackCommTwoSquare_eq_hom`: `CommSq.pullbackCommTwoSquare sq` is a
natural isomorphism for every commutative square `sq`. -/
instance instIsIsoPullbackCommTwoSquare
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x]
    (sq : CommSq q s p x) :
    IsIso (CommSq.pullbackCommTwoSquare sq) := by
  rw [CommSq.pullbackCommTwoSquare_eq_hom sq]
  infer_instance

end CommSq

/-- The right (pushforward) Beck–Chevalley 2-square
`pushforward p ⋙ pullback x ⟶ pullback q ⋙ pushforward s` of `sq : CommSq q s p x`, obtained as the
vertical mate of `CommSq.pullbackCommTwoSquare sq` across `pullbackPushforwardAdj p` and
`pullbackPushforwardAdj s`. -/
def CommSq.rightBeckChevalley
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (sq : CommSq q s p x) :
    TwoSquare (pushforward p) (_root_.CategoryTheory.ChosenPullbacksAlong.pullback q)
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback x) (pushforward s) :=
  mateEquiv (pullbackPushforwardAdj p) (pullbackPushforwardAdj s)
    (CommSq.pullbackCommTwoSquare sq)

/-- Explicit formula for `CommSq.rightBeckChevalley` as a vertical mate of
`CommSq.pullbackCommTwoSquare sq`. -/
lemma CommSq.rightBeckChevalley_def
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (sq : CommSq q s p x) :
    CommSq.rightBeckChevalley sq =
      mateEquiv (pullbackPushforwardAdj p) (pullbackPushforwardAdj s)
        (CommSq.pullbackCommTwoSquare sq) := by
  rfl

/-- The left Beck–Chevalley transformation `CommSq.leftBeckChevalley sq` and the right
Beck–Chevalley transformation `CommSq.rightBeckChevalley sq` are conjugates across
`(mapPullbackAdj x).comp (pullbackPushforwardAdj p)` and
`(pullbackPushforwardAdj s).comp (mapPullbackAdj q)`. -/
@[simp, grind =]
theorem CommSq.conjugateEquiv_leftBeckChevalley
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (sq : CommSq q s p x) :
    conjugateEquiv ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
        ((pullbackPushforwardAdj s).comp (mapPullbackAdj q)) (CommSq.leftBeckChevalley sq) =
      CommSq.rightBeckChevalley sq := by
  rw [CommSq.rightBeckChevalley_def, CommSq.pullbackCommTwoSquare_def,
    iterated_mateEquiv_conjugateEquiv]

/-- Inverse conjugate relation carrying `CommSq.rightBeckChevalley sq` back to
`CommSq.leftBeckChevalley sq`. -/
@[simp, grind =]
theorem CommSq.conjugateEquiv_symm_rightBeckChevalley
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (sq : CommSq q s p x) :
    (conjugateEquiv ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
        ((pullbackPushforwardAdj s).comp (mapPullbackAdj q))).symm (CommSq.rightBeckChevalley sq) =
      CommSq.leftBeckChevalley sq := by
  rw [Equiv.symm_apply_eq, CommSq.conjugateEquiv_leftBeckChevalley]

/-- Canonical pushforward-commutation natural isomorphism
`pushforward q ⋙ pushforward p ≅ pushforward s ⋙ pushforward x` induced by `sq : CommSq q s p x`
when all four sides are exponentiable. -/
def CommSq.pushforwardCommIso
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism q] [ExponentiableMorphism s]
    [ExponentiableMorphism p] [ExponentiableMorphism x]
    (sq : CommSq q s p x) :
    pushforward q ⋙ pushforward p ≅ pushforward s ⋙ pushforward x :=
  conjugateIsoEquiv ((pullbackPushforwardAdj p).comp (pullbackPushforwardAdj q))
    ((pullbackPushforwardAdj x).comp (pullbackPushforwardAdj s)) (CommSq.pullbackCommIso sq)

/-- Explicit formula for `CommSq.pushforwardCommIso` via `conjugateIsoEquiv` applied to
`CommSq.pullbackCommIso sq`. -/
lemma CommSq.pushforwardCommIso_def
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism q] [ExponentiableMorphism s]
    [ExponentiableMorphism p] [ExponentiableMorphism x]
    (sq : CommSq q s p x) :
    CommSq.pushforwardCommIso sq =
      conjugateIsoEquiv ((pullbackPushforwardAdj p).comp (pullbackPushforwardAdj q))
        ((pullbackPushforwardAdj x).comp (pullbackPushforwardAdj s))
        (CommSq.pullbackCommIso sq) := by
  rfl

/-- Forward morphism of `CommSq.pushforwardCommIso` as `conjugateEquiv` of
`(CommSq.pullbackCommIso sq).hom`. -/
lemma CommSq.pushforwardCommIso_hom
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism q] [ExponentiableMorphism s]
    [ExponentiableMorphism p] [ExponentiableMorphism x]
    (sq : CommSq q s p x) :
    (CommSq.pushforwardCommIso sq).hom =
      conjugateEquiv ((pullbackPushforwardAdj p).comp (pullbackPushforwardAdj q))
        ((pullbackPushforwardAdj x).comp (pullbackPushforwardAdj s))
        (CommSq.pullbackCommIso sq).hom := by
  rfl

/-- Specialization of `Adjunction.map_conjugateEquiv_comp_counit_app` to `sq : CommSq q s p x`:
`(CommSq.pushforwardCommIso sq).hom` and `CommSq.rightBeckChevalley sq` intertwine the counits of
`pullbackPushforwardAdj q` and `pullbackPushforwardAdj x`. -/
@[reassoc]
theorem CommSq.map_pushforwardCommIso_hom_comp_counit_app
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism q] [ExponentiableMorphism s]
    [ExponentiableMorphism p] [ExponentiableMorphism x]
    (sq : CommSq q s p x) (U : Over B) :
    (_root_.CategoryTheory.ChosenPullbacksAlong.pullback x).map
          ((CommSq.pushforwardCommIso sq).hom.app U) ≫
        (pullbackPushforwardAdj x).counit.app ((pushforward s).obj U) =
      (CommSq.rightBeckChevalley sq).app ((pushforward q).obj U) ≫
        (pushforward s).map ((pullbackPushforwardAdj q).counit.app U) := by
  rw [CommSq.pushforwardCommIso_hom, CommSq.rightBeckChevalley_def,
    CommSq.pullbackCommTwoSquare_eq_hom sq]
  exact Adjunction.map_conjugateEquiv_comp_counit_app
    (pullbackPushforwardAdj q) (pullbackPushforwardAdj x)
    (pullbackPushforwardAdj s) (pullbackPushforwardAdj p) (CommSq.pullbackCommIso sq).hom U

/-- Inverse-pushforward form of `CommSq.map_pushforwardCommIso_hom_comp_counit_app`: the counit
`(pullbackPushforwardAdj x).counit.app ((pushforward s).obj U)` factors through
`(CommSq.pushforwardCommIso sq).inv`, `CommSq.rightBeckChevalley sq`, and
`(pullbackPushforwardAdj q).counit`. -/
@[reassoc]
theorem CommSq.map_pushforwardCommIso_inv_comp_rightBeckChevalley_comp_counit_app
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism q] [ExponentiableMorphism s]
    [ExponentiableMorphism p] [ExponentiableMorphism x]
    (sq : CommSq q s p x) (U : Over B) :
    (_root_.CategoryTheory.ChosenPullbacksAlong.pullback x).map
          ((CommSq.pushforwardCommIso sq).inv.app U) ≫
        (CommSq.rightBeckChevalley sq).app ((pushforward q).obj U) ≫
        (pushforward s).map ((pullbackPushforwardAdj q).counit.app U) =
      (pullbackPushforwardAdj x).counit.app ((pushforward s).obj U) := by
  have h := Adjunction.map_conjugateIsoEquiv_inv_comp_mateEquiv_comp_counit_app
    (pullbackPushforwardAdj q) (pullbackPushforwardAdj x)
    (pullbackPushforwardAdj s) (pullbackPushforwardAdj p) (CommSq.pullbackCommIso sq) U
  rwa [← CommSq.pullbackCommTwoSquare_eq_hom sq] at h

end CommSqMates

section RectanglePasting

variable {C : Type*} [Category* C]

/-- Horizontal pasting of two commutative squares `sq₁ : CommSq r t s y` and `sq₂ : CommSq q s p x`
transports under `mateEquiv` to vertical pasting of their left Beck–Chevalley 2-squares. -/
theorem CommSq.leftBeckChevalley_vComp
    {P₁ P₂ A Z Y X : C} {r : P₁ ⟶ P₂} {t : P₁ ⟶ Z} {s : P₂ ⟶ Y} {y : Z ⟶ Y} {q : P₂ ⟶ A}
    {p : A ⟶ X} {x : Y ⟶ X} [ChosenPullbacksAlong t] [ChosenPullbacksAlong s]
    [ChosenPullbacksAlong p] (sq₁ : CommSq r t s y) (sq₂ : CommSq q s p x) :
    CommSq.leftBeckChevalley sq₁ ≫ᵥ CommSq.leftBeckChevalley sq₂ =
      mateEquiv (mapPullbackAdj t) (mapPullbackAdj p)
        (CommSq.overMapTwoSquare sq₁ ≫ₕ CommSq.overMapTwoSquare sq₂) :=
  (mateEquiv_vcomp (mapPullbackAdj t) (mapPullbackAdj s) (mapPullbackAdj p)
    (CommSq.overMapTwoSquare sq₁) (CommSq.overMapTwoSquare sq₂)).symm

/-- Horizontal pasting of `pullbackCommTwoSquare`s of `sq₁ : CommSq r t s y` and
`sq₂ : CommSq q s p x` equals the horizontal mate of
`CommSq.leftBeckChevalley sq₁ ≫ᵥ CommSq.leftBeckChevalley sq₂`. -/
theorem CommSq.pullbackCommTwoSquare_hComp
    {P₁ P₂ A Z Y X : C} {r : P₁ ⟶ P₂} {t : P₁ ⟶ Z} {s : P₂ ⟶ Y} {y : Z ⟶ Y} {q : P₂ ⟶ A}
    {p : A ⟶ X} {x : Y ⟶ X} [ChosenPullbacksAlong r] [ChosenPullbacksAlong t]
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong y] [ChosenPullbacksAlong q]
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong x]
    (sq₁ : CommSq r t s y) (sq₂ : CommSq q s p x) :
    CommSq.pullbackCommTwoSquare sq₂ ≫ₕ CommSq.pullbackCommTwoSquare sq₁ =
      mateEquiv ((mapPullbackAdj y).comp (mapPullbackAdj x))
        ((mapPullbackAdj r).comp (mapPullbackAdj q))
        (CommSq.leftBeckChevalley sq₁ ≫ᵥ CommSq.leftBeckChevalley sq₂) :=
  (mateEquiv_hcomp (mapPullbackAdj y) (mapPullbackAdj r) (mapPullbackAdj x) (mapPullbackAdj q)
    (CommSq.leftBeckChevalley sq₁) (CommSq.leftBeckChevalley sq₂)).symm

/-- Vertical pasting of two commutative squares `sq₁ : CommSq q₀ t r q₁` and `sq₂ : CommSq q₁ s p x`
transports under `mateEquiv` to horizontal pasting of their right Beck–Chevalley 2-squares. -/
theorem CommSq.rightBeckChevalley_hComp
    {P₀ P₁ B A Y X : C} {q₀ : P₀ ⟶ B} {t : P₀ ⟶ P₁} {r : B ⟶ A} {q₁ : P₁ ⟶ A} {s : P₁ ⟶ Y}
    {p : A ⟶ X} {x : Y ⟶ X} [ChosenPullbacksAlong q₀] [ChosenPullbacksAlong t]
    [ChosenPullbacksAlong r] [ChosenPullbacksAlong q₁] [ChosenPullbacksAlong s]
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong x] [ExponentiableMorphism t]
    [ExponentiableMorphism r] [ExponentiableMorphism s] [ExponentiableMorphism p]
    (sq₁ : CommSq q₀ t r q₁) (sq₂ : CommSq q₁ s p x) :
    CommSq.rightBeckChevalley sq₁ ≫ₕ CommSq.rightBeckChevalley sq₂ =
      mateEquiv ((pullbackPushforwardAdj p).comp (pullbackPushforwardAdj r))
        ((pullbackPushforwardAdj s).comp (pullbackPushforwardAdj t))
        (CommSq.pullbackCommTwoSquare sq₂ ≫ᵥ CommSq.pullbackCommTwoSquare sq₁) :=
  (mateEquiv_hcomp (pullbackPushforwardAdj p) (pullbackPushforwardAdj s)
    (pullbackPushforwardAdj r) (pullbackPushforwardAdj t)
    (CommSq.pullbackCommTwoSquare sq₂) (CommSq.pullbackCommTwoSquare sq₁)).symm

end RectanglePasting

section BeckChevalleyTheorem

variable {C : Type*} [Category* C] {B A Y X : C}
  {q : B ⟶ A} {s : B ⟶ Y} {p : A ⟶ X} {x : Y ⟶ X}

/-- **Beck–Chevalley invertibility criterion** (left / `Over.map` form): for any commutative square
`sq : CommSq q s p x` with chosen pullbacks along `s` and `p`, the left Beck–Chevalley
transformation `CommSq.leftBeckChevalley sq : pullback s ⋙ Over.map q ⟶ Over.map x ⋙ pullback p`
is a natural isomorphism if and only if `IsPullback q s p x`. -/
@[grind =]
theorem CommSq.isIso_leftBeckChevalley_iff
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (sq : CommSq q s p x) :
    IsIso (CommSq.leftBeckChevalley sq) ↔ IsPullback q s p x := by
  constructor
  · intro hIso
    let U₀ : Over Y := Over.mk (𝟙 Y)
    have hApp : IsIso ((CommSq.leftBeckChevalley sq).app U₀) :=
      NatIso.isIso_app_of_isIso _ U₀
    have hpb_p := ChosenPullbacksAlong.isPullback_obj p ((Over.map x).obj U₀)
    have hpb_s := ChosenPullbacksAlong.isPullback_obj s U₀
    have hpb_pasted : IsPullback
        (((mapPullbackAdj s).counit.app U₀).left)
        (((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s).obj U₀).hom ≫ q)
        ((Over.map x).obj U₀).hom p := by
      refine _root_.CategoryTheory.IsPullback.of_iso hpb_p
        (asIso ((CommSq.leftBeckChevalley sq).app U₀).left).symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      all_goals simp
    have hU₀ : IsIso U₀.hom := by dsimp [U₀]; infer_instance
    have hsndIso : IsIso ((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s).obj U₀).hom :=
      hpb_s.isIso_snd_of_isIso
    refine _root_.CategoryTheory.IsPullback.of_iso hpb_pasted.flip
      (asIso ((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s).obj U₀).hom)
      (Iso.refl A) (Iso.refl Y) (Iso.refl X) (by simp) hpb_s.w (by simp) (by simp [U₀])
  · intro hpb
    have hApp : ∀ U : Over Y, IsIso ((CommSq.leftBeckChevalley sq).app U) := by
      intro U
      have hpb_s := ChosenPullbacksAlong.isPullback_obj s U
      have hpb_p := ChosenPullbacksAlong.isPullback_obj p ((Over.map x).obj U)
      have hpb_comp : IsPullback
          (((mapPullbackAdj s).counit.app U).left)
          (((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s).obj U).hom ≫ q)
          ((Over.map x).obj U).hom p :=
        hpb_s.paste_vert hpb.flip
      let e := hpb_comp.isoIsPullback _ _ hpb_p
      have he : ((CommSq.leftBeckChevalley sq).app U).left = e.hom := by
        refine hpb_p.hom_ext ?_ ?_
        · exact (CommSq.leftBeckChevalley_app_left_counit_left sq U).trans
            (hpb_comp.isoIsPullback_hom_fst _ _ hpb_p).symm
        · exact (CommSq.leftBeckChevalley_app_left_hom sq U).trans
            (hpb_comp.isoIsPullback_hom_snd _ _ hpb_p).symm
      have hMapIso : IsIso ((Over.forget A).map ((CommSq.leftBeckChevalley sq).app U)) := by
        dsimp
        rw [he]
        infer_instance
      exact isIso_of_reflects_iso _ (Over.forget A)
    exact NatIso.isIso_of_isIso_app _

/-- **Beck–Chevalley invertibility criterion** (right / pushforward form): for any commutative
square `sq : CommSq q s p x` with chosen pullbacks and exponentiable vertical morphisms `p` and `s`,
the right Beck–Chevalley transformation
`CommSq.rightBeckChevalley sq : pushforward p ⋙ pullback x ⟶ pullback q ⋙ pushforward s` is a
natural isomorphism if and only if `IsPullback q s p x`. -/
@[grind =]
theorem CommSq.isIso_rightBeckChevalley_iff
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (sq : CommSq q s p x) :
    IsIso (CommSq.rightBeckChevalley sq) ↔ IsPullback q s p x := by
  rw [← CommSq.conjugateEquiv_leftBeckChevalley sq, ← CommSq.isIso_leftBeckChevalley_iff sq]
  constructor
  · intro h
    have hsymm : IsIso ((conjugateEquiv ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
        ((pullbackPushforwardAdj s).comp (mapPullbackAdj q))).symm
        (conjugateEquiv ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
          ((pullbackPushforwardAdj s).comp (mapPullbackAdj q)) (CommSq.leftBeckChevalley sq))) :=
      conjugateEquiv_symm_iso _ _ _
    simpa using hsymm
  · intro h
    exact conjugateEquiv_iso _ _ _

/-- **Left Beck–Chevalley Theorem**: for a pullback square `hp : IsPullback q s p x`,
`CommSq.leftBeckChevalley hp.toCommSq` is a natural isomorphism. -/
theorem IsPullback.isIso_leftBeckChevalley
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (hp : IsPullback q s p x) :
    IsIso (CommSq.leftBeckChevalley hp.toCommSq) :=
  (CommSq.isIso_leftBeckChevalley_iff hp.toCommSq).mpr hp

/-- Natural isomorphism `pullback s ⋙ Over.map q ≅ Over.map x ⋙ pullback p` packaged from the left
Beck–Chevalley theorem on `hp : IsPullback q s p x`. -/
noncomputable def IsPullback.leftBeckChevalleyNatIso
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (hp : IsPullback q s p x) :
    _root_.CategoryTheory.ChosenPullbacksAlong.pullback s ⋙ Over.map q ≅
      Over.map x ⋙ _root_.CategoryTheory.ChosenPullbacksAlong.pullback p := by
  have := IsPullback.isIso_leftBeckChevalley hp
  exact asIso (CommSq.leftBeckChevalley hp.toCommSq)

/-- Explicit definition of `IsPullback.leftBeckChevalleyNatIso` via `asIso`. -/
lemma IsPullback.leftBeckChevalleyNatIso_def
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (hp : IsPullback q s p x) :
    IsPullback.leftBeckChevalleyNatIso hp =
      @asIso _ _ _ _ (CommSq.leftBeckChevalley hp.toCommSq)
        (IsPullback.isIso_leftBeckChevalley hp) := by
  rfl

/-- Forward morphism of `IsPullback.leftBeckChevalleyNatIso hp` is
`CommSq.leftBeckChevalley hp.toCommSq`. -/
@[simp, grind =]
lemma IsPullback.leftBeckChevalleyNatIso_hom
    [ChosenPullbacksAlong s] [ChosenPullbacksAlong p] (hp : IsPullback q s p x) :
    (IsPullback.leftBeckChevalleyNatIso hp).hom = CommSq.leftBeckChevalley hp.toCommSq := by
  rfl

/-- **Right (Pushforward) Beck–Chevalley Theorem**: for a pullback square `hp : IsPullback q s p x`
with exponentiable vertical morphisms `p` and `s`, `CommSq.rightBeckChevalley hp.toCommSq` is a
natural isomorphism. -/
theorem IsPullback.isIso_rightBeckChevalley
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (hp : IsPullback q s p x) :
    IsIso (CommSq.rightBeckChevalley hp.toCommSq) :=
  (CommSq.isIso_rightBeckChevalley_iff hp.toCommSq).mpr hp

/-- Natural isomorphism `pushforward p ⋙ pullback x ≅ pullback q ⋙ pushforward s` packaged from the
right Beck–Chevalley theorem on `hp : IsPullback q s p x`. -/
noncomputable def IsPullback.rightBeckChevalleyNatIso
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (hp : IsPullback q s p x) :
    pushforward p ⋙ _root_.CategoryTheory.ChosenPullbacksAlong.pullback x ≅
      _root_.CategoryTheory.ChosenPullbacksAlong.pullback q ⋙ pushforward s := by
  have := IsPullback.isIso_rightBeckChevalley hp
  exact asIso (CommSq.rightBeckChevalley hp.toCommSq)

/-- Explicit definition of `IsPullback.rightBeckChevalleyNatIso` via `asIso`. -/
lemma IsPullback.rightBeckChevalleyNatIso_def
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (hp : IsPullback q s p x) :
    IsPullback.rightBeckChevalleyNatIso hp =
      @asIso _ _ _ _ (CommSq.rightBeckChevalley hp.toCommSq)
        (IsPullback.isIso_rightBeckChevalley hp) := by
  rfl

/-- Forward morphism of `IsPullback.rightBeckChevalleyNatIso hp` is
`CommSq.rightBeckChevalley hp.toCommSq`. -/
@[simp, grind =]
lemma IsPullback.rightBeckChevalleyNatIso_hom
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (hp : IsPullback q s p x) :
    (IsPullback.rightBeckChevalleyNatIso hp).hom = CommSq.rightBeckChevalley hp.toCommSq := by
  rfl

/-- `IsPullback.rightBeckChevalleyNatIso hp` is the conjugate isomorphism of
`IsPullback.leftBeckChevalleyNatIso hp`. -/
@[simp, grind =]
theorem IsPullback.conjugateIsoEquiv_leftBeckChevalleyNatIso
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism p] [ExponentiableMorphism s]
    (hp : IsPullback q s p x) :
    conjugateIsoEquiv ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
        ((pullbackPushforwardAdj s).comp (mapPullbackAdj q))
        (IsPullback.leftBeckChevalleyNatIso hp) =
      IsPullback.rightBeckChevalleyNatIso hp := by
  ext U
  simp

/-- Dual counit-factorization identity on a pullback square `hp : IsPullback q s p x` when all four
morphisms are exponentiable: `(pushforward s).map ((pullbackPushforwardAdj q).counit.app U)` factors
through `(IsPullback.rightBeckChevalleyNatIso hp).inv`,
`(CommSq.pushforwardCommIso hp.toCommSq).hom`, and `(pullbackPushforwardAdj x).counit`. -/
@[reassoc]
theorem IsPullback.rightBeckChevalleyNatIso_inv_comp_pushforwardCommIso_counit_app
    [ChosenPullbacksAlong q] [ChosenPullbacksAlong s] [ChosenPullbacksAlong p]
    [ChosenPullbacksAlong x] [ExponentiableMorphism q] [ExponentiableMorphism s]
    [ExponentiableMorphism p] [ExponentiableMorphism x]
    (hp : IsPullback q s p x) (U : Over B) :
    (IsPullback.rightBeckChevalleyNatIso hp).inv.app ((pushforward q).obj U) ≫
        (_root_.CategoryTheory.ChosenPullbacksAlong.pullback x).map
          ((CommSq.pushforwardCommIso hp.toCommSq).hom.app U) ≫
        (pullbackPushforwardAdj x).counit.app ((pushforward s).obj U) =
      (pushforward s).map ((pullbackPushforwardAdj q).counit.app U) := by
  rw [CommSq.map_pushforwardCommIso_hom_comp_counit_app hp.toCommSq U, ← assoc, ← NatTrans.comp_app,
    ← IsPullback.rightBeckChevalleyNatIso_hom hp, Iso.inv_hom_id, NatTrans.id_app, id_comp]

end BeckChevalleyTheorem

section SectionRetractionBeckChevalley

variable {C : Type*} [Category* C]

/-- Given a pullback square `hp : IsPullback q₀ t₀ p x` and a morphism `σ : P₀ ⟶ P₁` factoring
`(q₀, t₀)` through `(q₁, s₁)` (`σ ≫ q₁ = q₀` and `σ ≫ s₁ = t₀`), construct the explicit section of
the left Beck–Chevalley transformation on `(q₁, s₁, p, x)`. -/
noncomputable def IsPullback.leftBeckChevalleySection
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong s₁] [ChosenPullbacksAlong p]
    (hp : IsPullback q₀ t₀ p x) (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    Over.map x ⋙ _root_.CategoryTheory.ChosenPullbacksAlong.pullback p ⟶
      _root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁ :=
  (IsPullback.leftBeckChevalleyNatIso hp).inv ≫
    Functor.whiskerLeft (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
      (Over.mapCongr q₀ (σ ≫ q₁) hσq.symm).hom ≫
    Functor.whiskerLeft (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
      (Over.mapComp σ q₁).hom ≫
    (Functor.associator (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
      (Over.map σ) (Over.map q₁)).inv ≫
    Functor.whiskerRight
      (CommSq.leftBeckChevalley
        (_root_.CategoryTheory.CommSq.mk (by rw [hσs, comp_id]) : CommSq σ t₀ s₁ (𝟙 Y)))
      (Over.map q₁) ≫
    (Functor.associator (Over.map (𝟙 Y))
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁) (Over.map q₁)).hom ≫
    Functor.whiskerRight (Over.mapId Y).hom
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁) ≫
    (Functor.leftUnitor
      (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁)).hom

/-- Explicit whiskered formula for `IsPullback.leftBeckChevalleySection`. -/
lemma IsPullback.leftBeckChevalleySection_def
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong s₁] [ChosenPullbacksAlong p]
    (hp : IsPullback q₀ t₀ p x) (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    IsPullback.leftBeckChevalleySection hp σ hσq hσs =
      (IsPullback.leftBeckChevalleyNatIso hp).inv ≫
        Functor.whiskerLeft (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
          (Over.mapCongr q₀ (σ ≫ q₁) hσq.symm).hom ≫
        Functor.whiskerLeft (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
          (Over.mapComp σ q₁).hom ≫
        (Functor.associator (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
          (Over.map σ) (Over.map q₁)).inv ≫
        Functor.whiskerRight
          (CommSq.leftBeckChevalley
            (_root_.CategoryTheory.CommSq.mk (by rw [hσs, comp_id]) : CommSq σ t₀ s₁ (𝟙 Y)))
          (Over.map q₁) ≫
        (Functor.associator (Over.map (𝟙 Y))
          (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁) (Over.map q₁)).hom ≫
        Functor.whiskerRight (Over.mapId Y).hom
          (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁) ≫
        (Functor.leftUnitor
          (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁)).hom := by
  rfl

/-- `IsPullback.leftBeckChevalleySection hp σ hσq hσs` is a section of
`CommSq.leftBeckChevalley sq` for any commutative square `sq : CommSq q₁ s₁ p x` over the same
cospan. -/
@[reassoc (attr := simp), grind =]
theorem IsPullback.leftBeckChevalleySection_comp
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong s₁] [ChosenPullbacksAlong p]
    (hp : IsPullback q₀ t₀ p x) (sq : CommSq q₁ s₁ p x)
    (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    IsPullback.leftBeckChevalleySection hp σ hσq hσs ≫ CommSq.leftBeckChevalley sq =
      𝟙 (Over.map x ⋙ _root_.CategoryTheory.ChosenPullbacksAlong.pullback p) := by
  let sqσ : CommSq σ t₀ s₁ (𝟙 Y) := ⟨by rw [hσs, comp_id]⟩
  suffices hmid :
      (Functor.whiskerLeft (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
          (Over.mapCongr q₀ (σ ≫ q₁) hσq.symm).hom ≫
        Functor.whiskerLeft (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
          (Over.mapComp σ q₁).hom ≫
        (Functor.associator (_root_.CategoryTheory.ChosenPullbacksAlong.pullback t₀)
          (Over.map σ) (Over.map q₁)).inv ≫
        Functor.whiskerRight (CommSq.leftBeckChevalley sqσ) (Over.map q₁) ≫
        (Functor.associator (Over.map (𝟙 Y))
          (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁) (Over.map q₁)).hom ≫
        Functor.whiskerRight (Over.mapId Y).hom
          (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁) ≫
        (Functor.leftUnitor
          (_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁ ⋙ Over.map q₁)).hom) ≫
        CommSq.leftBeckChevalley sq = CommSq.leftBeckChevalley hp.toCommSq by
    dsimp [IsPullback.leftBeckChevalleySection]
    rw [assoc, assoc, assoc, assoc, assoc, assoc, assoc]
    simpa [assoc] using congrArg ((IsPullback.leftBeckChevalleyNatIso hp).inv ≫ ·) hmid |>.trans
      (IsPullback.leftBeckChevalleyNatIso hp).inv_hom_id
  ext U
  have hpb_p := ChosenPullbacksAlong.isPullback_obj p ((Over.map x).obj U)
  apply hpb_p.hom_ext
  · dsimp [sqσ]
    simp only [Over.mapCongr_hom_app_left, Over.mapComp_hom_app_left, id_comp, assoc]
    rw [CommSq.leftBeckChevalley_app_left_counit_left sq,
      CommSq.leftBeckChevalley_app_left_counit_left hp.toCommSq]
    have hnat := congrArg CommaMorphism.left
      ((mapPullbackAdj s₁).counit.naturality ((Over.mapId Y).hom.app U))
    dsimp at hnat
    simp only [Over.mapId_hom_app_left, comp_id] at hnat
    rw [hnat]
    exact CommSq.leftBeckChevalley_app_left_counit_left sqσ U
  · dsimp [sqσ]
    simp only [Over.mapCongr_hom_app_left, Over.mapComp_hom_app_left, id_comp, assoc]
    rw [CommSq.leftBeckChevalley_app_left_hom sq,
      CommSq.leftBeckChevalley_app_left_hom hp.toCommSq]
    have hw := Over.w
      ((_root_.CategoryTheory.ChosenPullbacksAlong.pullback s₁).map ((Over.mapId Y).hom.app U))
    dsimp at hw
    rw [reassoc_of% hw, CommSq.leftBeckChevalley_app_left_hom_assoc sqσ U, hσq]

/-- **Beck–Chevalley Section–Retraction**: given a pullback square `hp : IsPullback q₀ t₀ p x` and a
morphism `σ : P₀ ⟶ P₁` satisfying `σ ≫ q₁ = q₀` and `σ ≫ s₁ = t₀`, construct the explicit
retraction of the right Beck–Chevalley transformation on `(q₁, s₁, p, x)` as the conjugate of
`IsPullback.leftBeckChevalleySection hp σ hσq hσs`. -/
noncomputable def IsPullback.rightBeckChevalleyRetraction
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong q₁] [ChosenPullbacksAlong s₁]
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong x] [ExponentiableMorphism s₁]
    [ExponentiableMorphism p]
    (hp : IsPullback q₀ t₀ p x) (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    _root_.CategoryTheory.ChosenPullbacksAlong.pullback q₁ ⋙ pushforward s₁ ⟶
      pushforward p ⋙ _root_.CategoryTheory.ChosenPullbacksAlong.pullback x :=
  conjugateEquiv ((pullbackPushforwardAdj s₁).comp (mapPullbackAdj q₁))
    ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
    (IsPullback.leftBeckChevalleySection hp σ hσq hσs)

/-- Explicit formula for `IsPullback.rightBeckChevalleyRetraction` via `conjugateEquiv`. -/
lemma IsPullback.rightBeckChevalleyRetraction_def
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong q₁] [ChosenPullbacksAlong s₁]
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong x] [ExponentiableMorphism s₁]
    [ExponentiableMorphism p]
    (hp : IsPullback q₀ t₀ p x) (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    IsPullback.rightBeckChevalleyRetraction hp σ hσq hσs =
      conjugateEquiv ((pullbackPushforwardAdj s₁).comp (mapPullbackAdj q₁))
        ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
        (IsPullback.leftBeckChevalleySection hp σ hσq hσs) := by
  rfl

/-- `conjugateEquiv` carries `IsPullback.leftBeckChevalleySection hp σ hσq hσs` to
`IsPullback.rightBeckChevalleyRetraction hp σ hσq hσs`. -/
@[simp, grind =]
lemma IsPullback.conjugateEquiv_leftBeckChevalleySection
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong q₁] [ChosenPullbacksAlong s₁]
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong x] [ExponentiableMorphism s₁]
    [ExponentiableMorphism p]
    (hp : IsPullback q₀ t₀ p x) (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    conjugateEquiv ((pullbackPushforwardAdj s₁).comp (mapPullbackAdj q₁))
        ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
        (IsPullback.leftBeckChevalleySection hp σ hσq hσs) =
      IsPullback.rightBeckChevalleyRetraction hp σ hσq hσs := by
  rfl

/-- `IsPullback.rightBeckChevalleyRetraction hp σ hσq hσs` is a retraction (post-inverse) of
`CommSq.rightBeckChevalley sq`. -/
@[reassoc (attr := simp), grind =]
theorem IsPullback.rightBeckChevalley_comp_retraction
    {P₀ P₁ A Y X : C} {q₀ : P₀ ⟶ A} {t₀ : P₀ ⟶ Y} {q₁ : P₁ ⟶ A} {s₁ : P₁ ⟶ Y} {p : A ⟶ X}
    {x : Y ⟶ X} [ChosenPullbacksAlong t₀] [ChosenPullbacksAlong q₁] [ChosenPullbacksAlong s₁]
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong x] [ExponentiableMorphism s₁]
    [ExponentiableMorphism p]
    (hp : IsPullback q₀ t₀ p x) (sq : CommSq q₁ s₁ p x)
    (σ : P₀ ⟶ P₁) (hσq : σ ≫ q₁ = q₀) (hσs : σ ≫ s₁ = t₀) :
    CommSq.rightBeckChevalley sq ≫ IsPullback.rightBeckChevalleyRetraction hp σ hσq hσs =
      𝟙 (pushforward p ⋙ _root_.CategoryTheory.ChosenPullbacksAlong.pullback x) := by
  rw [IsPullback.rightBeckChevalleyRetraction_def, ← CommSq.conjugateEquiv_leftBeckChevalley sq]
  have hcomp := conjugateEquiv_comp
    ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
    ((pullbackPushforwardAdj s₁).comp (mapPullbackAdj q₁))
    ((mapPullbackAdj x).comp (pullbackPushforwardAdj p))
    (CommSq.leftBeckChevalley sq) (IsPullback.leftBeckChevalleySection hp σ hσq hσs)
  rw [hcomp, IsPullback.leftBeckChevalleySection_comp hp sq σ hσq hσs, conjugateEquiv_id]

end SectionRetractionBeckChevalley

section BeckChevalleyNonPullbackWitness

/- Explicit universe `u` so all four vertices of the positive and non-pullback squares live in
`Type u` with nontrivial carrier `ULift.{u} Bool`. -/
universe u

/-- Negative left Beck–Chevalley witness on any category `C` with chosen pullbacks along `𝟙 B` and
`c`: given an object `B : C` and two distinct morphisms `h ≠ k : W ⟶ B` equalized by an
endomorphism `c : B ⟶ B`, the commutative square `CommSq (𝟙 B) (𝟙 B) c c` is not a pullback square,
so its left Beck–Chevalley transformation is not a natural isomorphism. -/
theorem not_isIso_leftBeckChevalley_of_eq_comp
    {C : Type*} [Category* C] {W B : C} {c : B ⟶ B} [ChosenPullbacksAlong (𝟙 B)]
    [ChosenPullbacksAlong c] {h k : W ⟶ B} (hne : h ≠ k) (hw : h ≫ c = k ≫ c) :
    ¬ IsIso (CommSq.leftBeckChevalley (⟨rfl⟩ : CommSq (𝟙 B) (𝟙 B) c c)) := by
  rw [CommSq.isIso_leftBeckChevalley_iff]
  intro hpb
  have hl₁ := hpb.lift_fst h k hw
  have hl₂ := hpb.lift_snd h k hw
  rw [comp_id] at hl₁ hl₂
  exact hne (hl₁.symm.trans hl₂)

/-- Negative right (pushforward) Beck–Chevalley witness on any category `C` with chosen pullbacks
and exponentiable morphisms along `𝟙 B` and `c`: given an object `B : C` and two distinct morphisms
`h ≠ k : W ⟶ B` equalized by an endomorphism `c : B ⟶ B`, the commutative square
`CommSq (𝟙 B) (𝟙 B) c c` is not a pullback square, so its right Beck–Chevalley transformation is not
a natural isomorphism. -/
theorem not_isIso_rightBeckChevalley_of_eq_comp
    {C : Type*} [Category* C] {W B : C} {c : B ⟶ B} [ChosenPullbacksAlong (𝟙 B)]
    [ChosenPullbacksAlong c] [ExponentiableMorphism (𝟙 B)] [ExponentiableMorphism c]
    {h k : W ⟶ B} (hne : h ≠ k) (hw : h ≫ c = k ≫ c) :
    ¬ IsIso (CommSq.rightBeckChevalley (⟨rfl⟩ : CommSq (𝟙 B) (𝟙 B) c c)) := by
  rw [CommSq.isIso_rightBeckChevalley_iff]
  intro hpb
  have hl₁ := hpb.lift_fst h k hw
  have hl₂ := hpb.lift_snd h k hw
  rw [comp_id] at hl₁ hl₂
  exact hne (hl₁.symm.trans hl₂)

attribute [local instance]
  _root_.CategoryTheory.ChosenPullbacksAlong.id _root_.CategoryTheory.ExponentiableMorphism.id

/-- Positive left Beck–Chevalley witness on the nontrivial carrier `ULift.{u} Bool` in `Type u`:
for the identity pullback square on `ULift.{u} Bool`, the left Beck–Chevalley transformation is a
natural isomorphism. -/
theorem isIso_leftBeckChevalley_id_uliftBool :
    IsIso (CommSq.leftBeckChevalley
      (⟨rfl⟩ : CommSq (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool))
        (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)))) :=
  IsPullback.isIso_leftBeckChevalley (_root_.CategoryTheory.IsPullback.of_id_fst :
    IsPullback (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool))
      (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)))

/-- Positive right (pushforward) Beck–Chevalley witness on the nontrivial carrier `ULift.{u} Bool`
in `Type u`: for the identity pullback square on `ULift.{u} Bool`, the right Beck–Chevalley
transformation is a natural isomorphism. -/
theorem isIso_rightBeckChevalley_id_uliftBool :
    IsIso (CommSq.rightBeckChevalley
      (⟨rfl⟩ : CommSq (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool))
        (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)))) :=
  IsPullback.isIso_rightBeckChevalley (_root_.CategoryTheory.IsPullback.of_id_fst :
    IsPullback (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool))
      (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)))

private def uliftBoolConstTrue : ULift.{u} Bool ⟶ ULift.{u} Bool :=
  ↾fun _ ↦ ULift.up true

private lemma uliftBoolNonPullbackCommSq :
    CommSq (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool))
      uliftBoolConstTrue.{u} uliftBoolConstTrue.{u} :=
  ⟨rfl⟩

private lemma not_isPullback_uliftBoolNonPullbackCommSq :
    ¬ IsPullback (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool))
      uliftBoolConstTrue.{u} uliftBoolConstTrue.{u} := by
  intro hpb
  let h : ULift.{u} Bool ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up true
  let k : ULift.{u} Bool ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up false
  have hw : h ≫ uliftBoolConstTrue.{u} = k ≫ uliftBoolConstTrue.{u} := by ext; rfl
  have hl₁ := hpb.lift_fst h k hw
  have hl₂ := hpb.lift_snd h k hw
  rw [comp_id] at hl₁ hl₂
  have hval := congrArg (fun f ↦ (f.hom (ULift.up true)).down) (hl₁.symm.trans hl₂)
  simp [h, k] at hval

private abbrev UliftBoolTrueFiber (U : Over (ULift.{u} Bool)) : Type u :=
  { p : U.left × ULift.{u} Bool // U.hom.hom p.1 = ULift.up true }

@[instance_reducible]
private def chosenPullbacksAlongUliftBoolConstTrue :
    ChosenPullbacksAlong uliftBoolConstTrue.{u} where
  pullback :=
    { obj := fun U ↦ Over.mk (↾fun (p : UliftBoolTrueFiber.{u} U) ↦ p.1.2)
      map := fun {U V} g ↦ Over.homMk
        (↾fun (p : UliftBoolTrueFiber.{u} U) ↦
          (⟨(g.left.hom p.1.1, p.1.2), by
            have hw := congrArg (fun k ↦ k.hom p.1.1) (Over.w g)
            exact hw.trans p.2⟩ : UliftBoolTrueFiber.{u} V))
        rfl }
  mapPullbackAdj := _root_.CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun Q U ↦
        { toFun := fun α ↦ Over.homMk
            (↾fun q ↦ ⟨(α.left.hom q, Q.hom.hom q),
              congrArg (fun k ↦ k.hom q) (Over.w α)⟩)
            rfl
          invFun := fun β ↦ Over.homMk
            (↾fun q ↦ (β.left.hom q : UliftBoolTrueFiber.{u} U).1.1)
            (by ext q; exact congrArg ULift.down (β.left.hom q : UliftBoolTrueFiber.{u} U).2)
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun β ↦ by
            ext q
            exact Subtype.ext (Prod.ext rfl (congrArg (fun k ↦ k.hom q) (Over.w β)).symm) }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext; rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext; rfl }

private abbrev UliftBoolConstTruePushforwardCarrier (V : Over (ULift.{u} Bool)) : Type u :=
  Σ b : ULift.{u} Bool,
    (b = ULift.up true → ∀ a : ULift.{u} Bool, { v : V.left // V.hom.hom v = a })

private lemma uliftBoolConstTruePushforwardCarrier_ext {V : Over (ULift.{u} Bool)}
    {s₁ s₂ : UliftBoolConstTruePushforwardCarrier.{u} V}
    (hb : s₁.1 = s₂.1)
    (hs : ∀ (h₁ : s₁.1 = ULift.up true) (a : ULift.{u} Bool),
      (s₁.2 h₁ a).1 = (s₂.2 (hb.symm.trans h₁) a).1) :
    s₁ = s₂ := by
  rcases s₁ with ⟨b₁, sec₁⟩
  rcases s₂ with ⟨b₂, sec₂⟩
  dsimp at hb hs
  subst hb
  congr
  funext h₁ a
  exact Subtype.ext (hs h₁ a)

attribute [local instance] chosenPullbacksAlongUliftBoolConstTrue

@[instance_reducible]
private def exponentiableMorphismUliftBoolConstTrue :
    ExponentiableMorphism uliftBoolConstTrue.{u} where
  pushforward :=
    { obj := fun V ↦ Over.mk
        (↾fun (s : UliftBoolConstTruePushforwardCarrier.{u} V) ↦ s.1)
      map := fun {V W} g ↦ Over.homMk
        (↾fun (s : UliftBoolConstTruePushforwardCarrier.{u} V) ↦
          (⟨s.1, fun hb a ↦ ⟨g.left.hom (s.2 hb a).1, by
            have hw := congrArg (fun k ↦ k.hom (s.2 hb a).1) (Over.w g)
            exact hw.trans (s.2 hb a).2⟩⟩ :
            UliftBoolConstTruePushforwardCarrier.{u} W))
        rfl }
  pullbackPushforwardAdj := _root_.CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun U V ↦
        { toFun := fun (α : Over.mk (↾fun (p : UliftBoolTrueFiber.{u} U) ↦ p.1.2) ⟶ V) ↦
            Over.homMk
              (↾fun u ↦
                (⟨U.hom.hom u, fun hu a ↦
                  ⟨α.left.hom (⟨(u, a), hu⟩ : UliftBoolTrueFiber.{u} U),
                    congrArg (fun k ↦ k.hom (⟨(u, a), hu⟩ : UliftBoolTrueFiber.{u} U))
                      (Over.w α)⟩⟩ :
                  UliftBoolConstTruePushforwardCarrier.{u} V))
              rfl
          invFun := fun β ↦
            (Over.homMk
              (↾fun (p : UliftBoolTrueFiber.{u} U) ↦
                ((β.left.hom p.1.1 : UliftBoolConstTruePushforwardCarrier.{u} V).2
                  ((congrArg (fun k ↦ k.hom p.1.1) (Over.w β)).trans p.2) p.1.2).1)
              (by
                ext p
                exact congrArg ULift.down
                  ((β.left.hom p.1.1 : UliftBoolConstTruePushforwardCarrier.{u} V).2
                    ((congrArg (fun k ↦ k.hom p.1.1) (Over.w β)).trans p.2) p.1.2).2) :
              Over.mk (↾fun (p : UliftBoolTrueFiber.{u} U) ↦ p.1.2) ⟶ V)
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun β ↦ by
            ext u
            exact uliftBoolConstTruePushforwardCarrier_ext
              (congrArg (fun k ↦ k.hom u) (Over.w β)).symm (fun _ _ ↦ rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext; rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        ext u; exact uliftBoolConstTruePushforwardCarrier_ext rfl (fun _ _ ↦ rfl) }

/-- Existential `[Nontrivial (ULift.{u} Bool)]` negative witness: there exists a commutative square
on `ULift.{u} Bool` in `Type u` with chosen pullbacks whose left Beck–Chevalley transformation is
not a natural isomorphism. -/
theorem exists_uliftBool_commSq_not_isIso_leftBeckChevalley :
    ∃ (c : ULift.{u} Bool ⟶ ULift.{u} Bool)
      (sq : CommSq (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)) c c)
      (hpId : ChosenPullbacksAlong (𝟙 (ULift.{u} Bool)))
      (hpc : ChosenPullbacksAlong c),
      ¬ IsIso (@CommSq.leftBeckChevalley _ _ _ _ _ _ _ _ _ _ hpId hpc sq) :=
  ⟨uliftBoolConstTrue.{u}, uliftBoolNonPullbackCommSq.{u},
    _root_.CategoryTheory.ChosenPullbacksAlong.id _,
    chosenPullbacksAlongUliftBoolConstTrue.{u}, by
      let _ : ChosenPullbacksAlong uliftBoolConstTrue.{u} :=
        chosenPullbacksAlongUliftBoolConstTrue.{u}
      rw [CommSq.isIso_leftBeckChevalley_iff]
      exact not_isPullback_uliftBoolNonPullbackCommSq.{u}⟩

/-- Existential `[Nontrivial (ULift.{u} Bool)]` negative witness: there exists a commutative square
on `ULift.{u} Bool` in `Type u` with chosen pullbacks and exponentiable vertical morphisms whose
right (pushforward) Beck–Chevalley transformation is not a natural isomorphism. -/
theorem exists_uliftBool_commSq_not_isIso_rightBeckChevalley :
    ∃ (c : ULift.{u} Bool ⟶ ULift.{u} Bool)
      (sq : CommSq (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)) c c)
      (hpId : ChosenPullbacksAlong (𝟙 (ULift.{u} Bool))) (hpc : ChosenPullbacksAlong c)
      (heId : @ExponentiableMorphism _ _ _ _ (𝟙 (ULift.{u} Bool)) hpId)
      (hec : @ExponentiableMorphism _ _ _ _ c hpc),
      ¬ IsIso (@CommSq.rightBeckChevalley _ _ _ _ _ _ _ _ _ _ hpId hpId hpc hpc
          hec heId sq) :=
  ⟨uliftBoolConstTrue.{u}, uliftBoolNonPullbackCommSq.{u},
    _root_.CategoryTheory.ChosenPullbacksAlong.id _,
    chosenPullbacksAlongUliftBoolConstTrue.{u}, _root_.CategoryTheory.ExponentiableMorphism.id _,
    exponentiableMorphismUliftBoolConstTrue.{u}, by
      let _ : ChosenPullbacksAlong uliftBoolConstTrue.{u} :=
        chosenPullbacksAlongUliftBoolConstTrue.{u}
      let _ : ExponentiableMorphism uliftBoolConstTrue.{u} :=
        exponentiableMorphismUliftBoolConstTrue.{u}
      rw [CommSq.isIso_rightBeckChevalley_iff]
      exact not_isPullback_uliftBoolNonPullbackCommSq.{u}⟩

end BeckChevalleyNonPullbackWitness

end PaperLib.CategoryTheory
