module

public import PaperLib.CategoryTheory.Monad.Coalgebra.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks

import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Creation of Colimits and Preserved Limits in Coalgebra Categories

This module develops the creation (via Mathlib's `CreatesColimit` and `CreatesLimit`, i.e., up
to isomorphism, together with uniqueness of the lifted coalgebra structure) of all colimits and
of all `F`-preserved limits by the forgetful functors from endofunctor coalgebras (`Coalgebra F`)
and pointed endofunctor coalgebras (`PointedCoalgebra F I`), together with concrete colimit and
limit examples on `Type`.

## Main definitions

- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.colimitAuxCocone`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.coconeOfIsColimit`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.isColimitCoconeOfIsColimit`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.instCreatesColimitForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.instCreatesColimitsOfShapeForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.instCreatesColimitsOfSizeForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.instCreatesFiniteColimitsForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.instHasColimitsOfShape`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.instHasColimitsOfSize`: unconditional creation of
  all colimits by `Coalgebra.forget F` and induced cocompleteness of `Coalgebra F`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.coconeOfIsColimit`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.isColimitCoconeOfIsColimit`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.createsColimitOfNonempty`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.instCreatesColimitsOfShapeOfIsConnected`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.createsColimitsOfShapeForget`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.instHasColimitsOfShapeOfIsConnected`:
  creation of all connected colimits by `PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` and
  `PointedCoalgebra.forget F I`.
- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.limitAuxCone`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.coneOfPreserves`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.isLimitConeOfPreserves`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.createsLimitForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.createsLimitsOfShapeForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.createsLimitsOfSizeForget`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.pointCone`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.coneOfPreserves`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.isLimitConeOfPreserves`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.createsLimitForget`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.createsLimitsOfShapeForget`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.createsLimitsOfSizeForget`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.createsLimitsOfShapeForgetToCoalgebra`:
  creation of limits of shape `J` by `Coalgebra.forget F`, `PointedCoalgebra.forget F I`, and
  `PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` whenever `F` preserves `J`-shaped limits.
- `PaperLib.CategoryTheory.Endofunctor.instPreservesLimitsOfShapeMooreAutomatonFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.unitConstFalsePointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.boolConstFalsePointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.constFalseIdemHom`: connected-limit preservation and
  concrete Moore automaton objects on `Type`.

## Main results

- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.unique_str_of_isColimit`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.unique_str_of_isLimit`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.hasLimitsOfShape_of_preservesLimitsOfShape`:
  uniqueness of lifted coalgebra structures and existence of `F`-preserved limits in `Coalgebra F`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.hasWidePushouts`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.hasPushouts`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.hasCoequalizers`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.hasLimitsOfShape_of_preservesLimitsOfShape`:
  existence of wide pushouts, binary pushouts, coequalizers, and `F`-preserved limits in
  `PointedCoalgebra F I`.
- In `PaperLib.CategoryTheory.Endofunctor`:
  `not_preservesLimitsOfShape_discretePEmpty_mooreAutomatonFunctor` and
  `not_createsColimitsOfShape_walkingPair_pointedCoalgebra`: counterexamples on `Type` showing
  that `mooreAutomatonFunctor` does not preserve terminal objects and that connectedness is
  necessary for colimit creation in `PointedCoalgebra (𝟭 Type) Unit`.

## Implementation notes

- Colimit creation instances on Mathlib's `Endofunctor.Coalgebra` are `scoped` to avoid adding
  global instances on an external type, whereas connected colimit instances on
  `PointedCoalgebra` are global.
- Limit-creation declarations (`createsLimitForget`, `createsLimitsOfShapeForget`,
  `createsLimitsOfSizeForget`, `createsLimitsOfShapeForgetToCoalgebra`) are defined as
  `@[expose, instance_reducible] def` rather than global instances to avoid typeclass search loops
  between `PreservesLimits` and `CreatesLimits`.

## References

- Jiří Adámek, *Introduction to coalgebra*, Theory and Applications of Categories **14** (2005),
  157–199, DOI: 10.70930/tac/oj2bs96h.
- H. Peter Gumm and Tobias Schröder, *Products of coalgebras*, Algebra Universalis **46** (2001),
  163–185, DOI: 10.1007/pl00000334.
- Jiří Adámek and Jiří Rosický, *Locally Presentable and Accessible Categories*, London
  Mathematical Society Lecture Note Series **189**, Cambridge University Press, 1994,
  ISBN: 0-521-42261-2, DOI: 10.1017/CBO9780511600579.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Encyclopedia of Mathematics and its Applications **51**, Cambridge University Press, 1994,
  ISBN: 0-521-44179-X, DOI: 10.1017/CBO9780511525865.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1971, DOI: 10.1007/978-1-4612-9839-7.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Endofunctor (Algebra Coalgebra)

section ColimitsAndLimits

universe w w' v u

variable {C : Type u} [Category.{v} C]

namespace Endofunctor

namespace Coalgebra

open _root_.CategoryTheory.Endofunctor.Coalgebra (forget Hom)

section Colimits

variable {J : Type w} [Category.{w'} J] {F : C ⥤ C}

/-- Auxiliary cocone over `D ⋙ forget F` with vertex `F.obj c.pt`. -/
@[expose, reducible]
def colimitAuxCocone {D : J ⥤ Coalgebra F} (c : Cocone (D ⋙ forget F)) :
    Cocone (D ⋙ forget F) :=
  { pt := F.obj c.pt
    ι :=
      { app := fun j ↦ (D.obj j).str ≫ F.map (c.ι.app j)
        naturality := fun j j' α ↦ by
          have hw : (D ⋙ forget F).map α ≫ c.ι.app j' = c.ι.app j := c.w α
          dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
            Functor.const_obj_map, forget] at hw ⊢
          rw [Category.comp_id, ← Category.assoc, ← (D.map α).h, Category.assoc,
            ← F.map_comp, hw] } }

@[simp]
theorem colimitAuxCocone_pt {D : J ⥤ Coalgebra F} (c : Cocone (D ⋙ forget F)) :
    (colimitAuxCocone c).pt = F.obj c.pt := rfl

@[simp]
theorem colimitAuxCocone_ι_app {D : J ⥤ Coalgebra F} (c : Cocone (D ⋙ forget F)) (j : J) :
    (colimitAuxCocone c).ι.app j = (D.obj j).str ≫ F.map (c.ι.app j) := rfl

/-- Lift a colimit cocone `c` for `D ⋙ forget F` in `C` to a cocone over `D` in `Coalgebra F`. -/
@[expose, reducible]
noncomputable def coconeOfIsColimit {D : J ⥤ Coalgebra F}
    (c : Cocone (D ⋙ forget F)) (hc : IsColimit c) : Cocone D :=
  { pt := { V := c.pt, str := hc.desc (colimitAuxCocone c) }
    ι :=
      { app := fun j ↦
          { f := c.ι.app j
            h := by
              have hfac : c.ι.app j ≫ hc.desc (colimitAuxCocone c) =
                  (D.obj j).str ≫ F.map (c.ι.app j) :=
                hc.fac (colimitAuxCocone c) j
              exact hfac.symm }
        naturality := fun j j' α ↦ by
          ext
          exact (c.w α).trans (Category.comp_id _).symm } }

/-- Uniqueness of the coalgebra structure morphism on `c.pt` when `c` is a colimit cocone. -/
theorem unique_str_of_isColimit {D : J ⥤ Coalgebra F}
    (c : Cocone (D ⋙ forget F)) (hc : IsColimit c) (str' : c.pt ⟶ F.obj c.pt)
    (hstr' : ∀ j : J, (D.obj j).str ≫ F.map (c.ι.app j) = c.ι.app j ≫ str') :
    str' = (coconeOfIsColimit c hc).pt.str :=
  hc.uniq (colimitAuxCocone c) str' fun j ↦ (hstr' j).symm

/-- The lifted cocone `coconeOfIsColimit c hc` is a colimit cocone in `Coalgebra F`. -/
@[expose]
noncomputable def isColimitCoconeOfIsColimit {D : J ⥤ Coalgebra F}
    (c : Cocone (D ⋙ forget F)) (hc : IsColimit c) :
    IsColimit (coconeOfIsColimit c hc) where
  desc s :=
    { f := hc.desc ((forget F).mapCocone s)
      h := by
        apply hc.hom_ext
        intro j
        have hfac : c.ι.app j ≫ hc.desc ((forget F).mapCocone s) = (s.ι.app j).f :=
          hc.fac ((forget F).mapCocone s) j
        have hpt : c.ι.app j ≫ (coconeOfIsColimit c hc).pt.str =
            (D.obj j).str ≫ F.map (c.ι.app j) :=
          hc.fac (colimitAuxCocone c) j
        have hh : (D.obj j).str ≫ F.map (s.ι.app j).f = (s.ι.app j).f ≫ s.pt.str :=
          (s.ι.app j).h
        dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.mapCocone_pt, forget]
          at hfac hpt hh ⊢
        rw [← Category.assoc, hpt, Category.assoc, ← F.map_comp, hfac, hh,
          ← Category.assoc, hfac] }
  fac s j := by
    ext
    exact hc.fac ((forget F).mapCocone s) j
  uniq s m hm := by
    ext
    exact hc.uniq ((forget F).mapCocone s) m.f fun j ↦ congrArg Hom.f (hm j)

/-- `Coalgebra.forget F` creates the colimit of `D`. -/
noncomputable scoped instance instCreatesColimitForget (F : C ⥤ C) (D : J ⥤ Coalgebra F) :
    CreatesColimit D (forget F) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := coconeOfIsColimit c hc
      validLift := Cocone.ext (Iso.refl _) fun j ↦ by
        dsimp only [Functor.mapCocone_ι_app, forget]
        exact Category.comp_id (c.ι.app j)
      makesColimit := isColimitCoconeOfIsColimit c hc }

/-- `Coalgebra.forget F` creates colimits of shape `J`. -/
noncomputable scoped instance instCreatesColimitsOfShapeForget (F : C ⥤ C)
    (J : Type w) [Category.{w'} J] : CreatesColimitsOfShape J (forget F) where

/-- `Coalgebra.forget F` creates all colimits. -/
noncomputable scoped instance instCreatesColimitsOfSizeForget (F : C ⥤ C) :
    CreatesColimitsOfSize.{w, w'} (forget F) where

/-- `Coalgebra.forget F` creates all small colimits (universe `(0, 0)` specialization of
`instCreatesColimitsOfSizeForget`, in particular all finite colimits). -/
noncomputable scoped instance instCreatesFiniteColimitsForget (F : C ⥤ C) :
    CreatesColimitsOfSize.{0, 0} (forget F) where

/-- If `C` has colimits of shape `J`, then `Coalgebra F` has colimits of shape `J`. -/
scoped instance instHasColimitsOfShape (F : C ⥤ C) (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J C] : HasColimitsOfShape J (Coalgebra F) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget F)

/-- If `C` has all colimits of size `(w, w')`, then `Coalgebra F` has all colimits of size
`(w, w')`. -/
scoped instance instHasColimitsOfSize (F : C ⥤ C) [HasColimitsOfSize.{w, w'} C] :
    HasColimitsOfSize.{w, w'} (Coalgebra F) :=
  hasColimits_of_hasColimits_createsColimits (forget F)

end Colimits

section Limits

variable {J : Type w} [Category.{w'} J] {F : C ⥤ C}

/-- Auxiliary cone over `(D ⋙ forget F) ⋙ F` with vertex `c.pt`. -/
@[expose, reducible]
def limitAuxCone {D : J ⥤ Coalgebra F} (c : Cone (D ⋙ forget F)) :
    Cone ((D ⋙ forget F) ⋙ F) :=
  { pt := c.pt
    π :=
      { app := fun j ↦ c.π.app j ≫ (D.obj j).str
        naturality := fun j j' α ↦ by
          have hw : c.π.app j ≫ (D ⋙ forget F).map α = c.π.app j' := c.w α
          dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
            Functor.const_obj_map, forget] at hw ⊢
          rw [Category.id_comp, ← hw, Category.assoc, ← (D.map α).h, Category.assoc] } }

@[simp]
theorem limitAuxCone_pt {D : J ⥤ Coalgebra F} (c : Cone (D ⋙ forget F)) :
    (limitAuxCone c).pt = c.pt := rfl

@[simp]
theorem limitAuxCone_π_app {D : J ⥤ Coalgebra F} (c : Cone (D ⋙ forget F)) (j : J) :
    (limitAuxCone c).π.app j = c.π.app j ≫ (D.obj j).str := rfl

/-- Lift a limit cone `c` for `D ⋙ forget F` preserved by `F` to a cone over `D` in
`Coalgebra F`. -/
@[expose, reducible]
noncomputable def coneOfPreserves {D : J ⥤ Coalgebra F} [PreservesLimit (D ⋙ forget F) F]
    (c : Cone (D ⋙ forget F)) (hc : IsLimit c) : Cone D :=
  { pt := { V := c.pt, str := (isLimitOfPreserves F hc).lift (limitAuxCone c) }
    π :=
      { app := fun j ↦
          { f := c.π.app j
            h := by
              have hfac : (isLimitOfPreserves F hc).lift (limitAuxCone c) ≫ F.map (c.π.app j) =
                  c.π.app j ≫ (D.obj j).str :=
                (isLimitOfPreserves F hc).fac (limitAuxCone c) j
              exact hfac }
        naturality := fun j j' α ↦ by
          ext
          exact (Category.id_comp _).trans (c.w α).symm } }

/-- Uniqueness of the coalgebra structure morphism on `c.pt` when `F.mapCone c` is a limit
cone. -/
theorem unique_str_of_isLimit {D : J ⥤ Coalgebra F} [PreservesLimit (D ⋙ forget F) F]
    (c : Cone (D ⋙ forget F)) (hc : IsLimit c) (str' : c.pt ⟶ F.obj c.pt)
    (hstr' : ∀ j : J, str' ≫ F.map (c.π.app j) = c.π.app j ≫ (D.obj j).str) :
    str' = (coneOfPreserves c hc).pt.str :=
  (isLimitOfPreserves F hc).uniq (limitAuxCone c) str' hstr'

/-- The lifted cone `coneOfPreserves c hc` is a limit cone in `Coalgebra F`. -/
@[expose]
noncomputable def isLimitConeOfPreserves {D : J ⥤ Coalgebra F} [PreservesLimit (D ⋙ forget F) F]
    (c : Cone (D ⋙ forget F)) (hc : IsLimit c) :
    IsLimit (coneOfPreserves c hc) where
  lift s :=
    let d : s.pt.V ⟶ c.pt := hc.lift ((forget F).mapCone s)
    { f := d
      h := by
        apply (isLimitOfPreserves F hc).hom_ext
        intro j
        let f : s.pt.V ⟶ (D.obj j).V := (s.π.app j).f
        let g : c.pt ⟶ (D.obj j).V := c.π.app j
        have hfac : d ≫ g = f :=
          hc.fac ((forget F).mapCone s) j
        have hpt : (isLimitOfPreserves F hc).lift (limitAuxCone c) ≫ F.map g =
            g ≫ (D.obj j).str :=
          (isLimitOfPreserves F hc).fac (limitAuxCone c) j
        have hh : s.pt.str ≫ F.map f = f ≫ (D.obj j).str :=
          (s.π.app j).h
        change (s.pt.str ≫ F.map d) ≫ F.map g = (d ≫ (coneOfPreserves c hc).pt.str) ≫ F.map g
        rw [Category.assoc, ← F.map_comp, hfac, hh, ← hfac, Category.assoc, ← hpt,
          Category.assoc] }
  fac s j := by
    ext
    exact hc.fac ((forget F).mapCone s) j
  uniq s m hm := by
    ext
    exact hc.uniq ((forget F).mapCone s) m.f fun j ↦ congrArg Hom.f (hm j)

/-- When `F` preserves the limit of `D ⋙ Coalgebra.forget F`, `Coalgebra.forget F` creates the
limit of `D`. -/
@[expose, instance_reducible]
noncomputable def createsLimitForget (F : C ⥤ C) (D : J ⥤ Coalgebra F)
    [PreservesLimit (D ⋙ forget F) F] : CreatesLimit D (forget F) :=
  createsLimitOfReflectsIso fun c hc ↦
    { liftedCone := coneOfPreserves c hc
      validLift := Cone.ext (Iso.refl _) fun j ↦ by
        dsimp only [Functor.mapCone_π_app, forget]
        exact (Category.id_comp (c.π.app j)).symm
      makesLimit := isLimitConeOfPreserves c hc }

/-- When `F` preserves limits of shape `J`, `Coalgebra.forget F` creates limits of shape `J`. -/
@[expose, instance_reducible]
noncomputable def createsLimitsOfShapeForget (F : C ⥤ C) (J : Type w) [Category.{w'} J]
    [PreservesLimitsOfShape J F] : CreatesLimitsOfShape J (forget F) where
  CreatesLimit {D} := createsLimitForget F D

/-- When `F` preserves all limits of size `(w, w')`, `Coalgebra.forget F` creates all limits of
size `(w, w')`. -/
@[expose, instance_reducible]
noncomputable def createsLimitsOfSizeForget (F : C ⥤ C) [PreservesLimitsOfSize.{w, w'} F] :
    CreatesLimitsOfSize.{w, w'} (forget F) where
  CreatesLimitsOfShape {J} _ := createsLimitsOfShapeForget F J

/-- If `C` has limits of shape `J` and `F` preserves limits of shape `J`, then `Coalgebra F` has
limits of shape `J`. -/
theorem hasLimitsOfShape_of_preservesLimitsOfShape (F : C ⥤ C)
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] [PreservesLimitsOfShape J F] :
    HasLimitsOfShape J (Coalgebra F) :=
  have : CreatesLimitsOfShape J (forget F) := createsLimitsOfShapeForget F J
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget F)

end Limits

end Coalgebra

namespace PointedCoalgebra

section Colimits

variable {J : Type w} [Category.{w'} J] {F : C ⥤ C} {I : C}

/-- Lift a colimit cocone `c` for `D ⋙ PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` to a
cocone over `D` in `PointedCoalgebra F I` whenever the basepoint compositions into `c.pt` agree
across all vertices of `J`. -/
@[expose, reducible]
noncomputable def coconeOfIsColimit [Nonempty J] {D : J ⥤ PointedCoalgebra F I}
    (c : Cocone (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
    (hc : IsColimit c)
    (hcompat : ∀ j₁ j₂ : J,
      (D.obj j₁).point ≫ c.ι.app j₁ = (D.obj j₂).point ≫ c.ι.app j₂) :
    Cocone D :=
  let j₀ : J := Classical.arbitrary J
  let liftedPt : PointedCoalgebra F I :=
    { V := c.pt
      str := hc.desc (Coalgebra.colimitAuxCocone (D := D ⋙ forget F I) c)
      point := (D.obj j₀).point ≫ c.ι.app j₀ }
  { pt := liftedPt
    ι :=
      { app := fun j ↦
          { f := c.ι.app j
            h := (hc.fac (Coalgebra.colimitAuxCocone (D := D ⋙ forget F I) c) j).symm
            point_comp := hcompat j j₀ }
        naturality := fun j j' α ↦ by
          ext
          exact (c.w α).trans (Category.comp_id _).symm } }

/-- The lifted cocone `coconeOfIsColimit c hc hcompat` is a colimit cocone in
`PointedCoalgebra F I`. -/
@[expose]
noncomputable def isColimitCoconeOfIsColimit [Nonempty J] {D : J ⥤ PointedCoalgebra F I}
    (c : Cocone (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
    (hc : IsColimit c)
    (hcompat : ∀ j₁ j₂ : J,
      (D.obj j₁).point ≫ c.ι.app j₁ = (D.obj j₂).point ≫ c.ι.app j₂) :
    IsColimit (coconeOfIsColimit c hc hcompat) :=
  let hcCoalg := Coalgebra.isColimitCoconeOfIsColimit (D := D ⋙ forget F I) c hc
  { desc := fun s ↦
      let dCoalg := hcCoalg.desc ((forget F I).mapCocone s)
      let d : c.pt ⟶ s.pt.V := dCoalg.f
      { f := d
        h := dCoalg.h
        point_comp := by
          let j₀ : J := Classical.arbitrary J
          let f : (D.obj j₀).V ⟶ c.pt := c.ι.app j₀
          let g : (D.obj j₀).V ⟶ s.pt.V := (s.ι.app j₀).f
          have hfac : f ≫ d = g :=
            congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
              (hcCoalg.fac ((forget F I).mapCocone s) j₀)
          have hs : (D.obj j₀).point ≫ g = s.pt.point :=
            (s.ι.app j₀).point_comp
          change ((D.obj j₀).point ≫ f) ≫ d = s.pt.point
          rw [Category.assoc, hfac, hs] }
    fac := fun s j ↦ by
      ext
      exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
        (hcCoalg.fac ((forget F I).mapCocone s) j)
    uniq := fun s m hm ↦ by
      ext
      exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
        (hcCoalg.uniq ((forget F I).mapCocone s) m.toHom fun j ↦ congrArg Hom.toHom (hm j)) }

/-- For any nonempty diagram `D : J ⥤ PointedCoalgebra F I` whose basepoint compositions agree on
every colimit cocone in `C`, `PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` creates the
colimit of `D`. -/
@[expose, instance_reducible]
noncomputable def createsColimitOfNonempty [Nonempty J]
    (D : J ⥤ PointedCoalgebra F I)
    (hcompat : ∀ (c : Cocone
        (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F)),
      IsColimit c → ∀ j₁ j₂ : J,
        (D.obj j₁).point ≫ c.ι.app j₁ = (D.obj j₂).point ≫ c.ι.app j₂) :
    CreatesColimit D (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := coconeOfIsColimit c hc (hcompat c hc)
      validLift := Cocone.ext (Iso.refl c.pt) fun j ↦ by
        change c.ι.app j ≫ 𝟙 c.pt = c.ι.app j
        exact Category.comp_id _
      makesColimit := isColimitCoconeOfIsColimit c hc (hcompat c hc) }

end Colimits

section ConnectedColimits

/-- For any connected diagram shape `J`, `PointedCoalgebra.forget F I ⋙ Coalgebra.forget F`
creates colimits of shape `J`. -/
noncomputable instance instCreatesColimitsOfShapeOfIsConnected (F : C ⥤ C) (I : C)
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesColimitsOfShape J
      (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) where
  CreatesColimit {D} :=
    createsColimitOfNonempty D fun c _ j₁ j₂ ↦
      constant_of_preserves_morphisms (J := J)
        (fun j : J ↦ ((D.obj j).point ≫ c.ι.app j : I ⟶ c.pt))
        (fun a b α ↦ by
          let ιb : (D.obj b).V ⟶ c.pt := c.ι.app b
          have hw : (D.map α).f ≫ ιb = c.ι.app a := c.w α
          rw [← hw, ← Category.assoc, (D.map α).point_comp])
        j₁ j₂

/-- For any connected diagram shape `J`, `PointedCoalgebra.forget F I` creates colimits of shape
`J`. -/
@[expose, instance_reducible]
noncomputable def createsColimitsOfShapeForget (F : C ⥤ C) (I : C)
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesColimitsOfShape J (forget F I) where
  CreatesColimit {D} :=
    createsColimitOfReflectsIso (F := forget F I) (K := D) fun c hc ↦ by
      have hcompat : ∀ j₁ j₂ : J,
          (D.obj j₁).point ≫ (c.ι.app j₁).f = (D.obj j₂).point ≫ (c.ι.app j₂).f :=
        constant_of_preserves_morphisms (J := J)
          (fun j : J ↦ ((D.obj j).point ≫ (c.ι.app j).f : I ⟶ c.pt.V))
          (fun a b α ↦ by
            let ιb : (D.obj b).V ⟶ c.pt.V := (c.ι.app b).f
            have hw : (D.map α).f ≫ ιb = (c.ι.app a).f :=
              congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f (c.w α)
            rw [← hw, ← Category.assoc, (D.map α).point_comp])
      let j₀ : J := Classical.arbitrary J
      let lifted : Cocone D :=
        { pt := { V := c.pt.V, str := c.pt.str, point := (D.obj j₀).point ≫ (c.ι.app j₀).f }
          ι :=
            { app := fun j ↦ { f := (c.ι.app j).f, h := (c.ι.app j).h, point_comp := hcompat j j₀ }
              naturality := fun j j' α ↦ by
                ext
                exact (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f (c.w α)).trans
                  (Category.comp_id _).symm } }
      refine
        { liftedCocone := lifted
          validLift := Cocone.ext (Iso.refl c.pt) fun j ↦ Category.comp_id (c.ι.app j)
          makesColimit :=
            { desc := fun s ↦
                let dCoalg := hc.desc ((forget F I).mapCocone s)
                let d : c.pt.V ⟶ s.pt.V := dCoalg.f
                { f := d
                  h := dCoalg.h
                  point_comp := by
                    let f : (D.obj j₀).V ⟶ c.pt.V := (c.ι.app j₀).f
                    let g : (D.obj j₀).V ⟶ s.pt.V := (s.ι.app j₀).f
                    have hfac : f ≫ d = g :=
                      congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
                        (hc.fac ((forget F I).mapCocone s) j₀)
                    have hs : (D.obj j₀).point ≫ g = s.pt.point :=
                      (s.ι.app j₀).point_comp
                    change ((D.obj j₀).point ≫ f) ≫ d = s.pt.point
                    rw [Category.assoc, hfac, hs] }
              fac := fun s j ↦ by
                ext
                exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
                  (hc.fac ((forget F I).mapCocone s) j)
              uniq := fun s m hm ↦ by
                ext
                exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
                  (hc.uniq ((forget F I).mapCocone s) m.toHom
                    fun j ↦ congrArg Hom.toHom (hm j)) } }

/-- If `C` has colimits of connected shape `J`, then `PointedCoalgebra F I` has colimits of shape
`J`. -/
instance instHasColimitsOfShapeOfIsConnected (F : C ⥤ C) (I : C)
    (J : Type w) [Category.{w'} J] [IsConnected J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J (PointedCoalgebra F I) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F)

/-- If `C` has wide pushouts of index size `w`, then `PointedCoalgebra F I` has wide pushouts of
index size `w` (as an immediate corollary of `instHasColimitsOfShapeOfIsConnected`). -/
theorem hasWidePushouts (F : C ⥤ C) (I : C) [HasWidePushouts.{w} C] :
    HasWidePushouts.{w} (PointedCoalgebra F I) :=
  fun _ ↦ inferInstance

/-- If `C` has binary pushouts, then `PointedCoalgebra F I` has binary pushouts (as an immediate
corollary of `instHasColimitsOfShapeOfIsConnected`). -/
theorem hasPushouts (F : C ⥤ C) (I : C) [HasPushouts C] :
    HasPushouts (PointedCoalgebra F I) :=
  inferInstance

/-- If `C` has coequalizers, then `PointedCoalgebra F I` has coequalizers (as an immediate
corollary of `instHasColimitsOfShapeOfIsConnected`). -/
theorem hasCoequalizers (F : C ⥤ C) (I : C) [HasCoequalizers C] :
    HasCoequalizers (PointedCoalgebra F I) :=
  inferInstance

end ConnectedColimits

section Limits

variable {J : Type w} [Category.{w'} J] {F : C ⥤ C} {I : C}

/-- Cone over `D ⋙ forget F I ⋙ Coalgebra.forget F` with vertex `I` and projections
`(D.obj j).point`. -/
@[expose, reducible]
def pointCone (D : J ⥤ PointedCoalgebra F I) :
    Cone (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) :=
  { pt := I
    π :=
      { app := fun j ↦ (D.obj j).point
        naturality := fun j j' α ↦ by
          change 𝟙 I ≫ (D.obj j').point = (D.obj j).point ≫ (D.map α).f
          rw [Category.id_comp, (D.map α).point_comp] } }

@[simp]
theorem pointCone_pt (D : J ⥤ PointedCoalgebra F I) :
    (pointCone D).pt = I := rfl

@[simp]
theorem pointCone_π_app (D : J ⥤ PointedCoalgebra F I) (j : J) :
    (pointCone D).π.app j = (D.obj j).point := rfl

/-- Lift a limit cone `t` for `D ⋙ forget F I ⋙ Coalgebra.forget F` preserved by `F` to a cone
over `D` in `PointedCoalgebra F I`, inducing the unique basepoint via `t.lift`. -/
@[expose, reducible]
noncomputable def coneOfPreserves {D : J ⥤ PointedCoalgebra F I}
    [PreservesLimit
      (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) F]
    (t : Cone (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
    (ht : IsLimit t) : Cone D :=
  have :
      PreservesLimit
        ((D ⋙ forget F I) ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) F := ‹_›
  let liftedPt : PointedCoalgebra F I :=
    { V := t.pt
      str := (isLimitOfPreserves F ht).lift (Coalgebra.limitAuxCone (D := D ⋙ forget F I) t)
      point := ht.lift (pointCone D) }
  { pt := liftedPt
    π :=
      { app := fun j ↦
          { f := t.π.app j
            h := (isLimitOfPreserves F ht).fac (Coalgebra.limitAuxCone (D := D ⋙ forget F I) t) j
            point_comp := ht.fac (pointCone D) j }
        naturality := fun j j' α ↦ by
          ext
          exact (Category.id_comp _).trans (t.w α).symm } }

/-- The lifted cone `coneOfPreserves t ht` is a limit cone in `PointedCoalgebra F I`. -/
@[expose]
noncomputable def isLimitConeOfPreserves {D : J ⥤ PointedCoalgebra F I}
    [PreservesLimit
      (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) F]
    (t : Cone (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
    (ht : IsLimit t) :
    IsLimit (coneOfPreserves t ht) :=
  have :
      PreservesLimit
        ((D ⋙ forget F I) ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) F := ‹_›
  let htCoalg := Coalgebra.isLimitConeOfPreserves (D := D ⋙ forget F I) t ht
  { lift := fun s ↦
      let uCoalg := htCoalg.lift ((forget F I).mapCone s)
      let u : s.pt.V ⟶ t.pt := uCoalg.f
      { f := u
        h := uCoalg.h
        point_comp := by
          apply ht.hom_ext
          intro j
          let g : t.pt ⟶ (D.obj j).V := t.π.app j
          let f : s.pt.V ⟶ (D.obj j).V := (s.π.app j).f
          have hfac : u ≫ g = f :=
            congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
              (htCoalg.fac ((forget F I).mapCone s) j)
          have hpt : ht.lift (pointCone D) ≫ g = (D.obj j).point :=
            ht.fac (pointCone D) j
          have hs : s.pt.point ≫ f = (D.obj j).point :=
            (s.π.app j).point_comp
          change (s.pt.point ≫ u) ≫ g = ht.lift (pointCone D) ≫ g
          rw [Category.assoc, hfac, hs, ← hpt] }
    fac := fun s j ↦ by
      ext
      exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
        (htCoalg.fac ((forget F I).mapCone s) j)
    uniq := fun s m hm ↦ by
      ext
      exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
        (htCoalg.uniq ((forget F I).mapCone s) m.toHom fun j ↦ congrArg Hom.toHom (hm j)) }

/-- When `F` preserves the limit of `D ⋙ PointedCoalgebra.forget F I ⋙ Coalgebra.forget F`,
`PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` creates the limit of `D`. -/
@[expose, instance_reducible]
noncomputable def createsLimitForget (F : C ⥤ C) (I : C) (D : J ⥤ PointedCoalgebra F I)
    [PreservesLimit
      (D ⋙ forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) F] :
    CreatesLimit D (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) :=
  createsLimitOfReflectsIso fun t ht ↦
    { liftedCone := coneOfPreserves t ht
      validLift := Cone.ext (Iso.refl t.pt) fun j ↦ by
        change t.π.app j = 𝟙 t.pt ≫ t.π.app j
        exact (Category.id_comp _).symm
      makesLimit := isLimitConeOfPreserves t ht }

end Limits

section ShapeLimits

/-- When `F` preserves limits of shape `J`, `PointedCoalgebra.forget F I ⋙ Coalgebra.forget F`
creates limits of shape `J` (for arbitrary `J`, including empty and disconnected shapes). -/
@[expose, instance_reducible]
noncomputable def createsLimitsOfShapeForget (F : C ⥤ C) (I : C)
    (J : Type w) [Category.{w'} J] [PreservesLimitsOfShape J F] :
    CreatesLimitsOfShape J
      (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) where
  CreatesLimit {D} := createsLimitForget F I D

/-- When `F` preserves all limits of size `(w, w')`,
`PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` creates all limits of size `(w, w')`. -/
@[expose, instance_reducible]
noncomputable def createsLimitsOfSizeForget (F : C ⥤ C) (I : C)
    [PreservesLimitsOfSize.{w, w'} F] :
    CreatesLimitsOfSize.{w, w'}
      (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) where
  CreatesLimitsOfShape {J} _ := createsLimitsOfShapeForget F I J

/-- When `C` has limits of shape `J` and `F` preserves limits of shape `J`,
`PointedCoalgebra.forget F I : PointedCoalgebra F I ⥤ Coalgebra F` creates limits of shape `J`. -/
@[expose, instance_reducible]
noncomputable def createsLimitsOfShapeForgetToCoalgebra (F : C ⥤ C) (I : C)
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] [PreservesLimitsOfShape J F] :
    CreatesLimitsOfShape J (forget F I) where
  CreatesLimit {D} :=
    have : CreatesLimitsOfShape J (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) :=
      Coalgebra.createsLimitsOfShapeForget F J
    have : PreservesLimitsOfShape J (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) :=
      inferInstance
    createsLimitOfReflectsIso fun c hc ↦ by
      let hcC : IsLimit ((_root_.CategoryTheory.Endofunctor.Coalgebra.forget F).mapCone c) :=
        isLimitOfPreserves (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) hc
      let lifted : Cone D :=
        { pt := { V := c.pt.V, str := c.pt.str, point := hcC.lift (pointCone D) }
          π :=
            { app := fun j ↦
                { f := (c.π.app j).f
                  h := (c.π.app j).h
                  point_comp := hcC.fac (pointCone D) j }
              naturality := fun j j' α ↦ by
                have hw : (c.π.app j).f ≫ (D.map α).f = (c.π.app j').f :=
                  congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f (c.w α)
                ext
                change 𝟙 _ ≫ (c.π.app j').f = (c.π.app j).f ≫ (D.map α).f
                exact (Category.id_comp _).trans hw.symm } }
      refine
        { liftedCone := lifted
          validLift := Cone.ext (Iso.refl c.pt) fun j ↦ (Category.id_comp (c.π.app j)).symm
          makesLimit :=
            { lift := fun s ↦
                let uCoalg := hc.lift ((forget F I).mapCone s)
                let u : s.pt.V ⟶ c.pt.V := uCoalg.f
                { f := u
                  h := uCoalg.h
                  point_comp := by
                    apply hcC.hom_ext
                    intro j
                    let g : c.pt.V ⟶ (D.obj j).V := (c.π.app j).f
                    let f : s.pt.V ⟶ (D.obj j).V := (s.π.app j).f
                    have hfac : u ≫ g = f :=
                      congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
                        (hc.fac ((forget F I).mapCone s) j)
                    have hmap : hcC.lift (pointCone D) ≫ g = (D.obj j).point :=
                      hcC.fac (pointCone D) j
                    have hpts : s.pt.point ≫ f = (D.obj j).point :=
                      (s.π.app j).point_comp
                    change (s.pt.point ≫ u) ≫ g = hcC.lift (pointCone D) ≫ g
                    rw [Category.assoc, hfac, hpts, ← hmap] }
              fac := fun s j ↦ by
                ext
                exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
                  (hc.fac ((forget F I).mapCone s) j)
              uniq := fun s m hm ↦ by
                ext
                exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f
                  (hc.uniq ((forget F I).mapCone s) m.toHom
                    fun j ↦ congrArg Hom.toHom (hm j)) } }

/-- If `C` has limits of shape `J` and `F` preserves limits of shape `J`, then
`PointedCoalgebra F I` has limits of shape `J`. -/
theorem hasLimitsOfShape_of_preservesLimitsOfShape (F : C ⥤ C) (I : C)
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] [PreservesLimitsOfShape J F] :
    HasLimitsOfShape J (PointedCoalgebra F I) :=
  have : CreatesLimitsOfShape J
      (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F) :=
    createsLimitsOfShapeForget F I J
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
    (forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F)

end ShapeLimits

end PointedCoalgebra

end Endofunctor

end ColimitsAndLimits

section ConcreteExamples

universe w' w

namespace Endofunctor

open ConcreteCategory

/-- For any connected diagram shape `J`, `mooreAutomatonFunctor` preserves limits of shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeMooreAutomatonFunctor
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J mooreAutomatonFunctor where
  preservesLimit {K} :=
    { preserves := fun {c} hc ↦ by
        rw [Types.isLimit_iff_bijective_sectionOfCone]
        have hbij : (Types.sectionOfCone c).Bijective :=
          (Types.isLimit_iff_bijective_sectionOfCone c).mp ⟨hc⟩
        refine ⟨fun ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ h ↦ ?_, fun s ↦ ?_⟩
        · have hval : ∀ j : J,
              (b₁, fun i ↦ c.π.app j (f₁ i)) = (b₂, fun i ↦ c.π.app j (f₂ i)) :=
            fun j ↦ congrFun (congrArg Subtype.val h) j
          let j₀ : J := Classical.arbitrary J
          have hb : b₁ = b₂ :=
            congrArg (fun p : Bool × (Bool → K.obj j₀) ↦ p.1) (hval j₀)
          have hf : f₁ = f₂ := funext fun i ↦ hbij.1 <| Subtype.ext <| funext fun j ↦
            congrFun (congrArg (fun p : Bool × (Bool → K.obj j) ↦ p.2) (hval j)) i
          exact Prod.ext hb hf
        · let j₀ : J := Classical.arbitrary J
          have hconst : ∀ j : J, (s.1 j).1 = (s.1 j₀).1 := fun j ↦
            constant_of_preserves_morphisms (fun x ↦ (s.1 x).1)
              (fun j₁ j₂ α ↦
                congrArg (fun p : Bool × (Bool → K.obj j₂) ↦ p.1) (s.2 α))
              j j₀
          have hsec : ∀ i : Bool, (fun j : J ↦ (s.1 j).2 i) ∈ K.sections :=
            fun i j₁ j₂ α ↦
              congrFun (congrArg (fun p : Bool × (Bool → K.obj j₂) ↦ p.2) (s.2 α)) i
          choose f hf using fun i ↦ hbij.2 ⟨fun j ↦ (s.1 j).2 i, hsec i⟩
          refine ⟨((s.1 j₀).1, f), Subtype.ext <| funext fun j ↦ Prod.ext (hconst j).symm ?_⟩
          funext i
          exact congrFun (congrArg Subtype.val (hf i)) j }

/-- `mooreAutomatonFunctor` does not preserve terminal objects (empty products). -/
theorem not_preservesLimitsOfShape_discretePEmpty_mooreAutomatonFunctor :
    ¬ PreservesLimitsOfShape (Discrete PEmpty.{1}) mooreAutomatonFunctor := by
  intro _
  let K : Discrete PEmpty.{1} ⥤ Type :=
    { obj := fun j ↦ PEmpty.elim j.as, map := fun {j} ↦ PEmpty.elim j.as }
  let t : Cone K := { pt := PUnit, π := { app := fun j ↦ PEmpty.elim j.as } }
  have ht : IsLimit t :=
    { lift := fun _ ↦ ↾fun _ ↦ PUnit.unit
      fac := fun _ j ↦ PEmpty.elim j.as
      uniq := fun _ _ _ ↦ rfl }
  have hmap : IsLimit (mooreAutomatonFunctor.mapCone t) := isLimitOfPreserves _ ht
  let s : Cone (K ⋙ mooreAutomatonFunctor) :=
    { pt := PUnit, π := { app := fun j ↦ PEmpty.elim j.as } }
  have htrue : hmap.lift s PUnit.unit = (true, fun _ ↦ PUnit.unit) :=
    (types_congr_hom (hmap.uniq s (↾fun _ ↦ (true, fun _ ↦ PUnit.unit))
      fun j ↦ PEmpty.elim j.as) PUnit.unit).symm
  have hfalse : hmap.lift s PUnit.unit = (false, fun _ ↦ PUnit.unit) :=
    (types_congr_hom (hmap.uniq s (↾fun _ ↦ (false, fun _ ↦ PUnit.unit))
      fun j ↦ PEmpty.elim j.as) PUnit.unit).symm
  exact Bool.noConfusion
    (congrArg (fun p : Bool × (Bool → PUnit) ↦ p.1) (htrue.symm.trans hfalse))

/-- Single-state deterministic Moore automaton on `Unit` with constant output `false`. -/
@[expose]
def unitConstFalsePointedCoalgebra : PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Unit
  str := TypeCat.ofHom fun _ ↦ (false, fun _ ↦ ())
  point := TypeCat.ofHom fun _ ↦ ()

/-- Two-state deterministic Moore automaton pointed at `false` with constant output `false`. -/
@[expose]
def boolConstFalsePointedCoalgebra : PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Bool
  str := TypeCat.ofHom fun _ ↦ (false, fun _ ↦ false)
  point := TypeCat.ofHom fun _ ↦ false

/-- Idempotent endomorphism on `boolConstFalsePointedCoalgebra`. -/
@[expose]
def constFalseIdemHom :
    boolConstFalsePointedCoalgebra ⟶ boolConstFalsePointedCoalgebra where
  f := TypeCat.ofHom fun _ ↦ false
  h := rfl
  point_comp := rfl

-- Concrete colimit creation example in `PointedCoalgebra mooreAutomatonFunctor Unit`.
example :
    have : HasCoequalizers (PointedCoalgebra mooreAutomatonFunctor Unit) :=
      have : HasCoequalizers Type := Types.hasColimitsOfShape (J := WalkingParallelPair)
      PointedCoalgebra.hasCoequalizers mooreAutomatonFunctor Unit
    HasCoequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom ∧
      Nonempty (coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom ≅
        unitConstFalsePointedCoalgebra) := by
  have : HasCoequalizers (PointedCoalgebra mooreAutomatonFunctor Unit) :=
    have : HasCoequalizers Type := Types.hasColimitsOfShape (J := WalkingParallelPair)
    PointedCoalgebra.hasCoequalizers mooreAutomatonFunctor Unit
  have hhas : HasCoequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom :=
    inferInstance
  let toUnit : boolConstFalsePointedCoalgebra ⟶ unitConstFalsePointedCoalgebra :=
    { f := TypeCat.ofHom fun _ ↦ (), h := rfl, point_comp := rfl }
  let φ : coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom ⟶
      unitConstFalsePointedCoalgebra := coequalizer.desc toUnit rfl
  let π := coequalizer.π (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom
  let ψ : unitConstFalsePointedCoalgebra ⟶
      coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom :=
    { f := TypeCat.ofHom fun _ ↦ π.f false
      h := by
        ext ⟨⟩
        have hπ : mooreAutomatonFunctor.map π.f (boolConstFalsePointedCoalgebra.str false) =
            (coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom).str
              (π.f false) :=
          types_congr_hom π.h false
        change (false, fun _ ↦ π.f false) =
          (coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom).str (π.f false)
          at hπ ⊢
        exact hπ
      point_comp := by
        ext ⟨⟩
        have hπ : π.f (boolConstFalsePointedCoalgebra.point ()) =
            (coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom).point () :=
          types_congr_hom π.point_comp ()
        change π.f (boolConstFalsePointedCoalgebra.point ()) =
          (coequalizer (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom).point ()
        exact hπ }
  refine ⟨hhas, ⟨{ hom := φ, inv := ψ, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · apply coequalizer.hom_ext
    ext b
    cases b
    · rfl
    · have hcond : (𝟙 boolConstFalsePointedCoalgebra ≫ π).f true =
          (constFalseIdemHom ≫ π).f true :=
        types_congr_hom (congrArg (fun k : boolConstFalsePointedCoalgebra ⟶ _ ↦ k.f)
          (coequalizer.condition (𝟙 boolConstFalsePointedCoalgebra) constFalseIdemHom)) true
      exact hcond.symm
  · ext ⟨⟩; rfl

/-- The connectedness hypothesis in `PointedCoalgebra.instCreatesColimitsOfShapeOfIsConnected`
cannot be dropped: for `F = 𝟭 Type` and `I = Unit`, the forgetful functor
`PointedCoalgebra (𝟭 Type) Unit ⥤ Type` does not create binary coproducts. -/
theorem not_createsColimitsOfShape_walkingPair_pointedCoalgebra :
    IsEmpty (CreatesColimitsOfShape (Discrete WalkingPair)
      (PointedCoalgebra.forget (𝟭 Type) Unit ⋙
        _root_.CategoryTheory.Endofunctor.Coalgebra.forget (𝟭 Type))) := by
  refine ⟨fun _ ↦ ?_⟩
  let V₀ : PointedCoalgebra (𝟭 Type) Unit := ⟨⟨Bool, 𝟙 Bool⟩, TypeCat.ofHom fun _ ↦ false⟩
  let V₁ : PointedCoalgebra (𝟭 Type) Unit := ⟨⟨Bool, 𝟙 Bool⟩, TypeCat.ofHom fun _ ↦ true⟩
  let D : Discrete WalkingPair ⥤ PointedCoalgebra (𝟭 Type) Unit :=
    Discrete.functor fun p ↦ match p with | .left => V₀ | .right => V₁
  let U := PointedCoalgebra.forget (𝟭 Type) Unit ⋙
    _root_.CategoryTheory.Endofunctor.Coalgebra.forget (𝟭 Type)
  let c : Cocone (D ⋙ U) :=
    { pt := Bool ⊕ Bool
      ι :=
        { app := fun ⟨p⟩ ↦ match p with
            | .left => TypeCat.ofHom Sum.inl
            | .right => TypeCat.ofHom Sum.inr
          naturality := fun ⟨p⟩ ⟨q⟩ ⟨hpq⟩ ↦ by cases p <;> cases q <;> simp at hpq ⊢ } }
  have hc : IsColimit c :=
    { desc := fun s ↦ TypeCat.ofHom (Sum.elim (s.ι.app ⟨.left⟩) (s.ι.app ⟨.right⟩))
      fac := fun s ⟨p⟩ ↦ by cases p <;> rfl
      uniq := fun s m hm ↦ by
        ext x; rcases x with b | b
        · exact types_congr_hom (hm ⟨.left⟩) b
        · exact types_congr_hom (hm ⟨.right⟩) b }
  let lift := CreatesColimit.lifts (K := D) (F := U) c hc
  let e : lift.liftedCocone.pt.V ⟶ Bool ⊕ Bool := lift.validLift.hom.hom
  have hL : e (lift.liftedCocone.pt.point ()) = Sum.inl false := by
    have hptL : (lift.liftedCocone.ι.app ⟨.left⟩).f false = lift.liftedCocone.pt.point () :=
      types_congr_hom (lift.liftedCocone.ι.app ⟨.left⟩).point_comp ()
    have hvalL := types_congr_hom (lift.validLift.hom.w ⟨.left⟩) false
    change e ((lift.liftedCocone.ι.app ⟨.left⟩).f false) = Sum.inl false at hvalL
    rwa [hptL] at hvalL
  have hR : e (lift.liftedCocone.pt.point ()) = Sum.inr true := by
    have hptR : (lift.liftedCocone.ι.app ⟨.right⟩).f true = lift.liftedCocone.pt.point () :=
      types_congr_hom (lift.liftedCocone.ι.app ⟨.right⟩).point_comp ()
    have hvalR := types_congr_hom (lift.validLift.hom.w ⟨.right⟩) true
    change e ((lift.liftedCocone.ι.app ⟨.right⟩).f true) = Sum.inr true at hvalR
    rwa [hptR] at hvalR
  have hfalse : (Sum.inl false : Bool ⊕ Bool) = Sum.inr true := hL.symm.trans hR
  cases hfalse

end Endofunctor

end ConcreteExamples

end PaperLib.CategoryTheory
