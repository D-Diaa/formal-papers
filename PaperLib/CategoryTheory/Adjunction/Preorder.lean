/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Category.Preord
public import Mathlib.Order.Fin.Basic

/-!
# Arrow-Reachability Preorders, Preorder Reflections, and Thin Categories

Every preordered type `(P, ≤)` carries a canonical small thin category structure
(`Preorder.smallCategory`) in which a morphism `x ⟶ y` exists if and only if `x ≤ y`, and functors
between preorders correspond bijectively to monotone maps (`OrderHom.equivFunctor`). Conversely, any
category `C` admits a universal reflection onto its arrow-reachability preorder `HomPreorder C`.
All results are proved under standard Lean axioms.

This module develops:
1. **Arrow-reachability preorder and reflection functor** (`HomPreorder`, `toHomPreorder`): wraps
   the object type of `C` with `x ≤ y ↔ Nonempty (x.as ⟶ y.as)` without colliding with
   `Category.{v} C`, together with the canonical quotient functor
   `toHomPreorder C : C ⥤ HomPreorder C`.
2. **Universal property and reflectivity of `Preord` in `Cat`**: `toHomPreorder C` is bijective on
   objects, full, and essentially surjective; precomposition gives `(HomPreorder C →o P) ≃ (C ⥤ P)`
   (`HomPreorder.orderHomEquivFunctor`) and `(HomPreorder C →o P) ≌ (C ⥤ P)`
   (`HomPreorder.orderHomEquivalenceFunctor`). Functoriality (`Functor.mapHomPreorder`) and natural
   transformations (`NatTrans.mapHomPreorder_le`) yield `Cat.toPreord` and `Cat.toPreordAdj`,
   exhibiting `Preord.{u}` as a full reflective subcategory of `Cat.{u, u}` with counit
   order-isomorphism `HomPreorder.orderIsoSelf`.
3. **Characterizations of thin categories**: equivalence invariance (`Equivalence.isThin_iff`) and
   five-way equivalence (`isThin_tfae`) between `Quiver.IsThin C`, faithfulness and categorical
   equivalence of `toHomPreorder C`, invertibility of `Cat.toPreordAdj.unit.app (Cat.of C)`, and
   membership in `preordToCat.essImage`, together with `[Nontrivial]` positive and negative
   witnesses.
4. **Compatibility with duality, products, and connected components**: order-isomorphisms
   `HomPreorder.opOrderIso` and `HomPreorder.prodOrderIso`, the component bijection
   `HomPreorder.connectedComponentsEquiv`, and `Cat.toPreordConnectedComponentsIso`.

## Main definitions

- `PaperLib.CategoryTheory.HomPreorder`, `PaperLib.CategoryTheory.HomPreorder.equiv`,
  `PaperLib.CategoryTheory.HomPreorder.instPreorder`, `PaperLib.CategoryTheory.toHomPreorder`
- `PaperLib.CategoryTheory.HomPreorder.liftOrderHom`,
  `PaperLib.CategoryTheory.HomPreorder.orderHomEquivFunctor`,
  `PaperLib.CategoryTheory.HomPreorder.orderHomEquivalenceFunctor`,
  `PaperLib.CategoryTheory.Functor.mapHomPreorder`,
  `PaperLib.CategoryTheory.Cat.toPreord`, `PaperLib.CategoryTheory.Cat.toPreordAdj`,
  `PaperLib.CategoryTheory.instReflectivePreordToCat`,
  `PaperLib.CategoryTheory.HomPreorder.orderIsoSelf`
- `PaperLib.CategoryTheory.HomPreorder.opOrderIso`,
  `PaperLib.CategoryTheory.HomPreorder.prodOrderIso`,
  `PaperLib.CategoryTheory.HomPreorder.connectedComponentsEquiv`,
  `PaperLib.CategoryTheory.Cat.toPreordConnectedComponentsIso`

## Main results

- `PaperLib.CategoryTheory.HomPreorder.le_iff`,
  `PaperLib.CategoryTheory.NatTrans.mapHomPreorder_le`
- `PaperLib.CategoryTheory.Equivalence.isThin_iff`,
  `PaperLib.CategoryTheory.toHomPreorder_faithful_iff_isThin`,
  `PaperLib.CategoryTheory.toHomPreorder_isEquivalence_iff_isThin`,
  `PaperLib.CategoryTheory.isIso_toPreordAdj_unit_app_iff_isThin`,
  `PaperLib.CategoryTheory.preordToCat_essImage_iff_isThin`,
  `PaperLib.CategoryTheory.isThin_tfae`
- `PaperLib.CategoryTheory.preordToCat_essImage_fin_two`,
  `PaperLib.CategoryTheory.not_isThin_walkingParallelPair`,
  `PaperLib.CategoryTheory.not_preordToCat_essImage_walkingParallelPair`

## References

* [S. Mac Lane, *Categories for the Working Mathematician*][maclane1971] (1971), Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, doi:10.1007/978-1-4612-9839-7.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics and its Applications 50, Cambridge University Press,
  doi:10.1017/cbo9780511525858, ISBN 0-521-44178-1.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, ISBN 048680903X.

## Tags

preorder, thin category, reflective subcategory, adjunction, connected components
-/

public section

universe w v v₁ v₂ u u₁ u₂

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

/-! ### 1. Arrow-Reachability Preorder and Reflection Functor -/

/-- Type wrapper equipping the objects of a category `C` with the arrow-reachability preorder
`x ≤ y ↔ Nonempty (x.as ⟶ y.as)`, keeping its induced `Preorder.smallCategory` instance separate
from `Category.{v} C`. -/
@[ext]
structure HomPreorder (C : Type u) : Type u where
  /-- Wrap an object of `C` as an element of `HomPreorder C`. -/
  of ::
  /-- Unwrap an element of `HomPreorder C` to the underlying object of `C`. -/
  as : C

namespace HomPreorder

/-- Wrapping the underlying object `x.as` recovers `x`. -/
@[simp, grind =]
theorem of_as {C : Type u} (x : HomPreorder C) : of x.as = x := rfl

/-- Unwrapping `HomPreorder.of X` recovers `X`. -/
@[simp]
theorem as_of {C : Type u} (X : C) : (of X).as = X := rfl

/-- Canonical bijection between a type `C` and its wrapper `HomPreorder C`. -/
@[expose]
def equiv (C : Type u) : C ≃ HomPreorder C where
  toFun := of
  invFun := as
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `HomPreorder.equiv`. -/
theorem equiv_def (C : Type u) : equiv C = ⟨of, as, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward application of `HomPreorder.equiv C`. -/
@[simp, grind =]
theorem equiv_apply {C : Type u} (X : C) : equiv C X = of X := rfl

/-- Inverse application of `HomPreorder.equiv C`. -/
@[simp, grind =]
theorem equiv_symm_apply {C : Type u} (x : HomPreorder C) : (equiv C).symm x = x.as := rfl

/-- `HomPreorder C` inherits an `Inhabited` instance from `C`. -/
instance instInhabited (C : Type u) [Inhabited C] : Inhabited (HomPreorder C) :=
  ⟨of default⟩

/-- The underlying object of `default : HomPreorder C` is `default : C`. -/
@[simp]
theorem default_as (C : Type u) [Inhabited C] : (default : HomPreorder C).as = default := rfl

/-- `HomPreorder C` inherits nonemptiness from `C`. -/
instance instNonempty (C : Type u) [Nonempty C] : Nonempty (HomPreorder C) :=
  (equiv C).symm.nonempty_congr.mpr inferInstance

/-- `HomPreorder C` inherits nontriviality from `C`. -/
instance instNontrivial (C : Type u) [Nontrivial C] : Nontrivial (HomPreorder C) :=
  (equiv C).symm.nontrivial

/-- The arrow-reachability preorder on `HomPreorder C`: `x ≤ y` holds if and only if there exists
at least one morphism `x.as ⟶ y.as` in `C`. Reflexivity is witnessed by `𝟙 x.as` and transitivity
by categorical composition `f ≫ g`. -/
instance instPreorder (C : Type u) [Category.{v} C] : Preorder (HomPreorder C) where
  le x y := Nonempty (x.as ⟶ y.as)
  le_refl x := ⟨𝟙 x.as⟩
  le_trans := fun _ _ _ ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

section Category

variable {C : Type u} [Category.{v} C]

/-- Arrow-reachability inequality in `HomPreorder C`: `x ≤ y` holds if and only if there exists a
morphism `x.as ⟶ y.as` in `C`. -/
@[simp, grind =]
theorem le_iff {x y : HomPreorder C} : x ≤ y ↔ Nonempty (x.as ⟶ y.as) := Iff.rfl

/-- Unpacked arrow-reachability inequality between wrapped objects of `C`. -/
@[grind =]
theorem of_le_of_iff {X Y : C} : of X ≤ of Y ↔ Nonempty (X ⟶ Y) := Iff.rfl

/-- Strict inequality in `HomPreorder C` holds if and only if there exists a morphism `x.as ⟶ y.as`
and no reverse morphism `y.as ⟶ x.as`. -/
@[grind =]
theorem lt_iff {x y : HomPreorder C} :
    x < y ↔ Nonempty (x.as ⟶ y.as) ∧ IsEmpty (y.as ⟶ x.as) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff, not_nonempty_iff]

/-- Unpacked strict arrow-reachability inequality between wrapped objects of `C`. -/
@[grind =]
theorem of_lt_of_iff {X Y : C} :
    of X < of Y ↔ Nonempty (X ⟶ Y) ∧ IsEmpty (Y ⟶ X) := lt_iff

/-- Mutual reachability in `HomPreorder C` holds if and only if morphisms exist in both
directions. -/
@[grind =]
theorem antisymmRel_iff {x y : HomPreorder C} :
    AntisymmRel (· ≤ ·) x y ↔ Nonempty (x.as ⟶ y.as) ∧ Nonempty (y.as ⟶ x.as) := Iff.rfl

end Category

end HomPreorder

/-- The canonical preorder reflection functor `q_C : C ⥤ HomPreorder C`, acting as `HomPreorder.of`
on objects and sending every morphism `f : X ⟶ Y` to the unique arrow `homOfLE ⟨f⟩`. -/
@[expose, simps (attr := grind =)]
def toHomPreorder (C : Type u) [Category.{v} C] : C ⥤ HomPreorder C where
  obj := HomPreorder.of
  map f := homOfLE ⟨f⟩

/-- Definitional formula for `PaperLib.CategoryTheory.toHomPreorder`. -/
theorem toHomPreorder_def (C : Type u) [Category.{v} C] :
    toHomPreorder C = { obj := HomPreorder.of, map := fun f ↦ homOfLE ⟨f⟩ } := rfl

/-! ### 2. Universal Property and Reflectivity of Preorders in Categories -/

section UniversalProperty

variable (C : Type u) [Category.{v} C]

/-- The reflection functor `toHomPreorder C : C ⥤ HomPreorder C` is bijective on objects. -/
theorem toHomPreorder_obj_bijective : Function.Bijective (toHomPreorder C).obj :=
  (HomPreorder.equiv C).bijective

/-- The reflection functor `toHomPreorder C : C ⥤ HomPreorder C` is full: every inequality
`x ≤ y` in `HomPreorder C` is witnessed by some morphism `x.as ⟶ y.as` in `C`. -/
instance instFullToHomPreorder : (toHomPreorder C).Full where
  map_surjective h :=
    let ⟨f⟩ := HomPreorder.le_iff.mp (leOfHom h)
    ⟨f, Subsingleton.elim _ _⟩

/-- The reflection functor `toHomPreorder C : C ⥤ HomPreorder C` is essentially surjective. -/
instance instEssSurjToHomPreorder : (toHomPreorder C).EssSurj where
  mem_essImage y := ⟨y.as, ⟨Iso.refl y⟩⟩

namespace HomPreorder

/-- The monotone map `HomPreorder C →o P` descended from a functor `F : C ⥤ P` into a preordered
type `P`. -/
@[expose]
def liftOrderHom {C : Type u} [Category.{v} C] {P : Type w} [Preorder P] (F : C ⥤ P) :
    HomPreorder C →o P where
  toFun x := F.obj x.as
  monotone' := fun _ _ ⟨f⟩ ↦ leOfHom (F.map f)

/-- Definitional formula for `HomPreorder.liftOrderHom`. -/
theorem liftOrderHom_def {C : Type u} [Category.{v} C] {P : Type w} [Preorder P] (F : C ⥤ P) :
    liftOrderHom F = ⟨fun x ↦ F.obj x.as, fun _ _ ⟨f⟩ ↦ leOfHom (F.map f)⟩ := rfl

/-- Evaluation of `HomPreorder.liftOrderHom F` at `x`. -/
@[simp, grind =]
theorem liftOrderHom_apply {C : Type u} [Category.{v} C] {P : Type w} [Preorder P]
    (F : C ⥤ P) (x : HomPreorder C) :
    liftOrderHom F x = F.obj x.as := rfl

/-- Universal property of `HomPreorder C`: precomposition with `toHomPreorder C` defines a bijection
between monotone maps `HomPreorder C →o P` and functors `C ⥤ P` for any preordered type `P`. -/
@[expose]
def orderHomEquivFunctor (C : Type u) [Category.{v} C] (P : Type w) [Preorder P] :
    (HomPreorder C →o P) ≃ (C ⥤ P) where
  toFun g := toHomPreorder C ⋙ g.toFunctor
  invFun := liftOrderHom
  left_inv _ := OrderHom.ext _ _ (funext fun _ ↦ rfl)
  right_inv _ := _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Definitional formula for `HomPreorder.orderHomEquivFunctor`. -/
theorem orderHomEquivFunctor_def (P : Type w) [Preorder P] :
    orderHomEquivFunctor C P =
      { toFun := fun g ↦ toHomPreorder C ⋙ g.toFunctor
        invFun := liftOrderHom
        left_inv := fun _ ↦ OrderHom.ext _ _ (funext fun _ ↦ rfl)
        right_inv := fun _ ↦ _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl)
          (fun _ _ _ ↦ Subsingleton.elim _ _) } := rfl

/-- Forward application of `HomPreorder.orderHomEquivFunctor C P`. -/
@[simp, grind =]
theorem orderHomEquivFunctor_apply (P : Type w) [Preorder P] (g : HomPreorder C →o P) :
    orderHomEquivFunctor C P g = toHomPreorder C ⋙ g.toFunctor := rfl

/-- Inverse application of `HomPreorder.orderHomEquivFunctor C P`. -/
@[simp, grind =]
theorem orderHomEquivFunctor_symm_apply (P : Type w) [Preorder P] (F : C ⥤ P) :
    (orderHomEquivFunctor C P).symm F = liftOrderHom F := rfl

/-- Pointwise evaluation of `(HomPreorder.orderHomEquivFunctor C P).symm F`. -/
@[simp, grind =]
theorem orderHomEquivFunctor_symm_apply_apply (P : Type w) [Preorder P]
    (F : C ⥤ P) (x : HomPreorder C) :
    (orderHomEquivFunctor C P).symm F x = F.obj x.as := rfl

/-- Categorical universal property of `HomPreorder C`: precomposition with `toHomPreorder C`
upgrades to an equivalence of categories between the preorder of monotone maps `HomPreorder C →o P`
(ordered pointwise) and the functor category `C ⥤ P`. -/
@[expose, simps! (attr := grind =) functor_obj inverse_obj]
def orderHomEquivalenceFunctor (C : Type u) [Category.{v} C] (P : Type w) [Preorder P] :
    (HomPreorder C →o P) ≌ (C ⥤ P) where
  functor :=
    { obj g := orderHomEquivFunctor C P g
      map h := { app X := homOfLE (leOfHom h (of X)) } }
  inverse :=
    { obj F := (orderHomEquivFunctor C P).symm F
      map α := homOfLE fun x ↦ leOfHom (α.app x.as) }
  unitIso := NatIso.ofComponents fun _ ↦ eqToIso (by ext x; rfl)
  counitIso := NatIso.ofComponents fun F ↦
    NatIso.ofComponents fun X ↦ Iso.refl (F.obj X)

/-- Definitional formula for the object map of `orderHomEquivalenceFunctor`. -/
theorem orderHomEquivalenceFunctor_def (P : Type w) [Preorder P] :
    (orderHomEquivalenceFunctor C P).functor.obj = orderHomEquivFunctor C P := rfl

end HomPreorder

end UniversalProperty

namespace Functor

/-- Every functor `F : C ⥤ D` induces a monotone map
`Functor.mapHomPreorder F : HomPreorder C →o HomPreorder D` sending `HomPreorder.of X` to
`HomPreorder.of (F.obj X)`. -/
@[expose]
def mapHomPreorder {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : HomPreorder C →o HomPreorder D where
  toFun x := HomPreorder.of (F.obj x.as)
  monotone' := fun _ _ ⟨f⟩ ↦ ⟨F.map f⟩

/-- Definitional formula for `Functor.mapHomPreorder`. -/
theorem mapHomPreorder_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    mapHomPreorder F = ⟨fun x ↦ HomPreorder.of (F.obj x.as), fun _ _ ⟨f⟩ ↦ ⟨F.map f⟩⟩ := rfl

/-- Pointwise evaluation of `Functor.mapHomPreorder F`. -/
@[simp, grind =]
theorem mapHomPreorder_apply {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) (x : HomPreorder C) :
    mapHomPreorder F x = HomPreorder.of (F.obj x.as) := rfl

/-- The identity functor on `C` induces the identity monotone map on `HomPreorder C`. -/
@[simp, grind =]
theorem mapHomPreorder_id (C : Type u) [Category.{v} C] :
    mapHomPreorder (𝟭 C) = OrderHom.id := by
  ext x; rfl

/-- Functoriality of `Functor.mapHomPreorder` under composition of functors `F : C ⥤ D` and
`G : D ⥤ E`. -/
@[simp, grind =]
theorem mapHomPreorder_comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type w} [Category* E] (F : C ⥤ D) (G : D ⥤ E) :
    mapHomPreorder (F ⋙ G) = (mapHomPreorder G).comp (mapHomPreorder F) := by
  ext x; rfl

/-- Naturality of `toHomPreorder` with respect to `Functor.mapHomPreorder`. -/
@[simp, grind =]
theorem toHomPreorder_comp_mapHomPreorder {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    toHomPreorder C ⋙ (mapHomPreorder F).toFunctor = F ⋙ toHomPreorder D :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

end Functor

/-- Any natural transformation `α : F ⟶ G` between functors `F G : C ⥤ D` induces a pointwise
inequality `Functor.mapHomPreorder F x ≤ Functor.mapHomPreorder G x` in `HomPreorder D` for
every `x`. -/
theorem NatTrans.mapHomPreorder_le {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α : F ⟶ G) (x : HomPreorder C) :
    Functor.mapHomPreorder F x ≤ Functor.mapHomPreorder G x :=
  ⟨α.app x.as⟩

namespace HomPreorder

/-- For any preordered type `P` viewed as a small category, its arrow-reachability preorder
`HomPreorder P` is canonically order-isomorphic to `P`. -/
@[expose]
def orderIsoSelf (P : Type u) [Preorder P] : HomPreorder P ≃o P where
  toFun := as
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ↦ ⟨homOfLE h⟩, fun ⟨f⟩ ↦ leOfHom f⟩

/-- Definitional formula for `HomPreorder.orderIsoSelf`. -/
theorem orderIsoSelf_def (P : Type u) [Preorder P] :
    orderIsoSelf P =
      { toFun := as, invFun := of, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := ⟨fun h ↦ ⟨homOfLE h⟩, fun ⟨f⟩ ↦ leOfHom f⟩ } := rfl

/-- Forward application of `HomPreorder.orderIsoSelf P`. -/
@[simp, grind =]
theorem orderIsoSelf_apply {P : Type u} [Preorder P] (x : HomPreorder P) :
    orderIsoSelf P x = x.as := rfl

/-- Inverse application of `HomPreorder.orderIsoSelf P`. -/
@[simp, grind =]
theorem orderIsoSelf_symm_apply {P : Type u} [Preorder P] (p : P) :
    (orderIsoSelf P).symm p = of p := rfl

end HomPreorder

namespace Cat

/-- The preorder reflection functor `Cat.{v, u} ⥤ Preord.{u}` sending a category `C` to
`Preord.of (HomPreorder C)` and a functor `F` to `Functor.mapHomPreorder F`. -/
@[expose, simps (attr := grind =)]
def toPreord : _root_.CategoryTheory.Cat.{v, u} ⥤ Preord.{u} where
  obj C := Preord.of (HomPreorder C)
  map F := Preord.ofHom (Functor.mapHomPreorder F.toFunctor)
  map_id _ := Preord.ext fun _ ↦ rfl
  map_comp _ _ := Preord.ext fun _ ↦ rfl

/-- Definitional formula for `Cat.toPreord`. -/
theorem toPreord_def :
    toPreord.{v, u} =
      { obj := fun C ↦ Preord.of (HomPreorder C)
        map := fun F ↦ Preord.ofHom (Functor.mapHomPreorder F.toFunctor)
        map_id := fun _ ↦ Preord.ext fun _ ↦ rfl
        map_comp := fun _ _ ↦ Preord.ext fun _ ↦ rfl } := rfl

/-- On small categories, `Cat.toPreord` is left adjoint to the full and faithful embedding
`preordToCat : Preord.{u} ⥤ Cat.{u, u}`. -/
@[expose]
def toPreordAdj : toPreord.{u, u} ⊣ preordToCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv C P :=
        { toFun f := ((HomPreorder.orderHomEquivFunctor C P.carrier) f.hom).toCatHom
          invFun F := Preord.ofHom
            ((HomPreorder.orderHomEquivFunctor C P.carrier).symm F.toFunctor)
          left_inv _ := Preord.ext fun _ ↦ rfl
          right_inv F := _root_.CategoryTheory.Cat.Hom.ext
            ((HomPreorder.orderHomEquivFunctor C P.carrier).right_inv F.toFunctor) }
      homEquiv_naturality_left_symm _ _ := Preord.ext fun _ ↦ rfl
      homEquiv_naturality_right {_ _ Q} _ _ :=
        _root_.CategoryTheory.Cat.Hom.ext <| _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl)
          (fun _ _ _ ↦ @Subsingleton.elim _ (Preorder.subsingleton_hom (α := Q.carrier) _ _) _ _) }

/-- Definitional formula for the hom-set bijection of `Cat.toPreordAdj`. -/
theorem toPreordAdj_def (C : _root_.CategoryTheory.Cat.{u, u}) (P : Preord.{u})
    (f : toPreord.obj C ⟶ P) :
    (toPreordAdj.{u}.homEquiv C P) f =
      ((HomPreorder.orderHomEquivFunctor C P.carrier) f.hom).toCatHom := rfl

/-- Component of the unit of `Cat.toPreordAdj` at `Cat.of C`. -/
@[simp, grind =]
theorem toPreordAdj_unit_app (C : Type u) [Category.{u} C] :
    toPreordAdj.{u}.unit.app (_root_.CategoryTheory.Cat.of C) = (toHomPreorder C).toCatHom :=
  _root_.CategoryTheory.Cat.Hom.ext <| _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ @Subsingleton.elim _ (Preorder.subsingleton_hom (α := HomPreorder C) _ _) _ _)

/-- For every bundled preorder `P : Preord.{u}`, the counit component of `Cat.toPreordAdj` at `P` is
induced by the canonical order-isomorphism `HomPreorder.orderIsoSelf P.carrier`. -/
@[simp, grind =]
theorem toPreordAdj_counit_app (P : Preord.{u}) :
    toPreordAdj.{u}.counit.app P =
      Preord.ofHom (HomPreorder.orderIsoSelf P.carrier).toOrderEmbedding.toOrderHom :=
  Preord.ext fun _ ↦ rfl

/-- Every counit component of `Cat.toPreordAdj` is an isomorphism in `Preord`, induced by
`HomPreorder.orderIsoSelf`. -/
instance instIsIsoToPreordAdjCounitApp (P : Preord.{u}) :
    IsIso (toPreordAdj.{u}.counit.app P) := by
  rw [toPreordAdj_counit_app]
  exact (Preord.Iso.mk (α := toPreord.obj (preordToCat.obj P)) (β := P)
    (HomPreorder.orderIsoSelf P.carrier)).isIso_hom

/-- The counit `Cat.toPreordAdj.counit` is a natural isomorphism on `Preord.{u}`. -/
instance instIsIsoToPreordAdjCounit : IsIso toPreordAdj.{u}.counit :=
  NatIso.isIso_of_isIso_app _

end Cat

/-- The embedding `preordToCat : Preord.{u} ⥤ Cat.{u, u}` exhibits `Preord.{u}` as a full reflective
subcategory of `Cat.{u, u}` with reflector `Cat.toPreord`. -/
noncomputable scoped instance instReflectivePreordToCat : Reflective preordToCat.{u} where
  L := Cat.toPreord.{u, u}
  adj := Cat.toPreordAdj.{u}

/-! ### 3. Thin Category Characterizations -/

section ThinCharacterizations

/-- Equivalent categories are simultaneously thin or non-thin. -/
theorem Equivalence.isThin_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    Quiver.IsThin C ↔ Quiver.IsThin D :=
  ⟨fun h _ _ ↦ ⟨fun _ _ ↦ e.inverse.map_injective (@Subsingleton.elim _ (h _ _) _ _)⟩,
    fun h _ _ ↦ ⟨fun _ _ ↦ e.functor.map_injective (@Subsingleton.elim _ (h _ _) _ _)⟩⟩

/-- The reflection functor `toHomPreorder C : C ⥤ HomPreorder C` is faithful if and only if `C` is
thin. -/
theorem toHomPreorder_faithful_iff_isThin (C : Type u) [Category.{v} C] :
    (toHomPreorder C).Faithful ↔ Quiver.IsThin C :=
  ⟨fun h _ _ ↦ ⟨fun _ _ ↦ h.map_injective (Subsingleton.elim _ _)⟩,
    fun _ ↦ inferInstance⟩

/-- The reflection functor `toHomPreorder C : C ⥤ HomPreorder C` is an equivalence of categories if
and only if `C` is thin. -/
theorem toHomPreorder_isEquivalence_iff_isThin (C : Type u) [Category.{v} C] :
    (toHomPreorder C).IsEquivalence ↔ Quiver.IsThin C := by
  refine ⟨fun _ ↦ (toHomPreorder_faithful_iff_isThin C).mp inferInstance, fun h ↦ ?_⟩
  have : (toHomPreorder C).Faithful := (toHomPreorder_faithful_iff_isThin C).mpr h
  exact {}

/-- A small category `C` belongs to the essential image of `preordToCat : Preord.{u} ⥤ Cat.{u, u}`
if and only if `C` is thin. -/
theorem preordToCat_essImage_iff_isThin (C : Type u) [Category.{u} C] :
    preordToCat.{u}.essImage (_root_.CategoryTheory.Cat.of C) ↔ Quiver.IsThin C := by
  refine ⟨fun ⟨P, ⟨e⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hP : Quiver.IsThin (preordToCat.{u}.obj P) :=
      fun X Y ↦ Preorder.subsingleton_hom (α := P.carrier) X Y
    exact (Equivalence.isThin_iff (_root_.CategoryTheory.Cat.equivOfIso e)).mp hP
  · refine ⟨Preord.of (HomPreorder C), ⟨?_⟩⟩
    refine _root_.CategoryTheory.Cat.isoOfEquiv
      (C := preordToCat.{u}.obj (Preord.of (HomPreorder C)))
      (D := _root_.CategoryTheory.Cat.of C)
      { functor :=
          { obj x := x.as
            map u := Classical.choice (HomPreorder.le_iff.mp (leOfHom u))
            map_id _ := Subsingleton.elim _ _
            map_comp _ _ := Subsingleton.elim _ _ }
        inverse := toHomPreorder C
        unitIso := Iso.refl _
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _) }
      (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For a small category `C`, the unit component `Cat.toPreordAdj.unit.app (Cat.of C)` is an
isomorphism in `Cat` if and only if `C` is thin. -/
theorem isIso_toPreordAdj_unit_app_iff_isThin (C : Type u) [Category.{u} C] :
    IsIso (Cat.toPreordAdj.{u}.unit.app (_root_.CategoryTheory.Cat.of C)) ↔ Quiver.IsThin C :=
  Cat.toPreordAdj.{u}.isIso_unit_app_iff_mem_essImage.trans (preordToCat_essImage_iff_isThin C)

/-- Five-way equivalence characterizing small thin categories: `C` is thin, `toHomPreorder C` is
faithful, `toHomPreorder C` is an equivalence of categories, the unit component
`Cat.toPreordAdj.unit.app (Cat.of C)` is an isomorphism in `Cat`, and `Cat.of C` lies in the
essential image of `preordToCat`. -/
theorem isThin_tfae (C : Type u) [Category.{u} C] :
    List.TFAE
      [ Quiver.IsThin C,
        (toHomPreorder C).Faithful,
        (toHomPreorder C).IsEquivalence,
        IsIso (Cat.toPreordAdj.{u}.unit.app (_root_.CategoryTheory.Cat.of C)),
        preordToCat.{u}.essImage (_root_.CategoryTheory.Cat.of C) ] := by
  refine List.tfae_of_forall (b := Quiver.IsThin C) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact toHomPreorder_faithful_iff_isThin C
  · exact toHomPreorder_isEquivalence_iff_isThin C
  · exact isIso_toPreordAdj_unit_app_iff_isThin C
  · exact preordToCat_essImage_iff_isThin C

/-- Positive `[Nontrivial]` witness: `Cat.of (Fin 2)` lies in `preordToCat.essImage`. -/
theorem preordToCat_essImage_fin_two :
    preordToCat.{0}.essImage (_root_.CategoryTheory.Cat.of (Fin 2)) :=
  (preordToCat_essImage_iff_isThin (Fin 2)).mpr (fun _ _ ↦ Preorder.subsingleton_hom _ _)

/-- `WalkingParallelPair` is a nontrivial category with two distinct objects `zero ≠ one`. -/
scoped instance instNontrivialWalkingParallelPair : Nontrivial Limits.WalkingParallelPair :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Negative `[Nontrivial]` witness: `WalkingParallelPair` is not thin because `left` and `right`
are distinct parallel morphisms `zero ⟶ one`. -/
theorem not_isThin_walkingParallelPair : ¬ Quiver.IsThin Limits.WalkingParallelPair := fun h ↦ by
  have heq := @Subsingleton.elim _ (h .zero .one) Limits.WalkingParallelPairHom.left
    Limits.WalkingParallelPairHom.right
  nomatch heq

/-- Negative `[Nontrivial]` witness: `Cat.of WalkingParallelPair` does not belong to
`preordToCat.essImage`. -/
theorem not_preordToCat_essImage_walkingParallelPair :
    ¬ preordToCat.{0}.essImage (_root_.CategoryTheory.Cat.of Limits.WalkingParallelPair) := by
  rw [preordToCat_essImage_iff_isThin]
  exact not_isThin_walkingParallelPair

end ThinCharacterizations

/-! ### 4. Compatibility with Duality, Products, and Connected Components -/

namespace HomPreorder

/-- Compatibility of `HomPreorder` with categorical duality: the arrow-reachability preorder of
`Cᵒᵖ` is canonically order-isomorphic to the order dual `(HomPreorder C)ᵒᵈ`. -/
@[expose]
def opOrderIso (C : Type u) [Category.{v} C] : HomPreorder (Cᵒᵖ) ≃o (HomPreorder C)ᵒᵈ where
  toFun x := OrderDual.toDual (of x.as.unop)
  invFun x := of (Opposite.op (OrderDual.ofDual x).as)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun ⟨f⟩ ↦ ⟨f.op⟩, fun ⟨f⟩ ↦ ⟨f.unop⟩⟩

/-- Definitional formula for `HomPreorder.opOrderIso`. -/
theorem opOrderIso_def (C : Type u) [Category.{v} C] :
    opOrderIso C =
      { toFun := fun x ↦ OrderDual.toDual (of x.as.unop)
        invFun := fun x ↦ of (Opposite.op (OrderDual.ofDual x).as)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := ⟨fun ⟨f⟩ ↦ ⟨f.op⟩, fun ⟨f⟩ ↦ ⟨f.unop⟩⟩ } := rfl

/-- Forward application of `HomPreorder.opOrderIso C`. -/
@[simp, grind =]
theorem opOrderIso_apply {C : Type u} [Category.{v} C] (x : HomPreorder (Cᵒᵖ)) :
    opOrderIso C x = OrderDual.toDual (of x.as.unop) := rfl

/-- Inverse application of `HomPreorder.opOrderIso C`. -/
@[simp, grind =]
theorem opOrderIso_symm_apply {C : Type u} [Category.{v} C] (x : (HomPreorder C)ᵒᵈ) :
    (opOrderIso C).symm x = of (Opposite.op (OrderDual.ofDual x).as) := rfl

/-- Compatibility of `HomPreorder` with Cartesian products of categories: `HomPreorder (C × D)` is
canonically order-isomorphic to `HomPreorder C × HomPreorder D`. -/
@[expose]
def prodOrderIso (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    HomPreorder (C × D) ≃o HomPreorder C × HomPreorder D where
  toFun x := (of x.as.1, of x.as.2)
  invFun x := of (x.1.as, x.2.as)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := nonempty_prod.symm

/-- Definitional formula for `HomPreorder.prodOrderIso`. -/
theorem prodOrderIso_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    prodOrderIso C D =
      { toFun := fun x ↦ (of x.as.1, of x.as.2)
        invFun := fun x ↦ of (x.1.as, x.2.as)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := nonempty_prod.symm } := rfl

/-- Forward application of `HomPreorder.prodOrderIso C D`. -/
@[simp, grind =]
theorem prodOrderIso_apply {C : Type u₁} [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (x : HomPreorder (C × D)) :
    prodOrderIso C D x = (of x.as.1, of x.as.2) := rfl

/-- Inverse application of `HomPreorder.prodOrderIso C D`. -/
@[simp, grind =]
theorem prodOrderIso_symm_apply {C : Type u₁} [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (x : HomPreorder C × HomPreorder D) :
    (prodOrderIso C D).symm x = of (x.1.as, x.2.as) := rfl

/-- The reflection functor `toHomPreorder C : C ⥤ HomPreorder C` induces a canonical bijection on
connected components `ConnectedComponents C ≃ ConnectedComponents (HomPreorder C)`. -/
@[expose]
def connectedComponentsEquiv (C : Type u) [Category.{v} C] :
    ConnectedComponents C ≃ ConnectedComponents (HomPreorder C) where
  toFun := (toHomPreorder C).mapConnectedComponents
  invFun := _root_.Quotient.lift (s := Zigzag.setoid (HomPreorder C))
    (fun y : HomPreorder C ↦ ConnectedComponents.mk y.as) fun _ _ h ↦ by
      refine _root_.Quotient.sound ?_
      refine h.lift HomPreorder.as fun _ _ huv ↦ ?_
      rcases huv with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Or.inl (HomPreorder.le_iff.mp (leOfHom f))
      · exact Or.inr (HomPreorder.le_iff.mp (leOfHom f))
  left_inv x := _root_.Quotient.inductionOn' x fun _ ↦ rfl
  right_inv y := _root_.Quotient.inductionOn' y fun z ↦ by
    cases z
    rfl

/-- Definitional formula for the forward map of `HomPreorder.connectedComponentsEquiv`. -/
theorem connectedComponentsEquiv_def (C : Type u) [Category.{v} C] :
    (connectedComponentsEquiv C : ConnectedComponents C → ConnectedComponents (HomPreorder C)) =
      (toHomPreorder C).mapConnectedComponents := rfl

/-- Forward application of `HomPreorder.connectedComponentsEquiv C`. -/
@[simp, grind =]
theorem connectedComponentsEquiv_apply {C : Type u} [Category.{v} C] (x : ConnectedComponents C) :
    connectedComponentsEquiv C x = (toHomPreorder C).mapConnectedComponents x := rfl

/-- Evaluation of `connectedComponentsEquiv C` on `ConnectedComponents.mk X`. -/
@[grind =]
theorem connectedComponentsEquiv_mk {C : Type u} [Category.{v} C] (X : C) :
    connectedComponentsEquiv C (ConnectedComponents.mk X) = ConnectedComponents.mk (of X) := rfl

/-- Evaluation of `(HomPreorder.connectedComponentsEquiv C).symm` on `ConnectedComponents.mk x`. -/
@[simp, grind =]
theorem connectedComponentsEquiv_symm_mk {C : Type u} [Category.{v} C] (x : HomPreorder C) :
    (connectedComponentsEquiv C).symm (ConnectedComponents.mk x) = ConnectedComponents.mk x.as :=
  rfl

end HomPreorder

namespace Cat

/-- Natural isomorphism `Cat.toPreord ⋙ preordToCat ⋙ Cat.connectedComponents ≅
Cat.connectedComponents` expressing invariance of `π₀` under preorder reflection. -/
@[expose]
def toPreordConnectedComponentsIso :
    toPreord.{u, u} ⋙ preordToCat.{u} ⋙ _root_.CategoryTheory.Cat.connectedComponents.{u, u} ≅
      _root_.CategoryTheory.Cat.connectedComponents.{u, u} :=
  NatIso.ofComponents
    (fun C ↦ Equiv.toIso (HomPreorder.connectedComponentsEquiv C).symm)
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      obtain ⟨_, rfl⟩ := _root_.Quotient.exists_rep x
      rfl)

/-- Definitional formula for `Cat.toPreordConnectedComponentsIso`. -/
theorem toPreordConnectedComponentsIso_def :
    toPreordConnectedComponentsIso.{u} =
      NatIso.ofComponents
        (fun C ↦ Equiv.toIso (HomPreorder.connectedComponentsEquiv C).symm)
        (fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          obtain ⟨_, rfl⟩ := _root_.Quotient.exists_rep x
          rfl) := rfl

/-- Evaluation of the forward component of `Cat.toPreordConnectedComponentsIso`. -/
@[simp, grind =]
theorem toPreordConnectedComponentsIso_hom_app (C : _root_.CategoryTheory.Cat.{u, u})
    (x : ConnectedComponents (HomPreorder C)) :
    dsimp% toPreordConnectedComponentsIso.hom.app C x =
      (HomPreorder.connectedComponentsEquiv C).symm x := rfl

/-- Evaluation of the inverse component of `Cat.toPreordConnectedComponentsIso`. -/
@[simp, grind =]
theorem toPreordConnectedComponentsIso_inv_app (C : _root_.CategoryTheory.Cat.{u, u})
    (x : ConnectedComponents C) :
    dsimp% toPreordConnectedComponentsIso.inv.app C x =
      HomPreorder.connectedComponentsEquiv C x := rfl

end Cat

end PaperLib.CategoryTheory
