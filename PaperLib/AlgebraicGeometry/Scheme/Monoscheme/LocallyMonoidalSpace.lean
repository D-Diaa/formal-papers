module

public import Mathlib.Geometry.RingedSpace.OpenImmersion

import Mathlib.Algebra.Category.MonCat.Colimits
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Locally Monoidal Spaces and Open Immersions

This module develops the category of locally monoidal spaces
(`PaperLib.AlgebraicGeometry.LocallyMonoidalSpace`), open immersions and open restrictions,
distinguished open subsets of sections (`LocallyMonoidalSpace.basicOpen`), and arbitrary small
colimits in `CommMonCat` (scoped to `PaperLib.CommMonCat.Colimits`). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CommMonCat.Colimits.colimit`, `PaperLib.CommMonCat.Colimits.colimitCocone`,
  `PaperLib.CommMonCat.Colimits.colimitIsColimit`,
  `PaperLib.CommMonCat.Colimits.hasColimitsOfSize`: explicit construction of small colimits in
  `CommMonCat`.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.Hom`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.forgetToSheafedSpace`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isoOfComponents`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isoOfSheafIso`: locally monoidal spaces,
  local-stalk morphisms, category structure, forgetful functor, and componentwise isomorphisms.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsOpenImmersion`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.restrict`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.ofRestrict`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsOpenImmersion.isoRestrict`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.lift`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsOpenImmersion.lift`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.basicOpen`: open immersions, open restrictions,
  universal lifting, and distinguished unit loci of sections.

## Main results

- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsOpenImmersion.stalkMap_isIso`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsOpenImmersion.to_iso`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsOpenImmersion.of_comp`: stalk isomorphisms,
  surjective open immersions, and left cancellation for open immersions.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isUnit_germ_of_mem_basicOpen`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isUnit_map_basicOpen`: unit property of
  sections restricted to open subsets of `basicOpen`.

## References

- K. Kato, *Toric singularities*, Amer. J. Math. 116 (1994), no. 5, 1073–1099,
  `doi:10.2307/2374941`.
- A. Ogus, *Lectures on Logarithmic Algebraic Geometry*, Cambridge Univ. Press, 2018,
  `doi:10.1017/9781316941614`.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer, 2006,
  `doi:10.1007/3-540-27950-4`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace PaperLib

namespace CommMonCat.Colimits

variable {J : Type v} [Category.{w} J] (F : J ⥤ _root_.CommMonCat.{max v u})

/-- Formal commutative monoid expressions over a diagram `F : J ⥤ CommMonCat`. -/
inductive Prequotient : Type (max v u)
  | of : ∀ (j : J) (_ : F.obj j), Prequotient
  | one : Prequotient
  | mul : Prequotient → Prequotient → Prequotient

instance instInhabitedPrequotient : Inhabited (Prequotient F) :=
  ⟨Prequotient.one⟩

/-- Equivalence relation generating the colimit commutative monoid of `F`. -/
inductive Relation : Prequotient F → Prequotient F → Prop
  | refl : ∀ x, Relation x x
  | symm : ∀ (x y) (_ : Relation x y), Relation y x
  | trans : ∀ (x y z) (_ : Relation x y) (_ : Relation y z), Relation x z
  | map : ∀ (j j' : J) (f : j ⟶ j') (x : F.obj j),
      Relation (Prequotient.of j' (F.map f x)) (Prequotient.of j x)
  | mul : ∀ (j) (x y : F.obj j),
      Relation (Prequotient.of j (x * y))
        (Prequotient.mul (Prequotient.of j x) (Prequotient.of j y))
  | one : ∀ j, Relation (Prequotient.of j 1) Prequotient.one
  | mul_1 : ∀ (x x' y) (_ : Relation x x'),
      Relation (Prequotient.mul x y) (Prequotient.mul x' y)
  | mul_2 : ∀ (x y y') (_ : Relation y y'),
      Relation (Prequotient.mul x y) (Prequotient.mul x y')
  | mul_assoc : ∀ x y z,
      Relation (Prequotient.mul (Prequotient.mul x y) z)
        (Prequotient.mul x (Prequotient.mul y z))
  | mul_comm : ∀ x y,
      Relation (Prequotient.mul x y) (Prequotient.mul y x)
  | one_mul : ∀ x, Relation (Prequotient.mul Prequotient.one x) x
  | mul_one : ∀ x, Relation (Prequotient.mul x Prequotient.one) x

/-- Setoid of commutative monoid expressions modulo `Relation F`. -/
instance colimitSetoid : Setoid (Prequotient F) where
  r := Relation F
  iseqv := ⟨Relation.refl, Relation.symm _ _, Relation.trans _ _ _⟩

/-- Underlying type of the colimit of `F : J ⥤ CommMonCat`. -/
abbrev ColimitType : Type (max v u) :=
  Quotient (colimitSetoid F)

instance instInhabitedColimitType : Inhabited (ColimitType F) :=
  ⟨Quotient.mk (colimitSetoid F) Prequotient.one⟩

instance commMonoidColimitType : CommMonoid (ColimitType F) where
  one := Quotient.mk (colimitSetoid F) Prequotient.one
  mul := Quotient.map₂ Prequotient.mul fun _ _ rx _ _ ry =>
    Setoid.trans (Relation.mul_1 _ _ _ rx) (Relation.mul_2 _ _ _ ry)
  one_mul := Quotient.ind fun _ => Quotient.sound <| Relation.one_mul _
  mul_one := Quotient.ind fun _ => Quotient.sound <| Relation.mul_one _
  mul_assoc := Quotient.ind fun _ => Quotient.ind₂ fun _ _ =>
    Quotient.sound <| Relation.mul_assoc _ _ _
  mul_comm := Quotient.ind₂ fun _ _ => Quotient.sound <| Relation.mul_comm _ _

@[simp]
theorem quot_one :
    Quotient.mk (colimitSetoid F) Prequotient.one = (1 : ColimitType F) :=
  rfl

@[simp]
theorem quot_mul (x y : Prequotient F) :
    Quotient.mk (colimitSetoid F) (Prequotient.mul x y) =
      (Quotient.mk (colimitSetoid F) x : ColimitType F) *
        (Quotient.mk (colimitSetoid F) y : ColimitType F) :=
  rfl

/-- The colimit object of `F : J ⥤ CommMonCat`. -/
@[expose] def colimit : _root_.CommMonCat.{max v u} :=
  _root_.CommMonCat.of (ColimitType F)

/-- The canonical cocone leg into `colimit F`. -/
@[expose] def coconeMorphism (j : J) : F.obj j ⟶ colimit F :=
  _root_.CommMonCat.ofHom
    { toFun := fun x => Quotient.mk (colimitSetoid F) (Prequotient.of j x)
      map_one' := Quotient.sound (Relation.one j)
      map_mul' := fun x y => Quotient.sound (Relation.mul j x y) }

/-- The colimit cocone over `F : J ⥤ CommMonCat`. -/
@[expose] def colimitCocone : Cocone F where
  pt := colimit F
  ι :=
    { app := coconeMorphism F
      naturality := fun _ _ f => _root_.CommMonCat.ext fun x =>
        Quotient.sound (Relation.map _ _ f x) }

/-- Evaluation of a cocone `s` on formal expressions. -/
@[expose] def descFunLift (s : Cocone F) : Prequotient F → s.pt
  | Prequotient.of j x => s.ι.app j x
  | Prequotient.one => 1
  | Prequotient.mul x y => descFunLift s x * descFunLift s y

/-- Evaluation of a cocone `s` on `ColimitType F`. -/
@[expose] def descFun (s : Cocone F) : ColimitType F → s.pt :=
  Quotient.lift (descFunLift F s) fun _ _ r => by
    induction r with
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | map j j' f x => exact s.w_apply f x
    | mul j x y => exact map_mul (s.ι.app j).hom x y
    | one j => exact map_one (s.ι.app j).hom
    | mul_1 _ _ _ _ h => dsimp [descFunLift]; rw [h]
    | mul_2 _ _ _ _ h => dsimp [descFunLift]; rw [h]
    | mul_assoc x y z => exact mul_assoc _ _ _
    | mul_comm x y => exact mul_comm _ _
    | one_mul x => exact one_mul _
    | mul_one x => exact mul_one _

/-- Universal morphism out of `colimit F`. -/
@[expose] def descMorphism (s : Cocone F) : colimit F ⟶ s.pt :=
  _root_.CommMonCat.ofHom
    { toFun := descFun F s
      map_one' := rfl
      map_mul' := fun x y => by
        induction x using Quotient.inductionOn
        induction y using Quotient.inductionOn
        rfl }

/-- `colimitCocone F` is a colimit cocone in `CommMonCat`. -/
def colimitIsColimit : IsColimit (colimitCocone F) where
  desc := descMorphism F
  fac _ _ := rfl
  uniq s m w := by
    ext x
    induction x using Quotient.inductionOn with | _ x =>
    induction x with
    | of j a =>
      change m.hom (Quotient.mk (colimitSetoid F) (Prequotient.of j a)) = s.ι.app j a
      rw [← w j]
      rfl
    | one =>
      have hL : m.hom (Quotient.mk (colimitSetoid F) Prequotient.one) = 1 :=
        map_one m.hom
      have hR : (descMorphism F s).hom (Quotient.mk (colimitSetoid F) Prequotient.one) = 1 :=
        map_one (descMorphism F s).hom
      exact hL.trans hR.symm
    | mul x y hx hy =>
      have hL : m.hom (Quotient.mk (colimitSetoid F) (Prequotient.mul x y)) =
          m.hom (Quotient.mk (colimitSetoid F) x) * m.hom (Quotient.mk (colimitSetoid F) y) :=
        map_mul m.hom (Quotient.mk (colimitSetoid F) x) (Quotient.mk (colimitSetoid F) y)
      have hR : (descMorphism F s).hom (Quotient.mk (colimitSetoid F) (Prequotient.mul x y)) =
          (descMorphism F s).hom (Quotient.mk (colimitSetoid F) x) *
            (descMorphism F s).hom (Quotient.mk (colimitSetoid F) y) :=
        map_mul (descMorphism F s).hom (Quotient.mk (colimitSetoid F) x)
          (Quotient.mk (colimitSetoid F) y)
      exact hL.trans ((congrArg₂ (· * ·) hx hy).trans hR.symm)

/-- Small colimits exist in `CommMonCat`, scoped to `PaperLib.CommMonCat.Colimits`. -/
scoped instance hasColimitsOfSize : HasColimitsOfSize.{w, v} _root_.CommMonCat.{max v u} where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F =>
        HasColimit.mk
          { cocone := colimitCocone F
            isColimit := colimitIsColimit F } }

end CommMonCat.Colimits

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open scoped CommMonCat.Colimits

/-- Every isomorphism in `CommMonCat` induces a local monoid homomorphism. -/
theorem commMonCat_isLocalHom_of_isIso {M N : _root_.CommMonCat.{u}} (f : M ⟶ N) [IsIso f] :
    IsLocalHom f.hom where
  map_nonunit a ha := by
    have h := IsUnit.map (inv f).hom ha
    rw [← _root_.CommMonCat.comp_apply, IsIso.hom_inv_id, _root_.CommMonCat.id_apply] at h
    exact h

/-- A locally monoidal space is a topological space equipped with a sheaf of commutative
monoids. -/
@[ext]
structure LocallyMonoidalSpace : Type (u + 1) where
  /-- The underlying sheafed space of commutative monoids. -/
  toSheafedSpace : SheafedSpace.{u + 1, u, u} _root_.CommMonCat.{u}

namespace LocallyMonoidalSpace

variable (X : LocallyMonoidalSpace.{u})

/-- The underlying topological space of a locally monoidal space. -/
@[expose, implicit_reducible]
def toTopCat : TopCat.{u} :=
  X.toSheafedSpace.carrier

instance instCoeOutTopCat : CoeOut LocallyMonoidalSpace.{u} TopCat.{u} :=
  ⟨toTopCat⟩

instance instCoeSortType : CoeSort LocallyMonoidalSpace.{u} (Type u) :=
  ⟨fun X => X.toSheafedSpace⟩

instance instTopologicalSpace (X : LocallyMonoidalSpace.{u}) : TopologicalSpace X :=
  X.toSheafedSpace.carrier.str

/-- The underlying presheafed space of a locally monoidal space. -/
abbrev toPresheafedSpace : PresheafedSpace.{u, u + 1, u} CommMonCat.{u} :=
  X.toSheafedSpace.toPresheafedSpace

/-- The structure sheaf of a locally monoidal space. -/
@[expose] def sheaf : TopCat.Sheaf CommMonCat.{u} X.toTopCat :=
  X.toSheafedSpace.sheaf

/-- The structure presheaf of a locally monoidal space. -/
abbrev presheaf : TopCat.Presheaf CommMonCat.{u} X.toTopCat :=
  X.toSheafedSpace.presheaf

/-- The stalk of the structure sheaf at a point `x : X`. -/
noncomputable abbrev stalk (x : X) : CommMonCat.{u} :=
  X.toSheafedSpace.presheaf.stalk x

/-- A morphism of locally monoidal spaces is a morphism of sheafed spaces of commutative
monoids whose induced stalk maps are local monoid homomorphisms. -/
@[expose] def Hom (X Y : LocallyMonoidalSpace.{u}) : Type u :=
  { f : X.toSheafedSpace ⟶ Y.toSheafedSpace //
      ∀ x : X.toSheafedSpace, IsLocalHom (f.hom.stalkMap x).hom }

/-- The identity morphism on a locally monoidal space. -/
@[expose] def id (X : LocallyMonoidalSpace.{u}) : Hom X X :=
  ⟨𝟙 X.toSheafedSpace, fun _ => commMonCat_isLocalHom_of_isIso _⟩

/-- Composition of morphisms of locally monoidal spaces. -/
@[expose] def comp {X Y Z : LocallyMonoidalSpace.{u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.1 ≫ g.1, fun x => by
    have hf : IsLocalHom (f.1.hom.stalkMap x).hom := f.2 x
    have hg : IsLocalHom (g.1.hom.stalkMap (f.1.hom.base x)).hom := g.2 (f.1.hom.base x)
    rw [InducedCategory.comp_hom, PresheafedSpace.stalkMap.comp]
    exact MonoidHom.isLocalHom_comp
      (f.1.hom.stalkMap x).hom (g.1.hom.stalkMap (f.1.hom.base x)).hom⟩

instance instCategory : Category LocallyMonoidalSpace.{u} where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instInhabitedEnd (X : LocallyMonoidalSpace.{u}) : Inhabited (X ⟶ X) :=
  ⟨𝟙 X⟩

namespace Hom

variable {X Y : LocallyMonoidalSpace.{u}}

/-- Forget the local-stalk condition on a morphism of locally monoidal spaces. -/
abbrev toShHom (f : X ⟶ Y) : X.toSheafedSpace ⟶ Y.toSheafedSpace :=
  f.1

/-- Every morphism of locally monoidal spaces induces a local monoid homomorphism on stalks. -/
theorem isLocalHom (f : X ⟶ Y) (x : X) : IsLocalHom (f.toShHom.hom.stalkMap x).hom :=
  f.2 x

/-- The underlying morphism of presheafed spaces. -/
abbrev toHom (f : X ⟶ Y) : X.toPresheafedSpace ⟶ Y.toPresheafedSpace :=
  f.toShHom.hom

/-- The underlying continuous map on topological spaces. -/
abbrev base (f : X ⟶ Y) : X.toTopCat ⟶ Y.toTopCat :=
  f.toShHom.hom.base

/-- The comorphism of structure presheaves. -/
abbrev c (f : X ⟶ Y) : Y.presheaf ⟶ f.base _* X.presheaf :=
  f.toShHom.hom.c

/-- The induced homomorphism on stalks `Y.stalk (f.base x) ⟶ X.stalk x`. -/
noncomputable abbrev stalkMap (f : X ⟶ Y) (x : X) : Y.stalk (f.base x) ⟶ X.stalk x :=
  f.toShHom.hom.stalkMap x

/-- Two morphisms of locally monoidal spaces are equal iff their underlying sheafed-space
morphisms are equal. -/
@[ext]
theorem ext {f g : X ⟶ Y} (h : f.toShHom = g.toShHom) : f = g :=
  Subtype.ext h

/-- Two morphisms of locally monoidal spaces are equal iff their underlying presheafed-space
morphisms are equal. -/
@[ext]
theorem ext' {f g : X ⟶ Y} (h : f.toHom = g.toHom) : f = g :=
  Subtype.ext (InducedCategory.hom_ext h)

end Hom

instance instCoeFunHom (X Y : LocallyMonoidalSpace.{u}) : CoeFun (X ⟶ Y) fun _ => (X → Y) :=
  ⟨fun f => f.base⟩

/-- Typeclass instance exposing that a morphism of locally monoidal spaces has local stalk
maps. -/
@[instance]
theorem isLocalHom_stalkMap {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (x : X) :
    IsLocalHom (f.stalkMap x).hom :=
  f.2 x

/-- Construct a morphism in `LocallyMonoidalSpace` from a morphism of underlying sheafed
spaces whose stalk maps are local. -/
abbrev homMk {X Y : LocallyMonoidalSpace.{u}} (f : X.toSheafedSpace ⟶ Y.toSheafedSpace)
    (hf : ∀ x : X, IsLocalHom (f.hom.stalkMap x).hom := by infer_instance) : X ⟶ Y :=
  ⟨f, hf⟩

@[simp]
theorem id_toShHom (X : LocallyMonoidalSpace.{u}) :
    (𝟙 X : X ⟶ X).toShHom = 𝟙 X.toSheafedSpace :=
  rfl

@[simp]
theorem id_toHom (X : LocallyMonoidalSpace.{u}) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.toPresheafedSpace :=
  rfl

@[simp]
theorem id_base (X : LocallyMonoidalSpace.{u}) :
    (𝟙 X : X ⟶ X).base = 𝟙 X.toTopCat :=
  rfl

@[simp]
theorem comp_toShHom {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toShHom = f.toShHom ≫ g.toShHom :=
  rfl

@[simp]
theorem comp_toHom {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom :=
  rfl

@[simp]
theorem comp_base {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base :=
  rfl

@[simp]
theorem comp_base_apply {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).base x = g.base (f.base x) :=
  rfl

theorem comp_c {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).c = g.c ≫ (TopCat.Presheaf.pushforward _ g.base).map f.c :=
  rfl

theorem comp_c_app {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : (Opens Z)ᵒᵖ) :
    (f ≫ g).c.app U = g.c.app U ≫ f.c.app (op <| (Opens.map g.base).obj U.unop) :=
  rfl

@[simp]
theorem coe_id (X : LocallyMonoidalSpace.{u}) :
    ((𝟙 X : X ⟶ X) : X → X) = _root_.id :=
  rfl

@[simp]
theorem coe_comp {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g : X ⟶ Z) : X → Z) = g ∘ f :=
  rfl

/-- The forgetful functor from `LocallyMonoidalSpace` to `SheafedSpace CommMonCat`. -/
@[expose, simps]
def forgetToSheafedSpace :
    LocallyMonoidalSpace.{u} ⥤ SheafedSpace.{u + 1, u, u} CommMonCat.{u} where
  obj X := X.toSheafedSpace
  map f := f.toShHom

instance instFaithfulForgetToSheafedSpace : forgetToSheafedSpace.{u}.Faithful where
  map_injective h := Hom.ext h

/-- The forgetful functor from `LocallyMonoidalSpace` to `TopCat`. -/
@[expose, simps!]
def forgetToTop : LocallyMonoidalSpace.{u} ⥤ TopCat.{u} :=
  forgetToSheafedSpace ⋙ SheafedSpace.forget _

/-- Lift a sheafed-space isomorphism to a morphism of locally monoidal spaces. -/
abbrev homOfSheafedSpaceHomOfIsIso {X Y : LocallyMonoidalSpace.{u}}
    (f : X.toSheafedSpace ⟶ Y.toSheafedSpace) [IsIso f] : X ⟶ Y :=
  homMk f fun _ => commMonCat_isLocalHom_of_isIso _

/-- Lift an isomorphism of underlying sheafed spaces to an isomorphism in
`LocallyMonoidalSpace`. -/
@[expose, simps]
def isoOfSheafedSpaceIso {X Y : LocallyMonoidalSpace.{u}}
    (e : X.toSheafedSpace ≅ Y.toSheafedSpace) : X ≅ Y where
  hom := ⟨e.hom, fun _ => commMonCat_isLocalHom_of_isIso _⟩
  inv := ⟨e.inv, fun _ => commMonCat_isLocalHom_of_isIso _⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

instance instReflectsIsomorphismsForgetToSheafedSpace :
    forgetToSheafedSpace.{u}.ReflectsIsomorphisms where
  reflects f _ := (isoOfSheafedSpaceIso (asIso (forgetToSheafedSpace.map f))).isIso_hom

instance isSheafedSpaceIso {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso f.toShHom :=
  forgetToSheafedSpace.map_isIso f

/-- Construct an isomorphism of locally monoidal spaces from a homeomorphism of underlying
topological spaces and a compatible isomorphism of structure sheaves. -/
@[expose, simps!]
def isoOfComponents {X Y : LocallyMonoidalSpace.{u}} (h : X ≃ₜ Y)
    (α : (TopCat.isoOfHomeo h).hom _* X.presheaf ≅ Y.presheaf) : X ≅ Y :=
  isoOfSheafedSpaceIso <|
    SheafedSpace.isoMk <|
      PresheafedSpace.isoOfComponents (TopCat.isoOfHomeo h) α

/-- Construct an isomorphism of locally monoidal spaces from a homeomorphism of underlying
topological spaces and a compatible isomorphism in `TopCat.Sheaf`. -/
@[expose, simps!]
def isoOfSheafIso {X Y : LocallyMonoidalSpace.{u}} (h : X ≃ₜ Y)
    (α : (TopCat.Sheaf.pushforward CommMonCat.{u} (TopCat.isoOfHomeo h).hom).obj X.sheaf ≅
      Y.sheaf) : X ≅ Y :=
  isoOfComponents h ((TopCat.Sheaf.forget CommMonCat.{u} Y.toTopCat).mapIso α)

section Stalks

variable {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

@[simp]
theorem stalkMap_id (X : LocallyMonoidalSpace.{u}) (x : X) :
    (𝟙 X : X ⟶ X).stalkMap x = 𝟙 (X.stalk x) :=
  PresheafedSpace.stalkMap.id _ x

theorem stalkMap_comp (x : X) :
    (f ≫ g : X ⟶ Z).stalkMap x = g.stalkMap (f.base x) ≫ f.stalkMap x :=
  PresheafedSpace.stalkMap.comp f.toHom g.toHom x

@[reassoc (attr := simp)]
theorem stalkMap_germ (U : Opens Y) (x : X) (hx : f.base x ∈ U) :
    Y.presheaf.germ U (f.base x) hx ≫ f.stalkMap x =
      f.c.app (op U) ≫ X.presheaf.germ ((Opens.map f.base).obj U) x hx :=
  PresheafedSpace.stalkMap_germ f.toHom U x hx

theorem stalkMap_germ_apply (U : Opens Y) (x : X) (hx : f.base x ∈ U) (s) :
    f.stalkMap x (Y.presheaf.germ U (f.base x) hx s) =
      X.presheaf.germ ((Opens.map f.base).obj U) x hx (f.c.app (op U) s) :=
  PresheafedSpace.stalkMap_germ_apply f.toHom U x hx s

@[reassoc]
theorem stalkMap_congr_hom (f g : X ⟶ Y) (hfg : f = g) (x : X) :
    f.stalkMap x =
      Y.presheaf.stalkSpecializes (specializes_of_eq <| hfg ▸ rfl) ≫ g.stalkMap x := by
  subst hfg
  simp

@[reassoc]
theorem stalkMap_congr_point (f : X ⟶ Y) (x x' : X) (hxx' : x = x') :
    f.stalkMap x ≫ X.presheaf.stalkSpecializes (specializes_of_eq hxx'.symm) =
      Y.presheaf.stalkSpecializes (specializes_of_eq <| hxx' ▸ rfl) ≫ f.stalkMap x' := by
  subst hxx'
  simp

end Stalks

section OpenImmersion

/-- A morphism of locally monoidal spaces is an open immersion if its underlying morphism of
sheafed spaces is an open immersion. -/
abbrev IsOpenImmersion {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) : Prop :=
  SheafedSpace.IsOpenImmersion f.toShHom

/-- Restrict a locally monoidal space `X` to an open subset `U : TopologicalSpace.Opens X`. -/
@[expose] def restrict (X : LocallyMonoidalSpace.{u}) (U : TopologicalSpace.Opens X) :
    LocallyMonoidalSpace.{u} where
  toSheafedSpace := X.toSheafedSpace.restrict U.isOpenEmbedding

/-- The canonical inclusion from the open restriction `X.restrict U` to `X`. -/
@[expose] def ofRestrict (X : LocallyMonoidalSpace.{u}) (U : TopologicalSpace.Opens X) :
    X.restrict U ⟶ X :=
  ⟨X.toSheafedSpace.ofRestrict U.isOpenEmbedding, fun x =>
    @commMonCat_isLocalHom_of_isIso _ _ _
      (@SheafedSpace.IsOpenImmersion.stalk_iso _ _ _ _
        (X.toSheafedSpace.ofRestrict U.isOpenEmbedding)
        (SheafedSpace.IsOpenImmersion.ofRestrict X.toSheafedSpace U.isOpenEmbedding) _ x)⟩

instance isOpenImmersion_ofRestrict (X : LocallyMonoidalSpace.{u})
    (U : TopologicalSpace.Opens X) : IsOpenImmersion (X.ofRestrict U) :=
  SheafedSpace.IsOpenImmersion.ofRestrict X.toSheafedSpace U.isOpenEmbedding

@[simp]
theorem ofRestrict_base_apply (X : LocallyMonoidalSpace.{u}) (U : TopologicalSpace.Opens X)
    (x : U) : (X.ofRestrict U).base x = x.1 :=
  rfl

@[simp]
theorem range_ofRestrict (X : LocallyMonoidalSpace.{u}) (U : TopologicalSpace.Opens X) :
    Set.range (X.ofRestrict U).base = (U : Set X) :=
  Subtype.range_val

namespace IsOpenImmersion

instance (priority := 100) of_isIso {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsIso f] :
    IsOpenImmersion f :=
  SheafedSpace.IsOpenImmersion.of_isIso f.toShHom

instance comp {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] : IsOpenImmersion (f ≫ g) :=
  SheafedSpace.IsOpenImmersion.comp f.toShHom g.toShHom

instance mono {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    Mono f :=
  forgetToSheafedSpace.mono_of_mono_map (show Mono f.toShHom by infer_instance)

/-- An open immersion of locally monoidal spaces induces an isomorphism on stalks. -/
@[instance]
theorem stalkMap_isIso {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : IsIso (f.stalkMap x) :=
  SheafedSpace.IsOpenImmersion.stalk_iso f.toShHom x

/-- The open subset of the target given by the topological range of an open immersion. -/
@[expose] def opensRange {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [H : IsOpenImmersion f] :
    TopologicalSpace.Opens Y :=
  ⟨Set.range f.base, H.base_open.isOpen_range⟩

@[simp]
theorem coe_opensRange {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (opensRange f : Set Y) = Set.range f.base :=
  rfl

@[simp]
theorem mem_opensRange {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {y : Y} : y ∈ opensRange f ↔ ∃ x : X, f.base x = y :=
  Iff.rfl

theorem opensRange_of_isIso {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsIso f] :
    opensRange f = ⊤ :=
  TopologicalSpace.Opens.ext
    (Set.range_eq_univ.mpr (TopCat.homeoOfIso (forgetToTop.mapIso (asIso f))).surjective)

theorem isLocalHom_of_comp_openImmersion {X Y Z : LocallyMonoidalSpace.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (g : Z ⟶ Y)
    (hSh : Z.toSheafedSpace ⟶ X.toSheafedSpace)
    (hFac : hSh ≫ f.toShHom = g.toShHom) (z : Z) :
    IsLocalHom (hSh.hom.stalkMap z).hom := by
  have hFacHom : hSh.hom ≫ f.toHom = g.toHom := congrArg InducedCategory.Hom.hom hFac
  have hBase : f.toShHom.hom.base (hSh.hom.base z) = g.toShHom.hom.base z :=
    congrArg (fun k : Z.toPresheafedSpace ⟶ Y.toPresheafedSpace => k.base z) hFacHom
  have hComp := (PresheafedSpace.stalkMap.comp hSh.hom f.toShHom.hom z).symm.trans
    (PresheafedSpace.stalkMap.congr_hom _ _ hFacHom z)
  have hIso : IsIso (f.toShHom.hom.stalkMap (hSh.hom.base z)) :=
    stalkMap_isIso f (hSh.hom.base z)
  have hEq : hSh.hom.stalkMap z =
      inv (f.toShHom.hom.stalkMap (hSh.hom.base z)) ≫
        (eqToHom (by rw [hBase]) ≫ g.toShHom.hom.stalkMap z) := by
    rw [IsIso.eq_inv_comp]
    exact hComp
  rw [hEq]
  have _ : IsLocalHom (inv (f.toShHom.hom.stalkMap (hSh.hom.base z))).hom :=
    commMonCat_isLocalHom_of_isIso _
  have _ : IsLocalHom (eqToHom (by rw [hBase] :
      Y.presheaf.stalk (f.toShHom.hom.base (hSh.hom.base z)) =
        Y.presheaf.stalk (g.toShHom.hom.base z))).hom :=
    commMonCat_isLocalHom_of_isIso _
  have _ : IsLocalHom (g.toShHom.hom.stalkMap z).hom := g.2 z
  rw [CommMonCat.hom_comp, CommMonCat.hom_comp]
  exact MonoidHom.isLocalHom_comp _ _

/-- Lift a morphism `g : Z ⟶ Y` whose topological image is contained in the range of an open
immersion `f : X ⟶ Y` uniquely through `f`. -/
noncomputable def lift {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ Set.range f.base) : Z ⟶ X :=
  let hPsh : Z.toPresheafedSpace ⟶ X.toPresheafedSpace :=
    PresheafedSpace.IsOpenImmersion.lift f.toHom g.toHom hg
  let hSh : Z.toSheafedSpace ⟶ X.toSheafedSpace :=
    SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage hPsh
  have hFac : hSh ≫ f.toShHom = g.toShHom :=
    InducedCategory.hom_ext (PresheafedSpace.IsOpenImmersion.lift_fac f.toHom g.toHom hg)
  homMk hSh (isLocalHom_of_comp_openImmersion f g hSh hFac)

@[reassoc (attr := simp)]
theorem lift_fac {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ Set.range f.base) :
    lift f g hg ≫ f = g :=
  Hom.ext <| InducedCategory.hom_ext <|
    PresheafedSpace.IsOpenImmersion.lift_fac f.toHom g.toHom hg

theorem lift_uniq {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ Set.range f.base) (l : Z ⟶ X) (hl : l ≫ f = g) :
    l = lift f g hg := by
  rw [← cancel_mono f, hl, lift_fac]

@[reassoc]
theorem comp_lift {W X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ Set.range f.base) (k : W ⟶ Z) :
    k ≫ lift f g hg =
      lift f (k ≫ g) (Set.Subset.trans (Set.range_comp_subset_range k.base g.base) hg) := by
  simp [← cancel_mono f]

end IsOpenImmersion

instance ofRestrict_stalkMap_isIso (X : LocallyMonoidalSpace.{u}) (U : TopologicalSpace.Opens X)
    (x : X.restrict U) : IsIso ((X.ofRestrict U).stalkMap x) :=
  IsOpenImmersion.stalkMap_isIso (X.ofRestrict U) x

/-- Lift any morphism `g : Z ⟶ Y` with `Set.range g.base ⊆ U` uniquely through `Y.ofRestrict U`,
verifying `IsLocalHom` on stalks using that `ofRestrict` is an isomorphism on stalks. -/
noncomputable def lift {Y Z : LocallyMonoidalSpace.{u}} (U : TopologicalSpace.Opens Y)
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ (U : Set Y)) : Z ⟶ Y.restrict U :=
  IsOpenImmersion.lift (Y.ofRestrict U) g (by simpa [range_ofRestrict] using hg)

@[reassoc (attr := simp)]
theorem lift_ofRestrict {Y Z : LocallyMonoidalSpace.{u}} (U : TopologicalSpace.Opens Y)
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ (U : Set Y)) :
    LocallyMonoidalSpace.lift U g hg ≫ Y.ofRestrict U = g :=
  IsOpenImmersion.lift_fac (Y.ofRestrict U) g _

theorem lift_uniq {Y Z : LocallyMonoidalSpace.{u}} (U : TopologicalSpace.Opens Y)
    (g : Z ⟶ Y) (hg : Set.range g.base ⊆ (U : Set Y))
    (l : Z ⟶ Y.restrict U) (hl : l ≫ Y.ofRestrict U = g) :
    l = LocallyMonoidalSpace.lift U g hg :=
  IsOpenImmersion.lift_uniq (Y.ofRestrict U) g _ l hl

@[simp]
theorem opensRange_ofRestrict (X : LocallyMonoidalSpace.{u}) (U : TopologicalSpace.Opens X) :
    IsOpenImmersion.opensRange (X.ofRestrict U) = U :=
  TopologicalSpace.Opens.ext Subtype.range_val

namespace IsOpenImmersion

/-- An open immersion `f : X ⟶ Y` identifies `X` isomorphically with `Y.restrict (opensRange f)`. -/
noncomputable def isoRestrict {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : X ≅ Y.restrict (opensRange f) where
  hom := LocallyMonoidalSpace.lift (opensRange f) f (le_of_eq rfl)
  inv := IsOpenImmersion.lift f (Y.ofRestrict (opensRange f))
    (le_of_eq (range_ofRestrict Y (opensRange f)))
  hom_inv_id := by rw [← cancel_mono f]; simp
  inv_hom_id := by rw [← cancel_mono (Y.ofRestrict (opensRange f))]; simp

@[reassoc (attr := simp)]
theorem isoRestrict_hom_ofRestrict {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    (isoRestrict f).hom ≫ Y.ofRestrict (opensRange f) = f :=
  lift_ofRestrict (opensRange f) f (le_of_eq rfl)

@[reassoc (attr := simp)]
theorem isoRestrict_inv_ofRestrict {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    (isoRestrict f).inv ≫ f = Y.ofRestrict (opensRange f) :=
  lift_fac f (Y.ofRestrict (opensRange f)) _

@[simp]
theorem isoRestrict_hom_base_apply {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) :
    ((isoRestrict f).hom.base x).1 = f.base x :=
  congrArg (fun k : X ⟶ Y => k.base x) (isoRestrict_hom_ofRestrict f)

/-- Two open immersions with equal topological range have isomorphic sources. -/
noncomputable def isoOfRangeEq {X Y Z : LocallyMonoidalSpace.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] (e : Set.range f.base = Set.range g.base) :
    X ≅ Y where
  hom := lift g f (le_of_eq e)
  inv := lift f g (le_of_eq e.symm)
  hom_inv_id := by rw [← cancel_mono f]; simp
  inv_hom_id := by rw [← cancel_mono g]; simp

/-- A surjective open immersion of locally monoidal spaces is an isomorphism. -/
theorem to_iso {X Y : LocallyMonoidalSpace.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [Epi f.base] : IsIso f := by
  rw [← isIso_iff_of_reflects_iso _ forgetToSheafedSpace]
  exact SheafedSpace.IsOpenImmersion.to_iso f.toShHom

/-- If `h ≫ f` and `f` are open immersions, then `h` is an open immersion. -/
theorem of_comp {X Y Z : LocallyMonoidalSpace.{u}} (h : X ⟶ Y) (f : Y ⟶ Z)
    [Hf : IsOpenImmersion f] [Hhf : IsOpenImmersion (h ≫ f)] : IsOpenImmersion h := by
  have hBase : IsOpenEmbedding h.base := by
    refine ⟨IsEmbedding.of_comp h.base.hom.continuous f.base.hom.continuous
      Hhf.base_open.toIsEmbedding, ?_⟩
    have hImg : Set.range h.base = f.base ⁻¹' Set.range (h ≫ f).base := by
      ext y
      simp only [Set.mem_range, comp_base_apply, Set.mem_preimage]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, hy⟩
        exact ⟨x, Hf.base_open.injective hy⟩
    rw [hImg]
    exact Hhf.base_open.isOpen_range.preimage f.base.hom.continuous
  have _ : ∀ x : X, IsIso (h.toShHom.hom.stalkMap x) := by
    intro x
    have hComp : (h ≫ f).toShHom.hom.stalkMap x =
        f.toShHom.hom.stalkMap (h.base x) ≫ h.toShHom.hom.stalkMap x :=
      PresheafedSpace.stalkMap.comp h.toHom f.toHom x
    have hIsoComp : IsIso ((h ≫ f).toShHom.hom.stalkMap x) := stalkMap_isIso (h ≫ f) x
    have _ : IsIso (f.toShHom.hom.stalkMap (h.base x)) := stalkMap_isIso f (h.base x)
    have _ : IsIso (f.toShHom.hom.stalkMap (h.base x) ≫ h.toShHom.hom.stalkMap x) := by
      rw [← hComp]
      exact hIsoComp
    exact IsIso.of_isIso_comp_left (f.toShHom.hom.stalkMap (h.base x)) (h.toShHom.hom.stalkMap x)
  exact SheafedSpace.IsOpenImmersion.of_stalk_iso h.toShHom hBase

end IsOpenImmersion

end OpenImmersion

section BasicOpen

/-- The distinguished open locus `D(s) ⊆ U` where the germ of a section `s` is invertible in the
stalk monoid. -/
@[expose] noncomputable def basicOpen (X : LocallyMonoidalSpace.{u}) {U : Opens X}
    (s : X.presheaf.obj (op U)) : Opens X where
  carrier := { x : X | ∃ hx : x ∈ U, IsUnit (X.presheaf.germ U x hx s) }
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, u, hu⟩
    obtain ⟨V, hxV, t, ht⟩ := X.presheaf.exists_germ_eq u.inv
    let V' : Opens X := U ⊓ V
    have hxV' : x ∈ V' := ⟨hxU, hxV⟩
    have hProdGerm :
        X.presheaf.germ V' x hxV'
            (X.presheaf.map (homOfLE inf_le_left).op s *
              X.presheaf.map (homOfLE inf_le_right).op t) =
          X.presheaf.germ V' x hxV' 1 := by
      rw [map_mul, map_one, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, ← hu, ht, Units.val_inv]
    obtain ⟨W, hxW, i₁, i₂, heq⟩ :=
      X.presheaf.germ_eq x hxV' hxV' _ 1 hProdGerm
    have hWleU : W ≤ U := i₁.le.trans inf_le_left
    refine mem_nhds_iff.mpr ⟨W, fun y hyW => ⟨hWleU hyW, ?_⟩, W.isOpen, hxW⟩
    have hGerm :
        X.presheaf.germ U y (hWleU hyW) s *
            X.presheaf.germ W y hyW
              (X.presheaf.map i₁.op (X.presheaf.map (homOfLE inf_le_right).op t)) =
          1 := by
      have hRes :
          X.presheaf.germ U y (hWleU hyW) s =
            X.presheaf.germ W y hyW
              (X.presheaf.map i₁.op (X.presheaf.map (homOfLE inf_le_left).op s)) := by
        rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
      rw [hRes, ← map_mul]
      have hMul :
          X.presheaf.map i₁.op (X.presheaf.map (homOfLE inf_le_left).op s) *
              X.presheaf.map i₁.op (X.presheaf.map (homOfLE inf_le_right).op t) =
            1 := by
        rw [← map_mul, heq, map_one]
      rw [hMul, map_one]
    exact IsUnit.of_mul_eq_one _ hGerm

theorem mem_basicOpen_iff (X : LocallyMonoidalSpace.{u}) {U : Opens X}
    (s : X.presheaf.obj (op U)) {x : X} :
    x ∈ X.basicOpen s ↔ ∃ hx : x ∈ U, IsUnit (X.presheaf.germ U x hx s) :=
  Iff.rfl

theorem basicOpen_le (X : LocallyMonoidalSpace.{u}) {U : Opens X}
    (s : X.presheaf.obj (op U)) : X.basicOpen s ≤ U :=
  fun _ h => h.1

theorem isUnit_germ_of_mem_basicOpen (X : LocallyMonoidalSpace.{u}) {U : Opens X}
    (s : X.presheaf.obj (op U)) {x : X} (hx : x ∈ X.basicOpen s) :
    IsUnit (X.presheaf.germ U x (X.basicOpen_le s hx) s) :=
  ((mem_basicOpen_iff X s).mp hx).2

/-- Restricting a section `s` to any open subset `V ≤ X.basicOpen s` yields a unit in the
commutative monoid `X.presheaf.obj (op V)`. -/
theorem isUnit_map_basicOpen (X : LocallyMonoidalSpace.{u}) {U V : Opens X}
    (s : X.presheaf.obj (op U)) (hV : V ≤ X.basicOpen s) :
    IsUnit (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le s))).op s) := by
  classical
  have hcover : ∀ y : V,
      ∃ (W : Opens X) (hWV : W ≤ V), y.1 ∈ W ∧
        IsUnit (X.presheaf.map (homOfLE (hWV.trans (hV.trans (X.basicOpen_le s)))).op s) := by
    intro y
    obtain ⟨hyU, hyu⟩ := (mem_basicOpen_iff X s).mp (hV y.2)
    obtain ⟨W₀, hyW₀, t, ht⟩ := X.presheaf.exists_germ_eq hyu.unit.inv
    let V' : Opens X := V ⊓ W₀
    have hyV' : y.1 ∈ V' := ⟨y.2, hyW₀⟩
    have hProd :
        X.presheaf.germ V' y.1 hyV'
            (X.presheaf.map (homOfLE (inf_le_left.trans (hV.trans (X.basicOpen_le s)))).op s *
              X.presheaf.map (homOfLE inf_le_right).op t) =
          X.presheaf.germ V' y.1 hyV' 1 := by
      rw [map_mul, map_one, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, ← hyu.unit_spec, ht, Units.val_inv]
    obtain ⟨W, hyW, i₁, i₂, heq⟩ := X.presheaf.germ_eq y.1 hyV' hyV' _ 1 hProd
    refine ⟨W, i₁.le.trans inf_le_left, hyW, ?_⟩
    refine IsUnit.of_mul_eq_one
      (X.presheaf.map i₁.op (X.presheaf.map (homOfLE inf_le_right).op t)) ?_
    rw [map_mul, ← CommMonCat.comp_apply, ← Functor.map_comp] at heq
    exact heq.trans (map_one _)
  choose W hWV hyW hUnit using hcover
  have hSup : iSup W = V :=
    le_antisymm (iSup_le hWV) fun z hzV => Opens.mem_iSup.mpr ⟨⟨z, hzV⟩, hyW ⟨z, hzV⟩⟩
  let invSec : ∀ y : V, X.presheaf.obj (op (W y)) := fun y => (hUnit y).unit.inv
  have hCompat : ∀ y₁ y₂ : V,
      X.presheaf.map (homOfLE inf_le_left).op (invSec y₁) =
        X.presheaf.map (homOfLE inf_le_right).op (invSec y₂) := by
    intro y₁ y₂
    have h1 :
        X.presheaf.map (homOfLE (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)).op (invSec y₁) *
          X.presheaf.map (homOfLE ((inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁).trans
            (hWV y₁ |>.trans (hV.trans (X.basicOpen_le s))))).op s = 1 := by
      have hmul : invSec y₁ *
          X.presheaf.map (homOfLE ((hWV y₁).trans (hV.trans (X.basicOpen_le s)))).op s = 1 := by
        have h := (hUnit y₁).unit.inv_val
        rw [(hUnit y₁).unit_spec] at h
        exact h
      have hmap := congrArg (X.presheaf.map (homOfLE (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)).op).hom
        hmul
      rw [map_mul, map_one, ← CommMonCat.comp_apply, ← Functor.map_comp] at hmap
      exact hmap
    have h2 :
        X.presheaf.map (homOfLE ((inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂).trans
            (hWV y₂ |>.trans (hV.trans (X.basicOpen_le s))))).op s *
          X.presheaf.map (homOfLE (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂)).op (invSec y₂) = 1 := by
      have hmul :
          X.presheaf.map (homOfLE ((hWV y₂).trans (hV.trans (X.basicOpen_le s)))).op s *
            invSec y₂ = 1 := by
        have h := (hUnit y₂).unit.val_inv
        rw [(hUnit y₂).unit_spec] at h
        exact h
      have hmap := congrArg (X.presheaf.map (homOfLE (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂)).op).hom
        hmul
      rw [map_mul, map_one, ← CommMonCat.comp_apply, ← Functor.map_comp] at hmap
      exact hmap
    calc
      X.presheaf.map (homOfLE (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)).op (invSec y₁)
        = X.presheaf.map (homOfLE (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)).op (invSec y₁) * 1 :=
            (mul_one _).symm
      _ = X.presheaf.map (homOfLE (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)).op (invSec y₁) *
            (X.presheaf.map (homOfLE ((inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂).trans
              (hWV y₂ |>.trans (hV.trans (X.basicOpen_le s))))).op s *
              X.presheaf.map (homOfLE (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂)).op (invSec y₂)) := by
            rw [h2]
      _ = (X.presheaf.map (homOfLE (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)).op (invSec y₁) *
            X.presheaf.map (homOfLE ((inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁).trans
              (hWV y₁ |>.trans (hV.trans (X.basicOpen_le s))))).op s) *
            X.presheaf.map (homOfLE (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂)).op (invSec y₂) := by
            rw [← mul_assoc]
      _ = X.presheaf.map (homOfLE (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂)).op (invSec y₂) := by
            rw [h1, one_mul]
  have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (F := X.presheaf)).mp X.sheaf.2
  obtain ⟨tSup, htSup, _⟩ := hsh W invSec hCompat
  let t : X.presheaf.obj (op V) := X.presheaf.map (eqToHom hSup.symm).op tSup
  refine IsUnit.of_mul_eq_one t ?_
  have hCompatOne : ∀ y₁ y₂ : V,
      X.presheaf.map (homOfLE inf_le_left).op (1 : X.presheaf.obj (op (W y₁))) =
        X.presheaf.map (homOfLE inf_le_right).op (1 : X.presheaf.obj (op (W y₂))) := by
    intro _ _
    simp
  obtain ⟨uSup, _, huUniq⟩ := hsh W (fun _ => 1) hCompatOne
  have hMulSup :
      X.presheaf.map (eqToHom hSup).op
          (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le s))).op s * t) =
        X.presheaf.map (eqToHom hSup).op 1 := by
    have hu1 :
        X.presheaf.map (eqToHom hSup).op
            (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le s))).op s * t) = uSup := by
      apply huUniq
      intro y
      rw [← CommMonCat.comp_apply, ← Functor.map_comp]
      change X.presheaf.map (homOfLE (hWV y)).op
          (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le s))).op s * t) = 1
      rw [map_mul]
      have ht : X.presheaf.map (homOfLE (hWV y)).op t = invSec y := by
        dsimp [t]
        rw [← CommMonCat.comp_apply, ← Functor.map_comp]
        exact htSup y
      have hres :
          X.presheaf.map (homOfLE (hWV y)).op
              (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le s))).op s) =
            X.presheaf.map (homOfLE ((hWV y).trans (hV.trans (X.basicOpen_le s)))).op s := by
        rw [← CommMonCat.comp_apply, ← Functor.map_comp]
        rfl
      rw [ht, hres]
      have hfin := (hUnit y).unit.val_inv
      rw [(hUnit y).unit_spec] at hfin
      exact hfin
    have hu2 : X.presheaf.map (eqToHom hSup).op (1 : X.presheaf.obj (op V)) = uSup := by
      apply huUniq
      intro y
      simp
    exact hu1.trans hu2.symm
  exact (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (eqToHom hSup).op)).1 hMulSup

end BasicOpen

end LocallyMonoidalSpace

end AlgebraicGeometry

end PaperLib
