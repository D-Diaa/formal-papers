module

public import PaperLib.CategoryTheory.OmegaCategory.Subobject
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Bundled Categories of $\omega^+$-Categories, $\omega$-Categories, and Strict $n$-Categories

This module bundles Street's single-sorted strict higher categories
(`CategoryTheory.StreetOmegaPlusCat`) into `Mathlib` categories `CategoryTheory.OmegaPlusCat`,
`CategoryTheory.OmegaCat`, and `CategoryTheory.StrictNCat n`, establishes their coreflective
adjunctions, and provides functorial total-arrow bridges from `Cat`:
1. **Bundled $\omega^+$-Categories**:
   The bundled category `CategoryTheory.OmegaPlusCat`, morphisms `OmegaPlusCat.Hom`, bijective
   inverse isomorphisms `OmegaPlusCat.isoOfBijective`, and the total-arrow functor
   `OmegaPlusCat.arrowFunctor : Cat.{u, u} ⥤ OmegaPlusCat.{u}`.
2. **Bundled $\omega$-Categories and Cellular Coreflection**:
   The bundled category `CategoryTheory.OmegaCat`, full and faithful subcategory inclusion
   `OmegaCat.forgetToOmegaPlusCat`, cellular coreflector `OmegaCat.cellFunctor`, coreflective
   adjunction `OmegaCat.forgetCellAdjunction` (`Coreflective`) with invertible unit, and the
   total-arrow functor `OmegaCat.arrowFunctor`.
3. **Bundled Strict $n$-Categories and Truncation Coreflections**:
   The bundled category `CategoryTheory.StrictNCat n`, full and faithful inclusions
   `StrictNCat.forgetToOmegaCat n` and `StrictNCat.forgetToOmegaPlusCat n`, $n$-truncation functor
   `StrictNCat.truncFunctor n`, coreflective adjunctions `StrictNCat.forgetTruncAdjunction n` and
   `StrictNCat.forgetCellTruncAdjunction n` (`Coreflective`) with invertible units, and the
   total-arrow functor `StrictNCat.arrowFunctor`.

## Main declarations

- `CategoryTheory.OmegaPlusCat`, `CategoryTheory.OmegaCat`, `CategoryTheory.StrictNCat`
- `CategoryTheory.OmegaPlusCat.ofArrow`, `CategoryTheory.OmegaPlusCat.arrowFunctor`
- `CategoryTheory.OmegaCat.forgetToOmegaPlusCat`, `CategoryTheory.OmegaCat.cellFunctor`,
  `CategoryTheory.OmegaCat.forgetCellAdjunction`,
  `CategoryTheory.OmegaCat.instIsIsoForgetCellAdjunctionUnit`,
  `CategoryTheory.OmegaCat.instCoreflectiveForgetToOmegaPlusCat`,
  `CategoryTheory.OmegaCat.ofArrow`, `CategoryTheory.OmegaCat.arrowFunctor`
- `CategoryTheory.StrictNCat.forgetToOmegaCat`, `CategoryTheory.StrictNCat.truncFunctor`,
  `CategoryTheory.StrictNCat.forgetTruncAdjunction`,
  `CategoryTheory.StrictNCat.instIsIsoForgetTruncAdjunctionUnit`,
  `CategoryTheory.StrictNCat.instCoreflectiveForgetToOmegaCat`,
  `CategoryTheory.StrictNCat.ofArrow`, `CategoryTheory.StrictNCat.arrowFunctor`
- `CategoryTheory.StrictNCat.forgetToOmegaPlusCat`,
  `CategoryTheory.StrictNCat.forgetCellTruncAdjunction`,
  `CategoryTheory.StrictNCat.instIsIsoForgetCellTruncAdjunctionUnit`,
  `CategoryTheory.StrictNCat.instCoreflectiveForgetToOmegaPlusCat`
-/

@[expose] public section

section OmegaPlusCat

namespace CategoryTheory

universe u

/-- Bundled object of the category `OmegaPlusCat` of small single-sorted strict
$\omega^+$-categories. -/
structure OmegaPlusCat : Type (u + 1) where
  /-- Underlying cell type. -/
  Carrier : Type u
  /-- Single-sorted $\omega^+$-category structure on `Carrier`. -/
  str : StreetOmegaPlusCat Carrier

namespace OmegaPlusCat

/-- Projection of `OmegaPlusCat.mk` onto its underlying carrier type. -/
@[simp]
lemma mk_carrier (C : Type u) (s : StreetOmegaPlusCat C) :
    (OmegaPlusCat.mk C s).Carrier = C := rfl

/-- Projection of `OmegaPlusCat.mk` onto its `StreetOmegaPlusCat` structure. -/
@[simp]
lemma mk_str (C : Type u) (s : StreetOmegaPlusCat C) :
    (OmegaPlusCat.mk C s).str = s := rfl

/-- Coercion of a bundled `OmegaPlusCat` object to its underlying cell type. -/
instance instCoeSort : CoeSort OmegaPlusCat.{u} (Type u) := ⟨OmegaPlusCat.Carrier⟩

/-- Construct a bundled `OmegaPlusCat` from a carrier type and a `StreetOmegaPlusCat` structure. -/
def of (C : Type u) (D : StreetOmegaPlusCat C) : OmegaPlusCat.{u} :=
  ⟨C, D⟩

/-- Unfolding equation for `OmegaPlusCat.of`. -/
lemma of_def (C : Type u) (D : StreetOmegaPlusCat C) :
    of C D = ⟨C, D⟩ := rfl

/-- Underlying carrier type of `OmegaPlusCat.of C D`. -/
@[simp, grind =]
lemma of_carrier (C : Type u) (D : StreetOmegaPlusCat C) :
    (of C D).Carrier = C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaPlusCat.of C D`. -/
@[simp, grind =]
lemma of_str (C : Type u) (D : StreetOmegaPlusCat C) :
    (of C D).str = D := rfl

/-- `OmegaPlusCat.{u}` is nontrivial, witnessed by discrete $\omega^+$-categories on `PEmpty` and
`PUnit`. -/
instance instNontrivial : Nontrivial OmegaPlusCat.{u} :=
  ⟨⟨of PEmpty.{u + 1} (StreetOmegaPlusCat.discrete PEmpty.{u + 1}),
    of PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1}),
    fun h ↦ PEmpty.elim (cast (congrArg Carrier h).symm PUnit.unit)⟩⟩

/-- Morphism in `OmegaPlusCat` (an $\omega^+$-functor). -/
@[ext]
structure Hom (X Y : OmegaPlusCat.{u}) where
  /-- Underlying bundled `StreetOmegaPlusFunctor`. -/
  toFunctor : StreetOmegaPlusFunctor X.str Y.str

/-- Projection of `OmegaPlusCat.Hom.mk` onto its underlying `StreetOmegaPlusFunctor`. -/
@[simp]
lemma Hom.mk_toFunctor {X Y : OmegaPlusCat.{u}} (F : StreetOmegaPlusFunctor X.str Y.str) :
    (Hom.mk F).toFunctor = F := rfl

/-- Underlying function of an `OmegaPlusCat.Hom`. -/
def Hom.fn {X Y : OmegaPlusCat.{u}} (F : Hom X Y) : X → Y :=
  F.toFunctor.toFun

/-- Unfolding equation for `OmegaPlusCat.Hom.fn`. -/
lemma Hom.fn_def {X Y : OmegaPlusCat.{u}} (F : Hom X Y) :
    F.fn = F.toFunctor.toFun := rfl

/-- Underlying function of `OmegaPlusCat.Hom.mk`. -/
@[simp, grind =]
lemma Hom.mk_fn {X Y : OmegaPlusCat.{u}} (F : StreetOmegaPlusFunctor X.str Y.str) :
    (Hom.mk F).fn = F.toFun := rfl

/-- The underlying map of any morphism in `OmegaPlusCat` satisfies `IsOmegaPlusFunctor`. -/
lemma Hom.isFunctor {X Y : OmegaPlusCat.{u}} (F : Hom X Y) :
    IsOmegaPlusFunctor X.str Y.str F.fn :=
  F.toFunctor.isOmegaPlusFunctor

/-- Construct a morphism in `OmegaPlusCat` from a map and an `IsOmegaPlusFunctor` proof. -/
def Hom.mk' {X Y : OmegaPlusCat.{u}} (f : X → Y) (hf : IsOmegaPlusFunctor X.str Y.str f) :
    Hom X Y :=
  ⟨StreetOmegaPlusFunctor.ofIsOmegaPlusFunctor f hf⟩

/-- Unfolding equation for `OmegaPlusCat.Hom.mk'`. -/
lemma Hom.mk'_def {X Y : OmegaPlusCat.{u}} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) :
    Hom.mk' f hf = ⟨StreetOmegaPlusFunctor.ofIsOmegaPlusFunctor f hf⟩ := rfl

/-- Underlying function of `OmegaPlusCat.Hom.mk'`. -/
@[simp, grind =]
lemma Hom.mk'_fn {X Y : OmegaPlusCat.{u}} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) :
    (Hom.mk' f hf).fn = f := rfl

/-- Two morphisms in `OmegaPlusCat` are equal if their underlying maps coincide. -/
lemma Hom.ext_fn {X Y : OmegaPlusCat.{u}} {F G : Hom X Y} (h : F.fn = G.fn) : F = G :=
  Hom.ext (StreetOmegaPlusFunctor.ext h)

/-- Category structure on `OmegaPlusCat.{u}` with $\omega^+$-functors as morphisms. -/
instance instCategory : Category.{u} OmegaPlusCat.{u} where
  Hom := Hom
  id X := ⟨StreetOmegaPlusFunctor.id X.str⟩
  comp F G := ⟨F.toFunctor.comp G.toFunctor⟩
  id_comp _ := Hom.ext_fn rfl
  comp_id _ := Hom.ext_fn rfl
  assoc _ _ _ := Hom.ext_fn rfl

/-- Underlying function of the identity morphism in `OmegaPlusCat`. -/
@[simp, grind =]
lemma id_fn (X : OmegaPlusCat.{u}) : Hom.fn (𝟙 X) = _root_.id := rfl

/-- Underlying function of a composite morphism in `OmegaPlusCat`. -/
@[simp, grind =]
lemma comp_fn {X Y Z : OmegaPlusCat.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    Hom.fn (F ≫ G) = G.fn ∘ F.fn := rfl

/-- Construct an isomorphism `X ≅ Y` in `OmegaPlusCat` from an $\omega^+$-functor `G : Y ⟶ X`
and a set-theoretic two-sided inverse `f : X → Y`. -/
def isoOfBijective {X Y : OmegaPlusCat.{u}} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) : X ≅ Y where
  hom := Hom.mk' f (IsOmegaPlusFunctor.of_bijective_inv G.isFunctor hfg hgf)
  inv := G
  hom_inv_id := Hom.ext_fn (funext hfg)
  inv_hom_id := Hom.ext_fn (funext hgf)

/-- Underlying function of the forward morphism of `OmegaPlusCat.isoOfBijective`. -/
@[simp, grind =]
lemma isoOfBijective_hom_fn {X Y : OmegaPlusCat.{u}} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) :
    (isoOfBijective f G hfg hgf).hom.fn = f := rfl

/-- Unfolding equation for `OmegaPlusCat.isoOfBijective`. -/
lemma isoOfBijective_def {X Y : OmegaPlusCat.{u}} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) :
    isoOfBijective f G hfg hgf =
      { hom := Hom.mk' f (IsOmegaPlusFunctor.of_bijective_inv G.isFunctor hfg hgf)
        inv := G
        hom_inv_id := Hom.ext_fn (funext hfg)
        inv_hom_id := Hom.ext_fn (funext hgf) } := rfl

/-- Inverse morphism of `OmegaPlusCat.isoOfBijective`. -/
@[simp, grind =]
lemma isoOfBijective_inv {X Y : OmegaPlusCat.{u}} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) :
    (isoOfBijective f G hfg hgf).inv = G := rfl

/-- Bundled `OmegaPlusCat` associated to a small Mathlib category `C` via `Arrow C`. -/
def ofArrow (C : Type u) [SmallCategory C] : OmegaPlusCat.{u} :=
  of (Arrow C) (StreetOmegaPlusCat.ofArrow C)

/-- Unfolding equation for `OmegaPlusCat.ofArrow`. -/
lemma ofArrow_def (C : Type u) [SmallCategory C] :
    ofArrow C = of (Arrow C) (StreetOmegaPlusCat.ofArrow C) := rfl

/-- Underlying carrier type of `OmegaPlusCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_carrier (C : Type u) [SmallCategory C] :
    (ofArrow C).Carrier = Arrow C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaPlusCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_str (C : Type u) [SmallCategory C] :
    (ofArrow C).str = StreetOmegaPlusCat.ofArrow C := rfl

/-- Canonical functor `Cat.{u, u} ⥤ OmegaPlusCat.{u}` sending a small Mathlib category `C` to
`OmegaPlusCat.ofArrow C` and a functor `F` to `F.mapArrow.obj`. -/
@[simps]
def arrowFunctor : Cat.{u, u} ⥤ OmegaPlusCat.{u} where
  obj C := ofArrow C
  map F := ⟨StreetOmegaPlusFunctor.ofFunctor F.toFunctor⟩
  map_id C := Hom.ext_fn <| funext fun (f : Arrow C) ↦ by
    change (StreetOmegaPlusFunctor.ofFunctor (Cat.Hom.toFunctor (𝟙 C))).toFun f = f
    simp only [Cat.Hom.id_toFunctor, StreetOmegaPlusFunctor.ofFunctor_toFun,
      Functor.mapArrow_obj, Functor.id_map, Arrow.mk_eq]
  map_comp {C D E} F G := Hom.ext_fn <| funext fun (f : Arrow C) ↦ by
    change (StreetOmegaPlusFunctor.ofFunctor (Cat.Hom.toFunctor (F ≫ G))).toFun f =
      (StreetOmegaPlusFunctor.ofFunctor G.toFunctor).toFun
        ((StreetOmegaPlusFunctor.ofFunctor F.toFunctor).toFun f)
    simp only [Cat.Hom.comp_toFunctor, StreetOmegaPlusFunctor.ofFunctor_toFun,
      Functor.mapArrow_obj, Arrow.mk_hom, Functor.comp_map]

/-- Unfolding equation for `OmegaPlusCat.arrowFunctor`. -/
lemma arrowFunctor_def :
    arrowFunctor.{u} =
      { obj := fun C ↦ ofArrow C
        map := fun F ↦ ⟨StreetOmegaPlusFunctor.ofFunctor F.toFunctor⟩
        map_id := arrowFunctor.map_id
        map_comp := arrowFunctor.map_comp } := rfl

end OmegaPlusCat

end CategoryTheory

end OmegaPlusCat

section OmegaCat

namespace CategoryTheory

universe u

/-- Bundled object of the category `OmegaCat` of small single-sorted strict $\omega$-categories. -/
structure OmegaCat : Type (u + 1) where
  /-- Underlying cell type. -/
  Carrier : Type u
  /-- Single-sorted $\omega^+$-category structure on `Carrier`. -/
  str : StreetOmegaPlusCat Carrier
  /-- Cellularity proof witnessing that `str` is a strict $\omega$-category. -/
  [isOmegaCat : IsOmegaCat str]

namespace OmegaCat

attribute [instance] isOmegaCat

/-- Projection of `OmegaCat.mk` onto its underlying carrier type. -/
@[simp]
lemma mk_carrier (C : Type u) (s : StreetOmegaPlusCat C) [IsOmegaCat s] :
    (OmegaCat.mk C s).Carrier = C := rfl

/-- Projection of `OmegaCat.mk` onto its `StreetOmegaPlusCat` structure. -/
@[simp]
lemma mk_str (C : Type u) (s : StreetOmegaPlusCat C) [IsOmegaCat s] :
    (OmegaCat.mk C s).str = s := rfl

/-- Coercion of a bundled `OmegaCat` object to its underlying cell type. -/
instance instCoeSort : CoeSort OmegaCat.{u} (Type u) := ⟨OmegaCat.Carrier⟩

/-- Construct a bundled `OmegaCat` from a carrier type and a `StreetOmegaPlusCat` equipped with
`[IsOmegaCat D]`. -/
def of (C : Type u) (D : StreetOmegaPlusCat C) [IsOmegaCat D] : OmegaCat.{u} :=
  ⟨C, D⟩

/-- Unfolding equation for `OmegaCat.of`. -/
lemma of_def (C : Type u) (D : StreetOmegaPlusCat C) [IsOmegaCat D] :
    of C D = ⟨C, D⟩ := rfl

/-- Underlying carrier type of `OmegaCat.of C D`. -/
@[simp, grind =]
lemma of_carrier (C : Type u) (D : StreetOmegaPlusCat C) [IsOmegaCat D] :
    (of C D).Carrier = C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaCat.of C D`. -/
@[simp, grind =]
lemma of_str (C : Type u) (D : StreetOmegaPlusCat C) [IsOmegaCat D] :
    (of C D).str = D := rfl

/-- `OmegaCat.{u}` is nontrivial, witnessed by discrete $\omega$-categories on `PEmpty` and
`PUnit`. -/
instance instNontrivial : Nontrivial OmegaCat.{u} :=
  ⟨⟨of PEmpty.{u + 1} (StreetOmegaPlusCat.discrete PEmpty.{u + 1}),
    of PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1}),
    fun h ↦ PEmpty.elim (cast (congrArg Carrier h).symm PUnit.unit)⟩⟩

/-- Underlying `OmegaPlusCat` of an `OmegaCat`. -/
def toOmegaPlusCat (X : OmegaCat.{u}) : OmegaPlusCat.{u} :=
  OmegaPlusCat.of X X.str

/-- Unfolding equation for `OmegaCat.toOmegaPlusCat`. -/
lemma toOmegaPlusCat_def (X : OmegaCat.{u}) :
    X.toOmegaPlusCat = OmegaPlusCat.of X X.str := rfl

/-- Underlying carrier type of `X.toOmegaPlusCat`. -/
@[simp, grind =]
lemma toOmegaPlusCat_carrier (X : OmegaCat.{u}) : X.toOmegaPlusCat.Carrier = X := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `X.toOmegaPlusCat`. -/
@[simp, grind =]
lemma toOmegaPlusCat_str (X : OmegaCat.{u}) : X.toOmegaPlusCat.str = X.str := rfl

/-- Full subcategory structure on `OmegaCat.{u}` induced by `OmegaPlusCat.{u}`. -/
instance instCategory : Category.{u} OmegaCat.{u} where
  Hom X Y := X.toOmegaPlusCat ⟶ Y.toOmegaPlusCat
  id X := 𝟙 X.toOmegaPlusCat
  comp F G := F ≫ G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Underlying function of the identity morphism in `OmegaCat`. -/
@[simp, grind =]
lemma id_fn (X : OmegaCat.{u}) : OmegaPlusCat.Hom.fn (𝟙 X) = _root_.id := rfl

/-- Underlying function of a composite morphism in `OmegaCat`. -/
@[simp, grind =]
lemma comp_fn {X Y Z : OmegaCat.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    OmegaPlusCat.Hom.fn (F ≫ G) = G.fn ∘ F.fn := rfl

/-- Construct a morphism `X ⟶ Y` in `OmegaCat` from an `IsOmegaPlusFunctor`. -/
def Hom.mk' {X Y : OmegaCat.{u}} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) : X ⟶ Y :=
  OmegaPlusCat.Hom.mk' (X := X.toOmegaPlusCat) (Y := Y.toOmegaPlusCat) f hf

/-- Unfolding equation for `OmegaCat.Hom.mk'`. -/
lemma Hom.mk'_def {X Y : OmegaCat.{u}} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) :
    Hom.mk' f hf = OmegaPlusCat.Hom.mk' (X := X.toOmegaPlusCat) (Y := Y.toOmegaPlusCat) f hf := rfl

/-- Underlying function of `OmegaCat.Hom.mk'`. -/
@[simp, grind =]
lemma Hom.mk'_fn {X Y : OmegaCat.{u}} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) :
    OmegaPlusCat.Hom.fn (Hom.mk' f hf) = f := rfl

/-- The full and faithful inclusion functor `OmegaCat ⥤ OmegaPlusCat`. -/
@[simps]
def forgetToOmegaPlusCat : OmegaCat.{u} ⥤ OmegaPlusCat.{u} where
  obj := toOmegaPlusCat
  map F := F

/-- Unfolding equation for `OmegaCat.forgetToOmegaPlusCat`. -/
lemma forgetToOmegaPlusCat_def :
    forgetToOmegaPlusCat.{u} =
      { obj := toOmegaPlusCat
        map := fun F ↦ F } := rfl

/-- The inclusion functor `OmegaCat ⥤ OmegaPlusCat` is full. -/
instance instFullForgetToOmegaPlusCat : forgetToOmegaPlusCat.{u}.Full where
  map_surjective F := ⟨F, rfl⟩

/-- The inclusion functor `OmegaCat ⥤ OmegaPlusCat` is faithful. -/
instance instFaithfulForgetToOmegaPlusCat : forgetToOmegaPlusCat.{u}.Faithful where
  map_injective h := h

/-- Right adjoint functor `cellFunctor : OmegaPlusCat ⥤ OmegaCat` ($\mathrm{Cell}$) extracting the
maximal cellular sub-$\omega$-category of an $\omega^+$-category. -/
@[simps]
def cellFunctor : OmegaPlusCat.{u} ⥤ OmegaCat.{u} where
  obj Y := OmegaCat.of Y.str.CellSub Y.str.cellSubCat
  map {Y Z} F := OmegaPlusCat.Hom.mk'
    (fun x ↦ ⟨F.fn x.1, F.isFunctor.map_isCell x.2⟩)
    (((IsOmegaPlusFunctor.subtypeVal Y.str Y.str.isSubClosed_isCell).comp F.isFunctor).codRestrict
      Z.str.isSubClosed_isCell fun x ↦ F.isFunctor.map_isCell x.2)
  map_id _ := OmegaPlusCat.Hom.ext_fn rfl
  map_comp _ _ := OmegaPlusCat.Hom.ext_fn rfl

/-- Unfolding equation for `OmegaCat.cellFunctor`. -/
lemma cellFunctor_def :
    cellFunctor.{u} =
      { obj := fun Y ↦ OmegaCat.of Y.str.CellSub Y.str.cellSubCat
        map := cellFunctor.map
        map_id := cellFunctor.map_id
        map_comp := cellFunctor.map_comp } := rfl

/-- Coreflection adjunction `forgetToOmegaPlusCat ⊣ cellFunctor` exhibiting `OmegaCat` as a
coreflective full subcategory of `OmegaPlusCat`. -/
def forgetCellAdjunction : forgetToOmegaPlusCat.{u} ⊣ cellFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun F := OmegaPlusCat.Hom.mk'
            (fun x ↦ ⟨F.fn x, F.isFunctor.map_isCell (X.isOmegaCat.isCell x)⟩)
            (F.isFunctor.codRestrict Y.str.isSubClosed_isCell
              fun x ↦ F.isFunctor.map_isCell (X.isOmegaCat.isCell x))
          invFun G := OmegaPlusCat.Hom.mk'
            (fun x ↦ (G.fn x).1)
            (G.isFunctor.comp (IsOmegaPlusFunctor.subtypeVal Y.str Y.str.isSubClosed_isCell))
          left_inv _ := OmegaPlusCat.Hom.ext_fn rfl
          right_inv _ := OmegaPlusCat.Hom.ext_fn rfl }
      homEquiv_naturality_left_symm _ _ := OmegaPlusCat.Hom.ext_fn rfl
      homEquiv_naturality_right _ _ := OmegaPlusCat.Hom.ext_fn rfl }

/-- Unfolding equation for `OmegaCat.forgetCellAdjunction`. -/
lemma forgetCellAdjunction_def :
    forgetCellAdjunction.{u} =
      Adjunction.mkOfHomEquiv
        { homEquiv := forgetCellAdjunction.homEquiv
          homEquiv_naturality_left_symm := fun _ _ ↦ OmegaPlusCat.Hom.ext_fn rfl
          homEquiv_naturality_right := fun _ _ ↦ OmegaPlusCat.Hom.ext_fn rfl } := by
  ext X
  exact OmegaPlusCat.Hom.ext_fn rfl

/-- Underlying value of the forward hom-equivalence of `forgetCellAdjunction`. -/
@[simp, grind =]
lemma forgetCellAdjunction_homEquiv_apply_fn_val (X : OmegaCat.{u}) (Y : OmegaPlusCat.{u})
    (F : forgetToOmegaPlusCat.obj X ⟶ Y) (x : X) :
    (((forgetCellAdjunction.homEquiv X Y F).fn x) : Y.str.CellSub).1 = F.fn x := rfl

/-- Underlying value of the inverse hom-equivalence of `forgetCellAdjunction`. -/
@[simp, grind =]
lemma forgetCellAdjunction_homEquiv_symm_apply_fn (X : OmegaCat.{u}) (Y : OmegaPlusCat.{u})
    (G : X ⟶ cellFunctor.obj Y) (x : X) :
    ((forgetCellAdjunction.homEquiv X Y).symm G).fn x = (G.fn x).1 := rfl

/-- Underlying value of the unit component of `forgetCellAdjunction`. -/
@[simp, grind =]
lemma forgetCellAdjunction_unit_app_fn_val (X : OmegaCat.{u}) (x : X) :
    (((forgetCellAdjunction.unit.app X).fn x) : X.str.CellSub).1 = x := rfl

/-- Underlying value of the counit component of `forgetCellAdjunction`. -/
@[simp, grind =]
lemma forgetCellAdjunction_counit_app_fn (Y : OmegaPlusCat.{u}) (x : Y.str.CellSub) :
    (forgetCellAdjunction.counit.app Y).fn x = x.1 := rfl

/-- The unit of `forgetCellAdjunction` is a natural isomorphism. -/
instance instIsIsoForgetCellAdjunctionUnit : IsIso forgetCellAdjunction.{u}.unit :=
  inferInstance

/-- `OmegaCat` is a coreflective full subcategory of `OmegaPlusCat` with right adjoint
`cellFunctor`. -/
instance instCoreflectiveForgetToOmegaPlusCat :
    Coreflective forgetToOmegaPlusCat.{u} where
  R := cellFunctor.{u}
  adj := forgetCellAdjunction.{u}

/-- Bundled `OmegaCat` associated to a small Mathlib category `C` via `Arrow C`. -/
def ofArrow (C : Type u) [SmallCategory C] : OmegaCat.{u} :=
  of (Arrow C) (StreetOmegaPlusCat.ofArrow C)

/-- Unfolding equation for `OmegaCat.ofArrow`. -/
lemma ofArrow_def (C : Type u) [SmallCategory C] :
    ofArrow C = of (Arrow C) (StreetOmegaPlusCat.ofArrow C) := rfl

/-- Underlying carrier type of `OmegaCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_carrier (C : Type u) [SmallCategory C] :
    (ofArrow C).Carrier = Arrow C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `OmegaCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_str (C : Type u) [SmallCategory C] :
    (ofArrow C).str = StreetOmegaPlusCat.ofArrow C := rfl

/-- `OmegaCat.ofArrow C` maps to `OmegaPlusCat.ofArrow C` under `toOmegaPlusCat`. -/
@[simp, grind =]
lemma ofArrow_toOmegaPlusCat (C : Type u) [SmallCategory C] :
    (ofArrow C).toOmegaPlusCat = OmegaPlusCat.ofArrow C := rfl

/-- Canonical functor `Cat.{u, u} ⥤ OmegaCat.{u}` sending a small Mathlib category `C` to
`OmegaCat.ofArrow C`. -/
@[simps]
def arrowFunctor : Cat.{u, u} ⥤ OmegaCat.{u} where
  obj C := ofArrow C
  map F := ⟨StreetOmegaPlusFunctor.ofFunctor F.toFunctor⟩
  map_id C := OmegaPlusCat.arrowFunctor.map_id C
  map_comp F G := OmegaPlusCat.arrowFunctor.map_comp F G

/-- Unfolding equation for `OmegaCat.arrowFunctor`. -/
lemma arrowFunctor_def :
    arrowFunctor.{u} =
      { obj := fun C ↦ ofArrow C
        map := fun F ↦ ⟨StreetOmegaPlusFunctor.ofFunctor F.toFunctor⟩
        map_id := arrowFunctor.map_id
        map_comp := arrowFunctor.map_comp } := rfl

/-- Composing `OmegaCat.arrowFunctor` with `forgetToOmegaPlusCat` recovers
`OmegaPlusCat.arrowFunctor`. -/
lemma arrowFunctor_comp_forgetToOmegaPlusCat :
    arrowFunctor.{u} ⋙ forgetToOmegaPlusCat.{u} = OmegaPlusCat.arrowFunctor.{u} := rfl

end OmegaCat

end CategoryTheory

end OmegaCat

section StrictNCat

namespace CategoryTheory

universe u

/-- Bundled object of the category `StrictNCat n` of small single-sorted strict $n$-categories. -/
structure StrictNCat (n : ℕ) : Type (u + 1) where
  /-- Underlying cell type. -/
  Carrier : Type u
  /-- Single-sorted $\omega^+$-category structure on `Carrier`. -/
  str : StreetOmegaPlusCat Carrier
  /-- Proof that `str` is a strict $n$-category. -/
  [isStrictNCat : IsStrictNCat n str]

namespace StrictNCat

attribute [instance] isStrictNCat

/-- Projection of `StrictNCat.mk` onto its underlying carrier type. -/
@[simp]
lemma mk_carrier {n : ℕ} (C : Type u) (s : StreetOmegaPlusCat C) [IsStrictNCat n s] :
    (StrictNCat.mk (n := n) C s).Carrier = C := rfl

/-- Projection of `StrictNCat.mk` onto its `StreetOmegaPlusCat` structure. -/
@[simp]
lemma mk_str {n : ℕ} (C : Type u) (s : StreetOmegaPlusCat C) [IsStrictNCat n s] :
    (StrictNCat.mk (n := n) C s).str = s := rfl

/-- Coercion of a bundled `StrictNCat n` object to its underlying cell type. -/
instance instCoeSort {n : ℕ} : CoeSort (StrictNCat.{u} n) (Type u) := ⟨StrictNCat.Carrier⟩

/-- Every `X : StrictNCat n` has a cellular underlying `StreetOmegaPlusCat`. -/
instance instIsOmegaCatStr {n : ℕ} (X : StrictNCat.{u} n) : IsOmegaCat X.str :=
  X.isStrictNCat.isOmegaCat

/-- Construct a bundled `StrictNCat n` from a carrier type and a `StreetOmegaPlusCat` equipped with
`[IsStrictNCat n D]`. -/
def of (n : ℕ) (C : Type u) (D : StreetOmegaPlusCat C) [IsStrictNCat n D] : StrictNCat.{u} n :=
  ⟨C, D⟩

/-- Unfolding equation for `StrictNCat.of`. -/
lemma of_def (n : ℕ) (C : Type u) (D : StreetOmegaPlusCat C) [IsStrictNCat n D] :
    of n C D = ⟨C, D⟩ := rfl

/-- Underlying carrier type of `StrictNCat.of n C D`. -/
@[simp, grind =]
lemma of_carrier (n : ℕ) (C : Type u) (D : StreetOmegaPlusCat C) [IsStrictNCat n D] :
    (of n C D).Carrier = C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `StrictNCat.of n C D`. -/
@[simp, grind =]
lemma of_str (n : ℕ) (C : Type u) (D : StreetOmegaPlusCat C) [IsStrictNCat n D] :
    (of n C D).str = D := rfl

/-- `StrictNCat.{u} n` is nontrivial for every $n \in \mathbb{N}$, witnessed by discrete strict
$n$-categories on `PEmpty` and `PUnit`. -/
instance instNontrivial (n : ℕ) : Nontrivial (StrictNCat.{u} n) :=
  ⟨⟨@of.{u} n PEmpty.{u + 1} (StreetOmegaPlusCat.discrete PEmpty.{u + 1})
      (IsStrictNCat.mono (Nat.zero_le n) inferInstance),
    @of.{u} n PUnit.{u + 1} (StreetOmegaPlusCat.discrete PUnit.{u + 1})
      (IsStrictNCat.mono (Nat.zero_le n) inferInstance),
    fun h ↦ PEmpty.elim (cast (congrArg Carrier h).symm PUnit.unit)⟩⟩

/-- Underlying `OmegaCat` of a `StrictNCat n`. -/
def toOmegaCat {n : ℕ} (X : StrictNCat.{u} n) : OmegaCat.{u} :=
  OmegaCat.of X X.str

/-- Unfolding equation for `StrictNCat.toOmegaCat`. -/
lemma toOmegaCat_def {n : ℕ} (X : StrictNCat.{u} n) :
    X.toOmegaCat = OmegaCat.of X X.str := rfl

/-- Underlying carrier type of `X.toOmegaCat`. -/
@[simp, grind =]
lemma toOmegaCat_carrier {n : ℕ} (X : StrictNCat.{u} n) : X.toOmegaCat.Carrier = X := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `X.toOmegaCat`. -/
@[simp, grind =]
lemma toOmegaCat_str {n : ℕ} (X : StrictNCat.{u} n) : X.toOmegaCat.str = X.str := rfl

/-- Underlying `OmegaPlusCat` of a `StrictNCat n`. -/
def toOmegaPlusCat {n : ℕ} (X : StrictNCat.{u} n) : OmegaPlusCat.{u} :=
  X.toOmegaCat.toOmegaPlusCat

/-- Unfolding equation for `StrictNCat.toOmegaPlusCat`. -/
lemma toOmegaPlusCat_def {n : ℕ} (X : StrictNCat.{u} n) :
    X.toOmegaPlusCat = X.toOmegaCat.toOmegaPlusCat := rfl

/-- Underlying carrier type of `X.toOmegaPlusCat`. -/
@[simp, grind =]
lemma toOmegaPlusCat_carrier {n : ℕ} (X : StrictNCat.{u} n) : X.toOmegaPlusCat.Carrier = X := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `X.toOmegaPlusCat`. -/
@[simp, grind =]
lemma toOmegaPlusCat_str {n : ℕ} (X : StrictNCat.{u} n) : X.toOmegaPlusCat.str = X.str := rfl

/-- Full subcategory structure on `StrictNCat.{u} n` induced by `OmegaCat.{u}`. -/
instance instCategory (n : ℕ) : Category.{u} (StrictNCat.{u} n) where
  Hom X Y := X.toOmegaCat ⟶ Y.toOmegaCat
  id X := 𝟙 X.toOmegaCat
  comp F G := F ≫ G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Underlying function of the identity morphism in `StrictNCat n`. -/
@[simp, grind =]
lemma id_fn {n : ℕ} (X : StrictNCat.{u} n) : OmegaPlusCat.Hom.fn (𝟙 X) = _root_.id := rfl

/-- Underlying function of a composite morphism in `StrictNCat n`. -/
@[simp, grind =]
lemma comp_fn {n : ℕ} {X Y Z : StrictNCat.{u} n} (F : X ⟶ Y) (G : Y ⟶ Z) :
    OmegaPlusCat.Hom.fn (F ≫ G) = G.fn ∘ F.fn := rfl

/-- Construct a morphism `X ⟶ Y` in `StrictNCat n` from an `IsOmegaPlusFunctor`. -/
def Hom.mk' {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) : X ⟶ Y :=
  OmegaPlusCat.Hom.mk' (X := X.toOmegaPlusCat) (Y := Y.toOmegaPlusCat) f hf

/-- Unfolding equation for `StrictNCat.Hom.mk'`. -/
lemma Hom.mk'_def {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) :
    Hom.mk' f hf = OmegaPlusCat.Hom.mk' (X := X.toOmegaPlusCat) (Y := Y.toOmegaPlusCat) f hf := rfl

/-- Underlying function of `StrictNCat.Hom.mk'`. -/
@[simp, grind =]
lemma Hom.mk'_fn {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y)
    (hf : IsOmegaPlusFunctor X.str Y.str f) :
    OmegaPlusCat.Hom.fn (Hom.mk' f hf) = f := rfl

/-- Construct an isomorphism `X ≅ Y` in `StrictNCat n` from a morphism `G : Y ⟶ X` and a
two-sided set-theoretic inverse `f : X → Y`. -/
def isoOfBijective {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) : X ≅ Y :=
  let iso := OmegaPlusCat.isoOfBijective (X := X.toOmegaPlusCat) (Y := Y.toOmegaPlusCat) f G hfg hgf
  { hom := iso.hom
    inv := iso.inv
    hom_inv_id := iso.hom_inv_id
    inv_hom_id := iso.inv_hom_id }

/-- Unfolding equation for `StrictNCat.isoOfBijective`. -/
lemma isoOfBijective_def {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) :
    isoOfBijective f G hfg hgf =
      let iso :=
        OmegaPlusCat.isoOfBijective (X := X.toOmegaPlusCat) (Y := Y.toOmegaPlusCat) f G hfg hgf
      { hom := iso.hom
        inv := iso.inv
        hom_inv_id := iso.hom_inv_id
        inv_hom_id := iso.inv_hom_id } := rfl

/-- Underlying function of the forward morphism of `StrictNCat.isoOfBijective`. -/
@[simp, grind =]
lemma isoOfBijective_hom_fn {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) :
    OmegaPlusCat.Hom.fn (isoOfBijective f G hfg hgf).hom = f := rfl

/-- Inverse morphism of `StrictNCat.isoOfBijective`. -/
@[simp, grind =]
lemma isoOfBijective_inv {n : ℕ} {X Y : StrictNCat.{u} n} (f : X → Y) (G : Y ⟶ X)
    (hfg : ∀ x : X, G.fn (f x) = x) (hgf : ∀ y : Y, f (G.fn y) = y) :
    (isoOfBijective f G hfg hgf).inv = G := rfl

/-- Full and faithful inclusion functor `StrictNCat n ⥤ OmegaCat`. -/
@[simps]
def forgetToOmegaCat (n : ℕ) : StrictNCat.{u} n ⥤ OmegaCat.{u} where
  obj := toOmegaCat
  map F := F

/-- Unfolding equation for `StrictNCat.forgetToOmegaCat`. -/
lemma forgetToOmegaCat_def (n : ℕ) :
    forgetToOmegaCat.{u} n =
      { obj := toOmegaCat
        map := fun F ↦ F } := rfl

/-- The inclusion functor `StrictNCat n ⥤ OmegaCat` is full. -/
instance instFullForgetToOmegaCat (n : ℕ) : (forgetToOmegaCat.{u} n).Full where
  map_surjective F := ⟨F, rfl⟩

/-- The inclusion functor `StrictNCat n ⥤ OmegaCat` is faithful. -/
instance instFaithfulForgetToOmegaCat (n : ℕ) : (forgetToOmegaCat.{u} n).Faithful where
  map_injective h := h

/-- Right-adjoint $n$-categorical truncation functor `truncFunctor n : OmegaCat ⥤ StrictNCat n`
($|-|_n$) discarding cells above dimension $n$. -/
@[simps]
def truncFunctor (n : ℕ) : OmegaCat.{u} ⥤ StrictNCat.{u} n where
  obj Y := StrictNCat.of n (Y.str.TruncSub n) (Y.str.truncSubCat n)
  map {Y Z} F := OmegaPlusCat.Hom.mk'
    (fun x ↦ ⟨F.fn x.1, F.isFunctor.map_isNCell x.2⟩)
    (((IsOmegaPlusFunctor.subtypeVal Y.str (Y.str.isSubClosed_isNCell n)).comp
      F.isFunctor).codRestrict (Z.str.isSubClosed_isNCell n)
      fun x ↦ F.isFunctor.map_isNCell x.2)
  map_id _ := OmegaPlusCat.Hom.ext_fn rfl
  map_comp _ _ := OmegaPlusCat.Hom.ext_fn rfl

/-- Unfolding equation for `StrictNCat.truncFunctor`. -/
lemma truncFunctor_def (n : ℕ) :
    truncFunctor.{u} n =
      { obj := fun Y ↦ StrictNCat.of n (Y.str.TruncSub n) (Y.str.truncSubCat n)
        map := (truncFunctor n).map
        map_id := (truncFunctor n).map_id
        map_comp := (truncFunctor n).map_comp } := rfl

/-- Coreflection adjunction `forgetToOmegaCat n ⊣ truncFunctor n` exhibiting `StrictNCat n` as a
coreflective full subcategory of `OmegaCat`. -/
def forgetTruncAdjunction (n : ℕ) : forgetToOmegaCat.{u} n ⊣ truncFunctor.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun F := OmegaPlusCat.Hom.mk'
            (fun x ↦ ⟨F.fn x, F.isFunctor.map_isNCell (X.isStrictNCat.isNCell x)⟩)
            (F.isFunctor.codRestrict (Y.str.isSubClosed_isNCell n)
              fun x ↦ F.isFunctor.map_isNCell (X.isStrictNCat.isNCell x))
          invFun G := OmegaPlusCat.Hom.mk'
            (fun x ↦ (G.fn x).1)
            (G.isFunctor.comp (IsOmegaPlusFunctor.subtypeVal Y.str (Y.str.isSubClosed_isNCell n)))
          left_inv _ := OmegaPlusCat.Hom.ext_fn rfl
          right_inv _ := OmegaPlusCat.Hom.ext_fn rfl }
      homEquiv_naturality_left_symm _ _ := OmegaPlusCat.Hom.ext_fn rfl
      homEquiv_naturality_right _ _ := OmegaPlusCat.Hom.ext_fn rfl }

/-- Unfolding equation for `StrictNCat.forgetTruncAdjunction`. -/
lemma forgetTruncAdjunction_def (n : ℕ) :
    forgetTruncAdjunction.{u} n =
      Adjunction.mkOfHomEquiv
        { homEquiv := (forgetTruncAdjunction n).homEquiv
          homEquiv_naturality_left_symm := fun _ _ ↦ OmegaPlusCat.Hom.ext_fn rfl
          homEquiv_naturality_right := fun _ _ ↦ OmegaPlusCat.Hom.ext_fn rfl } := by
  ext X
  exact OmegaPlusCat.Hom.ext_fn rfl

/-- Underlying value of the forward hom-equivalence of `forgetTruncAdjunction n`. -/
@[simp, grind =]
lemma forgetTruncAdjunction_homEquiv_apply_fn_val (n : ℕ) (X : StrictNCat.{u} n)
    (Y : OmegaCat.{u}) (F : (forgetToOmegaCat n).obj X ⟶ Y) (x : X) :
    ((((forgetTruncAdjunction n).homEquiv X Y F).fn x) : Y.str.TruncSub n).1 = F.fn x := rfl

/-- Underlying value of the inverse hom-equivalence of `forgetTruncAdjunction n`. -/
@[simp, grind =]
lemma forgetTruncAdjunction_homEquiv_symm_apply_fn (n : ℕ) (X : StrictNCat.{u} n)
    (Y : OmegaCat.{u}) (G : X ⟶ (truncFunctor n).obj Y) (x : X) :
    (((forgetTruncAdjunction n).homEquiv X Y).symm G).fn x = (G.fn x).1 := rfl

/-- Underlying value of the unit component of `forgetTruncAdjunction n`. -/
@[simp, grind =]
lemma forgetTruncAdjunction_unit_app_fn_val (n : ℕ) (X : StrictNCat.{u} n) (x : X) :
    ((((forgetTruncAdjunction n).unit.app X).fn x) : X.str.TruncSub n).1 = x := rfl

/-- Underlying value of the counit component of `forgetTruncAdjunction n`. -/
@[simp, grind =]
lemma forgetTruncAdjunction_counit_app_fn (n : ℕ) (Y : OmegaCat.{u}) (x : Y.str.TruncSub n) :
    ((forgetTruncAdjunction n).counit.app Y).fn x = x.1 := rfl

/-- The unit of `forgetTruncAdjunction n` is a natural isomorphism. -/
instance instIsIsoForgetTruncAdjunctionUnit (n : ℕ) :
    IsIso (forgetTruncAdjunction.{u} n).unit :=
  inferInstance

/-- `StrictNCat n` is a coreflective full subcategory of `OmegaCat` with right adjoint
`truncFunctor n`. -/
instance instCoreflectiveForgetToOmegaCat (n : ℕ) :
    Coreflective (forgetToOmegaCat.{u} n) where
  R := truncFunctor.{u} n
  adj := forgetTruncAdjunction.{u} n

/-- Full and faithful inclusion functor `StrictNCat n ⥤ OmegaPlusCat`. -/
@[simps]
def forgetToOmegaPlusCat (n : ℕ) : StrictNCat.{u} n ⥤ OmegaPlusCat.{u} where
  obj := toOmegaPlusCat
  map F := F

/-- Unfolding equation for `StrictNCat.forgetToOmegaPlusCat`. -/
lemma forgetToOmegaPlusCat_def (n : ℕ) :
    forgetToOmegaPlusCat.{u} n =
      { obj := toOmegaPlusCat
        map := fun F ↦ F } := rfl

/-- The inclusion `StrictNCat n ⥤ OmegaPlusCat` factors as `forgetToOmegaCat n` followed by
`OmegaCat.forgetToOmegaPlusCat`. -/
lemma forgetToOmegaPlusCat_eq_comp (n : ℕ) :
    forgetToOmegaPlusCat.{u} n =
      forgetToOmegaCat.{u} n ⋙ OmegaCat.forgetToOmegaPlusCat.{u} := rfl

/-- The inclusion functor `StrictNCat n ⥤ OmegaPlusCat` is full. -/
instance instFullForgetToOmegaPlusCat (n : ℕ) : (forgetToOmegaPlusCat.{u} n).Full where
  map_surjective F := ⟨F, rfl⟩

/-- The inclusion functor `StrictNCat n ⥤ OmegaPlusCat` is faithful. -/
instance instFaithfulForgetToOmegaPlusCat (n : ℕ) : (forgetToOmegaPlusCat.{u} n).Faithful where
  map_injective h := h

/-- Composite coreflection adjunction
`forgetToOmegaPlusCat n ⊣ OmegaCat.cellFunctor ⋙ truncFunctor n` exhibiting `StrictNCat n` as a
coreflective full subcategory of `OmegaPlusCat`. -/
def forgetCellTruncAdjunction (n : ℕ) :
    forgetToOmegaPlusCat.{u} n ⊣ OmegaCat.cellFunctor.{u} ⋙ truncFunctor.{u} n :=
  (forgetTruncAdjunction.{u} n).comp OmegaCat.forgetCellAdjunction.{u}

/-- Unfolding equation for `StrictNCat.forgetCellTruncAdjunction`. -/
lemma forgetCellTruncAdjunction_def (n : ℕ) :
    forgetCellTruncAdjunction.{u} n =
      (forgetTruncAdjunction.{u} n).comp OmegaCat.forgetCellAdjunction.{u} := rfl

/-- Underlying value of the unit component of `forgetCellTruncAdjunction n`. -/
@[simp, grind =]
lemma forgetCellTruncAdjunction_unit_app_fn_val_val (n : ℕ) (X : StrictNCat.{u} n) (x : X) :
    (((((forgetCellTruncAdjunction n).unit.app X).fn x) :
      (OmegaCat.cellFunctor.obj X.toOmegaPlusCat).str.TruncSub n).1 :
      X.str.CellSub).1 = x := rfl

/-- Underlying value of the counit component of `forgetCellTruncAdjunction n`. -/
@[simp, grind =]
lemma forgetCellTruncAdjunction_counit_app_fn (n : ℕ) (Y : OmegaPlusCat.{u})
    (x : (OmegaCat.cellFunctor.obj Y).str.TruncSub n) :
    ((forgetCellTruncAdjunction n).counit.app Y).fn x = x.1.1 := rfl

/-- The unit of `forgetCellTruncAdjunction n` is a natural isomorphism. -/
instance instIsIsoForgetCellTruncAdjunctionUnit (n : ℕ) :
    IsIso (forgetCellTruncAdjunction.{u} n).unit :=
  inferInstance

/-- `StrictNCat n` is a coreflective full subcategory of `OmegaPlusCat` with right adjoint
`OmegaCat.cellFunctor ⋙ truncFunctor n`. -/
instance instCoreflectiveForgetToOmegaPlusCat (n : ℕ) :
    Coreflective (forgetToOmegaPlusCat.{u} n) where
  R := OmegaCat.cellFunctor.{u} ⋙ truncFunctor.{u} n
  adj := forgetCellTruncAdjunction.{u} n

/-- Bundled `StrictNCat 1` associated to a small Mathlib category `C` via `Arrow C`. -/
def ofArrow (C : Type u) [SmallCategory C] : StrictNCat.{u} 1 :=
  of 1 (Arrow C) (StreetOmegaPlusCat.ofArrow C)

/-- Unfolding equation for `StrictNCat.ofArrow`. -/
lemma ofArrow_def (C : Type u) [SmallCategory C] :
    ofArrow C = of 1 (Arrow C) (StreetOmegaPlusCat.ofArrow C) := rfl

/-- Underlying carrier type of `StrictNCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_carrier (C : Type u) [SmallCategory C] :
    (ofArrow C).Carrier = Arrow C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `StrictNCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_str (C : Type u) [SmallCategory C] :
    (ofArrow C).str = StreetOmegaPlusCat.ofArrow C := rfl

/-- `StrictNCat.ofArrow C` maps to `OmegaCat.ofArrow C` under `toOmegaCat`. -/
@[simp, grind =]
lemma ofArrow_toOmegaCat (C : Type u) [SmallCategory C] :
    (ofArrow C).toOmegaCat = OmegaCat.ofArrow C := rfl

/-- `StrictNCat.ofArrow C` maps to `OmegaPlusCat.ofArrow C` under `toOmegaPlusCat`. -/
@[simp, grind =]
lemma ofArrow_toOmegaPlusCat (C : Type u) [SmallCategory C] :
    (ofArrow C).toOmegaPlusCat = OmegaPlusCat.ofArrow C := rfl

/-- Canonical functor `Cat.{u, u} ⥤ StrictNCat.{u} 1` sending a small Mathlib category `C` to
`StrictNCat.ofArrow C`. -/
@[simps]
def arrowFunctor : Cat.{u, u} ⥤ StrictNCat.{u} 1 where
  obj C := ofArrow C
  map F := ⟨StreetOmegaPlusFunctor.ofFunctor F.toFunctor⟩
  map_id C := OmegaPlusCat.arrowFunctor.map_id C
  map_comp F G := OmegaPlusCat.arrowFunctor.map_comp F G

/-- Unfolding equation for `StrictNCat.arrowFunctor`. -/
lemma arrowFunctor_def :
    arrowFunctor.{u} =
      { obj := fun C ↦ ofArrow C
        map := fun F ↦ ⟨StreetOmegaPlusFunctor.ofFunctor F.toFunctor⟩
        map_id := arrowFunctor.map_id
        map_comp := arrowFunctor.map_comp } := rfl

/-- Composing `StrictNCat.arrowFunctor` with `forgetToOmegaCat 1` recovers
`OmegaCat.arrowFunctor`. -/
lemma arrowFunctor_comp_forgetToOmegaCat :
    arrowFunctor.{u} ⋙ forgetToOmegaCat.{u} 1 = OmegaCat.arrowFunctor.{u} := rfl

/-- Composing `StrictNCat.arrowFunctor` with `forgetToOmegaPlusCat 1` recovers
`OmegaPlusCat.arrowFunctor`. -/
lemma arrowFunctor_comp_forgetToOmegaPlusCat :
    arrowFunctor.{u} ⋙ forgetToOmegaPlusCat.{u} 1 = OmegaPlusCat.arrowFunctor.{u} := rfl

end StrictNCat

end CategoryTheory

end StrictNCat
