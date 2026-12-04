/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.OmegaCategory.ArrowSigma
public import PaperLib.CategoryTheory.OmegaCategory.OmegaPlusCat

/-!
# Low-Dimensional Equivalences for Strict Zero-Categories and One-Categories

This module establishes, under standard Lean axioms, the low-dimensional categorical equivalences
linking Street's single-sorted strict $0$-categories and strict $1$-categories
(`CategoryTheory.StrictNCat 0` and `CategoryTheory.StrictNCat 1`) to standard multi-sorted
categorical structures in `Mathlib`:

1. **Strict $0$-Categories and Sets (`StrictNCat.{u} 0 ≌ Type u`)**:
   Every single-sorted strict $0$-category has discrete operations at all levels
   (`CategoryTheory.isStrictNCat_zero_iff_eq_discrete`), and every function between strict
   $0$-categories is an $\omega^+$-functor
   (`PaperLib.CategoryTheory.isOmegaPlusFunctor_of_strictZeroCat`), yielding the forgetful functor
   `PaperLib.CategoryTheory.strictZeroCatToType`, the discrete functor
   `PaperLib.CategoryTheory.typeToStrictZeroCat`, and the canonical equivalence
   `PaperLib.CategoryTheory.strictZeroCatEquivType : StrictNCat.{u} 0 ≌ Type u`.
2. **Strict $1$-Categories and Small Categories (`StrictNCat.{u} 1 ≌ Cat.{u, u}`)**:
   Extracting the small category of $0$-cells `PaperLib.CategoryTheory.StrictNCat.ZeroCellObj X` and
   $1$-morphisms `PaperLib.CategoryTheory.StrictNCat.ZeroCellHom` from `X : StrictNCat.{u} 1`
   defines `PaperLib.CategoryTheory.strictOneCatToCat : StrictNCat.{u} 1 ⥤ Cat.{u, u}`, while
   promoting `CategoryTheory.StreetOneCat.ofCategory C` on `CategoryTheory.ArrowSigma C` defines
   `PaperLib.CategoryTheory.StrictNCat.ofCategory` and
   `PaperLib.CategoryTheory.catToStrictOneCat : Cat.{u, u} ⥤ StrictNCat.{u} 1`, assembling into
   the canonical equivalence
   `PaperLib.CategoryTheory.strictOneCatEquivCat : StrictNCat.{u} 1 ≌ Cat.{u, u}`.

## Main definitions

- `PaperLib.CategoryTheory.strictZeroCatToType`, `PaperLib.CategoryTheory.typeToStrictZeroCat`,
  `PaperLib.CategoryTheory.strictZeroCatEquivType`: functors and equivalence
  `StrictNCat.{u} 0 ≌ Type u`.
- `PaperLib.CategoryTheory.StrictNCat.ZeroCellObj`,
  `PaperLib.CategoryTheory.StrictNCat.ZeroCellHom`,
  `PaperLib.CategoryTheory.StrictNCat.instCategoryZeroCell`,
  `PaperLib.CategoryTheory.StrictNCat.mapZeroCellFunctor`,
  `PaperLib.CategoryTheory.strictOneCatToCat`: extracted small category of $0$-cells and
  $1$-cells of a strict $1$-category and its functor to `Cat`.
- `PaperLib.CategoryTheory.StrictNCat.ofCategory`,
  `PaperLib.CategoryTheory.catToStrictOneCat`: total-arrow promotion of a small category to
  `StrictNCat 1` and its functor from `Cat`.
- `PaperLib.CategoryTheory.strictOneCatUnitIsoCore`,
  `PaperLib.CategoryTheory.strictOneCatUnitIsoComp`,
  `PaperLib.CategoryTheory.strictOneCatCounitFunctor`,
  `PaperLib.CategoryTheory.strictOneCatCounitInvFunctor`,
  `PaperLib.CategoryTheory.strictOneCatCounitIsoComp`,
  `PaperLib.CategoryTheory.strictOneCatUnitIso`,
  `PaperLib.CategoryTheory.strictOneCatCounitIso`,
  `PaperLib.CategoryTheory.strictOneCatEquivCat`: unit and counit natural isomorphisms and the
  equivalence `StrictNCat.{u} 1 ≌ Cat.{u, u}`.

## Main results

- `PaperLib.CategoryTheory.isOmegaPlusFunctor_of_strictZeroCat`,
  `PaperLib.CategoryTheory.strictZeroCatEquivType_unitIso_hom_app_fn`,
  `PaperLib.CategoryTheory.strictZeroCatEquivType_unitIso_inv_app_fn`,
  `PaperLib.CategoryTheory.strictZeroCatEquivType_counitIso_hom_app`,
  `PaperLib.CategoryTheory.strictZeroCatEquivType_counitIso_inv_app`,
  `PaperLib.CategoryTheory.instIsEquivalenceStrictZeroCatToType`,
  `PaperLib.CategoryTheory.instIsEquivalenceTypeToStrictZeroCat`: functoriality, unit/counit
  evaluations, and equivalence instances for `StrictNCat.{u} 0 ≌ Type u`.
- `PaperLib.CategoryTheory.StrictNCat.zeroCell_id_val`,
  `PaperLib.CategoryTheory.StrictNCat.zeroCell_comp_val`,
  `PaperLib.CategoryTheory.StrictNCat.zeroCell_eqToHom_val`,
  `PaperLib.CategoryTheory.StrictNCat.zeroCell_eqToHom_comp_val`,
  `PaperLib.CategoryTheory.StrictNCat.zeroCell_comp_eqToHom_val`,
  `PaperLib.CategoryTheory.StrictNCat.mapZeroCellFunctor_id`,
  `PaperLib.CategoryTheory.StrictNCat.mapZeroCellFunctor_comp`: cell-level categorical calculus on
  `ZeroCellObj`.
- `PaperLib.CategoryTheory.StrictNCat.ofCategory_carrier`,
  `PaperLib.CategoryTheory.StrictNCat.ofCategory_str`,
  `PaperLib.CategoryTheory.StrictNCat.isStreetOneFunctor_zeroCellVal`,
  `PaperLib.CategoryTheory.StrictNCat.isOmegaPlusFunctor_zeroCellVal`,
  `PaperLib.CategoryTheory.StrictNCat.ofCategory_hom_dom`,
  `PaperLib.CategoryTheory.StrictNCat.ofCategory_hom_cod`,
  `PaperLib.CategoryTheory.strictOneCatCounit_hom_inv`,
  `PaperLib.CategoryTheory.strictOneCatCounit_inv_hom`,
  `PaperLib.CategoryTheory.instIsEquivalenceStrictOneCatToCat`,
  `PaperLib.CategoryTheory.instIsEquivalenceCatToStrictOneCat`: endpoint calculus, strict
  mutually inverse counit functors, and equivalence instances for `StrictNCat.{u} 1 ≌ Cat.{u, u}`.
- `PaperLib.CategoryTheory.StrictNCat.instNontrivialZeroCellObjOfCategory`,
  `PaperLib.CategoryTheory.StrictNCat.mapZeroCellFunctor_catToStrictOneCat_ne_id`:
  nontriviality preservation and non-identity endofunctor transport on `ZeroCellObj (ofCategory C)`.

## References

- R. Street, *The algebra of oriented simplexes*, J. Pure Appl. Algebra **49** (1987), no. 3,
  283–335.
- T. Leinster, *Higher Operads, Higher Categories*, London Math. Soc. Lecture Note Series **298**,
  Cambridge University Press, 2004, Chapters 1–2.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1998, Chapters I, IV.

## Tags

omega-category, strict n-category, equivalence of categories, total arrow category, Street
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

section ZeroCategories

universe u

/-- Forgetful functor `StrictNCat 0 ⥤ Type u` sending a single-sorted strict $0$-category to its
underlying carrier type. -/
@[expose, simps]
def strictZeroCatToType : StrictNCat.{u} 0 ⥤ Type u where
  obj X := X.Carrier
  map F := ↾F.fn

/-- Discrete functor `Type u ⥤ StrictNCat 0` equipping a type with discrete single-sorted
operations at all dimensions. -/
@[expose, simps]
def typeToStrictZeroCat : Type u ⥤ StrictNCat.{u} 0 where
  obj A := StrictNCat.of 0 A (StreetOmegaPlusCat.discrete A)
  map f := StrictNCat.Hom.mk' f (IsOmegaPlusFunctor.of_discrete f)
  map_id _ := OmegaPlusCat.Hom.ext_fn rfl
  map_comp _ _ := OmegaPlusCat.Hom.ext_fn rfl

/-- Every function between the underlying types of two single-sorted strict $0$-categories is an
$\omega^+$-functor. -/
theorem isOmegaPlusFunctor_of_strictZeroCat {X Y : StrictNCat.{u} 0} (f : X → Y) :
    IsOmegaPlusFunctor X.str Y.str f := by
  have hX : X.str = StreetOmegaPlusCat.discrete X :=
    (isStrictNCat_zero_iff_eq_discrete X.str).mp X.isStrictNCat
  have hY : Y.str = StreetOmegaPlusCat.discrete Y :=
    (isStrictNCat_zero_iff_eq_discrete Y.str).mp Y.isStrictNCat
  rw [hX, hY]
  exact IsOmegaPlusFunctor.of_discrete f

/-- Canonical equivalence of categories `StrictNCat 0 ≌ Type u` between single-sorted strict
$0$-categories and sets. -/
@[expose, simps functor inverse]
def strictZeroCatEquivType : StrictNCat.{u} 0 ≌ Type u where
  functor := strictZeroCatToType
  inverse := typeToStrictZeroCat
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := StrictNCat.Hom.mk' (X := X) (Y := typeToStrictZeroCat.obj X.Carrier)
          (fun x ↦ x)
          (isOmegaPlusFunctor_of_strictZeroCat (X := X)
            (Y := typeToStrictZeroCat.obj X.Carrier) (fun x ↦ x))
        inv := StrictNCat.Hom.mk' (X := typeToStrictZeroCat.obj X.Carrier) (Y := X)
          (fun x ↦ x)
          (isOmegaPlusFunctor_of_strictZeroCat (X := typeToStrictZeroCat.obj X.Carrier)
            (Y := X) (fun x ↦ x))
        hom_inv_id := OmegaPlusCat.Hom.ext_fn rfl
        inv_hom_id := OmegaPlusCat.Hom.ext_fn rfl })
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Evaluation of the forward unit component of `strictZeroCatEquivType` on cells. -/
@[simp, grind =]
lemma strictZeroCatEquivType_unitIso_hom_app_fn (X : StrictNCat.{u} 0) (x : X) :
    (strictZeroCatEquivType.unitIso.hom.app X).fn x = x := rfl

/-- Evaluation of the inverse unit component of `strictZeroCatEquivType` on cells. -/
@[simp, grind =]
lemma strictZeroCatEquivType_unitIso_inv_app_fn (X : StrictNCat.{u} 0) (x : X) :
    (strictZeroCatEquivType.unitIso.inv.app X).fn x = x := rfl

/-- Forward counit component of `strictZeroCatEquivType` at a type `A`. -/
@[simp, grind =]
lemma strictZeroCatEquivType_counitIso_hom_app (A : Type u) :
    strictZeroCatEquivType.counitIso.hom.app A = 𝟙 A := rfl

/-- Inverse counit component of `strictZeroCatEquivType` at a type `A`. -/
@[simp, grind =]
lemma strictZeroCatEquivType_counitIso_inv_app (A : Type u) :
    strictZeroCatEquivType.counitIso.inv.app A = 𝟙 A := rfl

/-- `strictZeroCatToType` is an equivalence of categories. -/
instance instIsEquivalenceStrictZeroCatToType : strictZeroCatToType.{u}.IsEquivalence :=
  strictZeroCatEquivType.{u}.isEquivalence_functor

/-- `typeToStrictZeroCat` is an equivalence of categories. -/
instance instIsEquivalenceTypeToStrictZeroCat : typeToStrictZeroCat.{u}.IsEquivalence :=
  strictZeroCatEquivType.{u}.isEquivalence_inverse

end ZeroCategories

section OneCategories

universe u

namespace StrictNCat

/-- Object carrier of $0$-cells extracted from a bundled single-sorted strict $1$-category
`X : StrictNCat 1`. -/
@[ext]
structure ZeroCellObj (X : _root_.CategoryTheory.StrictNCat.{u} 1) : Type u where
  /-- Underlying $0$-cell in `X`. -/
  val : X
  /-- Proof that `val` is a $0$-cell at level $0$. -/
  isZeroCell : (X.str.level 0).IsZeroCell val

/-- Underlying cell projection of `StrictNCat.ZeroCellObj.mk`. -/
@[simp]
lemma ZeroCellObj.mk_val {X : _root_.CategoryTheory.StrictNCat.{u} 1} (x : X)
    (hx : (X.str.level 0).IsZeroCell x) :
    (ZeroCellObj.mk x hx).val = x := rfl

/-- Canonical `Inhabited` instance on `ZeroCellObj X` derived from `[Inhabited X]`. -/
instance ZeroCellObj.instInhabited (X : _root_.CategoryTheory.StrictNCat.{u} 1)
    [Inhabited X] : Inhabited (ZeroCellObj X) :=
  ⟨⟨(X.str.level 0).src default, (X.str.level 0).isZeroCell_src default⟩⟩

/-- Nonemptiness of `ZeroCellObj X` whenever `X` is nonempty. -/
instance ZeroCellObj.instNonempty (X : _root_.CategoryTheory.StrictNCat.{u} 1)
    [Nonempty X] : Nonempty (ZeroCellObj X) :=
  Nonempty.elim ‹Nonempty X› fun x ↦
    ⟨⟨(X.str.level 0).src x, (X.str.level 0).isZeroCell_src x⟩⟩

/-- Morphism carrier between two $0$-cells of `X : StrictNCat 1`. -/
@[ext]
structure ZeroCellHom {X : _root_.CategoryTheory.StrictNCat.{u} 1} (a b : ZeroCellObj X) where
  /-- Underlying element in `X`. -/
  val : X
  /-- Source condition `(X.str.level 0).src val = a.val`. -/
  src_eq : (X.str.level 0).src val = a.val
  /-- Target condition `(X.str.level 0).tgt val = b.val`. -/
  tgt_eq : (X.str.level 0).tgt val = b.val

/-- Underlying cell projection of `StrictNCat.ZeroCellHom.mk`. -/
@[simp]
lemma ZeroCellHom.mk_val {X : _root_.CategoryTheory.StrictNCat.{u} 1} {a b : ZeroCellObj X}
    (x : X) (hs : (X.str.level 0).src x = a.val) (ht : (X.str.level 0).tgt x = b.val) :
    (ZeroCellHom.mk x hs ht).val = x := rfl

/-- Small category structure on the $0$-cells `ZeroCellObj X` of a single-sorted strict
$1$-category `X : StrictNCat.{u} 1`, with diagrammatic composition given by level-$0$ composition
in reversed order. -/
instance instCategoryZeroCell (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    Category.{u} (ZeroCellObj X) where
  Hom := ZeroCellHom
  id a := ⟨a.val, a.isZeroCell,
    ((X.str.level 0).isZeroCell_iff_tgt_eq_self a.val).mp a.isZeroCell⟩
  comp f g := ⟨(X.str.level 0).comp g.val f.val (g.src_eq.trans f.tgt_eq.symm),
    ((X.str.level 0).src_comp _).trans f.src_eq,
    ((X.str.level 0).tgt_comp_eq _).trans g.tgt_eq⟩
  id_comp {a _} _ := ZeroCellHom.ext
    ((X.str.level 0).comp_right_id
      (((X.str.level 0).isZeroCell_iff_tgt_eq_self a.val).mp a.isZeroCell) _)
  comp_id {_ b} _ := ZeroCellHom.ext
    ((X.str.level 0).comp_left_id b.isZeroCell _)
  assoc f g k := ZeroCellHom.ext ((X.str.level 0).comp_assoc'
    (k.src_eq.trans g.tgt_eq.symm) (g.src_eq.trans f.tgt_eq.symm) _ _)

/-- Underlying cell of the identity morphism `𝟙 a` on `a : ZeroCellObj X`. -/
@[simp, grind =]
lemma zeroCell_id_val {X : _root_.CategoryTheory.StrictNCat.{u} 1} (a : ZeroCellObj X) :
    (𝟙 a : a ⟶ a).val = a.val := rfl

/-- Underlying cell of a composite morphism `f ≫ g` in `ZeroCellObj X`. -/
@[simp, grind =]
lemma zeroCell_comp_val {X : _root_.CategoryTheory.StrictNCat.{u} 1} {a b c : ZeroCellObj X}
    (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).val = (X.str.level 0).comp g.val f.val (g.src_eq.trans f.tgt_eq.symm) := rfl

/-- Underlying cell of `eqToHom h` between equal $0$-cells in `ZeroCellObj X`. -/
@[simp, grind =]
lemma zeroCell_eqToHom_val {X : _root_.CategoryTheory.StrictNCat.{u} 1} {a b : ZeroCellObj X}
    (h : a = b) :
    (eqToHom h : a ⟶ b).val = a.val := by
  cases h; rfl

/-- Precomposing a morphism in `ZeroCellObj X` with `eqToHom` preserves its underlying cell. -/
@[grind =]
lemma zeroCell_eqToHom_comp_val {X : _root_.CategoryTheory.StrictNCat.{u} 1}
    {a' a b : ZeroCellObj X} (ha : a' = a) (f : a ⟶ b) : (eqToHom ha ≫ f).val = f.val := by
  cases ha
  simp only [eqToHom_refl, Category.id_comp]

/-- Postcomposing a morphism in `ZeroCellObj X` with `eqToHom` preserves its underlying cell. -/
@[grind =]
lemma zeroCell_comp_eqToHom_val {X : _root_.CategoryTheory.StrictNCat.{u} 1}
    {a b b' : ZeroCellObj X} (f : a ⟶ b) (hb : b = b') : (f ≫ eqToHom hb).val = f.val := by
  cases hb
  simp only [eqToHom_refl, Category.comp_id]

/-- Ordinary functor `ZeroCellObj X ⥤ ZeroCellObj Y` induced by a morphism `F : X ⟶ Y` in
`StrictNCat 1`. -/
@[expose, simps]
def mapZeroCellFunctor {X Y : _root_.CategoryTheory.StrictNCat.{u} 1} (F : X ⟶ Y) :
    ZeroCellObj X ⥤ ZeroCellObj Y where
  obj a := ⟨F.fn a.val, (F.isFunctor 0).map_isZeroCell a.isZeroCell⟩
  map φ :=
    ⟨F.fn φ.val,
     ((F.isFunctor 0).map_src φ.val).symm.trans (congrArg F.fn φ.src_eq),
     ((F.isFunctor 0).map_tgt φ.val).symm.trans (congrArg F.fn φ.tgt_eq)⟩
  map_id _ := ZeroCellHom.ext rfl
  map_comp φ ψ := ZeroCellHom.ext
    ((F.isFunctor 0).map_comp (ψ.src_eq.trans φ.tgt_eq.symm) _)

/-- `StrictNCat.mapZeroCellFunctor` maps the identity morphism `𝟙 X` to the identity functor
`𝟭 (ZeroCellObj X)`. -/
@[simp, grind =]
lemma mapZeroCellFunctor_id (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    mapZeroCellFunctor (𝟙 X) = 𝟭 (ZeroCellObj X) :=
  Functor.ext
    (fun _ ↦ ZeroCellObj.ext rfl)
    (fun _ _ _ ↦ ZeroCellHom.ext (by
      simp only [zeroCell_eqToHom_comp_val, zeroCell_comp_eqToHom_val]
      rfl))

/-- `StrictNCat.mapZeroCellFunctor` preserves composition of morphisms in `StrictNCat 1`. -/
@[simp, grind =]
lemma mapZeroCellFunctor_comp {X Y Z : _root_.CategoryTheory.StrictNCat.{u} 1}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    mapZeroCellFunctor (F ≫ G) = mapZeroCellFunctor F ⋙ mapZeroCellFunctor G :=
  Functor.ext
    (fun _ ↦ ZeroCellObj.ext rfl)
    (fun _ _ _ ↦ ZeroCellHom.ext (by
      simp only [zeroCell_eqToHom_comp_val, zeroCell_comp_eqToHom_val]
      rfl))

end StrictNCat

/-- Functor `StrictNCat 1 ⥤ Cat` extracting the ordinary small category of $0$-cells and
$1$-cells from a single-sorted strict $1$-category. -/
@[expose, simps!]
def strictOneCatToCat : _root_.CategoryTheory.StrictNCat.{u} 1 ⥤ Cat.{u, u} where
  obj X := Cat.of (StrictNCat.ZeroCellObj X)
  map F := (StrictNCat.mapZeroCellFunctor F).toCatHom
  map_id X := Cat.Hom.ext (StrictNCat.mapZeroCellFunctor_id X)
  map_comp F G := Cat.Hom.ext (StrictNCat.mapZeroCellFunctor_comp F G)

/-- Bundled single-sorted strict $1$-category in `StrictNCat 1` associated to a small category `C`
via its total arrow carrier `ArrowSigma C`. -/
@[expose]
def StrictNCat.ofCategory (C : Type u) [Category.{u} C] :
    _root_.CategoryTheory.StrictNCat.{u} 1 :=
  _root_.CategoryTheory.StrictNCat.of 1 (ArrowSigma C)
    (StreetOmegaPlusCat.ofOneCat (StreetOneCat.ofCategory C))

/-- Underlying carrier of `StrictNCat.ofCategory C`. -/
@[simp, grind =]
lemma StrictNCat.ofCategory_carrier (C : Type u) [Category.{u} C] :
    (StrictNCat.ofCategory C).Carrier = ArrowSigma C := rfl

/-- Underlying `StreetOmegaPlusCat` structure of `StrictNCat.ofCategory C`. -/
@[simp, grind =]
lemma StrictNCat.ofCategory_str (C : Type u) [Category.{u} C] :
    (StrictNCat.ofCategory C).str =
      StreetOmegaPlusCat.ofOneCat (StreetOneCat.ofCategory C) := rfl

/-- Functor `Cat ⥤ StrictNCat 1` sending an ordinary small category `C` to its single-sorted
strict $1$-category `StrictNCat.ofCategory C` on `ArrowSigma C`. -/
@[expose, simps]
def catToStrictOneCat : Cat.{u, u} ⥤ _root_.CategoryTheory.StrictNCat.{u} 1 where
  obj C := StrictNCat.ofCategory C
  map F := _root_.CategoryTheory.StrictNCat.Hom.mk'
    (X := StrictNCat.ofCategory _) (Y := StrictNCat.ofCategory _)
    (ArrowSigma.mapFunctor F.toFunctor)
    (IsOmegaPlusFunctor.ofOneCat (isStreetOneFunctor_mapFunctor F.toFunctor))
  map_id C := OmegaPlusCat.Hom.ext_fn (funext fun a ↦ by
    change ArrowSigma.mapFunctor (𝟭 C) a = a
    exact ArrowSigma.mapFunctor_id a)
  map_comp F G := OmegaPlusCat.Hom.ext_fn (funext fun a ↦ by
    change ArrowSigma.mapFunctor (F.toFunctor ⋙ G.toFunctor) a =
      ArrowSigma.mapFunctor G.toFunctor (ArrowSigma.mapFunctor F.toFunctor a)
    exact ArrowSigma.mapFunctor_comp F.toFunctor G.toFunctor a)

/-- Extracting the underlying cell `a.hom.val` from `ArrowSigma (ZeroCellObj X)` is a
single-sorted $1$-functor into `X.str.level 0`. -/
theorem StrictNCat.isStreetOneFunctor_zeroCellVal (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    IsStreetOneFunctor (StreetOneCat.ofCategory (StrictNCat.ZeroCellObj X)) (X.str.level 0)
      (fun a : ArrowSigma (StrictNCat.ZeroCellObj X) ↦ a.hom.val) := by
  rw [isStreetOneFunctor_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun ⟨y', z, g⟩ ⟨x, y, f⟩ h ↦ ?_⟩
  · simp only [StreetOneCat.ofCategory_src, ArrowSigma.idArrow_hom, StrictNCat.zeroCell_id_val]
    exact a.hom.src_eq.symm
  · simp only [StreetOneCat.ofCategory_tgt, ArrowSigma.idArrow_hom, StrictNCat.zeroCell_id_val]
    exact a.hom.tgt_eq.symm
  · rw [StreetOneCat.ofCategory_src, StreetOneCat.ofCategory_tgt,
      ArrowSigma.mk_dom, ArrowSigma.mk_cod] at h
    have hy : y' = y := ArrowSigma.idArrow_inj h
    subst hy
    refine ⟨g.src_eq.trans f.tgt_eq.symm, ?_⟩
    simp only [StreetOneCat.ofCategory_comp_hom, eqToHom_refl, Category.id_comp,
      StrictNCat.zeroCell_comp_val]

/-- Extracting the underlying cell `a.hom.val` from `ArrowSigma (ZeroCellObj X)` is an
$\omega^+$-functor from `StrictNCat.ofCategory (StrictNCat.ZeroCellObj X)` to `X`. -/
theorem StrictNCat.isOmegaPlusFunctor_zeroCellVal (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    IsOmegaPlusFunctor (StrictNCat.ofCategory (StrictNCat.ZeroCellObj X)).str X.str
      (fun a : ArrowSigma (StrictNCat.ZeroCellObj X) ↦ a.hom.val) := by
  rw [StrictNCat.ofCategory_str, eq_ofOneCat_of_isStrictNCat_one X.str]
  exact IsOmegaPlusFunctor.ofOneCat (StrictNCat.isStreetOneFunctor_zeroCellVal X)

/-- Core unit isomorphism `X ≅ StrictNCat.ofCategory (StrictNCat.ZeroCellObj X)` identifying each
element `x` of `X : StrictNCat 1` with the arrow `(s₀(x), t₀(x), x)` in
`ArrowSigma (StrictNCat.ZeroCellObj X)`. -/
@[expose]
def strictOneCatUnitIsoCore (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    X ≅ StrictNCat.ofCategory (StrictNCat.ZeroCellObj X) :=
  let invHom : StrictNCat.ofCategory (StrictNCat.ZeroCellObj X) ⟶ X :=
    _root_.CategoryTheory.StrictNCat.Hom.mk'
      (X := StrictNCat.ofCategory (StrictNCat.ZeroCellObj X)) (Y := X)
      (fun a ↦ a.hom.val) (StrictNCat.isOmegaPlusFunctor_zeroCellVal X)
  let fwdFn : X → ArrowSigma (StrictNCat.ZeroCellObj X) := fun x ↦
    ⟨⟨(X.str.level 0).src x, (X.str.level 0).isZeroCell_src x⟩,
     ⟨(X.str.level 0).tgt x, (X.str.level 0).isZeroCell_tgt x⟩,
     ⟨x, rfl, rfl⟩⟩
  _root_.CategoryTheory.StrictNCat.isoOfBijective
    (X := X) (Y := StrictNCat.ofCategory (StrictNCat.ZeroCellObj X))
    fwdFn invHom (fun _ ↦ rfl)
    (fun (a : ArrowSigma (StrictNCat.ZeroCellObj X)) ↦ by
      rcases a with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨f, hfs, hft⟩⟩
      dsimp only at hfs hft
      subst hfs hft
      rfl)

/-- Forward cell map of `strictOneCatUnitIsoCore X`. -/
@[simp, grind =]
lemma strictOneCatUnitIsoCore_hom_fn (X : _root_.CategoryTheory.StrictNCat.{u} 1) (x : X) :
    (strictOneCatUnitIsoCore X).hom.fn x =
      ⟨⟨(X.str.level 0).src x, (X.str.level 0).isZeroCell_src x⟩,
       ⟨(X.str.level 0).tgt x, (X.str.level 0).isZeroCell_tgt x⟩,
       ⟨x, rfl, rfl⟩⟩ := rfl

/-- Inverse cell map of `strictOneCatUnitIsoCore X`. -/
@[simp, grind =]
lemma strictOneCatUnitIsoCore_inv_fn (X : _root_.CategoryTheory.StrictNCat.{u} 1)
    (a : ArrowSigma (StrictNCat.ZeroCellObj X)) :
    (strictOneCatUnitIsoCore X).inv.fn a = a.hom.val := rfl

/-- Unit component isomorphism `X ≅ catToStrictOneCat.obj (strictOneCatToCat.obj X)`. -/
@[expose]
def strictOneCatUnitIsoComp (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    X ≅ catToStrictOneCat.obj (strictOneCatToCat.obj X) :=
  strictOneCatUnitIsoCore X

/-- Forward morphism of `strictOneCatUnitIsoComp X`. -/
@[simp, grind =]
lemma strictOneCatUnitIsoComp_hom (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    (strictOneCatUnitIsoComp X).hom = (strictOneCatUnitIsoCore X).hom := rfl

/-- Inverse morphism of `strictOneCatUnitIsoComp X`. -/
@[simp, grind =]
lemma strictOneCatUnitIsoComp_inv (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    (strictOneCatUnitIsoComp X).inv = (strictOneCatUnitIsoCore X).inv := rfl

/-- Domain object equality for a morphism between $0$-cells of `StrictNCat.ofCategory C`. -/
lemma StrictNCat.ofCategory_hom_dom {C : Type u} [Category.{u} C]
    {z₁ z₂ : StrictNCat.ZeroCellObj (StrictNCat.ofCategory C)} (f : z₁ ⟶ z₂) :
    (f.val : ArrowSigma C).dom = (z₁.val : ArrowSigma C).dom :=
  (ArrowSigma.idArrow_dom (f.val : ArrowSigma C).dom).symm.trans (congrArg ArrowSigma.dom f.src_eq)

/-- Codomain object equality for a morphism between $0$-cells of `StrictNCat.ofCategory C`. -/
lemma StrictNCat.ofCategory_hom_cod {C : Type u} [Category.{u} C]
    {z₁ z₂ : StrictNCat.ZeroCellObj (StrictNCat.ofCategory C)} (f : z₁ ⟶ z₂) :
    (f.val : ArrowSigma C).cod = (z₂.val : ArrowSigma C).dom :=
  (ArrowSigma.idArrow_dom (f.val : ArrowSigma C).cod).symm.trans (congrArg ArrowSigma.dom f.tgt_eq)

/-- Forward functor `StrictNCat.ZeroCellObj (StrictNCat.ofCategory C) ⥤ C` of the counit
isomorphism. -/
@[expose, simps]
def strictOneCatCounitFunctor (C : Type u) [Category.{u} C] :
    StrictNCat.ZeroCellObj (StrictNCat.ofCategory C) ⥤ C where
  obj z := (z.val : ArrowSigma C).dom
  map f :=
    eqToHom (StrictNCat.ofCategory_hom_dom f).symm ≫
      (f.val : ArrowSigma C).hom ≫
      eqToHom (StrictNCat.ofCategory_hom_cod f)
  map_id z := by
    let zv : ArrowSigma C := z.val
    obtain ⟨hxy, hφ⟩ := (StreetOneCat.isZeroCell_ofCategory_iff_eqToHom zv).mp z.isZeroCell
    change eqToHom _ ≫ zv.hom ≫ eqToHom _ = 𝟙 zv.dom
    simp only [hφ, eqToHom_trans, eqToHom_refl, Category.id_comp]
  map_comp {z₁ z₂ z₃} f g := by
    obtain ⟨⟨x₁, y₁, _⟩, _⟩ := z₁
    obtain ⟨⟨x₂, y₂, _⟩, _⟩ := z₂
    obtain ⟨⟨x₃, y₃, _⟩, _⟩ := z₃
    obtain ⟨⟨fx, fy, fh⟩, fs, ft⟩ := f
    obtain ⟨⟨gx, gy, gh⟩, gs, gt⟩ := g
    have hfx : fx = x₁ := congrArg ArrowSigma.dom fs
    have hfy : fy = x₂ := congrArg ArrowSigma.dom ft
    have hgx : gx = x₂ := congrArg ArrowSigma.dom gs
    have hgy : gy = x₃ := congrArg ArrowSigma.dom gt
    subst hfx hfy hgx hgy
    change eqToHom (rfl : fx = fx) ≫ (fh ≫ eqToHom (rfl : gx = gx) ≫ gh) ≫
        eqToHom (rfl : gy = gy) =
      (eqToHom (rfl : fx = fx) ≫ fh ≫ eqToHom (rfl : gx = gx)) ≫
        eqToHom (rfl : gx = gx) ≫ gh ≫ eqToHom (rfl : gy = gy)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Inverse functor `C ⥤ StrictNCat.ZeroCellObj (StrictNCat.ofCategory C)` of the counit
isomorphism. -/
@[expose, simps]
def strictOneCatCounitInvFunctor (C : Type u) [Category.{u} C] :
    C ⥤ StrictNCat.ZeroCellObj (StrictNCat.ofCategory C) where
  obj X := ⟨ArrowSigma.idArrow X, StreetOneCat.isZeroCell_ofCategory_idArrow X⟩
  map {X Y} φ := ⟨(⟨X, Y, φ⟩ : ArrowSigma C), rfl, rfl⟩
  map_id X := StrictNCat.ZeroCellHom.ext (ArrowSigma.idArrow_def X).symm
  map_comp {X Y Z} f g := StrictNCat.ZeroCellHom.ext (by
    have hgf : (StreetOneCat.ofCategory C).src (⟨Y, Z, g⟩ : ArrowSigma C) =
        (StreetOneCat.ofCategory C).tgt (⟨X, Y, f⟩ : ArrowSigma C) :=
      (StreetOneCat.ofCategory_src (⟨Y, Z, g⟩ : ArrowSigma C)).trans
        (StreetOneCat.ofCategory_tgt (⟨X, Y, f⟩ : ArrowSigma C)).symm
    change (⟨X, Z, f ≫ g⟩ : ArrowSigma C) =
      (StreetOneCat.ofCategory C).comp ⟨Y, Z, g⟩ ⟨X, Y, f⟩ hgf
    rw [StreetOneCat.ofCategory_comp]
    simp only [ArrowSigma.mk_dom, ArrowSigma.mk_cod, eqToHom_refl, Category.id_comp])

/-- Left-inverse identity `strictOneCatCounitFunctor C ⋙ strictOneCatCounitInvFunctor C = 𝟭 _`. -/
theorem strictOneCatCounit_hom_inv (C : Type u) [Category.{u} C] :
    strictOneCatCounitFunctor C ⋙ strictOneCatCounitInvFunctor C =
      𝟭 (StrictNCat.ZeroCellObj (StrictNCat.ofCategory C)) :=
  Functor.ext
    (fun z ↦ StrictNCat.ZeroCellObj.ext (by
      let zv : ArrowSigma C := z.val
      have hz : (StreetOneCat.ofCategory C).IsZeroCell zv := z.isZeroCell
      rw [StreetOneCat.isZeroCell_iff, StreetOneCat.ofCategory_src] at hz
      exact hz))
    (fun z₁ z₂ f ↦ StrictNCat.ZeroCellHom.ext (by
      rw [StrictNCat.zeroCell_eqToHom_comp_val, StrictNCat.zeroCell_comp_eqToHom_val]
      let fv : ArrowSigma C := f.val
      change (⟨(z₁.val : ArrowSigma C).dom, (z₂.val : ArrowSigma C).dom,
          eqToHom (StrictNCat.ofCategory_hom_dom f).symm ≫
            fv.hom ≫
            eqToHom (StrictNCat.ofCategory_hom_cod f)⟩ : ArrowSigma C) = fv
      refine ArrowSigma.ext_hom
        (StrictNCat.ofCategory_hom_dom f).symm (StrictNCat.ofCategory_hom_cod f).symm ?_
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp, Category.comp_id]))

/-- Right-inverse identity `strictOneCatCounitInvFunctor C ⋙ strictOneCatCounitFunctor C = 𝟭 C`. -/
theorem strictOneCatCounit_inv_hom (C : Type u) [Category.{u} C] :
    strictOneCatCounitInvFunctor C ⋙ strictOneCatCounitFunctor C = 𝟭 C :=
  Functor.ext
    (fun _ ↦ by
      simp only [Functor.comp_obj, strictOneCatCounitInvFunctor_obj_val,
        strictOneCatCounitFunctor_obj, ArrowSigma.idArrow_dom, Functor.id_obj])
    (fun _ _ φ ↦ by
      change eqToHom _ ≫ φ ≫ eqToHom _ = eqToHom _ ≫ φ ≫ eqToHom _
      rfl)

/-- Counit component isomorphism `strictOneCatToCat.obj (catToStrictOneCat.obj C) ≅ C`. -/
@[expose, simps]
def strictOneCatCounitIsoComp (C : Cat.{u, u}) :
    strictOneCatToCat.obj (catToStrictOneCat.obj C) ≅ C where
  hom := Cat.Hom.ofFunctor (strictOneCatCounitFunctor C)
  inv := Cat.Hom.ofFunctor (strictOneCatCounitInvFunctor C)
  hom_inv_id := Cat.Hom.ext (strictOneCatCounit_hom_inv C)
  inv_hom_id := Cat.Hom.ext (strictOneCatCounit_inv_hom C)

/-- Unit natural isomorphism `𝟭 (StrictNCat 1) ≅ strictOneCatToCat ⋙ catToStrictOneCat`. -/
@[expose]
def strictOneCatUnitIso :
    𝟭 (_root_.CategoryTheory.StrictNCat.{u} 1) ≅ strictOneCatToCat ⋙ catToStrictOneCat :=
  NatIso.ofComponents strictOneCatUnitIsoComp fun {_ Y} _ ↦ by
    rw [← cancel_mono (strictOneCatUnitIsoComp Y).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    exact OmegaPlusCat.Hom.ext_fn rfl

/-- Forward component of `strictOneCatUnitIso` at `X : StrictNCat 1`. -/
@[simp, grind =]
lemma strictOneCatUnitIso_hom_app (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    strictOneCatUnitIso.hom.app X = (strictOneCatUnitIsoCore X).hom := rfl

/-- Inverse component of `strictOneCatUnitIso` at `X : StrictNCat 1`. -/
@[simp, grind =]
lemma strictOneCatUnitIso_inv_app (X : _root_.CategoryTheory.StrictNCat.{u} 1) :
    strictOneCatUnitIso.inv.app X = (strictOneCatUnitIsoCore X).inv := rfl

/-- Counit natural isomorphism `catToStrictOneCat ⋙ strictOneCatToCat ≅ 𝟭 Cat`. -/
@[expose]
def strictOneCatCounitIso : catToStrictOneCat.{u} ⋙ strictOneCatToCat ≅ 𝟭 Cat.{u, u} :=
  NatIso.ofComponents strictOneCatCounitIsoComp fun {C D} F ↦ by
    rw [← cancel_epi (strictOneCatCounitIsoComp C).inv, Iso.inv_hom_id_assoc]
    apply Cat.Hom.ext
    change strictOneCatCounitInvFunctor C ⋙
        StrictNCat.mapZeroCellFunctor (catToStrictOneCat.map F) ⋙
          strictOneCatCounitFunctor D = F.toFunctor
    refine Functor.ext (fun _ ↦ rfl) (fun _ _ φ ↦ ?_)
    change eqToHom _ ≫ F.toFunctor.map φ ≫ eqToHom _ =
      eqToHom _ ≫ F.toFunctor.map φ ≫ eqToHom _
    rfl

/-- Forward component of `strictOneCatCounitIso` at `C : Cat`. -/
@[simp, grind =]
lemma strictOneCatCounitIso_hom_app (C : Cat.{u, u}) :
    strictOneCatCounitIso.hom.app C = (strictOneCatCounitIsoComp C).hom := rfl

/-- Inverse component of `strictOneCatCounitIso` at `C : Cat`. -/
@[simp, grind =]
lemma strictOneCatCounitIso_inv_app (C : Cat.{u, u}) :
    strictOneCatCounitIso.inv.app C = (strictOneCatCounitIsoComp C).inv := rfl

/-- Canonical equivalence of categories `StrictNCat 1 ≌ Cat` between single-sorted strict
$1$-categories and ordinary small categories. -/
@[expose]
def strictOneCatEquivCat : _root_.CategoryTheory.StrictNCat.{u} 1 ≌ Cat.{u, u} where
  functor := strictOneCatToCat
  inverse := catToStrictOneCat
  unitIso := strictOneCatUnitIso
  counitIso := strictOneCatCounitIso
  functor_unitIso_comp X := by
    apply Cat.Hom.ext
    change StrictNCat.mapZeroCellFunctor (strictOneCatUnitIsoCore X).hom ⋙
        strictOneCatCounitFunctor (StrictNCat.ZeroCellObj X) = 𝟭 (StrictNCat.ZeroCellObj X)
    exact Functor.ext
      (fun z ↦ StrictNCat.ZeroCellObj.ext (by
        simp only [Functor.comp_obj, Functor.id_obj, StrictNCat.mapZeroCellFunctor_obj_val,
          strictOneCatCounitFunctor_obj, strictOneCatUnitIsoCore_hom_fn, ArrowSigma.mk_dom,
          StrictNCat.ZeroCellObj.mk_val]
        exact z.isZeroCell))
      (fun _ _ _ ↦ StrictNCat.ZeroCellHom.ext (by
        simp only [StrictNCat.zeroCell_eqToHom_comp_val, StrictNCat.zeroCell_comp_eqToHom_val,
          Functor.comp_map, Functor.id_map, strictOneCatCounitFunctor_map]
        rfl))

/-- Forward functor of `strictOneCatEquivCat`. -/
@[simp, grind =]
lemma strictOneCatEquivCat_functor :
    strictOneCatEquivCat.{u}.functor = strictOneCatToCat := rfl

/-- Inverse functor of `strictOneCatEquivCat`. -/
@[simp, grind =]
lemma strictOneCatEquivCat_inverse :
    strictOneCatEquivCat.{u}.inverse = catToStrictOneCat := rfl

/-- Unit natural isomorphism of `strictOneCatEquivCat`. -/
@[simp, grind =]
lemma strictOneCatEquivCat_unitIso :
    strictOneCatEquivCat.{u}.unitIso = strictOneCatUnitIso := rfl

/-- Counit natural isomorphism of `strictOneCatEquivCat`. -/
@[simp, grind =]
lemma strictOneCatEquivCat_counitIso :
    strictOneCatEquivCat.{u}.counitIso = strictOneCatCounitIso := rfl

/-- `strictOneCatToCat` is an equivalence of categories. -/
instance instIsEquivalenceStrictOneCatToCat : strictOneCatToCat.{u}.IsEquivalence :=
  strictOneCatEquivCat.{u}.isEquivalence_functor

/-- `catToStrictOneCat` is an equivalence of categories. -/
instance instIsEquivalenceCatToStrictOneCat : catToStrictOneCat.{u}.IsEquivalence :=
  strictOneCatEquivCat.{u}.isEquivalence_inverse

namespace StrictNCat

/-- Whenever a small category `C` is nontrivial on objects, the extracted $0$-cell category
`ZeroCellObj (ofCategory C)` is also nontrivial. -/
instance instNontrivialZeroCellObjOfCategory (C : Type u) [Category.{u} C] [Nontrivial C] :
    Nontrivial (ZeroCellObj (ofCategory C)) := by
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial C›
  exact ⟨⟨⟨ArrowSigma.idArrow x, StreetOneCat.isZeroCell_ofCategory_idArrow x⟩,
    ⟨ArrowSigma.idArrow y, StreetOneCat.isZeroCell_ofCategory_idArrow y⟩,
    fun h ↦ hxy (ArrowSigma.idArrow_inj (congrArg ZeroCellObj.val h))⟩⟩

/-- If an endofunctor `F : C ⥤ C` moves some object `x : C`, then the extracted $0$-cell functor
`mapZeroCellFunctor (catToStrictOneCat.map F.toCatHom)` is distinct from the identity functor. -/
theorem mapZeroCellFunctor_catToStrictOneCat_ne_id {C : Type u} [Category.{u} C]
    {F : C ⥤ C} {x : C} (hx : F.obj x ≠ x) :
    mapZeroCellFunctor (catToStrictOneCat.map F.toCatHom) ≠ 𝟭 (ZeroCellObj (ofCategory C)) := by
  intro hEq
  let a : ZeroCellObj (ofCategory C) :=
    ⟨ArrowSigma.idArrow x, StreetOneCat.isZeroCell_ofCategory_idArrow x⟩
  have hobj := congrArg (fun z : ZeroCellObj (ofCategory C) ↦ (z.val : ArrowSigma C).dom)
    (Functor.congr_obj hEq a)
  exact hx hobj

end StrictNCat

-- Non-vacuity check on `ℕ` viewed as a preorder category: `ZeroCellObj (StrictNCat.ofCategory ℕ)`
-- is nontrivial, admits a morphism between distinct $0$-cells `0 ≠ 1`, and carries a non-identity
-- endomorphism induced by the successor functor.
example :
    ∃ (X : _root_.CategoryTheory.StrictNCat.{0} 1) (_ : Nontrivial (StrictNCat.ZeroCellObj X))
      (a b : StrictNCat.ZeroCellObj X) (_ : a ≠ b) (_ : Nonempty (a ⟶ b)) (G : X ⟶ X),
      StrictNCat.mapZeroCellFunctor G ≠ 𝟭 (StrictNCat.ZeroCellObj X) := by
  let shift : ℕ ⥤ ℕ := Monotone.functor fun _ _ h ↦ Nat.succ_le_succ h
  let X : _root_.CategoryTheory.StrictNCat.{0} 1 := StrictNCat.ofCategory ℕ
  let a : StrictNCat.ZeroCellObj X :=
    ⟨ArrowSigma.idArrow 0, StreetOneCat.isZeroCell_ofCategory_idArrow 0⟩
  let b : StrictNCat.ZeroCellObj X :=
    ⟨ArrowSigma.idArrow 1, StreetOneCat.isZeroCell_ofCategory_idArrow 1⟩
  have hab : a ≠ b := fun h ↦
    Nat.zero_ne_one (ArrowSigma.idArrow_inj (congrArg StrictNCat.ZeroCellObj.val h))
  let f : a ⟶ b := ⟨(⟨0, 1, homOfLE (Nat.zero_le 1)⟩ : ArrowSigma ℕ), rfl, rfl⟩
  refine ⟨X, inferInstance, a, b, hab, ⟨f⟩, catToStrictOneCat.map shift.toCatHom,
    StrictNCat.mapZeroCellFunctor_catToStrictOneCat_ne_id (x := 0) Nat.one_ne_zero⟩

end OneCategories

end PaperLib.CategoryTheory
