module

public import PaperLib.CategoryTheory.OmegaCategory.Defs

import Mathlib.CategoryTheory.Category.Preorder

/-!
# Total Arrow Sigma Carriers and Single-Sorted One-Categories of Categories

Total arrow carrier `CategoryTheory.ArrowSigma C` packaging all morphisms of an ordinary category
`C` together with their domain and codomain objects into a single type, its canonical single-sorted
$1$-category structure `CategoryTheory.StreetOneCat.ofCategory C`, and the induced functorial action
of ordinary functors `F : C ⥤ D` via `CategoryTheory.ArrowSigma.mapFunctor` and
`CategoryTheory.StreetOneFunctor.ofCategoryFunctor`. Together with `CategoryTheory.StreetOneCat`
(`PaperLib.CategoryTheory.OmegaCategory.Defs`), these constructions provide the total-arrow
realization $A(\mathcal{C})$ and functorial bridge underlying the equivalence between small
categories and single-sorted strict $1$-categories.

## Main declarations

- `CategoryTheory.ArrowSigma`, `CategoryTheory.ArrowSigma.ext_hom`,
  `CategoryTheory.ArrowSigma.idArrow`, `CategoryTheory.ArrowSigma.idArrow_inj`,
  `CategoryTheory.ArrowSigma.eq_id_of_idArrow_eq`, `CategoryTheory.ArrowSigma.instNontrivial`:
  total arrow carrier, `eqToHom` extensionality, identity-arrow embedding, injectivity, and
  nontriviality.
- `CategoryTheory.ArrowSigma.mapFunctor`, `CategoryTheory.ArrowSigma.mapFunctor_id`,
  `CategoryTheory.ArrowSigma.mapFunctor_comp`, `CategoryTheory.ArrowSigma.mapFunctor_idArrow`:
  functorial action of `C ⥤ D` on `ArrowSigma` and preservation of identity arrows.
- `CategoryTheory.StreetOneCat.ofCategory`,
  `CategoryTheory.StreetOneCat.isZeroCell_ofCategory_iff`,
  `CategoryTheory.StreetOneCat.isZeroCell_ofCategory_iff_eqToHom`,
  `CategoryTheory.StreetOneCat.isZeroCell_ofCategory_idArrow`: single-sorted $1$-category structure
  on `ArrowSigma C` and characterizations of its $0$-cells.
- `CategoryTheory.isStreetOneFunctor_mapFunctor`,
  `CategoryTheory.StreetOneFunctor.ofCategoryFunctor`,
  `CategoryTheory.StreetOneFunctor.ofCategoryFunctor_id`,
  `CategoryTheory.StreetOneFunctor.ofCategoryFunctor_comp`: single-sorted $1$-functoriality of
  `ArrowSigma.mapFunctor F` and bundled functor construction.
- `CategoryTheory.exists_nontrivial_streetOneCat_ofCategory`: non-vacuity witness on `ArrowSigma ℕ`.
-/

@[expose] public section

namespace CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-- Total arrow carrier `Σ (X Y : C), (X ⟶ Y)` of an ordinary category `C`, packaging each
morphism together with its domain and codomain objects into a single-sorted carrier. -/
@[ext]
structure ArrowSigma (C : Type u) [Category.{v} C] where
  /-- Domain object of the arrow. -/
  dom : C
  /-- Codomain object of the arrow. -/
  cod : C
  /-- Underlying morphism `dom ⟶ cod`. -/
  hom : dom ⟶ cod

namespace ArrowSigma

section Basic

variable {C : Type u} [Category.{v} C]

/-- Domain projection of `ArrowSigma.mk`. -/
@[simp]
lemma mk_dom (X Y : C) (f : X ⟶ Y) : (ArrowSigma.mk X Y f).dom = X := rfl

/-- Codomain projection of `ArrowSigma.mk`. -/
@[simp]
lemma mk_cod (X Y : C) (f : X ⟶ Y) : (ArrowSigma.mk X Y f).cod = Y := rfl

/-- Underlying morphism projection of `ArrowSigma.mk`. -/
@[simp]
lemma mk_hom (X Y : C) (f : X ⟶ Y) : (ArrowSigma.mk X Y f).hom = f := rfl

/-- Equality criterion for `ArrowSigma` transporting the underlying morphism along `eqToHom`
rather than heterogeneous equality. -/
lemma ext_hom {a b : ArrowSigma C} (hdom : a.dom = b.dom) (hcod : a.cod = b.cod)
    (hhom : eqToHom hdom.symm ≫ a.hom ≫ eqToHom hcod = b.hom) : a = b := by
  cases a; cases b
  dsimp at hdom hcod hhom
  subst hdom hcod
  congr 1
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using hhom

/-- Identity morphism `𝟙 X` packaged as an element of `ArrowSigma C`. -/
def idArrow (X : C) : ArrowSigma C := ⟨X, X, 𝟙 X⟩

/-- Unfolding equation for `ArrowSigma.idArrow`. -/
lemma idArrow_def (X : C) : idArrow X = ⟨X, X, 𝟙 X⟩ := rfl

/-- Domain object of `idArrow X`. -/
@[simp, grind =]
lemma idArrow_dom (X : C) : (idArrow X).dom = X := rfl

/-- Codomain object of `idArrow X`. -/
@[simp, grind =]
lemma idArrow_cod (X : C) : (idArrow X).cod = X := rfl

/-- Underlying morphism of `idArrow X`. -/
@[simp]
lemma idArrow_hom (X : C) : (idArrow X).hom = 𝟙 X := rfl

/-- Injectivity of the identity-arrow embedding `idArrow : C → ArrowSigma C`. -/
lemma idArrow_inj {X Y : C} (h : idArrow X = idArrow Y) : X = Y :=
  congrArg ArrowSigma.dom h

/-- If `idArrow X` equals `⟨X, X, f⟩`, then `f = 𝟙 X`. -/
lemma eq_id_of_idArrow_eq {X : C} {f : X ⟶ X} (h : idArrow X = ⟨X, X, f⟩) : f = 𝟙 X :=
  eq_of_heq (ArrowSigma.mk.inj h).2.2.symm

/-- Whenever a category `C` has at least two distinct objects, its total arrow carrier
`ArrowSigma C` is nontrivial. -/
instance instNontrivial [Nontrivial C] : Nontrivial (ArrowSigma C) := by
  rcases ‹Nontrivial C› with ⟨X, Y, hXY⟩
  exact ⟨idArrow X, idArrow Y, fun h ↦ hXY (idArrow_inj h)⟩

end Basic

section MapFunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Functorial action of an ordinary functor `F : C ⥤ D` on `ArrowSigma`. -/
def mapFunctor (F : C ⥤ D) (a : ArrowSigma C) : ArrowSigma D :=
  ⟨F.obj a.dom, F.obj a.cod, F.map a.hom⟩

/-- Unfolding equation for `ArrowSigma.mapFunctor`. -/
lemma mapFunctor_def (F : C ⥤ D) (a : ArrowSigma C) :
    mapFunctor F a = ⟨F.obj a.dom, F.obj a.cod, F.map a.hom⟩ := rfl

/-- Domain object of `mapFunctor F a`. -/
@[simp, grind =]
lemma mapFunctor_dom (F : C ⥤ D) (a : ArrowSigma C) : (mapFunctor F a).dom = F.obj a.dom := rfl

/-- Codomain object of `mapFunctor F a`. -/
@[simp, grind =]
lemma mapFunctor_cod (F : C ⥤ D) (a : ArrowSigma C) : (mapFunctor F a).cod = F.obj a.cod := rfl

/-- Underlying morphism of `mapFunctor F a`. -/
@[simp]
lemma mapFunctor_hom (F : C ⥤ D) (a : ArrowSigma C) : (mapFunctor F a).hom = F.map a.hom := rfl

/-- Action of the identity functor `𝟭 C` on `ArrowSigma C`. -/
@[simp, grind =]
lemma mapFunctor_id (a : ArrowSigma C) : mapFunctor (𝟭 C) a = a := rfl

/-- Action of a composite functor `F ⋙ G` on `ArrowSigma C`. -/
@[simp, grind =]
lemma mapFunctor_comp (F : C ⥤ D) (G : D ⥤ E) (a : ArrowSigma C) :
    mapFunctor (F ⋙ G) a = mapFunctor G (mapFunctor F a) := rfl

/-- A functor `F : C ⥤ D` maps the identity arrow `idArrow X` to `idArrow (F.obj X)`. -/
@[simp, grind =]
lemma mapFunctor_idArrow (F : C ⥤ D) (X : C) :
    mapFunctor F (idArrow X) = idArrow (F.obj X) := by
  simp only [mapFunctor_def, idArrow_def, Functor.map_id]

end MapFunctor

end ArrowSigma

namespace StreetOneCat

/-- Canonical single-sorted $1$-category structure on the total arrow carrier `ArrowSigma C` of an
ordinary category `C`: $0$-cells are identity arrows `ArrowSigma.idArrow X`, and partial
composition sends composable pairs `(Y, Z, g)` and `(X, Y, f)` in functional order to
`(X, Z, f ≫ g)`. -/
def ofCategory (C : Type u) [Category.{v} C] : StreetOneCat (ArrowSigma C) where
  src a := ArrowSigma.idArrow a.dom
  tgt a := ArrowSigma.idArrow a.cod
  comp a b h := ⟨b.dom, a.cod, b.hom ≫ eqToHom (ArrowSigma.idArrow_inj h).symm ≫ a.hom⟩
  src_src _ := rfl
  tgt_src _ := rfl
  tgt_tgt _ := rfl
  src_tgt _ := rfl
  src_comp _ := rfl
  tgt_comp_eq _ := rfl
  comp_right_id := by
    rintro ⟨X, Y, f⟩ ⟨vx, vy, vf⟩ hv h
    have hxy : vy = vx := congrArg ArrowSigma.dom hv
    subst hxy
    have hvf : vf = 𝟙 vy := ArrowSigma.eq_id_of_idArrow_eq hv
    subst hvf
    have hX : X = vy := ArrowSigma.idArrow_inj h
    subst hX
    simp only [eqToHom_refl, Category.id_comp]
  comp_left_id := by
    rintro ⟨ux, uy, uf⟩ ⟨X, Y, f⟩ hu h
    have hxy : ux = uy := congrArg ArrowSigma.cod hu
    subst hxy
    have huf : uf = 𝟙 ux := ArrowSigma.eq_id_of_idArrow_eq hu
    subst huf
    have hY : ux = Y := ArrowSigma.idArrow_inj h
    subst hY
    simp only [eqToHom_refl, Category.comp_id]
  comp_assoc' := by
    rintro ⟨Y', Z, g₂⟩ ⟨X', Y, g₁⟩ ⟨W, X, f⟩ hab hbc _ _
    have hY : Y' = Y := ArrowSigma.idArrow_inj hab
    have hX : X' = X := ArrowSigma.idArrow_inj hbc
    subst hY hX
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]

/-- Unfolding equation for `StreetOneCat.ofCategory`. -/
lemma ofCategory_def (C : Type u) [Category.{v} C] :
    ofCategory C =
      { src := fun a ↦ ArrowSigma.idArrow a.dom, tgt := fun a ↦ ArrowSigma.idArrow a.cod
        comp := fun a b h ↦
          ⟨b.dom, a.cod, b.hom ≫ eqToHom (ArrowSigma.idArrow_inj h).symm ≫ a.hom⟩
        src_src := (ofCategory C).src_src, tgt_src := (ofCategory C).tgt_src
        tgt_tgt := (ofCategory C).tgt_tgt, src_tgt := (ofCategory C).src_tgt
        src_comp := (ofCategory C).src_comp, tgt_comp_eq := (ofCategory C).tgt_comp_eq
        comp_right_id := (ofCategory C).comp_right_id
        comp_left_id := (ofCategory C).comp_left_id
        comp_assoc' := (ofCategory C).comp_assoc' } := rfl

section OfCategoryLemmas

variable {C : Type u} [Category.{v} C]

/-- Source of an arrow in `StreetOneCat.ofCategory C`. -/
@[simp, grind =]
lemma ofCategory_src (a : ArrowSigma C) : (ofCategory C).src a = ArrowSigma.idArrow a.dom := rfl

/-- Target of an arrow in `StreetOneCat.ofCategory C`. -/
@[simp, grind =]
lemma ofCategory_tgt (a : ArrowSigma C) : (ofCategory C).tgt a = ArrowSigma.idArrow a.cod := rfl

/-- Partial composite of composable arrows in `StreetOneCat.ofCategory C`. -/
@[simp]
lemma ofCategory_comp (a b : ArrowSigma C) (h : (ofCategory C).src a = (ofCategory C).tgt b) :
    (ofCategory C).comp a b h =
      ⟨b.dom, a.cod, b.hom ≫ eqToHom (ArrowSigma.idArrow_inj h).symm ≫ a.hom⟩ := rfl

/-- Underlying morphism of a partial composite in `StreetOneCat.ofCategory C`. -/
@[simp]
lemma ofCategory_comp_hom (a b : ArrowSigma C) (h : (ofCategory C).src a = (ofCategory C).tgt b) :
    ((ofCategory C).comp a b h).hom =
      b.hom ≫ eqToHom (ArrowSigma.idArrow_inj h).symm ≫ a.hom := rfl

/-- An element of `ArrowSigma C` is a $0$-cell of `StreetOneCat.ofCategory C` if and only if it is
an identity arrow `ArrowSigma.idArrow X` for some object `X : C`. -/
lemma isZeroCell_ofCategory_iff (a : ArrowSigma C) :
    (ofCategory C).IsZeroCell a ↔ ∃ X : C, a = ArrowSigma.idArrow X := by
  rw [isZeroCell_iff, ofCategory_src]
  exact ⟨fun h ↦ ⟨a.dom, h.symm⟩, fun ⟨X, hX⟩ ↦ by rw [hX, ArrowSigma.idArrow_dom]⟩

/-- An element of `ArrowSigma C` is a $0$-cell of `StreetOneCat.ofCategory C` if and only if its
domain and codomain coincide and its underlying morphism is `eqToHom`. -/
lemma isZeroCell_ofCategory_iff_eqToHom (a : ArrowSigma C) :
    (ofCategory C).IsZeroCell a ↔ ∃ h : a.dom = a.cod, a.hom = eqToHom h := by
  rcases a with ⟨X, Y, f⟩
  rw [isZeroCell_ofCategory_iff]
  constructor
  · rintro ⟨Z, hZ⟩
    have hX : X = Z := congrArg ArrowSigma.dom hZ
    have hY : Y = Z := congrArg ArrowSigma.cod hZ
    subst hX hY
    exact ⟨rfl, ArrowSigma.eq_id_of_idArrow_eq hZ.symm⟩
  · rintro ⟨hXY, hhom⟩
    dsimp at hXY hhom
    subst hXY hhom
    exact ⟨X, rfl⟩

/-- Every identity arrow `ArrowSigma.idArrow X` is a $0$-cell of `StreetOneCat.ofCategory C`. -/
lemma isZeroCell_ofCategory_idArrow (X : C) :
    (ofCategory C).IsZeroCell (ArrowSigma.idArrow X) :=
  (isZeroCell_ofCategory_iff _).mpr ⟨X, rfl⟩

end OfCategoryLemmas

end StreetOneCat

/-- Every functor `F : C ⥤ D` induces a single-sorted $1$-functor between
`StreetOneCat.ofCategory C` and `StreetOneCat.ofCategory D` via `ArrowSigma.mapFunctor F`. -/
lemma isStreetOneFunctor_mapFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    IsStreetOneFunctor (StreetOneCat.ofCategory C) (StreetOneCat.ofCategory D)
      (ArrowSigma.mapFunctor F) := by
  rw [isStreetOneFunctor_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun ⟨Y', Z, g⟩ ⟨X, Y, f⟩ h ↦ ?_⟩
  · simp only [StreetOneCat.ofCategory_src, ArrowSigma.mapFunctor_idArrow,
      ArrowSigma.mapFunctor_dom]
  · simp only [StreetOneCat.ofCategory_tgt, ArrowSigma.mapFunctor_idArrow,
      ArrowSigma.mapFunctor_cod]
  · have hY : Y' = Y := ArrowSigma.idArrow_inj h
    subst hY
    refine ⟨rfl, ?_⟩
    simp only [StreetOneCat.ofCategory_comp, ArrowSigma.mapFunctor_def, eqToHom_refl,
      Category.id_comp, Functor.map_comp]

namespace StreetOneFunctor

section OfCategoryFunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Canonical bundled `StreetOneFunctor` on total arrow carriers induced by an ordinary functor
`F : C ⥤ D`. -/
def ofCategoryFunctor (F : C ⥤ D) :
    StreetOneFunctor (StreetOneCat.ofCategory C) (StreetOneCat.ofCategory D) :=
  ofIsStreetOneFunctor (ArrowSigma.mapFunctor F) (isStreetOneFunctor_mapFunctor F)

/-- Unfolding equation for `StreetOneFunctor.ofCategoryFunctor`. -/
lemma ofCategoryFunctor_def (F : C ⥤ D) :
    ofCategoryFunctor F =
      ofIsStreetOneFunctor (ArrowSigma.mapFunctor F) (isStreetOneFunctor_mapFunctor F) := rfl

/-- Underlying cell map of `StreetOneFunctor.ofCategoryFunctor F`. -/
@[simp, grind =]
lemma ofCategoryFunctor_toFun (F : C ⥤ D) :
    (ofCategoryFunctor F).toFun = ArrowSigma.mapFunctor F := by
  rw [ofCategoryFunctor_def, ofIsStreetOneFunctor_toFun]

/-- `StreetOneFunctor.ofCategoryFunctor` sends the identity functor `𝟭 C` to the identity
`StreetOneFunctor`. -/
@[simp, grind =]
lemma ofCategoryFunctor_id :
    ofCategoryFunctor (𝟭 C) = StreetOneFunctor.id (StreetOneCat.ofCategory C) :=
  StreetOneFunctor.ext (funext fun a ↦ by
    simp only [ofCategoryFunctor_toFun, ArrowSigma.mapFunctor_id, id_toFun, id_eq])

/-- `StreetOneFunctor.ofCategoryFunctor` sends a composite functor `F ⋙ G` to the composite
`StreetOneFunctor`. -/
@[simp, grind =]
lemma ofCategoryFunctor_comp (F : C ⥤ D) (G : D ⥤ E) :
    ofCategoryFunctor (F ⋙ G) = (ofCategoryFunctor F).comp (ofCategoryFunctor G) :=
  StreetOneFunctor.ext (funext fun a ↦ by
    simp only [ofCategoryFunctor_toFun, ArrowSigma.mapFunctor_comp, comp_toFun,
      Function.comp_apply])

end OfCategoryFunctor

end StreetOneFunctor

/-- Non-vacuity witness: there exists a small category `C` whose total arrow carrier `ArrowSigma C`
is nontrivial, contains both a $0$-cell and a non-$0$-cell of `StreetOneCat.ofCategory C`, and
admits a non-identity functorial action satisfying `IsStreetOneFunctor`. -/
lemma exists_nontrivial_streetOneCat_ofCategory :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial (ArrowSigma C))
      (x y : ArrowSigma C) (_ : (StreetOneCat.ofCategory C).IsZeroCell x)
      (_ : ¬ (StreetOneCat.ofCategory C).IsZeroCell y)
      (F : C ⥤ C) (_ : ArrowSigma.mapFunctor F ≠ _root_.id),
      IsStreetOneFunctor (StreetOneCat.ofCategory C) (StreetOneCat.ofCategory C)
        (ArrowSigma.mapFunctor F) := by
  let shift : ℕ ⥤ ℕ := Monotone.functor fun _ _ h ↦ Nat.succ_le_succ h
  refine ⟨ℕ, inferInstance, inferInstance, ArrowSigma.idArrow 0,
    ⟨0, 1, homOfLE (Nat.zero_le 1)⟩, StreetOneCat.isZeroCell_ofCategory_idArrow 0, ?_,
    shift, ?_, isStreetOneFunctor_mapFunctor shift⟩
  · rw [StreetOneCat.isZeroCell_ofCategory_iff]
    rintro ⟨k, hk⟩
    have h0 : 0 = k := congrArg ArrowSigma.dom hk
    have h1 : 1 = k := congrArg ArrowSigma.cod hk
    omega
  · intro h
    have h0 : (ArrowSigma.mapFunctor shift (ArrowSigma.idArrow 0)).dom =
        (ArrowSigma.idArrow (0 : ℕ)).dom :=
      congrArg ArrowSigma.dom (congrFun h (ArrowSigma.idArrow 0))
    exact Nat.one_ne_zero h0

end CategoryTheory
