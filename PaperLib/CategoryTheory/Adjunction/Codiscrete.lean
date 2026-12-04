/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Limits.ConnectedComponents
public import Mathlib.CategoryTheory.Adjunction.Triple
public import TauCeti.CategoryTheory.Codiscrete

/-!
# Codiscrete Categories, Lawvere's Quadruple Adjunction, and Exponential Ideals

Universe-polymorphic codiscrete categories `ULiftHom.{v} (Codiscrete X)`, the full and faithful
embedding `Cat.codiscrete : Type u ⥤ Cat.{v, u}`, Lawvere's quadruple adjunction
`Cat.connectedComponents ⊣ typeToCat ⊣ Cat.objects ⊣ Cat.codiscrete`, equivalent characterizations
of codiscrete categories via unique hom-sets, the exponential ideal property of codiscrete
categories, and connectedness and nontrivial separation from discrete categories. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.CategoryTheory.Codiscrete.uliftHomIso`,
  `PaperLib.CategoryTheory.Codiscrete.uliftHomFunctor`,
  `PaperLib.CategoryTheory.Codiscrete.uliftHomFunctorOfFun`,
  `PaperLib.CategoryTheory.Codiscrete.functorToULiftHomEquiv`: universe-polymorphic codiscrete
  structure, functoriality, and natural hom-bijection `(C ⥤ ULiftHom.{v} (Codiscrete Y)) ≃ (C → Y)`.
- `PaperLib.CategoryTheory.Cat.codiscrete`, `PaperLib.CategoryTheory.Cat.objectsCodiscreteAdj`,
  `PaperLib.CategoryTheory.Cat.connectedComponentsObjectsTriple`,
  `PaperLib.CategoryTheory.Cat.typeToCatCodiscreteTriple`,
  `PaperLib.CategoryTheory.Cat.lawvere_quadruple_adjunction`,
  `PaperLib.CategoryTheory.Cat.isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom`,
  `PaperLib.CategoryTheory.Cat.codiscrete_essImage_iff_unique_hom`,
  `PaperLib.CategoryTheory.Cat.isCodiscrete_tfae`: full/faithful codiscrete embedding, Lawvere's
  quadruple adjunction, reflectivity/coreflectivity, and codiscrete characterizations.
- `PaperLib.CategoryTheory.Codiscrete.functorCategoryEquivalence`,
  `PaperLib.CategoryTheory.Codiscrete.uliftHomFunctorCategoryEquivalence`: exponential ideal
  equivalences.
- `PaperLib.CategoryTheory.Codiscrete.instIsConnected`,
  `PaperLib.CategoryTheory.Codiscrete.instIsConnectedULiftHom`,
  `PaperLib.CategoryTheory.Codiscrete.uniqueConnectedComponents`,
  `PaperLib.CategoryTheory.Codiscrete.uniqueConnectedComponentsULiftHom`,
  `PaperLib.CategoryTheory.Codiscrete.isEmpty_discrete_equivalence_uliftHom`,
  `PaperLib.CategoryTheory.Cat.isEmpty_typeToCat_iso_codiscrete`: connectedness of nonempty
  codiscrete categories and separation from discrete categories for `[Nontrivial X]`.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications **50**, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511525858`, ISBN 0-521-44178-1.
* F. W. Lawvere, *Axiomatic cohesion*, Theory and Applications of Categories **19** (2007),
  41–49, `doi:10.70930/tac/rwez60o2`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* E. Riehl, *Category theory in context*, Dover Publications, 2017, ISBN 048680903X.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open scoped PaperLib.CategoryTheory.Discrete PaperLib.CategoryTheory.Cat

/-! ### 1. Universe-Polymorphic Codiscrete Categories and Embeddings -/

namespace Codiscrete

section ULiftHomStructure

universe v u
variable {X : Type u}

/-- `Codiscrete X` inherits nontriviality from `X`. -/
scoped instance instNontrivial [Nontrivial X] : Nontrivial (_root_.CategoryTheory.Codiscrete X) :=
  codiscreteEquiv.nontrivial

/-- `ULiftHom.{v} (Codiscrete X)` inherits nontriviality from `X`. -/
scoped instance instNontrivialULiftHom [Nontrivial X] :
    Nontrivial (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
  ULiftHom.objEquiv.symm.nontrivial

/-- Canonical isomorphism between any two objects of `ULiftHom.{v} (Codiscrete X)`. -/
@[expose] def uliftHomIso (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) : x ≅ y where
  hom := ⟨()⟩
  inv := ⟨()⟩

/-- Definitional formula for `Codiscrete.uliftHomIso`. -/
lemma uliftHomIso_def (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    uliftHomIso x y = { hom := ⟨()⟩, inv := ⟨()⟩ } := rfl

/-- Forward morphism of `Codiscrete.uliftHomIso x y`. -/
@[simp, grind =]
lemma uliftHomIso_hom (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    (uliftHomIso x y).hom = ⟨()⟩ := rfl

/-- Inverse morphism of `Codiscrete.uliftHomIso x y`. -/
@[simp, grind =]
lemma uliftHomIso_inv (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    (uliftHomIso x y).inv = ⟨()⟩ := rfl

/-- Every hom-set in `ULiftHom.{v} (Codiscrete X)` has a unique morphism. -/
scoped instance instUniqueHomULiftHom (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    Unique (x ⟶ y) where
  default := (uliftHomIso x y).hom
  uniq f := by cases f; rfl

/-- The default morphism in `ULiftHom.{v} (Codiscrete X)` is `⟨()⟩`. -/
@[scoped simp]
lemma default_uliftHom_hom (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    (default : x ⟶ y) = ⟨()⟩ := rfl

/-- Every isomorphism set in `ULiftHom.{v} (Codiscrete X)` has a unique element. -/
scoped instance instUniqueIsoULiftHom (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    Unique (x ≅ y) where
  default := uliftHomIso x y
  uniq e := Iso.ext (Subsingleton.elim e.hom default)

/-- The default isomorphism in `ULiftHom.{v} (Codiscrete X)` is `uliftHomIso x y`. -/
@[simp] lemma default_uliftHom_iso (x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    (default : x ≅ y) = uliftHomIso x y := rfl

variable (X) in
/-- The universe-lifted codiscrete category `ULiftHom.{v} (Codiscrete X)` is thin. -/
scoped instance instIsThinULiftHom :
    Quiver.IsThin (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
  fun x y ↦ inferInstanceAs (Subsingleton (x ⟶ y))

variable (X) in
/-- Every morphism in `ULiftHom.{v} (Codiscrete X)` is invertible via `Codiscrete.isGroupoid`. -/
scoped instance instIsGroupoidULiftHom :
    IsGroupoid (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) where
  all_isIso f := by
    have : IsIso f.down := IsGroupoid.all_isIso f.down
    exact ⟨⟨⟨inv f.down⟩, ULift.ext (IsIso.hom_inv_id f.down),
      ULift.ext (IsIso.inv_hom_id f.down)⟩⟩

end ULiftHomStructure

/-- Any map `C → Y` from the objects of `C` to `Y` lifts to `C ⥤ ULiftHom.{v} (Codiscrete Y)`. -/
@[expose] def uliftHomFunctor.{v, v₁, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}
    (f : C → Y) : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y) where
  obj X := ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (f X))
  map _ := ⟨()⟩

/-- Definitional formula for `Codiscrete.uliftHomFunctor`. -/
lemma uliftHomFunctor_def.{v, v₁, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}
    (f : C → Y) : uliftHomFunctor.{v} f =
      { obj := fun X ↦ ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (f X)),
        map := fun _ ↦ ⟨()⟩ } := rfl

/-- Object action of `Codiscrete.uliftHomFunctor f`. -/
@[simp, grind =] lemma uliftHomFunctor_obj.{v, v₁, u₁, u₂} {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} (f : C → Y) (X : C) :
    (uliftHomFunctor.{v} f).obj X =
      ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (f X)) := rfl

/-- Morphism action of `Codiscrete.uliftHomFunctor f`. -/
@[simp, grind =] lemma uliftHomFunctor_map.{v, v₁, u₁, u₂} {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} (f : C → Y) {X₁ X₂ : C} (u : X₁ ⟶ X₂) :
    (uliftHomFunctor.{v} f).map u = ⟨()⟩ := rfl

/-- Functor between universe-polymorphic codiscrete categories induced by `f : X → Y`. -/
@[expose] def uliftHomFunctorOfFun.{v, v', u₁, u₂} {X : Type u₁} {Y : Type u₂} (f : X → Y) :
    ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X) ⥤
      ULiftHom.{v'} (_root_.CategoryTheory.Codiscrete Y) :=
  uliftHomFunctor.{v'}
    (fun x : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X) ↦ f (ULiftHom.objDown x).as)

/-- Definitional formula for `Codiscrete.uliftHomFunctorOfFun`. -/
lemma uliftHomFunctorOfFun_def.{v, v', u₁, u₂} {X : Type u₁} {Y : Type u₂} (f : X → Y) :
    uliftHomFunctorOfFun.{v, v'} f =
      uliftHomFunctor.{v'}
        (fun x : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X) ↦
          f (ULiftHom.objDown x).as) := rfl

/-- Object action of `Codiscrete.uliftHomFunctorOfFun f`. -/
@[simp, grind =] lemma uliftHomFunctorOfFun_obj.{v, v', u₁, u₂} {X : Type u₁} {Y : Type u₂}
    (f : X → Y) (x : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    (uliftHomFunctorOfFun.{v, v'} f).obj x =
      ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (f (ULiftHom.objDown x).as)) := rfl

/-- Morphism action of `Codiscrete.uliftHomFunctorOfFun f`. -/
@[simp, grind =] lemma uliftHomFunctorOfFun_map.{v, v', u₁, u₂} {X : Type u₁} {Y : Type u₂}
    (f : X → Y) {x y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)} (u : x ⟶ y) :
    (uliftHomFunctorOfFun.{v, v'} f).map u = ⟨()⟩ := rfl

/-- `Codiscrete.uliftHomFunctorOfFun` sends the identity function to the identity functor. -/
@[simp, grind =] lemma uliftHomFunctorOfFun_id.{v, u} (X : Type u) :
    uliftHomFunctorOfFun.{v, v} (id : X → X) =
      𝟭 (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- `Codiscrete.uliftHomFunctorOfFun` preserves composition of functions. -/
lemma uliftHomFunctorOfFun_comp.{v₁, v₂, v₃, u₁, u₂, u₃} {X : Type u₁} {Y : Type u₂}
    {Z : Type u₃} (f : X → Y) (g : Y → Z) :
    uliftHomFunctorOfFun.{v₁, v₃} (g ∘ f) =
      uliftHomFunctorOfFun.{v₁, v₂} f ⋙ uliftHomFunctorOfFun.{v₂, v₃} g :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Restricting `C ⥤ ULiftHom.{v} (Codiscrete Y)` to objects gives a bijection with `C → Y`. -/
@[expose] def functorToULiftHomEquiv.{v, v₁, u₁, u₂} (C : Type u₁) [Category.{v₁} C] (Y : Type u₂) :
    (C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) ≃ (C → Y) where
  toFun F X := (ULiftHom.objDown (F.obj X)).as
  invFun := uliftHomFunctor.{v}
  left_inv F :=
    _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ u ↦ Subsingleton.elim _ (F.map u))
  right_inv _ := rfl

/-- Definitional formula for `Codiscrete.functorToULiftHomEquiv`. -/
lemma functorToULiftHomEquiv_def.{v, v₁, u₁, u₂} (C : Type u₁) [Category.{v₁} C] (Y : Type u₂)
    (F : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) :
    functorToULiftHomEquiv.{v} C Y F = fun X ↦ (ULiftHom.objDown (F.obj X)).as := rfl

/-- Evaluation of `Codiscrete.functorToULiftHomEquiv C Y F` at an object `X`. -/
@[simp, grind =] lemma functorToULiftHomEquiv_apply.{v, v₁, u₁, u₂} {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} (F : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) (X : C) :
    functorToULiftHomEquiv.{v} C Y F X = (ULiftHom.objDown (F.obj X)).as := rfl

/-- Inverse evaluation of `Codiscrete.functorToULiftHomEquiv C Y` on a map `f : C → Y`. -/
@[simp, grind =] lemma functorToULiftHomEquiv_symm_apply.{v, v₁, u₁, u₂} {C : Type u₁}
    [Category.{v₁} C] {Y : Type u₂} (f : C → Y) :
    (functorToULiftHomEquiv.{v} C Y).symm f = uliftHomFunctor.{v} f := rfl

/-- Left naturality of `Codiscrete.functorToULiftHomEquiv` with respect to precomposition. -/
lemma functorToULiftHomEquiv_naturality_left.{v, v₁, v₂, u₁, u₂, u₃}
    {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C] {Y : Type u₃}
    (G : B ⥤ C) (F : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) :
    functorToULiftHomEquiv.{v} B Y (G ⋙ F) = functorToULiftHomEquiv.{v} C Y F ∘ G.obj := rfl

/-- Right naturality of `Codiscrete.functorToULiftHomEquiv` with respect to postcomposition. -/
lemma functorToULiftHomEquiv_naturality_right.{v, v', v₁, u₁, u₂, u₃}
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂} {Z : Type u₃}
    (F : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) (h : Y → Z) :
    functorToULiftHomEquiv.{v'} C Z (F ⋙ uliftHomFunctorOfFun.{v, v'} h) =
      h ∘ functorToULiftHomEquiv.{v} C Y F := rfl

end Codiscrete

namespace Cat

section CodiscreteEmbedding

open scoped PaperLib.CategoryTheory.Codiscrete

universe v u

/-- Functor `Type u ⥤ Cat.{v, u}` sending `X` to `ULiftHom.{v} (Codiscrete X)`. -/
@[expose] def codiscrete : Type u ⥤ _root_.CategoryTheory.Cat.{v, u} where
  obj X := _root_.CategoryTheory.Cat.of (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))
  map f := (Codiscrete.uliftHomFunctorOfFun.{v, v} f).toCatHom
  map_id X := _root_.CategoryTheory.Cat.Hom.ext (Codiscrete.uliftHomFunctorOfFun_id X)
  map_comp f g :=
    _root_.CategoryTheory.Cat.Hom.ext (Codiscrete.uliftHomFunctorOfFun_comp.{v, v, v} f g)

/-- Definitional formula for `Cat.codiscrete`. -/
lemma codiscrete_def :
    codiscrete.{v, u} =
      { obj := fun X ↦
          _root_.CategoryTheory.Cat.of (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))
        map := fun f ↦ (Codiscrete.uliftHomFunctorOfFun.{v, v} f).toCatHom
        map_id := fun X ↦
          _root_.CategoryTheory.Cat.Hom.ext (Codiscrete.uliftHomFunctorOfFun_id X)
        map_comp := fun f g ↦
          _root_.CategoryTheory.Cat.Hom.ext
            (Codiscrete.uliftHomFunctorOfFun_comp.{v, v, v} f g) } := rfl

/-- Object action of `Cat.codiscrete`. -/
@[simp, grind =] lemma codiscrete_obj (X : Type u) :
    codiscrete.{v, u}.obj X =
      _root_.CategoryTheory.Cat.of (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) := rfl

/-- Morphism action of `Cat.codiscrete`. -/
@[simp, grind =] lemma codiscrete_map {X Y : Type u} (f : X ⟶ Y) :
    codiscrete.{v, u}.map f = (Codiscrete.uliftHomFunctorOfFun.{v, v} f).toCatHom := rfl

/-- The universe-polymorphic codiscrete embedding `Cat.codiscrete` is faithful. -/
instance instFaithfulCodiscrete : _root_.CategoryTheory.Functor.Faithful codiscrete.{v, u} where
  map_injective {X Y} _ _ h := by
    ext x
    have hobj := _root_.CategoryTheory.Functor.congr_obj congr(($h).toFunctor)
      (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk x) :
        ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))
    exact congrArg
      (fun z : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y) ↦ (ULiftHom.objDown z).as) hobj

/-- The universe-polymorphic codiscrete embedding `Cat.codiscrete` is full. -/
instance instFullCodiscrete : _root_.CategoryTheory.Functor.Full codiscrete.{v, u} where
  map_surjective F :=
    ⟨↾fun x ↦ (ULiftHom.objDown.{u, v} (F.toFunctor.obj
        (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk x) :
          ULiftHom.{v} (_root_.CategoryTheory.Codiscrete _)))).as,
      _root_.CategoryTheory.Cat.Hom.ext <|
        _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ULift.ext rfl)⟩

/-- Canonical natural isomorphism `typeToCat ⋙ Cat.objects ≅ 𝟭 (Type u)`. -/
@[expose] def typeToCatCompObjectsIso :
    typeToCat.{u} ⋙ _root_.CategoryTheory.Cat.objects.{u, u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := ↾_root_.CategoryTheory.Discrete.as
        inv := ↾_root_.CategoryTheory.Discrete.mk })
    (fun _ ↦ by ext; rfl)

/-- Definitional formula for `Cat.typeToCatCompObjectsIso`. -/
lemma typeToCatCompObjectsIso_def :
    typeToCatCompObjectsIso.{u} =
      NatIso.ofComponents
        (fun _ ↦
          { hom := ↾_root_.CategoryTheory.Discrete.as
            inv := ↾_root_.CategoryTheory.Discrete.mk })
        (fun _ ↦ by ext; rfl) := rfl

/-- Evaluation of the forward component of `Cat.typeToCatCompObjectsIso`. -/
@[simp, grind =] lemma typeToCatCompObjectsIso_hom_app_apply (X : Type u)
    (x : _root_.CategoryTheory.Discrete X) :
    dsimp% typeToCatCompObjectsIso.{u}.hom.app X x = x.as := rfl

/-- Evaluation of the inverse component of `Cat.typeToCatCompObjectsIso`. -/
@[simp, grind =] lemma typeToCatCompObjectsIso_inv_app_apply (X : Type u) (x : X) :
    dsimp% typeToCatCompObjectsIso.{u}.inv.app X x = _root_.CategoryTheory.Discrete.mk x := rfl

/-- Canonical natural isomorphism `Cat.codiscrete ⋙ Cat.objects ≅ 𝟭 (Type u)`. -/
@[expose] def codiscreteCompObjectsIso :
    codiscrete.{v, u} ⋙ _root_.CategoryTheory.Cat.objects.{v, u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ↾fun x : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X) ↦
          (ULiftHom.objDown x).as
        inv := ↾fun x : X ↦
          (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk x) :
            ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) })
    (fun _ ↦ by ext; rfl)

/-- Definitional formula for `Cat.codiscreteCompObjectsIso`. -/
lemma codiscreteCompObjectsIso_def :
    codiscreteCompObjectsIso.{v, u} =
      NatIso.ofComponents
        (fun X ↦
          { hom := ↾fun x : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X) ↦
              (ULiftHom.objDown x).as
            inv := ↾fun x : X ↦
              (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk x) :
                ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) })
        (fun _ ↦ by ext; rfl) := rfl

/-- Evaluation of the forward component of `Cat.codiscreteCompObjectsIso`. -/
@[simp, grind =]
lemma codiscreteCompObjectsIso_hom_app_apply (X : Type u)
    (x : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :
    dsimp% codiscreteCompObjectsIso.{v, u}.hom.app X x = (ULiftHom.objDown x).as := rfl

/-- Evaluation of the inverse component of `Cat.codiscreteCompObjectsIso`. -/
@[simp, grind =] lemma codiscreteCompObjectsIso_inv_app_apply (X : Type u) (x : X) :
    dsimp% codiscreteCompObjectsIso.{v, u}.inv.app X x =
      (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk x) :
        ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) := rfl

/-! ### 2. Lawvere's Quadruple Adjunction and Codiscrete Characterizations -/

/-- Adjunction `Cat.objects ⊣ Cat.codiscrete` between `Cat.{v, u}` and `Type u`. -/
@[expose] def objectsCodiscreteAdj :
    _root_.CategoryTheory.Cat.objects.{v, u} ⊣ codiscrete.{v, u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun C Y ↦
        TypeCat.homEquiv.trans <|
          (Codiscrete.functorToULiftHomEquiv.{v} C Y).symm.trans <|
            (_root_.CategoryTheory.Cat.Hom.equivFunctor C (codiscrete.{v, u}.obj Y)).symm
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦
        _root_.CategoryTheory.Cat.Hom.ext <|
          _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ULift.ext rfl) }

/-- Definitional formula for `Cat.objectsCodiscreteAdj`. -/
lemma objectsCodiscreteAdj_def :
    objectsCodiscreteAdj.{v, u} =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun C Y ↦
            TypeCat.homEquiv.trans <|
              (Codiscrete.functorToULiftHomEquiv.{v} C Y).symm.trans <|
                (_root_.CategoryTheory.Cat.Hom.equivFunctor C (codiscrete.{v, u}.obj Y)).symm
          homEquiv_naturality_left_symm := fun _ _ ↦ rfl
          homEquiv_naturality_right := fun _ _ ↦
            _root_.CategoryTheory.Cat.Hom.ext <|
              _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ULift.ext rfl) } := rfl

/-- Forward direction of the hom-set bijection of `Cat.objectsCodiscreteAdj`. -/
@[simp, grind =] lemma objectsCodiscreteAdj_homEquiv_apply
    {C : _root_.CategoryTheory.Cat.{v, u}} {Y : Type u}
    (f : _root_.CategoryTheory.Cat.objects.{v, u}.obj C ⟶ Y) :
    dsimp% objectsCodiscreteAdj.{v, u}.homEquiv C Y f =
      (Codiscrete.uliftHomFunctor.{v} (TypeCat.homEquiv f)).toCatHom := rfl

/-- Inverse direction of the hom-set bijection of `Cat.objectsCodiscreteAdj`. -/
@[simp, grind =] lemma objectsCodiscreteAdj_homEquiv_symm_apply
    {C : _root_.CategoryTheory.Cat.{v, u}} {Y : Type u}
    (F : C ⟶ codiscrete.{v, u}.obj Y) (X : C) :
    dsimp% (objectsCodiscreteAdj.{v, u}.homEquiv C Y).symm F X =
      (ULiftHom.objDown (F.toFunctor.obj X)).as := rfl

/-- Component of the unit of `Cat.objectsCodiscreteAdj` at `C`. -/
@[simp, grind =] lemma objectsCodiscreteAdj_unit_app (C : _root_.CategoryTheory.Cat.{v, u}) :
    objectsCodiscreteAdj.{v, u}.unit.app C =
      (Codiscrete.uliftHomFunctor.{v} (id : C → C)).toCatHom := rfl

/-- Evaluation of the counit component of `Cat.objectsCodiscreteAdj` at `Y`. -/
@[simp, grind =]
lemma objectsCodiscreteAdj_counit_app_apply (Y : Type u)
    (y : ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) :
    dsimp% objectsCodiscreteAdj.{v, u}.counit.app Y y = (ULiftHom.objDown y).as := rfl

/-- `Cat.codiscrete : Type u ⥤ Cat.{v, u}` is reflective with reflector `Cat.objects`. -/
instance instReflectiveCodiscrete : Reflective codiscrete.{v, u} where
  L := _root_.CategoryTheory.Cat.objects.{v, u}
  adj := objectsCodiscreteAdj.{v, u}

/-- `typeToCat : Type u ⥤ Cat.{u, u}` is reflective with reflector `Cat.connectedComponents`. -/
scoped instance instReflectiveTypeToCat : Reflective typeToCat.{u} where
  L := _root_.CategoryTheory.Cat.connectedComponents.{u, u}
  adj := _root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u}

/-- `typeToCat : Type u ⥤ Cat.{u, u}` is coreflective with coreflector `Cat.objects`. -/
scoped instance instCoreflectiveTypeToCat : Coreflective typeToCat.{u} where
  R := _root_.CategoryTheory.Cat.objects.{u, u}
  adj := _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}

/-- The counit `Cat.connectedComponentsTypeToCatAdj.counit` is a natural isomorphism. -/
scoped instance instIsIsoConnectedComponentsTypeToCatAdjCounit :
    IsIso _root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u}.counit :=
  NatIso.isIso_of_isIso_app _

/-- The unit `Cat.typeToCatObjectsAdj.unit` is a natural isomorphism. -/
scoped instance instIsIsoTypeToCatObjectsAdjUnit :
    IsIso _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}.unit :=
  NatIso.isIso_of_isIso_app _

/-- The counit `Cat.objectsCodiscreteAdj.counit` is a natural isomorphism. -/
instance instIsIsoObjectsCodiscreteAdjCounit : IsIso objectsCodiscreteAdj.{v, u}.counit :=
  NatIso.isIso_of_isIso_app _

/-- Canonical natural isomorphism `typeToCat ⋙ Cat.connectedComponents ≅ 𝟭 (Type u)`. -/
@[expose] def typeToCatCompConnectedComponentsIso :
    typeToCat.{u} ⋙ _root_.CategoryTheory.Cat.connectedComponents.{u, u} ≅ 𝟭 (Type u) where
  hom := _root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u}.counit
  inv :=
    { app := fun _ ↦
        ↾fun x ↦
          _root_.CategoryTheory.ConnectedComponents.mk (_root_.CategoryTheory.Discrete.mk x)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by ext X z; obtain ⟨⟨x⟩, rfl⟩ := Quotient.exists_rep z; rfl
  inv_hom_id := rfl

/-- Definitional formula for the forward morphism of `Cat.typeToCatCompConnectedComponentsIso`. -/
lemma typeToCatCompConnectedComponentsIso_def :
    typeToCatCompConnectedComponentsIso.{u}.hom =
      _root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u}.counit := rfl

/-- Evaluation of the forward component of `Cat.typeToCatCompConnectedComponentsIso` on `mk x`. -/
@[simp, grind =]
lemma typeToCatCompConnectedComponentsIso_hom_app_apply_mk (X : Type u)
    (x : _root_.CategoryTheory.Discrete X) :
    dsimp% typeToCatCompConnectedComponentsIso.{u}.hom.app X
        (_root_.CategoryTheory.ConnectedComponents.mk x) = x.as := rfl

/-- Evaluation of the inverse component of `Cat.typeToCatCompConnectedComponentsIso`. -/
@[simp, grind =] lemma typeToCatCompConnectedComponentsIso_inv_app_apply (X : Type u) (x : X) :
    dsimp% typeToCatCompConnectedComponentsIso.{u}.inv.app X x =
      _root_.CategoryTheory.ConnectedComponents.mk (_root_.CategoryTheory.Discrete.mk x) := rfl

/-- Lower adjoint triple `Cat.connectedComponents ⊣ typeToCat ⊣ Cat.objects`. -/
@[expose] def connectedComponentsObjectsTriple :
    Adjunction.Triple _root_.CategoryTheory.Cat.connectedComponents.{u, u} typeToCat.{u}
      _root_.CategoryTheory.Cat.objects.{u, u} where
  adj₁ := _root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u}
  adj₂ := _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}

/-- Definitional formula for `Cat.connectedComponentsObjectsTriple`. -/
lemma connectedComponentsObjectsTriple_def :
    connectedComponentsObjectsTriple.{u} =
      ⟨_root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u},
        _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}⟩ := rfl

/-- First adjunction in `Cat.connectedComponentsObjectsTriple`. -/
@[simp, grind =] lemma connectedComponentsObjectsTriple_adj₁ :
    connectedComponentsObjectsTriple.{u}.adj₁ =
      _root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u} := rfl

/-- Second adjunction in `Cat.connectedComponentsObjectsTriple`. -/
@[simp, grind =] lemma connectedComponentsObjectsTriple_adj₂ :
    connectedComponentsObjectsTriple.{u}.adj₂ =
      _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u} := rfl

/-- Upper adjoint triple `typeToCat ⊣ Cat.objects ⊣ Cat.codiscrete`. -/
@[expose] def typeToCatCodiscreteTriple :
    Adjunction.Triple typeToCat.{u} _root_.CategoryTheory.Cat.objects.{u, u}
      codiscrete.{u, u} where
  adj₁ := _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}
  adj₂ := objectsCodiscreteAdj.{u, u}

/-- Definitional formula for `Cat.typeToCatCodiscreteTriple`. -/
lemma typeToCatCodiscreteTriple_def :
    typeToCatCodiscreteTriple.{u} =
      ⟨_root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}, objectsCodiscreteAdj.{u, u}⟩ := rfl

/-- First adjunction in `Cat.typeToCatCodiscreteTriple`. -/
@[simp, grind =] lemma typeToCatCodiscreteTriple_adj₁ :
    typeToCatCodiscreteTriple.{u}.adj₁ = _root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u} := rfl

/-- Second adjunction in `Cat.typeToCatCodiscreteTriple`. -/
@[simp, grind =] lemma typeToCatCodiscreteTriple_adj₂ :
    typeToCatCodiscreteTriple.{u}.adj₂ = objectsCodiscreteAdj.{u, u} := rfl

/-- Lawvere's quadruple adjunction `π₀ ⊣ Disc ⊣ Ob ⊣ Codisc` on `Cat.{u, u}` and `Type u`. -/
theorem lawvere_quadruple_adjunction :
    Nonempty (_root_.CategoryTheory.Cat.connectedComponents.{u, u} ⊣ typeToCat.{u}) ∧
      Nonempty (typeToCat.{u} ⊣ _root_.CategoryTheory.Cat.objects.{u, u}) ∧
      Nonempty (_root_.CategoryTheory.Cat.objects.{u, u} ⊣ codiscrete.{u, u}) :=
  ⟨⟨_root_.CategoryTheory.Cat.connectedComponentsTypeToCatAdj.{u}⟩,
    ⟨_root_.CategoryTheory.Cat.typeToCatObjectsAdj.{u}⟩,
    ⟨objectsCodiscreteAdj.{u, u}⟩⟩

/-- Unique inhabitance of every hom-set of `C` is equivalent to `Subsingleton` and `Nonempty`. -/
theorem nonempty_unique_hom_iff_subsingleton_and_nonempty (C : Type u) [Category.{v} C] :
    (∀ X Y : C, Nonempty (Unique (X ⟶ Y))) ↔
      ∀ X Y : C, Subsingleton (X ⟶ Y) ∧ Nonempty (X ⟶ Y) :=
  forall₂_congr fun X Y ↦
    ⟨fun ⟨h⟩ ↦ ⟨h.instSubsingleton, ⟨h.default⟩⟩,
      fun ⟨hsub, ⟨f⟩⟩ ↦ ⟨@uniqueOfSubsingleton (X ⟶ Y) hsub f⟩⟩

private noncomputable def inverseUnitOfUniqueHom {C : Type u} [Category.{v} C]
    (h : ∀ X Y : C, Nonempty (Unique (X ⟶ Y))) :
    ULiftHom.{v} (_root_.CategoryTheory.Codiscrete C) ⥤ C where
  obj x := (ULiftHom.objDown x).as
  map {x y} _ := (h (ULiftHom.objDown x).as (ULiftHom.objDown y).as).some.default
  map_id x := ((h _ _).some.uniq (𝟙 (ULiftHom.objDown x).as)).symm
  map_comp {x _ z} _ _ := ((h (ULiftHom.objDown x).as (ULiftHom.objDown z).as).some.uniq _).symm

/-- Unit `η_C` of `Cat.objects ⊣ Cat.codiscrete` is an iso iff every hom-set of `C` is `Unique`. -/
theorem isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom (C : Type u) [Category.{v} C] :
    IsIso (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)) ↔
      ∀ X Y : C, Nonempty (Unique (X ⟶ Y)) := by
  constructor
  · intro hiso X Y
    let e : C ≌ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete C) :=
      _root_.CategoryTheory.Cat.equivOfIso
        (@asIso _ _ _ _
          (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)) hiso)
    exact ⟨e.fullyFaithfulFunctor.homEquiv.unique⟩
  · intro h
    refine ⟨⟨(inverseUnitOfUniqueHom h).toCatHom, ?_, ?_⟩⟩
    · exact _root_.CategoryTheory.Cat.Hom.ext <| _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl)
        (fun X Y _ ↦ (h X Y).some.instSubsingleton.elim _ _)
    · exact _root_.CategoryTheory.Cat.Hom.ext <|
        _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ULift.ext rfl)

/-- Underlying functor of `η_C` is an equivalence iff every hom-set of `C` has a unique element. -/
theorem isEquivalence_objectsCodiscreteAdj_unit_app_iff_unique_hom (C : Type u) [Category.{v} C] :
    (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)).toFunctor.IsEquivalence
      ↔ ∀ X Y : C, Nonempty (Unique (X ⟶ Y)) := by
  constructor
  · intro heq X Y
    let F := (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)).toFunctor
    let ff := F.asEquivalence.fullyFaithfulFunctor
    let huniq :
        Unique (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk X) ⟶
          (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk Y) :
            ULiftHom.{v} (_root_.CategoryTheory.Codiscrete C))) := inferInstance
    exact ⟨@Equiv.unique _ _ huniq ff.homEquiv⟩
  · intro h
    have : IsIso (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)) :=
      (isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom C).mpr h
    exact (_root_.CategoryTheory.Cat.equivOfIso
      (asIso (objectsCodiscreteAdj.{v, u}.unit.app
        (_root_.CategoryTheory.Cat.of C)))).isEquivalence_functor

/-- `Cat.of C` lies in `(Cat.codiscrete).essImage` iff every hom-set of `C` has a unique element. -/
theorem codiscrete_essImage_iff_unique_hom (C : Type u) [Category.{v} C] :
    (codiscrete.{v, u}).essImage (_root_.CategoryTheory.Cat.of C) ↔
      ∀ X Y : C, Nonempty (Unique (X ⟶ Y)) := by
  rw [← objectsCodiscreteAdj.{v, u}.isIso_unit_app_iff_mem_essImage,
    isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom]

/-- `η_C` is an isomorphism in `Cat` iff its underlying functor is an equivalence of categories. -/
theorem isEquivalence_objectsCodiscreteAdj_unit_app_iff_isIso (C : Type u) [Category.{v} C] :
    (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)).toFunctor.IsEquivalence
      ↔ IsIso (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)) := by
  rw [isEquivalence_objectsCodiscreteAdj_unit_app_iff_unique_hom,
    isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom]

/-- `Cat.of C` lies in `(Cat.codiscrete).essImage` iff `η_C` is an isomorphism in `Cat`. -/
theorem codiscrete_essImage_iff_isIso_objectsCodiscreteAdj_unit_app (C : Type u) [Category.{v} C] :
    (codiscrete.{v, u}).essImage (_root_.CategoryTheory.Cat.of C) ↔
      IsIso (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)) :=
  (objectsCodiscreteAdj.{v, u}.isIso_unit_app_iff_mem_essImage).symm

/-- `η_C` is an isomorphism in `Cat` iff every hom-set of `C` is `Subsingleton` and `Nonempty`. -/
theorem isIso_objectsCodiscreteAdj_unit_app_iff_subsingleton_and_nonempty
    (C : Type u) [Category.{v} C] :
    IsIso (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)) ↔
      ∀ X Y : C, Subsingleton (X ⟶ Y) ∧ Nonempty (X ⟶ Y) := by
  rw [isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom,
    nonempty_unique_hom_iff_subsingleton_and_nonempty]

/-- `Cat.of C` lies in `codiscrete.essImage` iff every hom-set is subsingleton and nonempty. -/
theorem codiscrete_essImage_iff_subsingleton_and_nonempty (C : Type u) [Category.{v} C] :
    (codiscrete.{v, u}).essImage (_root_.CategoryTheory.Cat.of C) ↔
      ∀ X Y : C, Subsingleton (X ⟶ Y) ∧ Nonempty (X ⟶ Y) := by
  rw [codiscrete_essImage_iff_unique_hom, nonempty_unique_hom_iff_subsingleton_and_nonempty]

/-- Four-way equivalence characterizing codiscrete categories in `Cat.{v, u}`: invertibility of the
unit `η_C`, equivalence of categories for `η_C`, membership in `Cat.codiscrete.essImage`, and
unique inhabitance of every hom-set `X ⟶ Y`. -/
theorem isCodiscrete_tfae (C : Type u) [Category.{v} C] :
    List.TFAE
      [ IsIso (objectsCodiscreteAdj.{v, u}.unit.app (_root_.CategoryTheory.Cat.of C)),
        (objectsCodiscreteAdj.{v, u}.unit.app
          (_root_.CategoryTheory.Cat.of C)).toFunctor.IsEquivalence,
        (codiscrete.{v, u}).essImage (_root_.CategoryTheory.Cat.of C),
        ∀ X Y : C, Nonempty (Unique (X ⟶ Y)) ] := by
  refine List.tfae_of_forall (b := ∀ X Y : C, Nonempty (Unique (X ⟶ Y))) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [isIso_objectsCodiscreteAdj_unit_app_iff_unique_hom C,
    isEquivalence_objectsCodiscreteAdj_unit_app_iff_unique_hom C,
    codiscrete_essImage_iff_unique_hom C, Iff.rfl]

end CodiscreteEmbedding

end Cat

/-! ### 3. Exponential Ideal Property of Codiscrete Categories -/

namespace Codiscrete

section ExponentialIdeal

universe v v₁ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}

/-- Between any two functors into `Codiscrete Y`, there is a unique natural transformation. -/
scoped instance instUniqueNatTrans (F G : C ⥤ _root_.CategoryTheory.Codiscrete Y) :
    Unique (F ⟶ G) where
  default := _root_.CategoryTheory.Codiscrete.natTrans
  uniq α := NatTrans.ext (funext fun X ↦ Subsingleton.elim (α.app X) _)

/-- The default natural transformation into `Codiscrete Y` is `Codiscrete.natTrans`. -/
@[simp]
lemma default_natTrans (F G : C ⥤ _root_.CategoryTheory.Codiscrete Y) :
    (default : F ⟶ G) = _root_.CategoryTheory.Codiscrete.natTrans := rfl

/-- Between any two functors into `Codiscrete Y`, there is a unique natural isomorphism. -/
scoped instance instUniqueNatIso (F G : C ⥤ _root_.CategoryTheory.Codiscrete Y) :
    Unique (F ≅ G) where
  default := _root_.CategoryTheory.Codiscrete.natIso
  uniq e := Iso.ext (Subsingleton.elim e.hom default)

/-- The default natural isomorphism between functors into `Codiscrete Y` is `Codiscrete.natIso`. -/
@[simp] lemma default_natIso (F G : C ⥤ _root_.CategoryTheory.Codiscrete Y) :
    (default : F ≅ G) = _root_.CategoryTheory.Codiscrete.natIso := rfl

/-- Canonical natural transformation between any two functors into `ULiftHom.{v} (Codiscrete Y)`. -/
@[expose] def uliftHomNatTrans {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} :
    F ⟶ G where
  app X := (uliftHomIso (F.obj X) (G.obj X)).hom
  naturality _ _ _ := Subsingleton.elim _ _

/-- Definitional formula for `Codiscrete.uliftHomNatTrans`. -/
lemma uliftHomNatTrans_def {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} :
    (uliftHomNatTrans : F ⟶ G) =
      { app := fun X ↦ (uliftHomIso (F.obj X) (G.obj X)).hom
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } := rfl

/-- Component of `Codiscrete.uliftHomNatTrans` at `X`. -/
@[simp, grind =] lemma uliftHomNatTrans_app
    {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} (X : C) :
    (uliftHomNatTrans : F ⟶ G).app X = ⟨()⟩ := rfl

/-- Canonical natural isomorphism between any two functors into `ULiftHom.{v} (Codiscrete Y)`. -/
@[expose] def uliftHomNatIso {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} :
    F ≅ G where
  hom := uliftHomNatTrans
  inv := uliftHomNatTrans
  hom_inv_id := NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)

/-- Definitional formula for `Codiscrete.uliftHomNatIso`. -/
lemma uliftHomNatIso_def {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} :
    (uliftHomNatIso : F ≅ G) = { hom := uliftHomNatTrans, inv := uliftHomNatTrans } := rfl

/-- Forward natural transformation of `Codiscrete.uliftHomNatIso`. -/
@[simp, grind =] lemma uliftHomNatIso_hom
    {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} :
    (uliftHomNatIso : F ≅ G).hom = uliftHomNatTrans := rfl

/-- Inverse natural transformation of `Codiscrete.uliftHomNatIso`. -/
@[simp, grind =] lemma uliftHomNatIso_inv
    {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} :
    (uliftHomNatIso : F ≅ G).inv = uliftHomNatTrans := rfl

/-- Every hom-set between functors into `ULiftHom.{v} (Codiscrete Y)` has a unique element. -/
scoped instance instUniqueNatTransULiftHom
    (F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) : Unique (F ⟶ G) where
  default := uliftHomNatTrans
  uniq α := NatTrans.ext (funext fun X ↦ Subsingleton.elim (α.app X) _)

/-- The default natural transformation into `ULiftHom.{v} (Codiscrete Y)` is `uliftHomNatTrans`. -/
@[simp] lemma default_uliftHom_natTrans
    (F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) :
    (default : F ⟶ G) = uliftHomNatTrans := rfl

/-- Every iso-set between functors into `ULiftHom.{v} (Codiscrete Y)` has a unique element. -/
scoped instance instUniqueNatIsoULiftHom
    (F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) : Unique (F ≅ G) where
  default := uliftHomNatIso
  uniq e := Iso.ext (Subsingleton.elim e.hom default)

/-- The default natural isomorphism into `ULiftHom.{v} (Codiscrete Y)` is `uliftHomNatIso`. -/
@[simp] lemma default_uliftHom_natIso
    (F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) :
    (default : F ≅ G) = uliftHomNatIso := rfl

variable (C Y) in
/-- Every natural transformation between functors into `Codiscrete Y` is invertible. -/
scoped instance instIsGroupoidFunctor :
    IsGroupoid (C ⥤ _root_.CategoryTheory.Codiscrete Y) where
  all_isIso f :=
    ⟨⟨_root_.CategoryTheory.Codiscrete.natTrans, Subsingleton.elim (f ≫ _) _,
      Subsingleton.elim _ _⟩⟩

variable (C Y) in
/-- Every natural transformation into `ULiftHom.{v} (Codiscrete Y)` is invertible. -/
scoped instance instIsGroupoidFunctorULiftHom :
    IsGroupoid (C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) where
  all_isIso f := ⟨⟨uliftHomNatTrans, Subsingleton.elim (f ≫ _) _, Subsingleton.elim _ _⟩⟩

variable (C Y) in
/-- Exponential ideal equivalence `(C ⥤ Codiscrete Y) ≌ Codiscrete (C → Y)`. -/
@[expose] def functorCategoryEquivalence :
    (C ⥤ _root_.CategoryTheory.Codiscrete Y) ≌ _root_.CategoryTheory.Codiscrete (C → Y) where
  functor := _root_.CategoryTheory.Codiscrete.functor _root_.CategoryTheory.Codiscrete.invFunctor
  inverse :=
    { obj := fun f ↦ _root_.CategoryTheory.Codiscrete.functor f.as,
      map := fun _ ↦ _root_.CategoryTheory.Codiscrete.natTrans }
  unitIso :=
    NatIso.ofComponents (fun _ ↦ _root_.CategoryTheory.Codiscrete.natIso)
      (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun f ↦ Iso.refl f) (fun _ ↦ Subsingleton.elim _ _)

/-- Definitional formula for the forward functor of `Codiscrete.functorCategoryEquivalence`. -/
lemma functorCategoryEquivalence_def :
    (functorCategoryEquivalence C Y).functor =
      _root_.CategoryTheory.Codiscrete.functor _root_.CategoryTheory.Codiscrete.invFunctor := rfl

/-- Object action of the forward functor of `Codiscrete.functorCategoryEquivalence`. -/
@[simp, grind =] lemma functorCategoryEquivalence_functor_obj
    (F : C ⥤ _root_.CategoryTheory.Codiscrete Y) :
    (functorCategoryEquivalence C Y).functor.obj F =
      _root_.CategoryTheory.Codiscrete.mk (_root_.CategoryTheory.Codiscrete.invFunctor F) := rfl

/-- Morphism action of the forward functor of `Codiscrete.functorCategoryEquivalence`. -/
@[simp, grind =] lemma functorCategoryEquivalence_functor_map
    {F G : C ⥤ _root_.CategoryTheory.Codiscrete Y} (α : F ⟶ G) :
    (functorCategoryEquivalence C Y).functor.map α = () := rfl

/-- Object action of the inverse functor of `Codiscrete.functorCategoryEquivalence`. -/
@[simp, grind =] lemma functorCategoryEquivalence_inverse_obj
    (f : _root_.CategoryTheory.Codiscrete (C → Y)) :
    (functorCategoryEquivalence C Y).inverse.obj f =
      _root_.CategoryTheory.Codiscrete.functor f.as := rfl

/-- Morphism action of the inverse functor of `Codiscrete.functorCategoryEquivalence`. -/
@[simp, grind =]
lemma functorCategoryEquivalence_inverse_map
    {f g : _root_.CategoryTheory.Codiscrete (C → Y)} (u : f ⟶ g) :
    (functorCategoryEquivalence C Y).inverse.map u =
      _root_.CategoryTheory.Codiscrete.natTrans := rfl

end ExponentialIdeal

/-- Universe-polymorphic exponential ideal equivalence
`(C ⥤ ULiftHom.{v} (Codiscrete Y)) ≌ ULiftHom.{v'} (Codiscrete (C → Y))`. -/
@[expose] def uliftHomFunctorCategoryEquivalence.{v, v', v₁, u₁, u₂}
    (C : Type u₁) [Category.{v₁} C] (Y : Type u₂) :
    (C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) ≌
      ULiftHom.{v'} (_root_.CategoryTheory.Codiscrete (C → Y)) where
  functor := uliftHomFunctor.{v'} (functorToULiftHomEquiv.{v} C Y)
  inverse :=
    { obj := fun f ↦ uliftHomFunctor.{v} (ULiftHom.objDown f).as
      map := fun _ ↦ uliftHomNatTrans }
  unitIso := NatIso.ofComponents (fun _ ↦ uliftHomNatIso) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun f ↦ uliftHomIso _ f) (fun _ ↦ Subsingleton.elim _ _)

/-- Definitional formula for the forward functor of `uliftHomFunctorCategoryEquivalence`. -/
lemma uliftHomFunctorCategoryEquivalence_def.{v, v', v₁, u₁, u₂}
    (C : Type u₁) [Category.{v₁} C] (Y : Type u₂) :
    (uliftHomFunctorCategoryEquivalence.{v, v'} C Y).functor =
      uliftHomFunctor.{v'} (functorToULiftHomEquiv.{v} C Y) := rfl

/-- Object action of the forward functor of `uliftHomFunctorCategoryEquivalence`. -/
@[simp, grind =] lemma uliftHomFunctorCategoryEquivalence_functor_obj.{v, v', v₁, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}
    (F : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)) :
    (uliftHomFunctorCategoryEquivalence.{v, v'} C Y).functor.obj F =
      ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (functorToULiftHomEquiv.{v} C Y F)) := rfl

/-- Morphism action of the forward functor of `uliftHomFunctorCategoryEquivalence`. -/
@[simp, grind =] lemma uliftHomFunctorCategoryEquivalence_functor_map.{v, v', v₁, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}
    {F G : C ⥤ ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Y)} (α : F ⟶ G) :
    (uliftHomFunctorCategoryEquivalence.{v, v'} C Y).functor.map α = ⟨()⟩ := rfl

/-- Object action of the inverse functor of `uliftHomFunctorCategoryEquivalence`. -/
@[simp, grind =] lemma uliftHomFunctorCategoryEquivalence_inverse_obj.{v, v', v₁, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}
    (f : ULiftHom.{v'} (_root_.CategoryTheory.Codiscrete (C → Y))) :
    (uliftHomFunctorCategoryEquivalence.{v, v'} C Y).inverse.obj f =
      uliftHomFunctor.{v} (ULiftHom.objDown f).as := rfl

/-- Morphism action of the inverse functor of `uliftHomFunctorCategoryEquivalence`. -/
@[simp, grind =] lemma uliftHomFunctorCategoryEquivalence_inverse_map.{v, v', v₁, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂}
    {f g : ULiftHom.{v'} (_root_.CategoryTheory.Codiscrete (C → Y))} (u : f ⟶ g) :
    (uliftHomFunctorCategoryEquivalence.{v, v'} C Y).inverse.map u = uliftHomNatTrans := rfl

end Codiscrete

/-! ### 4. Connectedness of Codiscrete Categories and Discrete–Codiscrete Separation -/

section CodiscreteConnectedness

universe v u

namespace Codiscrete

/-- For every type `X`, `ConnectedComponents (Codiscrete X)` has at most one element. -/
scoped instance instSubsingletonConnectedComponents (X : Type u) :
    Subsingleton (_root_.CategoryTheory.ConnectedComponents
      (_root_.CategoryTheory.Codiscrete X)) where
  allEq z₁ z₂ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z₂
    exact Quotient.sound (Zigzag.of_hom (default : x ⟶ y))

/-- `ConnectedComponents (ULiftHom.{v} (Codiscrete X))` is a subsingleton for every `X`. -/
scoped instance instSubsingletonConnectedComponentsULiftHom (X : Type u) :
    Subsingleton (_root_.CategoryTheory.ConnectedComponents
      (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))) where
  allEq z₁ z₂ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z₂
    exact Quotient.sound (Zigzag.of_hom (default : x ⟶ y))

/-- Every codiscrete category `Codiscrete X` is preconnected. -/
scoped instance instIsPreconnected (X : Type u) :
    IsPreconnected (_root_.CategoryTheory.Codiscrete X) :=
  zigzag_isPreconnected fun x y ↦ Zigzag.of_hom (default : x ⟶ y)

/-- Every universe-lifted codiscrete category `ULiftHom.{v} (Codiscrete X)` is preconnected. -/
scoped instance instIsPreconnectedULiftHom (X : Type u) :
    IsPreconnected (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
  zigzag_isPreconnected fun x y ↦ Zigzag.of_hom (default : x ⟶ y)

/-- `Codiscrete X` is empty if and only if `X` is empty. -/
@[scoped simp, scoped grind =] theorem isEmpty_iff (X : Type u) :
    IsEmpty (_root_.CategoryTheory.Codiscrete X) ↔ IsEmpty X :=
  codiscreteEquiv.isEmpty_congr

/-- `ULiftHom.{v} (Codiscrete X)` is empty if and only if `X` is empty. -/
@[scoped simp] theorem isEmpty_uliftHom_iff (X : Type u) :
    IsEmpty (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) ↔ IsEmpty X :=
  (ULiftHom.objEquiv.symm.trans codiscreteEquiv).isEmpty_congr

/-- `ConnectedComponents (Codiscrete X)` is empty if and only if `X` is empty. -/
@[scoped grind =] theorem isEmpty_connectedComponents_iff (X : Type u) :
    IsEmpty (_root_.CategoryTheory.ConnectedComponents
      (_root_.CategoryTheory.Codiscrete X)) ↔ IsEmpty X :=
  (ConnectedComponents.isEmpty_iff (_root_.CategoryTheory.Codiscrete X)).trans (isEmpty_iff X)

/-- `ConnectedComponents (ULiftHom.{v} (Codiscrete X))` is empty if and only if `X` is empty. -/
theorem isEmpty_connectedComponents_uliftHom_iff (X : Type u) :
    IsEmpty (_root_.CategoryTheory.ConnectedComponents
      (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))) ↔ IsEmpty X :=
  (ConnectedComponents.isEmpty_iff (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))).trans
    (isEmpty_uliftHom_iff X)

/-- `Codiscrete X` is nonempty whenever `X` is nonempty. -/
scoped instance instNonempty {X : Type u} [Nonempty X] :
    Nonempty (_root_.CategoryTheory.Codiscrete X) :=
  Nonempty.map _root_.CategoryTheory.Codiscrete.mk inferInstance

/-- `ULiftHom.{v} (Codiscrete X)` is nonempty whenever `X` is nonempty. -/
scoped instance instNonemptyULiftHom {X : Type u} [Nonempty X] :
    Nonempty (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
  Nonempty.map
    (fun x ↦ (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk x) :
      ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)))
    inferInstance

/-- Whenever `X` is nonempty, `Codiscrete X` is a connected category. -/
scoped instance instIsConnected {X : Type u} [Nonempty X] :
    IsConnected (_root_.CategoryTheory.Codiscrete X) where

/-- Whenever `X` is nonempty, `ULiftHom.{v} (Codiscrete X)` is a connected category. -/
scoped instance instIsConnectedULiftHom {X : Type u} [Nonempty X] :
    IsConnected (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) where

/-- Canonical `Unique` structure on `ConnectedComponents (Codiscrete X)` when `[Inhabited X]`. -/
scoped instance instUniqueConnectedComponents {X : Type u} [Inhabited X] :
    Unique (_root_.CategoryTheory.ConnectedComponents (_root_.CategoryTheory.Codiscrete X)) :=
  uniqueOfSubsingleton
    (_root_.CategoryTheory.ConnectedComponents.mk (_root_.CategoryTheory.Codiscrete.mk default))

/-- Canonical `Unique` on `ConnectedComponents (ULiftHom.{v} (Codiscrete X))` (`[Inhabited X]`). -/
scoped instance instUniqueConnectedComponentsULiftHom {X : Type u} [Inhabited X] :
    Unique (_root_.CategoryTheory.ConnectedComponents
      (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))) :=
  uniqueOfSubsingleton
    (_root_.CategoryTheory.ConnectedComponents.mk
      (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk default) :
        ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)))

/-- Whenever `X` is nonempty, `ConnectedComponents (Codiscrete X)` has a unique element. -/
@[expose, instance_reducible] noncomputable def uniqueConnectedComponents (X : Type u)
    [Nonempty X] :
    Unique (_root_.CategoryTheory.ConnectedComponents (_root_.CategoryTheory.Codiscrete X)) :=
  uniqueOfSubsingleton
    (_root_.CategoryTheory.ConnectedComponents.mk
      (_root_.CategoryTheory.Codiscrete.mk (Classical.arbitrary X)))

/-- Definitional formula for `Codiscrete.uniqueConnectedComponents`. -/
lemma uniqueConnectedComponents_def (X : Type u) [Nonempty X] :
    uniqueConnectedComponents X =
      uniqueOfSubsingleton
        (_root_.CategoryTheory.ConnectedComponents.mk
          (_root_.CategoryTheory.Codiscrete.mk (Classical.arbitrary X))) := rfl

/-- Whenever `[Nonempty X]`, `ConnectedComponents (ULiftHom.{v} (Codiscrete X))` is `Unique`. -/
@[expose, instance_reducible]
noncomputable def uniqueConnectedComponentsULiftHom (X : Type u) [Nonempty X] :
    Unique (_root_.CategoryTheory.ConnectedComponents
      (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))) :=
  uniqueOfSubsingleton
    (_root_.CategoryTheory.ConnectedComponents.mk
      (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (Classical.arbitrary X)) :
        ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)))

/-- Definitional formula for `Codiscrete.uniqueConnectedComponentsULiftHom`. -/
lemma uniqueConnectedComponentsULiftHom_def (X : Type u) [Nonempty X] :
    uniqueConnectedComponentsULiftHom.{v} X =
      uniqueOfSubsingleton
        (_root_.CategoryTheory.ConnectedComponents.mk
          (ULiftHom.objUp (_root_.CategoryTheory.Codiscrete.mk (Classical.arbitrary X)) :
            ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))) := rfl

/-- Whenever `[Nontrivial X]`, `Discrete X` and `ULiftHom.{v} (Codiscrete X)` are not equivalent. -/
scoped instance isEmpty_discrete_equivalence_uliftHom (X : Type u) [Nontrivial X] :
    IsEmpty (_root_.CategoryTheory.Discrete X ≌
      ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
  ⟨fun e ↦ by
    have hbij :
        X ≃ _root_.CategoryTheory.ConnectedComponents
          (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)) :=
      (ConnectedComponents.discreteEquiv X).symm.trans (ConnectedComponents.equivOfEquivalence e)
    have :
        Nontrivial (_root_.CategoryTheory.ConnectedComponents
          (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X))) := hbij.symm.nontrivial
    exact false_of_nontrivial_of_subsingleton
      (_root_.CategoryTheory.ConnectedComponents
        (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete X)))⟩

/-- Whenever `[Nontrivial X]`, `Discrete X` and `Codiscrete X` are not equivalent. -/
scoped instance isEmpty_discrete_equivalence (X : Type u) [Nontrivial X] :
    IsEmpty (_root_.CategoryTheory.Discrete X ≌ _root_.CategoryTheory.Codiscrete X) :=
  ⟨fun e ↦ (isEmpty_discrete_equivalence_uliftHom.{0, u} X).false (e.trans ULiftHom.equiv)⟩

/-- Positive `[Nontrivial]` witness: `ULiftHom.{v} (Codiscrete Bool)` is a connected category. -/
theorem isConnected_uliftHom_bool :
    IsConnected (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Bool)) := inferInstance

end Codiscrete

namespace Cat

/-- For `[Nontrivial X]`, `typeToCat.obj X` and `Cat.codiscrete.obj X` are non-isomorphic. -/
instance isEmpty_typeToCat_iso_codiscrete (X : Type u) [Nontrivial X] :
    IsEmpty (typeToCat.{u}.obj X ≅ codiscrete.{u, u}.obj X) :=
  ⟨fun γ ↦
    (Codiscrete.isEmpty_discrete_equivalence_uliftHom.{u, u} X).false
      (_root_.CategoryTheory.Cat.equivOfIso γ)⟩

/-- Positive `[Nontrivial]` witness: `Cat.of (ULiftHom.{v} (Codiscrete Bool))` is in `essImage`. -/
theorem codiscrete_essImage_codiscrete_bool :
    (codiscrete.{v, 0}).essImage
      (_root_.CategoryTheory.Cat.of (ULiftHom.{v} (_root_.CategoryTheory.Codiscrete Bool))) :=
  (codiscrete.{v, 0}).obj_mem_essImage Bool

/-- Negative `[Nontrivial]` witness: `typeToCat.obj Bool` is not in `(Cat.codiscrete).essImage`. -/
theorem not_codiscrete_essImage_discrete_bool :
    ¬ (codiscrete.{0, 0}).essImage (typeToCat.{0}.obj Bool) := by
  rw [typeToCat_obj, codiscrete_essImage_iff_unique_hom]
  intro h
  obtain ⟨u⟩ := h (_root_.CategoryTheory.Discrete.mk true) (_root_.CategoryTheory.Discrete.mk false)
  exact absurd (_root_.CategoryTheory.Discrete.eq_of_hom u.default) (by decide)

/-- Concrete `[Nontrivial]` separation of `typeToCat.obj Bool` and `Cat.codiscrete.obj Bool`. -/
theorem isEmpty_discrete_bool_iso_codiscrete_bool :
    IsEmpty (typeToCat.{0}.obj Bool ≅ codiscrete.{0, 0}.obj Bool) := inferInstance

end Cat

end CodiscreteConnectedness

end PaperLib.CategoryTheory
