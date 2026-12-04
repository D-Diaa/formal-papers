module

public import PaperLib.Topology.ApproachSpace.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

/-!
# The Category of Approach Spaces

This module defines the bundled category `CategoryTheory.AppCat` of Lowen's approach spaces
(`ApproachSpace`) and contractions (`ApproachSpace.Contraction`), establishes its `Category` and
`ConcreteCategory` instances over `Type u`, provides `TopCat`-style morphism and forgetful-functor
API, and exhibits the Euclidean real line `CategoryTheory.AppCat.real` (`AppCat.of ℝ`) together with
its unit translation morphism.

## Main declarations

- `CategoryTheory.AppCat`, `CategoryTheory.AppCat.of`, `CategoryTheory.AppCat.coe_of`,
  `CategoryTheory.AppCat.of_carrier`: bundled approach spaces and coercion to carrier types.
- `CategoryTheory.AppCat.Hom`, `CategoryTheory.AppCat.category`,
  `CategoryTheory.AppCat.concreteCategory`, `CategoryTheory.AppCat.Hom.hom`,
  `CategoryTheory.AppCat.ofHom`, `CategoryTheory.AppCat.hom_ext`, `CategoryTheory.AppCat.ext`:
  morphisms in `CategoryTheory.AppCat` and concrete category structure.
- `CategoryTheory.AppCat.coe_id`, `CategoryTheory.AppCat.coe_comp`,
  `CategoryTheory.AppCat.forget_obj`, `CategoryTheory.AppCat.forget_map`: identity, composition,
  and forgetful-functor evaluation lemmas.
- `CategoryTheory.AppCat.real`, `CategoryTheory.AppCat.realAddOne`,
  `CategoryTheory.AppCat.forget_map_realAddOne`: Euclidean real-line object and unit-translation
  morphism in `CategoryTheory.AppCat`.
-/

@[expose] public section

open ApproachSpace

namespace CategoryTheory

universe u

/-- The category of approach spaces (`ApproachSpace`) and contraction maps
(`ApproachSpace.Contraction`). -/
structure AppCat where
  /-- Construct an object of `CategoryTheory.AppCat` from a type equipped with an
  `ApproachSpace` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The approach space structure on the carrier. -/
  [str : ApproachSpace carrier]

attribute [instance] AppCat.str

initialize_simps_projections AppCat (-str)

namespace AppCat

/-- Coercion of a bundled approach space in `CategoryTheory.AppCat` to its underlying carrier
type. -/
instance : CoeSort AppCat.{u} (Type u) :=
  ⟨AppCat.carrier⟩

attribute [coe] AppCat.carrier

/-- Coercing `CategoryTheory.AppCat.of X` to `Type u` yields `X`. -/
lemma coe_of (X : Type u) [ApproachSpace X] : (of X : Type u) = X :=
  rfl

/-- Re-bundling the carrier type of `X : AppCat` recovers `X`. -/
lemma of_carrier (X : AppCat.{u}) : of X = X :=
  rfl

/-- The type of morphisms in `CategoryTheory.AppCat`. -/
@[ext]
structure Hom (X Y : AppCat.{u}) where
  _mkInternal ::
  /-- The underlying `ApproachSpace.Contraction`. -/
  hom' : Contraction X Y

/-- Category structure on `CategoryTheory.AppCat` with bundled contractions as morphisms. -/
instance category : Category.{u} AppCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨Contraction.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `CategoryTheory.AppCat` over `Type u` via
`ApproachSpace.Contraction`. -/
instance concreteCategory : ConcreteCategory.{u} AppCat (fun X Y ↦ Contraction X Y) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Turn a morphism in `CategoryTheory.AppCat` back into an `ApproachSpace.Contraction`. -/
abbrev Hom.hom {X Y : AppCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := AppCat) f

/-- Typecheck an `ApproachSpace.Contraction` as a morphism in `CategoryTheory.AppCat`. -/
abbrev ofHom {X Y : Type u} [ApproachSpace X] [ApproachSpace Y] (f : Contraction X Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := AppCat) f

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
def Hom.Simps.hom (X Y : AppCat.{u}) (f : Hom X Y) :=
  f.hom

initialize_simps_projections Hom (hom' → hom)

/-- The underlying `ApproachSpace.Contraction` of the identity morphism in
`CategoryTheory.AppCat`. -/
@[simp]
lemma hom_id {X : AppCat.{u}} : (𝟙 X : X ⟶ X).hom = Contraction.id X :=
  rfl

/-- Pointwise evaluation of the identity morphism in `CategoryTheory.AppCat`. -/
@[simp]
theorem id_app (X : AppCat.{u}) (x : ↑X) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- Coercion of the identity morphism in `CategoryTheory.AppCat` to a function. -/
@[simp]
theorem coe_id (X : AppCat.{u}) : (𝟙 X : X → X) = id :=
  rfl

/-- The underlying `ApproachSpace.Contraction` of a composition in `CategoryTheory.AppCat`. -/
@[simp]
lemma hom_comp {X Y Z : AppCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Pointwise evaluation of a composition in `CategoryTheory.AppCat`. -/
@[simp]
theorem comp_app {X Y Z : AppCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g : X → Z) x = g (f x) :=
  rfl

/-- Coercion of a composition in `CategoryTheory.AppCat` to a function. -/
@[simp]
theorem coe_comp {X Y Z : AppCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f :=
  rfl

/-- Two morphisms in `CategoryTheory.AppCat` are equal if their underlying
`ApproachSpace.Contraction`s are equal. -/
@[ext]
lemma hom_ext {X Y : AppCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- Two morphisms in `CategoryTheory.AppCat` are equal if they agree pointwise on the underlying
carrier. -/
@[ext]
lemma ext {X Y : AppCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Extracting the underlying contraction of `CategoryTheory.AppCat.ofHom f` returns `f`. -/
@[simp]
lemma hom_ofHom {X Y : Type u} [ApproachSpace X] [ApproachSpace Y] (f : Contraction X Y) :
    (ofHom f).hom = f :=
  rfl

/-- Re-bundling `CategoryTheory.AppCat.Hom.hom f` via `CategoryTheory.AppCat.ofHom` recovers
`f`. -/
@[simp]
lemma ofHom_hom {X Y : AppCat.{u}} (f : X ⟶ Y) :
    ofHom (Hom.hom f) = f :=
  rfl

/-- Bundling `ApproachSpace.Contraction.id` via `CategoryTheory.AppCat.ofHom` gives the identity
morphism in `CategoryTheory.AppCat`. -/
@[simp]
lemma ofHom_id {X : Type u} [ApproachSpace X] :
    ofHom (Contraction.id X) = 𝟙 (of X) :=
  rfl

/-- Bundling a composition of contractions via `CategoryTheory.AppCat.ofHom` gives categorical
composition in `CategoryTheory.AppCat`. -/
@[simp]
lemma ofHom_comp {X Y Z : Type u} [ApproachSpace X] [ApproachSpace Y] [ApproachSpace Z]
    (f : Contraction X Y) (g : Contraction Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Pointwise evaluation of `CategoryTheory.AppCat.ofHom f`. -/
lemma ofHom_apply {X Y : Type u} [ApproachSpace X] [ApproachSpace Y]
    (f : Contraction X Y) (x : X) :
    (ofHom f) x = f x :=
  rfl

/-- Morphisms in `CategoryTheory.AppCat` are equivalent to bundled contractions
`ApproachSpace.Contraction`. -/
def Hom.equivContraction (X Y : AppCat.{u}) : (X ⟶ Y) ≃ Contraction X Y where
  toFun f := f.hom
  invFun f := ofHom f

/-- Applying `CategoryTheory.AppCat.Hom.equivContraction` returns
`CategoryTheory.AppCat.Hom.hom`. -/
@[simp]
lemma Hom.equivContraction_apply {X Y : AppCat.{u}} (f : X ⟶ Y) :
    Hom.equivContraction X Y f = f.hom :=
  rfl

/-- Applying the inverse of `CategoryTheory.AppCat.Hom.equivContraction` returns
`CategoryTheory.AppCat.ofHom`. -/
@[simp]
lemma Hom.equivContraction_symm_apply {X Y : AppCat.{u}} (f : Contraction X Y) :
    (Hom.equivContraction X Y).symm f = ofHom f :=
  rfl

/-- Object action of the forgetful functor `CategoryTheory.forget` on `CategoryTheory.AppCat`. -/
lemma forget_obj (X : AppCat.{u}) : (forget AppCat.{u}).obj X = X :=
  rfl

/-- Morphism action of the forgetful functor `CategoryTheory.forget` on
`CategoryTheory.AppCat`. -/
lemma forget_map {X Y : AppCat.{u}} (f : X ⟶ Y) :
    (forget AppCat.{u}).map f = ↾(f : X → Y) :=
  rfl

/-- The Euclidean real line $\mathbb{R}$ as an object of `CategoryTheory.AppCat`, equipped with
`ApproachSpace.ofPseudoEMetricSpace`. -/
noncomputable def real : AppCat.{0} :=
  let _ : ApproachSpace ℝ := ofPseudoEMetricSpace ℝ
  AppCat.of ℝ

/-- The underlying carrier type of `CategoryTheory.AppCat.real` is $\mathbb{R}$. -/
lemma real_carrier : (real : Type) = ℝ :=
  rfl

/-- Translation $x \mapsto x + 1$ as a morphism `CategoryTheory.AppCat.real` $\to$
`CategoryTheory.AppCat.real`. -/
noncomputable def realAddOne : real ⟶ real :=
  let _ : ApproachSpace ℝ := ofPseudoEMetricSpace ℝ
  ofHom ⟨fun x : ℝ ↦ x + 1, isContraction_add_one_real⟩

/-- Pointwise evaluation of `CategoryTheory.AppCat.realAddOne`. -/
@[simp]
theorem realAddOne_apply (x : ℝ) : realAddOne x = x + 1 :=
  rfl

/-- Image of `CategoryTheory.AppCat.realAddOne` under the forgetful functor to `Type`. -/
theorem forget_map_realAddOne :
    (forget AppCat.{0}).map realAddOne = ↾(fun x : ℝ ↦ x + 1) :=
  rfl

end AppCat

end CategoryTheory
