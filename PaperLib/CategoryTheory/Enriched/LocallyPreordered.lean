module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.Order.Category.Preord

/-!
# Locally Preordered Categories, Strict 2-Categories, and Smash Composition

A *locally preordered category* (`CategoryTheory.LocallyPreordered`) is a category `C` equipped with
a `Preorder` on every hom-type `P ⟶ Q` such that morphism composition is monotone on both the left
and the right. Locally preordered categories sit at the intersection of `Preord`-enriched category
theory and thin strict `2`-category theory.

This module develops:
1. **Locally preordered categories and monotone composition maps**
   (`CategoryTheory.LocallyPreordered`, `CategoryTheory.LocallyPreordered.comp_mono`,
   `CategoryTheory.LocallyPreordered.precompOrderHom`,
   `CategoryTheory.LocallyPreordered.postcompOrderHom`,
   `CategoryTheory.LocallyPreordered.compOrderHom`): two-sided monotonicity of composition and
   bundled `OrderHom`s for precomposition, postcomposition, and joint composition.
2. **Enriched covariant hom-functors into `Preord`**
   (`CategoryTheory.LocallyPreordered.preordCoyonedaObj`,
   `CategoryTheory.LocallyPreordered.faithful_preordCoyonedaObj_of_isSeparator`): the functor
   `C ⥤ Preord.{v}` sending `x ↦ Preord.of (s ⟶ x)` and postcomposing morphisms, together with
   faithfulness whenever `s` is a separator in `C`.
3. **Induced strict `2`-category structure** (`CategoryTheory.LocallyPreorderedBicat`,
   `CategoryTheory.instBicategoryLocallyPreorderedBicat`,
   `CategoryTheory.instStrictBicategoryLocallyPreorderedBicat`): type synonym equipping any locally
   preordered category `C` with `Category`, `Bicategory`, and `Bicategory.Strict` instances whose
   `2`-morphisms `f ⟶ g` come from `Preorder.smallCategory (a ⟶ b)`.
4. **Initial-adjoined preorder categories and order factorization**
   (`CategoryTheory.WithInitial.identHom`, `CategoryTheory.WithInitial.identHom_comp`,
   `CategoryTheory.WithInitial.identHom_comp_homOfLE`,
   `CategoryTheory.WithInitial.nonempty_hom_of_iff`,
   `CategoryTheory.WithInitial.exists_identHom_comp_eq_iff`): unique identifying morphisms
   `WithInitial.star ⟶ WithInitial.of x` and equivalence between `x ≤ y` and factorization of
   identifying morphisms in `WithInitial X`.
5. **Pointed smash-composition bifunctor on initial-adjoined hom-categories**
   (`CategoryTheory.LocallyPreordered.withInitialComp`,
   `CategoryTheory.LocallyPreordered.withInitialComp_assoc_obj`,
   `CategoryTheory.LocallyPreordered.withInitialComp_assoc_map`,
   `CategoryTheory.LocallyPreordered.withInitialComp_assoc`): the bifunctor
   `WithInitial (a ⟶ b) × WithInitial (b ⟶ c) ⥤ WithInitial (a ⟶ c)` treating `WithInitial.star` as
   an absorbing initial basepoint and satisfying strict associativity on objects and morphisms.
6. **Pointwise locally preordered structure on `Preord` and strict inequality benchmark**
   (`Preord.instPreorderHom`, `Preord.instLocallyPreordered`,
   `CategoryTheory.LocallyPreordered.preord_nat_strict_comp_mono`): pointwise order on monotone
   maps in `Preord.{u}` (scoped in `Preord`) and concrete composable morphisms on `Preord.of ℕ`
   witnessing `f₁ < f₂` and `f₁ ≫ g < f₂ ≫ g`.

## Main declarations

- `CategoryTheory.LocallyPreordered`, `CategoryTheory.LocallyPreordered.comp_mono`,
  `CategoryTheory.LocallyPreordered.precompOrderHom`,
  `CategoryTheory.LocallyPreordered.postcompOrderHom`,
  `CategoryTheory.LocallyPreordered.compOrderHom`
- `CategoryTheory.LocallyPreordered.preordCoyonedaObj`,
  `CategoryTheory.LocallyPreordered.faithful_preordCoyonedaObj_of_isSeparator`
- `CategoryTheory.LocallyPreorderedBicat`,
  `CategoryTheory.instCategoryLocallyPreorderedBicat`,
  `CategoryTheory.instLocallyPreorderedLocallyPreorderedBicat`,
  `CategoryTheory.instBicategoryLocallyPreorderedBicat`,
  `CategoryTheory.instStrictBicategoryLocallyPreorderedBicat`
- `CategoryTheory.WithInitial.identHom`, `CategoryTheory.WithInitial.identHom_comp`,
  `CategoryTheory.WithInitial.identHom_comp_homOfLE`,
  `CategoryTheory.WithInitial.nonempty_hom_of_iff`,
  `CategoryTheory.WithInitial.exists_identHom_comp_eq_iff`
- `CategoryTheory.LocallyPreordered.withInitialComp`,
  `CategoryTheory.LocallyPreordered.withInitialComp_assoc_obj`,
  `CategoryTheory.LocallyPreordered.withInitialComp_assoc_map`,
  `CategoryTheory.LocallyPreordered.withInitialComp_assoc`
- `Preord.instPreorderHom`, `Preord.instLocallyPreordered`,
  `CategoryTheory.LocallyPreordered.preord_nat_strict_comp_mono`
-/

@[expose] public section

universe v u

namespace CategoryTheory

/-! ### 1. Locally Preordered Categories and Monotone Composition Maps -/

/-- A *locally preordered category* is a category `C` equipped with a `Preorder` on each hom-type
`P ⟶ Q` such that morphism composition `f ≫ g` is monotone in both the left and right arguments. -/
class LocallyPreordered (C : Type u) [Category.{v} C] where
  /-- The preorder on each hom-type `P ⟶ Q`. -/
  homPreorder : ∀ P Q : C, Preorder (P ⟶ Q) := by infer_instance
  /-- Postcomposition with any morphism `g : Q ⟶ R` preserves inequality on `P ⟶ Q`. -/
  comp_mono_left : ∀ {P Q R : C} {f₁ f₂ : P ⟶ Q}, f₁ ≤ f₂ → ∀ (g : Q ⟶ R), f₁ ≫ g ≤ f₂ ≫ g
  /-- Precomposition with any morphism `f : P ⟶ Q` preserves inequality on `Q ⟶ R`. -/
  comp_mono_right : ∀ {P Q R : C} (f : P ⟶ Q) {g₁ g₂ : Q ⟶ R}, g₁ ≤ g₂ → f ≫ g₁ ≤ f ≫ g₂

attribute [instance_reducible, instance] LocallyPreordered.homPreorder

namespace LocallyPreordered

section MonotoneComposition

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Joint monotonicity of composition in a locally preordered category: `f₁ ≤ f₂` and `g₁ ≤ g₂`
imply `f₁ ≫ g₁ ≤ f₂ ≫ g₂`. -/
theorem comp_mono {P Q R : C} {f₁ f₂ : P ⟶ Q} {g₁ g₂ : Q ⟶ R}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  (comp_mono_left hf g₁).trans (comp_mono_right f₂ hg)

/-- Bundled monotone map `(b ⟶ c) →o (a ⟶ c)` given by precomposing with `f : a ⟶ b`. -/
def precompOrderHom {a b : C} (f : a ⟶ b) (c : C) : (b ⟶ c) →o (a ⟶ c) where
  toFun g := f ≫ g
  monotone' _ _ hg := comp_mono_right f hg

/-- Definitional formula for `LocallyPreordered.precompOrderHom`. -/
theorem precompOrderHom_def {a b : C} (f : a ⟶ b) (c : C) :
    precompOrderHom f c = ⟨fun g ↦ f ≫ g, fun _ _ hg ↦ comp_mono_right f hg⟩ := rfl

@[simp, grind =]
theorem precompOrderHom_apply {a b : C} (f : a ⟶ b) (c : C) (g : b ⟶ c) :
    precompOrderHom f c g = f ≫ g := rfl

/-- Precomposing with `𝟙 a` yields the identity `OrderHom` on `a ⟶ c`. -/
@[simp, grind =]
theorem precompOrderHom_id (a c : C) :
    precompOrderHom (𝟙 a) c = OrderHom.id := by
  ext g
  simp

/-- Contravariant functoriality of `LocallyPreordered.precompOrderHom` with respect to composition
in the first variable. -/
@[simp, grind =]
theorem precompOrderHom_comp {a b b' : C} (f : a ⟶ b) (f' : b ⟶ b') (c : C) :
    precompOrderHom (f ≫ f') c = (precompOrderHom f c).comp (precompOrderHom f' c) := by
  ext g
  simp

/-- Bundled monotone map `(a ⟶ b) →o (a ⟶ c)` given by postcomposing with `g : b ⟶ c`. -/
def postcompOrderHom (a : C) {b c : C} (g : b ⟶ c) : (a ⟶ b) →o (a ⟶ c) where
  toFun f := f ≫ g
  monotone' _ _ hf := comp_mono_left hf g

/-- Definitional formula for `LocallyPreordered.postcompOrderHom`. -/
theorem postcompOrderHom_def (a : C) {b c : C} (g : b ⟶ c) :
    postcompOrderHom a g = ⟨fun f ↦ f ≫ g, fun _ _ hf ↦ comp_mono_left hf g⟩ := rfl

@[simp, grind =]
theorem postcompOrderHom_apply (a : C) {b c : C} (g : b ⟶ c) (f : a ⟶ b) :
    postcompOrderHom a g f = f ≫ g := rfl

/-- Postcomposing with `𝟙 b` yields the identity `OrderHom` on `a ⟶ b`. -/
@[simp, grind =]
theorem postcompOrderHom_id (a b : C) :
    postcompOrderHom a (𝟙 b) = OrderHom.id := by
  ext f
  simp

/-- Covariant functoriality of `LocallyPreordered.postcompOrderHom` with respect to composition in
the second variable. -/
@[simp, grind =]
theorem postcompOrderHom_comp (a : C) {b c d : C} (g : b ⟶ c) (h : c ⟶ d) :
    postcompOrderHom a (g ≫ h) = (postcompOrderHom a h).comp (postcompOrderHom a g) := by
  ext f
  simp

/-- Bundled monotone composition map `(a ⟶ b) × (b ⟶ c) →o (a ⟶ c)` sending `(f, g) ↦ f ≫ g`. -/
def compOrderHom (a b c : C) : (a ⟶ b) × (b ⟶ c) →o (a ⟶ c) where
  toFun p := p.1 ≫ p.2
  monotone' _ _ h := comp_mono h.1 h.2

/-- Definitional formula for `LocallyPreordered.compOrderHom`. -/
theorem compOrderHom_def (a b c : C) :
    compOrderHom a b c = ⟨fun p ↦ p.1 ≫ p.2, fun _ _ h ↦ comp_mono h.1 h.2⟩ := rfl

@[simp, grind =]
theorem compOrderHom_apply (a b c : C) (p : (a ⟶ b) × (b ⟶ c)) :
    compOrderHom a b c p = p.1 ≫ p.2 := rfl

/-! ### 2. Enriched Covariant Hom-Functors into `Preord` -/

/-- Enriched covariant hom-functor `C ⥤ Preord.{v}` represented by `s : C`, mapping an object `x`
to `Preord.of (s ⟶ x)` and a morphism `m : x ⟶ y` to `postcompOrderHom s m`. -/
def preordCoyonedaObj (s : C) : C ⥤ Preord.{v} where
  obj x := Preord.of (s ⟶ x)
  map m := Preord.ofHom (postcompOrderHom s m)
  map_id _ := by
    ext f
    simp
  map_comp _ _ := by
    ext f
    simp

/-- Definitional formula for `LocallyPreordered.preordCoyonedaObj`. -/
theorem preordCoyonedaObj_def (s : C) :
    preordCoyonedaObj s =
      { obj := fun x ↦ Preord.of (s ⟶ x)
        map := fun m ↦ Preord.ofHom (postcompOrderHom s m)
        map_id := fun _ ↦ by ext f; simp
        map_comp := fun _ _ ↦ by ext f; simp } := rfl

@[simp, grind =]
theorem preordCoyonedaObj_obj (s x : C) :
    (preordCoyonedaObj s).obj x = Preord.of (s ⟶ x) := rfl

@[simp, grind =]
theorem preordCoyonedaObj_map (s : C) {x y : C} (m : x ⟶ y) :
    (preordCoyonedaObj s).map m = Preord.ofHom (postcompOrderHom s m) := rfl

/-- If `s : C` is a separator (`IsSeparator s`), then the enriched covariant hom-functor
`LocallyPreordered.preordCoyonedaObj s : C ⥤ Preord.{v}` is faithful. -/
theorem faithful_preordCoyonedaObj_of_isSeparator {s : C} (hs : IsSeparator s) :
    (preordCoyonedaObj s).Faithful where
  map_injective {_ _} {f g} hfg :=
    hs.def f g fun h ↦ congrArg (fun φ ↦ φ.hom h) hfg

end MonotoneComposition

end LocallyPreordered

/-! ### 3. Induced Strict 2-Category of a Locally Preordered Category -/

/-- Type synonym equipping a locally preordered category `C` with its induced strict `2`-category
(`Bicategory` + `Bicategory.Strict`) structure, whose `1`-morphisms `a ⟶ b` are morphisms of `C` and
whose `2`-morphisms `f ⟶ g` witness `f ≤ g` via `Preorder.smallCategory (a ⟶ b)`. -/
def LocallyPreorderedBicat (C : Type u) : Type u := C

namespace LocallyPreorderedBicat

/-- View an object of `C` as an object of `LocallyPreorderedBicat C`. -/
def of {C : Type u} (x : C) : LocallyPreorderedBicat C := x

/-- View an object of `LocallyPreorderedBicat C` as an object of `C`. -/
def as {C : Type u} (x : LocallyPreorderedBicat C) : C := x

/-- Canonical bijection between `C` and `LocallyPreorderedBicat C`. -/
def equiv (C : Type u) : C ≃ LocallyPreorderedBicat C where
  toFun := of
  invFun := as
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `LocallyPreorderedBicat.equiv`. -/
theorem equiv_def (C : Type u) :
    equiv C = ⟨of, as, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply {C : Type u} (x : C) : equiv C x = of x := rfl

@[simp, grind =]
theorem equiv_symm_apply {C : Type u} (x : LocallyPreorderedBicat C) :
    (equiv C).symm x = x.as := rfl

@[simp, grind =]
theorem as_of {C : Type u} (x : C) : (of x).as = x := rfl

@[simp, grind =]
theorem of_as {C : Type u} (x : LocallyPreorderedBicat C) : of x.as = x := rfl

/-- `LocallyPreorderedBicat C` inherits `Inhabited` from `C`. -/
instance instInhabited (C : Type u) [Inhabited C] : Inhabited (LocallyPreorderedBicat C) :=
  ⟨of default⟩

end LocallyPreorderedBicat

/-- Category structure on `LocallyPreorderedBicat C` inherited directly from `C`. -/
instance instCategoryLocallyPreorderedBicat (C : Type u) [Category.{v} C] :
    Category.{v} (LocallyPreorderedBicat C) :=
  inferInstanceAs (Category.{v} C)

/-- Locally preordered structure on `LocallyPreorderedBicat C` inherited from `C`. -/
instance instLocallyPreorderedLocallyPreorderedBicat (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : LocallyPreordered (LocallyPreorderedBicat C) :=
  inferInstanceAs (LocallyPreordered C)

/-- Induced `Bicategory` structure on `LocallyPreorderedBicat C`: `1`-morphisms are `a ⟶ b`,
`2`-morphisms `f ⟶ g` come from `Preorder.smallCategory (a ⟶ b)` (`ULift (PLift (f ≤ g))`), left and
right whiskerings are given by right and left monotonicity of composition, and unitors and
associators are induced by `eqToIso`. -/
instance instBicategoryLocallyPreorderedBicat (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : Bicategory.{v, v} (LocallyPreorderedBicat C) where
  toCategoryStruct := (instCategoryLocallyPreorderedBicat C).toCategoryStruct
  homCategory a b := Preorder.smallCategory (a ⟶ b)
  whiskerLeft {_ _ _} f {_ _} η :=
    homOfLE (LocallyPreordered.comp_mono_right (C := LocallyPreorderedBicat C) f (leOfHom η))
  whiskerRight {_ _ _} {_ _} η h :=
    homOfLE (LocallyPreordered.comp_mono_left (C := LocallyPreorderedBicat C) (leOfHom η) h)
  associator f g h := eqToIso (Category.assoc (obj := LocallyPreorderedBicat C) f g h)
  leftUnitor f := eqToIso (Category.id_comp (obj := LocallyPreorderedBicat C) f)
  rightUnitor f := eqToIso (Category.comp_id (obj := LocallyPreorderedBicat C) f)
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- The induced bicategory `LocallyPreorderedBicat C` of a locally preordered category `C` is a
strict `2`-category (`Bicategory.Strict`). -/
instance instStrictBicategoryLocallyPreorderedBicat (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : Bicategory.Strict (LocallyPreorderedBicat C) where
  id_comp f := Category.id_comp (obj := LocallyPreorderedBicat C) f
  comp_id f := Category.comp_id (obj := LocallyPreorderedBicat C) f
  assoc f g h := Category.assoc (obj := LocallyPreorderedBicat C) f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

namespace LocallyPreorderedBicat

section TwoCells

open Bicategory

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Existence of a `2`-morphism `f ⟶ g` in `LocallyPreorderedBicat C` is equivalent to `f ≤ g`. -/
@[simp, grind =]
theorem nonempty_twoHom_iff {a b : LocallyPreorderedBicat C} {f g : a ⟶ b} :
    Nonempty (f ⟶ g) ↔ f ≤ g :=
  ⟨fun ⟨η⟩ ↦ leOfHom η, fun h ↦ ⟨homOfLE h⟩⟩

/-- Formula for left whiskering in `LocallyPreorderedBicat C`. -/
theorem whiskerLeft_eq {a b c : LocallyPreorderedBicat C} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) :
    f ◁ η = homOfLE (LocallyPreordered.comp_mono_right (C := LocallyPreorderedBicat C) f
      (leOfHom η)) := rfl

/-- Formula for right whiskering in `LocallyPreorderedBicat C`. -/
theorem whiskerRight_eq {a b c : LocallyPreorderedBicat C} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) :
    η ▷ h = homOfLE (LocallyPreordered.comp_mono_left (C := LocallyPreorderedBicat C) (leOfHom η)
      h) := rfl

/-- Formula for the associator in `LocallyPreorderedBicat C`. -/
theorem associator_eq {a b c d : LocallyPreorderedBicat C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ f g h = eqToIso (Category.assoc (obj := LocallyPreorderedBicat C) f g h) := rfl

/-- Formula for the left unitor in `LocallyPreorderedBicat C`. -/
theorem leftUnitor_eq {a b : LocallyPreorderedBicat C} (f : a ⟶ b) :
    λ_ f = eqToIso (Category.id_comp (obj := LocallyPreorderedBicat C) f) := rfl

/-- Formula for the right unitor in `LocallyPreorderedBicat C`. -/
theorem rightUnitor_eq {a b : LocallyPreorderedBicat C} (f : a ⟶ b) :
    ρ_ f = eqToIso (Category.comp_id (obj := LocallyPreorderedBicat C) f) := rfl

end TwoCells

end LocallyPreorderedBicat

/-! ### 4. Initial-Adjoined Preorder Categories and Order Factorization -/

namespace WithInitial

section GeneralCategory

variable {X : Type u} [Category.{v} X]

/-- The unique identifying morphism from the adjoined initial object `WithInitial.star` to
`WithInitial.of x`. -/
def identHom (x : X) : (WithInitial.star : WithInitial X) ⟶ WithInitial.of x :=
  PUnit.unit

/-- Definitional formula for `WithInitial.identHom`. -/
theorem identHom_def (x : X) :
    identHom x = (PUnit.unit : (WithInitial.star : WithInitial X) ⟶ WithInitial.of x) := rfl

/-- Evaluation of `WithInitial.incl` on objects gives `WithInitial.of`. -/
@[scoped simp, scoped grind =]
theorem incl_obj (x : X) : (incl : X ⥤ WithInitial X).obj x = of x := rfl

/-- Postcomposing `WithInitial.identHom x` with any `t : WithInitial.of x ⟶ WithInitial.of y`
yields `WithInitial.identHom y`. -/
@[simp, grind =]
theorem identHom_comp {x y : X} (t : WithInitial.of x ⟶ WithInitial.of y) :
    identHom x ≫ t = identHom y :=
  rfl

/-- If `X` is a thin category (`Quiver.IsThin X`), then every hom-type in `WithInitial X` is a
`Subsingleton`. -/
scoped instance instSubsingletonHomOfIsThin [Quiver.IsThin X] (U V : WithInitial X) :
    Subsingleton (U ⟶ V) :=
  match U, V with
  | .of x, .of y => inferInstanceAs (Subsingleton (x ⟶ y))
  | .of _, .star => inferInstanceAs (Subsingleton PEmpty)
  | .star, .of _ => inferInstanceAs (Subsingleton PUnit)
  | .star, .star => inferInstanceAs (Subsingleton PUnit)

end GeneralCategory

section PreorderCategory

variable {X : Type u} [Preorder X]

/-- In the initial-adjoined preorder category `WithInitial X`, postcomposing
`WithInitial.identHom x` with the included inequality morphism `WithInitial.incl.map (homOfLE h)`
yields `WithInitial.identHom y`. -/
theorem identHom_comp_homOfLE {x y : X} (h : x ≤ y) :
    identHom x ≫ WithInitial.incl.map (homOfLE h) = identHom y :=
  identHom_comp (WithInitial.incl.map (homOfLE h))

/-- In `WithInitial X` for a preordered type `X`, the hom-type `WithInitial.of x ⟶ WithInitial.of y`
is nonempty if and only if `x ≤ y`. -/
theorem nonempty_hom_of_iff {x y : X} :
    Nonempty (WithInitial.of x ⟶ WithInitial.of y) ↔ x ≤ y :=
  ⟨fun ⟨t⟩ ↦ leOfHom (WithInitial.down t), fun h ↦ ⟨WithInitial.incl.map (homOfLE h)⟩⟩

/-- Order-factorization in `WithInitial X`: for a preordered type `X`, an inequality `x ≤ y` holds
if and only if there exists a morphism `t : WithInitial.of x ⟶ WithInitial.of y` factoring the
identifying morphisms via `WithInitial.identHom x ≫ t = WithInitial.identHom y`. -/
theorem exists_identHom_comp_eq_iff {x y : X} :
    (∃ t : WithInitial.of x ⟶ WithInitial.of y, identHom x ≫ t = identHom y) ↔ x ≤ y :=
  ⟨fun ⟨t, _⟩ ↦ leOfHom (WithInitial.down t),
   fun h ↦ ⟨WithInitial.incl.map (homOfLE h), identHom_comp _⟩⟩

end PreorderCategory

end WithInitial

/-! ### 5. Pointed Smash-Composition Bifunctor on Initial-Adjoined Hom-Categories -/

namespace LocallyPreordered

section SmashComposition

open scoped WithInitial

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

private theorem isThin_hom (a b : C) : Quiver.IsThin (a ⟶ b) :=
  fun _ _ ↦ Preorder.subsingleton_hom _ _

/-- Pointed smash-composition bifunctor
`WithInitial (a ⟶ b) × WithInitial (b ⟶ c) ⥤ WithInitial (a ⟶ c)` on initial-adjoined
hom-categories of a locally preordered category `C`. Pairs `(WithInitial.of f, WithInitial.of g)`
compose to `WithInitial.of (f ≫ g)`, while any pair containing `WithInitial.star` maps to
`WithInitial.star`. -/
def withInitialComp (a b c : C) :
    WithInitial (a ⟶ b) × WithInitial (b ⟶ c) ⥤ WithInitial (a ⟶ c) where
  obj p :=
    match p.1, p.2 with
    | .of f, .of g => .of (f ≫ g)
    | .star, _ => .star
    | .of _, .star => .star
  map {p₁ p₂} m :=
    match p₁, p₂, m with
    | (.of _, .of _), (.of _, .of _), m =>
        WithInitial.incl.map
          (homOfLE (comp_mono (leOfHom (WithInitial.down m.1)) (leOfHom (WithInitial.down m.2))))
    | (.of _, .of _), (.star, _), m => (WithInitial.false_of_to_star m.1).elim
    | (.of _, .of _), (.of _, .star), m => (WithInitial.false_of_to_star m.2).elim
    | (.star, _), (.of _, .of _), _ => PUnit.unit
    | (.star, _), (.star, _), _ => PUnit.unit
    | (.star, _), (.of _, .star), _ => PUnit.unit
    | (.of _, .star), (.of _, .of _), _ => PUnit.unit
    | (.of _, .star), (.star, _), _ => PUnit.unit
    | (.of _, .star), (.of _, .star), _ => PUnit.unit
  map_id _ := by
    have : Quiver.IsThin (a ⟶ c) := fun _ _ ↦ Preorder.subsingleton_hom _ _
    exact Subsingleton.elim _ _
  map_comp _ _ := by
    have : Quiver.IsThin (a ⟶ c) := fun _ _ ↦ Preorder.subsingleton_hom _ _
    exact Subsingleton.elim _ _

/-- Definitional formula for the object map of `LocallyPreordered.withInitialComp` on a pair
`(X, Y)`. -/
theorem withInitialComp_def (a b c : C) (X : WithInitial (a ⟶ b)) (Y : WithInitial (b ⟶ c)) :
    (withInitialComp a b c).obj (X, Y) =
      match X, Y with
      | .of f, .of g => .of (f ≫ g)
      | .star, _ => .star
      | .of _, .star => .star := rfl

/-- Object action of `LocallyPreordered.withInitialComp` on a pair of included morphisms
`(WithInitial.of f, WithInitial.of g)`. -/
@[simp, grind =]
theorem withInitialComp_obj_of_of (a b c : C) (f : a ⟶ b) (g : b ⟶ c) :
    (withInitialComp a b c).obj (WithInitial.of f, WithInitial.of g) =
      WithInitial.of (f ≫ g) := rfl

/-- Absorbing left-basepoint action of `LocallyPreordered.withInitialComp` on
`(WithInitial.star, Y)`. -/
@[simp, grind =]
theorem withInitialComp_obj_star_left (a b c : C) (Y : WithInitial (b ⟶ c)) :
    (withInitialComp a b c).obj (WithInitial.star, Y) = WithInitial.star := rfl

/-- Absorbing right-basepoint action of `LocallyPreordered.withInitialComp` on
`(X, WithInitial.star)`. -/
@[simp, grind =]
theorem withInitialComp_obj_star_right (a b c : C) (X : WithInitial (a ⟶ b)) :
    (withInitialComp a b c).obj (X, WithInitial.star) = WithInitial.star := by
  cases X <;> rfl

/-- Action of `LocallyPreordered.withInitialComp` on a product morphism
`Prod.mkHom (WithInitial.incl.map (homOfLE hf)) (WithInitial.incl.map (homOfLE hg))`. -/
@[simp, grind =]
theorem withInitialComp_map_incl_homOfLE (a b c : C) {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    (withInitialComp a b c).map
        (Prod.mkHom (WithInitial.incl.map (homOfLE hf)) (WithInitial.incl.map (homOfLE hg))) =
      WithInitial.incl.map (homOfLE (comp_mono hf hg)) :=
  rfl

/-- Action of `LocallyPreordered.withInitialComp` on a pair of identifying morphisms
`Prod.mkHom (WithInitial.identHom f) (WithInitial.identHom g)` produces
`WithInitial.identHom (f ≫ g)`. -/
@[simp, grind =]
theorem withInitialComp_map_identHom (a b c : C) (f : a ⟶ b) (g : b ⟶ c) :
    (withInitialComp a b c).map (Prod.mkHom (WithInitial.identHom f) (WithInitial.identHom g)) =
      WithInitial.identHom (f ≫ g) :=
  rfl

/-- Strict associativity of `LocallyPreordered.withInitialComp` on objects `((X, Y), Z)` and
`(X, (Y, Z))`. -/
theorem withInitialComp_assoc_obj (a b c d : C)
    (X : WithInitial (a ⟶ b)) (Y : WithInitial (b ⟶ c)) (Z : WithInitial (c ⟶ d)) :
    (withInitialComp a c d).obj ((withInitialComp a b c).obj (X, Y), Z) =
      (withInitialComp a b d).obj (X, (withInitialComp b c d).obj (Y, Z)) := by
  cases X <;> cases Y <;> cases Z <;> simp

/-- Strict associativity of `LocallyPreordered.withInitialComp` on morphisms `((m₁, m₂), m₃)` and
`(m₁, (m₂, m₃))`. -/
theorem withInitialComp_assoc_map (a b c d : C)
    {X₁ X₂ : WithInitial (a ⟶ b)} {Y₁ Y₂ : WithInitial (b ⟶ c)} {Z₁ Z₂ : WithInitial (c ⟶ d)}
    (m₁ : X₁ ⟶ X₂) (m₂ : Y₁ ⟶ Y₂) (m₃ : Z₁ ⟶ Z₂) :
    (withInitialComp a c d).map
        (Prod.mkHom ((withInitialComp a b c).map (Prod.mkHom m₁ m₂)) m₃) =
      eqToHom (withInitialComp_assoc_obj a b c d X₁ Y₁ Z₁) ≫
        (withInitialComp a b d).map
          (Prod.mkHom m₁ ((withInitialComp b c d).map (Prod.mkHom m₂ m₃))) ≫
        eqToHom (withInitialComp_assoc_obj a b c d X₂ Y₂ Z₂).symm := by
  have := isThin_hom a d
  exact Subsingleton.elim _ _

/-- Functor-level strict associativity of `LocallyPreordered.withInitialComp` across composable
quadruples `(a, b, c, d)` in `C`, comparing `((X, Y), Z)` and `(X, (Y, Z))` simultaneously on both
objects and morphisms along `CategoryTheory.prod.associator`. -/
theorem withInitialComp_assoc (a b c d : C) :
    (withInitialComp a b c).prod (𝟭 (WithInitial (c ⟶ d))) ⋙ withInitialComp a c d =
      prod.associator (WithInitial (a ⟶ b)) (WithInitial (b ⟶ c)) (WithInitial (c ⟶ d)) ⋙
        (𝟭 (WithInitial (a ⟶ b))).prod (withInitialComp b c d) ⋙ withInitialComp a b d := by
  have := isThin_hom a d
  refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact withInitialComp_assoc_obj a b c d p.1.1 p.1.2 p.2

end SmashComposition

end LocallyPreordered

end CategoryTheory

/-! ### 6. Concrete Pointwise Order on `Preord` and Non-Vacuity Benchmark -/

namespace Preord

open CategoryTheory

/-- Pointwise `Preorder` on morphisms `X ⟶ Y` in `Preord.{u}`, induced from `OrderHom` via
`f ≤ g ↔ ∀ x : X, f x ≤ g x`. -/
scoped instance instPreorderHom {X Y : Preord.{u}} : Preorder (X ⟶ Y) :=
  Preorder.lift Hom.hom

@[scoped simp, scoped grind =]
theorem hom_le_iff {X Y : Preord.{u}} {f g : X ⟶ Y} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Bundling monotone maps via `Preord.ofHom` reflects and preserves the pointwise order. -/
@[scoped grind =]
theorem ofHom_le_ofHom_iff {X Y : Type u} [Preorder X] [Preorder Y] {f g : X →o Y} :
    ofHom f ≤ ofHom g ↔ f ≤ g :=
  Iff.rfl

/-- `Preord.{u}` is a locally preordered category under the pointwise order on monotone maps. -/
scoped instance instLocallyPreordered : LocallyPreordered Preord.{u} where
  homPreorder _ _ := inferInstance
  comp_mono_left {_ _ _} {_ _} hf g x := g.hom.monotone (hf x)
  comp_mono_right {_ _ _} f {_ _} hg x := hg (f x)

end Preord

namespace CategoryTheory.LocallyPreordered

open scoped Preord

/-- Concrete non-vacuity benchmark on `Preord.of ℕ`: there exist monotone endomorphisms
`f₁, f₂, g : Preord.of ℕ ⟶ Preord.of ℕ` (namely `id`, `n ↦ n + 1`, and `n ↦ 2 * n`) witnessing
strict hom-inequalities `f₁ < f₂` and `f₁ ≫ g < f₂ ≫ g`. -/
theorem preord_nat_strict_comp_mono :
    ∃ (f₁ f₂ g : Preord.of ℕ ⟶ Preord.of ℕ), f₁ < f₂ ∧ f₁ ≫ g < f₂ ≫ g := by
  let f₁ : Preord.of ℕ ⟶ Preord.of ℕ := 𝟙 (Preord.of ℕ)
  let f₂ : Preord.of ℕ ⟶ Preord.of ℕ :=
    Preord.ofHom ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_le_add_right h 1⟩
  let g : Preord.of ℕ ⟶ Preord.of ℕ :=
    Preord.ofHom ⟨fun n ↦ 2 * n, fun _ _ h ↦ Nat.mul_le_mul_left 2 h⟩
  refine ⟨f₁, f₂, g, ?_, ?_⟩
  · rw [lt_iff_le_not_ge]
    refine ⟨fun n ↦ Nat.le_succ n, fun h ↦ ?_⟩
    have h0 : (1 : ℕ) ≤ 0 := h 0
    omega
  · rw [lt_iff_le_not_ge]
    refine ⟨comp_mono_left (fun n ↦ Nat.le_succ n) g, fun h ↦ ?_⟩
    have h0 : (2 : ℕ) ≤ 0 := h 0
    omega

end CategoryTheory.LocallyPreordered
