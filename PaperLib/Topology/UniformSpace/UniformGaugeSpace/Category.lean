/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.UniformGaugeSpace.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

/-!
# The Concrete Category of Uniform Gauge Spaces

This module defines the bundled category `PaperLib.CategoryTheory.UGCat` of uniform gauge spaces
and uniform contractions (`PaperLib.UniformGaugeSpace.Contraction`), establishes its `Category`
and `ConcreteCategory` structures over `Type u` with morphism extensionality and forgetful-functor
identifications, and records concrete witnesses on `PaperLib.CategoryTheory.UGCat.real`.

## Main declarations

- `PaperLib.CategoryTheory.UGCat`, `PaperLib.CategoryTheory.UGCat.of`,
  `PaperLib.CategoryTheory.UGCat.Hom`: bundled objects and morphisms of uniform gauge spaces.
- `PaperLib.CategoryTheory.UGCat.category`, `PaperLib.CategoryTheory.UGCat.concreteCategory`:
  `Category` and `ConcreteCategory` instances for `UGCat` with bundled contractions.
- `PaperLib.CategoryTheory.UGCat.hom_ext`, `PaperLib.CategoryTheory.UGCat.coe_id`,
  `PaperLib.CategoryTheory.UGCat.coe_comp`, `PaperLib.CategoryTheory.UGCat.ofHom`,
  `PaperLib.CategoryTheory.UGCat.Hom.hom`, `PaperLib.CategoryTheory.UGCat.forget_obj`,
  `PaperLib.CategoryTheory.UGCat.forget_map`: extensionality, coercion, and forgetful-functor API.
- `PaperLib.CategoryTheory.UGCat.real`, `PaperLib.CategoryTheory.UGCat.halfRealHom`,
  `PaperLib.CategoryTheory.UGCat.not_exists_hom_two_mul_real`: concrete object and morphism
  witnesses on `ℝ`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

universe u

/-- Bundled category `PaperLib.CategoryTheory.UGCat` of uniform gauge spaces and uniform
contractions. -/
structure UGCat : Type (u + 1) where
  /-- Construct a bundled `UGCat` object from a type equipped with a `UniformGaugeSpace`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The uniform gauge space structure on the carrier. -/
  [str : UniformGaugeSpace carrier]

attribute [instance] UGCat.str

namespace UGCat

/-- Coercion of a bundled `UGCat` object to its underlying carrier type. -/
instance : CoeSort UGCat.{u} (Type u) :=
  ⟨UGCat.carrier⟩

/-- The carrier of `UGCat.of X` is definitionally `X`. -/
@[simp]
lemma coe_of (X : Type u) [UniformGaugeSpace X] : (of X : Type u) = X :=
  rfl

/-- Rewrapping a `UGCat` object's carrier recovers the object. -/
@[simp]
lemma of_carrier (X : UGCat.{u}) : of X = X :=
  rfl

/-- Morphisms in `PaperLib.CategoryTheory.UGCat`, wrapping
`PaperLib.UniformGaugeSpace.Contraction`. -/
@[ext]
structure Hom (X Y : UGCat.{u}) where
  /-- The underlying uniform contraction. -/
  hom' : UniformGaugeSpace.Contraction X Y

/-- Category structure on `PaperLib.CategoryTheory.UGCat.{u}`. -/
instance category : LargeCategory.{u} UGCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨UniformGaugeSpace.Contraction.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (UniformGaugeSpace.Contraction.id_comp _)
  comp_id _ := Hom.ext (UniformGaugeSpace.Contraction.comp_id _)
  assoc _ _ _ := Hom.ext (UniformGaugeSpace.Contraction.comp_assoc _ _ _)

/-- Concrete category structure on `PaperLib.CategoryTheory.UGCat.{u}` over `Type u` with morphisms
given by `PaperLib.UniformGaugeSpace.Contraction`. -/
instance concreteCategory :
    ConcreteCategory.{u} UGCat.{u} (fun X Y ↦ UniformGaugeSpace.Contraction X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- View a morphism in `PaperLib.CategoryTheory.UGCat` as a
`PaperLib.UniformGaugeSpace.Contraction`. -/
abbrev Hom.hom {X Y : UGCat.{u}} (f : Hom X Y) : UniformGaugeSpace.Contraction X Y :=
  ConcreteCategory.hom (C := UGCat) f

/-- Typecheck a `PaperLib.UniformGaugeSpace.Contraction` as a morphism in
`PaperLib.CategoryTheory.UGCat`. -/
abbrev ofHom {X Y : Type u} [UniformGaugeSpace X] [UniformGaugeSpace Y]
    (f : UniformGaugeSpace.Contraction X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := UGCat) f

/-- Coercing the identity morphism of `X` in `UGCat` to a function yields `id`. -/
@[simp]
lemma coe_id (X : UGCat.{u}) : (𝟙 X : X → X) = id :=
  rfl

/-- Coercing the composite `f ≫ g` in `UGCat` to a function yields `g ∘ f`. -/
@[simp]
lemma coe_comp {X Y Z : UGCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g : X → Z) = g ∘ f :=
  rfl

/-- Pointwise extensionality for morphisms in `PaperLib.CategoryTheory.UGCat`. -/
@[ext]
lemma hom_ext {X Y : UGCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- Object action of the forgetful functor `forget UGCat` to `Type u`. -/
lemma forget_obj (X : UGCat.{u}) : (forget UGCat.{u}).obj X = X :=
  rfl

/-- Morphism action of the forgetful functor `forget UGCat` to `Type u`. -/
lemma forget_map {X Y : UGCat.{u}} (f : X ⟶ Y) : (forget UGCat.{u}).map f = ↾f :=
  rfl

/-- Concrete Euclidean real object `UGCat.of ℝ` in `PaperLib.CategoryTheory.UGCat.{0}`. -/
@[expose]
noncomputable def real : UGCat.{0} :=
  UGCat.of ℝ

/-- The carrier of `UGCat.real` is `ℝ`. -/
lemma real_carrier : (real : Type) = ℝ :=
  rfl

/-- Concrete contraction morphism `x ↦ x / 2` on `UGCat.real`. -/
@[expose]
noncomputable def halfRealHom : real ⟶ real :=
  ofHom ⟨fun x : ℝ ↦ x / 2, UniformGaugeSpace.isContraction_half_real⟩

/-- Pointwise evaluation of `PaperLib.CategoryTheory.UGCat.halfRealHom`. -/
@[simp]
lemma halfRealHom_apply (x : ℝ) : halfRealHom x = x / 2 :=
  rfl

/-- The dilation `x ↦ 2 * x` on `ℝ` is not realized by any morphism in `UGCat`. -/
theorem not_exists_hom_two_mul_real :
    ¬ ∃ f : real ⟶ real, (f : ℝ → ℝ) = fun x : ℝ ↦ 2 * x := by
  rintro ⟨f, hf⟩
  have hc : UniformGaugeSpace.IsContraction (fun x : ℝ ↦ 2 * x) := by
    rw [← hf]
    exact f.hom.isContraction
  exact UniformGaugeSpace.not_isContraction_two_mul_real hc

end UGCat

end PaperLib.CategoryTheory
