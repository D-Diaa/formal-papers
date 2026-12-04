/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

import Mathlib.Order.Fin.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Concrete Structured Categories and Strict Isomorphisms over a Base Category

This module formalizes `X`-structured categories (`PaperLib.CategoryTheory.StructuredCategory X`)
consisting of a small category equipped with a structure functor into an ambient category `X`,
their lax morphisms (`PaperLib.CategoryTheory.StructuredCategoryLaxHom`) and morphisms
(`PaperLib.CategoryTheory.StructuredCategoryHom`), immersions
(`PaperLib.CategoryTheory.IsStructuredCategoryImmersion`), strict isomorphisms
(`PaperLib.CategoryTheory.IsStructuredCategoryIso`), bundled isomorphisms
(`PaperLib.CategoryTheory.StructuredCategoryIso`) with two-sided mutual-inverse laws, and the
automorphism group (`PaperLib.CategoryTheory.StructuredCategoryAut`) of a structured category,
together with canonical bridges from small concrete categories
(`PaperLib.CategoryTheory.StructuredCategory.ofConcreteCategory`), pointwise concrete composition
laws, faithful-functor immersion criteria, and non-discrete order-theoretic witnesses over `Fin 3`.
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.StructuredCategory`,
  `PaperLib.CategoryTheory.StructuredCategory.ofFunctor`,
  `PaperLib.CategoryTheory.StructuredCategory.ofConcreteCategory`: `X`-structured categories and
  canonical bridges from small functors and `ConcreteCategory` instances.
- `PaperLib.CategoryTheory.StructuredCategoryLaxHom`,
  `PaperLib.CategoryTheory.StructuredCategoryHom`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.toLaxHom`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.id`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.comp`: lax and strict morphisms of structured
  categories, together with identity and composition.
- `PaperLib.CategoryTheory.IsStructuredCategoryImmersion`,
  `PaperLib.CategoryTheory.IsStructuredCategoryIso`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.objEquiv`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.mapEquiv`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.invFunctor`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.invOfIso`: immersions, strict isomorphisms, and
  explicit two-sided inverse reconstruction.
- `PaperLib.CategoryTheory.StructuredCategoryIso`,
  `PaperLib.CategoryTheory.StructuredCategoryIso.ofIsStructuredCategoryIso`,
  `PaperLib.CategoryTheory.StructuredCategoryIso.objEquiv`,
  `PaperLib.CategoryTheory.StructuredCategoryAut`: bundled isomorphisms, induced object
  equivalences, and the automorphism group of a structured category.
- `PaperLib.CategoryTheory.PreorderOn`, `PaperLib.CategoryTheory.PartialOrderOn`,
  `PaperLib.CategoryTheory.PreorderOnHom`,
  `PaperLib.CategoryTheory.preorderOnStructuredCategory`,
  `PaperLib.CategoryTheory.partialOrderOnStructuredCategory`,
  `PaperLib.CategoryTheory.partialToPreorderOnHom`,
  `PaperLib.CategoryTheory.dualPreorderOnHom`, `PaperLib.CategoryTheory.dualPreorderOnIso`,
  `PaperLib.CategoryTheory.dualPreorderOnAut`,
  `PaperLib.CategoryTheory.collapsePreorderOnHom`: concrete fixed-carrier order categories and
  morphisms used in immersion, strict-isomorphism, and automorphism witnesses.

## Main results

- `PaperLib.CategoryTheory.StructuredCategoryLaxHom.map_comp_eq_of_apply_eq`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.map_comp_eq_of_apply_eq`: pointwise concrete
  composition laws for morphisms out of `StructuredCategory.ofConcreteCategory`.
- `PaperLib.CategoryTheory.StructuredCategoryHom.id_comp`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.comp_id`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.comp_assoc`,
  `PaperLib.CategoryTheory.IsStructuredCategoryImmersion.of_faithful`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.comp_invOfIso`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.invOfIso_comp`,
  `PaperLib.CategoryTheory.StructuredCategoryHom.isStructuredCategoryIso_invOfIso`: category-like
  composition laws, faithful-functor immersion criterion, and two-sided inverse laws for strict
  isomorphisms.
- `PaperLib.CategoryTheory.StructuredCategoryIso.ext`,
  `PaperLib.CategoryTheory.StructuredCategoryIso.hom_isIso`,
  `PaperLib.CategoryTheory.StructuredCategoryIso.inv_isIso`,
  `PaperLib.CategoryTheory.StructuredCategoryAut.instGroup`: uniqueness, strict-isomorphism
  characterization, and the automorphism group structure.
- `PaperLib.CategoryTheory.exists_isStructuredCategoryImmersion`,
  `PaperLib.CategoryTheory.not_isStructuredCategoryImmersion_collapse`,
  `PaperLib.CategoryTheory.not_isStructuredCategoryIso_partialToPreorderOnHom`,
  `PaperLib.CategoryTheory.exists_isStructuredCategoryIso`,
  `PaperLib.CategoryTheory.exists_structuredCategoryIso_ne_refl`: non-vacuity and separation
  witnesses for immersions, strict isomorphisms, and structured-category automorphisms.

## References

- [J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of
  Cats*][adamek-herrlich-strecker-1990] (1990), John Wiley & Sons, New York, Ch. I, §§3–5.
- [S. Mac Lane, *Categories for the Working Mathematician*][mac-lane-1998] (1998), 2nd ed.,
  Graduate Texts in Mathematics 5, Springer-Verlag, New York, Ch. I–II.
- [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics and its Applications 50, Cambridge University Press, Ch. 1–2.
- [B. Ahrens and P. L. Lumsdaine, *Displayed Categories*][ahrens2017], Logical Methods in
  Computer Science **15** (2019), no. 1, doi:10.23638/LMCS-15(1:20)2019.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/- Explicit universe variables are needed here because `StructuredCategory` bundles a small
category `Carrier : Type u₁` (`[SmallCategory Carrier]`) alongside a functor into `X : Type u₂`
(`[Category.{v₂, u₂} X]`), and morphisms/compositions relate up to four small carrier universes. -/
universe u₁ u₁' u₁'' u₁''' v₂ u₂

/-- An `X`-structured category (`StructuredCategory X`) is a small category `Carrier` equipped with
a structure functor `functor : Carrier ⥤ X`. -/
structure StructuredCategory (X : Type u₂) [Category.{v₂, u₂} X] :
    Type (max (u₁ + 1) v₂ u₂) where
  /-- The underlying object type of the small category. -/
  Carrier : Type u₁
  /-- The small category structure on `Carrier`. -/
  [instCategory : SmallCategory Carrier]
  /-- The structure functor `Carrier ⥤ X`. -/
  functor : Carrier ⥤ X

attribute [instance] StructuredCategory.instCategory

namespace StructuredCategory

section OfFunctor

variable {X : Type u₂} [Category.{v₂, u₂} X] {C : Type u₁} [SmallCategory C]

/-- Bundle any small category `C` equipped with a functor `U : C ⥤ X` as an `X`-structured
category. -/
@[expose] def ofFunctor (U : C ⥤ X) : StructuredCategory.{u₁, v₂, u₂} X := ⟨C, U⟩

/-- The carrier category of `StructuredCategory.ofFunctor U` is `C`. -/
@[simp, defeq, grind =] lemma ofFunctor_carrier (U : C ⥤ X) : (ofFunctor U).Carrier = C := rfl

/-- The structure functor of `StructuredCategory.ofFunctor U` is `U`. -/
@[simp, defeq, grind =] lemma ofFunctor_functor (U : C ⥤ X) : (ofFunctor U).functor = U := rfl

end OfFunctor

/-- Canonical bridge bundling any small concrete category `C` over `Type u₂` as a
`(Type u₂)`-structured category via `CategoryTheory.forget C`. -/
@[expose] def ofConcreteCategory (C : Type u₁) [SmallCategory C] {FC : C → C → Type*}
    {CC : C → Type u₂} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] :
    StructuredCategory.{u₁, u₂, u₂ + 1} (Type u₂) := ⟨C, forget C⟩

/-- The carrier category of `StructuredCategory.ofConcreteCategory C` is `C`. -/
@[simp, defeq, grind =]
lemma ofConcreteCategory_carrier (C : Type u₁) [SmallCategory C] {FC : C → C → Type*}
    {CC : C → Type u₂} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] :
    (ofConcreteCategory C).Carrier = C := rfl

/-- The structure functor of `StructuredCategory.ofConcreteCategory C` is `forget C`. -/
@[simp, defeq, grind =]
lemma ofConcreteCategory_functor (C : Type u₁) [SmallCategory C] {FC : C → C → Type*}
    {CC : C → Type u₂} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] :
    (ofConcreteCategory C).functor = forget C := rfl

end StructuredCategory

/-- A lax morphism (`StructuredCategoryLaxHom A B`) between `X`-structured categories, consisting
of a functor `F : A.Carrier ⥤ B.Carrier` and a natural transformation
`A.functor ⟶ F ⋙ B.functor`. -/
@[ext] structure StructuredCategoryLaxHom {X : Type u₂} [Category.{v₂, u₂} X]
    (A : StructuredCategory.{u₁, v₂, u₂} X) (B : StructuredCategory.{u₁', v₂, u₂} X) where
  /-- The underlying functor `A.Carrier ⥤ B.Carrier`. -/
  functor : A.Carrier ⥤ B.Carrier
  /-- The comparison natural transformation `A.functor ⟶ functor ⋙ B.functor`. -/
  natTrans : A.functor ⟶ functor ⋙ B.functor

namespace StructuredCategoryLaxHom

/-- Any lax morphism out of a small concrete category bundled via
`StructuredCategory.ofConcreteCategory` maps pointwise-equal composites to equal morphisms. -/
lemma map_comp_eq_of_apply_eq {C : Type u₁} [SmallCategory C] {FC : C → C → Type*}
    {CC : C → Type u₂} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {B : StructuredCategory.{u₁', u₂, u₂ + 1} (Type u₂)}
    (f : StructuredCategoryLaxHom (StructuredCategory.ofConcreteCategory C) B)
    {X₁ X₂ X₃ : C} (φ : X₁ ⟶ X₂) (ψ : X₂ ⟶ X₃) (θ : X₁ ⟶ X₃) (h : ∀ x, ψ (φ x) = θ x) :
    f.functor.map φ ≫ f.functor.map ψ = f.functor.map θ := by
  dsimp [StructuredCategory.ofConcreteCategory] at f ⊢
  exact f.functor.map_comp_eq_of_apply_eq φ ψ θ h

end StructuredCategoryLaxHom

/-- A morphism (`StructuredCategoryHom A B`) between `X`-structured categories, consisting of a
functor `F : A.Carrier ⥤ B.Carrier` and a natural isomorphism `A.functor ≅ F ⋙ B.functor`. -/
@[ext] structure StructuredCategoryHom {X : Type u₂} [Category.{v₂, u₂} X]
    (A : StructuredCategory.{u₁, v₂, u₂} X) (B : StructuredCategory.{u₁', v₂, u₂} X) where
  /-- The underlying functor `A.Carrier ⥤ B.Carrier`. -/
  functor : A.Carrier ⥤ B.Carrier
  /-- The comparison natural isomorphism `A.functor ≅ functor ⋙ B.functor`. -/
  natIso : A.functor ≅ functor ⋙ B.functor

namespace StructuredCategoryHom

/-- Any morphism out of a small concrete category bundled via
`StructuredCategory.ofConcreteCategory` maps pointwise-equal composites to equal morphisms. -/
lemma map_comp_eq_of_apply_eq {C : Type u₁} [SmallCategory C] {FC : C → C → Type*}
    {CC : C → Type u₂} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {B : StructuredCategory.{u₁', u₂, u₂ + 1} (Type u₂)}
    (f : StructuredCategoryHom (StructuredCategory.ofConcreteCategory C) B)
    {X₁ X₂ X₃ : C} (φ : X₁ ⟶ X₂) (ψ : X₂ ⟶ X₃) (θ : X₁ ⟶ X₃) (h : ∀ x, ψ (φ x) = θ x) :
    f.functor.map φ ≫ f.functor.map ψ = f.functor.map θ := by
  dsimp [StructuredCategory.ofConcreteCategory] at f ⊢
  exact f.functor.map_comp_eq_of_apply_eq φ ψ θ h

section MorphismAPI

variable {X : Type u₂} [Category.{v₂, u₂} X] {A : StructuredCategory.{u₁, v₂, u₂} X}
  {B : StructuredCategory.{u₁', v₂, u₂} X} {C : StructuredCategory.{u₁'', v₂, u₂} X}

/-- Two morphisms of `X`-structured categories are equal when their underlying functors agree and
their forward natural isomorphism components agree along `B.functor.map (eqToHom ha)`. -/
lemma ext_of_natIso {f g : StructuredCategoryHom A B} (hF : f.functor = g.functor)
    (hτ : ∀ (a : A.Carrier) (ha : f.functor.obj a = g.functor.obj a),
      f.natIso.hom.app a ≫ B.functor.map (eqToHom ha) = g.natIso.hom.app a) :
    f = g := by
  cases f with | mk F₁ τ₁ =>
  cases g with | mk F₂ τ₂ =>
  dsimp at hF hτ; subst hF; congr; ext a; simpa using hτ a rfl

/-- The underlying lax morphism associated to a `StructuredCategoryHom`. -/
@[expose] def toLaxHom (f : StructuredCategoryHom A B) : StructuredCategoryLaxHom A B :=
  ⟨f.functor, f.natIso.hom⟩

/-- The underlying functor of `f.toLaxHom` is `f.functor`. -/
@[simp, defeq, grind =]
lemma toLaxHom_functor (f : StructuredCategoryHom A B) : f.toLaxHom.functor = f.functor := rfl

/-- The comparison natural transformation of `f.toLaxHom` is `f.natIso.hom`. -/
@[simp, defeq, grind =]
lemma toLaxHom_natTrans (f : StructuredCategoryHom A B) : f.toLaxHom.natTrans = f.natIso.hom := rfl

variable (A) in
/-- The identity morphism of an `X`-structured category. -/
@[expose] def id : StructuredCategoryHom A A :=
  ⟨𝟭 A.Carrier, (Functor.leftUnitor A.functor).symm⟩

/-- The underlying functor of `StructuredCategoryHom.id A` is `𝟭 A.Carrier`. -/
@[simp, defeq, grind =] lemma id_functor : (id A).functor = 𝟭 A.Carrier := rfl

/-- The forward comparison natural isomorphism component of `StructuredCategoryHom.id A` at `a`
is `𝟙 (A.functor.obj a)`. -/
@[simp, grind =]
lemma id_natIso_hom_app (a : A.Carrier) : (id A).natIso.hom.app a = 𝟙 (A.functor.obj a) := rfl

/-- The inverse comparison natural isomorphism component of `StructuredCategoryHom.id A` at `a`
is `𝟙 (A.functor.obj a)`. -/
@[simp, grind =]
lemma id_natIso_inv_app (a : A.Carrier) : (id A).natIso.inv.app a = 𝟙 (A.functor.obj a) := rfl

/-- Composition of morphisms of `X`-structured categories (`f` followed by `g`). -/
@[expose] def comp (f : StructuredCategoryHom A B) (g : StructuredCategoryHom B C) :
    StructuredCategoryHom A C where
  functor := f.functor ⋙ g.functor
  natIso := f.natIso ≪≫ Functor.isoWhiskerLeft f.functor g.natIso ≪≫
    (Functor.associator f.functor g.functor C.functor).symm

/-- The underlying functor of `f.comp g` is `f.functor ⋙ g.functor`. -/
@[simp, defeq, grind =]
lemma comp_functor (f : StructuredCategoryHom A B) (g : StructuredCategoryHom B C) :
    (f.comp g).functor = f.functor ⋙ g.functor := rfl

/-- Forward comparison natural isomorphism component of `f.comp g` at `a`. -/
@[simp, grind =]
lemma comp_natIso_hom_app (f : StructuredCategoryHom A B) (g : StructuredCategoryHom B C)
    (a : A.Carrier) :
    (f.comp g).natIso.hom.app a = f.natIso.hom.app a ≫ g.natIso.hom.app (f.functor.obj a) := by
  simp [comp]

/-- Inverse comparison natural isomorphism component of `f.comp g` at `a`. -/
@[simp, grind =]
lemma comp_natIso_inv_app (f : StructuredCategoryHom A B) (g : StructuredCategoryHom B C)
    (a : A.Carrier) :
    (f.comp g).natIso.inv.app a = g.natIso.inv.app (f.functor.obj a) ≫ f.natIso.inv.app a := by
  simp [comp]

/-- Left identity law `(id A).comp f = f` for morphisms of `X`-structured categories. -/
@[simp, grind =] lemma id_comp (f : StructuredCategoryHom A B) : (id A).comp f = f := by
  cases f; dsimp [id, comp]; congr 1; ext a; simp

/-- Right identity law `f.comp (id B) = f` for morphisms of `X`-structured categories. -/
@[simp, grind =] lemma comp_id (f : StructuredCategoryHom A B) : f.comp (id B) = f := by
  cases f; dsimp [id, comp]; congr 1; ext a; simp

/-- Associativity `(f.comp g).comp h = f.comp (g.comp h)` for morphisms of `X`-structured
categories. -/
lemma comp_assoc {D : StructuredCategory.{u₁''', v₂, u₂} X}
    (f : StructuredCategoryHom A B) (g : StructuredCategoryHom B C)
    (h : StructuredCategoryHom C D) : (f.comp g).comp h = f.comp (g.comp h) := by
  cases f; cases g; cases h; dsimp [comp]; congr 1; ext a; simp

end MorphismAPI

end StructuredCategoryHom

section ImmersionAndIso

variable {X : Type u₂} [Category.{v₂, u₂} X] {A : StructuredCategory.{u₁, v₂, u₂} X}
  {B : StructuredCategory.{u₁', v₂, u₂} X} {C : StructuredCategory.{u₁'', v₂, u₂} X}

/-- A morphism `f = (F, τ)` of `X`-structured categories is an *immersion* if `F` is injective on
objects and injective on morphisms between any two objects. -/
def IsStructuredCategoryImmersion (f : StructuredCategoryHom A B) : Prop :=
  Function.Injective f.functor.obj ∧
    ∀ x y : A.Carrier, Function.Injective (fun (φ : x ⟶ y) ↦ f.functor.map φ)

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsStructuredCategoryImmersion`. -/
@[grind =] lemma isStructuredCategoryImmersion_iff (f : StructuredCategoryHom A B) :
    IsStructuredCategoryImmersion f ↔ Function.Injective f.functor.obj ∧
      ∀ x y : A.Carrier, Function.Injective (fun (φ : x ⟶ y) ↦ f.functor.map φ) := Iff.rfl

/-- Any morphism `f : StructuredCategoryHom A B` over a faithful structure functor `A.functor`
whose underlying functor is injective on objects is automatically an immersion. -/
lemma IsStructuredCategoryImmersion.of_faithful (f : StructuredCategoryHom A B)
    (hfaithful : A.functor.Faithful) (hobj : Function.Injective f.functor.obj) :
    IsStructuredCategoryImmersion f := by
  refine ⟨hobj, fun x y φ₁ φ₂ hφ ↦ hfaithful.map_injective ?_⟩
  have h₁ := f.natIso.hom.naturality φ₁
  have h₂ := f.natIso.hom.naturality φ₂
  dsimp at hφ h₁ h₂; rw [hφ] at h₁
  exact (cancel_mono (f.natIso.hom.app y)).1 (h₁.trans h₂.symm)

/-- A morphism `f = (F, τ)` of `X`-structured categories is a *strict isomorphism* if `F` is
bijective on objects and bijective on morphisms between any two objects. -/
def IsStructuredCategoryIso (f : StructuredCategoryHom A B) : Prop :=
  Function.Bijective f.functor.obj ∧
    ∀ x y : A.Carrier, Function.Bijective (fun (φ : x ⟶ y) ↦ f.functor.map φ)

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsStructuredCategoryIso`. -/
@[grind =] lemma isStructuredCategoryIso_iff (f : StructuredCategoryHom A B) :
    IsStructuredCategoryIso f ↔ Function.Bijective f.functor.obj ∧
      ∀ x y : A.Carrier, Function.Bijective (fun (φ : x ⟶ y) ↦ f.functor.map φ) := Iff.rfl

/-- Every strict isomorphism of `X`-structured categories is an immersion. -/
lemma IsStructuredCategoryIso.isImmersion {f : StructuredCategoryHom A B}
    (hf : IsStructuredCategoryIso f) : IsStructuredCategoryImmersion f :=
  ⟨hf.1.injective, fun x y ↦ (hf.2 x y).injective⟩

/-- The identity morphism of an `X`-structured category is a strict isomorphism. -/
lemma isStructuredCategoryIso_id (A : StructuredCategory.{u₁, v₂, u₂} X) :
    IsStructuredCategoryIso (StructuredCategoryHom.id A) :=
  ⟨Function.bijective_id, fun _ _ ↦ Function.bijective_id⟩

/-- Immersions of `X`-structured categories are closed under composition. -/
lemma IsStructuredCategoryImmersion.comp {f : StructuredCategoryHom A B}
    {g : StructuredCategoryHom B C} (hf : IsStructuredCategoryImmersion f)
    (hg : IsStructuredCategoryImmersion g) : IsStructuredCategoryImmersion (f.comp g) :=
  ⟨hg.1.comp hf.1, fun x y ↦ (hg.2 _ _).comp (hf.2 x y)⟩

/-- Strict isomorphisms of `X`-structured categories are closed under composition. -/
lemma IsStructuredCategoryIso.comp {f : StructuredCategoryHom A B}
    {g : StructuredCategoryHom B C} (hf : IsStructuredCategoryIso f)
    (hg : IsStructuredCategoryIso g) : IsStructuredCategoryIso (f.comp g) :=
  ⟨hg.1.comp hf.1, fun x y ↦ (hg.2 _ _).comp (hf.2 x y)⟩

end ImmersionAndIso

namespace StructuredCategoryHom

variable {X : Type u₂} [Category.{v₂, u₂} X]
  {A : StructuredCategory.{u₁, v₂, u₂} X} {B : StructuredCategory.{u₁', v₂, u₂} X}

/-- Equivalence on objects induced by a strict isomorphism of structured categories. -/
noncomputable def objEquiv (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : A.Carrier ≃ B.Carrier :=
  Equiv.ofBijective f.functor.obj hf.1

/-- Forward application `(f.objEquiv hf) a` evaluates to `f.functor.obj a`. -/
@[simp, grind =] lemma objEquiv_apply (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (a : A.Carrier) : f.objEquiv hf a = f.functor.obj a := by
  simp [objEquiv]

/-- Right-inverse object identity `f.functor.obj ((f.objEquiv hf).symm b) = b`. -/
lemma functor_obj_objEquiv_symm (f : StructuredCategoryHom A B) (hf : IsStructuredCategoryIso f)
    (b : B.Carrier) : f.functor.obj ((f.objEquiv hf).symm b) = b :=
  (f.objEquiv hf).apply_symm_apply b

/-- Left-inverse object identity `(f.objEquiv hf).symm (f.functor.obj a) = a`. -/
@[simp, grind =] lemma objEquiv_symm_functor_obj (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (a : A.Carrier) :
    (f.objEquiv hf).symm (f.functor.obj a) = a :=
  (f.objEquiv hf).symm_apply_apply a

/-- Equivalence on morphisms induced by a strict isomorphism of structured categories. -/
noncomputable def mapEquiv (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (a a' : A.Carrier) :
    (a ⟶ a') ≃ (f.functor.obj a ⟶ f.functor.obj a') :=
  Equiv.ofBijective (fun (φ : a ⟶ a') ↦ f.functor.map φ) (hf.2 a a')

/-- Forward application `f.mapEquiv hf a a' φ` evaluates to `f.functor.map φ`. -/
@[simp, grind =] lemma mapEquiv_apply (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) {a a' : A.Carrier} (φ : a ⟶ a') :
    f.mapEquiv hf a a' φ = f.functor.map φ := by
  simp [mapEquiv]

/-- Applying `f.functor.map` to `(f.mapEquiv hf a a').symm ψ` recovers `ψ`. -/
@[simp, grind =] lemma functor_map_mapEquiv_symm (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (a a' : A.Carrier) (ψ : f.functor.obj a ⟶ f.functor.obj a') :
    f.functor.map ((f.mapEquiv hf a a').symm ψ) = ψ :=
  (f.mapEquiv hf a a').apply_symm_apply ψ

/-- Applying `(f.mapEquiv hf a a').symm` to `f.functor.map φ` recovers `φ`. -/
@[simp, grind =] lemma mapEquiv_symm_functor_map (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) {a a' : A.Carrier} (φ : a ⟶ a') :
    (f.mapEquiv hf a a').symm (f.functor.map φ) = φ :=
  (f.mapEquiv hf a a').symm_apply_apply φ

/-- Inverse functor `B.Carrier ⥤ A.Carrier` of a strict isomorphism. -/
@[expose] noncomputable def invFunctor (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : B.Carrier ⥤ A.Carrier where
  obj b := (f.objEquiv hf).symm b
  map {b₁ b₂} ψ :=
    (f.mapEquiv hf ((f.objEquiv hf).symm b₁) ((f.objEquiv hf).symm b₂)).symm
      (eqToHom (f.functor_obj_objEquiv_symm hf b₁) ≫ ψ ≫
        eqToHom (f.functor_obj_objEquiv_symm hf b₂).symm)
  map_id _ := by apply (f.mapEquiv hf _ _).injective; simp [eqToHom_trans]
  map_comp _ _ := by apply (f.mapEquiv hf _ _).injective; simp

/-- Object action `(f.invFunctor hf).obj b` evaluates to `(f.objEquiv hf).symm b`. -/
lemma invFunctor_obj (f : StructuredCategoryHom A B) (hf : IsStructuredCategoryIso f)
    (b : B.Carrier) : (f.invFunctor hf).obj b = (f.objEquiv hf).symm b := rfl

/-- Left-inverse object identity `(f.invFunctor hf).obj (f.functor.obj a) = a`. -/
@[simp, grind =] lemma invFunctor_obj_functor_obj (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (a : A.Carrier) :
    (f.invFunctor hf).obj (f.functor.obj a) = a :=
  (f.invFunctor_obj hf _).trans ((f.objEquiv hf).symm_apply_apply a)

/-- Right-inverse object identity `f.functor.obj ((f.invFunctor hf).obj b) = b`. -/
@[simp, grind =] lemma functor_obj_invFunctor_obj (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (b : B.Carrier) :
    f.functor.obj ((f.invFunctor hf).obj b) = b :=
  (congrArg f.functor.obj (f.invFunctor_obj hf b)).trans (f.functor_obj_objEquiv_symm hf b)

/-- Morphism action `(f.invFunctor hf).map ψ` transported via `f.mapEquiv`. -/
lemma invFunctor_map_eq (f : StructuredCategoryHom A B) (hf : IsStructuredCategoryIso f)
    {b₁ b₂ : B.Carrier} (ψ : b₁ ⟶ b₂) :
    (f.invFunctor hf).map ψ =
      (f.mapEquiv hf ((f.invFunctor hf).obj b₁) ((f.invFunctor hf).obj b₂)).symm
        (eqToHom (f.functor_obj_invFunctor_obj hf b₁) ≫ ψ ≫
          eqToHom (f.functor_obj_invFunctor_obj hf b₂).symm) :=
  rfl

/-- Applying `f.functor.map` to `(f.invFunctor hf).map ψ` conjugates `ψ` by canonical `eqToHom`
identities. -/
@[simp, grind =] lemma functor_map_invFunctor_map (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) {b₁ b₂ : B.Carrier} (ψ : b₁ ⟶ b₂) :
    f.functor.map ((f.invFunctor hf).map ψ) =
      eqToHom (f.functor_obj_invFunctor_obj hf b₁) ≫ ψ ≫
        eqToHom (f.functor_obj_invFunctor_obj hf b₂).symm :=
  f.functor_map_mapEquiv_symm hf _ _ _

/-- Applying `(f.invFunctor hf).map` to `f.functor.map φ` conjugates `φ` by canonical `eqToHom`
identities. -/
@[simp, grind =] lemma invFunctor_map_functor_map (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) {a₁ a₂ : A.Carrier} (φ : a₁ ⟶ a₂) :
    (f.invFunctor hf).map (f.functor.map φ) =
      eqToHom (f.invFunctor_obj_functor_obj hf a₁) ≫ φ ≫
        eqToHom (f.invFunctor_obj_functor_obj hf a₂).symm := by
  apply (f.mapEquiv hf _ _).injective; simp [eqToHom_map]

/-- Inverse morphism `B ⟶ A` of a strict isomorphism of structured categories. -/
@[expose] noncomputable def invOfIso (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : StructuredCategoryHom B A where
  functor := f.invFunctor hf
  natIso :=
    NatIso.ofComponents
      (fun b ↦ B.functor.mapIso (eqToIso (f.functor_obj_invFunctor_obj hf b).symm) ≪≫
        (f.natIso.app ((f.invFunctor hf).obj b)).symm)
      (fun ψ ↦ by
        have hnat := f.natIso.inv.naturality ((f.invFunctor hf).map ψ)
        dsimp at hnat ⊢
        rw [Category.assoc, ← hnat, ← Category.assoc, ← B.functor.map_comp,
          f.functor_map_invFunctor_map hf ψ]
        simp)

/-- The underlying functor of `f.invOfIso hf` is `f.invFunctor hf`. -/
lemma invOfIso_functor (f : StructuredCategoryHom A B) (hf : IsStructuredCategoryIso f) :
    (f.invOfIso hf).functor = f.invFunctor hf := rfl

/-- Forward comparison natural isomorphism component of `f.invOfIso hf` at `b`. -/
@[simp, grind =] lemma invOfIso_natIso_hom_app (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (b : B.Carrier) :
    (f.invOfIso hf).natIso.hom.app b =
      B.functor.map (eqToHom (f.functor_obj_invFunctor_obj hf b).symm) ≫
        f.natIso.inv.app ((f.invFunctor hf).obj b) :=
  rfl

/-- Inverse comparison natural isomorphism component of `f.invOfIso hf` at `b`. -/
@[simp, grind =] lemma invOfIso_natIso_inv_app (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (b : B.Carrier) :
    (f.invOfIso hf).natIso.inv.app b =
      f.natIso.hom.app ((f.invFunctor hf).obj b) ≫
        B.functor.map (eqToHom (f.functor_obj_invFunctor_obj hf b)) :=
  rfl

/-- Left-inverse object identity `(f.invOfIso hf).functor.obj (f.functor.obj a) = a`. -/
@[simp, grind =] lemma invOfIso_obj_apply (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (a : A.Carrier) :
    (f.invOfIso hf).functor.obj (f.functor.obj a) = a := f.invFunctor_obj_functor_obj hf a

/-- Right-inverse object identity `f.functor.obj ((f.invOfIso hf).functor.obj b) = b`. -/
@[simp, grind =] lemma obj_invOfIso_apply (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) (b : B.Carrier) :
    f.functor.obj ((f.invOfIso hf).functor.obj b) = b := f.functor_obj_invFunctor_obj hf b

/-- Right-inverse identity `f.comp (f.invOfIso hf) = id A` for a strict isomorphism `f`. -/
@[simp, grind =]
lemma comp_invOfIso (f : StructuredCategoryHom A B) (hf : IsStructuredCategoryIso f) :
    f.comp (f.invOfIso hf) = id A := by
  have hF : (f.comp (f.invOfIso hf)).functor = (id A).functor :=
    Functor.ext (f.invOfIso_obj_apply hf) fun a₁ a₂ φ ↦ by
      dsimp [comp, invOfIso, id]; rw [f.invFunctor_map_functor_map hf φ]
  refine ext_of_natIso hF fun a ha ↦ ?_
  dsimp [comp, invOfIso, id] at ha ⊢
  have hnat := f.natIso.hom.naturality (eqToHom (f.invFunctor_obj_functor_obj hf a).symm)
  dsimp at hnat
  have h₁ : B.functor.map (eqToHom (f.functor_obj_invFunctor_obj hf (f.functor.obj a)).symm) =
      B.functor.map (f.functor.map (eqToHom (f.invFunctor_obj_functor_obj hf a).symm)) := by
    simp [eqToHom_map]
  rw [Category.comp_id, h₁, ← Category.assoc, ← hnat]; simp [eqToHom_map]

/-- Left-inverse identity `(f.invOfIso hf).comp f = id B` for a strict isomorphism `f`. -/
@[simp, grind =]
lemma invOfIso_comp (f : StructuredCategoryHom A B) (hf : IsStructuredCategoryIso f) :
    (f.invOfIso hf).comp f = id B := by
  have hF : ((f.invOfIso hf).comp f).functor = (id B).functor :=
    Functor.ext (f.obj_invOfIso_apply hf) fun b₁ b₂ ψ ↦ by
      dsimp [comp, invOfIso, id]; rw [f.functor_map_invFunctor_map hf ψ]
  refine ext_of_natIso hF fun b hb ↦ ?_
  dsimp [comp, invOfIso, id] at hb ⊢; simp [← B.functor.map_comp, eqToHom_trans]

/-- The inverse morphism `f.invOfIso hf` of a strict isomorphism is a strict isomorphism. -/
lemma isStructuredCategoryIso_invOfIso (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : IsStructuredCategoryIso (f.invOfIso hf) := by
  refine ⟨(f.objEquiv hf).symm.bijective, fun b₁ b₂ ↦ ⟨fun ψ₁ ψ₂ hψ ↦ ?_, fun φ ↦ ?_⟩⟩
  · dsimp [invOfIso] at hψ
    have hmap := congrArg f.functor.map hψ
    rw [f.functor_map_invFunctor_map hf ψ₁, f.functor_map_invFunctor_map hf ψ₂] at hmap
    simpa [eqToHom_trans] using congrArg (fun k ↦
      eqToHom (f.functor_obj_invFunctor_obj hf b₁).symm ≫ k ≫
        eqToHom (f.functor_obj_invFunctor_obj hf b₂)) hmap
  · dsimp [invOfIso] at φ ⊢
    refine ⟨eqToHom (f.functor_obj_invFunctor_obj hf b₁).symm ≫ f.functor.map φ ≫
      eqToHom (f.functor_obj_invFunctor_obj hf b₂), ?_⟩
    apply (f.mapEquiv hf _ _).injective
    rw [mapEquiv_apply, f.functor_map_invFunctor_map hf]; simp

end StructuredCategoryHom

/-- A bundled isomorphism (`StructuredCategoryIso A B`) between `X`-structured categories,
consisting of forward and inverse structured category morphisms satisfying the two-sided
mutual-inverse laws `hom.comp inv = id A` and `inv.comp hom = id B`. -/
structure StructuredCategoryIso {X : Type u₂} [Category.{v₂, u₂} X]
    (A : StructuredCategory.{u₁, v₂, u₂} X) (B : StructuredCategory.{u₁', v₂, u₂} X) where
  /-- The forward structured category morphism `A ⟶ B`. -/
  hom : StructuredCategoryHom A B
  /-- The inverse structured category morphism `B ⟶ A`. -/
  inv : StructuredCategoryHom B A
  /-- Right-inverse law `hom.comp inv = id A` as structured category morphisms. -/
  hom_comp_inv : hom.comp inv = StructuredCategoryHom.id A := by simp
  /-- Left-inverse law `inv.comp hom = id B` as structured category morphisms. -/
  inv_comp_hom : inv.comp hom = StructuredCategoryHom.id B := by simp

attribute [simp, grind =] StructuredCategoryIso.hom_comp_inv StructuredCategoryIso.inv_comp_hom

namespace StructuredCategoryIso

variable {X : Type u₂} [Category.{v₂, u₂} X] {A : StructuredCategory.{u₁, v₂, u₂} X}
  {B : StructuredCategory.{u₁', v₂, u₂} X} {C : StructuredCategory.{u₁'', v₂, u₂} X}

/-- Two bundled isomorphisms of `X`-structured categories are equal when their forward morphisms
are equal. -/
@[ext] lemma ext {e₁ e₂ : StructuredCategoryIso A B} (hhom : e₁.hom = e₂.hom) : e₁ = e₂ := by
  have hinv : e₁.inv = e₂.inv := by
    calc e₁.inv = e₁.inv.comp (StructuredCategoryHom.id A) :=
          (StructuredCategoryHom.comp_id _).symm
      _ = e₁.inv.comp (e₂.hom.comp e₂.inv) := by rw [e₂.hom_comp_inv]
      _ = (e₁.inv.comp e₁.hom).comp e₂.inv := by
          rw [← hhom, e₁.inv.comp_assoc e₁.hom e₂.inv]
      _ = (StructuredCategoryHom.id B).comp e₂.inv := by rw [e₁.inv_comp_hom]
      _ = e₂.inv := StructuredCategoryHom.id_comp _
  cases e₁; cases e₂; cases hhom; cases hinv; rfl

/-- Left-inverse object identity `e.inv.functor.obj (e.hom.functor.obj a) = a`. -/
@[simp, grind =] lemma inv_hom_obj (e : StructuredCategoryIso A B) (a : A.Carrier) :
    e.inv.functor.obj (e.hom.functor.obj a) = a :=
  Functor.congr_obj (congrArg StructuredCategoryHom.functor e.hom_comp_inv) a

/-- Right-inverse object identity `e.hom.functor.obj (e.inv.functor.obj b) = b`. -/
@[simp, grind =] lemma hom_inv_obj (e : StructuredCategoryIso A B) (b : B.Carrier) :
    e.hom.functor.obj (e.inv.functor.obj b) = b :=
  Functor.congr_obj (congrArg StructuredCategoryHom.functor e.inv_comp_hom) b

/-- Canonical equivalence on objects `A.Carrier ≃ B.Carrier` induced by a bundled isomorphism of
`X`-structured categories. -/
@[expose] def objEquiv (e : StructuredCategoryIso A B) : A.Carrier ≃ B.Carrier where
  toFun := e.hom.functor.obj
  invFun := e.inv.functor.obj
  left_inv := e.inv_hom_obj
  right_inv := e.hom_inv_obj

/-- Forward object-equivalence evaluation `e.objEquiv a = e.hom.functor.obj a`. -/
@[simp, defeq, grind =] lemma objEquiv_apply (e : StructuredCategoryIso A B) (a : A.Carrier) :
    e.objEquiv a = e.hom.functor.obj a := rfl

/-- Inverse object-equivalence evaluation `e.objEquiv.symm b = e.inv.functor.obj b`. -/
@[simp, defeq, grind =] lemma objEquiv_symm_apply (e : StructuredCategoryIso A B) (b : B.Carrier) :
    e.objEquiv.symm b = e.inv.functor.obj b := rfl

/-- Left-inverse morphism identity for `e.inv.functor.map (e.hom.functor.map u)`. -/
lemma inv_hom_map (e : StructuredCategoryIso A B) {a₁ a₂ : A.Carrier} (u : a₁ ⟶ a₂) :
    e.inv.functor.map (e.hom.functor.map u) =
      eqToHom (e.inv_hom_obj a₁) ≫ u ≫ eqToHom (e.inv_hom_obj a₂).symm := by
  simpa using Functor.congr_hom (congrArg StructuredCategoryHom.functor e.hom_comp_inv) u

/-- Right-inverse morphism identity for `e.hom.functor.map (e.inv.functor.map v)`. -/
lemma hom_inv_map (e : StructuredCategoryIso A B) {b₁ b₂ : B.Carrier} (v : b₁ ⟶ b₂) :
    e.hom.functor.map (e.inv.functor.map v) =
      eqToHom (e.hom_inv_obj b₁) ≫ v ≫ eqToHom (e.hom_inv_obj b₂).symm := by
  simpa using Functor.congr_hom (congrArg StructuredCategoryHom.functor e.inv_comp_hom) v

/-- The forward morphism `e.hom` of a bundled `StructuredCategoryIso` is a strict isomorphism. -/
lemma hom_isIso (e : StructuredCategoryIso A B) : IsStructuredCategoryIso e.hom := by
  refine ⟨e.objEquiv.bijective, fun a₁ a₂ ↦ ⟨fun u₁ u₂ hu ↦ ?_, fun ψ ↦ ?_⟩⟩
  · have hm := congrArg e.inv.functor.map hu
    rw [e.inv_hom_map u₁, e.inv_hom_map u₂] at hm
    simpa using congrArg (fun k ↦
      eqToHom (e.inv_hom_obj a₁).symm ≫ k ≫ eqToHom (e.inv_hom_obj a₂)) hm
  · refine ⟨eqToHom (e.inv_hom_obj a₁).symm ≫ e.inv.functor.map ψ ≫
      eqToHom (e.inv_hom_obj a₂), ?_⟩
    dsimp; rw [e.hom.functor.map_comp, e.hom.functor.map_comp, e.hom_inv_map ψ]; simp [eqToHom_map]

/-- Construct a bundled `StructuredCategoryIso` from `IsStructuredCategoryIso f`. -/
@[expose] noncomputable def ofIsStructuredCategoryIso (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : StructuredCategoryIso A B :=
  ⟨f, f.invOfIso hf, f.comp_invOfIso hf, f.invOfIso_comp hf⟩

/-- The forward morphism of `ofIsStructuredCategoryIso f hf` is `f`. -/
@[simp, defeq, grind =] lemma ofIsStructuredCategoryIso_hom (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : (ofIsStructuredCategoryIso f hf).hom = f := rfl

/-- The inverse morphism of `ofIsStructuredCategoryIso f hf` is `f.invOfIso hf`. -/
@[simp, defeq, grind =] lemma ofIsStructuredCategoryIso_inv (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) : (ofIsStructuredCategoryIso f hf).inv = f.invOfIso hf := rfl

/-- The induced object equivalence of `ofIsStructuredCategoryIso f hf` is `f.objEquiv hf`. -/
@[simp, grind =] lemma ofIsStructuredCategoryIso_objEquiv (f : StructuredCategoryHom A B)
    (hf : IsStructuredCategoryIso f) :
    (ofIsStructuredCategoryIso f hf).objEquiv = f.objEquiv hf := by ext a; rfl

variable (A) in
/-- Identity `StructuredCategoryIso` on `A`. -/
@[expose] def refl : StructuredCategoryIso A A :=
  ⟨StructuredCategoryHom.id A, StructuredCategoryHom.id A,
    StructuredCategoryHom.id_comp _, StructuredCategoryHom.id_comp _⟩

/-- The forward morphism of `StructuredCategoryIso.refl A` is `StructuredCategoryHom.id A`. -/
@[simp, defeq, grind =] lemma refl_hom : (refl A).hom = StructuredCategoryHom.id A := rfl

/-- The inverse morphism of `StructuredCategoryIso.refl A` is `StructuredCategoryHom.id A`. -/
@[simp, defeq, grind =] lemma refl_inv : (refl A).inv = StructuredCategoryHom.id A := rfl

/-- The induced object equivalence of `StructuredCategoryIso.refl A` is `Equiv.refl A.Carrier`. -/
@[simp, grind =] lemma refl_objEquiv : (refl A).objEquiv = Equiv.refl A.Carrier := rfl

/-- Symmetric `StructuredCategoryIso` swapping `hom` and `inv`. -/
@[expose] def symm (e : StructuredCategoryIso A B) : StructuredCategoryIso B A :=
  ⟨e.inv, e.hom, e.inv_comp_hom, e.hom_comp_inv⟩

/-- The forward morphism of `e.symm` is `e.inv`. -/
@[simp, defeq, grind =] lemma symm_hom (e : StructuredCategoryIso A B) : e.symm.hom = e.inv := rfl

/-- The inverse morphism of `e.symm` is `e.hom`. -/
@[simp, defeq, grind =] lemma symm_inv (e : StructuredCategoryIso A B) : e.symm.inv = e.hom := rfl

/-- The induced object equivalence of `e.symm` is `e.objEquiv.symm`. -/
@[simp, grind =]
lemma symm_objEquiv (e : StructuredCategoryIso A B) : e.symm.objEquiv = e.objEquiv.symm := rfl

/-- The inverse morphism `e.inv` of a bundled `StructuredCategoryIso` is a strict isomorphism. -/
lemma inv_isIso (e : StructuredCategoryIso A B) : IsStructuredCategoryIso e.inv :=
  e.symm.hom_isIso

/-- Composition of `StructuredCategoryIso` bundles (`e₁` followed by `e₂`). -/
@[expose] def trans (e₁ : StructuredCategoryIso A B) (e₂ : StructuredCategoryIso B C) :
    StructuredCategoryIso A C :=
  ⟨e₁.hom.comp e₂.hom, e₂.inv.comp e₁.inv,
    by rw [e₁.hom.comp_assoc, ← e₂.hom.comp_assoc]; simp,
    by rw [e₂.inv.comp_assoc, ← e₁.inv.comp_assoc]; simp⟩

/-- The forward morphism of `e₁.trans e₂` is `e₁.hom.comp e₂.hom`. -/
@[simp, defeq, grind =] lemma trans_hom (e₁ : StructuredCategoryIso A B)
    (e₂ : StructuredCategoryIso B C) : (e₁.trans e₂).hom = e₁.hom.comp e₂.hom := rfl

/-- The inverse morphism of `e₁.trans e₂` is `e₂.inv.comp e₁.inv`. -/
@[simp, defeq, grind =] lemma trans_inv (e₁ : StructuredCategoryIso A B)
    (e₂ : StructuredCategoryIso B C) : (e₁.trans e₂).inv = e₂.inv.comp e₁.inv := rfl

/-- The induced object equivalence of `e₁.trans e₂` is `e₁.objEquiv.trans e₂.objEquiv`. -/
@[simp, grind =] lemma trans_objEquiv (e₁ : StructuredCategoryIso A B)
    (e₂ : StructuredCategoryIso B C) : (e₁.trans e₂).objEquiv = e₁.objEquiv.trans e₂.objEquiv := rfl

end StructuredCategoryIso

/-- The type of automorphisms (`StructuredCategoryAut A`) of an `X`-structured category `A`,
wrapping `StructuredCategoryIso A A` with group composition matching `Equiv.Perm A.Carrier`. -/
@[ext] structure StructuredCategoryAut {X : Type u₂} [Category.{v₂, u₂} X]
    (A : StructuredCategory.{u₁, v₂, u₂} X) where
  /-- The underlying bundled isomorphism `StructuredCategoryIso A A`. -/
  toIso : StructuredCategoryIso A A

namespace StructuredCategoryAut

variable {X : Type u₂} [Category.{v₂, u₂} X] {A : StructuredCategory.{u₁, v₂, u₂} X}

/-- Underlying forward structured-category morphism of an automorphism. -/
@[expose] def hom (g : StructuredCategoryAut A) : StructuredCategoryHom A A := g.toIso.hom

/-- The forward morphism of `StructuredCategoryAut.mk e` is `e.hom`. -/
@[simp, defeq, grind =] lemma mk_hom (e : StructuredCategoryIso A A) : (mk e).hom = e.hom := rfl

/-- Underlying inverse structured-category morphism of an automorphism. -/
@[expose] def inv (g : StructuredCategoryAut A) : StructuredCategoryHom A A := g.toIso.inv

/-- The inverse morphism of `StructuredCategoryAut.mk e` is `e.inv`. -/
@[simp, defeq, grind =] lemma mk_inv (e : StructuredCategoryIso A A) : (mk e).inv = e.inv := rfl

/-- Two automorphisms of `A` are equal when their forward morphisms are equal. -/
lemma ext_hom {g₁ g₂ : StructuredCategoryAut A} (h : g₁.hom = g₂.hom) : g₁ = g₂ :=
  StructuredCategoryAut.ext (StructuredCategoryIso.ext h)

/-- Identity automorphism of `A`. -/
instance instOne : One (StructuredCategoryAut A) := ⟨⟨StructuredCategoryIso.refl A⟩⟩

/-- Composition of automorphisms of `A` (`g₁ * g₂` applies `g₂` followed by `g₁`, matching
`Equiv.Perm A.Carrier`). -/
instance instMul : Mul (StructuredCategoryAut A) :=
  ⟨fun g₁ g₂ ↦ ⟨g₂.toIso.trans g₁.toIso⟩⟩

/-- Inverse automorphism of `A`. -/
instance instInv : Inv (StructuredCategoryAut A) := ⟨fun g ↦ ⟨g.toIso.symm⟩⟩

/-- The underlying bundled isomorphism of `(1 : StructuredCategoryAut A)` is `refl A`. -/
@[simp, defeq, grind =]
lemma one_toIso : (1 : StructuredCategoryAut A).toIso = StructuredCategoryIso.refl A := rfl

/-- The underlying bundled isomorphism of `g₁ * g₂` is `g₂.toIso.trans g₁.toIso`. -/
@[simp, defeq, grind =] lemma mul_toIso (g₁ g₂ : StructuredCategoryAut A) :
    (g₁ * g₂).toIso = g₂.toIso.trans g₁.toIso := rfl

/-- The underlying bundled isomorphism of `g⁻¹` is `g.toIso.symm`. -/
@[simp, defeq, grind =]
lemma inv_toIso (g : StructuredCategoryAut A) : g⁻¹.toIso = g.toIso.symm := rfl

/-- The forward morphism of `(1 : StructuredCategoryAut A)` is `StructuredCategoryHom.id A`. -/
@[simp, defeq, grind =]
lemma one_hom : (1 : StructuredCategoryAut A).hom = StructuredCategoryHom.id A := rfl

/-- The forward morphism of `g₁ * g₂` is `g₂.hom.comp g₁.hom`. -/
@[simp, defeq, grind =]
lemma mul_hom (g₁ g₂ : StructuredCategoryAut A) : (g₁ * g₂).hom = g₂.hom.comp g₁.hom := rfl

/-- The forward morphism of `g⁻¹` is `g.inv`. -/
@[simp, defeq, grind =] lemma inv_hom (g : StructuredCategoryAut A) : g⁻¹.hom = g.inv := rfl

/-- Automorphisms of an `X`-structured category `A` form a group under composition. -/
instance instGroup : Group (StructuredCategoryAut A) where
  one_mul g := ext_hom (by simp)
  mul_one g := ext_hom (by simp)
  mul_assoc g₁ g₂ g₃ := ext_hom (by simp [StructuredCategoryHom.comp_assoc])
  inv_mul_cancel g := ext_hom g.toIso.hom_comp_inv

end StructuredCategoryAut

/-- Small concrete category of preorders on a fixed carrier `α`. -/
@[ext] structure PreorderOn (α : Type u₁) where
  /-- The underlying `Preorder α` structure. -/
  toPreorder : Preorder α

/-- Order-dual involution on `PreorderOn α` reversing the preorder relation. -/
@[expose] def PreorderOn.dual {α : Type u₁} (P : PreorderOn α) : PreorderOn α :=
  ⟨{ le x y := P.toPreorder.le y x, lt x y := P.toPreorder.lt y x,
     le_refl := P.toPreorder.le_refl, le_trans _ _ _ h₁ h₂ := P.toPreorder.le_trans _ _ _ h₂ h₁,
     lt_iff_le_not_ge x y := P.toPreorder.lt_iff_le_not_ge y x }⟩

/-- The dual preorder `P.dual` relates `x` and `y` iff `P` relates `y` and `x`. -/
@[simp] lemma PreorderOn.dual_le_iff {α : Type u₁} (P : PreorderOn α) (x y : α) :
    P.dual.toPreorder.le x y ↔ P.toPreorder.le y x := Iff.rfl

/-- The strict dual preorder `P.dual` relates `x` and `y` iff `P` strictly relates `y` and `x`. -/
@[simp] lemma PreorderOn.dual_lt_iff {α : Type u₁} (P : PreorderOn α) (x y : α) :
    P.dual.toPreorder.lt x y ↔ P.toPreorder.lt y x := Iff.rfl

/-- Applying `PreorderOn.dual` twice recovers `P`. -/
@[simp, grind =] lemma PreorderOn.dual_dual {α : Type u₁} (P : PreorderOn α) : P.dual.dual = P := by
  ext x y; rfl

/-- Indiscrete preorder (`le _ _ := True`) on a type `α`. -/
@[expose] def PreorderOn.indiscrete (α : Type u₁) : PreorderOn α :=
  ⟨{ le _ _ := True, lt _ _ := False, le_refl _ := trivial,
     le_trans _ _ _ _ _ := trivial, lt_iff_le_not_ge _ _ := by simp }⟩

/-- Every pair `x, y : α` is related in `PreorderOn.indiscrete α`. -/
@[simp] lemma PreorderOn.indiscrete_le {α : Type u₁} (x y : α) :
    (PreorderOn.indiscrete α).toPreorder.le x y := trivial

/-- No pair `x, y : α` is strictly related in `PreorderOn.indiscrete α`. -/
@[simp] lemma PreorderOn.not_indiscrete_lt {α : Type u₁} (x y : α) :
    ¬ (PreorderOn.indiscrete α).toPreorder.lt x y := id

/-- Monotone maps `(α, P) → (α, Q)` between preorders on `α`. -/
@[expose] def PreorderOnHom {α : Type u₁} (P Q : PreorderOn α) : Type u₁ :=
  { f : α → α // ∀ x y, P.toPreorder.le x y → Q.toPreorder.le (f x) (f y) }

/-- `FunLike` coercion on `PreorderOnHom`. -/
instance instFunLikePreorderOnHom {α : Type u₁} (P Q : PreorderOn α) :
    FunLike (PreorderOnHom P Q) α α where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

/-- Pointwise extensionality for `PreorderOnHom`. -/
@[ext] lemma PreorderOnHom.ext {α : Type u₁} {P Q : PreorderOn α} {f g : PreorderOnHom P Q}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Small category structure on `PreorderOn α` with monotone maps as morphisms. -/
instance instSmallCategoryPreorderOn (α : Type u₁) : SmallCategory (PreorderOn α) where
  Hom := PreorderOnHom
  id _ := ⟨id, fun _ _ h ↦ h⟩
  comp f g := ⟨g.1 ∘ f.1, fun x y h ↦ g.2 (f x) (f y) (f.2 x y h)⟩

/-- `ConcreteCategory` structure on `PreorderOn α` with constant carrier `α`. -/
instance instConcreteCategoryPreorderOn (α : Type u₁) :
    ConcreteCategory (PreorderOn α) PreorderOnHom where
  hom f := f
  ofHom f := f

/-- Small concrete category of partial orders on a fixed carrier `α`. -/
@[ext] structure PartialOrderOn (α : Type u₁) where
  /-- The underlying `PartialOrder α` structure. -/
  toPartialOrder : PartialOrder α

/-- Small category structure on `PartialOrderOn α` with monotone maps as morphisms. -/
instance instSmallCategoryPartialOrderOn (α : Type u₁) :
    SmallCategory (PartialOrderOn α) where
  Hom P Q := PreorderOnHom ⟨P.toPartialOrder.toPreorder⟩ ⟨Q.toPartialOrder.toPreorder⟩
  id _ := ⟨id, fun _ _ h ↦ h⟩
  comp f g := ⟨g.1 ∘ f.1, fun x y h ↦ g.2 (f x) (f y) (f.2 x y h)⟩

/-- `ConcreteCategory` structure on `PartialOrderOn α` with constant carrier `α`. -/
instance instConcreteCategoryPartialOrderOn (α : Type u₁) :
    ConcreteCategory (PartialOrderOn α)
      (fun P Q ↦ PreorderOnHom ⟨P.toPartialOrder.toPreorder⟩ ⟨Q.toPartialOrder.toPreorder⟩) where
  hom f := f
  ofHom f := f

/-- `PreorderOn (Fin 3)` has distinct objects (standard linear order vs indiscrete preorder). -/
scoped instance instNontrivialPreorderOnFin3 : Nontrivial (PreorderOn (Fin 3)) :=
  ⟨⟨⟨inferInstance⟩, PreorderOn.indiscrete (Fin 3), fun h ↦
    absurd ((congrArg (fun P : PreorderOn (Fin 3) ↦ P.toPreorder.le 1 0) h).mpr trivial)
      (by decide)⟩⟩

/-- Discrete partial order (`le := Eq`) on a type `α`. -/
@[expose] def PartialOrderOn.discrete (α : Type u₁) : PartialOrderOn α :=
  ⟨{ le := Eq, lt _ _ := False, le_refl _ := rfl, le_trans _ _ _ h₁ h₂ := h₁.trans h₂,
     lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h, hn⟩ ↦ hn h.symm⟩, le_antisymm _ _ h _ := h }⟩

/-- Two elements `x, y : α` are related in `PartialOrderOn.discrete α` iff `x = y`. -/
@[simp] lemma PartialOrderOn.discrete_le_iff {α : Type u₁} (x y : α) :
    (PartialOrderOn.discrete α).toPartialOrder.le x y ↔ x = y := Iff.rfl

/-- No pair `x, y : α` is strictly related in `PartialOrderOn.discrete α`. -/
@[simp] lemma PartialOrderOn.not_discrete_lt {α : Type u₁} (x y : α) :
    ¬ (PartialOrderOn.discrete α).toPartialOrder.lt x y := id

/-- `PartialOrderOn (Fin 3)` has distinct objects (standard linear order vs discrete order). -/
scoped instance instNontrivialPartialOrderOnFin3 : Nontrivial (PartialOrderOn (Fin 3)) :=
  ⟨⟨⟨inferInstance⟩, PartialOrderOn.discrete (Fin 3), fun h ↦ by
    have heq : (0 : Fin 3) = 1 :=
      (congrArg (fun P : PartialOrderOn (Fin 3) ↦ P.toPartialOrder.le 0 1) h).mp (by decide)
    exact absurd heq (by decide)⟩⟩

/-- `PreorderOn α` bundled as a `(Type u₁)`-structured category via
`StructuredCategory.ofConcreteCategory`. -/
@[expose] def preorderOnStructuredCategory (α : Type u₁) :
    StructuredCategory.{u₁, u₁, u₁ + 1} (Type u₁) :=
  StructuredCategory.ofConcreteCategory (PreorderOn α)

/-- The carrier category of `preorderOnStructuredCategory α` is `PreorderOn α`. -/
@[simp, defeq, grind =] lemma preorderOnStructuredCategory_carrier (α : Type u₁) :
    (preorderOnStructuredCategory α).Carrier = PreorderOn α := rfl

/-- The structure functor of `preorderOnStructuredCategory α` is
`CategoryTheory.forget (PreorderOn α)`. -/
@[simp, defeq, grind =] lemma preorderOnStructuredCategory_functor (α : Type u₁) :
    (preorderOnStructuredCategory α).functor = forget (PreorderOn α) := rfl

/-- `PartialOrderOn α` bundled as a `(Type u₁)`-structured category via
`StructuredCategory.ofConcreteCategory`. -/
@[expose] def partialOrderOnStructuredCategory (α : Type u₁) :
    StructuredCategory.{u₁, u₁, u₁ + 1} (Type u₁) :=
  StructuredCategory.ofConcreteCategory (PartialOrderOn α)

/-- The carrier category of `partialOrderOnStructuredCategory α` is `PartialOrderOn α`. -/
@[simp, defeq, grind =] lemma partialOrderOnStructuredCategory_carrier (α : Type u₁) :
    (partialOrderOnStructuredCategory α).Carrier = PartialOrderOn α := rfl

/-- The structure functor of `partialOrderOnStructuredCategory α` is
`CategoryTheory.forget (PartialOrderOn α)`. -/
@[simp, defeq, grind =] lemma partialOrderOnStructuredCategory_functor (α : Type u₁) :
    (partialOrderOnStructuredCategory α).functor = forget (PartialOrderOn α) := rfl

/-- Canonical forgetful inclusion from `partialOrderOnStructuredCategory α` to
`preorderOnStructuredCategory α` forgetting antisymmetry. -/
@[expose] def partialToPreorderOnHom (α : Type u₁) :
    StructuredCategoryHom (partialOrderOnStructuredCategory α)
      (preorderOnStructuredCategory α) where
  functor := { obj P := ⟨P.toPartialOrder.toPreorder⟩, map f := f }
  natIso := Iso.refl _

/-- Object action `(partialToPreorderOnHom α).functor.obj P` forgets antisymmetry. -/
@[simp, defeq, grind =] lemma partialToPreorderOnHom_obj (α : Type u₁) (P : PartialOrderOn α) :
    (partialToPreorderOnHom α).functor.obj P = ⟨P.toPartialOrder.toPreorder⟩ := rfl

/-- Morphism action `(partialToPreorderOnHom α).functor.map f` leaves the underlying monotone map
unchanged. -/
@[simp, defeq, grind =] lemma partialToPreorderOnHom_map {α : Type u₁} {P Q : PartialOrderOn α}
    (f : P ⟶ Q) : (partialToPreorderOnHom α).functor.map f = f := rfl

/-- `partialToPreorderOnHom α` is an immersion of structured categories. -/
lemma isStructuredCategoryImmersion_partialToPreorderOnHom (α : Type u₁) :
    IsStructuredCategoryImmersion (partialToPreorderOnHom α) :=
  IsStructuredCategoryImmersion.of_faithful _ (inferInstanceAs (forget (PartialOrderOn α)).Faithful)
    fun _ _ h ↦ PartialOrderOn.ext (PartialOrder.ext fun x y ↦
      iff_of_eq (congrArg (fun R : PreorderOn α ↦ R.toPreorder.le x y) h))

/-- On `Fin 3`, `partialToPreorderOnHom (Fin 3)` omits the indiscrete preorder. -/
lemma not_surjective_partialToPreorderOnHom_fin3 :
    ¬ Function.Surjective (partialToPreorderOnHom (Fin 3)).functor.obj := by
  intro hsurj
  obtain ⟨P, hP⟩ := hsurj (PreorderOn.indiscrete (Fin 3))
  have h01 : P.toPartialOrder.le 0 1 :=
    (congrArg (fun R : PreorderOn (Fin 3) ↦ R.toPreorder.le 0 1) hP).mpr trivial
  have h10 : P.toPartialOrder.le 1 0 :=
    (congrArg (fun R : PreorderOn (Fin 3) ↦ R.toPreorder.le 1 0) hP).mpr trivial
  exact absurd (P.toPartialOrder.le_antisymm 0 1 h01 h10) (by decide)

/-- Order-duality endomorphism on `preorderOnStructuredCategory α` reversing every preorder while
keeping underlying maps fixed. -/
@[expose] def dualPreorderOnHom (α : Type u₁) :
    StructuredCategoryHom (preorderOnStructuredCategory α) (preorderOnStructuredCategory α) where
  functor := { obj P := P.dual, map f := ⟨f.1, fun x y h ↦ f.2 y x h⟩ }
  natIso := Iso.refl _

/-- Object action `(dualPreorderOnHom α).functor.obj P` returns `P.dual`. -/
@[simp, defeq, grind =] lemma dualPreorderOnHom_obj (α : Type u₁) (P : PreorderOn α) :
    (dualPreorderOnHom α).functor.obj P = P.dual := rfl

/-- Pointwise evaluation of `(dualPreorderOnHom α).functor.map f` leaves underlying values
unchanged. -/
lemma dualPreorderOnHom_map_apply {α : Type u₁} {P Q : PreorderOn α} (f : P ⟶ Q) (x : α) :
    ConcreteCategory.hom (C := PreorderOn α) (X := P.dual) (Y := Q.dual)
      ((dualPreorderOnHom α).functor.map f) x = f x :=
  rfl

/-- Order duality on `preorderOnStructuredCategory α` is strictly involutive. -/
@[simp, grind =] lemma dualPreorderOnHom_comp_self (α : Type u₁) :
    (dualPreorderOnHom α).comp (dualPreorderOnHom α) =
      StructuredCategoryHom.id (preorderOnStructuredCategory α) := by
  refine StructuredCategoryHom.ext_of_natIso (Functor.ext PreorderOn.dual_dual fun P Q f ↦ ?_)
    fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rcases P with ⟨⟨⟩⟩; rcases Q with ⟨⟨⟩⟩; rfl

/-- Bundled involutive `StructuredCategoryIso` on `preorderOnStructuredCategory α` induced by
`dualPreorderOnHom α`. -/
@[expose] def dualPreorderOnIso (α : Type u₁) :
    StructuredCategoryIso (preorderOnStructuredCategory α) (preorderOnStructuredCategory α) :=
  ⟨dualPreorderOnHom α, dualPreorderOnHom α,
    dualPreorderOnHom_comp_self α, dualPreorderOnHom_comp_self α⟩

/-- The forward morphism of `dualPreorderOnIso α` is `dualPreorderOnHom α`. -/
@[simp, defeq, grind =]
lemma dualPreorderOnIso_hom (α : Type u₁) : (dualPreorderOnIso α).hom = dualPreorderOnHom α := rfl

/-- The inverse morphism of `dualPreorderOnIso α` is `dualPreorderOnHom α`. -/
@[simp, defeq, grind =]
lemma dualPreorderOnIso_inv (α : Type u₁) : (dualPreorderOnIso α).inv = dualPreorderOnHom α := rfl

/-- `dualPreorderOnHom α` is a strict isomorphism of structured categories. -/
lemma isStructuredCategoryIso_dualPreorderOnHom (α : Type u₁) :
    IsStructuredCategoryIso (dualPreorderOnHom α) :=
  (dualPreorderOnIso α).hom_isIso

/-- On `Fin 3`, `dualPreorderOnHom (Fin 3)` is distinct from the identity morphism. -/
lemma dualPreorderOnHom_fin3_ne_id :
    dualPreorderOnHom (Fin 3) ≠
      StructuredCategoryHom.id (preorderOnStructuredCategory (Fin 3)) := by
  intro h
  have hobj := congrArg (fun k ↦ k.functor.obj (⟨inferInstance⟩ : PreorderOn (Fin 3))) h
  have hle : (1 : Fin 3) ≤ 0 :=
    (congrArg (fun P : PreorderOn (Fin 3) ↦ P.toPreorder.le 0 1) hobj).mpr
      (by decide : (0 : Fin 3) ≤ 1)
  exact absurd hle (by decide)

/-- Non-identity automorphism of `preorderOnStructuredCategory (Fin 3)` induced by order
duality. -/
@[expose] def dualPreorderOnAut : StructuredCategoryAut (preorderOnStructuredCategory (Fin 3)) :=
  ⟨dualPreorderOnIso (Fin 3)⟩

/-- The underlying bundled isomorphism of `dualPreorderOnAut` is `dualPreorderOnIso (Fin 3)`. -/
@[simp, defeq, grind =]
lemma dualPreorderOnAut_toIso : dualPreorderOnAut.toIso = dualPreorderOnIso (Fin 3) := rfl

/-- The forward morphism of `dualPreorderOnAut` is `dualPreorderOnHom (Fin 3)`. -/
@[simp, defeq, grind =]
lemma dualPreorderOnAut_hom : dualPreorderOnAut.hom = dualPreorderOnHom (Fin 3) := rfl

/-- Collapse endomorphism on `preorderOnStructuredCategory α` sending every preorder to the
indiscrete preorder while preserving underlying maps. -/
@[expose] def collapsePreorderOnHom (α : Type u₁) :
    StructuredCategoryHom (preorderOnStructuredCategory α) (preorderOnStructuredCategory α) where
  functor := { obj _ := PreorderOn.indiscrete α, map f := ⟨f.1, fun _ _ _ ↦ trivial⟩ }
  natIso := Iso.refl _

/-- Object action `(collapsePreorderOnHom α).functor.obj P` returns `PreorderOn.indiscrete α`. -/
@[simp, defeq, grind =] lemma collapsePreorderOnHom_obj (α : Type u₁) (P : PreorderOn α) :
    (collapsePreorderOnHom α).functor.obj P = PreorderOn.indiscrete α := rfl

/-- Pointwise evaluation of `(collapsePreorderOnHom α).functor.map f` leaves underlying values
unchanged. -/
lemma collapsePreorderOnHom_map_apply {α : Type u₁} {P Q : PreorderOn α} (f : P ⟶ Q) (x : α) :
    ConcreteCategory.hom (C := PreorderOn α)
      (X := PreorderOn.indiscrete α) (Y := PreorderOn.indiscrete α)
      ((collapsePreorderOnHom α).functor.map f) x = f x :=
  rfl

private def uliftFin3PreorderOn : PreorderOn (ULift.{u₁} (Fin 3)) :=
  ⟨Preorder.lift ULift.down⟩

private def uliftFin3PartialOrderOn : PartialOrderOn (ULift.{u₁} (Fin 3)) :=
  ⟨PartialOrder.lift ULift.down ULift.down_injective⟩

private lemma nontrivial_preorderOn_ulift_fin3 :
    Nontrivial (PreorderOn (ULift.{u₁} (Fin 3))) :=
  ⟨⟨uliftFin3PreorderOn.{u₁}, PreorderOn.indiscrete (ULift.{u₁} (Fin 3)), fun h ↦
    absurd ((congrArg (fun P : PreorderOn (ULift.{u₁} (Fin 3)) ↦
      P.toPreorder.le (ULift.up 1) (ULift.up 0)) h).mpr trivial) (by decide : ¬ (1 : Fin 3) ≤ 0)⟩⟩

private lemma nontrivial_partialOrderOn_ulift_fin3 :
    Nontrivial (PartialOrderOn (ULift.{u₁} (Fin 3))) :=
  ⟨⟨uliftFin3PartialOrderOn.{u₁}, PartialOrderOn.discrete (ULift.{u₁} (Fin 3)), fun h ↦ by
    have heq : ULift.up (0 : Fin 3) = ULift.up (1 : Fin 3) :=
      (congrArg (fun P : PartialOrderOn (ULift.{u₁} (Fin 3)) ↦
        P.toPartialOrder.le (ULift.up 0) (ULift.up 1)) h).mp (by decide : (0 : Fin 3) ≤ 1)
    exact absurd (congrArg ULift.down heq) (by decide)⟩⟩

private lemma dualPreorderOnHom_ulift_fin3_ne_id :
    dualPreorderOnHom (ULift.{u₁} (Fin 3)) ≠
      StructuredCategoryHom.id (preorderOnStructuredCategory (ULift.{u₁} (Fin 3))) := by
  intro h
  have hobj := congrArg (fun k ↦ k.functor.obj uliftFin3PreorderOn.{u₁}) h
  have hle : (1 : Fin 3) ≤ 0 :=
    (congrArg (fun P : PreorderOn (ULift.{u₁} (Fin 3)) ↦
      P.toPreorder.le (ULift.up 0) (ULift.up 1)) hobj).mpr (by decide : (0 : Fin 3) ≤ 1)
  exact absurd hle (by decide)

/-- Genuine non-surjective immersion witness: `partialToPreorderOnHom (ULift.{u₁} (Fin 3))` is an
immersion between nontrivial non-discrete structured categories over `Type u₁` that is not
surjective on objects. -/
theorem exists_isStructuredCategoryImmersion :
    ∃ (A B : StructuredCategory.{u₁, u₁, u₁ + 1} (Type u₁)) (_ : Nontrivial A.Carrier)
      (_ : Nontrivial B.Carrier) (f : StructuredCategoryHom A B)
      (_ : ¬ Function.Surjective f.functor.obj), IsStructuredCategoryImmersion f := by
  refine ⟨partialOrderOnStructuredCategory (ULift.{u₁} (Fin 3)),
    preorderOnStructuredCategory (ULift.{u₁} (Fin 3)),
    nontrivial_partialOrderOn_ulift_fin3, nontrivial_preorderOn_ulift_fin3,
    partialToPreorderOnHom (ULift.{u₁} (Fin 3)), ?_,
    isStructuredCategoryImmersion_partialToPreorderOnHom (ULift.{u₁} (Fin 3))⟩
  intro hsurj
  obtain ⟨P, hP⟩ := hsurj (PreorderOn.indiscrete (ULift.{u₁} (Fin 3)))
  have h01 : P.toPartialOrder.le (ULift.up 0) (ULift.up 1) :=
    (congrArg (fun R : PreorderOn (ULift.{u₁} (Fin 3)) ↦
      R.toPreorder.le (ULift.up 0) (ULift.up 1)) hP).mpr trivial
  have h10 : P.toPartialOrder.le (ULift.up 1) (ULift.up 0) :=
    (congrArg (fun R : PreorderOn (ULift.{u₁} (Fin 3)) ↦
      R.toPreorder.le (ULift.up 1) (ULift.up 0)) hP).mpr trivial
  exact absurd (congrArg ULift.down (P.toPartialOrder.le_antisymm _ _ h01 h10)) (by decide)

/-- Non-tautology witness for `IsStructuredCategoryImmersion`: `collapsePreorderOnHom (Fin 3)`
collapses distinct preorders and is therefore not an immersion. -/
theorem not_isStructuredCategoryImmersion_collapse :
    ¬ IsStructuredCategoryImmersion (collapsePreorderOnHom (Fin 3)) := by
  intro hf
  have h : (⟨inferInstance⟩ : PreorderOn (Fin 3)) = (⟨inferInstance⟩ : PreorderOn (Fin 3)).dual :=
    hf.1 rfl
  have hle : (1 : Fin 3) ≤ 0 :=
    (congrArg (fun P : PreorderOn (Fin 3) ↦ P.toPreorder.le 0 1) h).mp (by decide)
  exact absurd hle (by decide)

/-- Non-tautology witness showing that not every immersion is a strict isomorphism:
`partialToPreorderOnHom (Fin 3)` is not a strict isomorphism. -/
theorem not_isStructuredCategoryIso_partialToPreorderOnHom :
    ¬ IsStructuredCategoryIso (partialToPreorderOnHom (Fin 3)) :=
  fun hf ↦ not_surjective_partialToPreorderOnHom_fin3 hf.1.2

/-- Genuine non-identity strict isomorphism witness: `dualPreorderOnHom (ULift.{u₁} (Fin 3))` is a
non-identity strict isomorphism on `preorderOnStructuredCategory (ULift.{u₁} (Fin 3))`. -/
theorem exists_isStructuredCategoryIso :
    ∃ (A : StructuredCategory.{u₁, u₁, u₁ + 1} (Type u₁)) (_ : Nontrivial A.Carrier)
      (f : StructuredCategoryHom A A) (_ : f ≠ StructuredCategoryHom.id A),
      IsStructuredCategoryIso f :=
  ⟨preorderOnStructuredCategory (ULift.{u₁} (Fin 3)), nontrivial_preorderOn_ulift_fin3,
    dualPreorderOnHom (ULift.{u₁} (Fin 3)), dualPreorderOnHom_ulift_fin3_ne_id,
    isStructuredCategoryIso_dualPreorderOnHom (ULift.{u₁} (Fin 3))⟩

/-- Genuine non-identity bundled isomorphism and nontrivial automorphism group witness on
`preorderOnStructuredCategory (ULift.{u₁} (Fin 3))`. -/
theorem exists_structuredCategoryIso_ne_refl :
    ∃ (A : StructuredCategory.{u₁, u₁, u₁ + 1} (Type u₁)) (_ : Nontrivial A.Carrier)
      (_ : Nontrivial (StructuredCategoryAut A)) (e : StructuredCategoryIso A A),
      e ≠ StructuredCategoryIso.refl A :=
  ⟨preorderOnStructuredCategory (ULift.{u₁} (Fin 3)), nontrivial_preorderOn_ulift_fin3,
    ⟨⟨⟨dualPreorderOnIso (ULift.{u₁} (Fin 3))⟩, 1,
      fun h ↦ dualPreorderOnHom_ulift_fin3_ne_id (congrArg StructuredCategoryAut.hom h)⟩⟩,
    dualPreorderOnIso (ULift.{u₁} (Fin 3)),
    fun h ↦ dualPreorderOnHom_ulift_fin3_ne_id (congrArg StructuredCategoryIso.hom h)⟩

end PaperLib.CategoryTheory
