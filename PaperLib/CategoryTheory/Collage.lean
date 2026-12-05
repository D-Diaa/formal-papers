/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Products.Basic

import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Collage of a Profunctor and Span Mapping Cylinder

Given small categories `A`, `B` and a profunctor `P : Aᵒᵖ × B ⥤ Type u`, this module builds
the collage category `CategoryTheory.Collage P`, its two-sided category of elements
`CategoryTheory.Collage.Elements P`, and the span mapping cylinder `CategoryTheory.SpanCyl s t`
(with halves `SpanCylLeft s` and `SpanCylRight t`).

We prove the nerve pushout decomposition
`nerve (SpanCyl s t) ≅ nerve (SpanCylLeft s) ⊔_{nerve E} nerve (SpanCylRight t)` along
monomorphisms, the reflective adjunctions `SpanCylLeft.retract s ⊣ SpanCylLeft.inclLeft s` and
`SpanCylRight.retract t ⊣ SpanCylRight.inclRight t`, and the comma-category identifications for
`Collage.fromSpanCyl P : SpanCyl (Elements.projLeft P) (Elements.projRight P) ⥤ Collage P`.

## Main declarations

- `CategoryTheory.Collage`, `CategoryTheory.Collage.inclLeft`, `CategoryTheory.Collage.inclRight`.
- `CategoryTheory.Collage.Elements`, `Elements.projLeft`, `Elements.projRight`.
- `CategoryTheory.SpanCyl`, `CategoryTheory.SpanCylLeft`, `CategoryTheory.SpanCylRight`,
  `SpanCylLeft.retractAdjInclLeft`, `SpanCylRight.retractAdjInclRight`.
- `CategoryTheory.isPushout_nerve_spanCyl`.
- `CategoryTheory.Collage.fromSpanCyl`, `Collage.fromSpanCylStructuredArrowInrInitial`,
  `Collage.structuredArrowInlEquivSpanCyl`, `Collage.commaSpanRightSectionAdj`.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe v u

namespace CategoryTheory

/-! ### Profunctor Action Helpers -/

section ProfunctorHelpers

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

private lemma profunctor_map_id (P : Aᵒᵖ × B ⥤ Type u) {a : A} {b : B}
    (x : P.obj (op a, b)) :
    P.map ((𝟙 (op a), 𝟙 b) : (op a, b) ⟶ (op a, b)) x = x := by
  have h : ((𝟙 (op a), 𝟙 b) : (op a, b) ⟶ (op a, b)) = 𝟙 (op a, b) := rfl
  rw [h, P.map_id]; rfl

private lemma profunctor_map_left_comp (P : Aᵒᵖ × B ⥤ Type u) {a₁ a₂ a₃ : A} {b : B}
    (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (x : P.obj (op a₃, b)) :
    P.map (((f ≫ g).op, 𝟙 b) : (op a₃, b) ⟶ (op a₁, b)) x =
      P.map ((f.op, 𝟙 b) : (op a₂, b) ⟶ (op a₁, b))
        (P.map ((g.op, 𝟙 b) : (op a₃, b) ⟶ (op a₂, b)) x) := by
  let φ₁ : (op a₃, b) ⟶ (op a₂, b) := (g.op, 𝟙 b)
  let φ₂ : (op a₂, b) ⟶ (op a₁, b) := (f.op, 𝟙 b)
  have hc : (((f ≫ g).op, 𝟙 b) : (op a₃, b) ⟶ (op a₁, b)) = φ₁ ≫ φ₂ := by
    ext <;> simp [φ₁, φ₂]
  rw [hc, P.map_comp]; rfl

private lemma profunctor_map_right_comp (P : Aᵒᵖ × B ⥤ Type u) {a : A} {b₁ b₂ b₃ : B}
    (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) (x : P.obj (op a, b₁)) :
    P.map ((𝟙 (op a), g ≫ h) : (op a, b₁) ⟶ (op a, b₃)) x =
      P.map ((𝟙 (op a), h) : (op a, b₂) ⟶ (op a, b₃))
        (P.map ((𝟙 (op a), g) : (op a, b₁) ⟶ (op a, b₂)) x) := by
  let ψ₁ : (op a, b₁) ⟶ (op a, b₂) := (𝟙 (op a), g)
  let ψ₂ : (op a, b₂) ⟶ (op a, b₃) := (𝟙 (op a), h)
  have hc : ((𝟙 (op a), g ≫ h) : (op a, b₁) ⟶ (op a, b₃)) = ψ₁ ≫ ψ₂ := by
    ext <;> simp [ψ₁, ψ₂]
  rw [hc, P.map_comp]; rfl

private lemma profunctor_map_comm (P : Aᵒᵖ × B ⥤ Type u) {a₁ a₂ : A} {b₁ b₂ : B}
    (f : a₁ ⟶ a₂) (h : b₁ ⟶ b₂) (x : P.obj (op a₂, b₁)) :
    P.map ((𝟙 (op a₁), h) : (op a₁, b₁) ⟶ (op a₁, b₂))
        (P.map ((f.op, 𝟙 b₁) : (op a₂, b₁) ⟶ (op a₁, b₁)) x) =
      P.map ((f.op, 𝟙 b₂) : (op a₂, b₂) ⟶ (op a₁, b₂))
        (P.map ((𝟙 (op a₂), h) : (op a₂, b₁) ⟶ (op a₂, b₂)) x) := by
  let φ₁ : (op a₂, b₁) ⟶ (op a₁, b₁) := (f.op, 𝟙 b₁)
  let ψ₁ : (op a₁, b₁) ⟶ (op a₁, b₂) := (𝟙 (op a₁), h)
  let ψ₂ : (op a₂, b₁) ⟶ (op a₂, b₂) := (𝟙 (op a₂), h)
  let φ₂ : (op a₂, b₂) ⟶ (op a₁, b₂) := (f.op, 𝟙 b₂)
  have h1 : φ₁ ≫ ψ₁ = ψ₂ ≫ φ₂ := by ext <;> simp [φ₁, ψ₁, ψ₂, φ₂]
  have h2 := congrFun (congrArg (fun k ↦ (P.map k : _ → _)) h1) x
  simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using h2
end ProfunctorHelpers

/-! ### Collage of a Profunctor -/

section Collage

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

/-- The collage category of `P : Aᵒᵖ × B ⥤ Type u`, with objects `A ⊔ B`, internal
morphisms from `A` and `B`, heteromorphisms `inl a ⟶ inr b` given by `P.obj (op a, b)`, and no
morphisms from `B` to `A`. -/
inductive Collage (P : Aᵒᵖ × B ⥤ Type u) : Type u
  | inl : A → Collage P
  | inr : B → Collage P

namespace Collage

variable {P : Aᵒᵖ × B ⥤ Type u}

/-- Morphisms in `Collage P`. -/
@[reducible] def Hom (P : Aᵒᵖ × B ⥤ Type u) : Collage P → Collage P → Type u
  | .inl a, .inl a' => a ⟶ a'
  | .inr b, .inr b' => b ⟶ b'
  | .inl a, .inr b => P.obj (op a, b)
  | .inr _, .inl _ => PEmpty

/-- Identity morphisms in `Collage P`. -/
@[reducible] def id (P : Aᵒᵖ × B ⥤ Type u) : (X : Collage P) → Hom P X X
  | .inl a => 𝟙 a | .inr b => 𝟙 b

/-- Composition of morphisms in `Collage P`. -/
@[reducible] def comp (P : Aᵒᵖ × B ⥤ Type u) :
    {X Y Z : Collage P} → Hom P X Y → Hom P Y Z → Hom P X Z
  | .inl _, .inl _, .inl _, f, g => f ≫ g
  | .inr _, .inr _, .inr _, f, g => f ≫ g
  | .inl _, .inl _, .inr b, α, x => P.map ((α.op, 𝟙 b) : (op _, b) ⟶ (op _, b)) x
  | .inl a, .inr _, .inr _, x, β => P.map ((𝟙 (op a), β) : (op a, _) ⟶ (op a, _)) x
  | .inl _, .inr _, .inl _, _, g => PEmpty.elim g
  | .inr _, .inl _, _, f, _ => PEmpty.elim f
  | .inr _, .inr _, .inl _, _, g => PEmpty.elim g

instance instSmallCategory : SmallCategory (Collage P) where
  Hom := Hom P
  id := id P
  comp := comp P
  id_comp {X Y} f := by
    cases X <;> cases Y
    · exact Category.id_comp f
    · exact profunctor_map_id P f
    · exact PEmpty.elim f
    · exact Category.id_comp f
  comp_id {X Y} f := by
    cases X <;> cases Y
    · exact Category.comp_id f
    · exact profunctor_map_id P f
    · exact PEmpty.elim f
    · exact Category.comp_id f
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z
    all_goals first
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
      | exact Category.assoc f g h | exact profunctor_map_left_comp P f g h
      | exact profunctor_map_comm P f h g | exact (profunctor_map_right_comp P g h f).symm

@[simp] lemma id_inl (a : A) : 𝟙 (Collage.inl (P := P) a) = 𝟙 a := rfl

@[simp] lemma id_inr (b : B) : 𝟙 (Collage.inr (P := P) b) = 𝟙 b := rfl

@[simp] lemma inl_comp_inl {a a' a'' : A} (f : a ⟶ a') (g : a' ⟶ a'') :
    CategoryStruct.comp (X := Collage.inl (P := P) a) (Y := Collage.inl a')
      (Z := Collage.inl a'') f g = f ≫ g := rfl

@[simp] lemma inr_comp_inr {b b' b'' : B} (f : b ⟶ b') (g : b' ⟶ b'') :
    CategoryStruct.comp (X := Collage.inr (P := P) b) (Y := Collage.inr b')
      (Z := Collage.inr b'') f g = f ≫ g := rfl

@[simp] lemma inl_comp_inr {a' a : A} {b : B} (α : a' ⟶ a) (x : P.obj (op a, b)) :
    CategoryStruct.comp (X := Collage.inl (P := P) a') (Y := Collage.inl a)
      (Z := Collage.inr b) α x = P.map ((α.op, 𝟙 b) : (op a, b) ⟶ (op a', b)) x := rfl

@[simp] lemma mixed_comp_inr {a : A} {b b' : B} (x : P.obj (op a, b)) (β : b ⟶ b') :
    CategoryStruct.comp (X := Collage.inl (P := P) a) (Y := Collage.inr b)
      (Z := Collage.inr b') x β = P.map ((𝟙 (op a), β) : (op a, b) ⟶ (op a, b')) x := rfl

lemma isEmpty_hom_inr_inl (b : B) (a : A) :
    IsEmpty (Collage.inr (P := P) b ⟶ Collage.inl a) := ⟨PEmpty.elim⟩

/-- The canonical full inclusion of `A` into `Collage P`. -/
@[simps] def inclLeft (P : Aᵒᵖ × B ⥤ Type u) : A ⥤ Collage P where obj := .inl; map f := f

/-- The canonical full inclusion of `B` into `Collage P`. -/
@[simps] def inclRight (P : Aᵒᵖ × B ⥤ Type u) : B ⥤ Collage P where obj := .inr; map f := f

instance instFullInclLeft (P : Aᵒᵖ × B ⥤ Type u) : (inclLeft P).Full where
  map_surjective f := ⟨f, rfl⟩

instance instFaithfulInclLeft (P : Aᵒᵖ × B ⥤ Type u) : (inclLeft P).Faithful where
  map_injective h := h

instance instFullInclRight (P : Aᵒᵖ × B ⥤ Type u) : (inclRight P).Full where
  map_surjective f := ⟨f, rfl⟩

instance instFaithfulInclRight (P : Aᵒᵖ × B ⥤ Type u) : (inclRight P).Faithful where
  map_injective h := h

/-! ### Two-Sided Category of Elements -/

/-- The two-sided category of elements `El(P)` of a profunctor `P : Aᵒᵖ × B ⥤ Type u`, with
objects `(a, b, x)` where `x : P.obj (op a, b)`. -/
@[ext]
structure Elements (P : Aᵒᵖ × B ⥤ Type u) : Type u where
  /-- The object of `A`. -/
  left : A
  /-- The object of `B`. -/
  right : B
  /-- The element of `P(left, right)`. -/
  elem : P.obj (op left, right)

namespace Elements

/-- A morphism `(a, b, x) ⟶ (a', b', x')` in `Elements P` consists of `α : a ⟶ a'` and
`β : b ⟶ b'` satisfying `P(α, 𝟙 b') x' = P(𝟙 a, β) x`. -/
@[ext]
structure Hom (e e' : Elements P) : Type u where
  /-- The morphism in `A`. -/
  left : e.left ⟶ e'.left
  /-- The morphism in `B`. -/
  right : e.right ⟶ e'.right
  /-- The compatibility condition `x' ∘ α = β ∘ x`. -/
  comm :
    P.map ((left.op, 𝟙 e'.right) : (op e'.left, e'.right) ⟶ (op e.left, e'.right)) e'.elem =
      P.map ((𝟙 (op e.left), right) : (op e.left, e.right) ⟶ (op e.left, e'.right)) e.elem

instance instSmallCategory : SmallCategory (Elements P) where
  Hom := Elements.Hom
  id e := { left := 𝟙 e.left, right := 𝟙 e.right, comm := rfl }
  comp {e₁ e₂ e₃} f g :=
    { left := f.left ≫ g.left
      right := f.right ≫ g.right
      comm := by
        rw [profunctor_map_left_comp P f.left g.left e₃.elem, g.comm,
          ← profunctor_map_comm P f.left g.right e₂.elem, f.comm,
          ← profunctor_map_right_comp P f.right g.right e₁.elem] }
  id_comp _ := by ext <;> simp
  comp_id _ := by ext <;> simp
  assoc _ _ _ := by ext <;> simp

@[simp] lemma id_left (e : Elements P) : (𝟙 e : e ⟶ e).left = 𝟙 e.left := rfl

@[simp] lemma id_right (e : Elements P) : (𝟙 e : e ⟶ e).right = 𝟙 e.right := rfl

@[simp] lemma comp_left {e₁ e₂ e₃ : Elements P} (f : e₁ ⟶ e₂) (g : e₂ ⟶ e₃) :
    (f ≫ g).left = f.left ≫ g.left := rfl

@[simp] lemma comp_right {e₁ e₂ e₃ : Elements P} (f : e₁ ⟶ e₂) (g : e₂ ⟶ e₃) :
    (f ≫ g).right = f.right ≫ g.right := rfl

/-- The left projection `Elements P ⥤ A`. -/
@[simps] def projLeft (P : Aᵒᵖ × B ⥤ Type u) : Elements P ⥤ A where
  obj e := e.left
  map f := f.left

/-- The right projection `Elements P ⥤ B`. -/
@[simps] def projRight (P : Aᵒᵖ × B ⥤ Type u) : Elements P ⥤ B where
  obj e := e.right
  map f := f.right
end Elements
end Collage
end Collage

/-! ### Span Mapping Cylinder (`SpanCyl`, `SpanCylLeft`, `SpanCylRight`) -/

section SpanCyl

variable {A B E : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} E]

/-- The Grothendieck construction (mapping cylinder) `Cyl(s, t)` of a span `A ⟵[s] E ⟶[t] B`. -/
inductive SpanCyl (s : E ⥤ A) (t : E ⥤ B) : Type u
  | inl : A → SpanCyl s t
  | inm : E → SpanCyl s t
  | inr : B → SpanCyl s t

namespace SpanCyl

variable {s : E ⥤ A} {t : E ⥤ B}

/-- Morphisms in `SpanCyl s t`. -/
@[reducible] def Hom (s : E ⥤ A) (t : E ⥤ B) : SpanCyl s t → SpanCyl s t → Type v
  | .inl a, .inl a' => a ⟶ a'
  | .inm e, .inm e' => e ⟶ e'
  | .inr b, .inr b' => b ⟶ b'
  | .inm e, .inl a => s.obj e ⟶ a
  | .inm e, .inr b => t.obj e ⟶ b
  | .inl _, .inm _ | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inm _ => PEmpty

/-- Identity morphisms in `SpanCyl s t`. -/
@[reducible] def id (s : E ⥤ A) (t : E ⥤ B) : (X : SpanCyl s t) → Hom s t X X
  | .inl a => 𝟙 a | .inm e => 𝟙 e | .inr b => 𝟙 b

/-- Composition in `SpanCyl s t`. -/
@[reducible] def comp (s : E ⥤ A) (t : E ⥤ B) :
    {X Y Z : SpanCyl s t} → Hom s t X Y → Hom s t Y Z → Hom s t X Z
  | .inl _, .inl _, .inl _, f, g => f ≫ g
  | .inm _, .inm _, .inm _, f, g => f ≫ g
  | .inr _, .inr _, .inr _, f, g => f ≫ g
  | .inm _, .inm _, .inl _, f, g => s.map f ≫ g
  | .inm _, .inl _, .inl _, f, g => f ≫ g
  | .inm _, .inm _, .inr _, f, g => t.map f ≫ g
  | .inm _, .inr _, .inr _, f, g => f ≫ g
  | .inl _, .inl _, .inm _, _, g | .inl _, .inl _, .inr _, _, g
  | .inm _, .inl _, .inm _, _, g | .inm _, .inl _, .inr _, _, g
  | .inm _, .inr _, .inl _, _, g | .inm _, .inr _, .inm _, _, g
  | .inr _, .inr _, .inl _, _, g | .inr _, .inr _, .inm _, _, g => PEmpty.elim g
  | .inl _, .inm _, _, f, _ | .inl _, .inr _, _, f, _
  | .inr _, .inl _, _, f, _ | .inr _, .inm _, _, f, _ => PEmpty.elim f

instance instCategory : Category.{v} (SpanCyl s t) where
  Hom := Hom s t
  id := id s t
  comp := comp s t
  id_comp {X Y} f := by
    cases X <;> cases Y
    all_goals first
      | exact PEmpty.elim f | exact Category.id_comp f
      | (change s.map (𝟙 _) ≫ f = f; simp) | (change t.map (𝟙 _) ≫ f = f; simp)
  comp_id {X Y} f := by
    cases X <;> cases Y
    all_goals first | exact PEmpty.elim f | exact Category.comp_id f
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z
    all_goals first
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
      | exact Category.assoc f g h
      | (change s.map (f ≫ g) ≫ h = s.map f ≫ (s.map g ≫ h); simp)
      | (change t.map (f ≫ g) ≫ h = t.map f ≫ (t.map g ≫ h); simp)
      | (change (s.map f ≫ g) ≫ h = s.map f ≫ (g ≫ h); simp)
      | (change (t.map f ≫ g) ≫ h = t.map f ≫ (g ≫ h); simp)

/-- Inclusion of `A` into `SpanCyl s t`. -/
@[simps] def inclLeft (s : E ⥤ A) (t : E ⥤ B) : A ⥤ SpanCyl s t where obj := .inl; map f := f

/-- Inclusion of `E` into `SpanCyl s t`. -/
@[simps] def inclMid (s : E ⥤ A) (t : E ⥤ B) : E ⥤ SpanCyl s t where obj := .inm; map f := f

/-- Inclusion of `B` into `SpanCyl s t`. -/
@[simps] def inclRight (s : E ⥤ A) (t : E ⥤ B) : B ⥤ SpanCyl s t where obj := .inr; map f := f
end SpanCyl

/-- The left mapping-cylinder half `Cyl(s)` with objects `A ⊔ E` and cross morphisms
`inm e ⟶ inl a` given by `s.obj e ⟶ a`. -/
inductive SpanCylLeft (s : E ⥤ A) : Type u
  | inl : A → SpanCylLeft s
  | inm : E → SpanCylLeft s

namespace SpanCylLeft

variable {s : E ⥤ A}

/-- Morphisms in `SpanCylLeft s`. -/
@[reducible] def Hom (s : E ⥤ A) : SpanCylLeft s → SpanCylLeft s → Type v
  | .inl a, .inl a' => a ⟶ a'
  | .inm e, .inm e' => e ⟶ e'
  | .inm e, .inl a => s.obj e ⟶ a
  | .inl _, .inm _ => PEmpty

/-- Identity morphisms in `SpanCylLeft s`. -/
@[reducible] def id (s : E ⥤ A) : (X : SpanCylLeft s) → Hom s X X
  | .inl a => 𝟙 a | .inm e => 𝟙 e

/-- Composition in `SpanCylLeft s`. -/
@[reducible] def comp (s : E ⥤ A) :
    {X Y Z : SpanCylLeft s} → Hom s X Y → Hom s Y Z → Hom s X Z
  | .inl _, .inl _, .inl _, f, g => f ≫ g
  | .inm _, .inm _, .inm _, f, g => f ≫ g
  | .inm _, .inm _, .inl _, f, g => s.map f ≫ g
  | .inm _, .inl _, .inl _, f, g => f ≫ g
  | .inl _, .inl _, .inm _, _, g | .inm _, .inl _, .inm _, _, g => PEmpty.elim g
  | .inl _, .inm _, _, f, _ => PEmpty.elim f

instance instCategory : Category.{v} (SpanCylLeft s) where
  Hom := Hom s
  id := id s
  comp := comp s
  id_comp {X Y} f := by
    cases X <;> cases Y
    all_goals first
      | exact PEmpty.elim f | exact Category.id_comp f | (change s.map (𝟙 _) ≫ f = f; simp)
  comp_id {X Y} f := by
    cases X <;> cases Y
    all_goals first | exact PEmpty.elim f | exact Category.comp_id f
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z
    all_goals first
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
      | exact Category.assoc f g h
      | (change s.map (f ≫ g) ≫ h = s.map f ≫ (s.map g ≫ h); simp)
      | (change (s.map f ≫ g) ≫ h = s.map f ≫ (g ≫ h); simp)

/-- Inclusion of `A` into `SpanCylLeft s`. -/
@[simps] def inclLeft (s : E ⥤ A) : A ⥤ SpanCylLeft s where obj := .inl; map f := f

/-- Inclusion of `E` into `SpanCylLeft s`. -/
@[simps] def inclMid (s : E ⥤ A) : E ⥤ SpanCylLeft s where obj := .inm; map f := f

/-- Full inclusion of `SpanCylLeft s` into `SpanCyl s t`. -/
@[simps] def toSpanCyl (s : E ⥤ A) (t : E ⥤ B) : SpanCylLeft s ⥤ SpanCyl s t where
  obj | .inl a => .inl a | .inm e => .inm e
  map {X Y} := match X, Y with
    | .inl _, .inl _ => fun f ↦ f | .inm _, .inm _ => fun f ↦ f
    | .inm _, .inl _ => fun f ↦ f | .inl _, .inm _ => fun f ↦ PEmpty.elim f
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | rfl

/-- Canonical retraction `SpanCylLeft s ⥤ A` sending `inl a ↦ a` and `inm e ↦ s.obj e`. -/
@[simps] def retract (s : E ⥤ A) : SpanCylLeft s ⥤ A where
  obj | .inl a => a | .inm e => s.obj e
  map {X Y} := match X, Y with
    | .inl _, .inl _ => fun f ↦ f | .inm _, .inm _ => fun f ↦ s.map f
    | .inm _, .inl _ => fun f ↦ f | .inl _, .inm _ => fun f ↦ PEmpty.elim f
  map_id X := by cases X <;> [rfl; exact s.map_id _]
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | rfl | exact s.map_comp f g

@[simp] theorem inclLeft_comp_retract (s : E ⥤ A) : inclLeft s ⋙ retract s = 𝟭 A := rfl

@[simp] theorem inclMid_comp_retract (s : E ⥤ A) : inclMid s ⋙ retract s = s := rfl

/-- `SpanCylLeft.retract s` is left adjoint to `SpanCylLeft.inclLeft s`. -/
def retractAdjInclLeft (s : E ⥤ A) : retract s ⊣ inclLeft s :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ ↦ match X with | .inl _ => Equiv.refl _ | .inm _ => Equiv.refl _
      homEquiv_naturality_left_symm := fun {X Y _} f _ ↦ by
        cases X <;> cases Y; all_goals first | exact PEmpty.elim f | rfl
      homEquiv_naturality_right := fun {X _ _} _ _ ↦ by cases X <;> rfl }

instance instFullInclMid (s : E ⥤ A) : (inclMid s).Full where map_surjective f := ⟨f, rfl⟩

instance instFaithfulInclMid (s : E ⥤ A) : (inclMid s).Faithful where map_injective h := h

instance instFullToSpanCyl (s : E ⥤ A) (t : E ⥤ B) : (toSpanCyl s t).Full where
  map_surjective {X Y} f := by
    cases X <;> cases Y; all_goals first | exact PEmpty.elim f | exact ⟨f, rfl⟩

instance instFaithfulToSpanCyl (s : E ⥤ A) (t : E ⥤ B) : (toSpanCyl s t).Faithful where
  map_injective {X Y} f _ h := by
    cases X <;> cases Y; all_goals first | exact PEmpty.elim f | exact h
end SpanCylLeft

/-- The right mapping-cylinder half `Cyl(t)` with objects `E ⊔ B` and cross morphisms
`inm e ⟶ inr b` given by `t.obj e ⟶ b`. -/
inductive SpanCylRight (t : E ⥤ B) : Type u
  | inm : E → SpanCylRight t
  | inr : B → SpanCylRight t

namespace SpanCylRight

variable {t : E ⥤ B}

/-- Morphisms in `SpanCylRight t`. -/
@[reducible] def Hom (t : E ⥤ B) : SpanCylRight t → SpanCylRight t → Type v
  | .inm e, .inm e' => e ⟶ e'
  | .inr b, .inr b' => b ⟶ b'
  | .inm e, .inr b => t.obj e ⟶ b
  | .inr _, .inm _ => PEmpty

/-- Identity morphisms in `SpanCylRight t`. -/
@[reducible] def id (t : E ⥤ B) : (X : SpanCylRight t) → Hom t X X
  | .inm e => 𝟙 e | .inr b => 𝟙 b

/-- Composition in `SpanCylRight t`. -/
@[reducible] def comp (t : E ⥤ B) :
    {X Y Z : SpanCylRight t} → Hom t X Y → Hom t Y Z → Hom t X Z
  | .inm _, .inm _, .inm _, f, g => f ≫ g
  | .inr _, .inr _, .inr _, f, g => f ≫ g
  | .inm _, .inm _, .inr _, f, g => t.map f ≫ g
  | .inm _, .inr _, .inr _, f, g => f ≫ g
  | .inm _, .inr _, .inm _, _, g | .inr _, .inr _, .inm _, _, g => PEmpty.elim g
  | .inr _, .inm _, _, f, _ => PEmpty.elim f

instance instCategory : Category.{v} (SpanCylRight t) where
  Hom := Hom t
  id := id t
  comp := comp t
  id_comp {X Y} f := by
    cases X <;> cases Y
    all_goals first
      | exact PEmpty.elim f | exact Category.id_comp f | (change t.map (𝟙 _) ≫ f = f; simp)
  comp_id {X Y} f := by
    cases X <;> cases Y
    all_goals first | exact PEmpty.elim f | exact Category.comp_id f
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z
    all_goals first
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
      | exact Category.assoc f g h
      | (change t.map (f ≫ g) ≫ h = t.map f ≫ (t.map g ≫ h); simp)
      | (change (t.map f ≫ g) ≫ h = t.map f ≫ (g ≫ h); simp)

/-- Inclusion of `B` into `SpanCylRight t`. -/
@[simps] def inclRight (t : E ⥤ B) : B ⥤ SpanCylRight t where obj := .inr; map f := f

/-- Inclusion of `E` into `SpanCylRight t`. -/
@[simps] def inclMid (t : E ⥤ B) : E ⥤ SpanCylRight t where obj := .inm; map f := f

/-- Full inclusion of `SpanCylRight t` into `SpanCyl s t`. -/
@[simps] def toSpanCyl (s : E ⥤ A) (t : E ⥤ B) : SpanCylRight t ⥤ SpanCyl s t where
  obj | .inm e => .inm e | .inr b => .inr b
  map {X Y} := match X, Y with
    | .inm _, .inm _ => fun f ↦ f | .inr _, .inr _ => fun f ↦ f
    | .inm _, .inr _ => fun f ↦ f | .inr _, .inm _ => fun f ↦ PEmpty.elim f
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | rfl

/-- Canonical retraction `SpanCylRight t ⥤ B` sending `inr b ↦ b` and `inm e ↦ t.obj e`. -/
@[simps] def retract (t : E ⥤ B) : SpanCylRight t ⥤ B where
  obj | .inm e => t.obj e | .inr b => b
  map {X Y} := match X, Y with
    | .inm _, .inm _ => fun f ↦ t.map f | .inr _, .inr _ => fun f ↦ f
    | .inm _, .inr _ => fun f ↦ f | .inr _, .inm _ => fun f ↦ PEmpty.elim f
  map_id X := by cases X <;> [exact t.map_id _; rfl]
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | rfl | exact t.map_comp f g

@[simp] theorem inclRight_comp_retract (t : E ⥤ B) : inclRight t ⋙ retract t = 𝟭 B := rfl

@[simp] theorem inclMid_comp_retract (t : E ⥤ B) : inclMid t ⋙ retract t = t := rfl

/-- `SpanCylRight.retract t` is left adjoint to `SpanCylRight.inclRight t`. -/
def retractAdjInclRight (t : E ⥤ B) : retract t ⊣ inclRight t :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ ↦ match X with | .inm _ => Equiv.refl _ | .inr _ => Equiv.refl _
      homEquiv_naturality_left_symm := fun {X Y _} f _ ↦ by
        cases X <;> cases Y; all_goals first | exact PEmpty.elim f | rfl
      homEquiv_naturality_right := fun {X _ _} _ _ ↦ by cases X <;> rfl }

instance instFullInclMid (t : E ⥤ B) : (inclMid t).Full where map_surjective f := ⟨f, rfl⟩

instance instFaithfulInclMid (t : E ⥤ B) : (inclMid t).Faithful where map_injective h := h

instance instFullToSpanCyl (s : E ⥤ A) (t : E ⥤ B) : (toSpanCyl s t).Full where
  map_surjective {X Y} f := by
    cases X <;> cases Y; all_goals first | exact PEmpty.elim f | exact ⟨f, rfl⟩

instance instFaithfulToSpanCyl (s : E ⥤ A) (t : E ⥤ B) : (toSpanCyl s t).Faithful where
  map_injective {X Y} f _ h := by
    cases X <;> cases Y; all_goals first | exact PEmpty.elim f | exact h
end SpanCylRight

/-! ### Nerve Pushout Decomposition of `SpanCyl s t` -/

private lemma nerveMap_app_injective_of_obj_inj_faithful {C D : Type u} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) (hobj : Function.Injective F.obj) [F.Faithful]
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((nerveMap F).app n) := by
  intro x y hxy
  have hobj' : ∀ i : Fin (n.unop.len + 1), x.obj i = y.obj i := fun i ↦
    hobj (congrArg (fun z : ComposableArrows D n.unop.len ↦ z.obj i) hxy)
  refine Functor.ext hobj' fun i j f ↦ F.map_injective ?_
  have hm := Functor.congr_hom hxy f
  change F.map (x.map f) = eqToHom _ ≫ F.map (y.map f) ≫ eqToHom _ at hm
  simpa [eqToHom_map] using hm

private lemma mono_nerveMap_of_obj_inj_faithful {C D : Type u} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) (hobj : Function.Injective F.obj) [F.Faithful] :
    Mono (nerveMap F) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n; rw [mono_iff_injective]
  exact nerveMap_app_injective_of_obj_inj_faithful F hobj n

private noncomputable def liftComposableArrows {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {k : ℕ} (σ : ComposableArrows D k)
    (h : ∀ i, ∃ c, F.obj c = σ.obj i) :
    { τ : ComposableArrows C k // (nerveMap F).app (op ⦋k⦌) τ = σ } := by
  let obj' : Fin (k + 1) → C := fun i ↦ (h i).choose
  have hobj' : ∀ i, F.obj (obj' i) = σ.obj i := fun i ↦ (h i).choose_spec
  let τ : ComposableArrows C k :=
    { obj := obj'
      map := fun {i j} f ↦ F.preimage (eqToHom (hobj' i) ≫ σ.map f ≫ eqToHom (hobj' j).symm)
      map_id := fun i ↦ F.map_injective (by simp)
      map_comp := fun f g ↦ F.map_injective (by simp) }
  exact ⟨τ, Functor.ext hobj' fun i j f ↦ F.map_preimage _⟩

/-- The middle inclusion `SpanCylLeft.inclMid s` induces a monomorphism on nerves. -/
instance SpanCylLeft.instMonoNerveMapInclMid (s : E ⥤ A) :
    Mono (nerveMap (SpanCylLeft.inclMid s)) :=
  mono_nerveMap_of_obj_inj_faithful _ fun _ _ h ↦ SpanCylLeft.inm.inj h

/-- The middle inclusion `SpanCylRight.inclMid t` induces a monomorphism on nerves. -/
instance SpanCylRight.instMonoNerveMapInclMid (t : E ⥤ B) :
    Mono (nerveMap (SpanCylRight.inclMid t)) :=
  mono_nerveMap_of_obj_inj_faithful _ fun _ _ h ↦ SpanCylRight.inm.inj h

/-- The left cylinder inclusion `SpanCylLeft.toSpanCyl s t` induces a monomorphism on nerves. -/
instance SpanCylLeft.instMonoNerveMapToSpanCyl (s : E ⥤ A) (t : E ⥤ B) :
    Mono (nerveMap (SpanCylLeft.toSpanCyl s t)) :=
  mono_nerveMap_of_obj_inj_faithful _ fun X Y h ↦ by
    cases X <;> cases Y <;> simp_all [SpanCylLeft.toSpanCyl]

/-- The right cylinder inclusion `SpanCylRight.toSpanCyl s t` induces a monomorphism on nerves. -/
instance SpanCylRight.instMonoNerveMapToSpanCyl (s : E ⥤ A) (t : E ⥤ B) :
    Mono (nerveMap (SpanCylRight.toSpanCyl s t)) :=
  mono_nerveMap_of_obj_inj_faithful _ fun X Y h ↦ by
    cases X <;> cases Y <;> simp_all [SpanCylRight.toSpanCyl]

private lemma spanCyl_simplex_no_both {s : E ⥤ A} {t : E ⥤ B} {k : ℕ}
    (σ : ComposableArrows (SpanCyl s t) k) :
    (∀ i, ∀ b, σ.obj i ≠ .inr b) ∨ (∀ i, ∀ a, σ.obj i ≠ .inl a) := by
  by_contra h; push Not at h
  obtain ⟨⟨i, b, hi⟩, ⟨j, a, hj⟩⟩ := h
  rcases le_total i j with hij | hji
  · have f : σ.obj i ⟶ σ.obj j := σ.map (homOfLE hij); rw [hi, hj] at f; exact PEmpty.elim f
  · have f : σ.obj j ⟶ σ.obj i := σ.map (homOfLE hji); rw [hi, hj] at f; exact PEmpty.elim f

/-- The nerve of `SpanCyl s t` is the pushout of `nerve (SpanCylLeft s)` and
`nerve (SpanCylRight t)` along `nerve E`. -/
theorem isPushout_nerve_spanCyl (s : E ⥤ A) (t : E ⥤ B) :
    IsPushout
      (nerveMap (SpanCylLeft.inclMid s))
      (nerveMap (SpanCylRight.inclMid t))
      (nerveMap (SpanCylLeft.toSpanCyl s t))
      (nerveMap (SpanCylRight.toSpanCyl s t)) where
  w := by ext n σ; rfl
  isColimit' := by
    refine ⟨evaluationJointlyReflectsColimits _ fun n ↦ ?_⟩
    refine (PushoutCocone.isColimitMapCoconeEquiv _ _).2 ?_
    obtain ⟨⟨k⟩⟩ := n
    let fL := (nerveMap (SpanCylLeft.inclMid s)).app (op ⦋k⦌)
    let fR := (nerveMap (SpanCylRight.inclMid t)).app (op ⦋k⦌)
    let gL := (nerveMap (SpanCylLeft.toSpanCyl s t)).app (op ⦋k⦌)
    let gR := (nerveMap (SpanCylRight.toSpanCyl s t)).app (op ⦋k⦌)
    have hfL_inj : Function.Injective fL :=
      nerveMap_app_injective_of_obj_inj_faithful _ (fun _ _ h ↦ SpanCylLeft.inm.inj h) _
    have hgL_inj : Function.Injective gL :=
      nerveMap_app_injective_of_obj_inj_faithful (SpanCylLeft.toSpanCyl s t)
        (fun X Y h ↦ by cases X <;> cases Y <;> simp_all [SpanCylLeft.toSpanCyl]) _
    have hgR_inj : Function.Injective gR :=
      nerveMap_app_injective_of_obj_inj_faithful (SpanCylRight.toSpanCyl s t)
        (fun X Y h ↦ by cases X <;> cases Y <;> simp_all [SpanCylRight.toSpanCyl]) _
    have hmid : ∀ (τL : ComposableArrows (SpanCylLeft s) k)
        (τR : ComposableArrows (SpanCylRight t) k), gL τL = gR τR →
        ∀ i, ∃ e, (SpanCylLeft.inclMid s).obj e = τL.obj i := by
      intro τL τR heq i
      have hi : (SpanCylLeft.toSpanCyl s t).obj (τL.obj i) =
          (SpanCylRight.toSpanCyl s t).obj (τR.obj i) :=
        congrArg (fun z : ComposableArrows (SpanCyl s t) k ↦ z.obj i) heq
      cases h1 : τL.obj i <;> cases h2 : τR.obj i <;> rw [h1, h2] at hi
      · exact nomatch hi
      · exact nomatch hi
      · exact ⟨_, rfl⟩
      · exact nomatch hi
    have hpb : IsPullback fL fR gL gR := by
      refine IsPullback.of_isLimit
        (PullbackCone.IsLimit.mk (f := gL) (g := gR) (fst := fL) (snd := fR) (eq := rfl)
          (lift := fun s' ↦ ↾fun x ↦
            (liftComposableArrows (SpanCylLeft.inclMid s) (s'.fst x)
              (hmid _ _ (ConcreteCategory.congr_hom s'.condition x))).1)
          (fac_left := fun s' ↦ by
            ext x
            exact (liftComposableArrows (SpanCylLeft.inclMid s) (s'.fst x)
              (hmid _ _ (ConcreteCategory.congr_hom s'.condition x))).2)
          (fac_right := fun s' ↦ by
            ext x; apply hgR_inj
            let l := liftComposableArrows (SpanCylLeft.inclMid s) (s'.fst x)
              (hmid _ _ (ConcreteCategory.congr_hom s'.condition x))
            change gR (fR l.1) = gR (s'.snd x)
            have hw : gR (fR l.1) = gL (fL l.1) := rfl
            rw [hw, l.2]; exact ConcreteCategory.congr_hom s'.condition x)
          (uniq := fun s' m hmL _ ↦ by
            ext x; apply hfL_inj
            let l := liftComposableArrows (SpanCylLeft.inclMid s) (s'.fst x)
              (hmid _ _ (ConcreteCategory.congr_hom s'.condition x))
            have hmLx : fL (m x) = s'.fst x := ConcreteCategory.congr_hom hmL x
            exact hmLx.trans l.2.symm))
    have hmono : Mono gL := (mono_iff_injective gL).2 hgL_inj
    have hsurj : Set.range gL ⊔ Set.range gR = Set.univ := by
      ext σ; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      rcases spanCyl_simplex_no_both σ with hnoR | hnoL
      · left
        have h : ∀ i, ∃ c, (SpanCylLeft.toSpanCyl s t).obj c = σ.obj i := fun i ↦ by
          cases ho : σ.obj i with
          | inl a => exact ⟨.inl a, rfl⟩
          | inm e => exact ⟨.inm e, rfl⟩
          | inr b => exact False.elim (hnoR i b ho)
        exact ⟨(liftComposableArrows _ σ h).1, (liftComposableArrows _ σ h).2⟩
      · right
        have h : ∀ i, ∃ c, (SpanCylRight.toSpanCyl s t).obj c = σ.obj i := fun i ↦ by
          cases ho : σ.obj i with
          | inl a => exact False.elim (hnoL i a ho)
          | inm e => exact ⟨.inm e, rfl⟩
          | inr b => exact ⟨.inr b, rfl⟩
        exact ⟨(liftComposableArrows _ σ h).1, (liftComposableArrows _ σ h).2⟩
    exact (Types.isPushout_of_isPullback_of_mono' hpb hsurj fun _ _ _ _ h ↦ hgR_inj h).isColimit
end SpanCyl

/-! ### Comparison Functor `Collage.fromSpanCyl` and Comma Categories -/

section FromSpanCyl

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

namespace Collage

/-- Comparison functor `SpanCyl (Elements.projLeft P) (Elements.projRight P) ⥤ Collage P`. -/
def fromSpanCyl (P : Aᵒᵖ × B ⥤ Type u) :
    SpanCyl (Elements.projLeft P) (Elements.projRight P) ⥤ Collage P where
  obj | .inl a => .inl a | .inm e => .inl e.left | .inr b => .inr b
  map {X Y} f :=
    match X, Y, f with
    | .inl _, .inl _, α => α
    | .inm _, .inm _, f => f.left
    | .inr _, .inr _, β => β
    | .inm _, .inl _, α => α
    | .inm e, .inr b, β =>
        P.map ((𝟙 (op e.left), β) : (op e.left, e.right) ⟶ (op e.left, b)) e.elem
    | .inl _, .inm _, f => PEmpty.elim f
    | .inl _, .inr _, f => PEmpty.elim f
    | .inr _, .inl _, f => PEmpty.elim f
    | .inr _, .inm _, f => PEmpty.elim f
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    all_goals try first | exact PEmpty.elim f | exact PEmpty.elim g | rfl
    · rename_i e e' b
      let g' : e'.right ⟶ b := g
      change P.map ((𝟙 (op e.left), f.right ≫ g') : (op e.left, e.right) ⟶ (op e.left, b))
          e.elem =
        P.map ((f.left.op, 𝟙 b) : (op e'.left, b) ⟶ (op e.left, b))
          (P.map ((𝟙 (op e'.left), g') : (op e'.left, e'.right) ⟶ (op e'.left, b)) e'.elem)
      rw [profunctor_map_right_comp P f.right g' e.elem, ← f.comm,
        profunctor_map_comm P f.left g' e'.elem]
    · rename_i e b b'
      exact profunctor_map_right_comp P f g e.elem

@[simp] lemma fromSpanCyl_obj_inl (P : Aᵒᵖ × B ⥤ Type u) (a : A) :
    (fromSpanCyl P).obj (.inl a) = .inl a := rfl

@[simp] lemma fromSpanCyl_obj_inm (P : Aᵒᵖ × B ⥤ Type u) (e : Elements P) :
    (fromSpanCyl P).obj (.inm e) = .inl e.left := rfl

@[simp] lemma fromSpanCyl_obj_inr (P : Aᵒᵖ × B ⥤ Type u) (b : B) :
    (fromSpanCyl P).obj (.inr b) = .inr b := rfl

@[simp] theorem inclLeft_comp_fromSpanCyl (P : Aᵒᵖ × B ⥤ Type u) :
    SpanCyl.inclLeft (Elements.projLeft P) (Elements.projRight P) ⋙ fromSpanCyl P =
      inclLeft P := rfl

@[simp] theorem inclRight_comp_fromSpanCyl (P : Aᵒᵖ × B ⥤ Type u) :
    SpanCyl.inclRight (Elements.projLeft P) (Elements.projRight P) ⋙ fromSpanCyl P =
      inclRight P := rfl

/-- For `b₀ : B`, `StructuredArrow (Collage.inr b₀) (fromSpanCyl P)` has initial object
`(SpanCyl.inr b₀, 𝟙 b₀)`. -/
def fromSpanCylStructuredArrowInrInitial (P : Aᵒᵖ × B ⥤ Type u) (b₀ : B) :
    IsInitial ({ left := ⟨⟨⟩⟩, right := SpanCyl.inr b₀, hom := 𝟙 b₀ } :
      StructuredArrow (Collage.inr b₀) (fromSpanCyl P)) :=
  IsInitial.ofUniqueHom
    (fun g ↦
      match g with
      | ⟨⟨⟨⟩⟩, .inl _, f⟩ => PEmpty.elim f
      | ⟨⟨⟨⟩⟩, .inm _, f⟩ => PEmpty.elim f
      | ⟨⟨⟨⟩⟩, .inr b, f⟩ =>
        let f' : b₀ ⟶ b := f
        let β : SpanCyl.inr (s := Elements.projLeft P) (t := Elements.projRight P) b₀ ⟶
          SpanCyl.inr b := f'
        StructuredArrow.homMk β (by change 𝟙 b₀ ≫ f' = f'; exact Category.id_comp f'))
    (fun g m ↦ by
      rcases g with ⟨⟨⟨⟩⟩, rg, fg⟩
      cases rg with
      | inl _ => exact PEmpty.elim fg
      | inm _ => exact PEmpty.elim fg
      | inr b =>
        apply StructuredArrow.ext
        let fg' : b₀ ⟶ b := fg
        let mr : b₀ ⟶ b := m.right
        have h1 : 𝟙 b₀ ≫ mr = 𝟙 b₀ ≫ fg' := m.w.symm
        simp only [Category.id_comp] at h1
        exact h1)

instance instHasInitialStructuredArrowInr (P : Aᵒᵖ × B ⥤ Type u) (b₀ : B) :
    HasInitial (StructuredArrow (Collage.inr b₀) (fromSpanCyl P)) :=
  (fromSpanCylStructuredArrowInrInitial P b₀).hasInitial

/-- Left leg `E_{a₀} ⥤ A_{a₀}` of the span presentation of
`StructuredArrow (Collage.inl a₀) (fromSpanCyl P)`. -/
@[simps] def commaSpanLeft (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    StructuredArrow a₀ (Elements.projLeft P) ⥤ StructuredArrow a₀ (𝟭 A) where
  obj x := { left := ⟨⟨⟩⟩, right := x.right.left, hom := x.hom }
  map f := StructuredArrow.homMk f.right.left f.w

/-- Right leg `E_{a₀} ⥤ B_{a₀}` of the span presentation of
`StructuredArrow (Collage.inl a₀) (fromSpanCyl P)`. -/
@[simps] def commaSpanRight (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    StructuredArrow a₀ (Elements.projLeft P) ⥤
      StructuredArrow (Collage.inl a₀) (inclRight P) where
  obj x :=
    { left := ⟨⟨⟩⟩
      right := x.right.right
      hom := P.map (((x.hom : a₀ ⟶ x.right.left).op, 𝟙 x.right.right) :
        (op x.right.left, x.right.right) ⟶ (op a₀, x.right.right)) x.right.elem }
  map {x y} f := StructuredArrow.homMk f.right.right <| by
    let α : a₀ ⟶ x.right.left := x.hom
    let α' : a₀ ⟶ y.right.left := y.hom
    change P.map ((𝟙 (op a₀), f.right.right) :
        (op a₀, x.right.right) ⟶ (op a₀, y.right.right))
        (P.map ((α.op, 𝟙 x.right.right) :
          (op x.right.left, x.right.right) ⟶ (op a₀, x.right.right)) x.right.elem) =
      P.map ((α'.op, 𝟙 y.right.right) :
        (op y.right.left, y.right.right) ⟶ (op a₀, y.right.right)) y.right.elem
    rw [profunctor_map_comm P α f.right.right x.right.elem, ← f.right.comm,
      ← profunctor_map_left_comp P α f.right.left y.right.elem]
    have hw : α ≫ f.right.left = α' := f.w
    rw [hw]

/-- Section `σ_{a₀} : B_{a₀} ⥤ E_{a₀}` of `commaSpanRight P a₀`. -/
@[simps] def commaSpanRightSection (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    StructuredArrow (Collage.inl a₀) (inclRight P) ⥤
      StructuredArrow a₀ (Elements.projLeft P) where
  obj y := { left := ⟨⟨⟩⟩, right := ⟨a₀, y.right, y.hom⟩, hom := 𝟙 a₀ }
  map {y y'} β := StructuredArrow.homMk
    ({ left := 𝟙 a₀
       right := β.right
       comm := by
         change P.map ((𝟙 (op a₀), 𝟙 y'.right) :
             (op a₀, y'.right) ⟶ (op a₀, y'.right)) y'.hom =
           P.map ((𝟙 (op a₀), β.right) : (op a₀, y.right) ⟶ (op a₀, y'.right)) y.hom
         rw [profunctor_map_id P y'.hom]; exact β.w.symm } :
      (⟨a₀, y.right, y.hom⟩ : Elements P) ⟶ ⟨a₀, y'.right, y'.hom⟩)
    (Category.id_comp (𝟙 a₀))
  map_id _ := by apply StructuredArrow.ext; apply Elements.Hom.ext <;> rfl
  map_comp _ _ := by
    apply StructuredArrow.ext; apply Elements.Hom.ext
    · change 𝟙 a₀ = 𝟙 a₀ ≫ 𝟙 a₀; simp
    · rfl

@[simp] theorem commaSpanRightSection_comp (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    commaSpanRightSection P a₀ ⋙ commaSpanRight P a₀ = 𝟭 _ := by
  have hobj : ∀ y, (commaSpanRightSection P a₀ ⋙ commaSpanRight P a₀).obj y = y := by
    rintro ⟨⟨⟨⟩⟩, ry, hy⟩
    have h := profunctor_map_id P (a := a₀) (b := ry) hy
    let m : (op a₀, ry) ⟶ (op a₀, ry) := (𝟙 (op a₀), 𝟙 ry)
    change Comma.mk (L := Functor.fromPUnit (Collage.inl a₀)) (R := inclRight P)
      ⟨⟨⟩⟩ ry (P.map m hy) = ⟨⟨⟨⟩⟩, ry, hy⟩
    rw [h]
  refine Functor.ext hobj (fun {y y'} β ↦ ?_)
  apply StructuredArrow.ext
  have heq : ∀ {u v : StructuredArrow (Collage.inl a₀) (inclRight P)} (h : u = v),
      (eqToHom h).right = eqToHom (congrArg Comma.right h) := by rintro u _ rfl; rfl
  simp only [Functor.comp_map, Functor.id_map, StructuredArrow.comp_right, heq]
  change β.right = 𝟙 y.right ≫ β.right ≫ 𝟙 y'.right; simp

/-- Natural transformation `commaSpanRight P a₀ ⋙ commaSpanRightSection P a₀ ⟶ 𝟭 _`. -/
def commaSpanRightCounit (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    commaSpanRight P a₀ ⋙ commaSpanRightSection P a₀ ⟶ 𝟭 _ where
  app x := StructuredArrow.homMk
    ({ left := x.hom
       right := 𝟙 x.right.right
       comm := by
         have h : ((𝟙 (op a₀), 𝟙 x.right.right) :
             (op a₀, x.right.right) ⟶ (op a₀, x.right.right)) =
             𝟙 (op a₀, x.right.right) := rfl
         change _ = P.map ((𝟙 (op a₀), 𝟙 x.right.right) :
             (op a₀, x.right.right) ⟶ (op a₀, x.right.right)) _
         rw [h, P.map_id]; rfl } :
      ((commaSpanRight P a₀ ⋙ commaSpanRightSection P a₀).obj x).right ⟶ x.right)
    (Category.id_comp x.hom)
  naturality {x y} f := by
    apply StructuredArrow.ext; apply Elements.Hom.ext
    · change 𝟙 a₀ ≫ y.hom = x.hom ≫ f.right.left; rw [Category.id_comp]; exact f.w.symm
    · change f.right.right ≫ 𝟙 y.right.right = 𝟙 x.right.right ≫ f.right.right; simp

/-- `commaSpanRightSection P a₀` is left adjoint to `commaSpanRight P a₀`. -/
def commaSpanRightSectionAdj (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    commaSpanRightSection P a₀ ⊣ commaSpanRight P a₀ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun y x ↦
        { toFun := fun f ↦ StructuredArrow.homMk f.right.right <| by
            have h1 : f.right.left = x.hom := by
              have hw : 𝟙 a₀ ≫ f.right.left = x.hom := f.w
              exact (Category.id_comp _).symm.trans hw
            have hc := f.right.comm
            change P.map ((f.right.left.op, 𝟙 x.right.right) :
                (op x.right.left, x.right.right) ⟶ (op a₀, x.right.right)) x.right.elem =
              P.map ((𝟙 (op a₀), f.right.right) :
                (op a₀, y.right) ⟶ (op a₀, x.right.right)) y.hom at hc
            change P.map ((𝟙 (op a₀), f.right.right) :
                (op a₀, y.right) ⟶ (op a₀, x.right.right)) y.hom =
              P.map (((x.hom : a₀ ⟶ x.right.left).op, 𝟙 x.right.right) :
                (op x.right.left, x.right.right) ⟶ (op a₀, x.right.right)) x.right.elem
            rw [← hc, h1]; rfl
          invFun := fun g ↦ StructuredArrow.homMk
            ({ left := x.hom
               right := g.right
               comm := g.w.symm } : ((commaSpanRightSection P a₀).obj y).right ⟶ x.right)
            (Category.id_comp x.hom)
          left_inv := fun f ↦ by
            apply StructuredArrow.ext; apply Elements.Hom.ext
            · have hw : 𝟙 a₀ ≫ f.right.left = x.hom := f.w
              exact ((Category.id_comp _).symm.trans hw).symm
            · rfl
          right_inv := fun _ ↦ by apply StructuredArrow.ext; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        apply StructuredArrow.ext; apply Elements.Hom.ext
        · exact (Category.id_comp _).symm
        · rfl
      homEquiv_naturality_right := fun _ _ ↦ by apply StructuredArrow.ext; rfl }

/-- Forward functor `StructuredArrow (Collage.inl a₀) (fromSpanCyl P) ⥤
SpanCyl (commaSpanLeft P a₀) (commaSpanRight P a₀)`. -/
def structuredArrowInlToSpanCyl (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    StructuredArrow (Collage.inl a₀) (fromSpanCyl P) ⥤
      SpanCyl (commaSpanLeft P a₀) (commaSpanRight P a₀) where
  obj
    | ⟨⟨⟨⟩⟩, .inl a, α⟩ => .inl { left := ⟨⟨⟩⟩, right := a, hom := α }
    | ⟨⟨⟨⟩⟩, .inm e, α⟩ => .inm { left := ⟨⟨⟩⟩, right := e, hom := α }
    | ⟨⟨⟨⟩⟩, .inr b, y⟩ => .inr { left := ⟨⟨⟩⟩, right := b, hom := y }
  map {x y} f :=
    match x, y, f with
    | ⟨⟨⟨⟩⟩, .inl _, _⟩, ⟨⟨⟨⟩⟩, .inl _, _⟩, f
    | ⟨⟨⟨⟩⟩, .inm _, _⟩, ⟨⟨⟨⟩⟩, .inm _, _⟩, f
    | ⟨⟨⟨⟩⟩, .inr _, _⟩, ⟨⟨⟨⟩⟩, .inr _, _⟩, f
    | ⟨⟨⟨⟩⟩, .inm _, _⟩, ⟨⟨⟨⟩⟩, .inl _, _⟩, f =>
      StructuredArrow.homMk f.right f.w
    | ⟨⟨⟨⟩⟩, .inm e, α⟩, ⟨⟨⟨⟩⟩, .inr b, z⟩, f =>
      StructuredArrow.homMk (f.right : e.right ⟶ b) <| by
        let α' : a₀ ⟶ e.left := α
        let β : e.right ⟶ b := f.right
        change P.map ((𝟙 (op a₀), β) : (op a₀, e.right) ⟶ (op a₀, b))
            (P.map ((α'.op, 𝟙 e.right) :
              (op e.left, e.right) ⟶ (op a₀, e.right)) e.elem) = z
        rw [profunctor_map_comm P α' β e.elem]; exact f.w
    | ⟨⟨⟨⟩⟩, .inl _, _⟩, ⟨⟨⟨⟩⟩, .inm _, _⟩, f
    | ⟨⟨⟨⟩⟩, .inl _, _⟩, ⟨⟨⟨⟩⟩, .inr _, _⟩, f
    | ⟨⟨⟨⟩⟩, .inr _, _⟩, ⟨⟨⟨⟩⟩, .inl _, _⟩, f
    | ⟨⟨⟨⟩⟩, .inr _, _⟩, ⟨⟨⟨⟩⟩, .inm _, _⟩, f => PEmpty.elim f.right
  map_id x := by rcases x with ⟨⟨⟨⟩⟩, rx, hx⟩; cases rx <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨⟨⟨⟩⟩, rx, hx⟩
    rcases y with ⟨⟨⟨⟩⟩, ry, hy⟩
    rcases z with ⟨⟨⟨⟩⟩, rz, hz⟩
    cases rx <;> cases ry <;> cases rz
    all_goals first | exact PEmpty.elim f.right | exact PEmpty.elim g.right | rfl

/-- Inverse functor `SpanCyl (commaSpanLeft P a₀) (commaSpanRight P a₀) ⥤
StructuredArrow (Collage.inl a₀) (fromSpanCyl P)`. -/
def spanCylToStructuredArrowInl (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    SpanCyl (commaSpanLeft P a₀) (commaSpanRight P a₀) ⥤
      StructuredArrow (Collage.inl a₀) (fromSpanCyl P) where
  obj
    | .inl x => { left := ⟨⟨⟩⟩, right := .inl x.right, hom := x.hom }
    | .inm x => { left := ⟨⟨⟩⟩, right := .inm x.right, hom := x.hom }
    | .inr x => { left := ⟨⟨⟩⟩, right := .inr x.right, hom := x.hom }
  map {X Y} f :=
    match X, Y, f with
    | .inl x, .inl y, f =>
        let β : SpanCyl.inl (s := Elements.projLeft P) (t := Elements.projRight P) x.right ⟶
          SpanCyl.inl y.right := f.right
        StructuredArrow.homMk β f.w
    | .inm x, .inm y, f =>
        let β : SpanCyl.inm (s := Elements.projLeft P) (t := Elements.projRight P) x.right ⟶
          SpanCyl.inm y.right := f.right
        StructuredArrow.homMk β f.w
    | .inr x, .inr y, f =>
        let β : SpanCyl.inr (s := Elements.projLeft P) (t := Elements.projRight P) x.right ⟶
          SpanCyl.inr y.right := f.right
        StructuredArrow.homMk β f.w
    | .inm x, .inl y, f =>
        let β : SpanCyl.inm (s := Elements.projLeft P) (t := Elements.projRight P) x.right ⟶
          SpanCyl.inl y.right := f.right
        { left := 𝟙 (Discrete.mk PUnit.unit)
          right := β
          w := by
            have hw : x.hom ≫ f.right = y.hom := f.w
            exact (Category.id_comp _).trans hw.symm }
    | .inm x, .inr z, f =>
      let β' : SpanCyl.inm (s := Elements.projLeft P) (t := Elements.projRight P) x.right ⟶
        SpanCyl.inr z.right := f.right
      StructuredArrow.homMk β' <| by
        let α : a₀ ⟶ x.right.left := x.hom
        let β : x.right.right ⟶ z.right := f.right
        change P.map ((α.op, 𝟙 z.right) : (op x.right.left, z.right) ⟶ (op a₀, z.right))
            (P.map ((𝟙 (op x.right.left), β) :
              (op x.right.left, x.right.right) ⟶ (op x.right.left, z.right)) x.right.elem) =
          z.hom
        rw [← profunctor_map_comm P α β x.right.elem]; exact f.w
    | .inl _, .inm _, f | .inl _, .inr _, f | .inr _, .inl _, f | .inr _, .inm _, f =>
        PEmpty.elim f
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    all_goals first | exact PEmpty.elim f | exact PEmpty.elim g | rfl

/-- For `a₀ : A`, `StructuredArrow (Collage.inl a₀) (fromSpanCyl P)` is equivalent to
`SpanCyl (commaSpanLeft P a₀) (commaSpanRight P a₀)`. -/
def structuredArrowInlEquivSpanCyl (P : Aᵒᵖ × B ⥤ Type u) (a₀ : A) :
    StructuredArrow (Collage.inl a₀) (fromSpanCyl P) ≌
      SpanCyl (commaSpanLeft P a₀) (commaSpanRight P a₀) where
  functor := structuredArrowInlToSpanCyl P a₀
  inverse := spanCylToStructuredArrowInl P a₀
  unitIso := NatIso.ofComponents
    (fun x ↦ match x with
      | ⟨⟨⟨⟩⟩, .inl _, _⟩ | ⟨⟨⟨⟩⟩, .inm _, _⟩
      | ⟨⟨⟨⟩⟩, .inr _, _⟩ => Iso.refl _)
    (fun {x y} f ↦ by
      rcases x with ⟨⟨⟨⟩⟩, rx, hx⟩; rcases y with ⟨⟨⟨⟩⟩, ry, hy⟩
      cases rx <;> cases ry
      all_goals first | exact PEmpty.elim f.right |
        (apply StructuredArrow.ext; simp [structuredArrowInlToSpanCyl,
          spanCylToStructuredArrowInl]; rfl))
  counitIso := NatIso.ofComponents
    (fun X ↦ match X with | .inl _ | .inm _ | .inr _ => Iso.refl _)
    (fun {X Y} f ↦ by
      cases X <;> cases Y
      all_goals first | exact PEmpty.elim f |
        (apply StructuredArrow.ext; simp [structuredArrowInlToSpanCyl,
          spanCylToStructuredArrowInl]; rfl))
  functor_unitIso_comp := fun x ↦ by
    rcases x with ⟨⟨⟨⟩⟩, rx, hx⟩
    cases rx <;>
      (apply StructuredArrow.ext; simp [structuredArrowInlToSpanCyl,
        spanCylToStructuredArrowInl])
end Collage
end FromSpanCyl
end CategoryTheory
