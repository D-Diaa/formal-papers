module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Oplax
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Fin.Basic

/-!
# Strict 2-Natural Transformations, Functor 2-Categories, and Icons

This module develops strict 2-natural transformations, modifications, and the hierarchy of functor
2-categories and bicategories between 2-categories (`[B, C]`, `Psd[B, C]`, `Lax[B, C]`,
`CoLax[B, C]`, `Hom_l[B, C]`, `Hom_c[B, C]`), together with identity-component oplax natural
transformations (`Icon`) between lax functors:

1. **Strict 2-natural transformations and modifications (`StrictPseudofunctor.TwoNatTrans`,
   `TwoNatTrans.Modification`)**:
   strict 1-cell naturality `F.map f ≫ app b = app a ≫ G.map f` and strict 2-cell naturality,
   identity and vertical composition, horizontal whiskering, and canonical embeddings into
   `Pseudofunctor.StrongTrans`, `Oplax.OplaxTrans`, and `Oplax.LaxTrans`.
2. **Hierarchy of functor 2-categories and bicategories (`StrictTwoFunctorCat`,
   `PsdTwoFunctorCat`, `LaxTwoFunctorCat`, `ColaxTwoFunctorCat`, `PseudofunctorLaxCat`,
   `PseudofunctorColaxCat`)**:
   equips `StrictTwoFunctorCat B C` (`[B, C]`), `LaxTwoFunctorCat B C` (`Lax[B, C]`), and
   `ColaxTwoFunctorCat B C` (`CoLax[B, C]`) with `Bicategory` and `Bicategory.Strict` instances
   whenever `C` is strict, and `PsdTwoFunctorCat B C` (`Psd[B, C]`), `PseudofunctorLaxCat B C`
   (`Hom_l[B, C]`), and `PseudofunctorColaxCat B C` (`Hom_c[B, C]`) with `Bicategory` instances.
3. **Icons (`LaxFunctor.Icon`, `LaxFunctorIconCat`)**:
   identity-component oplax natural transformations between lax functors agreeing on objects
   (Lack 2010), equipped with identity, vertical composition, and category structure, plus a
   non-degenerate `Cat` witness separating colax natural transformations from pseudonatural and
   strict 2-natural transformations.

## Main declarations

* `CategoryTheory.StrictPseudofunctor.TwoNatTrans`,
  `CategoryTheory.StrictPseudofunctor.TwoNatTrans.Modification`: strict 2-natural transformations
  and modifications.
* `CategoryTheory.StrictTwoFunctorCat`, `CategoryTheory.PsdTwoFunctorCat`,
  `CategoryTheory.LaxTwoFunctorCat`, `CategoryTheory.ColaxTwoFunctorCat`,
  `CategoryTheory.PseudofunctorLaxCat`, `CategoryTheory.PseudofunctorColaxCat`: canonical functor
  2-categories and bicategories.
* `CategoryTheory.LaxFunctor.Icon`, `CategoryTheory.LaxFunctorIconCat`: icons between lax functors
  and their category structure.
-/

@[expose] public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory

namespace CategoryTheory

namespace StrictPseudofunctor

section TwoNatTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A strict 2-natural transformation `α : TwoNatTrans F G` between strict 2-functors
`F G : StrictPseudofunctor B C` assigns to each `a : B` a 1-morphism `app a : F.obj a ⟶ G.obj a`
commuting strictly with 1-morphisms (`naturality₁`) and 2-morphisms (`naturality₂`). -/
@[ext]
structure TwoNatTrans (F G : StrictPseudofunctor B C) where
  /-- Component 1-morphism at `a : B`. -/
  app (a : B) : F.obj a ⟶ G.obj a
  /-- Strict 1-dimensional naturality `F.map f ≫ app b = app a ≫ G.map f`. -/
  naturality₁ {a b : B} (f : a ⟶ b) : F.map f ≫ app b = app a ≫ G.map f := by cat_disch
  /-- Strict 2-dimensional naturality on 2-morphisms `η : f ⟶ g`. -/
  naturality₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (F.map₂ η ▷ app b) ≫ eqToHom (naturality₁ g) =
      eqToHom (naturality₁ f) ≫ (app a ◁ G.map₂ η) := by cat_disch

namespace TwoNatTrans

attribute [reassoc] naturality₂

lemma whiskerLeft_congr_left {x y z : C} {p q : x ⟶ y} (hp : p = q)
    {r s : y ⟶ z} (θ : r ⟶ s) :
    p ◁ θ = eqToHom (by rw [hp]) ≫ (q ◁ θ) ≫ eqToHom (by rw [hp]) := by
  cases hp; simp

lemma whiskerRight_congr_right {x y z : C} {p q : x ⟶ y} (θ : p ⟶ q)
    {r s : y ⟶ z} (hr : r = s) :
    θ ▷ r = eqToHom (by rw [hr]) ≫ (θ ▷ s) ≫ eqToHom (by rw [hr]) := by
  cases hr; simp

section StrictTarget

variable [Bicategory.Strict C]

/-- Canonical embedding of a strict 2-natural transformation into a strong (pseudonatural)
transformation `Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor`. -/
def toStrongTrans {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) :
    Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor where
  app := α.app
  naturality f := eqToIso (α.naturality₁ f)
  naturality_naturality η := α.naturality₂ η
  naturality_id a := by
    dsimp
    simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToHom_trans]
  naturality_comp f g := by
    dsimp
    simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso, eqToHom_trans]

@[simp]
lemma toStrongTrans_app {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) (a : B) :
    α.toStrongTrans.app a = α.app a := rfl

/-- Canonical embedding of a strict 2-natural transformation into a colax (`Oplax.OplaxTrans`)
natural transformation. -/
def toOplaxTrans {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) :
    Oplax.OplaxTrans F.toPseudofunctor.toOplax G.toPseudofunctor.toOplax :=
  α.toStrongTrans.toOplax.toOplax

@[simp]
lemma toOplaxTrans_app {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) (a : B) :
    α.toOplaxTrans.app a = α.app a := rfl

/-- Canonical embedding of a strict 2-natural transformation into a lax (`Oplax.LaxTrans`)
natural transformation. -/
def toLaxTrans {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) :
    Oplax.LaxTrans F.toPseudofunctor.toOplax G.toPseudofunctor.toOplax where
  app := α.app
  naturality f := eqToHom (α.naturality₁ f).symm
  naturality_naturality {a b f g} η := by
    have h := α.naturality₂ η
    change eqToHom (α.naturality₁ f).symm ≫ (F.map₂ η ▷ α.app b) =
      (α.app a ◁ G.map₂ η) ≫ eqToHom (α.naturality₁ g).symm
    rw [← cancel_mono (eqToHom (α.naturality₁ g)), Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id, h, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  naturality_id a := by
    dsimp
    simp [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToHom_trans]
  naturality_comp f g := by
    dsimp
    simp [StrictPseudofunctor.mapComp_eq_eqToIso, Strict.associator_eqToIso, eqToHom_trans]

@[simp]
lemma toLaxTrans_app {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) (a : B) :
    α.toLaxTrans.app a = α.app a := rfl

/-- Identity 2-natural transformation on `F`. -/
abbrev id (F : StrictPseudofunctor B C) : TwoNatTrans F F where
  app a := 𝟙 (F.obj a)
  naturality₁ f := (Strict.comp_id (F.map f)).trans (Strict.id_comp (F.map f)).symm
  naturality₂ {_ _ _ _} η := by
    rw [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id]
    simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToHom_trans]

@[simp]
lemma id_app (F : StrictPseudofunctor B C) (a : B) : (id F).app a = 𝟙 (F.obj a) := rfl

/-- Vertical composition of strict 2-natural transformations. -/
abbrev vcomp {F G H : StrictPseudofunctor B C} (α : TwoNatTrans F G) (β : TwoNatTrans G H) :
    TwoNatTrans F H where
  app a := α.app a ≫ β.app a
  naturality₁ f := by
    rw [← Strict.assoc, α.naturality₁ f, Strict.assoc, β.naturality₁ f, ← Strict.assoc]
  naturality₂ {a b f g} η := by
    have h₁ : F.map f ≫ (α.app b ≫ β.app b) = (α.app a ≫ β.app a) ≫ H.map f := by
      rw [← Strict.assoc, α.naturality₁ f, Strict.assoc, β.naturality₁ f, ← Strict.assoc]
    have h₂ : F.map g ≫ (α.app b ≫ β.app b) = (α.app a ≫ β.app a) ≫ H.map g := by
      rw [← Strict.assoc, α.naturality₁ g, Strict.assoc, β.naturality₁ g, ← Strict.assoc]
    calc
      (F.map₂ η ▷ (α.app b ≫ β.app b)) ≫ eqToHom h₂
        = eqToHom (Strict.assoc _ _ _).symm ≫ ((F.map₂ η ▷ α.app b) ▷ β.app b) ≫
            eqToHom ((Strict.assoc _ _ _).trans h₂) := by
          rw [Bicategory.whiskerRight_comp, Strict.associator_eqToIso, Strict.associator_eqToIso]
          simp [Category.assoc, eqToHom_trans]
      _ = eqToHom (Strict.assoc _ _ _).symm ≫
            (((F.map₂ η ▷ α.app b) ≫ eqToHom (α.naturality₁ g)) ▷ β.app b) ≫
            eqToHom (by rw [Strict.assoc, β.naturality₁ g, ← Strict.assoc]) := by
          rw [Bicategory.comp_whiskerRight]
          simp [Category.assoc, eqToHom_trans]
      _ = eqToHom (Strict.assoc _ _ _).symm ≫
            ((eqToHom (α.naturality₁ f) ≫ (α.app a ◁ G.map₂ η)) ▷ β.app b) ≫
            eqToHom (by rw [Strict.assoc, β.naturality₁ g, ← Strict.assoc]) := by
          rw [α.naturality₂ η]
      _ = eqToHom (by rw [← Strict.assoc, α.naturality₁ f, Strict.assoc]) ≫
            (α.app a ◁ ((G.map₂ η ▷ β.app b) ≫ eqToHom (β.naturality₁ g))) ≫
            eqToHom (Strict.assoc _ _ _).symm := by
          rw [Bicategory.comp_whiskerRight, Bicategory.whisker_assoc, Strict.associator_eqToIso,
            Strict.associator_eqToIso, Bicategory.whiskerLeft_comp]
          simp [Category.assoc, eqToHom_trans]
      _ = eqToHom (by rw [← Strict.assoc, α.naturality₁ f, Strict.assoc]) ≫
            (α.app a ◁ (eqToHom (β.naturality₁ f) ≫ (β.app a ◁ H.map₂ η))) ≫
            eqToHom (Strict.assoc _ _ _).symm := by
          rw [β.naturality₂ η]
      _ = eqToHom h₁ ≫ ((α.app a ≫ β.app a) ◁ H.map₂ η) := by
          rw [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerLeft, Strict.associator_eqToIso,
            Strict.associator_eqToIso]
          simp [Category.assoc]

@[simp]
lemma vcomp_app {F G H : StrictPseudofunctor B C} (α : TwoNatTrans F G) (β : TwoNatTrans G H)
    (a : B) : (α.vcomp β).app a = α.app a ≫ β.app a := rfl

end StrictTarget

/-- A modification `Γ : Modification α β` between strict 2-natural transformations `α, β : F ⇒ G`
assigns to each `a : B` a 2-morphism `app a : α.app a ⟶ β.app a` commuting strictly with all
1-morphisms `f : a ⟶ b`. -/
@[ext]
structure Modification {F G : StrictPseudofunctor B C} (α β : TwoNatTrans F G) where
  /-- Component 2-morphism at `a : B`. -/
  app (a : B) : α.app a ⟶ β.app a
  /-- Modification naturality condition on `f : a ⟶ b`. -/
  naturality {a b : B} (f : a ⟶ b) :
    (F.map f ◁ app b) ≫ eqToHom (β.naturality₁ f) =
      eqToHom (α.naturality₁ f) ≫ (app a ▷ G.map f) := by cat_disch

namespace Modification

/-- Identity modification on `α`. -/
def id {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) : Modification α α where
  app a := 𝟙 (α.app a)
  naturality f := by simp

/-- Vertical composition of modifications between strict 2-natural transformations. -/
def vcomp {F G : StrictPseudofunctor B C} {α β γ : TwoNatTrans F G}
    (Γ : Modification α β) (Δ : Modification β γ) : Modification α γ where
  app a := Γ.app a ≫ Δ.app a
  naturality f := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, Δ.naturality f, ← Category.assoc,
      Γ.naturality f, Category.assoc, Bicategory.comp_whiskerRight]

@[simp]
lemma id_app {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) (a : B) :
    (id α).app a = 𝟙 (α.app a) := rfl

@[simp]
lemma vcomp_app {F G : StrictPseudofunctor B C} {α β γ : TwoNatTrans F G}
    (Γ : Modification α β) (Δ : Modification β γ) (a : B) :
    (Γ.vcomp Δ).app a = Γ.app a ≫ Δ.app a := rfl

end Modification

/-- Category structure on `TwoNatTrans F G` with modifications as morphisms. -/
instance instCategory (F G : StrictPseudofunctor B C) : Category.{max u₁ w₂} (TwoNatTrans F G) where
  Hom := Modification
  id := Modification.id
  comp := Modification.vcomp
  id_comp Γ := Modification.ext (funext fun a ↦ Category.id_comp (Γ.app a))
  comp_id Γ := Modification.ext (funext fun a ↦ Category.comp_id (Γ.app a))
  assoc Γ Δ Θ := Modification.ext (funext fun a ↦ Category.assoc (Γ.app a) (Δ.app a) (Θ.app a))

@[simp]
lemma mod_id_app {F G : StrictPseudofunctor B C} (α : TwoNatTrans F G) (a : B) :
    (𝟙 α : α ⟶ α).app a = 𝟙 (α.app a) := rfl

@[simp]
lemma mod_comp_app {F G : StrictPseudofunctor B C} {α β γ : TwoNatTrans F G}
    (Γ : α ⟶ β) (Δ : β ⟶ γ) (a : B) :
    (Γ ≫ Δ).app a = Γ.app a ≫ Δ.app a := rfl

section Whiskering

variable [Bicategory.Strict C]

lemma whiskerLeft_whiskerLeft_strict {w x y z : C} (p : w ⟶ x) (q : x ⟶ y)
    {r s : y ⟶ z} (θ : r ⟶ s) :
    p ◁ (q ◁ θ) =
      eqToHom (Strict.assoc p q r).symm ≫ ((p ≫ q) ◁ θ) ≫ eqToHom (Strict.assoc p q s) := by
  rw [Bicategory.comp_whiskerLeft, Strict.associator_eqToIso, Strict.associator_eqToIso]
  simp [Category.assoc]

lemma whiskerLeft_whiskerRight_strict {w x y z : C} (p : w ⟶ x)
    {q r : x ⟶ y} (θ : q ⟶ r) (s : y ⟶ z) :
    p ◁ (θ ▷ s) =
      eqToHom (Strict.assoc p q s).symm ≫ ((p ◁ θ) ▷ s) ≫ eqToHom (Strict.assoc p r s) := by
  rw [Bicategory.whisker_assoc, Strict.associator_eqToIso, Strict.associator_eqToIso]
  simp [Category.assoc]

lemma whiskerRight_whiskerRight_strict {w x y z : C} {p q : w ⟶ x} (θ : p ⟶ q)
    (r : x ⟶ y) (s : y ⟶ z) :
    (θ ▷ r) ▷ s =
      eqToHom (Strict.assoc p r s) ≫ (θ ▷ (r ≫ s)) ≫ eqToHom (Strict.assoc q r s).symm := by
  rw [Bicategory.whiskerRight_comp, Strict.associator_eqToIso, Strict.associator_eqToIso]
  simp [Category.assoc]

/-- Left whiskering of a modification `Γ : β ⟶ γ` by `α : TwoNatTrans F G`. -/
def whiskerLeftMod {F G H : StrictPseudofunctor B C} (α : TwoNatTrans F G) {β γ : TwoNatTrans G H}
    (Γ : β ⟶ γ) : α.vcomp β ⟶ α.vcomp γ where
  app a := α.app a ◁ Γ.app a
  naturality {a b} f := by
    have hβ : F.map f ≫ (α.app b ≫ β.app b) = (α.app a ≫ β.app a) ≫ H.map f :=
      (α.vcomp β).naturality₁ f
    have hγ : F.map f ≫ (α.app b ≫ γ.app b) = (α.app a ≫ γ.app a) ≫ H.map f :=
      (α.vcomp γ).naturality₁ f
    calc
      (F.map f ◁ (α.app b ◁ Γ.app b)) ≫ eqToHom hγ
        = eqToHom (by rw [← Strict.assoc, α.naturality₁ f, Strict.assoc]) ≫
            (α.app a ◁ ((G.map f ◁ Γ.app b) ≫ eqToHom (γ.naturality₁ f))) ≫
            eqToHom (Strict.assoc _ _ _).symm := by
          rw [whiskerLeft_whiskerLeft_strict, whiskerLeft_congr_left (α.naturality₁ f) (Γ.app b),
            Bicategory.comp_whiskerLeft, Strict.associator_eqToIso, Strict.associator_eqToIso,
            Bicategory.whiskerLeft_comp]
          simp [Category.assoc]
      _ = eqToHom (by rw [← Strict.assoc, α.naturality₁ f, Strict.assoc]) ≫
            (α.app a ◁ (eqToHom (β.naturality₁ f) ≫ (Γ.app a ▷ H.map f))) ≫
            eqToHom (Strict.assoc _ _ _).symm := by
          rw [Γ.naturality f]
      _ = eqToHom hβ ≫ ((α.app a ◁ Γ.app a) ▷ H.map f) := by
          rw [Bicategory.whiskerLeft_comp, whiskerLeft_whiskerRight_strict]
          simp [Category.assoc]

/-- Right whiskering of a modification `Γ : α ⟶ β` by `γ : TwoNatTrans G H`. -/
def whiskerRightMod {F G H : StrictPseudofunctor B C} {α β : TwoNatTrans F G}
    (Γ : α ⟶ β) (γ : TwoNatTrans G H) : α.vcomp γ ⟶ β.vcomp γ where
  app a := Γ.app a ▷ γ.app a
  naturality {a b} f := by
    have hα : F.map f ≫ (α.app b ≫ γ.app b) = (α.app a ≫ γ.app a) ≫ H.map f :=
      (α.vcomp γ).naturality₁ f
    have hβ : F.map f ≫ (β.app b ≫ γ.app b) = (β.app a ≫ γ.app a) ≫ H.map f :=
      (β.vcomp γ).naturality₁ f
    calc
      (F.map f ◁ (Γ.app b ▷ γ.app b)) ≫ eqToHom hβ
        = eqToHom (Strict.assoc _ _ _).symm ≫ (((F.map f ◁ Γ.app b) ≫
            eqToHom (β.naturality₁ f)) ▷ γ.app b) ≫
            eqToHom (by rw [Strict.assoc, γ.naturality₁ f, ← Strict.assoc]) := by
          rw [whiskerLeft_whiskerRight_strict, Bicategory.comp_whiskerRight]
          simp [Category.assoc]
      _ = eqToHom (Strict.assoc _ _ _).symm ≫ ((eqToHom (α.naturality₁ f) ≫
            (Γ.app a ▷ G.map f)) ▷ γ.app b) ≫
            eqToHom (by rw [Strict.assoc, γ.naturality₁ f, ← Strict.assoc]) := by
          rw [Γ.naturality f]
      _ = eqToHom hα ≫ ((Γ.app a ▷ γ.app a) ▷ H.map f) := by
          rw [Bicategory.comp_whiskerRight, whiskerRight_whiskerRight_strict,
            whiskerRight_congr_right (Γ.app a) (γ.naturality₁ f),
            whiskerRight_whiskerRight_strict (Γ.app a) (γ.app a) (H.map f)]
          simp [Category.assoc, eqToHom_trans]

end Whiskering

end TwoNatTrans

end TwoNatTrans

end StrictPseudofunctor

/-! ### Functor 2-Categories and Bicategories `[B, C]`, `Psd[B, C]`, `Lax[B, C]`, `CoLax[B, C]` -/

section FunctorTwoCategories

/-- Object wrapper for `[B, C]` (`StrictTwoFunctorCat B C`): strict 2-functors, strict 2-natural
transformations, and modifications. -/
@[ext]
structure StrictTwoFunctorCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] where
  /-- Wrap a `StrictPseudofunctor B C`. -/
  of ::
  /-- Underlying `StrictPseudofunctor B C`. -/
  as : StrictPseudofunctor B C

namespace StrictTwoFunctorCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]

/-- `CategoryStruct` on `StrictTwoFunctorCat B C` (`[B, C]`). -/
instance instCategoryStruct : CategoryStruct (StrictTwoFunctorCat B C) where
  Hom F G := StrictPseudofunctor.TwoNatTrans F.as G.as
  id F := StrictPseudofunctor.TwoNatTrans.id F.as
  comp α β := α.vcomp β

@[simp] lemma id_app (F : StrictTwoFunctorCat B C) (a : B) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.as.obj a) := rfl

@[simp] lemma comp_app {F G H : StrictTwoFunctorCat B C} (α : F ⟶ G) (β : G ⟶ H) (a : B) :
    (α ≫ β).app a = α.app a ≫ β.app a := rfl

lemma hom_ext {F G : StrictTwoFunctorCat B C} {α β : F ⟶ G} (h : ∀ a, α.app a = β.app a) :
    α = β :=
  StrictPseudofunctor.TwoNatTrans.ext (funext h)

lemma id_comp_hom {F G : StrictTwoFunctorCat B C} (α : F ⟶ G) : 𝟙 F ≫ α = α :=
  hom_ext fun a ↦ Strict.id_comp (α.app a)

lemma comp_id_hom {F G : StrictTwoFunctorCat B C} (α : F ⟶ G) : α ≫ 𝟙 G = α :=
  hom_ext fun a ↦ Strict.comp_id (α.app a)

lemma assoc_hom {F G H I : StrictTwoFunctorCat B C} (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ I) :
    (α ≫ β) ≫ γ = α ≫ (β ≫ γ) :=
  hom_ext fun a ↦ Strict.assoc (α.app a) (β.app a) (γ.app a)

/-- Hom-category structure on `StrictTwoFunctorCat B C`. -/
instance instCategoryHom (F G : StrictTwoFunctorCat B C) : Category.{max u₁ w₂} (F ⟶ G) :=
  StrictPseudofunctor.TwoNatTrans.instCategory F.as G.as

lemma mod_ext {F G : StrictTwoFunctorCat B C} {α β : F ⟶ G} {Γ Δ : α ⟶ β}
    (h : ∀ a, Γ.app a = Δ.app a) : Γ = Δ :=
  StrictPseudofunctor.TwoNatTrans.Modification.ext (funext h)

@[simp] lemma mod_id_app {F G : StrictTwoFunctorCat B C} (α : F ⟶ G) (a : B) :
    (𝟙 α : α ⟶ α).app a = 𝟙 (α.app a) := rfl

@[simp] lemma mod_comp_app {F G : StrictTwoFunctorCat B C} {α β γ : F ⟶ G}
    (Γ : α ⟶ β) (Δ : β ⟶ γ) (a : B) :
    (Γ ≫ Δ).app a = Γ.app a ≫ Δ.app a := rfl

@[simp] lemma mod_eqToHom_app {F G : StrictTwoFunctorCat B C} {α β : F ⟶ G}
    (h : α = β) (a : B) :
    (eqToHom h : α ⟶ β).app a = eqToHom (congrArg (fun t : F ⟶ G ↦ t.app a) h) := by
  cases h; rfl

/-- Bicategory structure on `StrictTwoFunctorCat B C` (`[B, C]`). -/
instance instBicategory : Bicategory (StrictTwoFunctorCat B C) where
  toCategoryStruct := instCategoryStruct
  homCategory := instCategoryHom
  whiskerLeft {_ _ _} α {_ _} Γ := StrictPseudofunctor.TwoNatTrans.whiskerLeftMod α Γ
  whiskerRight {_ _ _} {_ _} Γ β := StrictPseudofunctor.TwoNatTrans.whiskerRightMod Γ β
  associator {_ _ _ _} α β γ := eqToIso (assoc_hom α β γ)
  leftUnitor {_ _} α := eqToIso (id_comp_hom α)
  rightUnitor {_ _} α := eqToIso (comp_id_hom α)
  whiskerLeft_id {_ _ _} α β := mod_ext fun a ↦ Bicategory.whiskerLeft_id (α.app a) (β.app a)
  whiskerLeft_comp {_ _ _} α {_ _ _} Γ Δ := mod_ext fun a ↦
    Bicategory.whiskerLeft_comp (α.app a) (Γ.app a) (Δ.app a)
  id_whiskerLeft {_ _} {_ _} Γ := mod_ext fun a ↦ by
    dsimp [StrictPseudofunctor.TwoNatTrans.whiskerLeftMod]
    simp [Strict.leftUnitor_eqToIso]
  comp_whiskerLeft {_ _ _ _} α β {_ _} Γ := mod_ext fun a ↦ by
    dsimp [StrictPseudofunctor.TwoNatTrans.whiskerLeftMod]
    simp [Strict.associator_eqToIso]
  id_whiskerRight {_ _ _} α β := mod_ext fun a ↦ Bicategory.id_whiskerRight (α.app a) (β.app a)
  comp_whiskerRight {_ _ _} {_ _ _} Γ Δ β := mod_ext fun a ↦
    Bicategory.comp_whiskerRight (Γ.app a) (Δ.app a) (β.app a)
  whiskerRight_id {_ _} {_ _} Γ := mod_ext fun a ↦ by
    dsimp [StrictPseudofunctor.TwoNatTrans.whiskerRightMod]
    simp [Strict.rightUnitor_eqToIso]
  whiskerRight_comp {_ _ _ _} {_ _} Γ α β := mod_ext fun a ↦ by
    dsimp [StrictPseudofunctor.TwoNatTrans.whiskerRightMod]
    simp [Strict.associator_eqToIso]
  whisker_assoc {_ _ _ _} α {_ _} Γ β := mod_ext fun a ↦ by
    dsimp [StrictPseudofunctor.TwoNatTrans.whiskerLeftMod,
      StrictPseudofunctor.TwoNatTrans.whiskerRightMod]
    simp [Strict.associator_eqToIso]
  whisker_exchange {_ _ _} {_ _} {_ _} Γ Δ := mod_ext fun a ↦
    Bicategory.whisker_exchange (Γ.app a) (Δ.app a)
  pentagon {_ _ _ _ _} α β γ δ := mod_ext fun a ↦ by
    have h₁ : (eqToHom (assoc_hom α β γ) : (α ≫ β) ≫ γ ⟶ α ≫ (β ≫ γ)).app a =
        eqToHom (Strict.assoc (α.app a) (β.app a) (γ.app a)) := by
      rw [mod_eqToHom_app]
    have h₂ :
        (eqToHom (assoc_hom α (β ≫ γ) δ) : (α ≫ (β ≫ γ)) ≫ δ ⟶ α ≫ ((β ≫ γ) ≫ δ)).app a =
          eqToHom (Strict.assoc (α.app a) (β.app a ≫ γ.app a) (δ.app a)) := by
      rw [mod_eqToHom_app]
    have h₃ : (eqToHom (assoc_hom β γ δ) : (β ≫ γ) ≫ δ ⟶ β ≫ (γ ≫ δ)).app a =
        eqToHom (Strict.assoc (β.app a) (γ.app a) (δ.app a)) := by
      rw [mod_eqToHom_app]
    have h₄ :
        (eqToHom (assoc_hom (α ≫ β) γ δ) : ((α ≫ β) ≫ γ) ≫ δ ⟶ (α ≫ β) ≫ (γ ≫ δ)).app a =
          eqToHom (Strict.assoc (α.app a ≫ β.app a) (γ.app a) (δ.app a)) := by
      rw [mod_eqToHom_app]
    have h₅ :
        (eqToHom (assoc_hom α β (γ ≫ δ)) : (α ≫ β) ≫ (γ ≫ δ) ⟶ α ≫ (β ≫ (γ ≫ δ))).app a =
          eqToHom (Strict.assoc (α.app a) (β.app a) (γ.app a ≫ δ.app a)) := by
      rw [mod_eqToHom_app]
    dsimp only [StrictPseudofunctor.TwoNatTrans.whiskerLeftMod,
      StrictPseudofunctor.TwoNatTrans.whiskerRightMod, mod_comp_app, eqToIso.hom]
    rw [h₁, h₂, h₃, h₄, h₅, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]
  triangle {_ _ _} α β := mod_ext fun a ↦ by
    have h₁ : (eqToHom (assoc_hom α (𝟙 _) β) : (α ≫ 𝟙 _) ≫ β ⟶ α ≫ (𝟙 _ ≫ β)).app a =
        eqToHom (Strict.assoc (α.app a) (𝟙 _) (β.app a)) := by
      rw [mod_eqToHom_app]
    have h₂ : (eqToHom (id_comp_hom β) : 𝟙 _ ≫ β ⟶ β).app a =
        eqToHom (Strict.id_comp (β.app a)) := by
      rw [mod_eqToHom_app]
    have h₃ : (eqToHom (comp_id_hom α) : α ≫ 𝟙 _ ⟶ α).app a =
        eqToHom (Strict.comp_id (α.app a)) := by
      rw [mod_eqToHom_app]
    dsimp only [StrictPseudofunctor.TwoNatTrans.whiskerLeftMod,
      StrictPseudofunctor.TwoNatTrans.whiskerRightMod, mod_comp_app, eqToIso.hom]
    rw [h₁, h₂, h₃, Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

/-- `StrictTwoFunctorCat B C` (`[B, C]`) is a strict 2-category. -/
instance instStrict : Bicategory.Strict (StrictTwoFunctorCat B C) where
  id_comp := id_comp_hom
  comp_id := comp_id_hom
  assoc := assoc_hom
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end StrictTwoFunctorCat

/-- Helper pulling back a `Bicategory` structure along an object map `obj : X → Y`. -/
@[instance_reducible]
def inducedBicategoryOf {X : Type*} {Y : Type u₃} [Bicategory.{w₃, v₃} Y]
    (obj : X → Y) : Bicategory.{w₃, v₃} X where
  Hom F G := obj F ⟶ obj G
  id F := 𝟙 (obj F)
  comp α β := α ≫ β
  homCategory F G := inferInstanceAs (Category.{w₃} (obj F ⟶ obj G))
  whiskerLeft {_ _ _} α {_ _} Γ := α ◁ Γ
  whiskerRight {_ _ _} {_ _} Γ β := Γ ▷ β
  associator {_ _ _ _} α β γ := α_ α β γ
  leftUnitor {_ _} α := λ_ α
  rightUnitor {_ _} α := ρ_ α
  whiskerLeft_id {_ _ _} α β := Bicategory.whiskerLeft_id α β
  whiskerLeft_comp {_ _ _} α {_ _ _} Γ Δ := Bicategory.whiskerLeft_comp α Γ Δ
  id_whiskerLeft {_ _} {_ _} Γ := Bicategory.id_whiskerLeft Γ
  comp_whiskerLeft {_ _ _ _} α β {_ _} Γ := Bicategory.comp_whiskerLeft α β Γ
  id_whiskerRight {_ _ _} α β := Bicategory.id_whiskerRight α β
  comp_whiskerRight {_ _ _} {_ _ _} Γ Δ β := Bicategory.comp_whiskerRight Γ Δ β
  whiskerRight_id {_ _} {_ _} Γ := Bicategory.whiskerRight_id Γ
  whiskerRight_comp {_ _ _ _} {_ _} Γ α β := Bicategory.whiskerRight_comp Γ α β
  whisker_assoc {_ _ _ _} α {_ _} Γ β := Bicategory.whisker_assoc α Γ β
  whisker_exchange {_ _ _} {_ _} {_ _} Γ Δ := Bicategory.whisker_exchange Γ Δ
  pentagon {_ _ _ _ _} α β γ δ := Bicategory.pentagon α β γ δ
  triangle {_ _ _} α β := Bicategory.triangle α β

/-- Object wrapper for `Psd[B, C]` (`PsdTwoFunctorCat B C`): strict 2-functors, pseudonatural
(`StrongTrans`) transformations, and modifications. -/
@[ext]
structure PsdTwoFunctorCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] where
  /-- Wrap a `StrictPseudofunctor B C`. -/
  of ::
  /-- Underlying `StrictPseudofunctor B C`. -/
  as : StrictPseudofunctor B C

namespace PsdTwoFunctorCat

open scoped CategoryTheory.Pseudofunctor.StrongTrans in
/-- Induced bicategory structure on `PsdTwoFunctorCat B C` (`Psd[B, C]`). -/
instance instBicategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] : Bicategory (PsdTwoFunctorCat B C) :=
  inducedBicategoryOf (fun F : PsdTwoFunctorCat B C ↦ F.as.toPseudofunctor)

end PsdTwoFunctorCat

/-- Object wrapper for `Lax[B, C]` (`LaxTwoFunctorCat B C`): strict 2-functors, lax natural
transformations (`Oplax.LaxTrans`), and modifications. -/
@[ext]
structure LaxTwoFunctorCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] where
  /-- Wrap a `StrictPseudofunctor B C`. -/
  of ::
  /-- Underlying `StrictPseudofunctor B C`. -/
  as : StrictPseudofunctor B C

namespace LaxTwoFunctorCat

open scoped CategoryTheory.Oplax.LaxTrans CategoryTheory.Oplax.LaxTrans.OplaxFunctor

/-- Induced bicategory structure on `LaxTwoFunctorCat B C` (`Lax[B, C]`). -/
instance instBicategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] : Bicategory (LaxTwoFunctorCat B C) :=
  inducedBicategoryOf (fun F : LaxTwoFunctorCat B C ↦ F.as.toPseudofunctor.toOplax)

/-- Underlying `Oplax.LaxTrans` of a 1-morphism in `LaxTwoFunctorCat B C`. -/
abbrev toLaxTrans {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : LaxTwoFunctorCat B C} (η : F ⟶ G) :
    Oplax.LaxTrans F.as.toPseudofunctor.toOplax G.as.toPseudofunctor.toOplax := η

lemma laxTrans_mk_eq {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : B ⥤ᵒᵖᴸ C}
    {app₁ app₂ : ∀ a, F.obj a ⟶ G.obj a}
    {nat₁ : ∀ {a b : B} (f : a ⟶ b), app₁ a ≫ G.map f ⟶ F.map f ≫ app₁ b}
    {nat₂ : ∀ {a b : B} (f : a ⟶ b), app₂ a ≫ G.map f ⟶ F.map f ≫ app₂ b}
    {h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃}
    (ha : ∀ a, app₁ a = app₂ a)
    (hn : ∀ {a b : B} (f : a ⟶ b),
      eqToHom (congrArg (· ≫ G.map f) (ha a)) ≫ nat₂ f =
        nat₁ f ≫ eqToHom (congrArg (F.map f ≫ ·) (ha b))) :
    Oplax.LaxTrans.mk app₁ nat₁ h₁₁ h₁₂ h₁₃ = Oplax.LaxTrans.mk app₂ nat₂ h₂₁ h₂₂ h₂₃ := by
  have happ : app₁ = app₂ := funext ha
  subst happ
  congr
  funext a b f
  simpa using (hn f).symm

lemma mod_eqToHom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : LaxTwoFunctorCat B C} {η₁ η₂ : F ⟶ G} (h : η₁ = η₂) (a : B) :
    ((eqToHom h : η₁ ⟶ η₂) : Oplax.LaxTrans.Hom (toLaxTrans η₁) (toLaxTrans η₂)).as.app a =
      eqToHom (congrArg (fun t : F ⟶ G ↦ (toLaxTrans t).app a) h) := by
  cases h; rfl

lemma id_comp_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F G : LaxTwoFunctorCat B C} (η : F ⟶ G) : 𝟙 F ≫ η = η := by
  change Oplax.LaxTrans.vComp (Oplax.LaxTrans.id _) (toLaxTrans η) = toLaxTrans η
  rcases η with ⟨app, nat, _, _, _⟩
  dsimp [toLaxTrans, Oplax.LaxTrans.vComp, Oplax.LaxTrans.vCompApp,
    Oplax.LaxTrans.vCompNaturality, Oplax.LaxTrans.id]
  refine laxTrans_mk_eq (fun a ↦ Strict.id_comp (app a)) (fun f ↦ ?_)
  simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

lemma comp_id_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F G : LaxTwoFunctorCat B C} (η : F ⟶ G) : η ≫ 𝟙 G = η := by
  change Oplax.LaxTrans.vComp (toLaxTrans η) (Oplax.LaxTrans.id _) = toLaxTrans η
  rcases η with ⟨app, nat, _, _, _⟩
  dsimp [toLaxTrans, Oplax.LaxTrans.vComp, Oplax.LaxTrans.vCompApp,
    Oplax.LaxTrans.vCompNaturality, Oplax.LaxTrans.id]
  refine laxTrans_mk_eq (fun a ↦ Strict.comp_id (app a)) (fun f ↦ ?_)
  simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

lemma assoc_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F G H I : LaxTwoFunctorCat B C} (η : F ⟶ G) (θ : G ⟶ H) (ι : H ⟶ I) :
    (η ≫ θ) ≫ ι = η ≫ (θ ≫ ι) := by
  change Oplax.LaxTrans.vComp (Oplax.LaxTrans.vComp (toLaxTrans η) (toLaxTrans θ))
      (toLaxTrans ι) =
    Oplax.LaxTrans.vComp (toLaxTrans η) (Oplax.LaxTrans.vComp (toLaxTrans θ) (toLaxTrans ι))
  rcases η with ⟨app₁, nat₁, _, _, _⟩
  rcases θ with ⟨app₂, nat₂, _, _, _⟩
  rcases ι with ⟨app₃, nat₃, _, _, _⟩
  dsimp [toLaxTrans, Oplax.LaxTrans.vComp, Oplax.LaxTrans.vCompApp,
    Oplax.LaxTrans.vCompNaturality]
  refine laxTrans_mk_eq (fun a ↦ Strict.assoc (app₁ a) (app₂ a) (app₃ a)) (fun f ↦ ?_)
  dsimp [Oplax.LaxTrans.vCompNaturality, Oplax.LaxTrans.vCompApp]
  simp [Strict.associator_eqToIso]

/-- When the target `C` is a strict 2-category, `LaxTwoFunctorCat B C` (`Lax[B, C]`) is a strict
2-category. -/
instance instStrict {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] :
    Bicategory.Strict (LaxTwoFunctorCat B C) where
  id_comp := id_comp_hom
  comp_id := comp_id_hom
  assoc := assoc_hom
  leftUnitor_eqToIso η := by
    apply Iso.ext
    refine Oplax.LaxTrans.Hom.ext (Oplax.LaxTrans.Modification.ext (funext fun a ↦ ?_))
    dsimp only [eqToIso.hom]
    rw [mod_eqToHom_app]
    change (λ_ ((toLaxTrans η).app a)).hom = _
    rw [Strict.leftUnitor_eqToIso]; rfl
  rightUnitor_eqToIso η := by
    apply Iso.ext
    refine Oplax.LaxTrans.Hom.ext (Oplax.LaxTrans.Modification.ext (funext fun a ↦ ?_))
    dsimp only [eqToIso.hom]
    rw [mod_eqToHom_app]
    change (ρ_ ((toLaxTrans η).app a)).hom = _
    rw [Strict.rightUnitor_eqToIso]; rfl
  associator_eqToIso η θ ι := by
    apply Iso.ext
    refine Oplax.LaxTrans.Hom.ext (Oplax.LaxTrans.Modification.ext (funext fun a ↦ ?_))
    dsimp only [eqToIso.hom]
    rw [mod_eqToHom_app]
    change (α_ ((toLaxTrans η).app a) ((toLaxTrans θ).app a) ((toLaxTrans ι).app a)).hom = _
    rw [Strict.associator_eqToIso]; rfl

end LaxTwoFunctorCat

/-- Object wrapper for `CoLax[B, C]` (`ColaxTwoFunctorCat B C`): strict 2-functors, colax
(`Oplax.OplaxTrans`) natural transformations, and modifications. -/
@[ext]
structure ColaxTwoFunctorCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] where
  /-- Wrap a `StrictPseudofunctor B C`. -/
  of ::
  /-- Underlying `StrictPseudofunctor B C`. -/
  as : StrictPseudofunctor B C

namespace ColaxTwoFunctorCat

open scoped CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

/-- Induced bicategory structure on `ColaxTwoFunctorCat B C` (`CoLax[B, C]`). -/
instance instBicategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] : Bicategory (ColaxTwoFunctorCat B C) :=
  inducedBicategoryOf (fun F : ColaxTwoFunctorCat B C ↦ F.as.toPseudofunctor.toOplax)

/-- Underlying `Oplax.OplaxTrans` of a 1-morphism in `ColaxTwoFunctorCat B C`. -/
abbrev toOplaxTrans {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : ColaxTwoFunctorCat B C} (η : F ⟶ G) :
    Oplax.OplaxTrans F.as.toPseudofunctor.toOplax G.as.toPseudofunctor.toOplax := η

lemma oplaxTrans_mk_eq {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : B ⥤ᵒᵖᴸ C}
    {app₁ app₂ : ∀ a, F.obj a ⟶ G.obj a}
    {nat₁ : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app₁ b ⟶ app₁ a ≫ G.map f}
    {nat₂ : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app₂ b ⟶ app₂ a ≫ G.map f}
    {h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃}
    (ha : ∀ a, app₁ a = app₂ a)
    (hn : ∀ {a b : B} (f : a ⟶ b),
      eqToHom (congrArg (F.map f ≫ ·) (ha b)) ≫ nat₂ f =
        nat₁ f ≫ eqToHom (congrArg (· ≫ G.map f) (ha a))) :
    Oplax.OplaxTrans.mk app₁ nat₁ h₁₁ h₁₂ h₁₃ = Oplax.OplaxTrans.mk app₂ nat₂ h₂₁ h₂₂ h₂₃ := by
  have happ : app₁ = app₂ := funext ha
  subst happ
  congr
  funext a b f
  simpa using (hn f).symm

lemma mod_eqToHom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : ColaxTwoFunctorCat B C} {η₁ η₂ : F ⟶ G} (h : η₁ = η₂) (a : B) :
    ((eqToHom h : η₁ ⟶ η₂) : Oplax.OplaxTrans.Hom (toOplaxTrans η₁) (toOplaxTrans η₂)).as.app a =
      eqToHom (congrArg (fun t : F ⟶ G ↦ (toOplaxTrans t).app a) h) := by
  cases h; rfl

lemma id_comp_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F G : ColaxTwoFunctorCat B C} (η : F ⟶ G) : 𝟙 F ≫ η = η := by
  change Oplax.OplaxTrans.vcomp (Oplax.OplaxTrans.id _) (toOplaxTrans η) = toOplaxTrans η
  rcases η with ⟨app, nat, _, _, _⟩
  dsimp [toOplaxTrans, Oplax.OplaxTrans.vcomp, Oplax.OplaxTrans.id]
  refine oplaxTrans_mk_eq (fun a ↦ Strict.id_comp (app a)) (fun f ↦ ?_)
  simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

lemma comp_id_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F G : ColaxTwoFunctorCat B C} (η : F ⟶ G) : η ≫ 𝟙 G = η := by
  change Oplax.OplaxTrans.vcomp (toOplaxTrans η) (Oplax.OplaxTrans.id _) = toOplaxTrans η
  rcases η with ⟨app, nat, _, _, _⟩
  dsimp [toOplaxTrans, Oplax.OplaxTrans.vcomp, Oplax.OplaxTrans.id]
  refine oplaxTrans_mk_eq (fun a ↦ Strict.comp_id (app a)) (fun f ↦ ?_)
  simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

lemma assoc_hom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F G H I : ColaxTwoFunctorCat B C} (η : F ⟶ G) (θ : G ⟶ H) (ι : H ⟶ I) :
    (η ≫ θ) ≫ ι = η ≫ (θ ≫ ι) := by
  change Oplax.OplaxTrans.vcomp (Oplax.OplaxTrans.vcomp (toOplaxTrans η) (toOplaxTrans θ))
      (toOplaxTrans ι) =
    Oplax.OplaxTrans.vcomp (toOplaxTrans η)
      (Oplax.OplaxTrans.vcomp (toOplaxTrans θ) (toOplaxTrans ι))
  rcases η with ⟨app₁, nat₁, _, _, _⟩
  rcases θ with ⟨app₂, nat₂, _, _, _⟩
  rcases ι with ⟨app₃, nat₃, _, _, _⟩
  dsimp [toOplaxTrans, Oplax.OplaxTrans.vcomp]
  refine oplaxTrans_mk_eq (fun a ↦ Strict.assoc (app₁ a) (app₂ a) (app₃ a)) (fun f ↦ ?_)
  simp [Strict.associator_eqToIso]

/-- When the target `C` is a strict 2-category, `ColaxTwoFunctorCat B C` (`CoLax[B, C]`) is a
strict 2-category. -/
instance instStrict {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] :
    Bicategory.Strict (ColaxTwoFunctorCat B C) where
  id_comp := id_comp_hom
  comp_id := comp_id_hom
  assoc := assoc_hom
  leftUnitor_eqToIso η := by
    apply Iso.ext
    refine Oplax.OplaxTrans.Hom.ext (Oplax.OplaxTrans.Modification.ext (funext fun a ↦ ?_))
    dsimp only [eqToIso.hom]
    rw [mod_eqToHom_app]
    change (λ_ ((toOplaxTrans η).app a)).hom = _
    rw [Strict.leftUnitor_eqToIso]; rfl
  rightUnitor_eqToIso η := by
    apply Iso.ext
    refine Oplax.OplaxTrans.Hom.ext (Oplax.OplaxTrans.Modification.ext (funext fun a ↦ ?_))
    dsimp only [eqToIso.hom]
    rw [mod_eqToHom_app]
    change (ρ_ ((toOplaxTrans η).app a)).hom = _
    rw [Strict.rightUnitor_eqToIso]; rfl
  associator_eqToIso η θ ι := by
    apply Iso.ext
    refine Oplax.OplaxTrans.Hom.ext (Oplax.OplaxTrans.Modification.ext (funext fun a ↦ ?_))
    dsimp only [eqToIso.hom]
    rw [mod_eqToHom_app]
    change (α_ ((toOplaxTrans η).app a) ((toOplaxTrans θ).app a) ((toOplaxTrans ι).app a)).hom = _
    rw [Strict.associator_eqToIso]; rfl

end ColaxTwoFunctorCat

/-- Object wrapper for `Hom_l[B, C]` (`PseudofunctorLaxCat B C`): pseudofunctors, lax natural
transformations (`Oplax.LaxTrans`), and modifications. -/
@[ext]
structure PseudofunctorLaxCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] where
  /-- Wrap a `Pseudofunctor B C`. -/
  of ::
  /-- Underlying `Pseudofunctor B C`. -/
  as : B ⥤ᵖ C

namespace PseudofunctorLaxCat

open scoped CategoryTheory.Oplax.LaxTrans CategoryTheory.Oplax.LaxTrans.OplaxFunctor in
/-- Induced bicategory structure on `PseudofunctorLaxCat B C` (`Hom_l[B, C]`). -/
instance instBicategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] : Bicategory (PseudofunctorLaxCat B C) :=
  inducedBicategoryOf (fun F : PseudofunctorLaxCat B C ↦ F.as.toOplax)

end PseudofunctorLaxCat

/-- Object wrapper for `Hom_c[B, C]` (`PseudofunctorColaxCat B C`): pseudofunctors, colax
(`Oplax.OplaxTrans`) natural transformations, and modifications. -/
@[ext]
structure PseudofunctorColaxCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] where
  /-- Wrap a `Pseudofunctor B C`. -/
  of ::
  /-- Underlying `Pseudofunctor B C`. -/
  as : B ⥤ᵖ C

namespace PseudofunctorColaxCat

open scoped CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor in
/-- Induced bicategory structure on `PseudofunctorColaxCat B C` (`Hom_c[B, C]`). -/
instance instBicategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] : Bicategory (PseudofunctorColaxCat B C) :=
  inducedBicategoryOf (fun F : PseudofunctorColaxCat B C ↦ F.as.toOplax)

end PseudofunctorColaxCat

end FunctorTwoCategories

/-! ### Icons (Identity-Component Oplax Natural Transformations) -/

section Icons

namespace LaxFunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- An *icon* `α : Icon F G` (Lack 2010) between lax functors `F G : B ⥤ᴸ C` is an oplax
natural transformation (`Lax.OplaxTrans F G`) whose object assignments agree
(`obj_eq : ∀ a, F.obj a = G.obj a`) and whose 1-morphism components are identities
(`app a = eqToHom (obj_eq a)`). -/
structure Icon (F G : B ⥤ᴸ C) extends Lax.OplaxTrans F G where
  /-- Equality of object assignments `F.obj a = G.obj a`. -/
  obj_eq (a : B) : F.obj a = G.obj a
  /-- Every 1-morphism component `app a` is the identity `eqToHom (obj_eq a)`. -/
  app_eq (a : B) : app a = eqToHom (obj_eq a) := by cat_disch

namespace Icon

@[ext]
lemma ext {F G : B ⥤ᴸ C} {α β : Icon F G}
    (h : α.toOplaxTrans = β.toOplaxTrans) : α = β := by
  rcases α with ⟨t₁, o₁, a₁⟩
  rcases β with ⟨t₂, o₂, a₂⟩
  dsimp at h
  subst h
  rfl

/-- Identity icon on a lax functor `F : B ⥤ᴸ C`. -/
def id (F : B ⥤ᴸ C) : Icon F F where
  toOplaxTrans := Lax.OplaxTrans.id F
  obj_eq _ := rfl
  app_eq _ := rfl

@[simp]
lemma id_app (F : B ⥤ᴸ C) (a : B) : (id F).app a = 𝟙 (F.obj a) := rfl

/-- Vertical composition of icons between lax functors into a strict 2-category `C`. -/
def vComp [Bicategory.Strict C] {F G H : B ⥤ᴸ C} (α : Icon F G) (β : Icon G H) : Icon F H where
  toOplaxTrans := Lax.OplaxTrans.vComp α.toOplaxTrans β.toOplaxTrans
  obj_eq a := (α.obj_eq a).trans (β.obj_eq a)
  app_eq a := by
    change α.app a ≫ β.app a = eqToHom _
    rw [α.app_eq a, β.app_eq a, eqToHom_trans]

@[simp]
lemma vComp_app [Bicategory.Strict C] {F G H : B ⥤ᴸ C} (α : Icon F G) (β : Icon G H) (a : B) :
    (α.vComp β).app a = α.app a ≫ β.app a := rfl

end Icon

end LaxFunctor

/-- Object wrapper for the category `LaxFunctorIconCat B C` of lax functors `B ⥤ᴸ C` and icons
between them. -/
@[ext]
structure LaxFunctorIconCat (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] where
  /-- Wrap a lax functor `B ⥤ᴸ C`. -/
  of ::
  /-- Underlying lax functor `B ⥤ᴸ C`. -/
  as : B ⥤ᴸ C

namespace LaxFunctorIconCat

lemma laxOplaxTrans_mk_eq {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F G : B ⥤ᴸ C}
    {app₁ app₂ : ∀ a, F.obj a ⟶ G.obj a}
    {nat₁ : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app₁ b ⟶ app₁ a ≫ G.map f}
    {nat₂ : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app₂ b ⟶ app₂ a ≫ G.map f}
    {h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃}
    (ha : ∀ a, app₁ a = app₂ a)
    (hn : ∀ {a b : B} (f : a ⟶ b),
      eqToHom (congrArg (F.map f ≫ ·) (ha b)) ≫ nat₂ f =
        nat₁ f ≫ eqToHom (congrArg (· ≫ G.map f) (ha a))) :
    Lax.OplaxTrans.mk app₁ nat₁ h₁₁ h₁₂ h₁₃ = Lax.OplaxTrans.mk app₂ nat₂ h₂₁ h₂₂ h₂₃ := by
  have happ : app₁ = app₂ := funext ha
  subst happ
  congr
  funext a b f
  simpa using (hn f).symm

/-- Category structure on `LaxFunctorIconCat B C` with lax functors as objects and icons as
morphisms. -/
instance instCategory {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] :
    Category (LaxFunctorIconCat B C) where
  Hom F G := LaxFunctor.Icon F.as G.as
  id F := LaxFunctor.Icon.id F.as
  comp α β := α.vComp β
  id_comp α := LaxFunctor.Icon.ext <| by
    rcases α with ⟨⟨app, nat, _, _, _⟩, _, _⟩
    dsimp [LaxFunctor.Icon.vComp, LaxFunctor.Icon.id, Lax.OplaxTrans.vComp,
      Lax.OplaxTrans.vCompApp, Lax.OplaxTrans.vCompNaturality, Lax.OplaxTrans.id]
    refine laxOplaxTrans_mk_eq (fun a ↦ Strict.id_comp (app a)) (fun f ↦ ?_)
    simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  comp_id α := LaxFunctor.Icon.ext <| by
    rcases α with ⟨⟨app, nat, _, _, _⟩, _, _⟩
    dsimp [LaxFunctor.Icon.vComp, LaxFunctor.Icon.id, Lax.OplaxTrans.vComp,
      Lax.OplaxTrans.vCompApp, Lax.OplaxTrans.vCompNaturality, Lax.OplaxTrans.id]
    refine laxOplaxTrans_mk_eq (fun a ↦ Strict.comp_id (app a)) (fun f ↦ ?_)
    simp [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  assoc α β γ := LaxFunctor.Icon.ext <| by
    rcases α with ⟨⟨app₁, nat₁, _, _, _⟩, _, _⟩
    rcases β with ⟨⟨app₂, nat₂, _, _, _⟩, _, _⟩
    rcases γ with ⟨⟨app₃, nat₃, _, _, _⟩, _, _⟩
    dsimp [LaxFunctor.Icon.vComp, Lax.OplaxTrans.vComp, Lax.OplaxTrans.vCompApp,
      Lax.OplaxTrans.vCompNaturality]
    refine laxOplaxTrans_mk_eq (fun a ↦ Strict.assoc (app₁ a) (app₂ a) (app₃ a)) (fun f ↦ ?_)
    dsimp [Lax.OplaxTrans.vCompNaturality, Lax.OplaxTrans.vCompApp]
    simp [Strict.associator_eqToIso]

end LaxFunctorIconCat

/-! ### Non-Degenerate Separation Witness in `Cat` -/

/-- Constant strict 2-functor sending every object of `LocallyDiscrete (Fin 2)` to
`Cat.of (Fin 2)`. -/
def constFin2Functor : StrictPseudofunctor (LocallyDiscrete (Fin 2)) Cat.{0, 0} :=
  StrictPseudofunctor.mk'
    { obj := fun _ ↦ Cat.of (Fin 2)
      map := fun _ ↦ 𝟙 (Cat.of (Fin 2))
      map₂ := fun _ ↦ 𝟙 (𝟙 (Cat.of (Fin 2)))
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ (Category.id_comp _).symm
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ (Strict.id_comp _).symm
      map₂_whisker_left := by intro _ _ _ _ _ _ _; simp
      map₂_whisker_right := by intro _ _ _ _ _ _ _; simp
      map₂_left_unitor := by intro _ _ _; simp [Strict.leftUnitor_eqToIso]
      map₂_right_unitor := by intro _ _ _; simp [Strict.rightUnitor_eqToIso]
      map₂_associator := by intro _ _ _ _ _ _ _; simp [Strict.associator_eqToIso] }

/-- Underlying functor on `Fin 2` swapping `const 1` at `0` and `const 0` at `1`. -/
def colaxStepFunctor (i : Fin 2) : Fin 2 ⥤ Fin 2 :=
  if i = 0 then (Functor.const (Fin 2)).obj (1 : Fin 2)
  else (Functor.const (Fin 2)).obj (0 : Fin 2)

/-- Component family on `LocallyDiscrete (Fin 2)` swapping `const 1` at `0` and `const 0` at `1`. -/
def colaxStepApp (a : LocallyDiscrete (Fin 2)) : Cat.of (Fin 2) ⟶ Cat.of (Fin 2) :=
  (colaxStepFunctor a.as).toCatHom

lemma fin2_hom_subsingleton (x y : Fin 2) : Subsingleton (x ⟶ y) :=
  inferInstance

/-- Natural transformation component of `colaxStepTrans` on `f : a ⟶ b` in
`LocallyDiscrete (Fin 2)`. -/
def colaxStepNatTrans {a b : LocallyDiscrete (Fin 2)} (f : a ⟶ b) :
    colaxStepFunctor b.as ⟶ colaxStepFunctor a.as where
  app x := by
    unfold colaxStepFunctor
    split_ifs with hb ha ha'
    · exact 𝟙 (1 : Fin 2)
    · exfalso
      have hle : a.as ≤ b.as := leOfHom f.as
      omega
    · exact (homOfLE (Nat.zero_le 1) : (0 : Fin 2) ⟶ (1 : Fin 2))
    · exact 𝟙 (0 : Fin 2)
  naturality _ _ _ := fin2_hom_subsingleton _ _ |>.elim _ _

/-- Colax natural transformation on `constFin2Functor` with non-invertible step 2-cell on
`0 ⟶ 1`. -/
def colaxStepTrans :
    Oplax.OplaxTrans constFin2Functor.toPseudofunctor.toOplax
      constFin2Functor.toPseudofunctor.toOplax where
  app := colaxStepApp
  naturality {_ _} f :=
    Cat.Hom₂.ofNatTrans
      { app := fun x ↦ (colaxStepNatTrans f).app x
        naturality := fun _ _ _ ↦ fin2_hom_subsingleton _ _ |>.elim _ _ }
  naturality_naturality {a b f g} η := by
    have hfg : f = g := LocallyDiscrete.eq_of_hom η
    subst hfg
    ext x
    exact fin2_hom_subsingleton _ _ |>.elim _ _
  naturality_id a := by
    ext x
    exact fin2_hom_subsingleton _ _ |>.elim _ _
  naturality_comp f g := by
    ext x
    exact fin2_hom_subsingleton _ _ |>.elim _ _

/-- There exist strict 2-functors `F, G : LocallyDiscrete (Fin 2) → Cat.{0, 0}` and a colax natural
transformation `α : ColaxTwoFunctorCat.of F ⟶ ColaxTwoFunctorCat.of G` whose naturality 2-cell on
`0 ⟶ 1` is non-invertible (hence `α` does not arise from any pseudonatural `StrongTrans` or strict
`TwoNatTrans`). -/
theorem exists_nontrivial_colax_not_strong :
    ∃ (F G : ColaxTwoFunctorCat (LocallyDiscrete (Fin 2)) Cat.{0, 0})
      (α : F ⟶ G) (f : LocallyDiscrete.mk (0 : Fin 2) ⟶ LocallyDiscrete.mk (1 : Fin 2)),
      ¬ IsIso ((ColaxTwoFunctorCat.toOplaxTrans α).naturality f) := by
  refine ⟨ColaxTwoFunctorCat.of constFin2Functor, ColaxTwoFunctorCat.of constFin2Functor,
    colaxStepTrans, (homOfLE (Nat.zero_le 1)).toLoc, ?_⟩
  rintro ⟨⟨inv₂, _, _⟩⟩
  have h10 : (1 : Fin 2) ⟶ (0 : Fin 2) := inv₂.toNatTrans.app (0 : Fin 2)
  exact Nat.not_succ_le_zero 0 (leOfHom h10)

end Icons

end CategoryTheory
