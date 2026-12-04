/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Weak Comonads and Their Coalgebras

This module develops **weak comonads** (coassociative endofunctors without a counit axiom) on an
arbitrary category `C`, their category of coalgebras `WeakComonad.Coalgebra`, canonical functors
(`WeakComonad.forget`, `WeakComonad.free`, `WeakComonad.lambdaNat`), comparisons with ordinary
comonads (`WeakComonad.ofComonad`, `WeakComonad.toComonad`, `WeakComonad.ofComonadCoalgebra`),
and the universe-polymorphic separation witness `WeakComonad.resetBoolWeakComonad` on `Type u`.

## Main declarations

* `CategoryTheory.WeakComonad`, `CategoryTheory.WeakComonad.ofComonad`,
  `CategoryTheory.WeakComonad.toComonad`, `CategoryTheory.WeakComonad.id`,
  `CategoryTheory.WeakComonad.δ_coassoc`, `CategoryTheory.WeakComonad.δ_whisker`.
* `CategoryTheory.WeakComonad.Coalgebra`, `CategoryTheory.WeakComonad.Coalgebra.Hom`,
  `CategoryTheory.WeakComonad.Coalgebra.instCategory`,
  `CategoryTheory.WeakComonad.Coalgebra.isoMk`.
* `CategoryTheory.WeakComonad.forget`, `CategoryTheory.WeakComonad.free`,
  `CategoryTheory.WeakComonad.lambdaNat`, `CategoryTheory.WeakComonad.ofComonadCoalgebra`.
* `CategoryTheory.WeakComonad.resetBoolWeakComonad`,
  `CategoryTheory.WeakComonad.resetBoolCoalgebra`,
  `CategoryTheory.WeakComonad.not_exists_left_counit_resetBoolWeakComonad`,
  `CategoryTheory.WeakComonad.not_exists_right_counit_resetBoolWeakComonad`,
  `CategoryTheory.WeakComonad.not_surjective_ofComonadCoalgebra_id_type`.
-/

public section

namespace CategoryTheory

open Category

universe v u

/-- A weak comonad on a category `C` consists of an endofunctor `toEndofunctor : C ⥤ C` together
with a coassociative natural transformation `δ : toEndofunctor ⟶ toEndofunctor ⋙ toEndofunctor`,
without requiring a counit. -/
structure WeakComonad (C : Type u) [Category.{v} C] : Type max u v where
  /-- The underlying endofunctor on `C`. -/
  toEndofunctor : C ⥤ C
  /-- The comultiplication natural transformation. -/
  δ : toEndofunctor ⟶ toEndofunctor ⋙ toEndofunctor
  /-- Coassociativity of `δ`: `δ_X ≫ δ_{S X} = δ_X ≫ S(δ_X)`. -/
  coassoc : ∀ X : C,
    δ.app X ≫ δ.app (toEndofunctor.obj X) = δ.app X ≫ toEndofunctor.map (δ.app X) := by
    cat_disch

namespace WeakComonad

section Basic

variable {C : Type u} [Category.{v} C]

/-- Object action of the underlying endofunctor of a weak comonad `S`. -/
abbrev obj (S : WeakComonad C) (X : C) : C := S.toEndofunctor.obj X

/-- Morphism action of the underlying endofunctor of a weak comonad `S`. -/
abbrev map (S : WeakComonad C) {X Y : C} (f : X ⟶ Y) : S.obj X ⟶ S.obj Y :=
  S.toEndofunctor.map f

/-- Coassociativity of the comultiplication `S.δ` at an object `X : C`. -/
@[reassoc (attr := simp)]
theorem δ_coassoc (S : WeakComonad C) (X : C) :
    S.δ.app X ≫ S.δ.app (S.toEndofunctor.obj X) = S.δ.app X ≫ S.toEndofunctor.map (S.δ.app X) :=
  S.coassoc X

/-- Naturality of the comultiplication `S.δ` along `f : X ⟶ Y`. -/
@[reassoc]
theorem δ_naturality (S : WeakComonad C) ⦃X Y : C⦄ (f : X ⟶ Y) :
    S.toEndofunctor.map f ≫ S.δ.app Y =
      S.δ.app X ≫ S.toEndofunctor.map (S.toEndofunctor.map f) :=
  S.δ.naturality f

/-- Natural-transformation whiskering form of coassociativity:
`δ ≫ (S ◁ δ) = δ ≫ (δ ▷ S)`. -/
theorem δ_whisker (S : WeakComonad C) :
    S.δ ≫ Functor.whiskerLeft S.toEndofunctor S.δ =
      S.δ ≫ Functor.whiskerRight S.δ S.toEndofunctor :=
  NatTrans.ext (funext S.coassoc)

/-- Forget the counit of a `Comonad C` to obtain a `WeakComonad C`. -/
@[expose]
def ofComonad (G : Comonad C) : WeakComonad C where
  toEndofunctor := (G : C ⥤ C)
  δ := G.δ
  coassoc X := (G.coassoc X).symm

/-- Definitional characterization of `WeakComonad.ofComonad`. -/
theorem ofComonad_def (G : Comonad C) :
    ofComonad G =
      { toEndofunctor := (G : C ⥤ C), δ := G.δ, coassoc := fun X ↦ (G.coassoc X).symm } := rfl

/-- The underlying endofunctor of `WeakComonad.ofComonad G` is `(G : C ⥤ C)`. -/
@[simp] theorem ofComonad_toEndofunctor (G : Comonad C) :
    (ofComonad G).toEndofunctor = (G : C ⥤ C) := rfl

/-- The comultiplication of `WeakComonad.ofComonad G` is `G.δ`. -/
@[simp] theorem ofComonad_δ (G : Comonad C) : (ofComonad G).δ = G.δ := rfl

/-- Upgrade a weak comonad `S` equipped with a two-sided counit `ε` to a `Comonad C`. -/
@[expose]
def toComonad (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X)) :
    Comonad C where
  toFunctor := S.toEndofunctor
  ε := ε
  δ := S.δ
  coassoc X := (S.coassoc X).symm
  left_counit := hleft
  right_counit := hright

/-- Definitional characterization of `WeakComonad.toComonad`. -/
theorem toComonad_def (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X)) :
    S.toComonad ε hleft hright =
      { toFunctor := S.toEndofunctor, ε := ε, δ := S.δ
        coassoc := fun X ↦ (S.coassoc X).symm, left_counit := hleft, right_counit := hright } :=
  rfl

/-- The underlying functor of `S.toComonad ε hleft hright` is `S.toEndofunctor`. -/
@[simp] theorem toComonad_toFunctor (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X)) :
    ((S.toComonad ε hleft hright : Comonad C) : C ⥤ C) = S.toEndofunctor := rfl

/-- The counit of `S.toComonad ε hleft hright` is `ε`. -/
@[simp] theorem toComonad_ε (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X)) :
    (S.toComonad ε hleft hright).ε = ε := rfl

/-- The comultiplication of `S.toComonad ε hleft hright` is `S.δ`. -/
@[simp] theorem toComonad_δ (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X)) :
    (S.toComonad ε hleft hright).δ = S.δ := rfl

/-- Applying `WeakComonad.ofComonad` to `S.toComonad ε hleft hright` recovers `S`. -/
@[simp] theorem ofComonad_toComonad (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X)) :
    ofComonad (S.toComonad ε hleft hright) = S := rfl

variable (C) in
/-- The identity weak comonad on `C`. -/
@[expose] def id : WeakComonad C := ofComonad (Comonad.id C)

/-- Definitional unfolding of `WeakComonad.id`. -/
theorem id_def : WeakComonad.id C = ofComonad (Comonad.id C) := rfl

/-- The underlying endofunctor of `WeakComonad.id C` is `𝟭 C`. -/
@[simp] theorem id_toEndofunctor : (WeakComonad.id C).toEndofunctor = 𝟭 C := rfl

/-- The comultiplication of `WeakComonad.id C` is `𝟙 (𝟭 C)`. -/
@[simp] theorem id_δ : (WeakComonad.id C).δ = 𝟙 (𝟭 C) := rfl

instance instInhabited : Inhabited (WeakComonad C) := ⟨WeakComonad.id C⟩

/-- If `S` admits a left counit `ε`, every comultiplication component `S.δ.app X` is a split
monomorphism in `C`. -/
theorem isSplitMono_δ_app_of_left_counit (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hleft : ∀ X : C, S.δ.app X ≫ ε.app (S.toEndofunctor.obj X) = 𝟙 (S.toEndofunctor.obj X))
    (X : C) : IsSplitMono (S.δ.app X) := ⟨⟨ε.app (S.toEndofunctor.obj X), hleft X⟩⟩

/-- If `S` admits a right counit `ε`, every comultiplication component `S.δ.app X` is a split
monomorphism in `C`. -/
theorem isSplitMono_δ_app_of_right_counit (S : WeakComonad C) (ε : S.toEndofunctor ⟶ 𝟭 C)
    (hright : ∀ X : C, S.δ.app X ≫ S.toEndofunctor.map (ε.app X) = 𝟙 (S.toEndofunctor.obj X))
    (X : C) : IsSplitMono (S.δ.app X) := ⟨⟨S.toEndofunctor.map (ε.app X), hright X⟩⟩

end Basic

section Coalgebra

variable {C : Type u} [Category.{v} C]

/-- A coalgebra for a weak comonad `S : WeakComonad C` is an object `A : C` equipped with a
structure morphism `a : A ⟶ S.toEndofunctor.obj A` satisfying coassociativity
`a ≫ S.δ.app A = a ≫ S.toEndofunctor.map a`. -/
structure Coalgebra (S : WeakComonad C) : Type max u v where
  /-- The underlying carrier object in `C`. -/
  A : C
  /-- The coalgebra structure morphism. -/
  a : A ⟶ S.toEndofunctor.obj A
  /-- Coassociativity of the coalgebra structure morphism. -/
  coassoc : a ≫ S.δ.app A = a ≫ S.toEndofunctor.map a := by cat_disch

attribute [reassoc] Coalgebra.coassoc

namespace Coalgebra

variable {S : WeakComonad C}

/-- A morphism of coalgebras for a weak comonad `S`. -/
@[ext]
structure Hom (X Y : S.Coalgebra) : Type v where
  /-- The underlying morphism between carriers in `C`. -/
  f : X.A ⟶ Y.A
  /-- Compatibility of `f` with the coalgebra structure morphisms. -/
  h : X.a ≫ S.toEndofunctor.map f = f ≫ Y.a := by cat_disch

attribute [reassoc (attr := simp)] Hom.h

/-- Category structure data on `S.Coalgebra`. -/
instance instCategoryStruct : CategoryStruct.{v} S.Coalgebra where
  Hom := Hom
  id X := { f := 𝟙 X.A, h := by rw [S.toEndofunctor.map_id, comp_id, id_comp] }
  comp φ ψ := { f := φ.f ≫ ψ.f, h := by rw [S.toEndofunctor.map_comp, Hom.h_assoc, Hom.h, assoc] }

/-- Category structure on `S.Coalgebra`. -/
instance instCategory : Category.{v} S.Coalgebra where
  id_comp φ := Hom.ext (Category.id_comp φ.f)
  comp_id φ := Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `S.Coalgebra` in terms of their underlying morphisms. -/
@[ext] lemma Hom.ext' {X Y : S.Coalgebra} (φ ψ : X ⟶ Y) (h : φ.f = ψ.f) : φ = ψ := Hom.ext h

instance instInhabitedHom (X : S.Coalgebra) : Inhabited (X ⟶ X) := ⟨𝟙 X⟩

/-- The underlying morphism of the identity morphism `𝟙 X` in `S.Coalgebra` is `𝟙 X.A`. -/
@[simp, grind =] theorem id_f (X : S.Coalgebra) : (𝟙 X : X ⟶ X).f = 𝟙 X.A := rfl

/-- The underlying morphism of a composite `φ ≫ ψ` in `S.Coalgebra` is `φ.f ≫ ψ.f`. -/
@[simp, grind =] theorem comp_f {X Y Z : S.Coalgebra} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

/-- Construct an isomorphism in `S.Coalgebra` from an isomorphism of carriers compatible with the
coalgebra structure morphisms. -/
def isoMk {X Y : S.Coalgebra} (h : X.A ≅ Y.A)
    (w : X.a ≫ S.toEndofunctor.map h.hom = h.hom ≫ Y.a := by cat_disch) : X ≅ Y where
  hom := { f := h.hom, h := w }
  inv :=
    { f := h.inv
      h := by rw [h.eq_inv_comp, ← reassoc_of% w, ← S.toEndofunctor.map_comp]; simp }
  hom_inv_id := Hom.ext h.hom_inv_id
  inv_hom_id := Hom.ext h.inv_hom_id

/-- Definitional characterization of `WeakComonad.Coalgebra.isoMk`. -/
theorem isoMk_def {X Y : S.Coalgebra} (h : X.A ≅ Y.A)
    (w : X.a ≫ S.toEndofunctor.map h.hom = h.hom ≫ Y.a := by cat_disch) :
    isoMk h w =
      { hom := { f := h.hom, h := w }
        inv :=
          { f := h.inv
            h := by rw [h.eq_inv_comp, ← reassoc_of% w, ← S.toEndofunctor.map_comp]; simp }
        hom_inv_id := Hom.ext h.hom_inv_id, inv_hom_id := Hom.ext h.inv_hom_id } := by rfl

/-- The underlying morphism of `(isoMk h w).hom` is `h.hom`. -/
@[simp, grind =] theorem isoMk_hom_f {X Y : S.Coalgebra} (h : X.A ≅ Y.A)
    (w : X.a ≫ S.toEndofunctor.map h.hom = h.hom ≫ Y.a := by cat_disch) :
    (isoMk h w).hom.f = h.hom := by rfl

/-- The underlying morphism of `(isoMk h w).inv` is `h.inv`. -/
@[simp, grind =] theorem isoMk_inv_f {X Y : S.Coalgebra} (h : X.A ≅ Y.A)
    (w : X.a ≫ S.toEndofunctor.map h.hom = h.hom ≫ Y.a := by cat_disch) :
    (isoMk h w).inv.f = h.inv := by rfl

end Coalgebra

end Coalgebra

section FunctorsAndNatTrans

variable {C : Type u} [Category.{v} C]

/-- The forgetful functor `S.Coalgebra ⥤ C` sending each coalgebra to its carrier object. -/
@[expose] def forget (S : WeakComonad C) : S.Coalgebra ⥤ C where
  obj X := X.A
  map φ := φ.f

/-- Definitional characterization of `WeakComonad.forget`. -/
theorem forget_def (S : WeakComonad C) :
    S.forget = { obj := fun X ↦ X.A, map := fun {_ _} φ ↦ φ.f } := rfl

/-- Object action of `S.forget`. -/
@[simp, grind =] theorem forget_obj (S : WeakComonad C) (X : S.Coalgebra) :
    S.forget.obj X = X.A := rfl

/-- Morphism action of `S.forget`. -/
@[simp, grind =] theorem forget_map (S : WeakComonad C) {X Y : S.Coalgebra} (φ : X ⟶ Y) :
    S.forget.map φ = φ.f := rfl

/-- The forgetful functor `S.forget : S.Coalgebra ⥤ C` is faithful. -/
instance instFaithfulForget (S : WeakComonad C) : S.forget.Faithful where
  map_injective h := Coalgebra.Hom.ext h

/-- A morphism in `S.Coalgebra` whose underlying morphism in `C` is an isomorphism is itself an
isomorphism in `S.Coalgebra`. -/
theorem coalgebra_iso_of_iso {S : WeakComonad C} {X Y : S.Coalgebra} (φ : X ⟶ Y)
    [IsIso φ.f] : IsIso φ :=
  ⟨⟨{ f := inv φ.f
      h := by
        rw [IsIso.eq_inv_comp, ← Coalgebra.Hom.h_assoc, ← S.toEndofunctor.map_comp]
        simp },
    Coalgebra.Hom.ext (IsIso.hom_inv_id φ.f), Coalgebra.Hom.ext (IsIso.inv_hom_id φ.f)⟩⟩

/-- The forgetful functor `S.forget : S.Coalgebra ⥤ C` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget (S : WeakComonad C) : S.forget.ReflectsIsomorphisms where
  reflects {_ _} φ h := let _ : IsIso φ.f := h; coalgebra_iso_of_iso φ

/-- The free coalgebra functor `C ⥤ S.Coalgebra` sending `X` to `(S X, δ_X)`. -/
@[expose] def free (S : WeakComonad C) : C ⥤ S.Coalgebra where
  obj X := { A := S.toEndofunctor.obj X, a := S.δ.app X, coassoc := S.coassoc X }
  map f := { f := S.toEndofunctor.map f, h := (S.δ_naturality f).symm }
  map_id X := Coalgebra.Hom.ext (S.toEndofunctor.map_id X)
  map_comp f g := Coalgebra.Hom.ext (S.toEndofunctor.map_comp f g)

/-- Definitional characterization of `WeakComonad.free`. -/
theorem free_def (S : WeakComonad C) :
    S.free =
      { obj := fun X ↦ { A := S.toEndofunctor.obj X, a := S.δ.app X, coassoc := S.coassoc X }
        map := fun f ↦ { f := S.toEndofunctor.map f, h := (S.δ_naturality f).symm }
        map_id := fun X ↦ Coalgebra.Hom.ext (S.toEndofunctor.map_id X)
        map_comp := fun f g ↦ Coalgebra.Hom.ext (S.toEndofunctor.map_comp f g) } := rfl

/-- The carrier object of `S.free.obj X` is `S.toEndofunctor.obj X`. -/
@[simp, grind =] theorem free_obj_A (S : WeakComonad C) (X : C) :
    (S.free.obj X).A = S.toEndofunctor.obj X := rfl

/-- The structure morphism of `S.free.obj X` is `S.δ.app X`. -/
@[simp, grind =] theorem free_obj_a (S : WeakComonad C) (X : C) :
    (S.free.obj X).a = S.δ.app X := rfl

/-- The underlying morphism of `S.free.map f` is `S.toEndofunctor.map f`. -/
@[simp, grind =] theorem free_map_f (S : WeakComonad C) {X Y : C} (f : X ⟶ Y) :
    (S.free.map f).f = S.toEndofunctor.map f := rfl

/-- Composing `S.free` with `S.forget` recovers `S.toEndofunctor`. -/
theorem free_comp_forget (S : WeakComonad C) : S.free ⋙ S.forget = S.toEndofunctor := rfl

instance instInhabitedCoalgebra (S : WeakComonad C) [Inhabited C] : Inhabited S.Coalgebra :=
  ⟨S.free.obj default⟩

/-- The canonical natural transformation `λ : 𝟭 S.Coalgebra ⟶ S.forget ⋙ S.free` whose
component at `X` has underlying morphism `X.a : X.A ⟶ S.toEndofunctor.obj X.A`. -/
def lambdaNat (S : WeakComonad C) : 𝟭 S.Coalgebra ⟶ S.forget ⋙ S.free where
  app X := { f := X.a, h := X.coassoc.symm }
  naturality {_ _} φ := Coalgebra.Hom.ext φ.h.symm

/-- Definitional characterization of `WeakComonad.lambdaNat`. -/
theorem lambdaNat_def (S : WeakComonad C) :
    S.lambdaNat =
      { app := fun X ↦ { f := X.a, h := X.coassoc.symm }
        naturality := fun {_ _} φ ↦ Coalgebra.Hom.ext φ.h.symm } := by rfl

/-- The underlying morphism of `S.lambdaNat.app X` is `X.a`. -/
@[simp, grind =] theorem lambdaNat_app_f (S : WeakComonad C) (X : S.Coalgebra) :
    (S.lambdaNat.app X).f = X.a := by rfl

/-- Evaluating `S.forget` on `S.lambdaNat` at `S.free.obj X` recovers `S.δ.app X`. -/
theorem forget_map_lambdaNat_free (S : WeakComonad C) (X : C) :
    S.forget.map (S.lambdaNat.app (S.free.obj X)) = S.δ.app X := by rfl

/-- Whiskering identity for `S.lambdaNat`:
`lambdaNat ≫ ((forget ⋙ free) ◁ lambdaNat) = lambdaNat ≫ (lambdaNat ▷ (forget ⋙ free))`. -/
theorem lambdaNat_whisker (S : WeakComonad C) :
    S.lambdaNat ≫ Functor.whiskerLeft (S.forget ⋙ S.free) S.lambdaNat =
      S.lambdaNat ≫ Functor.whiskerRight S.lambdaNat (S.forget ⋙ S.free) := by
  ext X; exact X.coassoc

/-- The canonical embedding `G.Coalgebra ⥤ (ofComonad G).Coalgebra` forgetting the counit axiom
of an ordinary `Comonad` coalgebra. -/
@[expose] def ofComonadCoalgebra (G : Comonad C) : G.Coalgebra ⥤ (ofComonad G).Coalgebra where
  obj X := { A := X.A, a := X.a, coassoc := X.coassoc }
  map φ := { f := φ.f, h := φ.h }

/-- Definitional characterization of `WeakComonad.ofComonadCoalgebra`. -/
theorem ofComonadCoalgebra_def (G : Comonad C) :
    ofComonadCoalgebra G =
      { obj := fun X ↦ { A := X.A, a := X.a, coassoc := X.coassoc }
        map := fun {_ _} φ ↦ { f := φ.f, h := φ.h } } := rfl

/-- Object carrier of `(ofComonadCoalgebra G).obj X`. -/
@[simp, grind =] theorem ofComonadCoalgebra_obj_A (G : Comonad C) (X : G.Coalgebra) :
    ((ofComonadCoalgebra G).obj X).A = X.A := rfl

/-- Structure morphism of `(ofComonadCoalgebra G).obj X`. -/
@[simp, grind =] theorem ofComonadCoalgebra_obj_a (G : Comonad C) (X : G.Coalgebra) :
    ((ofComonadCoalgebra G).obj X).a = X.a := rfl

/-- Underlying morphism of `(ofComonadCoalgebra G).map φ`. -/
@[simp, grind =] theorem ofComonadCoalgebra_map_f (G : Comonad C) {X Y : G.Coalgebra}
    (φ : X ⟶ Y) : ((ofComonadCoalgebra G).map φ).f = φ.f := rfl

/-- `ofComonadCoalgebra G` commutes strictly with the forgetful functors to `C`. -/
theorem ofComonadCoalgebra_comp_forget (G : Comonad C) :
    ofComonadCoalgebra G ⋙ (ofComonad G).forget = G.forget := rfl

/-- The inclusion `ofComonadCoalgebra G` is faithful. -/
instance instFaithfulOfComonadCoalgebra (G : Comonad C) : (ofComonadCoalgebra G).Faithful where
  map_injective h := Comonad.Coalgebra.Hom.ext (congrArg Coalgebra.Hom.f h)

/-- The inclusion `ofComonadCoalgebra G` is full. -/
instance instFullOfComonadCoalgebra (G : Comonad C) : (ofComonadCoalgebra G).Full where
  map_surjective ψ := ⟨{ f := ψ.f, h := ψ.h }, Coalgebra.Hom.ext rfl⟩

/-- For any ordinary comonad `G` and any `X : G.Coalgebra`, the structure morphism `X.a` is a
split monomorphism in `C` with retraction `G.ε.app X.A`. -/
theorem isSplitMono_coalgebra_a_of_comonad (G : Comonad C) (X : G.Coalgebra) :
    IsSplitMono X.a := ⟨⟨G.ε.app X.A, X.counit⟩⟩

end FunctorsAndNatTrans

section NonCounitalWitness

/-- The reset-to-`true` product weak comonad on `Type u`: `X ↦ X × ULift.{u} Bool` with
comultiplication `(x, b) ↦ ((x, true), true)`. This weak comonad is coassociative and admits
canonical coalgebras, yet admits neither a left nor a right counit. -/
@[expose] def resetBoolWeakComonad : WeakComonad (Type u) where
  toEndofunctor :=
    { obj X := X × ULift.{u} Bool
      map f := ↾fun p ↦ (f p.1, p.2)
      map_id _ := rfl
      map_comp _ _ := rfl }
  δ :=
    { app _ := ↾fun p ↦ ((p.1, ULift.up true), ULift.up true)
      naturality _ _ _ := rfl }
  coassoc _ := rfl

/-- Definitional characterization of `WeakComonad.resetBoolWeakComonad`. -/
theorem resetBoolWeakComonad_def :
    resetBoolWeakComonad.{u} =
      { toEndofunctor :=
          { obj := fun X ↦ X × ULift.{u} Bool, map := fun f ↦ ↾fun p ↦ (f p.1, p.2)
            map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
        δ :=
          { app := fun _ ↦ ↾fun p ↦ ((p.1, ULift.up true), ULift.up true)
            naturality := fun _ _ _ ↦ rfl }
        coassoc := fun _ ↦ rfl } := rfl

/-- Object action of `resetBoolWeakComonad`. -/
@[simp, grind =] theorem resetBoolWeakComonad_obj (X : Type u) :
    resetBoolWeakComonad.toEndofunctor.obj X = (X × ULift.{u} Bool) := rfl

/-- Morphism action of `resetBoolWeakComonad` evaluated at `(x, b)`. -/
@[simp, grind =] theorem resetBoolWeakComonad_map_apply {X Y : Type u} (f : X ⟶ Y)
    (p : X × ULift.{u} Bool) :
    dsimp% resetBoolWeakComonad.toEndofunctor.map f p = (f p.1, p.2) := rfl

/-- Comultiplication of `resetBoolWeakComonad` evaluated at `(x, b)`. -/
@[simp, grind =] theorem resetBoolWeakComonad_δ_app_apply (X : Type u)
    (p : X × ULift.{u} Bool) :
    dsimp% resetBoolWeakComonad.δ.app X p = ((p.1, ULift.up true), ULift.up true) := rfl

/-- Canonical coalgebra for `resetBoolWeakComonad` on any type `X : Type u`, with structure
morphism `x ↦ (x, ULift.up true)`. -/
@[expose] def resetBoolCoalgebra (X : Type u) : resetBoolWeakComonad.{u}.Coalgebra where
  A := X
  a := ↾fun x ↦ (x, ULift.up true)
  coassoc := rfl

/-- Definitional characterization of `WeakComonad.resetBoolCoalgebra`. -/
theorem resetBoolCoalgebra_def (X : Type u) :
    resetBoolCoalgebra X = { A := X, a := ↾fun x ↦ (x, ULift.up true), coassoc := rfl } := rfl

/-- Carrier object of `resetBoolCoalgebra X`. -/
@[simp, grind =] theorem resetBoolCoalgebra_A (X : Type u) : (resetBoolCoalgebra X).A = X := rfl

/-- Structure morphism of `resetBoolCoalgebra X` evaluated at `x : X`. -/
@[simp, grind =] theorem resetBoolCoalgebra_a_apply {X : Type u} (x : X) :
    dsimp% (resetBoolCoalgebra X).a x = (x, ULift.up true) := rfl

/-- Any function `f : X → Y` induces a coalgebra morphism
`resetBoolCoalgebra X ⟶ resetBoolCoalgebra Y`. -/
def resetBoolCoalgebraMap {X Y : Type u} (f : X → Y) :
    resetBoolCoalgebra X ⟶ resetBoolCoalgebra Y where
  f := ↾f
  h := rfl

/-- Definitional characterization of `WeakComonad.resetBoolCoalgebraMap`. -/
theorem resetBoolCoalgebraMap_def {X Y : Type u} (f : X → Y) :
    resetBoolCoalgebraMap f = { f := ↾f, h := rfl } := by rfl

/-- Underlying morphism of `resetBoolCoalgebraMap f` evaluated at `x : X`. -/
@[simp, grind =] theorem resetBoolCoalgebraMap_f_apply {X Y : Type u} (f : X → Y) (x : X) :
    dsimp% (resetBoolCoalgebraMap f).f x = f x := by rfl

/-- `resetBoolWeakComonad.δ.app PUnit` is not injective since it identifies `false` and `true`. -/
theorem not_injective_resetBoolWeakComonad_δ_app_punit :
    ¬ Function.Injective (resetBoolWeakComonad.{u}.δ.app PUnit) := by
  intro hinj
  have h : (PUnit.unit, ULift.up false) = (PUnit.unit, ULift.up true) := hinj rfl
  exact Bool.false_ne_true (congrArg (fun p ↦ p.2.down) h)

/-- `resetBoolWeakComonad.δ.app PUnit` is not a split monomorphism in `Type u`. -/
theorem not_isSplitMono_resetBoolWeakComonad_δ_app_punit :
    ¬ IsSplitMono (resetBoolWeakComonad.{u}.δ.app PUnit) := by
  rintro ⟨r, hr⟩
  apply not_injective_resetBoolWeakComonad_δ_app_punit.{u}
  intro x y hxy
  have hx : r (resetBoolWeakComonad.δ.app PUnit x) = x := ConcreteCategory.congr_hom hr x
  have hy : r (resetBoolWeakComonad.δ.app PUnit y) = y := ConcreteCategory.congr_hom hr y
  rw [← hx, ← hy, hxy]

/-- `resetBoolWeakComonad` admits no natural transformation satisfying the left counit law. -/
theorem not_exists_left_counit_resetBoolWeakComonad :
    ¬ ∃ ε : resetBoolWeakComonad.{u}.toEndofunctor ⟶ 𝟭 (Type u),
      ∀ X : Type u,
        resetBoolWeakComonad.δ.app X ≫ ε.app (resetBoolWeakComonad.toEndofunctor.obj X) =
          𝟙 (resetBoolWeakComonad.toEndofunctor.obj X) := by
  rintro ⟨ε, hleft⟩
  exact not_isSplitMono_resetBoolWeakComonad_δ_app_punit.{u}
    (isSplitMono_δ_app_of_left_counit resetBoolWeakComonad ε hleft PUnit)

/-- `resetBoolWeakComonad` admits no natural transformation satisfying the right counit law. -/
theorem not_exists_right_counit_resetBoolWeakComonad :
    ¬ ∃ ε : resetBoolWeakComonad.{u}.toEndofunctor ⟶ 𝟭 (Type u),
      ∀ X : Type u,
        resetBoolWeakComonad.δ.app X ≫ resetBoolWeakComonad.toEndofunctor.map (ε.app X) =
          𝟙 (resetBoolWeakComonad.toEndofunctor.obj X) := by
  rintro ⟨ε, hright⟩
  exact not_isSplitMono_resetBoolWeakComonad_δ_app_punit.{u}
    (isSplitMono_δ_app_of_right_counit resetBoolWeakComonad ε hright PUnit)

/-- `resetBoolWeakComonad` is not induced by any `Comonad (Type u)`. -/
theorem not_exists_comonad_ofComonad_eq_resetBoolWeakComonad :
    ¬ ∃ G : Comonad (Type u), WeakComonad.ofComonad G = resetBoolWeakComonad.{u} := by
  rintro ⟨G, hG⟩
  refine not_exists_left_counit_resetBoolWeakComonad.{u} ?_
  rw [← hG]
  exact ⟨G.ε, fun X ↦ G.left_counit X⟩

/-- In contrast to comonads, the underlying morphism of `lambdaNat` at the free coalgebra on
`PUnit` for `resetBoolWeakComonad` is not a split monomorphism. -/
theorem not_isSplitMono_lambdaNat_free_punit :
    ¬ IsSplitMono
      (resetBoolWeakComonad.{u}.lambdaNat.app (resetBoolWeakComonad.free.obj PUnit)).f := by
  rw [lambdaNat_app_f, free_obj_a]
  exact not_isSplitMono_resetBoolWeakComonad_δ_app_punit.{u}

/-- Even when `S = ofComonad (Comonad.id (Type u))` comes from a comonad, `ofComonadCoalgebra`
need not be essentially surjective: the constant `true` map on `ULift.{u} Bool` defines a weak
coalgebra not isomorphic to any `Comonad.id` coalgebra. -/
theorem not_surjective_ofComonadCoalgebra_id_type :
    ¬ ∀ Y : (ofComonad (Comonad.id (Type u))).Coalgebra,
      ∃ X : (Comonad.id (Type u)).Coalgebra,
        Nonempty ((ofComonadCoalgebra (Comonad.id (Type u))).obj X ≅ Y) := by
  intro hsurj
  let Y : (ofComonad (Comonad.id (Type u))).Coalgebra :=
    { A := ULift.{u} Bool, a := ↾fun _ ↦ ULift.up true, coassoc := rfl }
  obtain ⟨X, ⟨e⟩⟩ := hsurj Y
  have hcounit (x : X.A) : X.a x = x := ConcreteCategory.congr_hom X.counit x
  have hinv (b : ULift.{u} Bool) : e.inv.f (ULift.up true) = X.a (e.inv.f b) :=
    ConcreteCategory.congr_hom e.inv.h b
  have hconst : e.inv.f (ULift.up true) = e.inv.f (ULift.up false) :=
    (hinv (ULift.up false)).trans (hcounit (e.inv.f (ULift.up false)))
  have hid (b : ULift.{u} Bool) : e.hom.f (e.inv.f b) = b :=
    ConcreteCategory.congr_hom (congrArg Coalgebra.Hom.f e.inv_hom_id) b
  have htf : ULift.up.{u} true = ULift.up.{u} false :=
    (hid _).symm.trans ((congrArg (fun x ↦ e.hom.f x) hconst).trans (hid _))
  exact Bool.false_ne_true (congrArg ULift.down htf.symm)

end NonCounitalWitness

end WeakComonad

end CategoryTheory
