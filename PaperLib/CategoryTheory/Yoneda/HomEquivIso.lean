/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.CategoryTheory.NatIso

/-!
# Yoneda Criterion for Natural Isomorphisms from Hom-Set Equivalences

This module establishes the universe-polymorphic Yoneda criterion constructing a natural
isomorphism between two functors `F G : C ⥤ D` from a family of hom-set bijections natural in
both arguments, in both the covariant (second-variable) and contravariant (first-variable)
forms, together with concrete non-vacuity witnesses on the constant `ULift Bool` functor.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `CategoryTheory.Functor.natIsoOfHomEquiv`: natural isomorphism `G ≅ F` induced by natural
  covariant hom-set equivalences `(F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y)`.
* `CategoryTheory.Functor.natIsoOfHomEquivLeft`: natural isomorphism `F ≅ G` induced by natural
  contravariant hom-set equivalences `(Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X)`.

## Main results

* `CategoryTheory.Functor.natIsoOfHomEquiv_symm_left`,
  `CategoryTheory.Functor.natIsoOfHomEquiv_symm_right`: naturality of the inverse family `ψ.symm`
  in the covariant hom-equivalence criterion.
* `CategoryTheory.Functor.natIsoOfHomEquiv_hom_app`,
  `CategoryTheory.Functor.natIsoOfHomEquiv_inv_app`: explicit component formulas for the forward
  and inverse natural transformations of `CategoryTheory.Functor.natIsoOfHomEquiv`.
* `CategoryTheory.Functor.natIsoOfHomEquiv_apply`,
  `CategoryTheory.Functor.natIsoOfHomEquiv_symm_apply`: Yoneda recovery expressing `ψ` and
  `ψ.symm` as precomposition with the induced natural isomorphism.
* `CategoryTheory.Functor.natIsoOfHomEquiv_eq_of_hom_apply`,
  `CategoryTheory.Functor.natIsoOfHomEquiv_of_iso`: uniqueness and round-trip recovery of a
  natural isomorphism `G ≅ F` from its induced hom-equivalences.
* `CategoryTheory.Functor.natIsoOfHomEquivLeft_symm_left`,
  `CategoryTheory.Functor.natIsoOfHomEquivLeft_symm_right`: naturality of the inverse family
  `ψ.symm` in the contravariant hom-equivalence criterion.
* `CategoryTheory.Functor.natIsoOfHomEquivLeft_hom_app`,
  `CategoryTheory.Functor.natIsoOfHomEquivLeft_inv_app`: explicit component formulas for
  `CategoryTheory.Functor.natIsoOfHomEquivLeft`.
* `CategoryTheory.Functor.natIsoOfHomEquivLeft_apply`,
  `CategoryTheory.Functor.natIsoOfHomEquivLeft_symm_apply`: Yoneda recovery expressing `ψ` and
  `ψ.symm` as postcomposition with the induced natural isomorphism.
* `CategoryTheory.Functor.natIsoOfHomEquivLeft_eq_of_hom_apply`,
  `CategoryTheory.Functor.natIsoOfHomEquivLeft_of_iso`: uniqueness and round-trip recovery of a
  natural isomorphism `F ≅ G` from its induced hom-equivalences.
* `CategoryTheory.Functor.natIsoOfHomEquiv_const_uliftBool_hom_app_true`,
  `CategoryTheory.Functor.natIsoOfHomEquivLeft_const_uliftBool_hom_app_true`: concrete
  non-identity witnesses for both criteria on the constant `ULift Bool` functor.

## References

* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer (1971), `doi:10.1007/978-1-4612-9839-7`.
* Emily Riehl, *Category Theory in Context*, Dover Publications (2017), `ISBN 048680903X`.
* Francis Borceux, *Handbook of Categorical Algebra*, Encyclopedia of Mathematics and its
  Applications **50**, Cambridge University Press (1994), `doi:10.1017/cbo9780511525858`.
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Grundlehren der
  mathematischen Wissenschaften **332**, Springer (2005), `doi:10.1007/3-540-27950-4`.

## Tags

category theory, Yoneda lemma, natural isomorphism, hom-set equivalence
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor

section Covariant

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Naturality in the first variable for the inverse of a natural family of covariant hom-set
equivalences `(F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y)`. -/
theorem natIsoOfHomEquiv_symm_left {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    {X X' : C} {Y : D} (f : X' ⟶ X) (g : G.obj X ⟶ Y) :
    (ψ X' Y).symm (G.map f ≫ g) = F.map f ≫ (ψ X Y).symm g := by
  apply (ψ X' Y).injective
  rw [Equiv.apply_symm_apply, hleft, Equiv.apply_symm_apply]

/-- Naturality in the second variable for the inverse of a natural family of covariant hom-set
equivalences `(F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y)`. -/
theorem natIsoOfHomEquiv_symm_right {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h)
    {X : C} {Y Y' : D} (g : G.obj X ⟶ Y) (h : Y ⟶ Y') :
    (ψ X Y').symm (g ≫ h) = (ψ X Y).symm g ≫ h := by
  apply (ψ X Y').injective
  rw [Equiv.apply_symm_apply, hright, Equiv.apply_symm_apply]

/-- Yoneda criterion (covariant in the second variable): a family of hom-set equivalences
`(F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y)` natural in `X` and `Y` induces a natural isomorphism `G ≅ F`
with components `ψ X (F.obj X) (𝟙 (F.obj X))`. -/
def natIsoOfHomEquiv {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h) : G ≅ F :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ψ X (F.obj X) (𝟙 (F.obj X))
        inv := (ψ X (G.obj X)).symm (𝟙 (G.obj X))
        hom_inv_id := by
          rw [← hright, Category.id_comp, Equiv.apply_symm_apply]
        inv_hom_id := by
          rw [← natIsoOfHomEquiv_symm_right ψ hright, Category.id_comp,
            Equiv.symm_apply_apply] })
    (fun {X Y} f ↦ by
      dsimp only
      rw [← hleft, Category.comp_id, ← hright, Category.id_comp])

/-- The forward component of `Functor.natIsoOfHomEquiv` at `X` is `ψ X (F.obj X) (𝟙 (F.obj X))`. -/
@[simp, grind =]
theorem natIsoOfHomEquiv_hom_app {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h)
    (X : C) :
    (natIsoOfHomEquiv ψ hleft hright).hom.app X = ψ X (F.obj X) (𝟙 (F.obj X)) := by
  rfl

/-- The inverse component of `Functor.natIsoOfHomEquiv` at `X` is
`(ψ X (G.obj X)).symm (𝟙 (G.obj X))`. -/
@[simp, grind =]
theorem natIsoOfHomEquiv_inv_app {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h)
    (X : C) :
    (natIsoOfHomEquiv ψ hleft hright).inv.app X = (ψ X (G.obj X)).symm (𝟙 (G.obj X)) := by
  rfl

/-- Evaluating a natural covariant hom-equivalence `ψ X Y` on `g` equals precomposition with the
forward component of `Functor.natIsoOfHomEquiv`. -/
theorem natIsoOfHomEquiv_apply {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h)
    {X : C} {Y : D} (g : F.obj X ⟶ Y) :
    ψ X Y g = (natIsoOfHomEquiv ψ hleft hright).hom.app X ≫ g := by
  rw [natIsoOfHomEquiv_hom_app, ← hright, Category.id_comp]

/-- Evaluating the inverse `(ψ X Y).symm` on `g` equals precomposition with the inverse component
of `Functor.natIsoOfHomEquiv`. -/
theorem natIsoOfHomEquiv_symm_apply {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h)
    {X : C} {Y : D} (g : G.obj X ⟶ Y) :
    (ψ X Y).symm g = (natIsoOfHomEquiv ψ hleft hright).inv.app X ≫ g := by
  rw [natIsoOfHomEquiv_inv_app, ← natIsoOfHomEquiv_symm_right ψ hright, Category.id_comp]

/-- Uniqueness of the natural isomorphism produced by `Functor.natIsoOfHomEquiv`: any natural
isomorphism `e : G ≅ F` whose precomposition reproduces `ψ` equals `natIsoOfHomEquiv`. -/
theorem natIsoOfHomEquiv_eq_of_hom_apply {F G : C ⥤ D}
    (ψ : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (G.obj X ⟶ Y))
    (hleft : ∀ {X X' : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      ψ X' Y (F.map f ≫ g) = G.map f ≫ ψ X Y g)
    (hright : ∀ {X : C} {Y Y' : D} (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
      ψ X Y' (g ≫ h) = ψ X Y g ≫ h)
    (e : G ≅ F) (he : ∀ (X : C) (Y : D) (g : F.obj X ⟶ Y), ψ X Y g = e.hom.app X ≫ g) :
    natIsoOfHomEquiv ψ hleft hright = e := by
  ext X
  rw [natIsoOfHomEquiv_hom_app, he, Category.comp_id]

/-- Applying `Functor.natIsoOfHomEquiv` to the hom-equivalences induced by precomposition with a
natural isomorphism `e : G ≅ F` recovers `e`. -/
theorem natIsoOfHomEquiv_of_iso {F G : C ⥤ D} (e : G ≅ F) :
    natIsoOfHomEquiv (F := F) (G := G)
      (fun X Y ↦
        { toFun := fun g ↦ e.hom.app X ≫ g
          invFun := fun g ↦ e.inv.app X ≫ g
          left_inv := fun g ↦ by
            dsimp only
            rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          right_inv := fun g ↦ by
            dsimp only
            rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] })
      (fun {X X' Y} f g ↦ by
        simp only [Equiv.coe_fn_mk]
        rw [← Category.assoc, ← e.hom.naturality f, Category.assoc])
      (fun {X Y Y'} g h ↦ by
        simp only [Equiv.coe_fn_mk]
        rw [Category.assoc]) = e :=
  natIsoOfHomEquiv_eq_of_hom_apply _ _ _ e (fun _ _ _ ↦ rfl)

end Covariant

section Contravariant

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Naturality in the first variable for the inverse of a natural family of contravariant hom-set
equivalences `(Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X)`. -/
theorem natIsoOfHomEquivLeft_symm_left {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ G.obj X) :
    (ψ Y' X).symm (h ≫ g) = h ≫ (ψ Y X).symm g := by
  apply (ψ Y' X).injective
  rw [Equiv.apply_symm_apply, hleft, Equiv.apply_symm_apply]

/-- Naturality in the second variable for the inverse of a natural family of contravariant hom-set
equivalences `(Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X)`. -/
theorem natIsoOfHomEquivLeft_symm_right {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f)
    {Y : D} {X X' : C} (g : Y ⟶ G.obj X) (f : X ⟶ X') :
    (ψ Y X').symm (g ≫ G.map f) = (ψ Y X).symm g ≫ F.map f := by
  apply (ψ Y X').injective
  rw [Equiv.apply_symm_apply, hright, Equiv.apply_symm_apply]

/-- Yoneda criterion (contravariant in the first variable): a family of hom-set equivalences
`(Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X)` natural in `Y` and `X` induces a natural isomorphism `F ≅ G`
with components `ψ (F.obj X) X (𝟙 (F.obj X))`. -/
def natIsoOfHomEquivLeft {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f) : F ≅ G :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ψ (F.obj X) X (𝟙 (F.obj X))
        inv := (ψ (G.obj X) X).symm (𝟙 (G.obj X))
        hom_inv_id := by
          rw [← natIsoOfHomEquivLeft_symm_left ψ hleft, Category.comp_id,
            Equiv.symm_apply_apply]
        inv_hom_id := by
          rw [← hleft, Category.comp_id, Equiv.apply_symm_apply] })
    (fun {X Y} f ↦ by
      dsimp only
      rw [← hleft, Category.comp_id, ← hright, Category.id_comp])

/-- The forward component of `Functor.natIsoOfHomEquivLeft` at `X` is
`ψ (F.obj X) X (𝟙 (F.obj X))`. -/
@[simp, grind =]
theorem natIsoOfHomEquivLeft_hom_app {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f)
    (X : C) :
    (natIsoOfHomEquivLeft ψ hleft hright).hom.app X = ψ (F.obj X) X (𝟙 (F.obj X)) := by
  rfl

/-- The inverse component of `Functor.natIsoOfHomEquivLeft` at `X` is
`(ψ (G.obj X) X).symm (𝟙 (G.obj X))`. -/
@[simp, grind =]
theorem natIsoOfHomEquivLeft_inv_app {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f)
    (X : C) :
    (natIsoOfHomEquivLeft ψ hleft hright).inv.app X = (ψ (G.obj X) X).symm (𝟙 (G.obj X)) := by
  rfl

/-- Evaluating a natural contravariant hom-equivalence `ψ Y X` on `g` equals postcomposition with
the forward component of `Functor.natIsoOfHomEquivLeft`. -/
theorem natIsoOfHomEquivLeft_apply {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f)
    {Y : D} {X : C} (g : Y ⟶ F.obj X) :
    ψ Y X g = g ≫ (natIsoOfHomEquivLeft ψ hleft hright).hom.app X := by
  rw [natIsoOfHomEquivLeft_hom_app, ← hleft, Category.comp_id]

/-- Evaluating the inverse `(ψ Y X).symm` on `g` equals postcomposition with the inverse component
of `Functor.natIsoOfHomEquivLeft`. -/
theorem natIsoOfHomEquivLeft_symm_apply {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f)
    {Y : D} {X : C} (g : Y ⟶ G.obj X) :
    (ψ Y X).symm g = g ≫ (natIsoOfHomEquivLeft ψ hleft hright).inv.app X := by
  rw [natIsoOfHomEquivLeft_inv_app, ← natIsoOfHomEquivLeft_symm_left ψ hleft, Category.comp_id]

/-- Uniqueness of the natural isomorphism produced by `Functor.natIsoOfHomEquivLeft`: any natural
isomorphism `e : F ≅ G` whose postcomposition reproduces `ψ` equals `natIsoOfHomEquivLeft`. -/
theorem natIsoOfHomEquivLeft_eq_of_hom_apply {F G : C ⥤ D}
    (ψ : ∀ (Y : D) (X : C), (Y ⟶ F.obj X) ≃ (Y ⟶ G.obj X))
    (hleft : ∀ {Y Y' : D} {X : C} (h : Y' ⟶ Y) (g : Y ⟶ F.obj X),
      ψ Y' X (h ≫ g) = h ≫ ψ Y X g)
    (hright : ∀ {Y : D} {X X' : C} (g : Y ⟶ F.obj X) (f : X ⟶ X'),
      ψ Y X' (g ≫ F.map f) = ψ Y X g ≫ G.map f)
    (e : F ≅ G) (he : ∀ (Y : D) (X : C) (g : Y ⟶ F.obj X), ψ Y X g = g ≫ e.hom.app X) :
    natIsoOfHomEquivLeft ψ hleft hright = e := by
  ext X
  rw [natIsoOfHomEquivLeft_hom_app, he, Category.id_comp]

/-- Applying `Functor.natIsoOfHomEquivLeft` to the hom-equivalences induced by postcomposition with
a natural isomorphism `e : F ≅ G` recovers `e`. -/
theorem natIsoOfHomEquivLeft_of_iso {F G : C ⥤ D} (e : F ≅ G) :
    natIsoOfHomEquivLeft (F := F) (G := G)
      (fun Y X ↦
        { toFun := fun g ↦ g ≫ e.hom.app X
          invFun := fun g ↦ g ≫ e.inv.app X
          left_inv := fun g ↦ by
            dsimp only
            rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
          right_inv := fun g ↦ by
            dsimp only
            rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] })
      (fun {Y Y' X} h g ↦ by
        simp only [Equiv.coe_fn_mk]
        rw [Category.assoc])
      (fun {Y X X'} g f ↦ by
        simp only [Equiv.coe_fn_mk]
        rw [Category.assoc, e.hom.naturality f, ← Category.assoc]) = e :=
  natIsoOfHomEquivLeft_eq_of_hom_apply _ _ _ e (fun _ _ _ ↦ rfl)

end Contravariant

section Witness

variable {C : Type u₁} [Category.{v₁} C]

/-- Non-vacuity witness for `Functor.natIsoOfHomEquiv`: precomposition with Boolean negation on the
constant functor valued in `ULift Bool` yields a natural automorphism whose forward component maps
`ULift.up true` to `ULift.up false`. -/
theorem natIsoOfHomEquiv_const_uliftBool_hom_app_true (X : C) :
    let F : C ⥤ Type u₂ := (Functor.const C).obj (ULift.{u₂} Bool)
    let neg : ULift.{u₂} Bool → ULift.{u₂} Bool := fun b ↦ ULift.up (!b.down)
    (natIsoOfHomEquiv (F := F) (G := F)
      (fun _ _ ↦
        { toFun := fun g ↦ TypeCat.ofHom (g ∘ neg)
          invFun := fun g ↦ TypeCat.ofHom (g ∘ neg)
          left_inv := fun g ↦ by
            ext ⟨b⟩
            simp [neg]
          right_inv := fun g ↦ by
            ext ⟨b⟩
            simp [neg] })
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)).hom.app X (ULift.up true) = ULift.up false := by
  intro F neg
  rw [natIsoOfHomEquiv_hom_app]
  rfl

/-- Non-vacuity witness for `Functor.natIsoOfHomEquivLeft`: postcomposition with Boolean negation on
the constant functor valued in `ULift Bool` yields a natural automorphism whose forward component
maps `ULift.up true` to `ULift.up false`. -/
theorem natIsoOfHomEquivLeft_const_uliftBool_hom_app_true (X : C) :
    let F : C ⥤ Type u₂ := (Functor.const C).obj (ULift.{u₂} Bool)
    let neg : ULift.{u₂} Bool → ULift.{u₂} Bool := fun b ↦ ULift.up (!b.down)
    (natIsoOfHomEquivLeft (F := F) (G := F)
      (fun _ _ ↦
        { toFun := fun g ↦ TypeCat.ofHom (neg ∘ g)
          invFun := fun g ↦ TypeCat.ofHom (neg ∘ g)
          left_inv := fun g ↦ by
            ext y
            change ULift.up (!(!(g y).down)) = g y
            cases g y
            simp
          right_inv := fun g ↦ by
            ext y
            change ULift.up (!(!(g y).down)) = g y
            cases g y
            simp })
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)).hom.app X (ULift.up true) = ULift.up false := by
  intro F neg
  rw [natIsoOfHomEquivLeft_hom_app]
  rfl

end Witness

end Functor

end CategoryTheory
