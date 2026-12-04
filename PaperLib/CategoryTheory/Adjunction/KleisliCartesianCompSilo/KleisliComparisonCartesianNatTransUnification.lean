/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.Cartesian
public import PaperLib.CategoryTheory.Monad.Kleisli

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Kleisli Comparison, Cartesian Natural Transformations, and Cartesian Monads

This module unifies cartesian natural transformations, cartesian monads, cartesian monad
morphisms, and the Kleisli / co-Kleisli adjunction-comparison constructions at arbitrary
universe generality, verified under standard Lean axioms:

1. **Cartesianity along `Kleisli.adjToMonadIso` and `Cokleisli.adjToComonadIso`**: cartesianity
   of the induced comparison isomorphisms, invariance of `IsCartesianMonad`, `IsNullary`,
   `IsEssentiallyNullary`, unit cartesianity, and multiplication cartesianity across
   `Kleisli.Adjunction.adj`.
2. **Cartesian monad morphisms and Kleisli functoriality**: `IsCartesianMonadHom`, identity,
   composition, isomorphism invariance, pullback extraction, the natural transformation
   `fromKleisliNatTrans` accompanying `Kleisli.mapMonadHom`, its identity/composition/iso
   cartesianity, and converse cartesianity recovery via `Kleisli.Adjunction.toKleisli`.
3. **Kleisli comparison squares, cartesian adjunctions, and co-Kleisli duality**: pullback
   naturality squares along `Kleisli.comparison` and `Kleisli.toAlgebra`, equivalence descent
   along `Kleisli.comparison` when essentially surjective and along `Kleisli.equivOfIsoMonads`,
   preservation of cartesianity along `Kleisli.Adjunction.fromKleisli`, induced cartesian monads
   from cartesian adjunctions, and co-Kleisli duals.
4. **Exception/Maybe monads `coprodMonad B` on `Type u` and separating examples**: pullback
   preservation, cartesianity of unit and multiplication, nullarity, non-triviality against
   `Monad.id`, cartesianity of `Kleisli.collapseCoprodBoolHom`, and negative sharpness examples.

## Main definitions

All declarations live in `namespace PaperLib.CategoryTheory.Adjunction`:

* `IsCartesianMonadHom`: predicate asserting that a monad morphism has a cartesian underlying
  natural transformation.
* `fromKleisliNatTrans`: the canonical natural transformation
  `fromKleisli T₁ ⟶ mapMonadHom θ ⋙ fromKleisli T₂` induced by a monad morphism `θ : T₁ ⟶ T₂`.
* `idToConstPUnitMonadHom`: the unique monad morphism from `Monad.id (Type 0)` to
  `Monad.constPUnitMonad`.

## Main results

* `kleisli_adjToMonadIso_isCartesian_simp`: `(Kleisli.Adjunction.adj T).toMonad` is cartesian
  iff `T` is cartesian.
* `isCartesianMonadHom_of_isCartesianNatTrans_fromKleisli`: cartesianity of
  `fromKleisliNatTrans θ` implies cartesianity of `θ`.
* `isCartesianNatTrans_whiskerLeft_kleisliComparison_iff_of_essSurj`: equivalence descent of
  cartesian natural transformations along `Kleisli.comparison`.
* `isCartesianMonad_adj_toMonad_of_cartesian_adj`: every cartesian adjunction induces a
  cartesian monad.
* `isCartesianMonad_coprodMonad_type`: every exception monad `coprodMonad B` on `Type u` is
  cartesian (and nullary).
* `not_nonempty_coprodMonad_iso_id`: for every nonempty `B : Type u`, `coprodMonad B` is not
  isomorphic to `Monad.id (Type u)`.
* `exists_isCartesianMonadHom_not_faithful_kleisli`: a cartesian monad morphism between
  cartesian monads need not induce a faithful Kleisli functor.

## References

* H. Kleisli, *Every Standard Construction is Induced by a Pair of Adjoint Functors*,
  Proc. Amer. Math. Soc. 16 (1965), 544–546. DOI: `10.1090/S0002-9939-1965-0177024-4`.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer, 1998. DOI: `10.1007/978-1-4757-4721-8`, ISBN `978-0-387-98403-2`.
* T. Leinster, *Higher Operads, Higher Categories*, London Math. Soc. Lecture Note Ser. 298,
  Cambridge Univ. Press, 2004. DOI: `10.1017/CBO9780511525896`, ISBN `978-0-521-53215-0`.
* M. Weber, *Generic morphisms, parametric representations and weakly cartesian monads*,
  Theory Appl. Categ. 13 (2004), 191–234. DOI: `10.70930/tac/p68r8xve`.

## Tags

Kleisli category, co-Kleisli category, cartesian natural transformation, cartesian monad,
cartesian monad morphism, cartesian adjunction, exception monad
-/

public section

namespace PaperLib.CategoryTheory.Adjunction

open _root_.CategoryTheory _root_.CategoryTheory.Limits ConcreteCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

section PrivateHelpers

private lemma isCartesianNatTrans_whiskerLeft_of_isEquivalence
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {E : Type u₃} [Category.{v₃} E]
    (H : A ⥤ B) [H.IsEquivalence] {G₁ G₂ : B ⥤ E} (α : G₁ ⟶ G₂) :
    IsCartesianNatTrans (Functor.whiskerLeft H α) ↔ IsCartesianNatTrans α := by
  refine ⟨fun h X Y g ↦ ?_, fun h _ _ f ↦ h (H.map f)⟩
  let eX : H.obj (H.objPreimage X) ≅ X := H.objObjPreimageIso X
  let eY : H.obj (H.objPreimage Y) ≅ Y := H.objObjPreimageIso Y
  let f : H.objPreimage X ⟶ H.objPreimage Y := H.preimage (eX.hom ≫ g ≫ eY.inv)
  have hf : H.map f = eX.hom ≫ g ≫ eY.inv := H.map_preimage _
  have hsq : IsPullback (α.app (H.obj (H.objPreimage X))) (G₁.map (H.map f))
      (G₂.map (H.map f)) (α.app (H.obj (H.objPreimage Y))) := h f
  exact hsq.of_iso (G₁.mapIso eX) (G₂.mapIso eX) (G₁.mapIso eY) (G₂.mapIso eY)
    (α.naturality eX.hom).symm
    (by simp only [Functor.mapIso_hom, ← G₁.map_comp, hf, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])
    (by simp only [Functor.mapIso_hom, ← G₂.map_comp, hf, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])
    (α.naturality eY.hom).symm

private lemma preservesPullbacks_of_isCartesianNatTrans_whiskerRight
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {E : Type u₃} [Category.{v₃} E]
    {G₁ G₂ : A ⥤ B} {α : G₁ ⟶ G₂} (hα : IsCartesianNatTrans α)
    (K : B ⥤ E) [PreservesLimitsOfShape WalkingCospan K] :
    IsCartesianNatTrans (Functor.whiskerRight α K) :=
  fun _ _ f ↦ (hα f).map K

end PrivateHelpers

section InducedKleisliMonad

/-- The forward monad isomorphism `(Kleisli.adjToMonadIso T).hom.toNatTrans` is a cartesian
natural transformation. -/
theorem isCartesianNatTrans_kleisli_adjToMonadIso_hom {C : Type u} [Category.{v} C]
    (T : Monad C) :
    IsCartesianNatTrans (Kleisli.adjToMonadIso T).hom.toNatTrans :=
  IsCartesianNatTrans.of_isIso (MonadIso.toNatIso (Kleisli.adjToMonadIso T)).hom

/-- The inverse monad isomorphism `(Kleisli.adjToMonadIso T).inv.toNatTrans` is a cartesian
natural transformation. -/
theorem isCartesianNatTrans_kleisli_adjToMonadIso_inv {C : Type u} [Category.{v} C]
    (T : Monad C) :
    IsCartesianNatTrans (Kleisli.adjToMonadIso T).inv.toNatTrans :=
  IsCartesianNatTrans.of_isIso (MonadIso.toNatIso (Kleisli.adjToMonadIso T)).inv

/-- A Kleisli-induced monad `(Kleisli.Adjunction.adj T).toMonad` is cartesian if and only if
`T` is cartesian. -/
theorem kleisli_adjToMonadIso_isCartesian_simp {C : Type u} [Category.{v} C] (T : Monad C) :
    IsCartesianMonad (Kleisli.Adjunction.adj T).toMonad ↔ IsCartesianMonad T :=
  MonadIso.isCartesianMonad_iff (Kleisli.adjToMonadIso T)

/-- A Kleisli-induced monad `(Kleisli.Adjunction.adj T).toMonad` is nullary if and only if `T`
is nullary. -/
theorem kleisli_adjToMonadIso_isNullary_iff {C : Type u} [Category.{v} C]
    [HasInitial C] [HasBinaryCoproducts C] (T : Monad C) :
    (Kleisli.Adjunction.adj T).toMonad.IsNullary ↔ T.IsNullary :=
  MonadIso.isNullary_iff (Kleisli.adjToMonadIso T)

/-- A Kleisli-induced monad `(Kleisli.Adjunction.adj T).toMonad` is essentially nullary if and
only if `T` is essentially nullary. -/
theorem kleisli_adjToMonadIso_isEssentiallyNullary_iff {C : Type u} [Category.{v} C]
    [HasInitial C] [HasBinaryCoproducts C] (T : Monad C) :
    (Kleisli.Adjunction.adj T).toMonad.IsEssentiallyNullary ↔ T.IsEssentiallyNullary :=
  MonadIso.isEssentiallyNullary_iff (Kleisli.adjToMonadIso T)

/-- The unit of the Kleisli adjunction `Kleisli.Adjunction.adj T` is cartesian if and only if
`T.η` is cartesian. -/
theorem isCartesianNatTrans_kleisli_adj_unit_iff {C : Type u} [Category.{v} C] (T : Monad C) :
    IsCartesianNatTrans (Kleisli.Adjunction.adj T).unit ↔ IsCartesianNatTrans T.η := by
  let e : ((Kleisli.Adjunction.adj T).toMonad : C ⥤ C) ≅ (T : C ⥤ C) :=
    MonadIso.toNatIso (Kleisli.adjToMonadIso T)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.of_iso (Iso.refl (𝟭 C)) e
      (by ext X; exact ((Kleisli.adjToMonadIso T).hom.app_η X).trans (Category.id_comp _).symm)
  · exact h.of_iso (Iso.refl (𝟭 C)) e.symm
      (by ext X; exact ((Kleisli.adjToMonadIso T).inv.app_η X).trans (Category.id_comp _).symm)

/-- The multiplication of the Kleisli-induced monad `(Kleisli.Adjunction.adj T).toMonad` is
cartesian if and only if `T.μ` is cartesian. -/
theorem isCartesianNatTrans_kleisli_adj_toMonad_mu_iff {C : Type u} [Category.{v} C]
    (T : Monad C) :
    IsCartesianNatTrans (Kleisli.Adjunction.adj T).toMonad.μ ↔ IsCartesianNatTrans T.μ := by
  let e : ((Kleisli.Adjunction.adj T).toMonad : C ⥤ C) ≅ (T : C ⥤ C) :=
    MonadIso.toNatIso (Kleisli.adjToMonadIso T)
  let eFF :
      ((Kleisli.Adjunction.adj T).toMonad : C ⥤ C) ⋙
        ((Kleisli.Adjunction.adj T).toMonad : C ⥤ C) ≅
      (T : C ⥤ C) ⋙ (T : C ⥤ C) :=
    Functor.isoWhiskerRight e _ ≪≫ Functor.isoWhiskerLeft _ e
  let eFFInv :
      (T : C ⥤ C) ⋙ (T : C ⥤ C) ≅
      ((Kleisli.Adjunction.adj T).toMonad : C ⥤ C) ⋙
        ((Kleisli.Adjunction.adj T).toMonad : C ⥤ C) :=
    Functor.isoWhiskerRight e.symm _ ≪≫ Functor.isoWhiskerLeft _ e.symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.of_iso eFF e (by
      ext X
      simpa only [NatTrans.comp_app, eFF, e, Iso.trans_hom, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        MonadIso.toNatIso, Functor.mapIso_hom, monadToFunctor_map] using
        (Kleisli.adjToMonadIso T).hom.app_μ X)
  · exact h.of_iso eFFInv e.symm (by
      ext X
      simpa only [NatTrans.comp_app, eFFInv, e, Iso.trans_hom, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Iso.symm_hom, MonadIso.toNatIso, Functor.mapIso_inv, monadToFunctor_map] using
        (Kleisli.adjToMonadIso T).inv.app_μ X)

/-- The forward comonad isomorphism `(Cokleisli.adjToComonadIso G).hom.toNatTrans` is a
cartesian natural transformation. -/
theorem isCartesianNatTrans_cokleisli_adjToComonadIso_hom {D : Type u} [Category.{v} D]
    (G : Comonad D) :
    IsCartesianNatTrans (Cokleisli.adjToComonadIso G).hom.toNatTrans :=
  IsCartesianNatTrans.of_isIso (ComonadIso.toNatIso (Cokleisli.adjToComonadIso G)).hom

/-- The inverse comonad isomorphism `(Cokleisli.adjToComonadIso G).inv.toNatTrans` is a
cartesian natural transformation. -/
theorem isCartesianNatTrans_cokleisli_adjToComonadIso_inv {D : Type u} [Category.{v} D]
    (G : Comonad D) :
    IsCartesianNatTrans (Cokleisli.adjToComonadIso G).inv.toNatTrans :=
  IsCartesianNatTrans.of_isIso (ComonadIso.toNatIso (Cokleisli.adjToComonadIso G)).inv

end InducedKleisliMonad

section CartesianMonadHom

/-- A monad morphism `θ : T₁ ⟶ T₂` is cartesian if its underlying natural transformation is
cartesian. -/
def IsCartesianMonadHom {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) : Prop :=
  IsCartesianNatTrans θ.toNatTrans

/-- Definitional unfolding of `IsCartesianMonadHom`. -/
lemma isCartesianMonadHom_def {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) :
    IsCartesianMonadHom θ = IsCartesianNatTrans θ.toNatTrans := by rfl

/-- Characterization of `IsCartesianMonadHom`. -/
@[grind =]
lemma isCartesianMonadHom_iff {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) :
    IsCartesianMonadHom θ ↔ IsCartesianNatTrans θ.toNatTrans := by rfl

/-- The identity monad morphism `𝟙 T` is cartesian. -/
theorem isCartesianMonadHom_id {C : Type u} [Category.{v} C] (T : Monad C) :
    IsCartesianMonadHom (𝟙 T) := by
  rw [isCartesianMonadHom_iff, MonadHom.id_toNatTrans]
  exact isCartesianNatTrans_id (T : C ⥤ C)

/-- Vertical composition of cartesian monad morphisms is cartesian. -/
theorem IsCartesianMonadHom.comp {C : Type u} [Category.{v} C] {T₁ T₂ T₃ : Monad C}
    {θ₁ : T₁ ⟶ T₂} {θ₂ : T₂ ⟶ T₃}
    (h₁ : IsCartesianMonadHom θ₁) (h₂ : IsCartesianMonadHom θ₂) :
    IsCartesianMonadHom (θ₁ ≫ θ₂) := by
  rw [isCartesianMonadHom_iff] at h₁ h₂ ⊢
  rw [MonadHom.comp_toNatTrans]
  exact IsCartesianNatTrans.comp h₁ h₂

/-- Every isomorphism of monads is a cartesian monad morphism. -/
theorem IsCartesianMonadHom.of_isIso {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C}
    (θ : T₁ ⟶ T₂) [IsIso θ] :
    IsCartesianMonadHom θ := by
  rw [isCartesianMonadHom_iff]
  exact IsCartesianNatTrans.of_isIso (MonadIso.toNatIso (asIso θ)).hom

/-- Extract the pullback naturality square of a cartesian monad morphism at `f : X ⟶ Y`. -/
theorem IsCartesianMonadHom.isPullback {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C}
    {θ : T₁ ⟶ T₂} (hθ : IsCartesianMonadHom θ) {X Y : C} (f : X ⟶ Y) :
    IsPullback (θ.app X) (T₁.map f) (T₂.map f) (θ.app Y) :=
  hθ f

/-- The forward monad isomorphism `(Kleisli.adjToMonadIso T).hom` is a cartesian monad
morphism. -/
theorem isCartesianMonadHom_kleisli_adjToMonadIso_hom {C : Type u} [Category.{v} C]
    (T : Monad C) :
    IsCartesianMonadHom (Kleisli.adjToMonadIso T).hom :=
  IsCartesianMonadHom.of_isIso _

/-- The canonical natural transformation `fromKleisli T₁ ⟶ mapMonadHom θ ⋙ fromKleisli T₂`
induced by a monad morphism `θ : T₁ ⟶ T₂`, with component `θ.app X.of` at `X`. -/
def fromKleisliNatTrans {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) :
    Kleisli.Adjunction.fromKleisli T₁ ⟶
      Kleisli.mapMonadHom θ ⋙ Kleisli.Adjunction.fromKleisli T₂ where
  app X := θ.app X.of
  naturality _ Y f := by
    dsimp [Kleisli.Adjunction.fromKleisli]
    have hnat := θ.toNatTrans.naturality (f.of ≫ θ.app Y.of)
    rw [Category.assoc, θ.app_μ Y.of, ← Category.assoc, ← Category.assoc, ← T₁.map_comp,
      Category.assoc, reassoc_of% hnat]

/-- Component of `fromKleisliNatTrans θ` at `X : Kleisli T₁`. -/
@[simp, grind =]
lemma fromKleisliNatTrans_app {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂)
    (X : Kleisli T₁) :
    (fromKleisliNatTrans θ).app X = θ.app X.of := by rfl

/-- Explicit characterization of `fromKleisliNatTrans`. -/
lemma fromKleisliNatTrans_def {C : Type u} [Category.{v} C] {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) :
    fromKleisliNatTrans θ =
      { app := fun X ↦ θ.app X.of
        naturality := fun _ _ f ↦ by
          simpa only [fromKleisliNatTrans_app] using (fromKleisliNatTrans θ).naturality f } := by
  ext X
  rfl

/-- `fromKleisliNatTrans (𝟙 T)` identifies with the canonical structural `eqToHom`. -/
theorem fromKleisliNatTrans_id {C : Type u} [Category.{v} C] (T : Monad C) :
    fromKleisliNatTrans (𝟙 T) =
      eqToHom (by rw [Kleisli.mapMonadHom_id, Functor.id_comp]) := by
  ext X
  simp only [fromKleisliNatTrans_app, MonadHom.id_toNatTrans, NatTrans.id_app, eqToHom_app]
  exact (eqToHom_refl _ _).symm

/-- `fromKleisliNatTrans` respects composition of monad morphisms up to `eqToHom`. -/
theorem fromKleisliNatTrans_comp {C : Type u} [Category.{v} C] {T₁ T₂ T₃ : Monad C}
    (θ₁ : T₁ ⟶ T₂) (θ₂ : T₂ ⟶ T₃) :
    fromKleisliNatTrans (θ₁ ≫ θ₂) =
      fromKleisliNatTrans θ₁ ≫
        Functor.whiskerLeft (Kleisli.mapMonadHom θ₁) (fromKleisliNatTrans θ₂) ≫
        eqToHom (by rw [Kleisli.mapMonadHom_comp, Functor.assoc]) := by
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app, fromKleisliNatTrans_app]
  change (θ₁ ≫ θ₂).app X.of = θ₁.app X.of ≫ θ₂.app X.of ≫ eqToHom rfl
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- For any monad isomorphism `e : T₁ ≅ T₂`, `fromKleisliNatTrans e.hom` is a cartesian
natural transformation. -/
theorem isCartesianNatTrans_fromKleisliNatTrans_of_iso {C : Type u} [Category.{v} C]
    {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    IsCartesianNatTrans (fromKleisliNatTrans e.hom) := by
  have : IsIso (fromKleisliNatTrans e.hom) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ by
      rw [fromKleisliNatTrans_app]
      exact ((MonadIso.toNatIso e).app X.of).isIso_hom
  exact IsCartesianNatTrans.of_isIso _

/-- If `fromKleisliNatTrans θ` is a cartesian natural transformation, then `θ` is a cartesian
monad morphism (recovered by whiskering along `Kleisli.Adjunction.toKleisli T₁`). -/
theorem isCartesianMonadHom_of_isCartesianNatTrans_fromKleisli {C : Type u} [Category.{v} C]
    {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) (h : IsCartesianNatTrans (fromKleisliNatTrans θ)) :
    IsCartesianMonadHom θ := by
  intro X Y f
  have hsq := h ((Kleisli.Adjunction.toKleisli T₁).map f)
  change IsPullback ((fromKleisliNatTrans θ).app (Kleisli.mk T₁ X))
    ((Kleisli.Adjunction.fromKleisli T₁).map ((Kleisli.Adjunction.toKleisli T₁).map f))
    ((Kleisli.mapMonadHom θ ⋙ Kleisli.Adjunction.fromKleisli T₂).map
      ((Kleisli.Adjunction.toKleisli T₁).map f))
    ((fromKleisliNatTrans θ).app (Kleisli.mk T₁ Y)) at hsq
  have hL : (Kleisli.Adjunction.fromKleisli T₁).map
      ((Kleisli.Adjunction.toKleisli T₁).map f) = T₁.map f := by
    dsimp [Kleisli.Adjunction.fromKleisli, Kleisli.Adjunction.toKleisli]
    rw [T₁.map_comp, Category.assoc, T₁.right_unit, Category.comp_id]
  have hR : (Kleisli.mapMonadHom θ ⋙ Kleisli.Adjunction.fromKleisli T₂).map
      ((Kleisli.Adjunction.toKleisli T₁).map f) = T₂.map f := by
    dsimp [Kleisli.Adjunction.fromKleisli, Kleisli.Adjunction.toKleisli]
    rw [Category.assoc, θ.app_η Y, T₂.map_comp, Category.assoc, T₂.right_unit, Category.comp_id]
  rw [fromKleisliNatTrans_app, fromKleisliNatTrans_app, hL, hR] at hsq
  exact hsq

end CartesianMonadHom

section KleisliComparisonAndCartesianAdjunctions

/-- For any adjunction `adj : F ⊣ U`, cartesian natural transformation `α : G₁ ⟶ G₂`, and
Kleisli morphism `f : X ⟶ Y` in `Kleisli adj.toMonad`, the naturality square of `α` along
`(Kleisli.comparison adj).map f` is a pullback. -/
theorem isCartesianNatTrans_kleisliComparison_pullback
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {G₁ G₂ : D ⥤ E} {α : G₁ ⟶ G₂} (hα : IsCartesianNatTrans α)
    {X Y : Kleisli adj.toMonad} (f : X ⟶ Y) :
    IsPullback (α.app ((Kleisli.comparison adj).obj X))
      (G₁.map ((Kleisli.comparison adj).map f))
      (G₂.map ((Kleisli.comparison adj).map f))
      (α.app ((Kleisli.comparison adj).obj Y)) :=
  hα ((Kleisli.comparison adj).map f)

/-- Whiskering a cartesian natural transformation `α : G₁ ⟶ G₂` on the left by
`Kleisli.comparison adj` yields a cartesian natural transformation. -/
theorem isCartesianNatTrans_whiskerLeft_kleisliComparison
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {G₁ G₂ : D ⥤ E} {α : G₁ ⟶ G₂} (hα : IsCartesianNatTrans α) :
    IsCartesianNatTrans (Functor.whiskerLeft (Kleisli.comparison adj) α) :=
  fun _ _ f ↦ isCartesianNatTrans_kleisliComparison_pullback adj hα f

/-- Whiskering a vertical composite `α ≫ β` on the left by `Kleisli.comparison adj` preserves
cartesianness via `IsCartesianNatTrans.comp`. -/
theorem isCartesianNatTrans_whiskerLeft_kleisliComparison_comp
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {G₁ G₂ G₃ : D ⥤ E} {α : G₁ ⟶ G₂} {β : G₂ ⟶ G₃}
    (hα : IsCartesianNatTrans α) (hβ : IsCartesianNatTrans β) :
    IsCartesianNatTrans (Functor.whiskerLeft (Kleisli.comparison adj) (α ≫ β)) := by
  rw [Functor.whiskerLeft_comp]
  exact (isCartesianNatTrans_whiskerLeft_kleisliComparison adj hα).comp
    (isCartesianNatTrans_whiskerLeft_kleisliComparison adj hβ)

/-- When `Kleisli.comparison adj` is essentially surjective (so an equivalence, being always
fully faithful), `α` is cartesian if and only if its left whiskering by `Kleisli.comparison adj`
is cartesian. -/
theorem isCartesianNatTrans_whiskerLeft_kleisliComparison_iff_of_essSurj
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [(Kleisli.comparison adj).EssSurj]
    {G₁ G₂ : D ⥤ E} (α : G₁ ⟶ G₂) :
    IsCartesianNatTrans (Functor.whiskerLeft (Kleisli.comparison adj) α) ↔
      IsCartesianNatTrans α := by
  have : (Kleisli.comparison adj).IsEquivalence := {}
  exact isCartesianNatTrans_whiskerLeft_of_isEquivalence (Kleisli.comparison adj) α

/-- Whiskering a cartesian natural transformation `α : G₁ ⟶ G₂` on the left by
`Kleisli.toAlgebra T` yields a cartesian natural transformation. -/
theorem isCartesianNatTrans_whiskerLeft_kleisliToAlgebra
    {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]
    (T : Monad C) {G₁ G₂ : T.Algebra ⥤ E} {α : G₁ ⟶ G₂}
    (hα : IsCartesianNatTrans α) :
    IsCartesianNatTrans (Functor.whiskerLeft (Kleisli.toAlgebra T) α) :=
  fun _ _ f ↦ hα ((Kleisli.toAlgebra T).map f)

/-- If `α : G₁ ⟶ G₂` is cartesian along the Eilenberg--Moore comparison `Monad.comparison adj`,
then it is cartesian along the free-algebra embedding `Kleisli.toAlgebra adj.toMonad`. -/
theorem isCartesianNatTrans_whiskerLeft_kleisliToAlgebra_of_comparison
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {G₁ G₂ : adj.toMonad.Algebra ⥤ E} {α : G₁ ⟶ G₂}
    (hcomp : IsCartesianNatTrans (Functor.whiskerLeft (Monad.comparison adj) α)) :
    IsCartesianNatTrans (Functor.whiskerLeft (Kleisli.toAlgebra adj.toMonad) α) := by
  intro X Y f
  have hsq := isCartesianNatTrans_kleisliComparison_pullback adj hcomp f
  have hm : (Monad.comparison adj).map ((Kleisli.comparison adj).map f) =
      (Kleisli.toAlgebra adj.toMonad).map f := by
    have hcon := Functor.congr_hom (Kleisli.comparison_comp_monadComparison adj) f
    change (Monad.comparison adj).map ((Kleisli.comparison adj).map f) =
      eqToHom rfl ≫ (Kleisli.toAlgebra adj.toMonad).map f ≫ eqToHom rfl at hcon
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hcon
    exact hcon
  exact hsq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by exact (Category.comp_id _).trans ((congrArg G₁.map hm).trans (Category.id_comp _).symm))
    (by exact (Category.comp_id _).trans ((congrArg G₂.map hm).trans (Category.id_comp _).symm))
    (by exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Whiskering a cartesian natural transformation on the right by the right adjoint
`Kleisli.Adjunction.fromKleisli T` preserves cartesianness unconditionally. -/
theorem isCartesianNatTrans_whiskerRight_fromKleisli
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    (T : Monad C) {G₁ G₂ : A ⥤ Kleisli T} {α : G₁ ⟶ G₂}
    (hα : IsCartesianNatTrans α) :
    IsCartesianNatTrans (Functor.whiskerRight α (Kleisli.Adjunction.fromKleisli T)) := by
  have : PreservesLimitsOfShape WalkingCospan (Kleisli.Adjunction.fromKleisli T) :=
    (Kleisli.Adjunction.adj T).rightAdjoint_preservesLimits.preservesLimitsOfShape
  exact preservesPullbacks_of_isCartesianNatTrans_whiskerRight hα _

/-- If the counit `adj.counit` of an adjunction `adj : F ⊣ U` is cartesian, then the induced
monad multiplication `adj.toMonad.μ` is cartesian. -/
theorem isCartesianNatTrans_adj_toMonad_mu_of_counit
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) (hε : IsCartesianNatTrans adj.counit) :
    IsCartesianNatTrans adj.toMonad.μ := by
  have : PreservesLimitsOfShape WalkingCospan U :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  intro X Y f
  exact (hε (F.map f)).map U

/-- Every cartesian adjunction `adj : F ⊣ U` (where `F` preserves pullbacks and both `adj.unit`
and `adj.counit` are cartesian) induces a cartesian monad `adj.toMonad`. -/
theorem isCartesianMonad_adj_toMonad_of_cartesian_adj
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    [PreservesLimitsOfShape WalkingCospan F]
    (hη : IsCartesianNatTrans adj.unit) (hε : IsCartesianNatTrans adj.counit) :
    IsCartesianMonad adj.toMonad := by
  have : PreservesLimitsOfShape WalkingCospan U :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  exact ⟨inferInstanceAs (PreservesLimitsOfShape WalkingCospan (F ⋙ U)),
    hη, isCartesianNatTrans_adj_toMonad_mu_of_counit adj hε⟩

/-- Whiskering on the left by the Kleisli equivalence `(Kleisli.equivOfIsoMonads e).functor`
preserves and reflects cartesianness of natural transformations. -/
theorem isCartesianNatTrans_whiskerLeft_kleisliEquivOfIsoMonads_iff
    {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]
    {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) {G₁ G₂ : Kleisli T₂ ⥤ E} (α : G₁ ⟶ G₂) :
    IsCartesianNatTrans (Functor.whiskerLeft (Kleisli.equivOfIsoMonads e).functor α) ↔
      IsCartesianNatTrans α :=
  isCartesianNatTrans_whiskerLeft_of_isEquivalence (Kleisli.equivOfIsoMonads e).functor α

/-- Dual pullback naturality square along `Cokleisli.comparison adj`. -/
theorem isCartesianNatTrans_cokleisliComparison_pullback
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {G₁ G₂ : C ⥤ E} {α : G₁ ⟶ G₂} (hα : IsCartesianNatTrans α)
    {X Y : Cokleisli adj.toComonad} (f : X ⟶ Y) :
    IsPullback (α.app ((Cokleisli.comparison adj).obj X))
      (G₁.map ((Cokleisli.comparison adj).map f))
      (G₂.map ((Cokleisli.comparison adj).map f))
      (α.app ((Cokleisli.comparison adj).obj Y)) :=
  hα ((Cokleisli.comparison adj).map f)

/-- Whiskering a cartesian natural transformation on the left by `Cokleisli.comparison adj`
yields a cartesian natural transformation. -/
theorem isCartesianNatTrans_whiskerLeft_cokleisliComparison
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {G₁ G₂ : C ⥤ E} {α : G₁ ⟶ G₂} (hα : IsCartesianNatTrans α) :
    IsCartesianNatTrans (Functor.whiskerLeft (Cokleisli.comparison adj) α) :=
  fun _ _ f ↦ isCartesianNatTrans_cokleisliComparison_pullback adj hα f

/-- Whiskering on the left by the co-Kleisli equivalence `(Cokleisli.equivOfIsoComonads e).functor`
preserves and reflects cartesianness of natural transformations. -/
theorem isCartesianNatTrans_whiskerLeft_cokleisliEquivOfIsoComonads_iff
    {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂) {H₁ H₂ : Cokleisli G₁ ⥤ E} (α : H₁ ⟶ H₂) :
    IsCartesianNatTrans (Functor.whiskerLeft (Cokleisli.equivOfIsoComonads e).functor α) ↔
      IsCartesianNatTrans α :=
  isCartesianNatTrans_whiskerLeft_of_isEquivalence (Cokleisli.equivOfIsoComonads e).functor α

end KleisliComparisonAndCartesianAdjunctions

section CoprodMonadAndWitnesses

private lemma coprod_map_iso_sum_map {B X Y : Type u} (f : X ⟶ Y) :
    (Types.binaryCoproductIso B X).hom ≫ ↾(Sum.map id f) =
      coprod.map (𝟙 B) f ≫ (Types.binaryCoproductIso B Y).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_hom, coprod.inl_map_assoc,
      Category.id_comp, Types.binaryCoproductIso_inl_comp_hom]
    ext b; rfl
  · rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_hom, coprod.inr_map_assoc,
      Types.binaryCoproductIso_inr_comp_hom]
    ext x; rfl

private lemma isPullback_sumMap_id {B P X Y Z : Type u}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback (↾(Sum.map id fst) : B ⊕ P ⟶ B ⊕ X) (↾(Sum.map id snd) : B ⊕ P ⟶ B ⊕ Y)
      (↾(Sum.map id f) : B ⊕ X ⟶ B ⊕ Z) (↾(Sum.map id g) : B ⊕ Y ⟶ B ⊕ Z) := by
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext p
    rcases p with b | p
    · rfl
    · exact congrArg Sum.inr (ConcreteCategory.congr_hom h.w p)
  · intro p₁ p₂ ⟨hp₁, hp₂⟩
    dsimp at hp₁ hp₂
    rcases p₁ with b₁ | p₁ <;> rcases p₂ with b₂ | p₂
    · exact congrArg Sum.inl (Sum.inl.inj hp₁)
    · nomatch hp₁
    · nomatch hp₁
    · exact congrArg Sum.inr (Types.ext_of_isPullback h (Sum.inr.inj hp₁) (Sum.inr.inj hp₂))
  · intro u v huv
    dsimp at huv
    rcases u with b₁ | x <;> rcases v with b₂ | y
    · obtain rfl : b₁ = b₂ := Sum.inl.inj huv
      exact ⟨Sum.inl b₁, rfl, rfl⟩
    · nomatch huv
    · nomatch huv
    · obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback h x y (Sum.inr.inj huv)
      exact ⟨Sum.inr p, congrArg Sum.inr hp₁, congrArg Sum.inr hp₂⟩

private noncomputable def coprodMonadIso (B X : Type u) :
    (coprodMonad B).obj X ≅ B ⊕ X :=
  Types.binaryCoproductIso B X

private lemma coprodMonadIso_naturality {B X Y : Type u} (f : X ⟶ Y) :
    (coprodMonadIso B X).hom ≫ ↾(Sum.map id f) =
      (coprodMonad B).map f ≫ (coprodMonadIso B Y).hom :=
  coprod_map_iso_sum_map f

private lemma coprodMonadIso_η {B X : Type u} :
    (coprodMonad B).η.app X ≫ (coprodMonadIso B X).hom = ↾Sum.inr :=
  Types.binaryCoproductIso_inr_comp_hom B X

private lemma coprodMonadIso_symm_hom_naturality {B X Y : Type u} (f : X ⟶ Y) :
    ↾(Sum.map id f) ≫ (coprodMonadIso B Y).symm.hom =
      (coprodMonadIso B X).symm.hom ≫ (coprodMonad B).map f := by
  simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← coprodMonadIso_naturality,
    Iso.inv_hom_id_assoc]

/-- Every exception/coproduct monad `coprodMonad B` on `Type u` preserves pullbacks. -/
theorem preservesPullbacks_coprodMonad_type (B : Type u) :
    PreservesLimitsOfShape WalkingCospan (coprodMonad B : Type u ⥤ Type u) := by
  refine Limits.preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun X Y Z f g _ ↦ ?_
  refine ⟨pullback f g, pullback.fst f g, pullback.snd f g, IsPullback.of_hasPullback f g, ?_⟩
  have hsum : IsPullback
      (↾(Sum.map id (pullback.fst f g)) : B ⊕ pullback f g ⟶ B ⊕ X)
      (↾(Sum.map id (pullback.snd f g)) : B ⊕ pullback f g ⟶ B ⊕ Y)
      (↾(Sum.map id f) : B ⊕ X ⟶ B ⊕ Z)
      (↾(Sum.map id g) : B ⊕ Y ⟶ B ⊕ Z) :=
    isPullback_sumMap_id (IsPullback.of_hasPullback f g)
  exact hsum.of_iso
    (coprodMonadIso B (pullback f g)).symm
    (coprodMonadIso B X).symm
    (coprodMonadIso B Y).symm
    (coprodMonadIso B Z).symm
    (coprodMonadIso_symm_hom_naturality (pullback.fst f g))
    (coprodMonadIso_symm_hom_naturality (pullback.snd f g))
    (coprodMonadIso_symm_hom_naturality f)
    (coprodMonadIso_symm_hom_naturality g)

/-- The unit `(coprodMonad B).η` of the exception monad `coprodMonad B` on `Type u` is a
cartesian natural transformation. -/
theorem isCartesianNatTrans_coprodMonad_eta_type (B : Type u) :
    IsCartesianNatTrans (coprodMonad B : Monad (Type u)).η := by
  intro X Y f
  have hsum : IsPullback (↾Sum.inr : X ⟶ B ⊕ X) f
      (↾(Sum.map id f) : B ⊕ X ⟶ B ⊕ Y) (↾Sum.inr : Y ⟶ B ⊕ Y) := by
    rw [Types.isPullback_iff]
    refine ⟨by ext x; rfl, ?_, ?_⟩
    · intro x₁ x₂ ⟨hx, _⟩
      exact Sum.inr.inj hx
    · intro bx y hxy
      dsimp at hxy
      rcases bx with b | x
      · nomatch hxy
      · exact ⟨x, rfl, Sum.inr.inj hxy⟩
  exact hsum.of_iso (Iso.refl X) (coprodMonadIso B X).symm
    (Iso.refl Y) (coprodMonadIso B Y).symm
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
        exact coprodMonadIso_η.symm)
    (by simp)
    (coprodMonadIso_symm_hom_naturality f)
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
        exact coprodMonadIso_η.symm)

private noncomputable def nestedCoprodIso (B X : Type u) : B ⨿ (B ⨿ X) ≅ B ⊕ (B ⊕ X) :=
  Types.binaryCoproductIso B (B ⨿ X) ≪≫
    (Equiv.sumCongr (Equiv.refl B) (Types.binaryCoproductIso B X).toEquiv).toIso

private lemma nestedCoprodIso_hom_inl (B X : Type u) :
    (coprod.inl : B ⟶ B ⨿ (B ⨿ X)) ≫ (nestedCoprodIso B X).hom = ↾Sum.inl := by
  dsimp [nestedCoprodIso]
  rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
  ext b; rfl

private lemma nestedCoprodIso_hom_inr (B X : Type u) :
    (coprod.inr : B ⨿ X ⟶ B ⨿ (B ⨿ X)) ≫ (nestedCoprodIso B X).hom =
      (Types.binaryCoproductIso B X).hom ≫ ↾Sum.inr := by
  dsimp [nestedCoprodIso]
  rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
  have h : (↾Sum.inr : B ⨿ X ⟶ B ⊕ (B ⨿ X)) ≫
      ((Equiv.refl B).sumCongr (Types.binaryCoproductIso B X).toEquiv).toIso.hom =
      (Types.binaryCoproductIso B X).hom ≫ ↾Sum.inr :=
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  exact h

private lemma nestedCoprodIso_naturality {B X Y : Type u} (f : X ⟶ Y) :
    (nestedCoprodIso B X).hom ≫ ↾(Sum.map id (Sum.map id f)) =
      coprod.map (𝟙 B) (coprod.map (𝟙 B) f) ≫ (nestedCoprodIso B Y).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [← Category.assoc, nestedCoprodIso_hom_inl, coprod.inl_map_assoc, Category.id_comp,
      nestedCoprodIso_hom_inl]
    ext b; rfl
  · rw [← Category.assoc, nestedCoprodIso_hom_inr, coprod.inr_map_assoc,
      nestedCoprodIso_hom_inr]
    have hsum : (↾Sum.inr : B ⊕ X ⟶ B ⊕ (B ⊕ X)) ≫ ↾(Sum.map id (Sum.map id f)) =
        ↾(Sum.map id f) ≫ ↾Sum.inr := by
      ext s; rfl
    rw [Category.assoc, hsum, ← Category.assoc, coprod_map_iso_sum_map f, Category.assoc]

private lemma nestedCoprodIso_μ (B X : Type u) :
    coprod.desc (coprod.inl : B ⟶ B ⨿ X) (𝟙 (B ⨿ X)) ≫ (Types.binaryCoproductIso B X).hom =
      (nestedCoprodIso B X).hom ≫ ↾(Sum.elim Sum.inl id) := by
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_desc_assoc, Types.binaryCoproductIso_inl_comp_hom, ← Category.assoc,
      nestedCoprodIso_hom_inl]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  · rw [coprod.inr_desc_assoc, Category.id_comp, ← Category.assoc, nestedCoprodIso_hom_inr,
      Category.assoc]
    have hsum : (↾Sum.inr : B ⊕ X ⟶ B ⊕ (B ⊕ X)) ≫ ↾(Sum.elim Sum.inl id) = 𝟙 (B ⊕ X) := by
      ext u; rfl
    rw [hsum, Category.comp_id]

/-- The multiplication `(coprodMonad B).μ` of the exception monad `coprodMonad B` on `Type u`
is a cartesian natural transformation. -/
theorem isCartesianNatTrans_coprodMonad_mu_type (B : Type u) :
    IsCartesianNatTrans (coprodMonad B : Monad (Type u)).μ := by
  intro X Y f
  have hsum : IsPullback (↾(Sum.elim Sum.inl id) : B ⊕ (B ⊕ X) ⟶ B ⊕ X)
      (↾(Sum.map id (Sum.map id f)) : B ⊕ (B ⊕ X) ⟶ B ⊕ (B ⊕ Y))
      (↾(Sum.map id f) : B ⊕ X ⟶ B ⊕ Y)
      (↾(Sum.elim Sum.inl id) : B ⊕ (B ⊕ Y) ⟶ B ⊕ Y) := by
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext p
      rcases p with b | (b | x) <;> rfl
    · intro p₁ p₂ ⟨hp₁, hp₂⟩
      dsimp at hp₁ hp₂
      rcases p₁ with b₁ | (b₁ | x₁) <;> rcases p₂ with b₂ | (b₂ | x₂)
      · exact congrArg Sum.inl (Sum.inl.inj hp₁)
      · nomatch hp₂
      · nomatch hp₂
      · nomatch hp₂
      · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj hp₂))
      · nomatch hp₂
      · nomatch hp₂
      · nomatch hp₂
      · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj hp₁)
    · intro u v huv
      dsimp at huv
      rcases u with b₁ | x <;> rcases v with b₂ | (b₂ | y)
      · obtain rfl : b₁ = b₂ := Sum.inl.inj huv
        exact ⟨Sum.inl b₁, rfl, rfl⟩
      · obtain rfl : b₁ = b₂ := Sum.inl.inj huv
        exact ⟨Sum.inr (Sum.inl b₁), rfl, rfl⟩
      · nomatch huv
      · nomatch huv
      · nomatch huv
      · exact ⟨Sum.inr (Sum.inr x), rfl, congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj huv)⟩
  have hpb : IsPullback
      (coprod.desc (coprod.inl : B ⟶ B ⨿ X) (𝟙 (B ⨿ X)))
      (coprod.map (𝟙 B) (coprod.map (𝟙 B) f))
      (coprod.map (𝟙 B) f)
      (coprod.desc (coprod.inl : B ⟶ B ⨿ Y) (𝟙 (B ⨿ Y))) :=
    hsum.of_iso (nestedCoprodIso B X).symm (Types.binaryCoproductIso B X).symm
      (nestedCoprodIso B Y).symm (Types.binaryCoproductIso B Y).symm
      (by simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, nestedCoprodIso_μ,
        Iso.inv_hom_id_assoc])
      (by simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← nestedCoprodIso_naturality f,
        Iso.inv_hom_id_assoc])
      (by simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← coprod_map_iso_sum_map f,
        Iso.inv_hom_id_assoc])
      (by simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, nestedCoprodIso_μ,
        Iso.inv_hom_id_assoc])
  let eX₂ : B ⨿ (B ⨿ X) ≅ ((coprodMonad B).toFunctor ⋙ (coprodMonad B).toFunctor).obj X :=
    Iso.refl _
  let eX₁ : B ⨿ X ≅ (coprodMonad B).obj X := Iso.refl _
  let eY₂ : B ⨿ (B ⨿ Y) ≅ ((coprodMonad B).toFunctor ⋙ (coprodMonad B).toFunctor).obj Y :=
    Iso.refl _
  let eY₁ : B ⨿ Y ≅ (coprodMonad B).obj Y := Iso.refl _
  exact hpb.of_iso eX₂ eX₁ eY₂ eY₁ rfl rfl rfl rfl

/-- Every exception/coproduct monad `coprodMonad B` on `Type u` is a cartesian monad. -/
theorem isCartesianMonad_coprodMonad_type (B : Type u) :
    IsCartesianMonad (coprodMonad B : Monad (Type u)) :=
  ⟨preservesPullbacks_coprodMonad_type B,
    isCartesianNatTrans_coprodMonad_eta_type B,
    isCartesianNatTrans_coprodMonad_mu_type B⟩

/-- The Maybe monad `coprodMonad PUnit.{u + 1}` on `Type u` is a cartesian monad. -/
theorem isCartesianMonad_maybeMonad_type :
    IsCartesianMonad (coprodMonad PUnit.{u + 1} : Monad (Type u)) :=
  isCartesianMonad_coprodMonad_type PUnit.{u + 1}

/-- Every exception/coproduct monad `coprodMonad B` on `Type u` is nullary. -/
theorem isNullary_coprodMonad_type (B : Type u) :
    (coprodMonad B : Monad (Type u)).IsNullary := by
  intro X
  let cmp : (B ⨿ ⊥_ Type u) ⨿ X ⟶ B ⨿ X :=
    coprod.desc (coprod.map (𝟙 B) (initial.to X)) (coprod.inr : X ⟶ B ⨿ X)
  let invCmp : B ⨿ X ⟶ (B ⨿ ⊥_ Type u) ⨿ X :=
    coprod.desc (coprod.inl ≫ coprod.inl) coprod.inr
  have hIso : IsIso cmp := by
    refine ⟨⟨invCmp, coprod.hom_ext ?_ ?_, coprod.hom_ext ?_ ?_⟩⟩
    · dsimp only [cmp]
      rw [coprod.inl_desc_assoc]
      refine coprod.hom_ext ?_ ?_
      · rw [coprod.inl_map_assoc, Category.id_comp]
        dsimp only [invCmp]
        rw [coprod.inl_desc, Category.comp_id]
      · exact initial.hom_ext _ _
    · dsimp only [cmp, invCmp]
      rw [coprod.inr_desc_assoc, coprod.inr_desc, Category.comp_id]
    · dsimp only [invCmp, cmp]
      rw [coprod.inl_desc_assoc, Category.assoc, coprod.inl_desc, coprod.inl_map,
        Category.id_comp, Category.comp_id]
    · dsimp only [invCmp, cmp]
      rw [coprod.inr_desc_assoc, coprod.inr_desc, Category.comp_id]
  exact hIso

/-- The exception-collapsing monad morphism `Kleisli.collapseCoprodBoolHom` on `Type 0` is a
cartesian monad morphism. -/
theorem isCartesianMonadHom_collapseCoprodBoolHom :
    IsCartesianMonadHom Kleisli.collapseCoprodBoolHom := by
  intro X Y f
  have hsum : IsPullback
      (↾(Sum.map (fun _ : Bool ↦ PUnit.unit) id) : Bool ⊕ X ⟶ PUnit.{1} ⊕ X)
      (↾(Sum.map id f) : Bool ⊕ X ⟶ Bool ⊕ Y)
      (↾(Sum.map id f) : PUnit.{1} ⊕ X ⟶ PUnit.{1} ⊕ Y)
      (↾(Sum.map (fun _ : Bool ↦ PUnit.unit) id) : Bool ⊕ Y ⟶ PUnit.{1} ⊕ Y) := by
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext p
      rcases p with b | x <;> rfl
    · intro p₁ p₂ ⟨hp₁, hp₂⟩
      dsimp at hp₁ hp₂
      rcases p₁ with b₁ | x₁ <;> rcases p₂ with b₂ | x₂
      · exact congrArg Sum.inl (Sum.inl.inj hp₂)
      · nomatch hp₁
      · nomatch hp₁
      · exact congrArg Sum.inr (Sum.inr.inj hp₁)
    · intro u v huv
      dsimp at huv
      rcases u with ⟨⟩ | x <;> rcases v with b | y
      · exact ⟨Sum.inl b, rfl, rfl⟩
      · nomatch huv
      · nomatch huv
      · exact ⟨Sum.inr x, rfl, congrArg Sum.inr (Sum.inr.inj huv)⟩
  have hnat (Z : Type 0) :
      (coprodMonadIso Bool Z).hom ≫
          ↾(Sum.map (fun _ : Bool ↦ PUnit.unit) id) =
        Kleisli.collapseCoprodBoolHom.app Z ≫ (coprodMonadIso PUnit.{1} Z).hom := by
    change (Types.binaryCoproductIso Bool Z).hom ≫
        ↾(Sum.map (fun _ : Bool ↦ PUnit.unit) id) =
      coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 Z) ≫
        (Types.binaryCoproductIso PUnit.{1} Z).hom
    refine coprod.hom_ext ?_ ?_
    · rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_hom, coprod.inl_map_assoc,
        Types.binaryCoproductIso_inl_comp_hom]
      ext b; rfl
    · rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_hom, coprod.inr_map_assoc,
        Category.id_comp, Types.binaryCoproductIso_inr_comp_hom]
      ext z; rfl
  exact hsum.of_iso
    (coprodMonadIso Bool X).symm
    (coprodMonadIso PUnit.{1} X).symm
    (coprodMonadIso Bool Y).symm
    (coprodMonadIso PUnit.{1} Y).symm
    (by simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← hnat X,
      Iso.inv_hom_id_assoc])
    (coprodMonadIso_symm_hom_naturality f)
    (coprodMonadIso_symm_hom_naturality f)
    (by simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← hnat Y,
      Iso.inv_hom_id_assoc])

/-- For any nonempty type `B : Type u`, the exception monad `coprodMonad B` on `Type u` is not
isomorphic to the identity monad `Monad.id (Type u)`. -/
theorem not_nonempty_coprodMonad_iso_id (B : Type u) [Nonempty B] :
    ¬ Nonempty (coprodMonad B ≅ Monad.id (Type u)) := by
  rintro ⟨e⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  exact (e.hom.app PEmpty.{u + 1} ((coprod.inl : B ⟶ B ⨿ PEmpty.{u + 1}) b)).elim

example :
    IsCartesianMonad (coprodMonad PUnit.{1}) ∧
      IsCartesianMonad (Kleisli.Adjunction.adj (coprodMonad PUnit.{1})).toMonad ∧
      (coprodMonad PUnit.{1}).IsNullary ∧
      IsCartesianNatTrans (Kleisli.adjToMonadIso (coprodMonad PUnit.{1})).hom.toNatTrans ∧
      ¬ Nonempty (coprodMonad PUnit.{1} ≅ Monad.id (Type 0)) :=
  ⟨isCartesianMonad_maybeMonad_type.{0},
    (kleisli_adjToMonadIso_isCartesian_simp (coprodMonad PUnit.{1})).mpr
      isCartesianMonad_maybeMonad_type.{0},
    isNullary_coprodMonad_type PUnit.{1},
    isCartesianNatTrans_kleisli_adjToMonadIso_hom (coprodMonad PUnit.{1}),
    not_nonempty_coprodMonad_iso_id PUnit.{1}⟩

/-- The Kleisli-induced monad of `Monad.constPUnitMonad` is not cartesian. -/
theorem not_isCartesianMonad_kleisli_constPUnitMonad :
    ¬ IsCartesianMonad (Kleisli.Adjunction.adj Monad.constPUnitMonad).toMonad := by
  rw [kleisli_adjToMonadIso_isCartesian_simp]
  exact Monad.not_isCartesianMonad_constPUnitMonad

/-- The unique monad morphism `Monad.id (Type 0) ⟶ Monad.constPUnitMonad`. -/
def idToConstPUnitMonadHom : Monad.id (Type 0) ⟶ Monad.constPUnitMonad where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := by ext _; rfl
  app_η _ := by ext _; rfl
  app_μ _ := by ext _; rfl

/-- Component of `idToConstPUnitMonadHom` at `X : Type 0`. -/
@[simp, grind =]
lemma idToConstPUnitMonadHom_app (X : Type 0) :
    idToConstPUnitMonadHom.app X = ↾fun _ ↦ PUnit.unit := by rfl

/-- Explicit characterization of `idToConstPUnitMonadHom`. -/
lemma idToConstPUnitMonadHom_def : idToConstPUnitMonadHom.toNatTrans =
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ by ext _; rfl } := by
  ext X x
  rfl

/-- The terminal monad morphism `idToConstPUnitMonadHom` is not cartesian. -/
theorem not_isCartesianMonadHom_idToConstPUnitMonadHom :
    ¬ IsCartesianMonadHom idToConstPUnitMonadHom := by
  intro hCart
  let f : PUnit.{1} ⟶ Bool := ↾fun _ ↦ true
  have hpb : IsPullback (idToConstPUnitMonadHom.app PUnit.{1}) ((Monad.id (Type 0)).map f)
      (Monad.constPUnitMonad.map f) (idToConstPUnitMonadHom.app Bool) :=
    hCart.isPullback f
  have hSnd : hpb.lift (𝟙 PUnit.{1}) (↾fun _ ↦ false) (by ext; rfl) ≫ f =
      ↾fun _ ↦ false :=
    hpb.lift_snd _ _ _
  have hFalse : f ((hpb.lift (𝟙 PUnit.{1}) (↾fun _ ↦ false) (by ext; rfl)) PUnit.unit) =
      false :=
    ConcreteCategory.congr_hom hSnd PUnit.unit
  exact Bool.false_ne_true hFalse.symm

/-- There exist cartesian monads `T₁, T₂` on `Type 0` and a cartesian monad morphism
`θ : T₁ ⟶ T₂` whose Kleisli pushforward `Kleisli.mapMonadHom θ` is not faithful. -/
theorem exists_isCartesianMonadHom_not_faithful_kleisli :
    ∃ (T₁ T₂ : Monad (Type 0)) (θ : T₁ ⟶ T₂),
      IsCartesianMonad T₁ ∧ IsCartesianMonad T₂ ∧
      IsCartesianMonadHom θ ∧ ¬ (Kleisli.mapMonadHom θ).Faithful :=
  ⟨coprodMonad Bool, coprodMonad PUnit.{1}, Kleisli.collapseCoprodBoolHom,
    isCartesianMonad_coprodMonad_type Bool, isCartesianMonad_coprodMonad_type PUnit.{1},
    isCartesianMonadHom_collapseCoprodBoolHom,
    Kleisli.not_faithful_mapMonadHom_collapseCoprodBoolHom⟩

end CoprodMonadAndWitnesses

end PaperLib.CategoryTheory.Adjunction
