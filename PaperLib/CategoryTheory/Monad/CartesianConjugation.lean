/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.Giraud
public import PaperLib.CategoryTheory.Monad.Cartesian

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Types.Basic

/-!
# Conjugation and Equivalence Invariance of Cartesian Monads

This module establishes whiskering and equivalence invariance for cartesian natural
transformations and cartesian monads, constructs the conjugate monad along an equivalence of
categories, and transports cartesianness across Giraud topos sheaf equivalences under standard
Lean axioms.

## Main declarations

* **Whiskering and equivalence invariance**:
  `isPullback_map_iff_of_equivalence`, `isCartesianNatTrans_whiskerRight_of_preservesPullbacks`,
  `isCartesianNatTrans_whiskerLeft`, `isCartesianNatTrans_whiskerRight_iff_of_equivalence`,
  `isCartesianNatTrans_giraudCanonicalSheafEquiv_iff`, and
  `isCartesianNatTrans_giraudRestrictedYonedaEquiv_iff`.
* **Monad conjugation along equivalences**:
  `conjugateMonad`, `conjugateMonadIdIso`, `conjugateMonadTransIso`,
  `isCartesianMonad_conjugateMonad_iff`, `isCartesianMonad_giraudCanonicalSheaf_iff`, and
  `isGrothendieckTopos_conjugateCartesianMonad_exists`.
* **Concrete cartesian natural transformation on `Type 0`**:
  `prodBoolFunctor`, `prodBoolFstNatTrans`, `isCartesianNatTrans_prodBoolFstNatTrans`, and
  `not_isIso_prodBoolFstNatTrans`.
-/

public section

namespace PaperLib.CategoryTheory.Monad

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u u₁ u₂ u₃ v v₁ v₂ v₃

/-! ### 1. Equivalence Invariance of Pullbacks and Cartesian Natural Transformations -/

/-- An equivalence of categories preserves and reflects pullback squares. -/
theorem isPullback_map_iff_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) {P X Y Z : 𝒞}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} :
    IsPullback (e.functor.map fst) (e.functor.map snd)
      (e.functor.map f) (e.functor.map g) ↔ IsPullback fst snd f g := by
  constructor
  · intro h
    have hinv := h.map e.inverse
    exact IsPullback.of_iso hinv (e.unitIso.app P).symm (e.unitIso.app X).symm
      (e.unitIso.app Y).symm (e.unitIso.app Z).symm
      (by simp) (by simp) (by simp) (by simp)
  · intro h
    exact h.map e.functor

/-- Right-whiskering a cartesian natural transformation by a pullback-preserving functor yields
a cartesian natural transformation. -/
theorem isCartesianNatTrans_whiskerRight_of_preservesPullbacks
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {ℰ : Type u₃} [Category.{v₃} ℰ]
    {F G : 𝒞 ⥤ 𝒟} {α : F ⟶ G} (hα : IsCartesianNatTrans α)
    (H : 𝒟 ⥤ ℰ) [PreservesLimitsOfShape WalkingCospan H] :
    IsCartesianNatTrans (Functor.whiskerRight α H) := by
  rw [isCartesianNatTrans_iff]
  intro X Y f
  simpa using (hα.isPullback f).map H

/-- Left-whiskering a cartesian natural transformation by any functor yields a cartesian
natural transformation. -/
theorem isCartesianNatTrans_whiskerLeft
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {ℰ : Type u₃} [Category.{v₃} ℰ]
    (H : 𝒞 ⥤ 𝒟) {F G : 𝒟 ⥤ ℰ} {α : F ⟶ G} (hα : IsCartesianNatTrans α) :
    IsCartesianNatTrans (Functor.whiskerLeft H α) := by
  rw [isCartesianNatTrans_iff]
  intro X Y f
  simpa using hα.isPullback (H.map f)

/-- Right-whiskering a natural transformation by an equivalence preserves and reflects
cartesianness. -/
theorem isCartesianNatTrans_whiskerRight_iff_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {ℰ : Type u₃} [Category.{v₃} ℰ]
    {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G) (e : 𝒟 ≌ ℰ) :
    IsCartesianNatTrans (Functor.whiskerRight α e.functor) ↔ IsCartesianNatTrans α := by
  simp only [isCartesianNatTrans_iff]
  refine ⟨fun h X Y f ↦ ?_, fun h X Y f ↦ ?_⟩
  · exact (isPullback_map_iff_of_equivalence e).mp (h f)
  · exact (h f).map e.functor

/-- A natural transformation into a Giraud topos is cartesian if and only if its right-whiskering
with the canonical sheaf equivalence is cartesian. -/
theorem isCartesianNatTrans_giraudCanonicalSheafEquiv_iff
    {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {F G : 𝒞 ⥤ ℰ} (α : F ⟶ G) :
    IsCartesianNatTrans (Functor.whiskerRight α hG.canonicalSheafEquiv.functor) ↔
      IsCartesianNatTrans α :=
  isCartesianNatTrans_whiskerRight_iff_of_equivalence α hG.canonicalSheafEquiv

/-- A natural transformation into a Giraud topos is cartesian if and only if its right-whiskering
with the restricted Yoneda sheaf equivalence is cartesian. -/
theorem isCartesianNatTrans_giraudRestrictedYonedaEquiv_iff
    {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ)
    {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    {F₁ F₂ : 𝒞 ⥤ ℰ} (α : F₁ ⟶ F₂) :
    IsCartesianNatTrans
        (Functor.whiskerRight α (GrothendieckTopos.restrictedYonedaEquiv hG G hsep).functor) ↔
      IsCartesianNatTrans α :=
  isCartesianNatTrans_whiskerRight_iff_of_equivalence α
    (GrothendieckTopos.restrictedYonedaEquiv hG G hsep)

/-! ### 2. Conjugating Monads Along Equivalences -/

/-- The monad on `𝒟` obtained by conjugating a monad `T` on `𝒞` along an equivalence
`e : 𝒞 ≌ 𝒟`. -/
@[expose]
def conjugateMonad {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) : _root_.CategoryTheory.Monad 𝒟 where
  toFunctor := e.inverse ⋙ (T : 𝒞 ⥤ 𝒞) ⋙ e.functor
  η :=
    { app := fun Y ↦ e.counitInv.app Y ≫ e.functor.map (T.η.app (e.inverse.obj Y))
      naturality := fun X Y f ↦ by
        simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
          Category.assoc]
        rw [← e.functor.map_comp, ← T.η.naturality (e.inverse.map f), e.functor.map_comp]
        have hnat : f ≫ e.counitInv.app Y =
            e.counitInv.app X ≫ e.functor.map (e.inverse.map f) := by
          simp
        rw [← Category.assoc, hnat, Category.assoc]
        rfl }
  μ :=
    { app := fun Y ↦
        e.functor.map
          (T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y))
      naturality := fun X Y f ↦ by
        simp only [Functor.comp_obj, Functor.comp_map, ← e.functor.map_comp]
        congr 1
        have hnat : e.inverse.map (e.functor.map (T.map (e.inverse.map f))) ≫
            e.unitInv.app (T.obj (e.inverse.obj Y)) =
            e.unitInv.app (T.obj (e.inverse.obj X)) ≫ T.map (e.inverse.map f) := by
          simp
        have hμ : T.map (T.map (e.inverse.map f)) ≫ T.μ.app (e.inverse.obj Y) =
            T.μ.app (e.inverse.obj X) ≫ T.map (e.inverse.map f) := by
          simpa using T.μ.naturality (e.inverse.map f)
        calc
          T.map (e.inverse.map (e.functor.map (T.map (e.inverse.map f)))) ≫
            T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y)
          _ = T.map (e.inverse.map (e.functor.map (T.map (e.inverse.map f))) ≫
                e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) := by
              rw [← Category.assoc, ← T.map_comp]
          _ = T.map (e.unitInv.app (T.obj (e.inverse.obj X)) ≫ T.map (e.inverse.map f)) ≫
                T.μ.app (e.inverse.obj Y) := by
              rw [hnat]
          _ = T.map (e.unitInv.app (T.obj (e.inverse.obj X))) ≫
                T.map (T.map (e.inverse.map f)) ≫ T.μ.app (e.inverse.obj Y) := by
              rw [T.map_comp, Category.assoc]
          _ = (T.map (e.unitInv.app (T.obj (e.inverse.obj X))) ≫ T.μ.app (e.inverse.obj X)) ≫
                T.map (e.inverse.map f) := by
              rw [hμ, Category.assoc] }
  assoc := fun Y ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, ← e.functor.map_comp]
    congr 1
    have hnat :
        e.inverse.map (e.functor.map
          (T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y))) ≫
          e.unitInv.app (T.obj (e.inverse.obj Y)) =
        e.unitInv.app (T.obj (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y))))) ≫
          T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) := by
      simp
    have hμ :
        T.map (T.map (e.unitInv.app (T.obj (e.inverse.obj Y)))) ≫
          T.μ.app (T.obj (e.inverse.obj Y)) =
        T.μ.app (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y)))) ≫
          T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) := by
      simpa using T.μ.naturality (e.unitInv.app (T.obj (e.inverse.obj Y)))
    calc
      T.map (e.inverse.map (e.functor.map
          (T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y)))) ≫
        T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y)
      _ = T.map (e.inverse.map (e.functor.map
            (T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y))) ≫
            e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) := by
          rw [← Category.assoc, ← T.map_comp]
      _ = T.map (e.unitInv.app (T.obj (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y))))) ≫
            T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y)) ≫
            T.μ.app (e.inverse.obj Y) := by
          rw [hnat]
      _ = T.map (e.unitInv.app (T.obj (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y)))))) ≫
            T.map (T.map (e.unitInv.app (T.obj (e.inverse.obj Y)))) ≫
            T.map (T.μ.app (e.inverse.obj Y)) ≫ T.μ.app (e.inverse.obj Y) := by
          simp [Category.assoc]
      _ = T.map (e.unitInv.app (T.obj (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y)))))) ≫
            (T.map (T.map (e.unitInv.app (T.obj (e.inverse.obj Y)))) ≫
            T.μ.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) := by
          rw [T.assoc, Category.assoc]
      _ = (T.map (e.unitInv.app (T.obj (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y)))))) ≫
            T.μ.app (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y))))) ≫
            T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) := by
          rw [hμ, Category.assoc, Category.assoc]
  left_unit := fun Y ↦ by
    simp only [Functor.comp_obj, Category.assoc]
    have htri :
        e.counitInv.app (e.functor.obj (T.obj (e.inverse.obj Y))) =
          e.functor.map (e.unit.app (T.obj (e.inverse.obj Y))) := by
      rw [← cancel_mono (e.counit.app (e.functor.obj (T.obj (e.inverse.obj Y))))]
      simp [e.functor_unit_comp]
    rw [htri, ← e.functor.map_comp, ← e.functor.map_comp]
    have hη :
        e.unitInv.app (T.obj (e.inverse.obj Y)) ≫ T.η.app (T.obj (e.inverse.obj Y)) =
          T.η.app (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y)))) ≫
            T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) := by
      simpa using T.η.naturality (e.unitInv.app (T.obj (e.inverse.obj Y)))
    have hinner :
        e.unit.app (T.obj (e.inverse.obj Y)) ≫
          T.η.app (e.inverse.obj (e.functor.obj (T.obj (e.inverse.obj Y)))) ≫
          T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) =
          𝟙 (T.obj (e.inverse.obj Y)) := by
      rw [← Category.assoc (T.η.app _), ← hη, ← Category.assoc, ← Category.assoc]
      simp [T.left_unit]
    rw [hinner]
    exact e.functor.map_id _
  right_unit := fun Y ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, ← e.functor.map_comp]
    have htri :
        e.inverse.map (e.counitInv.app Y) = e.unit.app (e.inverse.obj Y) := by
      rw [← cancel_mono (e.unitInv.app (e.inverse.obj Y))]
      simp
    have hnat :
        e.inverse.map (e.functor.map (T.η.app (e.inverse.obj Y))) ≫
          e.unitInv.app (T.obj (e.inverse.obj Y)) =
        e.unitInv.app (e.inverse.obj Y) ≫ T.η.app (e.inverse.obj Y) := by
      simp
    have hinner :
        T.map (e.inverse.map (e.counitInv.app Y ≫ e.functor.map (T.η.app (e.inverse.obj Y)))) ≫
          T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y) =
          𝟙 (T.obj (e.inverse.obj Y)) := by
      rw [← Category.assoc, ← T.map_comp, e.inverse.map_comp, htri, Category.assoc,
        hnat, ← Category.assoc, e.unitIso.hom_inv_id_app]
      simp [T.right_unit]
    rw [hinner]
    exact e.functor.map_id _

/-- Definitional formula for the underlying functor of `conjugateMonad`. -/
theorem conjugateMonad_def {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) :
    ((conjugateMonad e T : _root_.CategoryTheory.Monad 𝒟) : 𝒟 ⥤ 𝒟) =
      e.inverse ⋙ (T : 𝒞 ⥤ 𝒞) ⋙ e.functor :=
  rfl

/-- Object action of `conjugateMonad`. -/
@[simp]
theorem conjugateMonad_obj {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) (Y : 𝒟) :
    (conjugateMonad e T).obj Y = e.functor.obj (T.obj (e.inverse.obj Y)) :=
  rfl

/-- Morphism action of `conjugateMonad`. -/
@[simp]
theorem conjugateMonad_map {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) {X Y : 𝒟} (f : X ⟶ Y) :
    (conjugateMonad e T).map f = e.functor.map (T.map (e.inverse.map f)) :=
  rfl

/-- Unit component of `conjugateMonad`. -/
@[simp]
theorem conjugateMonad_η_app {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) (Y : 𝒟) :
    (conjugateMonad e T).η.app Y =
      e.counitInv.app Y ≫ e.functor.map (T.η.app (e.inverse.obj Y)) :=
  rfl

/-- Multiplication component of `conjugateMonad`. -/
@[simp]
theorem conjugateMonad_μ_app {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) (Y : 𝒟) :
    (conjugateMonad e T).μ.app Y =
      e.functor.map
        (T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y)) :=
  rfl

/-- Conjugating a monad along the identity equivalence produces a canonically isomorphic monad. -/
def conjugateMonadIdIso {𝒞 : Type u₁} [Category.{v₁} 𝒞] (T : _root_.CategoryTheory.Monad 𝒞) :
    conjugateMonad _root_.CategoryTheory.Equivalence.refl T ≅ T :=
  MonadIso.mk (NatIso.ofComponents (fun X ↦ Iso.refl (T.obj X)) (fun _ ↦ by simp))
    (by
      intro X
      change (𝟙 X ≫ T.η.app X) ≫ 𝟙 (T.obj X) = T.η.app X
      simp)
    (by
      intro X
      change (T.map (𝟙 (T.obj X)) ≫ T.μ.app X) ≫ 𝟙 (T.obj X) =
        (T.map (𝟙 (T.obj X)) ≫ 𝟙 (T.obj (T.obj X))) ≫ T.μ.app X
      simp)

/-- Forward component of `conjugateMonadIdIso T` at `X`. -/
@[simp] lemma conjugateMonadIdIso_hom_app {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    (T : _root_.CategoryTheory.Monad 𝒞) (X : 𝒞) :
    (conjugateMonadIdIso T).hom.app X = 𝟙 (T.obj X) := by rfl

/-- Inverse component of `conjugateMonadIdIso T` at `X`. -/
@[simp] lemma conjugateMonadIdIso_inv_app {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    (T : _root_.CategoryTheory.Monad 𝒞) (X : 𝒞) :
    (conjugateMonadIdIso T).inv.app X = 𝟙 (T.obj X) := by rfl

/-- Conjugation of monads is pseudofunctorial with respect to composition of equivalences. -/
def conjugateMonadTransIso {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {ℰ : Type u₃} [Category.{v₃} ℰ] (e₁ : 𝒞 ≌ 𝒟) (e₂ : 𝒟 ≌ ℰ)
    (T : _root_.CategoryTheory.Monad 𝒞) :
    conjugateMonad (e₁.trans e₂) T ≅ conjugateMonad e₂ (conjugateMonad e₁ T) :=
  MonadIso.mk
    (NatIso.ofComponents (fun Z ↦ Iso.refl _) (fun _ ↦ by simp))
    (fun _ ↦ by dsimp [NatIso.ofComponents, Equivalence.trans, Equivalence.counitInv]; simp)
    (fun _ ↦ by dsimp [NatIso.ofComponents, Equivalence.trans, Equivalence.unitInv]; simp)

/-- Forward component of `conjugateMonadTransIso e₁ e₂ T` at `Z`. -/
@[simp] lemma conjugateMonadTransIso_hom_app {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    {𝒟 : Type u₂} [Category.{v₂} 𝒟] {ℰ : Type u₃} [Category.{v₃} ℰ]
    (e₁ : 𝒞 ≌ 𝒟) (e₂ : 𝒟 ≌ ℰ) (T : _root_.CategoryTheory.Monad 𝒞) (Z : ℰ) :
    (conjugateMonadTransIso e₁ e₂ T).hom.app Z = 𝟙 _ := by rfl

/-- Inverse component of `conjugateMonadTransIso e₁ e₂ T` at `Z`. -/
@[simp] lemma conjugateMonadTransIso_inv_app {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    {𝒟 : Type u₂} [Category.{v₂} 𝒟] {ℰ : Type u₃} [Category.{v₃} ℰ]
    (e₁ : 𝒞 ≌ 𝒟) (e₂ : 𝒟 ≌ ℰ) (T : _root_.CategoryTheory.Monad 𝒞) (Z : ℰ) :
    (conjugateMonadTransIso e₁ e₂ T).inv.app Z = 𝟙 _ := by rfl

private lemma isCartesianNatTrans_whiskerLeft_iff_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {ℰ : Type u₃} [Category.{v₃} ℰ]
    (e : 𝒞 ≌ 𝒟) {F G : 𝒟 ⥤ ℰ} (α : F ⟶ G) :
    IsCartesianNatTrans (Functor.whiskerLeft e.functor α) ↔ IsCartesianNatTrans α := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCartesianNatTrans_whiskerLeft e.functor h⟩
  have hw : IsCartesianNatTrans (Functor.whiskerLeft e.inverse (Functor.whiskerLeft e.functor α)) :=
    isCartesianNatTrans_whiskerLeft e.inverse h
  refine IsCartesianNatTrans.of_iso
    (Functor.isoWhiskerRight e.counitIso F) (Functor.isoWhiskerRight e.counitIso G) ?_ hw
  ext Y
  exact (α.naturality (e.counit.app Y)).symm

/-- Conjugation along an equivalence preserves and reflects cartesianness of monads. -/
theorem isCartesianMonad_conjugateMonad_iff
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) (T : _root_.CategoryTheory.Monad 𝒞) :
    IsCartesianMonad (conjugateMonad e T) ↔ IsCartesianMonad T := by
  simp only [isCartesianMonad_iff]
  have hpres :
      PreservesLimitsOfShape WalkingCospan
          ((conjugateMonad e T : _root_.CategoryTheory.Monad 𝒟) : 𝒟 ⥤ 𝒟) ↔
        PreservesLimitsOfShape WalkingCospan (T : 𝒞 ⥤ 𝒞) := by
    constructor
    · intro h
      have hcomp :
          PreservesLimitsOfShape WalkingCospan
            (e.functor ⋙ ((conjugateMonad e T : _root_.CategoryTheory.Monad 𝒟) : 𝒟 ⥤ 𝒟) ⋙
              e.inverse) :=
        inferInstance
      let eT : e.functor ⋙ ((conjugateMonad e T : _root_.CategoryTheory.Monad 𝒟) : 𝒟 ⥤ 𝒟) ⋙
          e.inverse ≅ (T : 𝒞 ⥤ 𝒞) :=
        NatIso.ofComponents
          (fun X ↦
            e.inverse.mapIso (e.functor.mapIso (T.mapIso (e.unitIso.app X).symm)) ≪≫
              (e.unitIso.app (T.obj X)).symm)
          (fun {X Y} f ↦ by
            simp only [Functor.comp_obj, Functor.comp_map, conjugateMonad_map, Iso.trans_hom,
              Iso.symm_hom, Category.assoc]
            have h1 : e.inverse.map (e.functor.map (T.map f)) ≫ e.unitInv.app (T.obj Y) =
                e.unitInv.app (T.obj X) ≫ T.map f := by
              simp
            have h2 : e.inverse.map (e.functor.map f) ≫ e.unitInv.app Y =
                e.unitInv.app X ≫ f := by
              simp
            calc
              e.inverse.map (e.functor.map (T.map (e.inverse.map (e.functor.map f)))) ≫
                e.inverse.map (e.functor.map (T.map (e.unitInv.app Y))) ≫
                e.unitInv.app (T.obj Y)
              _ = e.inverse.map (e.functor.map (T.map
                    (e.inverse.map (e.functor.map f) ≫ e.unitInv.app Y))) ≫
                  e.unitInv.app (T.obj Y) := by
                  rw [← Category.assoc, ← e.inverse.map_comp, ← e.functor.map_comp, ← T.map_comp]
              _ = e.inverse.map (e.functor.map (T.map (e.unitInv.app X))) ≫
                  e.inverse.map (e.functor.map (T.map f)) ≫ e.unitInv.app (T.obj Y) := by
                  rw [h2, T.map_comp, e.functor.map_comp, e.inverse.map_comp, Category.assoc]
              _ = e.inverse.map (e.functor.map (T.map (e.unitInv.app X))) ≫
                  e.unitInv.app (T.obj X) ≫ T.map f := by
                  rw [h1])
      exact preservesLimitsOfShape_of_natIso eT
    · intro h
      change PreservesLimitsOfShape WalkingCospan (e.inverse ⋙ (T : 𝒞 ⥤ 𝒞) ⋙ e.functor)
      infer_instance
  have hη : IsCartesianNatTrans (conjugateMonad e T).η ↔ IsCartesianNatTrans T.η := by
    have hη_eq :
        (conjugateMonad e T).η =
          e.counitIso.inv ≫ Functor.whiskerRight (Functor.whiskerLeft e.inverse T.η) e.functor := by
      ext Y
      simp [Equivalence.counitInv]
    have hη_iso :
        IsCartesianNatTrans (conjugateMonad e T).η ↔
          IsCartesianNatTrans
            (Functor.whiskerRight (Functor.whiskerLeft e.inverse T.η) e.functor) := by
      constructor
      · intro h
        refine IsCartesianNatTrans.of_iso e.counitIso.symm (Iso.refl _) ?_ h
        ext Y
        change (conjugateMonad e T).η.app Y ≫ 𝟙 _ =
          e.counitIso.inv.app Y ≫ e.functor.map (T.η.app (e.inverse.obj Y))
        rw [Category.comp_id]
        rfl
      · intro h
        rw [hη_eq]
        exact (IsCartesianNatTrans.of_isIso e.counitIso.inv).comp h
    rw [hη_iso, isCartesianNatTrans_whiskerRight_iff_of_equivalence]
    exact isCartesianNatTrans_whiskerLeft_iff_of_equivalence e.symm T.η
  have hμ : IsCartesianNatTrans (conjugateMonad e T).μ ↔ IsCartesianNatTrans T.μ := by
    let eDom :
        ((conjugateMonad e T : _root_.CategoryTheory.Monad 𝒟) : 𝒟 ⥤ 𝒟) ⋙
            ((conjugateMonad e T : _root_.CategoryTheory.Monad 𝒟) : 𝒟 ⥤ 𝒟) ≅
          e.inverse ⋙ ((T : 𝒞 ⥤ 𝒞) ⋙ (T : 𝒞 ⥤ 𝒞)) ⋙ e.functor :=
      NatIso.ofComponents
        (fun Y ↦ e.functor.mapIso (T.mapIso (e.unitIso.app (T.obj (e.inverse.obj Y))).symm))
        (fun {X Y} f ↦ by
          change e.functor.map (T.map (e.inverse.map (e.functor.map (T.map (e.inverse.map f))))) ≫
              e.functor.map (T.map (e.unitInv.app (T.obj (e.inverse.obj Y)))) =
            e.functor.map (T.map (e.unitInv.app (T.obj (e.inverse.obj X)))) ≫
              e.functor.map (T.map (T.map (e.inverse.map f)))
          rw [← e.functor.map_comp, ← e.functor.map_comp, ← T.map_comp, ← T.map_comp]
          congr 2
          simp)
    have hμ_iso :
        IsCartesianNatTrans (conjugateMonad e T).μ ↔
          IsCartesianNatTrans
            (Functor.whiskerRight (Functor.whiskerLeft e.inverse T.μ) e.functor) := by
      constructor
      · intro h
        refine IsCartesianNatTrans.of_iso eDom (Iso.refl _) ?_ h
        ext Y
        change (conjugateMonad e T).μ.app Y ≫ 𝟙 _ =
          e.functor.map (T.map (e.unitInv.app (T.obj (e.inverse.obj Y)))) ≫
            e.functor.map (T.μ.app (e.inverse.obj Y))
        simp [conjugateMonad_μ_app]
      · intro h
        refine IsCartesianNatTrans.of_iso eDom.symm (Iso.refl _) ?_ h
        ext Y
        change e.functor.map (T.μ.app (e.inverse.obj Y)) ≫ 𝟙 _ =
          e.functor.map (T.map (e.unit.app (T.obj (e.inverse.obj Y)))) ≫
            e.functor.map
              (T.map (e.unitInv.app (T.obj (e.inverse.obj Y))) ≫ T.μ.app (e.inverse.obj Y))
        rw [Category.comp_id, ← e.functor.map_comp, ← Category.assoc, ← T.map_comp,
          e.unitIso.hom_inv_id_app, T.map_id, Category.id_comp]
    rw [hμ_iso, isCartesianNatTrans_whiskerRight_iff_of_equivalence]
    exact isCartesianNatTrans_whiskerLeft_iff_of_equivalence e.symm T.μ
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hpres.mp h1, hη.mp h2, hμ.mp h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨hpres.mpr h1, hη.mpr h2, hμ.mpr h3⟩⟩

/-- A monad on a Giraud topos is cartesian if and only if its conjugate on the canonical
sheaf category is cartesian. -/
theorem isCartesianMonad_giraudCanonicalSheaf_iff
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) (T : _root_.CategoryTheory.Monad ℰ) :
    IsCartesianMonad (conjugateMonad hG.canonicalSheafEquiv T) ↔ IsCartesianMonad T :=
  isCartesianMonad_conjugateMonad_iff hG.canonicalSheafEquiv T

/-- Every cartesian monad on a Grothendieck topos with finite limits induces a cartesian monad
on the canonical sheaf category via Giraud's characterization. -/
theorem isGrothendieckTopos_conjugateCartesianMonad_exists
    {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hTopos : IsGrothendieckTopos.{v} ℰ) {T : _root_.CategoryTheory.Monad ℰ}
    (hT : IsCartesianMonad T) :
    ∃ (hG : SatisfiesGiraudAxioms.{v} ℰ),
      IsCartesianMonad (conjugateMonad hG.canonicalSheafEquiv T) := by
  have hG : SatisfiesGiraudAxioms.{v} ℰ :=
    (isGrothendieckTopos_iff_satisfiesGiraudAxioms ℰ).mp hTopos
  exact ⟨hG, (isCartesianMonad_giraudCanonicalSheaf_iff hG T).mpr hT⟩

/-! ### 3. Concrete Non-Invertible Cartesian Natural Transformation on `Type 0` -/

/-- The endofunctor `X ↦ X × Bool` on `Type 0`. -/
@[expose]
def prodBoolFunctor : Type 0 ⥤ Type 0 where
  obj X := X × Bool
  map f := ↾fun p ↦ (f p.1, p.2)

/-- The first-projection natural transformation `(X ↦ X × Bool) ⟶ 𝟭 (Type 0)`. -/
@[expose]
def prodBoolFstNatTrans : prodBoolFunctor ⟶ 𝟭 (Type 0) where
  app X := ↾(_root_.Prod.fst : X × Bool → X)

/-- Definitional characterization of `prodBoolFstNatTrans`. -/
theorem prodBoolFstNatTrans_def (X : Type 0) :
    prodBoolFstNatTrans.app X = ↾(_root_.Prod.fst : X × Bool → X) :=
  rfl

/-- `prodBoolFstNatTrans` is a cartesian natural transformation on `Type 0`. -/
theorem isCartesianNatTrans_prodBoolFstNatTrans :
    IsCartesianNatTrans prodBoolFstNatTrans := by
  rw [isCartesianNatTrans_iff]
  intro X Y f
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨h₁, h₂⟩
    have h₂' : (f x₁, b₁) = (f x₂, b₂) := h₂
    exact Prod.ext h₁ (congrArg (fun p : Y × Bool ↦ p.2) h₂')
  · rintro x ⟨y, b⟩ hxy
    refine ⟨(x, b), rfl, Prod.ext hxy rfl⟩

/-- `prodBoolFstNatTrans` is not a natural isomorphism. -/
theorem not_isIso_prodBoolFstNatTrans : ¬ IsIso prodBoolFstNatTrans := by
  intro hIso
  have hcomp : IsIso (prodBoolFstNatTrans.app PUnit) := inferInstance
  have hinv := (isIso_iff_bijective (prodBoolFstNatTrans.app PUnit)).mp hcomp
  have heq : (PUnit.unit, true) = (PUnit.unit, false) :=
    hinv.1 (rfl : _root_.Prod.fst (PUnit.unit, true) = _root_.Prod.fst (PUnit.unit, false))
  exact Bool.noConfusion (congrArg _root_.Prod.snd heq)

end PaperLib.CategoryTheory.Monad

end
