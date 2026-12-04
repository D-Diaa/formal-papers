/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FiberedCategory.ArrowFibrations
public import PaperLib.CategoryTheory.FiberedCategory.CartesianArrow
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration
public import PaperLib.CategoryTheory.Monad.Cartesian
public import PaperLib.CategoryTheory.Monad.CartesianConjugation

import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Codomain Cartesian Morphisms and Opfibration Pushforward Transport

This module characterizes cartesian morphisms of the codomain functor `Arrow.rightFunc` without
assuming global pullbacks, identifies cartesian natural transformations with arrow-valued
functors landing in cartesian squares, constructs Beck–Chevalley pushforward comparison
isomorphisms along naturality squares in Grothendieck opfibrations, and proves reflection of
pre-opfibrations and opfibrations along object-injective equivalences under standard Lean axioms.

## Main declarations

* **Arrow functors and codomain cartesian morphisms**:
  `natTransToArrow`, `arrowRightFunc_isCartesian_iff_isPullback`,
  `isCartesianNatTrans_iff_arrowRightFunc_isCartesian`,
  `isCocartesianFunctor_mapArrow_rightFunc`,
  `mapArrow_arrowRightFunc_isCocartesian_iff_of_equivalence`, and
  `mapArrow_arrowRightFunc_isCartesian_iff_of_equivalence`.
* **Opfibration pushforwards and equivalence reflection**:
  `isPreOpfibered_pushforward_cartesianTrans`, `pushforwardCartesianSquareIso`,
  `pushforwardCartesianSquareIso_isHomLift`, `isCocartesian_comp_injObj_iff`,
  `isPreOpfibered_comp_equiv_of_injective`, and `isOpfibered_comp_equiv_of_injective`.
-/

public section

namespace PaperLib.CategoryTheory.FiberedCategory

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open PaperLib.CategoryTheory.Monad

universe u u₁ u₂ u₃ v v₁ v₂ v₃

/-! ### 1. Arrow Functors and Codomain Cartesian Morphisms -/

/-- The functor `𝒞 ⥤ Arrow 𝒟` associated to a natural transformation `α : F ⟶ G`. -/
@[expose]
def natTransToArrow
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G) : 𝒞 ⥤ Arrow 𝒟 where
  obj X := Arrow.mk (α.app X)
  map f := Arrow.homMk (F.map f) (G.map f) (α.naturality f)
  map_id X := by
    ext <;> simp
  map_comp f g := by
    ext <;> simp

/-- Definitional characterization of `natTransToArrow`. -/
theorem natTransToArrow_def
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G) (X : 𝒞) :
    (natTransToArrow α).obj X = Arrow.mk (α.app X) :=
  rfl

/-- Object action of `natTransToArrow`. -/
@[simp]
theorem natTransToArrow_obj
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G) (X : 𝒞) :
    (natTransToArrow α).obj X = Arrow.mk (α.app X) :=
  rfl

/-- Morphism action of `natTransToArrow`. -/
@[simp]
theorem natTransToArrow_map
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G) {X Y : 𝒞} (f : X ⟶ Y) :
    (natTransToArrow α).map f = Arrow.homMk (F.map f) (G.map f) (α.naturality f) :=
  rfl

/-- A morphism in `Arrow 𝒞` is cartesian for `Arrow.rightFunc` if and only if its
underlying commuting square in `𝒞` is a pullback square, with no ambient pullback assumption. -/
theorem arrowRightFunc_isCartesian_iff_isPullback
    {𝒞 : Type u} [Category.{v} 𝒞] {a b : Arrow 𝒞} (φ : a ⟶ b) :
    (Arrow.rightFunc (C := 𝒞)).IsCartesian φ.right φ ↔
      IsPullback φ.left a.hom b.hom φ.right := by
  constructor
  · intro hφ
    have : (Arrow.rightFunc (C := 𝒞)).IsCartesian φ.right φ := hφ
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk φ.w
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
    · let c : Arrow 𝒞 := Arrow.mk s.snd
      let ψ : c ⟶ b := Arrow.homMk s.fst φ.right s.condition
      have : (Arrow.rightFunc (C := 𝒞)).IsHomLift φ.right ψ :=
        IsHomLift.map (p := Arrow.rightFunc (C := 𝒞)) ψ
      exact (Functor.IsCartesian.map (Arrow.rightFunc (C := 𝒞)) φ.right φ ψ).left
    · let c : Arrow 𝒞 := Arrow.mk s.snd
      let ψ : c ⟶ b := Arrow.homMk s.fst φ.right s.condition
      have : (Arrow.rightFunc (C := 𝒞)).IsHomLift φ.right ψ :=
        IsHomLift.map (p := Arrow.rightFunc (C := 𝒞)) ψ
      exact congrArg CommaMorphism.left
        (Functor.IsCartesian.fac (Arrow.rightFunc (C := 𝒞)) φ.right φ ψ)
    · let c : Arrow 𝒞 := Arrow.mk s.snd
      let ψ : c ⟶ b := Arrow.homMk s.fst φ.right s.condition
      have : (Arrow.rightFunc (C := 𝒞)).IsHomLift φ.right ψ :=
        IsHomLift.map (p := Arrow.rightFunc (C := 𝒞)) ψ
      let χ : c ⟶ a := Functor.IsCartesian.map (Arrow.rightFunc (C := 𝒞)) φ.right φ ψ
      have hlift : (Arrow.rightFunc (C := 𝒞)).IsHomLift (𝟙 a.right) χ :=
        Functor.IsCartesian.map_isHomLift (Arrow.rightFunc (C := 𝒞)) φ.right φ ψ
      have hχr : χ.right = 𝟙 a.right := by
        have h := @IsHomLift.eq_of_isHomLift _ _ _ _ (Arrow.rightFunc (C := 𝒞)) c a (𝟙 a.right) χ
          hlift
        exact h.symm
      have hw := χ.w
      rw [hχr] at hw
      dsimp [c] at hw
      rw [Category.comp_id] at hw
      exact hw
    · let c : Arrow 𝒞 := Arrow.mk s.snd
      let ψ : c ⟶ b := Arrow.homMk s.fst φ.right s.condition
      have : (Arrow.rightFunc (C := 𝒞)).IsHomLift φ.right ψ :=
        IsHomLift.map (p := Arrow.rightFunc (C := 𝒞)) ψ
      let χ' : c ⟶ a := Arrow.homMk m (𝟙 a.right) (by simpa [c] using hm₂)
      have : (Arrow.rightFunc (C := 𝒞)).IsHomLift (𝟙 a.right) χ' :=
        IsHomLift.map (p := Arrow.rightFunc (C := 𝒞)) χ'
      have huniq : χ' = Functor.IsCartesian.map (Arrow.rightFunc (C := 𝒞)) φ.right φ ψ := by
        apply Functor.IsCartesian.map_uniq (Arrow.rightFunc (C := 𝒞)) φ.right φ ψ χ'
        ext
        · exact hm₁
        · exact Category.id_comp _
      exact congrArg CommaMorphism.left huniq
  · intro hpb
    have := (Arrow.isStronglyCartesian_rightFunc_iff_isPullback φ).mpr hpb
    infer_instance

/-- A natural transformation `α : F ⟶ G` is cartesian if and only if its arrow functor
`natTransToArrow α` sends every morphism to an `Arrow.rightFunc`-cartesian morphism. -/
theorem isCartesianNatTrans_iff_arrowRightFunc_isCartesian
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (α : F ⟶ G) :
    IsCartesianNatTrans α ↔
      ∀ ⦃X Y : 𝒞⦄ (f : X ⟶ Y),
        (Arrow.rightFunc (C := 𝒟)).IsCartesian (G.map f) ((natTransToArrow α).map f) := by
  rw [isCartesianNatTrans_iff]
  refine ⟨fun h X Y f ↦ ?_, fun h X Y f ↦ ?_⟩
  · exact (arrowRightFunc_isCartesian_iff_isPullback ((natTransToArrow α).map f)).mpr
      (h f).flip
  · exact ((arrowRightFunc_isCartesian_iff_isPullback ((natTransToArrow α).map f)).mp
      (h f)).flip

/-- For every functor `F : 𝒞 ⥤ 𝒟`, the induced functor `F.mapArrow` is a cocartesian functor
between the codomain opfibrations. -/
theorem isCocartesianFunctor_mapArrow_rightFunc
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (F : 𝒞 ⥤ 𝒟) :
    Functor.IsCocartesianFunctor (Arrow.rightFunc (C := 𝒞)) (Arrow.rightFunc (C := 𝒟))
      F.mapArrow := by
  rw [Functor.isCocartesianFunctor_iff]
  intro a b φ hφ
  have : IsIso φ.left := (Arrow.isCocartesian_rightFunc_iff_isIso_left φ).mp hφ
  have : IsIso (F.mapArrow.map φ).left := inferInstanceAs (IsIso (F.map φ.left))
  exact (Arrow.isCocartesian_rightFunc_iff_isIso_left (F.mapArrow.map φ)).mpr this

/-- An equivalence preserves and reflects `Arrow.rightFunc`-cocartesian morphisms. -/
theorem mapArrow_arrowRightFunc_isCocartesian_iff_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) {a b : Arrow 𝒞} (φ : a ⟶ b) :
    (Arrow.rightFunc (C := 𝒟)).IsCocartesian (e.functor.map φ.right)
        (e.functor.mapArrow.map φ) ↔
      (Arrow.rightFunc (C := 𝒞)).IsCocartesian φ.right φ := by
  change (Arrow.rightFunc (C := 𝒟)).IsCocartesian (e.functor.mapArrow.map φ).right
      (e.functor.mapArrow.map φ) ↔
    (Arrow.rightFunc (C := 𝒞)).IsCocartesian φ.right φ
  rw [Arrow.isCocartesian_rightFunc_iff_isIso_left, Arrow.isCocartesian_rightFunc_iff_isIso_left]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsIso (e.functor.map φ.left) := h
    exact isIso_of_reflects_iso φ.left e.functor
  · exact (e.functor.mapIso (@asIso _ _ _ _ φ.left h)).isIso_hom

/-- An equivalence preserves and reflects `Arrow.rightFunc`-cartesian morphisms. -/
theorem mapArrow_arrowRightFunc_isCartesian_iff_of_equivalence
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (e : 𝒞 ≌ 𝒟) {a b : Arrow 𝒞} (φ : a ⟶ b) :
    (Arrow.rightFunc (C := 𝒟)).IsCartesian (e.functor.map φ.right)
        (e.functor.mapArrow.map φ) ↔
      (Arrow.rightFunc (C := 𝒞)).IsCartesian φ.right φ := by
  change (Arrow.rightFunc (C := 𝒟)).IsCartesian (e.functor.mapArrow.map φ).right
      (e.functor.mapArrow.map φ) ↔
    (Arrow.rightFunc (C := 𝒞)).IsCartesian φ.right φ
  rw [arrowRightFunc_isCartesian_iff_isPullback, arrowRightFunc_isCartesian_iff_isPullback]
  exact isPullback_map_iff_of_equivalence e

/-! ### 2. Opfibration Pushforward Comparison and Equivalence Reflection -/

/-- Given a pre-opfibration `p : 𝒳 ⥤ 𝒮` and a cartesian natural transformation `α : F ⟶ G`,
each naturality square of `α` is a pullback square in `𝒮` and induces a canonical vertical
isomorphism between the two composite pushforwards over `G.obj Y` intertwining
`pushforwardMap`. -/
theorem isPreOpfibered_pushforward_cartesianTrans
    {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    {𝒞 : Type u₃} [Category.{v₃} 𝒞]
    (p : 𝒳 ⥤ 𝒮) [p.IsPreOpfibered]
    {F G : 𝒞 ⥤ 𝒮} {α : F ⟶ G} (hα : IsCartesianNatTrans α)
    {X Y : 𝒞} (f : X ⟶ Y) {a : 𝒳} (ha : p.obj a = F.obj X) :
    IsPullback (α.app X) (F.map f) (G.map f) (α.app Y) ∧
      ∃ e : Functor.IsPreOpfibered.pushforwardObj ha (α.app X ≫ G.map f) ≅
          Functor.IsPreOpfibered.pushforwardObj ha (F.map f ≫ α.app Y),
        p.IsHomLift (𝟙 (G.obj Y)) e.hom ∧
        Functor.IsPreOpfibered.pushforwardMap ha (α.app X ≫ G.map f) ≫ e.hom =
          Functor.IsPreOpfibered.pushforwardMap ha (F.map f ≫ α.app Y) := by
  have hpb : IsPullback (α.app X) (F.map f) (G.map f) (α.app Y) := hα.isPullback f
  have hcomm : α.app X ≫ G.map f = F.map f ≫ α.app Y := hpb.w
  refine ⟨hpb, ?_⟩
  let g₁ : F.obj X ⟶ G.obj Y := α.app X ≫ G.map f
  let g₂ : F.obj X ⟶ G.obj Y := F.map f ≫ α.app Y
  let φ₁ := Functor.IsPreOpfibered.pushforwardMap ha g₁
  let φ₂ := Functor.IsPreOpfibered.pushforwardMap ha g₂
  have : p.IsCocartesian g₁ φ₁ := Functor.IsPreOpfibered.pushforwardMap_isCocartesian ha g₁
  have hφ₂_cocart : p.IsCocartesian g₁ φ₂ := by
    have : g₁ = g₂ := hcomm
    rw [this]
    exact Functor.IsPreOpfibered.pushforwardMap_isCocartesian ha g₂
  refine ⟨Functor.IsCocartesian.codomainUniqueUpToIso p g₁ φ₁ φ₂, ?_, ?_⟩
  · exact Functor.IsCocartesian.map_isHomLift p g₁ φ₁ φ₂
  · exact Functor.IsCocartesian.fac p g₁ φ₁ φ₂

/-- In an opfibration `p : 𝒳 ⥤ 𝒮`, any naturality square of `α : F ⟶ G` induces a canonical
two-step Beck–Chevalley isomorphism between iterated pushforwards. -/
noncomputable def pushforwardCartesianSquareIso
    {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    {𝒞 : Type u₃} [Category.{v₃} 𝒞]
    (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered]
    {F G : 𝒞 ⥤ 𝒮} (α : F ⟶ G) {X Y : 𝒞} (f : X ⟶ Y)
    {a : 𝒳} (ha : p.obj a = F.obj X) :
    Functor.IsPreOpfibered.pushforwardObj
        (Functor.IsPreOpfibered.pushforwardObj_proj ha (α.app X)) (G.map f) ≅
      Functor.IsPreOpfibered.pushforwardObj
        (Functor.IsPreOpfibered.pushforwardObj_proj ha (F.map f)) (α.app Y) :=
  (Functor.IsOpfibered.pushforwardPushforwardIso ha (α.app X) (G.map f)).symm ≪≫
    eqToIso (congrArg (Functor.IsPreOpfibered.pushforwardObj ha) (α.naturality f).symm) ≪≫
    Functor.IsOpfibered.pushforwardPushforwardIso ha (F.map f) (α.app Y)

/-- Definitional expansion of `pushforwardCartesianSquareIso`. -/
lemma pushforwardCartesianSquareIso_def {𝒳 : Type u₁} [Category.{v₁} 𝒳]
    {𝒮 : Type u₂} [Category.{v₂} 𝒮] {𝒞 : Type u₃} [Category.{v₃} 𝒞]
    (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] {F G : 𝒞 ⥤ 𝒮} (α : F ⟶ G) {X Y : 𝒞} (f : X ⟶ Y)
    {a : 𝒳} (ha : p.obj a = F.obj X) :
    pushforwardCartesianSquareIso p α f ha =
      (Functor.IsOpfibered.pushforwardPushforwardIso ha (α.app X) (G.map f)).symm ≪≫
        eqToIso (congrArg (Functor.IsPreOpfibered.pushforwardObj ha) (α.naturality f).symm) ≪≫
        Functor.IsOpfibered.pushforwardPushforwardIso ha (F.map f) (α.app Y) := by
  rfl

/-- `pushforwardCartesianSquareIso` is a vertical isomorphism over `𝟙 (G.obj Y)`. -/
lemma pushforwardCartesianSquareIso_isHomLift {𝒳 : Type u₁} [Category.{v₁} 𝒳]
    {𝒮 : Type u₂} [Category.{v₂} 𝒮] {𝒞 : Type u₃} [Category.{v₃} 𝒞]
    (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] {F G : 𝒞 ⥤ 𝒮} (α : F ⟶ G) {X Y : 𝒞} (f : X ⟶ Y)
    {a : 𝒳} (ha : p.obj a = F.obj X) :
    p.IsHomLift (𝟙 (G.obj Y)) (pushforwardCartesianSquareIso p α f ha).hom := by
  have : p.IsHomLift (𝟙 (G.obj Y))
      (Functor.IsOpfibered.pushforwardPushforwardIso ha (α.app X) (G.map f)).inv :=
    Functor.IsCocartesian.map_isHomLift p (α.app X ≫ G.map f) _ _
  have : p.IsHomLift (𝟙 (G.obj Y))
      (eqToHom (congrArg (Functor.IsPreOpfibered.pushforwardObj ha) (α.naturality f).symm)) :=
    IsHomLift.of_fac p (𝟙 (G.obj Y)) _
      (Functor.IsPreOpfibered.pushforwardObj_proj ha (α.app X ≫ G.map f))
      (Functor.IsPreOpfibered.pushforwardObj_proj ha (F.map f ≫ α.app Y))
      (by rw [eqToHom_map]; simp)
  have : p.IsHomLift (𝟙 (G.obj Y))
      (Functor.IsOpfibered.pushforwardPushforwardIso ha (F.map f) (α.app Y)).hom :=
    Functor.IsCocartesian.map_isHomLift p (F.map f ≫ α.app Y) _ _
  have : p.IsHomLift (𝟙 (G.obj Y))
      ((Functor.IsOpfibered.pushforwardPushforwardIso ha (α.app X) (G.map f)).inv ≫
        eqToHom (congrArg (Functor.IsPreOpfibered.pushforwardObj ha) (α.naturality f).symm)) := by
    simpa only [Category.id_comp] using
      IsHomLift.comp p (𝟙 (G.obj Y)) (𝟙 (G.obj Y))
        (Functor.IsOpfibered.pushforwardPushforwardIso ha (α.app X) (G.map f)).inv
        (eqToHom (congrArg (Functor.IsPreOpfibered.pushforwardObj ha) (α.naturality f).symm))
  simpa only [pushforwardCartesianSquareIso_def, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    Category.id_comp, Category.assoc] using
    IsHomLift.comp p (𝟙 (G.obj Y)) (𝟙 (G.obj Y))
      ((Functor.IsOpfibered.pushforwardPushforwardIso ha (α.app X) (G.map f)).inv ≫
        eqToHom (congrArg (Functor.IsPreOpfibered.pushforwardObj ha) (α.naturality f).symm))
      (Functor.IsOpfibered.pushforwardPushforwardIso ha (F.map f) (α.app Y)).hom

private lemma isHomLift_comp_injObj_iff
    {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    {𝒯 : Type u₃} [Category.{v₃} 𝒯]
    (p : 𝒳 ⥤ 𝒮) (e : 𝒮 ≌ 𝒯) (he : Function.Injective e.functor.obj)
    {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    (p ⋙ e.functor).IsHomLift (e.functor.map f) φ ↔ p.IsHomLift f φ := by
  constructor
  · intro h
    have ha : p.obj a = R := he (IsHomLift.domain_eq (p ⋙ e.functor) (e.functor.map f) φ)
    have hb : p.obj b = S := he (IsHomLift.codomain_eq (p ⋙ e.functor) (e.functor.map f) φ)
    refine IsHomLift.of_fac p f φ ha hb ?_
    apply e.functor.map_injective
    have hh := IsHomLift.fac (p ⋙ e.functor) (e.functor.map f) φ
    simpa [Functor.map_comp, eqToHom_map] using hh
  · intro h
    have ha : (p ⋙ e.functor).obj a = e.functor.obj R :=
      congrArg e.functor.obj (IsHomLift.domain_eq p f φ)
    have hb : (p ⋙ e.functor).obj b = e.functor.obj S :=
      congrArg e.functor.obj (IsHomLift.codomain_eq p f φ)
    refine IsHomLift.of_fac (p ⋙ e.functor) (e.functor.map f) φ ha hb ?_
    have hh := congrArg e.functor.map (IsHomLift.fac p f φ)
    simpa [Functor.map_comp, eqToHom_map] using hh

/-- Post-composing a functor `p : 𝒳 ⥤ 𝒮` with an equivalence `e : 𝒮 ≌ 𝒯` that is injective on
objects preserves and reflects cocartesian morphisms. -/
theorem isCocartesian_comp_injObj_iff
    {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    {𝒯 : Type u₃} [Category.{v₃} 𝒯]
    (p : 𝒳 ⥤ 𝒮) (e : 𝒮 ≌ 𝒯) (he : Function.Injective e.functor.obj)
    {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    (p ⋙ e.functor).IsCocartesian (e.functor.map f) φ ↔ p.IsCocartesian f φ := by
  constructor
  · intro h
    have : p.IsHomLift f φ := (isHomLift_comp_injObj_iff p e he f φ).mp h.toIsHomLift
    refine ⟨fun {c} ψ hψ ↦ ?_⟩
    have : (p ⋙ e.functor).IsHomLift (e.functor.map f) ψ :=
      (isHomLift_comp_injObj_iff p e he f ψ).mpr hψ
    obtain ⟨χ, ⟨hχlift, hχfac⟩, hχuniq⟩ := h.universal_property ψ
    have hχlift' : p.IsHomLift (𝟙 S) χ := by
      have : (p ⋙ e.functor).IsHomLift (e.functor.map (𝟙 S)) χ := by
        simpa using hχlift
      exact (isHomLift_comp_injObj_iff p e he (𝟙 S) χ).mp this
    refine ⟨χ, ⟨hχlift', hχfac⟩, fun χ' ⟨hχ'lift, hχ'fac⟩ ↦ ?_⟩
    apply hχuniq
    refine ⟨?_, hχ'fac⟩
    have : (p ⋙ e.functor).IsHomLift (e.functor.map (𝟙 S)) χ' :=
      (isHomLift_comp_injObj_iff p e he (𝟙 S) χ').mpr hχ'lift
    simpa using this
  · intro h
    have : (p ⋙ e.functor).IsHomLift (e.functor.map f) φ :=
      (isHomLift_comp_injObj_iff p e he f φ).mpr h.toIsHomLift
    refine ⟨fun {c} ψ hψ ↦ ?_⟩
    have : p.IsHomLift f ψ := (isHomLift_comp_injObj_iff p e he f ψ).mp hψ
    obtain ⟨χ, ⟨hχlift, hχfac⟩, hχuniq⟩ := h.universal_property ψ
    have hχlift' : (p ⋙ e.functor).IsHomLift (𝟙 (e.functor.obj S)) χ := by
      have := (isHomLift_comp_injObj_iff p e he (𝟙 S) χ).mpr hχlift
      simpa using this
    refine ⟨χ, ⟨hχlift', hχfac⟩, fun χ' ⟨hχ'lift, hχ'fac⟩ ↦ ?_⟩
    apply hχuniq
    refine ⟨?_, hχ'fac⟩
    have : (p ⋙ e.functor).IsHomLift (e.functor.map (𝟙 S)) χ' := by
      simpa using hχ'lift
    exact (isHomLift_comp_injObj_iff p e he (𝟙 S) χ').mp this

/-- If `p ⋙ e.functor` is a pre-opfibration for an equivalence `e` injective on objects,
then `p` is a pre-opfibration. -/
theorem isPreOpfibered_comp_equiv_of_injective
    {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    {𝒯 : Type u₃} [Category.{v₃} 𝒯]
    (p : 𝒳 ⥤ 𝒮) (e : 𝒮 ≌ 𝒯) (he : Function.Injective e.functor.obj)
    [(p ⋙ e.functor).IsPreOpfibered] :
    p.IsPreOpfibered := by
  rw [Functor.isPreOpfibered_iff]
  intro a S f
  obtain ⟨b, φ, hφ⟩ :=
    Functor.IsPreOpfibered.exists_isCocartesian (p ⋙ e.functor) rfl (e.functor.map f)
  exact ⟨b, φ, (isCocartesian_comp_injObj_iff p e he f φ).mp hφ⟩

/-- If `p ⋙ e.functor` is an opfibration for an equivalence `e` injective on objects,
then `p` is an opfibration. -/
theorem isOpfibered_comp_equiv_of_injective
    {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    {𝒯 : Type u₃} [Category.{v₃} 𝒯]
    (p : 𝒳 ⥤ 𝒮) (e : 𝒮 ≌ 𝒯) (he : Function.Injective e.functor.obj)
    [(p ⋙ e.functor).IsOpfibered] :
    p.IsOpfibered := by
  have : p.IsPreOpfibered := isPreOpfibered_comp_equiv_of_injective p e he
  refine ⟨fun {R S T} f g {a b c} φ ψ hφ hψ ↦ ?_⟩
  have : (p ⋙ e.functor).IsCocartesian (e.functor.map f) φ :=
    (isCocartesian_comp_injObj_iff p e he f φ).mpr hφ
  have : (p ⋙ e.functor).IsCocartesian (e.functor.map g) ψ :=
    (isCocartesian_comp_injObj_iff p e he g ψ).mpr hψ
  have hcomp : (p ⋙ e.functor).IsCocartesian (e.functor.map f ≫ e.functor.map g) (φ ≫ ψ) :=
    Functor.IsOpfibered.comp (p := p ⋙ e.functor) (e.functor.map f) (e.functor.map g) φ ψ
  rw [← e.functor.map_comp] at hcomp
  exact (isCocartesian_comp_injObj_iff p e he (f ≫ g) (φ ≫ ψ)).mp hcomp

end PaperLib.CategoryTheory.FiberedCategory

end
