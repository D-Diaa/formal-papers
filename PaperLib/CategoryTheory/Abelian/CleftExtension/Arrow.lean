/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Abelian.CleftExtension.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Morphism Cleft Extensions and Non-Faithful First-Projection Counterexamples

Building on `PaperLib.CategoryTheory.Abelian.CleftExtension.Basic`, this module constructs the
morphism cleft extension `(Discrete (Fin 2) ⥤ C, Fin 2 ⥤ C)` on any abelian category `C`,
proving that its induced endofunctors `F` and `G` are nilpotent of sharp index `2` while `e` is
neither full nor an equivalence whenever `C` has a nonzero object. It also constructs the
non-faithful exact first-projection retraction `pairFstProj : (Discrete (Fin 2) ⥤ C) ⥤ C` and
proves it admits no cleft extension structure whenever `C` has a nonzero object, with concrete
instantiations on `ModuleCat.{0} ℤ`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Abelian.arrowForget`,
  `PaperLib.CategoryTheory.Abelian.arrowZeroSection`,
  `PaperLib.CategoryTheory.Abelian.arrowLeftAdjoint`,
  `PaperLib.CategoryTheory.Abelian.arrowAdjunction`,
  `PaperLib.CategoryTheory.Abelian.arrowSectionIso`,
  `PaperLib.CategoryTheory.Abelian.arrowCleftExtension`: morphism cleft extension on `Fin 2 ⥤ C`.
- `PaperLib.CategoryTheory.Abelian.arrowCleftExtensionFObjOneIso`,
  `PaperLib.CategoryTheory.Abelian.pairFirst`, `PaperLib.CategoryTheory.Abelian.pairSecond`:
  degree-one kernel identification and concentrated pair objects on `Discrete (Fin 2) ⥤ C`.
- `PaperLib.CategoryTheory.Abelian.pairFstProj`, `PaperLib.CategoryTheory.Abelian.pairZeroExt`,
  `PaperLib.CategoryTheory.Abelian.pairZeroExtCompFstProjIso`,
  `PaperLib.CategoryTheory.Abelian.pairZeroExtAdj`: first-projection functor, zero-extension
  section, and left adjunction on `Discrete (Fin 2) ⥤ C`.

## Main results

- `PaperLib.CategoryTheory.Abelian.isZero_arrowCleftExtension_F_obj_zero`,
  `PaperLib.CategoryTheory.Abelian.isZero_arrowCleftExtension_F_iter_two_obj`,
  `PaperLib.CategoryTheory.Abelian.isZero_arrowCleftExtension_G_iter_two_obj`,
  `PaperLib.CategoryTheory.Abelian.isNilpotent_arrowCleftExtension_F`,
  `PaperLib.CategoryTheory.Abelian.isNilpotent_arrowCleftExtension_G`: sharp index-two nilpotency
  of `F` and `G` for `arrowCleftExtension C`.
- `PaperLib.CategoryTheory.Abelian.not_isZero_arrowCleftExtension_F_obj_of_not_isZero`,
  `PaperLib.CategoryTheory.Abelian.not_isZero_arrowCleftExtension_G_obj_of_not_isZero`,
  `PaperLib.CategoryTheory.Abelian.not_full_arrowCleftExtension_e_of_not_isZero`,
  `PaperLib.CategoryTheory.Abelian.not_isEquivalence_arrowCleftExtension_e_of_not_isZero`:
  sharpness and non-fullness witnesses whenever `C` has a nonzero object, together with concrete
  instantiations on `ModuleCat.{0} ℤ`.
- `PaperLib.CategoryTheory.Abelian.preservesHomology_pairFstProj`,
  `PaperLib.CategoryTheory.Abelian.not_faithful_pairFstProj_of_not_isZero`,
  `PaperLib.CategoryTheory.Abelian.not_epi_pairZeroExtAdj_counit_of_not_isZero`,
  `PaperLib.CategoryTheory.Abelian.not_exists_cleftExtension_pairFstProj_of_not_isZero`:
  exactness yet non-faithfulness of `pairFstProj C` and non-existence of any cleft extension with
  retraction `pairFstProj C` whenever `C` has a nonzero object, instantiated on `ModuleCat.{0} ℤ`.

## References

- [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 1 and Ch. 8, doi:10.1007/3-540-27950-4.
- [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 1–4,
  ISBN 048680903X.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject CategoryTheory.Abelian

namespace PaperLib.CategoryTheory.Abelian

/-! ### The morphism cleft extension and sharp index-two nilpotent endofunctors -/

section ArrowCleftExtension

universe v u
variable (C : Type u) [Category.{v} C]

/-- Forgetful retraction `(Fin 2 ⥤ C) ⥤ (Discrete (Fin 2) ⥤ C)` forgetting the morphism. -/
@[expose] def arrowForget : (Fin 2 ⥤ C) ⥤ (Discrete (Fin 2) ⥤ C) :=
  (Functor.whiskeringLeft (Discrete (Fin 2)) (Fin 2) C).obj (Discrete.functor id)

/-- Definitional formula for `arrowForget C`. -/
lemma arrowForget_def : arrowForget C =
    (Functor.whiskeringLeft (Discrete (Fin 2)) (Fin 2) C).obj (Discrete.functor id) := rfl

variable {C} in
/-- Evaluating `(arrowForget C).obj Y` at `⟨i⟩` yields `Y.obj i`. -/
@[simp, grind =] lemma arrowForget_obj_obj (Y : Fin 2 ⥤ C) (i : Fin 2) :
    ((arrowForget C).obj Y).obj ⟨i⟩ = Y.obj i := rfl

variable {C} in
/-- The `⟨i⟩`-component of `(arrowForget C).map ψ` is `ψ.app i`. -/
@[simp, grind =] lemma arrowForget_map_app {Y Z : Fin 2 ⥤ C} (ψ : Y ⟶ Z) (i : Fin 2) :
    ((arrowForget C).map ψ).app ⟨i⟩ = ψ.app i := rfl

/-- `arrowForget C` is faithful on `Fin 2 ⥤ C`. -/
instance instFaithfulArrowForget : (arrowForget C).Faithful where
  map_injective h :=
    ComposableArrows.hom_ext₁ (NatTrans.congr_app h ⟨0⟩) (NatTrans.congr_app h ⟨1⟩)

section ArrowAbelian

variable [Abelian C]

/-- `arrowForget C` preserves finite limits when `C` is abelian. -/
noncomputable instance instPreservesFiniteLimitsArrowForget :
    PreservesFiniteLimits (arrowForget C) :=
  inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringLeft (Discrete (Fin 2)) (Fin 2) C).obj (Discrete.functor id)))

/-- `arrowForget C` preserves finite colimits when `C` is abelian. -/
noncomputable instance instPreservesFiniteColimitsArrowForget :
    PreservesFiniteColimits (arrowForget C) :=
  inferInstanceAs (PreservesFiniteColimits
    ((Functor.whiskeringLeft (Discrete (Fin 2)) (Fin 2) C).obj (Discrete.functor id)))

/-- Zero-morphism section `(Discrete (Fin 2) ⥤ C) ⥤ (Fin 2 ⥤ C)` sending `X` to `0`. -/
@[expose] def arrowZeroSection : (Discrete (Fin 2) ⥤ C) ⥤ (Fin 2 ⥤ C) where
  obj X := ComposableArrows.mk₁ (0 : X.obj ⟨0⟩ ⟶ X.obj ⟨1⟩)
  map φ := ComposableArrows.homMk₁ (φ.app ⟨0⟩) (φ.app ⟨1⟩) (by simp)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl rfl

variable {C} in
/-- Degree-`0` object of `(arrowZeroSection C).obj X` is `X.obj ⟨0⟩`. -/
@[simp, grind =] lemma arrowZeroSection_obj_zero (X : Discrete (Fin 2) ⥤ C) :
    ((arrowZeroSection C).obj X).obj 0 = X.obj ⟨0⟩ := rfl

variable {C} in
/-- Degree-`1` object of `(arrowZeroSection C).obj X` is `X.obj ⟨1⟩`. -/
@[simp, grind =] lemma arrowZeroSection_obj_one (X : Discrete (Fin 2) ⥤ C) :
    ((arrowZeroSection C).obj X).obj 1 = X.obj ⟨1⟩ := rfl

variable {C} in
/-- Transition arrow `0 ⟶ 1` of `(arrowZeroSection C).obj X` is `0`. -/
@[simp, grind =] lemma arrowZeroSection_obj_map (X : Discrete (Fin 2) ⥤ C) :
    ((arrowZeroSection C).obj X).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = 0 := rfl

variable {C} in
/-- Degree-`0` component of `(arrowZeroSection C).map φ` is `φ.app ⟨0⟩`. -/
@[simp, grind =] lemma arrowZeroSection_map_app_zero {X Y : Discrete (Fin 2) ⥤ C} (φ : X ⟶ Y) :
    ((arrowZeroSection C).map φ).app 0 = φ.app ⟨0⟩ := rfl

variable {C} in
/-- Degree-`1` component of `(arrowZeroSection C).map φ` is `φ.app ⟨1⟩`. -/
@[simp, grind =] lemma arrowZeroSection_map_app_one {X Y : Discrete (Fin 2) ⥤ C} (φ : X ⟶ Y) :
    ((arrowZeroSection C).map φ).app 1 = φ.app ⟨1⟩ := rfl

/-- Left adjoint `(Discrete (Fin 2) ⥤ C) ⥤ (Fin 2 ⥤ C)` sending `X` to `biprod.inl`. -/
@[expose] noncomputable def arrowLeftAdjoint : (Discrete (Fin 2) ⥤ C) ⥤ (Fin 2 ⥤ C) where
  obj X := ComposableArrows.mk₁ (biprod.inl : X.obj ⟨0⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩)
  map φ := ComposableArrows.homMk₁ (φ.app ⟨0⟩)
    (biprod.map (φ.app ⟨0⟩) (φ.app ⟨1⟩)) (by simp)
  map_id X := ComposableArrows.hom_ext₁ rfl
    (by change biprod.map (𝟙 (X.obj ⟨0⟩)) (𝟙 (X.obj ⟨1⟩)) = 𝟙 _; ext <;> simp)
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl
    (by change biprod.map _ _ = biprod.map _ _ ≫ biprod.map _ _; ext <;> simp)

variable {C} in
/-- Degree-`0` object of `(arrowLeftAdjoint C).obj X` is `X.obj ⟨0⟩`. -/
@[simp, grind =] lemma arrowLeftAdjoint_obj_zero (X : Discrete (Fin 2) ⥤ C) :
    ((arrowLeftAdjoint C).obj X).obj 0 = X.obj ⟨0⟩ := rfl

variable {C} in
/-- Degree-`1` object of `(arrowLeftAdjoint C).obj X` is `X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩`. -/
@[simp, grind =] lemma arrowLeftAdjoint_obj_one (X : Discrete (Fin 2) ⥤ C) :
    ((arrowLeftAdjoint C).obj X).obj 1 = (X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩) := rfl

variable {C} in
/-- Transition arrow `0 ⟶ 1` of `(arrowLeftAdjoint C).obj X` is `biprod.inl`. -/
@[simp, grind =] lemma arrowLeftAdjoint_obj_map (X : Discrete (Fin 2) ⥤ C) :
    ((arrowLeftAdjoint C).obj X).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = biprod.inl := rfl

variable {C} in
/-- Degree-`0` component of `(arrowLeftAdjoint C).map φ` is `φ.app ⟨0⟩`. -/
@[simp, grind =] lemma arrowLeftAdjoint_map_app_zero {X Y : Discrete (Fin 2) ⥤ C} (φ : X ⟶ Y) :
    ((arrowLeftAdjoint C).map φ).app 0 = φ.app ⟨0⟩ := rfl

variable {C} in
/-- Degree-`1` component of `(arrowLeftAdjoint C).map φ` is
`biprod.map (φ.app ⟨0⟩) (φ.app ⟨1⟩)`. -/
@[simp, grind =] lemma arrowLeftAdjoint_map_app_one {X Y : Discrete (Fin 2) ⥤ C} (φ : X ⟶ Y) :
    ((arrowLeftAdjoint C).map φ).app 1 = biprod.map (φ.app ⟨0⟩) (φ.app ⟨1⟩) := rfl

/-- Adjunction `arrowLeftAdjoint C ⊣ arrowForget C` with unit `(𝟙 X₀, biprod.inr)` and counit
`(𝟙 Y₀, biprod.desc f_Y (𝟙 Y₁))`. -/
@[expose] noncomputable def arrowAdjunction : arrowLeftAdjoint C ⊣ arrowForget C :=
  let c₁ (Y : Fin 2 ⥤ C) : Y.obj 0 ⊞ Y.obj 1 ⟶ Y.obj 1 :=
    biprod.desc (Y.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (𝟙 (Y.obj 1))
  { unit :=
      { app X := Discrete.natTrans fun ⟨i⟩ ↦
          match i with | ⟨0, _⟩ => 𝟙 (X.obj ⟨0⟩) | ⟨1, _⟩ => biprod.inr
        naturality _ _ φ := by
          ext ⟨i⟩
          fin_cases i
          · change φ.app ⟨0⟩ ≫ 𝟙 _ = 𝟙 _ ≫ φ.app ⟨0⟩
            rw [comp_id, id_comp]
          · change φ.app ⟨1⟩ ≫ biprod.inr = biprod.inr ≫ biprod.map (φ.app ⟨0⟩) (φ.app ⟨1⟩)
            rw [biprod.inr_map] }
    counit :=
      { app Y := ComposableArrows.homMk₁ (𝟙 (Y.obj 0)) (c₁ Y)
          ((biprod.inl_desc _ _).trans (id_comp _).symm)
        naturality {Y Z} ψ := by
          refine ComposableArrows.hom_ext₁
            (by change ψ.app 0 ≫ 𝟙 _ = 𝟙 _ ≫ ψ.app 0; rw [comp_id, id_comp]) ?_
          change biprod.map (ψ.app 0) (ψ.app 1) ≫ c₁ Z = c₁ Y ≫ ψ.app 1
          apply biprod.hom_ext'
          · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
            exact (ψ.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))).symm
          · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, comp_id, id_comp] }
    left_triangle_components X := ComposableArrows.hom_ext₁ (id_comp _) <| by
      let YX : Fin 2 ⥤ C := (arrowLeftAdjoint C).obj X
      let B₁ : C := X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩
      let B₂ : C := ((arrowForget C).obj YX).obj ⟨0⟩ ⊞ ((arrowForget C).obj YX).obj ⟨1⟩
      let id₀ : X.obj ⟨0⟩ ⟶ ((arrowForget C).obj YX).obj ⟨0⟩ := 𝟙 (X.obj ⟨0⟩)
      let inr₁ : X.obj ⟨1⟩ ⟶ ((arrowForget C).obj YX).obj ⟨1⟩ := (biprod.inr : X.obj ⟨1⟩ ⟶ B₁)
      let c₁YX : B₂ ⟶ B₁ := c₁ YX
      change biprod.map id₀ inr₁ ≫ c₁YX = 𝟙 B₁
      have hc₀ : (biprod.inl : ((arrowForget C).obj YX).obj ⟨0⟩ ⟶ B₂) ≫ c₁YX = biprod.inl :=
        biprod.inl_desc _ _
      have hc₁ : (biprod.inr : ((arrowForget C).obj YX).obj ⟨1⟩ ⟶ B₂) ≫ c₁YX = 𝟙 B₁ :=
        biprod.inr_desc _ _
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, hc₀, comp_id]
        exact id_comp _
      · rw [biprod.inr_map_assoc, hc₁, comp_id]
        exact comp_id _
    right_triangle_components Y := by
      ext ⟨i⟩
      fin_cases i
      · exact id_comp (𝟙 (Y.obj 0))
      · exact biprod.inr_desc _ _ }

variable {C} in
/-- Degree-`0` component of `(arrowAdjunction C).unit.app X` is `𝟙 (X.obj ⟨0⟩)`. -/
@[simp, grind =] lemma arrowAdjunction_unit_app_zero (X : Discrete (Fin 2) ⥤ C) :
    ((arrowAdjunction C).unit.app X).app ⟨0⟩ = 𝟙 (X.obj ⟨0⟩) := rfl

variable {C} in
/-- Degree-`1` component of `(arrowAdjunction C).unit.app X` is `biprod.inr`. -/
@[simp, grind =] lemma arrowAdjunction_unit_app_one (X : Discrete (Fin 2) ⥤ C) :
    ((arrowAdjunction C).unit.app X).app ⟨1⟩ =
      (biprod.inr : X.obj ⟨1⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩) := rfl

variable {C} in
/-- Degree-`0` component of `(arrowAdjunction C).counit.app Y` is `𝟙 (Y.obj 0)`. -/
@[simp, grind =] lemma arrowAdjunction_counit_app_zero (Y : Fin 2 ⥤ C) :
    ((arrowAdjunction C).counit.app Y).app 0 = 𝟙 (Y.obj 0) := rfl

variable {C} in
/-- Degree-`1` component of `(arrowAdjunction C).counit.app Y` is
`biprod.desc (Y.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (𝟙 (Y.obj 1))`. -/
@[simp, grind =] lemma arrowAdjunction_counit_app_one (Y : Fin 2 ⥤ C) :
    ((arrowAdjunction C).counit.app Y).app 1 =
      biprod.desc (Y.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (𝟙 (Y.obj 1)) := rfl

/-- Section isomorphism `arrowZeroSection C ⋙ arrowForget C ≅ 𝟭 (Discrete (Fin 2) ⥤ C)`. -/
@[expose, simps!] def arrowSectionIso :
    arrowZeroSection C ⋙ arrowForget C ≅ 𝟭 (Discrete (Fin 2) ⥤ C) :=
  NatIso.ofComponents
    (fun X ↦ Discrete.natIso fun ⟨i⟩ ↦ match i with
      | ⟨0, _⟩ => Iso.refl (X.obj ⟨0⟩)
      | ⟨1, _⟩ => Iso.refl (X.obj ⟨1⟩))
    (fun φ ↦ by
      ext ⟨i⟩
      fin_cases i
      · exact (comp_id (φ.app ⟨0⟩)).trans (id_comp (φ.app ⟨0⟩)).symm
      · exact (comp_id (φ.app ⟨1⟩)).trans (id_comp (φ.app ⟨1⟩)).symm)

/-- Morphism cleft extension `(Discrete (Fin 2) ⥤ C, Fin 2 ⥤ C)` on an abelian category `C`. -/
@[expose, simps] noncomputable def arrowCleftExtension :
    CleftExtension (Discrete (Fin 2) ⥤ C) (Fin 2 ⥤ C) :=
  ⟨arrowZeroSection C, arrowForget C, arrowLeftAdjoint C, arrowAdjunction C, arrowSectionIso C⟩

variable {C}

private lemma arrowCleftExtension_π_app_zero (X : Discrete (Fin 2) ⥤ C) :
    (((arrowCleftExtension C).π.app X).app ⟨0⟩ : X.obj ⟨0⟩ ⟶ X.obj ⟨0⟩) =
      𝟙 (X.obj ⟨0⟩) := by
  have h := NatTrans.congr_app ((arrowCleftExtension C).unit_comp_π_app X) ⟨0⟩
  dsimp only [NatTrans.comp_app, NatTrans.id_app] at h
  have hη :
      (((arrowCleftExtension C).adj.unit.app X).app ⟨0⟩ : X.obj ⟨0⟩ ⟶ X.obj ⟨0⟩) =
        𝟙 (X.obj ⟨0⟩) := rfl
  exact (id_comp _).symm.trans ((congrArg (· ≫ _) hη.symm).trans h)

private lemma arrowCleftExtension_π_app_one (X : Discrete (Fin 2) ⥤ C) :
    (((arrowCleftExtension C).π.app X).app ⟨1⟩ :
      X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ X.obj ⟨1⟩) = biprod.snd := by
  have h0 := NatTrans.congr_app ((arrowCleftExtension C).π_app_eq X) ⟨1⟩
  dsimp only [NatTrans.comp_app] at h0
  have hmc :
      biprod.map (𝟙 (X.obj ⟨0⟩)) (𝟙 (X.obj ⟨1⟩)) ≫
        biprod.desc (0 : X.obj ⟨0⟩ ⟶ X.obj ⟨1⟩) (𝟙 (X.obj ⟨1⟩)) = biprod.snd := by
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, comp_zero, biprod.inl_snd]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, comp_id, biprod.inr_snd]
  have hL : (((arrowCleftExtension C).e.map
      ((arrowCleftExtension C).l.map ((arrowCleftExtension C).iso.inv.app X))).app ⟨1⟩ :
      X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩) =
      biprod.map (𝟙 (X.obj ⟨0⟩)) (𝟙 (X.obj ⟨1⟩)) := rfl
  have hM : (((arrowCleftExtension C).e.map
      ((arrowCleftExtension C).adj.counit.app ((arrowCleftExtension C).i.obj X))).app ⟨1⟩ :
      X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ X.obj ⟨1⟩) =
      biprod.desc (0 : X.obj ⟨0⟩ ⟶ X.obj ⟨1⟩) (𝟙 (X.obj ⟨1⟩)) := rfl
  have hR : (((arrowCleftExtension C).iso.hom.app X).app ⟨1⟩ : X.obj ⟨1⟩ ⟶ X.obj ⟨1⟩) =
      𝟙 (X.obj ⟨1⟩) := rfl
  exact h0.trans ((congrArg₂ (· ≫ ·) hL (congrArg₂ (· ≫ ·) hM hR)).trans
    ((congrArg (_ ≫ ·) (comp_id _)).trans hmc))

private lemma arrowCleftExtension_rF_v_one (X : Discrete (Fin 2) ⥤ C) :
    (((arrowCleftExtension C).rF.app X).app ⟨1⟩ :
        X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ ((arrowCleftExtension C).F.obj X).obj ⟨1⟩) ≫
      (((arrowCleftExtension C).v.app X).app ⟨1⟩ :
        ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩) =
      (biprod.fst : X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ X.obj ⟨0⟩) ≫ biprod.inl := by
  let B : C := X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩
  let r₁ : B ⟶ ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ :=
    ((arrowCleftExtension C).rF.app X).app ⟨1⟩
  let v₁ : ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ⟶ B :=
    ((arrowCleftExtension C).v.app X).app ⟨1⟩
  let π₁ : B ⟶ X.obj ⟨1⟩ := ((arrowCleftExtension C).π.app X).app ⟨1⟩
  let η₁ : X.obj ⟨1⟩ ⟶ B := ((arrowCleftExtension C).adj.unit.app X).app ⟨1⟩
  have h0 := NatTrans.congr_app ((arrowCleftExtension C).rF_comp_v_add_π_comp_unit_app X) ⟨1⟩
  dsimp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at h0
  have h1 : (r₁ ≫ v₁ : B ⟶ B) + (π₁ ≫ η₁ : B ⟶ B) = 𝟙 B := h0
  rw [show (π₁ : B ⟶ X.obj ⟨1⟩) = biprod.snd from arrowCleftExtension_π_app_one X,
    show (η₁ : X.obj ⟨1⟩ ⟶ B) = biprod.inr from rfl] at h1
  have hTot : (biprod.fst ≫ biprod.inl : B ⟶ B) + (biprod.snd ≫ biprod.inr : B ⟶ B) = 𝟙 B :=
    biprod.total
  exact @add_right_cancel (B ⟶ B) _ _ (r₁ ≫ v₁) (biprod.snd ≫ biprod.inr)
    (biprod.fst ≫ biprod.inl) (h1.trans hTot.symm)

/-- For every `X`, `((arrowCleftExtension C).F.obj X).obj ⟨0⟩` is a zero object in `C`. -/
theorem isZero_arrowCleftExtension_F_obj_zero (X : Discrete (Fin 2) ⥤ C) :
    IsZero (((arrowCleftExtension C).F.obj X).obj ⟨0⟩) := by
  rw [IsZero.iff_id_eq_zero]
  let v₀ : ((arrowCleftExtension C).F.obj X).obj ⟨0⟩ ⟶ X.obj ⟨0⟩ :=
    ((arrowCleftExtension C).v.app X).app ⟨0⟩
  let r₀ : X.obj ⟨0⟩ ⟶ ((arrowCleftExtension C).F.obj X).obj ⟨0⟩ :=
    ((arrowCleftExtension C).rF.app X).app ⟨0⟩
  let π₀ : X.obj ⟨0⟩ ⟶ X.obj ⟨0⟩ := ((arrowCleftExtension C).π.app X).app ⟨0⟩
  have hvπ : v₀ ≫ π₀ = 0 :=
    NatTrans.congr_app ((arrowCleftExtension C).v_comp_π_app X) ⟨0⟩
  rw [show π₀ = 𝟙 _ from arrowCleftExtension_π_app_zero X, comp_id] at hvπ
  have hvr : v₀ ≫ r₀ = 𝟙 (((arrowCleftExtension C).F.obj X).obj ⟨0⟩) :=
    NatTrans.congr_app ((arrowCleftExtension C).v_comp_rF_app X) ⟨0⟩
  rw [← hvr, hvπ, zero_comp]

/-- Canonical isomorphism `((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ≅ X.obj ⟨0⟩`. -/
@[expose, simps] noncomputable def arrowCleftExtensionFObjOneIso (X : Discrete (Fin 2) ⥤ C) :
    ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ≅ X.obj ⟨0⟩ where
  hom := (((arrowCleftExtension C).v.app X).app ⟨1⟩ :
      ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩) ≫ biprod.fst
  inv := biprod.inl ≫ (((arrowCleftExtension C).rF.app X).app ⟨1⟩ :
      X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ ((arrowCleftExtension C).F.obj X).obj ⟨1⟩)
  hom_inv_id := by
    let v₁ : ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ :=
      ((arrowCleftExtension C).v.app X).app ⟨1⟩
    let r₁ : X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ :=
      ((arrowCleftExtension C).rF.app X).app ⟨1⟩
    let p₀ : X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ X.obj ⟨0⟩ := biprod.fst
    have hEq : p₀ ≫ biprod.inl = r₁ ≫ v₁ := (arrowCleftExtension_rF_v_one X).symm
    have hvr : v₁ ≫ r₁ = 𝟙 (((arrowCleftExtension C).F.obj X).obj ⟨1⟩) :=
      NatTrans.congr_app ((arrowCleftExtension C).v_comp_rF_app X) ⟨1⟩
    calc (v₁ ≫ p₀) ≫ (biprod.inl ≫ r₁)
      _ = v₁ ≫ (p₀ ≫ biprod.inl) ≫ r₁ := by simp only [assoc]
      _ = (v₁ ≫ r₁) ≫ (v₁ ≫ r₁) := by rw [hEq]; simp only [assoc]
      _ = 𝟙 _ := by rw [hvr, id_comp]
  inv_hom_id := by
    let v₁ : ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ :=
      ((arrowCleftExtension C).v.app X).app ⟨1⟩
    let r₁ : X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ ((arrowCleftExtension C).F.obj X).obj ⟨1⟩ :=
      ((arrowCleftExtension C).rF.app X).app ⟨1⟩
    let p₀ : X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ ⟶ X.obj ⟨0⟩ := biprod.fst
    let i₀ : X.obj ⟨0⟩ ⟶ X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩ := biprod.inl
    have hEq : r₁ ≫ v₁ = p₀ ≫ i₀ := arrowCleftExtension_rF_v_one X
    have hip : i₀ ≫ p₀ = 𝟙 (X.obj ⟨0⟩) := biprod.inl_fst
    calc (i₀ ≫ r₁) ≫ (v₁ ≫ p₀)
      _ = i₀ ≫ (r₁ ≫ v₁) ≫ p₀ := by simp only [assoc]
      _ = (i₀ ≫ p₀) ≫ (i₀ ≫ p₀) := by rw [hEq]; simp only [assoc]
      _ = 𝟙 (X.obj ⟨0⟩) := by rw [hip, id_comp]

/-- `PaperLib.CategoryTheory.Functor.iter (arrowCleftExtension C).F 2` vanishes on every object of
`Discrete (Fin 2) ⥤ C`. -/
theorem isZero_arrowCleftExtension_F_iter_two_obj (X : Discrete (Fin 2) ⥤ C) :
    IsZero ((PaperLib.CategoryTheory.Functor.iter (arrowCleftExtension C).F 2).obj X) := by
  refine Functor.isZero _ fun ⟨i⟩ ↦ ?_
  fin_cases i
  · exact isZero_arrowCleftExtension_F_obj_zero (((arrowCleftExtension C).F).obj X)
  · exact (isZero_arrowCleftExtension_F_obj_zero X).of_iso
      (arrowCleftExtensionFObjOneIso (((arrowCleftExtension C).F).obj X))

/-- `PaperLib.CategoryTheory.Functor.iter (arrowCleftExtension C).G 2` vanishes on every object of
`Fin 2 ⥤ C`. -/
theorem isZero_arrowCleftExtension_G_iter_two_obj (Y : Fin 2 ⥤ C) :
    IsZero ((PaperLib.CategoryTheory.Functor.iter (arrowCleftExtension C).G 2).obj Y) :=
  ((arrowCleftExtension C).isZero_F_iter_iff_isZero_G_iter 2).mp
    isZero_arrowCleftExtension_F_iter_two_obj Y

variable (C) in
/-- `(arrowCleftExtension C).F` is nilpotent (`n = 2`). -/
theorem isNilpotent_arrowCleftExtension_F : (arrowCleftExtension C).F.IsNilpotent :=
  ⟨2, by decide, isZero_arrowCleftExtension_F_iter_two_obj⟩

variable (C) in
/-- `(arrowCleftExtension C).G` is nilpotent (`n = 2`). -/
theorem isNilpotent_arrowCleftExtension_G : (arrowCleftExtension C).G.IsNilpotent :=
  ((arrowCleftExtension C).isNilpotent_F_iff_isNilpotent_G).mp (isNilpotent_arrowCleftExtension_F C)

/-- Object pair `(M, 0) : Discrete (Fin 2) ⥤ C` concentrating `M : C` in degree `0`. -/
@[expose] noncomputable def pairFirst (M : C) : Discrete (Fin 2) ⥤ C :=
  Discrete.functor fun i ↦ match i with | ⟨0, _⟩ => M | ⟨1, _⟩ => 0

/-- Degree-`0` object of `pairFirst M` is `M`. -/
@[simp, grind =] lemma pairFirst_obj_zero (M : C) : (pairFirst M).obj ⟨0⟩ = M := rfl

/-- Degree-`1` object of `pairFirst M` is `0`. -/
@[simp, grind =] lemma pairFirst_obj_one (M : C) : (pairFirst M).obj ⟨1⟩ = 0 := rfl

/-- Whenever `M : C` is nonzero, `(arrowCleftExtension C).F.obj (pairFirst M)` is nonzero. -/
theorem not_isZero_arrowCleftExtension_F_obj_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ IsZero ((arrowCleftExtension C).F.obj (pairFirst M)) := fun hZ ↦
  hM ((((evaluation (Discrete (Fin 2)) C).obj ⟨1⟩).map_isZero hZ).of_iso
    (arrowCleftExtensionFObjOneIso (pairFirst M)).symm)

/-- Whenever `M : C` is nonzero,
`(arrowCleftExtension C).G.obj ((arrowCleftExtension C).i.obj (pairFirst M))` is nonzero. -/
theorem not_isZero_arrowCleftExtension_G_obj_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ IsZero ((arrowCleftExtension C).G.obj ((arrowCleftExtension C).i.obj (pairFirst M))) :=
  fun hZ ↦ not_isZero_arrowCleftExtension_F_obj_of_not_isZero hM
    ((arrowCleftExtension C).e.map_isZero hZ)

/-- Whenever `C` has a nonzero object `M`, `(arrowCleftExtension C).e` is not full. -/
theorem not_full_arrowCleftExtension_e_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ (arrowCleftExtension C).e.Full := by
  intro hFull
  let Y : Fin 2 ⥤ C := ComposableArrows.mk₁ (𝟙 M)
  let φ : ((arrowCleftExtension C).e.obj Y) ⟶ ((arrowCleftExtension C).e.obj Y) :=
    Discrete.natTrans fun ⟨i⟩ ↦ match i with | ⟨0, _⟩ => 𝟙 M | ⟨1, _⟩ => 0
  obtain ⟨ψ, hψ⟩ := hFull.map_surjective φ
  let ψ0 : M ⟶ M := ψ.app 0
  let ψ1 : M ⟶ M := ψ.app 1
  have hψ0 : ψ0 = 𝟙 M := NatTrans.congr_app hψ ⟨0⟩
  have hψ1 : ψ1 = 0 := NatTrans.congr_app hψ ⟨1⟩
  have hComm : (𝟙 M : M ⟶ M) ≫ ψ1 = ψ0 ≫ 𝟙 M :=
    ψ.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  rw [hψ0, hψ1, comp_zero, id_comp] at hComm
  exact hM ((IsZero.iff_id_eq_zero M).mpr hComm.symm)

/-- Whenever `C` has a nonzero object `M`, `(arrowCleftExtension C).e` is not an equivalence. -/
theorem not_isEquivalence_arrowCleftExtension_e_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ (arrowCleftExtension C).e.IsEquivalence := fun hEq ↦
  not_full_arrowCleftExtension_e_of_not_isZero hM hEq.full

end ArrowAbelian

private lemma not_isZero_moduleCat_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h ↦
  not_subsingleton ℤ (ModuleCat.isZero_of_iff_subsingleton.mp h)

/-- On `ModuleCat.{0} ℤ`, `(arrowCleftExtension _).F` is nonzero on `(ℤ, 0)`. -/
theorem not_isZero_arrowCleftExtension_F_moduleCat_int :
    ¬ IsZero ((arrowCleftExtension (ModuleCat.{0} ℤ)).F.obj
      (pairFirst (ModuleCat.of ℤ ℤ))) :=
  not_isZero_arrowCleftExtension_F_obj_of_not_isZero not_isZero_moduleCat_int

/-- On `ModuleCat.{0} ℤ`, `(arrowCleftExtension _).G` is nonzero on `i(ℤ, 0)`. -/
theorem not_isZero_arrowCleftExtension_G_moduleCat_int :
    ¬ IsZero ((arrowCleftExtension (ModuleCat.{0} ℤ)).G.obj
      ((arrowCleftExtension (ModuleCat.{0} ℤ)).i.obj (pairFirst (ModuleCat.of ℤ ℤ)))) :=
  not_isZero_arrowCleftExtension_G_obj_of_not_isZero not_isZero_moduleCat_int

/-- Concrete witness on `ModuleCat.{0} ℤ`: `(arrowCleftExtension _).e` is not full. -/
theorem not_full_arrowCleftExtension_e_moduleCat_int :
    ¬ (arrowCleftExtension (ModuleCat.{0} ℤ)).e.Full :=
  not_full_arrowCleftExtension_e_of_not_isZero not_isZero_moduleCat_int

/-- Concrete witness on `ModuleCat.{0} ℤ`: `(arrowCleftExtension _).e` is not an equivalence. -/
theorem not_isEquivalence_arrowCleftExtension_e_moduleCat_int :
    ¬ (arrowCleftExtension (ModuleCat.{0} ℤ)).e.IsEquivalence :=
  not_isEquivalence_arrowCleftExtension_e_of_not_isZero not_isZero_moduleCat_int

end ArrowCleftExtension

/-! ### Non-faithful exact first-projection retraction -/

section NonFaithfulFirstProjection

universe v u
variable (C : Type u) [Category.{v} C]

/-- First-projection functor `(Discrete (Fin 2) ⥤ C) ⥤ C` sending `Y ↦ Y.obj ⟨0⟩`. -/
@[expose] def pairFstProj : (Discrete (Fin 2) ⥤ C) ⥤ C :=
  (evaluation (Discrete (Fin 2)) C).obj ⟨0⟩

/-- Definitional formula for `pairFstProj C`. -/
lemma pairFstProj_def : pairFstProj C = (evaluation (Discrete (Fin 2)) C).obj ⟨0⟩ := rfl

variable {C} in
/-- Applying `pairFstProj C` to `Y` yields `Y.obj ⟨0⟩`. -/
@[simp, grind =] lemma pairFstProj_obj (Y : Discrete (Fin 2) ⥤ C) :
    (pairFstProj C).obj Y = Y.obj ⟨0⟩ := rfl

variable {C} in
/-- Applying `pairFstProj C` to a morphism `φ` yields `φ.app ⟨0⟩`. -/
@[simp, grind =] lemma pairFstProj_map {Y Z : Discrete (Fin 2) ⥤ C} (φ : Y ⟶ Z) :
    (pairFstProj C).map φ = φ.app ⟨0⟩ := rfl

section AbelianFirstProj

variable [Abelian C]

/-- `pairFstProj C` is additive. -/
instance instAdditivePairFstProj : (pairFstProj C).Additive :=
  inferInstanceAs ((evaluation (Discrete (Fin 2)) C).obj ⟨0⟩).Additive

/-- `pairFstProj C` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsPairFstProj :
    PreservesFiniteLimits (pairFstProj C) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (Discrete (Fin 2)) C).obj ⟨0⟩))

/-- `pairFstProj C` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsPairFstProj :
    PreservesFiniteColimits (pairFstProj C) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (Discrete (Fin 2)) C).obj ⟨0⟩))

/-- `pairFstProj C` is exact (preserves homology). -/
theorem preservesHomology_pairFstProj : (pairFstProj C).PreservesHomology :=
  ((Functor.exact_tfae (pairFstProj C)).out 4 3).mp
    (And.intro (instPreservesFiniteLimitsPairFstProj C) (instPreservesFiniteColimitsPairFstProj C))

/-- Zero-extension `pairZeroExt C : C ⥤ (Discrete (Fin 2) ⥤ C)` sending `X ↦ (X, 0)`. -/
@[expose] noncomputable def pairZeroExt : C ⥤ (Discrete (Fin 2) ⥤ C) where
  obj X := pairFirst X
  map f := Discrete.natTrans fun ⟨i⟩ ↦ match i with | ⟨0, _⟩ => f | ⟨1, _⟩ => 0
  map_id _ := by
    ext ⟨i⟩
    fin_cases i
    · rfl
    · exact (isZero_zero C).eq_of_src 0 (𝟙 (0 : C))
  map_comp _ _ := by
    ext ⟨i⟩
    fin_cases i
    · rfl
    · exact (zero_comp (C := C)).symm

variable {C} in
/-- Degree-`0` object of `(pairZeroExt C).obj X` is `X`. -/
@[simp, grind =] lemma pairZeroExt_obj_zero (X : C) : ((pairZeroExt C).obj X).obj ⟨0⟩ = X := rfl

variable {C} in
/-- Degree-`1` object of `(pairZeroExt C).obj X` is `0`. -/
@[simp, grind =] lemma pairZeroExt_obj_one (X : C) : ((pairZeroExt C).obj X).obj ⟨1⟩ = 0 := rfl

variable {C} in
/-- Degree-`0` component of `(pairZeroExt C).map f` is `f`. -/
@[simp, grind =] lemma pairZeroExt_map_app_zero {X Y : C} (f : X ⟶ Y) :
    ((pairZeroExt C).map f).app ⟨0⟩ = f := rfl

variable {C} in
/-- Degree-`1` component of `(pairZeroExt C).map f` is `0`. -/
@[simp, grind =] lemma pairZeroExt_map_app_one {X Y : C} (f : X ⟶ Y) :
    ((pairZeroExt C).map f).app ⟨1⟩ = (0 : (0 : C) ⟶ 0) := rfl

/-- Section isomorphism `pairZeroExt C ⋙ pairFstProj C ≅ 𝟭 C`. -/
@[expose, simps!] noncomputable def pairZeroExtCompFstProjIso :
    pairZeroExt C ⋙ pairFstProj C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (fun f ↦ (comp_id f).trans (id_comp f).symm)

/-- Adjunction `pairZeroExt C ⊣ pairFstProj C` with counit `(𝟙 Y₀, 0)`. -/
@[expose] noncomputable def pairZeroExtAdj : pairZeroExt C ⊣ pairFstProj C where
  unit := { app X := 𝟙 X, naturality _ _ f := (comp_id f).trans (id_comp f).symm }
  counit :=
    { app Y := Discrete.natTrans fun ⟨i⟩ ↦
        match i with | ⟨0, _⟩ => 𝟙 (Y.obj ⟨0⟩) | ⟨1, _⟩ => 0
      naturality _ _ φ := by
        ext ⟨i⟩
        fin_cases i
        · exact (comp_id (φ.app ⟨0⟩)).trans (id_comp (φ.app ⟨0⟩)).symm
        · change (0 : (0 : C) ⟶ 0) ≫ 0 = 0 ≫ φ.app ⟨1⟩
          rw [zero_comp, zero_comp] }
  left_triangle_components X := by
    ext ⟨i⟩
    fin_cases i
    · exact id_comp (𝟙 X)
    · exact (isZero_zero C).eq_of_src _ _
  right_triangle_components Y := id_comp (𝟙 (Y.obj ⟨0⟩))

variable {C} in
/-- The unit component `(pairZeroExtAdj C).unit.app X` is `𝟙 X`. -/
@[simp, grind =] lemma pairZeroExtAdj_unit_app (X : C) :
    (pairZeroExtAdj C).unit.app X = 𝟙 X := rfl

variable {C} in
/-- Degree-`0` component of `(pairZeroExtAdj C).counit.app Y` is `𝟙 (Y.obj ⟨0⟩)`. -/
@[simp, grind =] lemma pairZeroExtAdj_counit_app_zero (Y : Discrete (Fin 2) ⥤ C) :
    ((pairZeroExtAdj C).counit.app Y).app ⟨0⟩ = 𝟙 (Y.obj ⟨0⟩) := rfl

variable {C} in
/-- Degree-`1` component of `(pairZeroExtAdj C).counit.app Y` is `0`. -/
@[simp, grind =] lemma pairZeroExtAdj_counit_app_one (Y : Discrete (Fin 2) ⥤ C) :
    ((pairZeroExtAdj C).counit.app Y).app ⟨1⟩ = (0 : (0 : C) ⟶ Y.obj ⟨1⟩) := rfl

variable {C}

/-- Object pair `(0, M) : Discrete (Fin 2) ⥤ C` concentrating `M : C` in degree `1`. -/
@[expose] noncomputable def pairSecond (M : C) : Discrete (Fin 2) ⥤ C :=
  Discrete.functor fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => M

/-- Degree-`0` object of `pairSecond M` is `0`. -/
@[simp, grind =] lemma pairSecond_obj_zero (M : C) : (pairSecond M).obj ⟨0⟩ = 0 := rfl

/-- Degree-`1` object of `pairSecond M` is `M`. -/
@[simp, grind =] lemma pairSecond_obj_one (M : C) : (pairSecond M).obj ⟨1⟩ = M := rfl

/-- Whenever `C` has a nonzero object `M`, `pairFstProj C` is not faithful. -/
theorem not_faithful_pairFstProj_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ (pairFstProj C).Faithful := by
  intro hFaith
  have hMap : (pairFstProj C).map (𝟙 (pairSecond M)) =
      (pairFstProj C).map (0 : pairSecond M ⟶ pairSecond M) := (isZero_zero C).eq_of_src _ _
  exact hM ((IsZero.iff_id_eq_zero M).mpr (NatTrans.congr_app (hFaith.map_injective hMap) ⟨1⟩))

/-- Whenever `M : C` is nonzero, `(pairZeroExtAdj C).counit.app (pairSecond M)` is not epi. -/
theorem not_epi_pairZeroExtAdj_counit_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ Epi ((pairZeroExtAdj C).counit.app (pairSecond M)) := by
  intro hEpi
  have hZero : (pairZeroExtAdj C).counit.app (pairSecond M) = 0 := by
    ext ⟨i⟩
    fin_cases i
    · exact (isZero_zero C).eq_of_src _ _
    · have h0 : (0 : (pairFstProj C ⋙ pairZeroExt C).obj (pairSecond M) ⟶ pairSecond M).app
          (Discrete.mk 1) = (0 : (0 : C) ⟶ M) := NatTrans.app_zero (Discrete.mk (1 : Fin 2))
      exact (pairZeroExtAdj_counit_app_one (pairSecond M)).trans h0.symm
  have hId : 𝟙 (pairSecond M) = 0 :=
    hEpi.left_cancellation _ _ (by rw [hZero, zero_comp, zero_comp])
  exact hM ((IsZero.iff_id_eq_zero M).mpr (NatTrans.congr_app hId ⟨1⟩))

/-- Whenever `C` has a nonzero object `M`, no cleft extension has retraction `pairFstProj C`. -/
theorem not_exists_cleftExtension_pairFstProj_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ ∃ E : CleftExtension C (Discrete (Fin 2) ⥤ C), E.e = pairFstProj C := by
  rintro ⟨E, hEe⟩
  exact not_faithful_pairFstProj_of_not_isZero hM (hEe ▸ E.faithful_e)

end AbelianFirstProj

/-- Concrete witness on `ModuleCat.{0} ℤ`: `pairFstProj (ModuleCat.{0} ℤ)` is not faithful. -/
theorem not_faithful_pairFstProj_moduleCat_int : ¬ (pairFstProj (ModuleCat.{0} ℤ)).Faithful :=
  not_faithful_pairFstProj_of_not_isZero not_isZero_moduleCat_int

/-- Concrete witness on `ModuleCat.{0} ℤ`: counit at `pairSecond ℤ` is not an epimorphism. -/
theorem not_epi_pairZeroExtAdj_counit_moduleCat_int :
    ¬ Epi ((pairZeroExtAdj (ModuleCat.{0} ℤ)).counit.app (pairSecond (ModuleCat.of ℤ ℤ))) :=
  not_epi_pairZeroExtAdj_counit_of_not_isZero not_isZero_moduleCat_int

/-- Concrete witness on `ModuleCat.{0} ℤ`: no cleft extension has retraction `pairFstProj`. -/
theorem not_exists_cleftExtension_pairFstProj_moduleCat_int :
    ¬ ∃ E : CleftExtension (ModuleCat.{0} ℤ) (Discrete (Fin 2) ⥤ ModuleCat.{0} ℤ),
        E.e = pairFstProj (ModuleCat.{0} ℤ) :=
  not_exists_cleftExtension_pairFstProj_of_not_isZero not_isZero_moduleCat_int

end NonFaithfulFirstProjection

end PaperLib.CategoryTheory.Abelian
