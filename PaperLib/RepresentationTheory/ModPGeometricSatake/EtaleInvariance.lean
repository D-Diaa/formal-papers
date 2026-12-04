/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleDomain
import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleFerrand
import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleGlue
import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleLimit
import PaperLib.RepresentationTheory.ModPGeometricSatake.EtalePatchShrink
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Grothendieck Topological Invariance of the Small Étale Site

This module completes the pure-proof under standard Lean axioms of
`AlgebraicGeometry.Scheme.Hom.essSurj_smallEtaleBaseChange_of_isUniversalHomeomorphism`:
1. Reduced Noetherian non-domain splitting (`essSurj_smallEtaleBaseChange_Spec_of_nondomain`).
2. Noetherian induction (`essSurj_smallEtaleBaseChange_Spec_of_noetherian_finite`) and full global
   assembly (`essSurj_smallEtaleBaseChange_of_isUniversalHomeomorphism_proof`).
-/

open CategoryTheory Limits MorphismProperty Opposite TensorProduct
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### 1. Reduced Noetherian Non-Domain Splitting -/

section BaseChangeSquareHelpers

private lemma pullback_congrHom_hom_fst {A B C : Scheme.{u}} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ C}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.fst f₂ g₂ = pullback.fst f₁ g₁ := by
  subst hf; subst hg; simp

private lemma pullback_congrHom_hom_snd {A B C : Scheme.{u}} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ C}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.snd f₂ g₂ = pullback.snd f₁ g₁ := by
  subst hf; subst hg; simp

private noncomputable def baseChangeEtaleMkLeftIso {X Y C : Scheme.{u}} {f : X ⟶ Y}
    {V : Y.Etale} {pC : C ⟶ X} [Etale pC] (eV : f.smallEtaleBaseChange.obj V ≅ Etale.mk pC) :
    pullback V.hom f ≅ C :=
  Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V).symm ≪≫
    Comma.leftIso ((Etale.forget _).mapIso eV)

private lemma baseChangeEtaleMkLeftIso_hom_w {X Y C : Scheme.{u}} {f : X ⟶ Y}
    {V : Y.Etale} {pC : C ⟶ X} [Etale pC] (eV : f.smallEtaleBaseChange.obj V ≅ Etale.mk pC) :
    (baseChangeEtaleMkLeftIso eV).hom ≫ pC = pullback.snd V.hom f := by
  have h1 : (Comma.leftIso ((Etale.forget _).mapIso eV)).hom ≫ pC =
      ((Etale.forget _).obj (f.smallEtaleBaseChange.obj V)).hom :=
    Over.w ((Etale.forget _).mapIso eV).hom
  have h2 : (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V).symm).hom ≫
      ((Etale.forget _).obj (f.smallEtaleBaseChange.obj V)).hom = pullback.snd V.hom f :=
    Over.w (f.smallEtaleBaseChangeCompForgetIso.app V).symm.hom
  exact (Category.assoc _ _ _).trans
    ((congrArg ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V).symm).hom ≫ ·)
      h1).trans h2)

private lemma isPullback_doubleBaseChangeRight {X₀ X₁ Y₁ C₁ C₀ : Scheme.{u}}
    {j : X₀ ⟶ X₁} {f₁ : X₁ ⟶ Y₁} (V : Y₁.Etale)
    {pC₁ : C₁ ⟶ X₁} [Etale pC₁] {pC₀ : C₀ ⟶ X₀}
    {c : C₀ ⟶ C₁} (hpb_C : IsPullback c pC₀ pC₁ j)
    (eV : f₁.smallEtaleBaseChange.obj V ≅ Etale.mk pC₁) :
    IsPullback ((c ≫ (baseChangeEtaleMkLeftIso eV).inv) ≫ pullback.fst V.hom f₁) pC₀
      V.hom (j ≫ f₁) := by
  have heV_inv : (baseChangeEtaleMkLeftIso eV).inv ≫ pullback.snd V.hom f₁ = pC₁ := by
    have h1 := congrArg ((baseChangeEtaleMkLeftIso eV).inv ≫ ·)
      (baseChangeEtaleMkLeftIso_hom_w eV).symm
    have h2 : (baseChangeEtaleMkLeftIso eV).inv ≫ ((baseChangeEtaleMkLeftIso eV).hom ≫ pC₁) = pC₁ :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pC₁) (baseChangeEtaleMkLeftIso eV).inv_hom_id)).trans (Category.id_comp pC₁)
    exact h1.trans h2
  have hpb_C' : IsPullback (c ≫ (baseChangeEtaleMkLeftIso eV).inv) pC₀ (pullback.snd V.hom f₁) j :=
    IsPullback.of_iso hpb_C (Iso.refl _) (baseChangeEtaleMkLeftIso eV).symm (Iso.refl _)
      (Iso.refl _) (by simp) (by simp)
      (by exact (Category.comp_id pC₁).trans heV_inv.symm) (by simp)
  exact hpb_C'.paste_horiz (IsPullback.of_hasPullback V.hom f₁)

private noncomputable def doubleBaseChangeSquareLeftIso {X₀ Y₀ X₁ Y₁ C₁ C₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Y₀} {i : Y₀ ⟶ Y₁} {j : X₀ ⟶ X₁} {f₁ : X₁ ⟶ Y₁}
    (hsq : f₀ ≫ i = j ≫ f₁) (V : Y₁.Etale)
    {pC₁ : C₁ ⟶ X₁} [Etale pC₁] {pC₀ : C₀ ⟶ X₀}
    {c : C₀ ⟶ C₁} (hpb_C : IsPullback c pC₀ pC₁ j)
    (eV : f₁.smallEtaleBaseChange.obj V ≅ Etale.mk pC₁) :
    pullback (pullback.snd V.hom i) f₀ ≅ C₀ :=
  let pbL : IsPullback (pullback.fst (pullback.snd V.hom i) f₀ ≫ pullback.fst V.hom i)
      (pullback.snd (pullback.snd V.hom i) f₀) V.hom (f₀ ≫ i) :=
    (IsPullback.of_hasPullback (pullback.snd V.hom i) f₀).paste_horiz
      (IsPullback.of_hasPullback V.hom i)
  let pbR := isPullback_doubleBaseChangeRight V hpb_C eV
  (pbL.isoPullback ≪≫ pullback.congrHom rfl hsq) ≪≫ pbR.isoPullback.symm

private lemma doubleBaseChangeSquareLeftIso_hom_fst {X₀ Y₀ X₁ Y₁ C₁ C₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Y₀} {i : Y₀ ⟶ Y₁} {j : X₀ ⟶ X₁} {f₁ : X₁ ⟶ Y₁}
    (hsq : f₀ ≫ i = j ≫ f₁) (V : Y₁.Etale)
    {pC₁ : C₁ ⟶ X₁} [Etale pC₁] {pC₀ : C₀ ⟶ X₀}
    {c : C₀ ⟶ C₁} (hpb_C : IsPullback c pC₀ pC₁ j)
    (eV : f₁.smallEtaleBaseChange.obj V ≅ Etale.mk pC₁) :
    (doubleBaseChangeSquareLeftIso hsq V hpb_C eV).hom ≫
        (c ≫ (baseChangeEtaleMkLeftIso eV).inv) ≫ pullback.fst V.hom f₁ =
      pullback.fst (pullback.snd V.hom i) f₀ ≫ pullback.fst V.hom i := by
  let pbL : IsPullback (pullback.fst (pullback.snd V.hom i) f₀ ≫ pullback.fst V.hom i)
      (pullback.snd (pullback.snd V.hom i) f₀) V.hom (f₀ ≫ i) :=
    (IsPullback.of_hasPullback (pullback.snd V.hom i) f₀).paste_horiz
      (IsPullback.of_hasPullback V.hom i)
  let pbR := isPullback_doubleBaseChangeRight V hpb_C eV
  have h1 : (doubleBaseChangeSquareLeftIso hsq V hpb_C eV).hom ≫
        ((c ≫ (baseChangeEtaleMkLeftIso eV).inv) ≫ pullback.fst V.hom f₁) =
      (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫
        (pbR.isoPullback.inv ≫ ((c ≫ (baseChangeEtaleMkLeftIso eV).inv) ≫ pullback.fst V.hom f₁)) :=
    Category.assoc _ _ _
  have h2 : (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫
        (pbR.isoPullback.inv ≫ ((c ≫ (baseChangeEtaleMkLeftIso eV).inv) ≫ pullback.fst V.hom f₁)) =
      (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫ pullback.fst V.hom (j ≫ f₁) :=
    congrArg (_ ≫ ·) pbR.isoPullback_inv_fst
  have h3 : (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫ pullback.fst V.hom (j ≫ f₁) =
      pbL.isoPullback.hom ≫ ((pullback.congrHom rfl hsq).hom ≫ pullback.fst V.hom (j ≫ f₁)) :=
    Category.assoc _ _ _
  have h4 : pbL.isoPullback.hom ≫ ((pullback.congrHom rfl hsq).hom ≫ pullback.fst V.hom (j ≫ f₁)) =
      pbL.isoPullback.hom ≫ pullback.fst V.hom (f₀ ≫ i) :=
    congrArg (pbL.isoPullback.hom ≫ ·) (pullback_congrHom_hom_fst rfl hsq)
  exact h1.trans (h2.trans (h3.trans (h4.trans pbL.isoPullback_hom_fst)))

private lemma doubleBaseChangeSquareLeftIso_hom_snd {X₀ Y₀ X₁ Y₁ C₁ C₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Y₀} {i : Y₀ ⟶ Y₁} {j : X₀ ⟶ X₁} {f₁ : X₁ ⟶ Y₁}
    (hsq : f₀ ≫ i = j ≫ f₁) (V : Y₁.Etale)
    {pC₁ : C₁ ⟶ X₁} [Etale pC₁] {pC₀ : C₀ ⟶ X₀}
    {c : C₀ ⟶ C₁} (hpb_C : IsPullback c pC₀ pC₁ j)
    (eV : f₁.smallEtaleBaseChange.obj V ≅ Etale.mk pC₁) :
    (doubleBaseChangeSquareLeftIso hsq V hpb_C eV).hom ≫ pC₀ =
      pullback.snd (pullback.snd V.hom i) f₀ := by
  let pbL : IsPullback (pullback.fst (pullback.snd V.hom i) f₀ ≫ pullback.fst V.hom i)
      (pullback.snd (pullback.snd V.hom i) f₀) V.hom (f₀ ≫ i) :=
    (IsPullback.of_hasPullback (pullback.snd V.hom i) f₀).paste_horiz
      (IsPullback.of_hasPullback V.hom i)
  let pbR := isPullback_doubleBaseChangeRight V hpb_C eV
  have h1 : (doubleBaseChangeSquareLeftIso hsq V hpb_C eV).hom ≫ pC₀ =
      (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫ (pbR.isoPullback.inv ≫ pC₀) :=
    Category.assoc _ _ _
  have h2 : (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫ (pbR.isoPullback.inv ≫ pC₀) =
      (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫ pullback.snd V.hom (j ≫ f₁) :=
    congrArg (_ ≫ ·) pbR.isoPullback_inv_snd
  have h3 : (pbL.isoPullback.hom ≫ (pullback.congrHom rfl hsq).hom) ≫ pullback.snd V.hom (j ≫ f₁) =
      pbL.isoPullback.hom ≫ ((pullback.congrHom rfl hsq).hom ≫ pullback.snd V.hom (j ≫ f₁)) :=
    Category.assoc _ _ _
  have h4 : pbL.isoPullback.hom ≫ ((pullback.congrHom rfl hsq).hom ≫ pullback.snd V.hom (j ≫ f₁)) =
      pbL.isoPullback.hom ≫ pullback.snd V.hom (f₀ ≫ i) :=
    congrArg (pbL.isoPullback.hom ≫ ·) (pullback_congrHom_hom_snd rfl hsq)
  exact h1.trans (h2.trans (h3.trans (h4.trans pbL.isoPullback_hom_snd)))

private noncomputable def doubleBaseChangeSquareIso {X₀ Y₀ X₁ Y₁ C₁ C₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Y₀} {i : Y₀ ⟶ Y₁} {j : X₀ ⟶ X₁} {f₁ : X₁ ⟶ Y₁}
    (hsq : f₀ ≫ i = j ≫ f₁) (V : Y₁.Etale)
    {pC₁ : C₁ ⟶ X₁} [Etale pC₁] {pC₀ : C₀ ⟶ X₀} [Etale pC₀]
    {c : C₀ ⟶ C₁} (hpb_C : IsPullback c pC₀ pC₁ j)
    (eV : f₁.smallEtaleBaseChange.obj V ≅ Etale.mk pC₁) :
    f₀.smallEtaleBaseChange.obj (i.smallEtaleBaseChange.obj V) ≅ Etale.mk pC₀ :=
  (Etale.forgetFullyFaithful _).preimageIso <|
    (f₀.smallEtaleBaseChangeCompForgetIso.app (i.smallEtaleBaseChange.obj V)) ≪≫
      (Over.pullback f₀).mapIso (i.smallEtaleBaseChangeCompForgetIso.app V) ≪≫
      CategoryTheory.Over.isoMk
        (f := (Over.pullback f₀).obj ((Etale.forget Y₁ ⋙ Over.pullback i).obj V))
        (g := CategoryTheory.Over.mk pC₀)
        (doubleBaseChangeSquareLeftIso hsq V hpb_C eV)
        (doubleBaseChangeSquareLeftIso_hom_snd hsq V hpb_C eV)

private lemma doubleBaseChangeAlphaLeftIso_comp_γ₂L
    {X₀ Y₀ Y₁ Y₂ C₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Y₀} {i₁₀ : Y₀ ⟶ Y₁} {i₂₀ : Y₀ ⟶ Y₂}
    (V₁ : Y₁.Etale) (V₂ : Y₂.Etale) {pC₀ : C₀ ⟶ X₀} [Etale pC₀]
    (γ₁L : pullback (pullback.snd V₁.hom i₁₀) f₀ ≅ C₀)
    (hγ₁L : γ₁L.hom ≫ pC₀ = pullback.snd (pullback.snd V₁.hom i₁₀) f₀)
    (γ₂L : pullback (pullback.snd V₂.hom i₂₀) f₀ ≅ C₀)
    (hγ₂L : γ₂L.hom ≫ pC₀ = pullback.snd (pullback.snd V₂.hom i₂₀) f₀)
    (γ₁ : f₀.smallEtaleBaseChange.obj (i₁₀.smallEtaleBaseChange.obj V₁) ≅ Etale.mk pC₀)
    (hγ₁ : (Etale.forget _).mapIso γ₁ =
      (f₀.smallEtaleBaseChangeCompForgetIso.app (i₁₀.smallEtaleBaseChange.obj V₁)) ≪≫
        (Over.pullback f₀).mapIso (i₁₀.smallEtaleBaseChangeCompForgetIso.app V₁) ≪≫
        CategoryTheory.Over.isoMk
          (f := (Over.pullback f₀).obj ((Etale.forget Y₁ ⋙ Over.pullback i₁₀).obj V₁))
          (g := CategoryTheory.Over.mk pC₀) γ₁L hγ₁L)
    (γ₂ : f₀.smallEtaleBaseChange.obj (i₂₀.smallEtaleBaseChange.obj V₂) ≅ Etale.mk pC₀)
    (hγ₂ : (Etale.forget _).mapIso γ₂ =
      (f₀.smallEtaleBaseChangeCompForgetIso.app (i₂₀.smallEtaleBaseChange.obj V₂)) ≪≫
        (Over.pullback f₀).mapIso (i₂₀.smallEtaleBaseChangeCompForgetIso.app V₂) ≪≫
        CategoryTheory.Over.isoMk
          (f := (Over.pullback f₀).obj ((Etale.forget Y₂ ⋙ Over.pullback i₂₀).obj V₂))
          (g := CategoryTheory.Over.mk pC₀) γ₂L hγ₂L)
    (α : i₁₀.smallEtaleBaseChange.obj V₁ ≅ i₂₀.smallEtaleBaseChange.obj V₂)
    (hα : f₀.smallEtaleBaseChange.mapIso α = γ₁ ≪≫ γ₂.symm) :
    let αOver : Over.mk (pullback.snd V₁.hom i₁₀) ≅ Over.mk (pullback.snd V₂.hom i₂₀) :=
      (i₁₀.smallEtaleBaseChangeCompForgetIso.app V₁).symm ≪≫
        (Etale.forget _).mapIso α ≪≫ (i₂₀.smallEtaleBaseChangeCompForgetIso.app V₂)
    ((Over.pullback f₀).map αOver.hom).left ≫ γ₂L.hom = γ₁L.hom := by
  intro αOver
  let oγ₁ : (Over.pullback f₀).obj ((Etale.forget Y₁ ⋙ Over.pullback i₁₀).obj V₁) ≅
      CategoryTheory.Over.mk pC₀ :=
    CategoryTheory.Over.isoMk
      (f := (Over.pullback f₀).obj ((Etale.forget Y₁ ⋙ Over.pullback i₁₀).obj V₁))
      (g := CategoryTheory.Over.mk pC₀) γ₁L hγ₁L
  let oγ₂ : (Over.pullback f₀).obj ((Etale.forget Y₂ ⋙ Over.pullback i₂₀).obj V₂) ≅
      CategoryTheory.Over.mk pC₀ :=
    CategoryTheory.Over.isoMk
      (f := (Over.pullback f₀).obj ((Etale.forget Y₂ ⋙ Over.pullback i₂₀).obj V₂))
      (g := CategoryTheory.Over.mk pC₀) γ₂L hγ₂L
  have h1 : (Etale.forget _).map (f₀.smallEtaleBaseChange.map α.hom) ≫
      (Etale.forget _).map γ₂.hom = (Etale.forget _).map γ₁.hom := by
    have hα_hom : f₀.smallEtaleBaseChange.map α.hom ≫ γ₂.hom = γ₁.hom := by
      have hm : f₀.smallEtaleBaseChange.map α.hom = γ₁.hom ≫ γ₂.inv := congrArg Iso.hom hα
      rw [hm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Functor.map_comp, hα_hom]
  have hf1 : (Etale.forget _).map γ₁.hom =
      ((f₀.smallEtaleBaseChangeCompForgetIso.app (i₁₀.smallEtaleBaseChange.obj V₁)).hom ≫
        (Over.pullback f₀).map (i₁₀.smallEtaleBaseChangeCompForgetIso.app V₁).hom) ≫
        oγ₁.hom := congrArg Iso.hom hγ₁
  have hf2 : (Etale.forget _).map γ₂.hom =
      ((f₀.smallEtaleBaseChangeCompForgetIso.app (i₂₀.smallEtaleBaseChange.obj V₂)).hom ≫
        (Over.pullback f₀).map (i₂₀.smallEtaleBaseChangeCompForgetIso.app V₂).hom) ≫
        oγ₂.hom := congrArg Iso.hom hγ₂
  have hnat : (Etale.forget _).map (f₀.smallEtaleBaseChange.map α.hom) ≫
        (f₀.smallEtaleBaseChangeCompForgetIso.app (i₂₀.smallEtaleBaseChange.obj V₂)).hom =
      (f₀.smallEtaleBaseChangeCompForgetIso.app (i₁₀.smallEtaleBaseChange.obj V₁)).hom ≫
        (Over.pullback f₀).map ((Etale.forget _).map α.hom) :=
    f₀.smallEtaleBaseChangeCompForgetIso.hom.naturality α.hom
  have h2 : (f₀.smallEtaleBaseChangeCompForgetIso.app (i₁₀.smallEtaleBaseChange.obj V₁)).hom ≫
        ((Over.pullback f₀).map ((Etale.forget _).map α.hom) ≫
          (Over.pullback f₀).map (i₂₀.smallEtaleBaseChangeCompForgetIso.app V₂).hom ≫
          oγ₂.hom) =
      (f₀.smallEtaleBaseChangeCompForgetIso.app (i₁₀.smallEtaleBaseChange.obj V₁)).hom ≫
        ((Over.pullback f₀).map (i₁₀.smallEtaleBaseChangeCompForgetIso.app V₁).hom ≫
          oγ₁.hom) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hnat.symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans hf2.symm)).trans ?_
    exact h1.trans (hf1.trans (Category.assoc _ _ _))
  have h3 := (cancel_epi
    (f₀.smallEtaleBaseChangeCompForgetIso.app (i₁₀.smallEtaleBaseChange.obj V₁)).hom).mp h2
  have hmap1 : (Over.pullback f₀).map αOver.hom =
      (Over.pullback f₀).map (i₁₀.smallEtaleBaseChangeCompForgetIso.app V₁).inv ≫
        ((Over.pullback f₀).map ((Etale.forget _).map α.hom) ≫
          (Over.pullback f₀).map (i₂₀.smallEtaleBaseChangeCompForgetIso.app V₂).hom) :=
    (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
  have h4 : (Over.pullback f₀).map αOver.hom ≫ oγ₂.hom = oγ₁.hom := by
    refine ((congrArg (· ≫ oγ₂.hom) hmap1).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h3)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ oγ₁.hom) ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (Over.pullback f₀).map (Iso.inv_hom_id _)).trans
        ((Over.pullback f₀).map_id _)))).trans
      (Category.id_comp _)
  exact congrArg CommaMorphism.left h4

private lemma isPullback_Spec_quotient_factor {S C : Type u} [CommRing S] [CommRing C]
    [Algebra S C] {J₁ J₀ : Ideal S} (hJ : J₁ ≤ J₀) [Algebra (S ⧸ J₁) (S ⧸ J₀)]
    [IsScalarTower S (S ⧸ J₁) (S ⧸ J₀)] :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.map_mono (f := algebraMap S C) hJ))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (S ⧸ J₀) (C ⧸ J₀.map (algebraMap S C)))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (S ⧸ J₁) (C ⧸ J₁.map (algebraMap S C)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (S ⧸ J₁) (S ⧸ J₀)))) := by
  let S₁ := S ⧸ J₁; let S₀ := S ⧸ J₀
  let JC₁ := J₁.map (algebraMap S C); let JC₀ := J₀.map (algebraMap S C)
  let C₁ := C ⧸ JC₁; let C₀ := C ⧸ JC₀
  let hJC : JC₁ ≤ JC₀ := Ideal.map_mono hJ
  let pC₁ : Spec (.of C₁) ⟶ Spec (.of S₁) := Spec.map (CommRingCat.ofHom (algebraMap S₁ C₁))
  let pC₀ : Spec (.of C₀) ⟶ Spec (.of S₀) := Spec.map (CommRingCat.ofHom (algebraMap S₀ C₀))
  let j₁₀ : Spec (.of S₀) ⟶ Spec (.of S₁) := Spec.map (CommRingCat.ofHom (algebraMap S₁ S₀))
  let c₁₀ : Spec (.of C₀) ⟶ Spec (.of C₁) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJC))
  let eC₀₁ : (S₀ ⊗[S₁] C₁) ≃ₐ[S₀] C₀ :=
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₁)).trans
      ((Algebra.TensorProduct.cancelBaseChange S S₁ S₀ S₀ C).trans
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₀).symm)
  let e₀₁ : (C₁ ⊗[S₁] S₀) ≃+* C₀ :=
    (Algebra.TensorProduct.comm S₁ C₁ S₀).toRingEquiv.trans eC₀₁.toRingEquiv
  let eRing : CommRingCat.of C₀ ≅ CommRingCat.of (C₁ ⊗[S₁] S₀) := e₀₁.toCommRingCatIso.symm
  let ePB : pullback pC₁ j₁₀ ≅ Spec (.of C₀) :=
    pullbackSpecIso S₁ C₁ S₀ ≪≫ Scheme.Spec.mapIso eRing.op
  have hfst : ePB.hom ≫ c₁₀ = pullback.fst pC₁ j₁₀ := by
    dsimp only [ePB, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso S₁ C₁ S₀).hom ≫ (Spec.map eRing.hom ≫ c₁₀) = pullback.fst pC₁ j₁₀
    rw [← Spec.map_comp]
    have hring : CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := S₁) (S := S₁) (A := C₁) (B := S₀)).toRingHom =
        CommRingCat.ofHom (Ideal.Quotient.factor hJC) ≫ eRing.hom := by
      refine (Iso.eq_comp_inv e₀₁.toCommRingCatIso).mpr ?_
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext; intro c
      change eC₀₁ ((1 : S₀) ⊗ₜ[S₁] Ideal.Quotient.mk JC₁ c) = Ideal.Quotient.mk JC₀ c
      dsimp only [eC₀₁]
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      change (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₀).symm
          (Algebra.TensorProduct.cancelBaseChange S S₁ S₀ S₀ C
            ((1 : S₀) ⊗ₜ[S₁] ((1 : S₁) ⊗ₜ[S] c))) = Ideal.Quotient.mk JC₀ c
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
      exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₀).symm_apply_apply
        (Ideal.Quotient.mk JC₀ c)
    rw [← hring]; exact pullbackSpecIso_hom_fst S₁ C₁ S₀
  have hsnd : ePB.hom ≫ pC₀ = pullback.snd pC₁ j₁₀ := by
    dsimp only [ePB, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso S₁ C₁ S₀).hom ≫ (Spec.map eRing.hom ≫ pC₀) = pullback.snd pC₁ j₁₀
    rw [← Spec.map_comp]
    have hring : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := S₁) (A := C₁) (B := S₀)).toRingHom =
        CommRingCat.ofHom (algebraMap S₀ C₀) ≫ eRing.hom := by
      refine (Iso.eq_comp_inv e₀₁.toCommRingCatIso).mpr ?_
      apply CommRingCat.hom_ext; apply RingHom.ext; intro s₀
      exact eC₀₁.commutes s₀
    rw [← hring]; exact pullbackSpecIso_hom_snd S₁ C₁ S₀
  exact IsPullback.of_iso (IsPullback.of_hasPullback pC₁ j₁₀) ePB (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa using hfst.symm) (by simpa using hsnd.symm)
    (by simp [pC₁]) (by simp [j₁₀])

private lemma lift_comp_doubleBaseChangeSquareLeftIso
    {R₁ R₀ S₁ S₀ B₁ : Type u} [CommRing R₁] [CommRing R₀] [CommRing S₁] [CommRing S₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ S₁] [Algebra R₀ S₀] [Algebra S₁ S₀]
    [Algebra R₁ S₀] [IsScalarTower R₁ R₀ S₀] [IsScalarTower R₁ S₁ S₀] [Algebra R₁ B₁]
    {C₁ C₀ : Scheme.{u}} {pC₁ : C₁ ⟶ Spec (.of S₁)} [Etale pC₁] {pC₀ : C₀ ⟶ Spec (.of S₀)}
    {c : C₀ ⟶ C₁}
    (hsq : Spec.map (CommRingCat.ofHom (algebraMap R₀ S₀)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap S₁ S₀)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R₁ S₁)))
    (V : (Spec (.of R₁)).Etale)
    (hpb_C : IsPullback c pC₀ pC₁ (Spec.map (CommRingCat.ofHom (algebraMap S₁ S₀))))
    (eV : (Spec.map (CommRingCat.ofHom (algebraMap R₁ S₁))).smallEtaleBaseChange.obj V ≅
      Etale.mk pC₁)
    (k : Spec (.of B₁) ⟶ V.left)
    (hk_w : k ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁)))
    (j₀ : Spec (.of (S₀ ⊗[R₁] B₁)) ⟶ C₀)
    (hj₀_fst : j₀ ≫ c = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₁ S₁ S₀) (AlgHom.id R₁ B₁)).toRingHom) ≫
      pbLiftTensor (R₀ := S₁) V.hom k hk_w ≫ (baseChangeEtaleMkLeftIso eV).hom)
    (hj₀_snd : j₀ ≫ pC₀ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := S₀) (B := B₁)).toRingHom))
    (lift₀ : Spec (.of (S₀ ⊗[R₁] B₁)) ⟶
      pullback (pullback.snd V.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ S₀))))
    (hlift₀_fst : lift₀ ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.cancelBaseChange R₁ R₀ S₀ S₀ B₁).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀) (B := R₀ ⊗[R₁] B₁)).toRingHom) ≫
      pbLiftTensor (R₀ := R₀) V.hom k hk_w)
    (hlift₀_snd : lift₀ ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := S₀) (B := B₁)).toRingHom)) :
    lift₀ ≫ (doubleBaseChangeSquareLeftIso hsq V hpb_C eV).hom = j₀ := by
  let f₁ := Spec.map (CommRingCat.ofHom (algebraMap R₁ S₁))
  let f₀ := Spec.map (CommRingCat.ofHom (algebraMap R₀ S₀))
  let i := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
  let j := Spec.map (CommRingCat.ofHom (algebraMap S₁ S₀))
  let eVL := baseChangeEtaleMkLeftIso eV
  let γL := doubleBaseChangeSquareLeftIso hsq V hpb_C eV
  let base :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₁ S₁ S₀) (AlgHom.id R₁ B₁)).toRingHom
  have heVL : eVL.hom ≫ pC₁ = pullback.snd V.hom f₁ := baseChangeEtaleMkLeftIso_hom_w eV
  have hγL_snd : γL.hom ≫ pC₀ = pullback.snd (pullback.snd V.hom i) f₀ :=
    doubleBaseChangeSquareLeftIso_hom_snd hsq V hpb_C eV
  apply hpb_C.hom_ext
  · rw [hj₀_fst]
    apply (cancel_mono eVL.inv).mp
    have hR_sim : (Spec.map (CommRingCat.ofHom base) ≫
          pbLiftTensor (R₀ := S₁) V.hom k hk_w ≫ eVL.hom) ≫ eVL.inv =
        Spec.map (CommRingCat.ofHom base) ≫ pbLiftTensor (R₀ := S₁) V.hom k hk_w := by
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (Spec.map (CommRingCat.ofHom base) ≫ ·) ?_
      exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) eVL.hom_inv_id)).trans (Category.comp_id _)
    refine Eq.trans ?_ hR_sim.symm
    apply pullback.hom_ext
    · have hγ_fst := doubleBaseChangeSquareLeftIso_hom_fst hsq V hpb_C eV
      have hL1 : (((lift₀ ≫ γL.hom) ≫ c) ≫ eVL.inv) ≫ pullback.fst V.hom f₁ =
          lift₀ ≫ (pullback.fst (pullback.snd V.hom i) f₀ ≫ pullback.fst V.hom i) := by
        dsimp only [γL, eVL, f₁, i, f₀]; rw [← hγ_fst]; simp only [Category.assoc]
      have hL2 : lift₀ ≫ (pullback.fst (pullback.snd V.hom i) f₀ ≫ pullback.fst V.hom i) =
          (Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.cancelBaseChange R₁ R₀ S₀ S₀ B₁).toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                (B := R₀ ⊗[R₁] B₁)).toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := B₁)).toRingHom)) ≫
            k := by
        refine ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pullback.fst V.hom i) hlift₀_fst)).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pbLiftTensor_fst (R₀ := R₀) V.hom k hk_w)))).trans ?_
        simp only [Category.assoc]
      have hR1 : (Spec.map (CommRingCat.ofHom base) ≫
            pbLiftTensor (R₀ := S₁) V.hom k hk_w) ≫ pullback.fst V.hom f₁ =
          (Spec.map (CommRingCat.ofHom base) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R₁) (A := S₁) (B := B₁)).toRingHom)) ≫
            k :=
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (pbLiftTensor_fst (R₀ := S₁) V.hom k hk_w))).trans (Category.assoc _ _ _).symm
      refine (hL1.trans hL2).trans (Eq.trans ?_ hR1.symm)
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg (· ≫ k) (congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_))
      apply CommRingCat.hom_ext; ext b₁
      change Algebra.TensorProduct.cancelBaseChange R₁ R₀ S₀ S₀ B₁
          ((1 : S₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R₁] b₁)) =
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₁ S₁ S₀) (AlgHom.id R₁ B₁))
          ((1 : S₁) ⊗ₜ[R₁] b₁)
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.id_apply]
    · have hev : eVL.inv ≫ pullback.snd V.hom f₁ = pC₁ :=
        (congrArg (eVL.inv ≫ ·) heVL.symm).trans
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ pC₁) eVL.inv_hom_id)).trans (Category.id_comp _))
      have hγ_snd : γL.hom ≫ (c ≫ eVL.inv) ≫ pullback.snd V.hom f₁ =
          pullback.snd (pullback.snd V.hom i) f₀ ≫ j :=
        (congrArg (γL.hom ≫ ·) ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) hev))).trans
          (((congrArg (γL.hom ≫ ·) hpb_C.w).trans (Category.assoc _ _ _).symm).trans
            (congrArg (· ≫ j) hγL_snd))
      have hL1 : (((lift₀ ≫ γL.hom) ≫ c) ≫ eVL.inv) ≫ pullback.snd V.hom f₁ =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
              (A := S₀) (B := B₁)).toRingHom) ≫ j := by
        calc (((lift₀ ≫ γL.hom) ≫ c) ≫ eVL.inv) ≫ pullback.snd V.hom f₁
            = lift₀ ≫ γL.hom ≫ (c ≫ eVL.inv) ≫ pullback.snd V.hom f₁ := by
                simp only [Category.assoc]
          _ = (lift₀ ≫ pullback.snd (pullback.snd V.hom i) f₀) ≫ j := by
                rw [hγ_snd, Category.assoc]
          _ = Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
                  (A := S₀) (B := B₁)).toRingHom) ≫ j := by rw [hlift₀_snd]
      have hR1 : (Spec.map (CommRingCat.ofHom base) ≫
            pbLiftTensor (R₀ := S₁) V.hom k hk_w) ≫ pullback.snd V.hom f₁ =
          Spec.map (CommRingCat.ofHom base) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
                (A := S₁) (B := B₁)).toRingHom) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pbLiftTensor_snd (R₀ := S₁) V.hom k hk_w))
      refine hL1.trans (Eq.trans ?_ hR1.symm)
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
      apply CommRingCat.hom_ext; ext s₁; rfl
  · exact (((Category.assoc _ _ _).trans (congrArg (lift₀ ≫ ·) hγL_snd)).trans hlift₀_snd).trans
      hj₀_snd.symm

end BaseChangeSquareHelpers

section NonDomainSplitting

private lemma nondomain_uinj_branch
    {S C D T₁ : Type u} [CommRing S] [CommRing C] [CommRing D] [CommRing T₁]
    [Algebra S C] [Algebra S D] {J : Ideal S} {JC : Ideal C}
    (eD : ((S ⧸ J) ⊗[S] D) ≃+* T₁) (ψ : C →ₐ[S] D)
    (φ : CommRingCat.of (C ⧸ JC) ⟶ CommRingCat.of T₁) [IsOpenImmersion (Spec.map φ)]
    (hψ : ∀ c : C, Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ J) (B := D) (ψ c) =
      eD.symm (φ.hom (Ideal.Quotient.mk JC c)))
    {K : Type u} [Field K] (h₁ h₂ : CommRingCat.of D ⟶ CommRingCat.of K)
    (hcomp : CommRingCat.ofHom ψ.toRingHom ≫ h₁ = CommRingCat.ofHom ψ.toRingHom ≫ h₂)
    (hS_eq : ∀ s : S, h₁.hom (algebraMap S D s) = h₂.hom (algebraMap S D s))
    (hker1 : J ≤ RingHom.ker (h₁.hom.comp (algebraMap S D))) : Spec.map h₁ = Spec.map h₂ := by
  let _ : Algebra S K := (h₁.hom.comp (algebraMap S D)).toAlgebra
  let κ : (S ⧸ J) →ₐ[S] K := Ideal.Quotient.liftₐ J (Algebra.ofId S K) fun _ hx ↦ hker1 hx
  let h₁_alg : D →ₐ[S] K := { h₁.hom with commutes' := fun _ ↦ rfl }
  let h₂_alg : D →ₐ[S] K := { h₂.hom with commutes' := fun s ↦ (hS_eq s).symm }
  let L₁ : ((S ⧸ J) ⊗[S] D) →ₐ[S] K := Algebra.TensorProduct.lift κ h₁_alg fun _ _ ↦ mul_comm _ _
  let L₂ : ((S ⧸ J) ⊗[S] D) →ₐ[S] K := Algebra.TensorProduct.lift κ h₂_alg fun _ _ ↦ mul_comm _ _
  let u₁ : T₁ →+* K := L₁.toRingHom.comp eD.symm.toRingHom
  let u₂ : T₁ →+* K := L₂.toRingHom.comp eD.symm.toRingHom
  have hu_eq : Spec.map (CommRingCat.ofHom u₁) ≫ Spec.map φ =
      Spec.map (CommRingCat.ofHom u₂) ≫ Spec.map φ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    change L₁ (eD.symm (φ.hom (Ideal.Quotient.mk JC c))) =
      L₂ (eD.symm (φ.hom (Ideal.Quotient.mk JC c)))
    rw [← hψ c]
    change κ 1 * h₁_alg (ψ c) = κ 1 * h₂_alg (ψ c)
    rw [map_one, one_mul, one_mul]
    exact ConcreteCategory.congr_hom hcomp c
  have hu_same : Spec.map (CommRingCat.ofHom u₁) = Spec.map (CommRingCat.ofHom u₂) :=
    (cancel_mono (Spec.map φ)).mp hu_eq
  have hu_ring : CommRingCat.ofHom u₁ = CommRingCat.ofHom u₂ :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective hu_same)
  refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
  apply CommRingCat.hom_ext; apply RingHom.ext; intro d
  have hd := ConcreteCategory.congr_hom hu_ring
    (eD (Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ J) (B := D) d))
  change L₁ (eD.symm (eD ((1 : S ⧸ J) ⊗ₜ[S] d))) =
    L₂ (eD.symm (eD ((1 : S ⧸ J) ⊗ₜ[S] d))) at hd
  rw [RingEquiv.symm_apply_apply] at hd
  change κ 1 * h₁_alg d = κ 1 * h₂_alg d at hd
  rw [map_one, one_mul, one_mul] at hd
  exact hd

private lemma nondomain_glue_isOpenImmersion
    {S C D T₁ T₂ : Type u} [CommRing S] [CommRing C] [CommRing D] [CommRing T₁] [CommRing T₂]
    [Algebra S C] [Algebra S D] [Algebra.Etale S C] [Algebra.Etale S D]
    {J₁ J₂ : Ideal S} {JC₁ JC₂ : Ideal C}
    {aS bS : S} (habS : aS * bS = 0)
    (hJ₁_span : J₁ = Ideal.span {aS}) (hJ₂_span : J₂ = Ideal.span {bS})
    (eD₁ : ((S ⧸ J₁) ⊗[S] D) ≃+* T₁) (eD₂ : ((S ⧸ J₂) ⊗[S] D) ≃+* T₂)
    (ψ : C →ₐ[S] D)
    (φ₁ : CommRingCat.of (C ⧸ JC₁) ⟶ CommRingCat.of T₁)
    (φ₂ : CommRingCat.of (C ⧸ JC₂) ⟶ CommRingCat.of T₂)
    (hφ₁_open : IsOpenImmersion (Spec.map φ₁))
    (hφ₂_open : IsOpenImmersion (Spec.map φ₂))
    (hψ₁ : ∀ c : C, Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ J₁) (B := D) (ψ c) =
      eD₁.symm (φ₁.hom (Ideal.Quotient.mk JC₁ c)))
    (hψ₂ : ∀ c : C, Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ J₂) (B := D) (ψ c) =
      eD₂.symm (φ₂.hom (Ideal.Quotient.mk JC₂ c))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
  let j : Spec (.of D) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  let pC : Spec (.of C) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S C))
  have _ : Etale pC :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hj_w : j ≫ pC = Spec.map (CommRingCat.ofHom (algebraMap S D)) := by
    dsimp only [j, pC]; rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext s; exact ψ.commutes s
  have _ : Etale (j ≫ pC) := by
    rw [hj_w]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have _ : Etale j := Etale.of_comp j pC
  have _ : UniversallyInjective j := by
    refine ((tfae_universallyInjective j).out 1 2).mpr ?_
    intro K _ g₁ g₂ hg
    obtain ⟨h₁, rfl⟩ := Spec.map_surjective g₁; obtain ⟨h₂, rfl⟩ := Spec.map_surjective g₂
    dsimp only [j] at hg
    rw [← Spec.map_comp, ← Spec.map_comp] at hg
    have hcomp : CommRingCat.ofHom ψ.toRingHom ≫ h₁ = CommRingCat.ofHom ψ.toRingHom ≫ h₂ :=
      Quiver.Hom.op_inj (Scheme.Spec.map_injective hg)
    have hS_eq : ∀ s : S, h₁.hom (algebraMap S D s) = h₂.hom (algebraMap S D s) :=
      fun s ↦ by rw [← ψ.commutes s]; exact ConcreteCategory.congr_hom hcomp (algebraMap S C s)
    have habK : h₁.hom (algebraMap S D aS) * h₁.hom (algebraMap S D bS) = 0 := by
      rw [← map_mul, ← map_mul, habS, map_zero, map_zero]
    rcases mul_eq_zero.mp habK with haK | hbK
    · have _ := hφ₁_open
      exact nondomain_uinj_branch eD₁ ψ φ₁ hψ₁ h₁ h₂ hcomp hS_eq
        (by rw [hJ₁_span, Ideal.span_singleton_le_iff_mem]; exact haK)
    · have _ := hφ₂_open
      exact nondomain_uinj_branch eD₂ ψ φ₂ hψ₂ h₁ h₂ hcomp hS_eq
        (by rw [hJ₂_span, Ideal.span_singleton_le_iff_mem]; exact hbK)
  exact IsOpenImmersion.of_etale_of_universallyInjective j

/-- **Reduced Noetherian non-domain case**: if `R ↪ S` is a finite injective universal
homeomorphism between reduced Noetherian rings with `Nontrivial R` and `¬ IsDomain R`, and
`smallEtaleBaseChange` is essentially surjective over every nonzero quotient `R ⧸ I`, then it is
essentially surjective for `Spec S ⟶ Spec R`. -/
private theorem essSurj_smallEtaleBaseChange_Spec_of_nondomain
    {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R]
    [_root_.IsReduced R] [_root_.IsReduced S] [Nontrivial R] [Algebra R S] [Module.Finite R S]
    (hnotdom : ¬ IsDomain R)
    (_hinj : Function.Injective (algebraMap R S))
    (huh : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (hIH : ∀ (I : Ideal R), I ≠ ⊥ → ∀ (S' : Type u) [CommRing S'] [Algebra (R ⧸ I) S']
      [Module.Finite (R ⧸ I) S']
      [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S')))],
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S'))).smallEtaleBaseChange.EssSurj) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).smallEtaleBaseChange.EssSurj := by
  -- Extract nonzero zero-divisors `a, b : R` with `a * b = 0`.
  have hex_zd : ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
    by_contra h
    push Not at h
    have _ : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
      by_contra hne
      push Not at hne
      exact h a b hne.1 hne.2 hab⟩
    exact hnotdom (NoZeroDivisors.to_isDomain R)
  obtain ⟨a, b, ha_ne, hb_ne, hab⟩ := hex_zd
  let I₁ : Ideal R := Ideal.span {a}
  let I₂ : Ideal R := Ideal.span {b}
  let I₀ : Ideal R := I₁ ⊔ I₂
  have hI₁_ne : I₁ ≠ ⊥ := fun hbot ↦ ha_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  have hI₂_ne : I₂ ≠ ⊥ := fun hbot ↦ hb_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  have hI₁₂_inf : I₁ ⊓ I₂ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hx1, hx2⟩ := Ideal.mem_inf.mp hx
    obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp hx2
    have hsq : (r₁ * a) ^ 2 = 0 := by
      calc (r₁ * a) ^ 2 = (r₁ * a) * (r₁ * a) := sq _
        _ = (r₁ * a) * (r₂ * b) := by rw [hr₂]
        _ = (r₁ * r₂) * (a * b) := by ring
        _ = 0 := by rw [hab, mul_zero]
    exact Ideal.mem_bot.mpr (_root_.IsReduced.eq_zero _ ⟨2, hsq⟩)
  let aS : S := algebraMap R S a
  let bS : S := algebraMap R S b
  have habS : aS * bS = 0 := by rw [← map_mul, hab, map_zero]
  let J₁ : Ideal S := I₁.map (algebraMap R S)
  let J₂ : Ideal S := I₂.map (algebraMap R S)
  let J₀ : Ideal S := I₀.map (algebraMap R S)
  have hJ₁_span : J₁ = Ideal.span {aS} := by
    dsimp only [J₁, I₁, aS]; rw [Ideal.map_span, Set.image_singleton]
  have hJ₂_span : J₂ = Ideal.span {bS} := by
    dsimp only [J₂, I₂, bS]; rw [Ideal.map_span, Set.image_singleton]
  have hJ₀_sup : J₀ = J₁ ⊔ J₂ := Ideal.map_sup (algebraMap R S) I₁ I₂
  have hJ₁₂_inf : J₁ ⊓ J₂ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hx1, hx2⟩ := Ideal.mem_inf.mp hx
    rw [hJ₁_span] at hx1
    rw [hJ₂_span] at hx2
    obtain ⟨s₁, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
    obtain ⟨s₂, hs₂⟩ := Ideal.mem_span_singleton'.mp hx2
    have hsq : (s₁ * aS) ^ 2 = 0 := by
      calc (s₁ * aS) ^ 2 = (s₁ * aS) * (s₁ * aS) := sq _
        _ = (s₁ * aS) * (s₂ * bS) := by rw [hs₂]
        _ = (s₁ * s₂) * (aS * bS) := by ring
        _ = 0 := by rw [habS, mul_zero]
    exact Ideal.mem_bot.mpr (_root_.IsReduced.eq_zero _ ⟨2, hsq⟩)
  let R₁ := R ⧸ I₁
  let R₂ := R ⧸ I₂
  let R₀ := R ⧸ I₀
  let S₁ := S ⧸ J₁
  let S₂ := S ⧸ J₂
  let S₀ := S ⧸ J₀
  let _ : Algebra R₁ R₀ := (Ideal.Quotient.factor (le_sup_left : I₁ ≤ I₀)).toAlgebra
  let _ : Algebra R₂ R₀ := (Ideal.Quotient.factor (le_sup_right : I₂ ≤ I₀)).toAlgebra
  have _ : IsScalarTower R R₁ R₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R R₂ R₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra S₁ S₀ :=
    (Ideal.Quotient.factor (hJ₀_sup ▸ (le_sup_left : J₁ ≤ J₁ ⊔ J₂))).toAlgebra
  let _ : Algebra S₂ S₀ :=
    (Ideal.Quotient.factor (hJ₀_sup ▸ (le_sup_right : J₂ ≤ J₁ ⊔ J₂))).toAlgebra
  have _ : IsScalarTower S S₁ S₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower S S₂ S₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R₁ S₀ := ((algebraMap R₀ S₀).comp (algebraMap R₁ R₀)).toAlgebra
  let _ : Algebra R₂ S₀ := ((algebraMap R₀ S₀).comp (algebraMap R₂ R₀)).toAlgebra
  have _ : IsScalarTower R₁ R₀ S₀ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R₂ R₀ S₀ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R₁ S₁ S₀ := IsScalarTower.of_algebraMap_eq fun r₁ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₁; rfl
  have _ : IsScalarTower R₂ S₂ S₀ := IsScalarTower.of_algebraMap_eq fun r₂ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₂; rfl
  have _ : Module.Finite R₁ S₁ := moduleFinite_quotient_ideal R S I₁
  have _ : Module.Finite R₂ S₂ := moduleFinite_quotient_ideal R S I₂
  have _ : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₁ S₁))) :=
    isUniversalHomeomorphism_Spec_quotient_ideal R S I₁
  have _ : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₂ S₂))) :=
    isUniversalHomeomorphism_Spec_quotient_ideal R S I₂
  have _ : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₀ S₀))) :=
    isUniversalHomeomorphism_Spec_quotient_ideal R S I₀
  have hEss₁ := hIH I₁ hI₁_ne S₁
  have hEss₂ := hIH I₂ hI₂_ne S₂
  let fRS : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let f₁ : Spec (.of S₁) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ S₁))
  let f₂ : Spec (.of S₂) ⟶ Spec (.of R₂) := Spec.map (CommRingCat.ofHom (algebraMap R₂ S₂))
  let f₀ : Spec (.of S₀) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ S₀))
  let i₁₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
  let i₂₀ : Spec (.of R₀) ⟶ Spec (.of R₂) := Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))
  let j₁₀ : Spec (.of S₀) ⟶ Spec (.of S₁) := Spec.map (CommRingCat.ofHom (algebraMap S₁ S₀))
  let j₂₀ : Spec (.of S₀) ⟶ Spec (.of S₂) := Spec.map (CommRingCat.ofHom (algebraMap S₂ S₀))
  -- Reduce to lifting an affine étale `Spec C ⟶ Spec S` locally around every `w : Spec C`.
  refine essSurj_smallEtaleBaseChange_Spec_of_affine (CommRingCat.ofHom (algebraMap R S))
    fun C_cat p₀ hp₀ ↦ ?_
  obtain ⟨fC, rfl⟩ := Spec.map_surjective p₀
  let C : Type u := C_cat
  let _ : Algebra S C := fC.hom.toAlgebra
  have hC_et : Algebra.Etale S C :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hp₀)
  refine exists_smallEtaleBaseChange_iso_of_local_lifts fRS (Spec.map fC) fun w ↦ ?_
  let t_pt : PrimeSpectrum S := (Spec.map fC) w
  let r_pt : PrimeSpectrum R := fRS t_pt
  by_cases ha_mem : a ∈ r_pt.asIdeal
  · by_cases hb_mem : b ∈ r_pt.asIdeal
    · -- Case 3: `a, b ∈ r_pt.asIdeal`, i.e. `r_pt ∈ V(I₁ ⊔ I₂)`. Patch lifts from `R₁` and `R₂`.
      let JC₁ : Ideal C := J₁.map (algebraMap S C)
      let JC₂ : Ideal C := J₂.map (algebraMap S C)
      let JC₀ : Ideal C := J₀.map (algebraMap S C)
      let C₁ := C ⧸ JC₁
      let C₂ := C ⧸ JC₂
      let C₀ := C ⧸ JC₀
      have _ : Algebra.Etale S₁ C₁ :=
        Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₁).symm
      have _ : Algebra.Etale S₂ C₂ :=
        Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₂).symm
      have _ : Algebra.Etale S₀ C₀ :=
        Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J₀).symm
      let pC₁ : Spec (.of C₁) ⟶ Spec (.of S₁) := Spec.map (CommRingCat.ofHom (algebraMap S₁ C₁))
      let pC₂ : Spec (.of C₂) ⟶ Spec (.of S₂) := Spec.map (CommRingCat.ofHom (algebraMap S₂ C₂))
      let pC₀ : Spec (.of C₀) ⟶ Spec (.of S₀) := Spec.map (CommRingCat.ofHom (algebraMap S₀ C₀))
      have _ : Etale pC₁ :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
      have _ : Etale pC₂ :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
      have _ : Etale pC₀ :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
      -- Lift `C₁` over `R₁` and `C₂` over `R₂`.
      let V₁ : (Spec (.of R₁)).Etale := f₁.smallEtaleBaseChange.objPreimage (Etale.mk pC₁)
      let eV₁ : f₁.smallEtaleBaseChange.obj V₁ ≅ Etale.mk pC₁ :=
        f₁.smallEtaleBaseChange.objObjPreimageIso (Etale.mk pC₁)
      let V₂ : (Spec (.of R₂)).Etale := f₂.smallEtaleBaseChange.objPreimage (Etale.mk pC₂)
      let eV₂ : f₂.smallEtaleBaseChange.obj V₂ ≅ Etale.mk pC₂ :=
        f₂.smallEtaleBaseChange.objObjPreimageIso (Etale.mk pC₂)
      -- Identify `i₁₀^* V₁` and `i₂₀^* V₂` over `R₀` via full faithfulness.
      have hsq₁ : f₀ ≫ i₁₀ = j₁₀ ≫ f₁ := by
        dsimp only [f₀, i₁₀, j₁₀, f₁]; rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext r; rfl
      have hsq₂ : f₀ ≫ i₂₀ = j₂₀ ≫ f₂ := by
        dsimp only [f₀, i₂₀, j₂₀, f₂]; rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext r; rfl
      have hJC₁_le : JC₁ ≤ JC₀ := Ideal.map_mono (hJ₀_sup ▸ le_sup_left)
      have hJC₂_le : JC₂ ≤ JC₀ := Ideal.map_mono (hJ₀_sup ▸ le_sup_right)
      let c₁₀ : Spec (.of C₀) ⟶ Spec (.of C₁) :=
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJC₁_le))
      let c₂₀ : Spec (.of C₀) ⟶ Spec (.of C₂) :=
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJC₂_le))
      have hpb_C₁ : IsPullback c₁₀ pC₀ pC₁ j₁₀ :=
        isPullback_Spec_quotient_factor (S := S) (C := C) (hJ₀_sup ▸ le_sup_left)
      have hpb_C₂ : IsPullback c₂₀ pC₀ pC₂ j₂₀ :=
        isPullback_Spec_quotient_factor (S := S) (C := C) (hJ₀_sup ▸ le_sup_right)
      let eV₁L : pullback V₁.hom f₁ ≅ Spec (.of C₁) := baseChangeEtaleMkLeftIso eV₁
      let eV₂L : pullback V₂.hom f₂ ≅ Spec (.of C₂) := baseChangeEtaleMkLeftIso eV₂
      have heV₁L : eV₁L.hom ≫ pC₁ = pullback.snd V₁.hom f₁ := baseChangeEtaleMkLeftIso_hom_w eV₁
      have heV₂L : eV₂L.hom ≫ pC₂ = pullback.snd V₂.hom f₂ := baseChangeEtaleMkLeftIso_hom_w eV₂
      let γ₁L : pullback (pullback.snd V₁.hom i₁₀) f₀ ≅ Spec (.of C₀) :=
        doubleBaseChangeSquareLeftIso hsq₁ V₁ hpb_C₁ eV₁
      let γ₂L : pullback (pullback.snd V₂.hom i₂₀) f₀ ≅ Spec (.of C₀) :=
        doubleBaseChangeSquareLeftIso hsq₂ V₂ hpb_C₂ eV₂
      have hγ₁L_snd : γ₁L.hom ≫ pC₀ = pullback.snd (pullback.snd V₁.hom i₁₀) f₀ :=
        doubleBaseChangeSquareLeftIso_hom_snd hsq₁ V₁ hpb_C₁ eV₁
      have hγ₂L_snd : γ₂L.hom ≫ pC₀ = pullback.snd (pullback.snd V₂.hom i₂₀) f₀ :=
        doubleBaseChangeSquareLeftIso_hom_snd hsq₂ V₂ hpb_C₂ eV₂
      let γ₁ : f₀.smallEtaleBaseChange.obj (i₁₀.smallEtaleBaseChange.obj V₁) ≅ Etale.mk pC₀ :=
        doubleBaseChangeSquareIso hsq₁ V₁ hpb_C₁ eV₁
      let γ₂ : f₀.smallEtaleBaseChange.obj (i₂₀.smallEtaleBaseChange.obj V₂) ≅ Etale.mk pC₀ :=
        doubleBaseChangeSquareIso hsq₂ V₂ hpb_C₂ eV₂
      let α : i₁₀.smallEtaleBaseChange.obj V₁ ≅ i₂₀.smallEtaleBaseChange.obj V₂ :=
        (Functor.FullyFaithful.ofFullyFaithful f₀.smallEtaleBaseChange).preimageIso (γ₁ ≪≫ γ₂.symm)
      have hα_map : f₀.smallEtaleBaseChange.mapIso α = γ₁ ≪≫ γ₂.symm :=
        Iso.ext ((Functor.FullyFaithful.ofFullyFaithful f₀.smallEtaleBaseChange).map_preimage _)
      let αOver : Over.mk (pullback.snd V₁.hom i₁₀) ≅ Over.mk (pullback.snd V₂.hom i₂₀) :=
        (i₁₀.smallEtaleBaseChangeCompForgetIso.app V₁).symm ≪≫
          (Etale.forget _).mapIso α ≪≫ (i₂₀.smallEtaleBaseChangeCompForgetIso.app V₂)
      let αL : pullback V₁.hom i₁₀ ≅ pullback V₂.hom i₂₀ := Comma.leftIso αOver
      have hαL_snd : αL.hom ≫ pullback.snd V₂.hom i₂₀ = pullback.snd V₁.hom i₁₀ :=
        Over.w αOver.hom
      -- Locate `w₀ : Spec C₀` corresponding to `w : Spec C`, and its image `v₀₁` in `i₁₀^* V₁`.
      have hI₀_le : I₀ ≤ r_pt.asIdeal := by
        refine sup_le ?_ ?_
        · exact (Ideal.span_singleton_le_iff_mem _).mpr ha_mem
        · exact (Ideal.span_singleton_le_iff_mem _).mpr hb_mem
      have hJC₀_le : JC₀ ≤ w.asIdeal := by
        rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
        exact hI₀_le
      let w_pt : PrimeSpectrum C := w
      let w₀ : PrimeSpectrum C₀ := ⟨Ideal.map (Ideal.Quotient.mk JC₀) w_pt.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hJC₀_le)⟩
      let iC₀ : Spec (.of C₀) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₀))
      have hiC₀_w₀ : iC₀ w₀ = w := by
        apply PrimeSpectrum.ext
        change Ideal.comap (Ideal.Quotient.mk JC₀)
            (Ideal.map (Ideal.Quotient.mk JC₀) w_pt.asIdeal) = w_pt.asIdeal
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJC₀_le]
      let v₀₁ : (pullback V₁.hom i₁₀ : Scheme.{u}) :=
        pullback.fst (pullback.snd V₁.hom i₁₀) f₀ (γ₁L.inv w₀)
      -- Apply Ferrand Lemme 5.2 to obtain affine étale `B₁ / R₁`, `B₂ / R₂`, and `θ`.
      have hp₁₀ : Function.Surjective (algebraMap R₁ R₀) := by
        intro r₀; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        exact ⟨Ideal.Quotient.mk I₁ r, rfl⟩
      have hp₂₀ : Function.Surjective (algebraMap R₂ R₀) := by
        intro r₀; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        exact ⟨Ideal.Quotient.mk I₂ r, rfl⟩
      obtain ⟨B₁, _, _, _, B₂, _, _, _, k₁, hk₁_open, hk₁_w, k₂, hk₂_open, hk₂_w, θ,
          hv₀₁_B₁, hθ_compat⟩ :=
        ferrand_shrink_common_open hp₁₀ hp₂₀ V₁ V₂ αL hαL_snd v₀₁
      -- Patch `B₁` and `B₂` along `θ` via `ferrandPatchEtale` to obtain étale `B / R`.
      have hR_pb : ∀ (r₁ : R₁) (r₂ : R₂), algebraMap R₁ R₀ r₁ = algebraMap R₂ R₀ r₂ →
          ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R R₂ r = r₂ := by
        intro r₁ r₂ heq
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
        have hmem : x₁ - x₂ ∈ I₁ ⊔ I₂ := Ideal.Quotient.eq.mp heq
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hmem
        refine ⟨x₁ - u₁, ?_, ?_⟩
        · change Ideal.Quotient.mk I₁ (x₁ - u₁) = Ideal.Quotient.mk I₁ x₁
          rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hu₁, sub_zero]
        · have hx2 : x₁ - u₁ = x₂ + u₂ := by
            calc x₁ - u₁ = (x₁ - x₂) - u₁ + x₂ := by ring
              _ = (u₁ + u₂) - u₁ + x₂ := by rw [← hu_eq]
              _ = x₂ + u₂ := by ring
          change Ideal.Quotient.mk I₂ (x₁ - u₁) = Ideal.Quotient.mk I₂ x₂
          rw [hx2, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu₂, add_zero]
      have hR_ker : ∀ r : R, algebraMap R R₁ r = 0 → algebraMap R R₂ r = 0 → r = 0 := by
        intro r h1 h2
        have m1 : r ∈ I₁ := Ideal.Quotient.eq_zero_iff_mem.mp h1
        have m2 : r ∈ I₂ := Ideal.Quotient.eq_zero_iff_mem.mp h2
        exact Ideal.mem_bot.mp (hI₁₂_inf ▸ Ideal.mem_inf.mpr ⟨m1, m2⟩)
      have _ : Module.Finite R R₂ :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I₂).toLinearMap
          Ideal.Quotient.mk_surjective
      obtain ⟨B, _, _, hB_et, e₁, e₂, hθ_B⟩ :=
        ferrandPatchEtale (R := R) (R₁ := R₁) (R₂ := R₂) (R₀ := R₀)
          Ideal.Quotient.mk_surjective hp₂₀ hR_ker hR_pb θ
      -- Build open immersions `j₁ : Spec (S₁ ⊗[R₁] B₁) ↪ Spec C₁` and `j₂`.
      let j₁ : Spec (.of (S₁ ⊗[R₁] B₁)) ⟶ Spec (.of C₁) :=
        pbLiftTensor (R₀ := S₁) V₁.hom k₁ hk₁_w ≫ eV₁L.hom
      let j₂ : Spec (.of (S₂ ⊗[R₂] B₂)) ⟶ Spec (.of C₂) :=
        pbLiftTensor (R₀ := S₂) V₂.hom k₂ hk₂_w ≫ eV₂L.hom
      have hj₁_open : IsOpenImmersion j₁ := by
        have h1 : IsOpenImmersion (pbLiftTensor (R₀ := S₁) V₁.hom k₁ hk₁_w) :=
          isOpenImmersion_pbLiftTensor (R₀ := S₁) V₁.hom k₁ hk₁_w
        have h2 : IsOpenImmersion eV₁L.hom := MorphismProperty.of_isIso @IsOpenImmersion _
        exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2
      have hj₂_open : IsOpenImmersion j₂ := by
        have h1 : IsOpenImmersion (pbLiftTensor (R₀ := S₂) V₂.hom k₂ hk₂_w) :=
          isOpenImmersion_pbLiftTensor (R₀ := S₂) V₂.hom k₂ hk₂_w
        have h2 : IsOpenImmersion eV₂L.hom := MorphismProperty.of_isIso @IsOpenImmersion _
        exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2
      obtain ⟨φ₁_cat, hφ₁⟩ := Spec.map_surjective j₁
      obtain ⟨φ₂_cat, hφ₂⟩ := Spec.map_surjective j₂
      have hj₁_w : j₁ ≫ pC₁ = Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
              (A := S₁) (B := B₁)).toRingHom) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) heV₁L).trans (pbLiftTensor_snd (R₀ := S₁) V₁.hom k₁ hk₁_w))
      have hj₂_w : j₂ ≫ pC₂ = Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂)
              (A := S₂) (B := B₂)).toRingHom) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) heV₂L).trans (pbLiftTensor_snd (R₀ := S₂) V₂.hom k₂ hk₂_w))
      have _ : IsScalarTower R R₁ S₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower R R₂ S₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower R R₀ S₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower R R₁ S₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower R R₂ S₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let eD₁ : (S₁ ⊗[S] (S ⊗[R] B)) ≃ₐ[S₁] (S₁ ⊗[R₁] B₁) :=
        (Algebra.TensorProduct.cancelBaseChange R S S₁ S₁ B).trans
          ((Algebra.TensorProduct.cancelBaseChange R R₁ S₁ S₁ B).symm.trans
            (Algebra.TensorProduct.congr AlgEquiv.refl e₁))
      let eS₀_1 : (S₀ ⊗[R₁] B₁) ≃ₐ[S₀] (S₀ ⊗[R₀] (R₀ ⊗[R₁] B₁)) :=
        (Algebra.TensorProduct.cancelBaseChange R₁ R₀ S₀ S₀ B₁).symm
      let eS₀_2 : (S₀ ⊗[R₂] B₂) ≃ₐ[S₀] (S₀ ⊗[R₀] (R₀ ⊗[R₂] B₂)) :=
        (Algebra.TensorProduct.cancelBaseChange R₂ R₀ S₀ S₀ B₂).symm
      let θS₀ : (S₀ ⊗[R₁] B₁) ≃ₐ[S₀] (S₀ ⊗[R₂] B₂) :=
        eS₀_1.trans ((Algebra.TensorProduct.congr AlgEquiv.refl θ).trans eS₀_2.symm)
      -- Compare `c₁₀` and `c₂₀` pulls into `Spec (S₀ ⊗[R₁] B₁)` and `Spec (S₀ ⊗[R₂] B₂)`.
      let base₁ : (S₁ ⊗[R₁] B₁) →+* (S₀ ⊗[R₁] B₁) :=
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₁ S₁ S₀) (AlgHom.id R₁ B₁)).toRingHom
      let base₂ : (S₂ ⊗[R₂] B₂) →+* (S₀ ⊗[R₂] B₂) :=
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₂ S₂ S₀) (AlgHom.id R₂ B₂)).toRingHom
      let j₀₁ : Spec (.of (S₀ ⊗[R₁] B₁)) ⟶ Spec (.of C₀) :=
        pullback.lift
          (Spec.map (CommRingCat.ofHom base₁) ≫ j₁)
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
              (A := S₀) (B := B₁)).toRingHom))
          (by
            rw [Category.assoc, hj₁_w, ← Spec.map_comp, ← Spec.map_comp]
            congr 1) ≫ hpb_C₁.isoPullback.inv
      let j₀₂ : Spec (.of (S₀ ⊗[R₂] B₂)) ⟶ Spec (.of C₀) :=
        pullback.lift
          (Spec.map (CommRingCat.ofHom base₂) ≫ j₂)
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂)
              (A := S₀) (B := B₂)).toRingHom))
          (by
            rw [Category.assoc, hj₂_w, ← Spec.map_comp, ← Spec.map_comp]
            congr 1) ≫ hpb_C₂.isoPullback.inv
      -- Both `j₀₁` and `j₀₂` factor through `pbLiftTensor` on `V₁ ×_{R₁} R₀` and `V₂ ×_{R₂} R₀`.
      let lift₀₁ : Spec (.of (S₀ ⊗[R₁] B₁)) ⟶ pullback (pullback.snd V₁.hom i₁₀) f₀ :=
        pullback.lift
          (Spec.map (CommRingCat.ofHom eS₀_1.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                (B := R₀ ⊗[R₁] B₁)).toRingHom) ≫
            pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w)
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
              (A := S₀) (B := B₁)).toRingHom))
          (by
            have h1 : (Spec.map (CommRingCat.ofHom eS₀_1.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                      (B := R₀ ⊗[R₁] B₁)).toRingHom) ≫
                  pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w) ≫ pullback.snd V₁.hom i₁₀ =
                Spec.map (CommRingCat.ofHom eS₀_1.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                      (B := R₀ ⊗[R₁] B₁)).toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
                      (A := R₀) (B := B₁)).toRingHom) :=
              (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                  (pbLiftTensor_snd (R₀ := R₀) V₁.hom k₁ hk₁_w))))
            refine h1.trans ?_
            rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
            congr 1; apply CommRingCat.hom_ext; ext r₀
            change eS₀_1.symm ((1 : S₀) ⊗ₜ[R₀] (r₀ ⊗ₜ[R₁] (1 : B₁))) =
              algebraMap R₀ S₀ r₀ ⊗ₜ[R₁] (1 : B₁)
            dsimp only [eS₀_1]
            rw [AlgEquiv.symm_symm, Algebra.TensorProduct.cancelBaseChange_tmul,
              Algebra.smul_def, mul_one])
      let lift₀₂ : Spec (.of (S₀ ⊗[R₂] B₂)) ⟶ pullback (pullback.snd V₂.hom i₂₀) f₀ :=
        pullback.lift
          (Spec.map (CommRingCat.ofHom eS₀_2.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                (B := R₀ ⊗[R₂] B₂)).toRingHom) ≫
            pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w)
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂)
              (A := S₀) (B := B₂)).toRingHom))
          (by
            have h1 : (Spec.map (CommRingCat.ofHom eS₀_2.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                      (B := R₀ ⊗[R₂] B₂)).toRingHom) ≫
                  pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w) ≫ pullback.snd V₂.hom i₂₀ =
                Spec.map (CommRingCat.ofHom eS₀_2.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                      (B := R₀ ⊗[R₂] B₂)).toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂)
                      (A := R₀) (B := B₂)).toRingHom) :=
              (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                  (pbLiftTensor_snd (R₀ := R₀) V₂.hom k₂ hk₂_w))))
            refine h1.trans ?_
            rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
            congr 1; apply CommRingCat.hom_ext; ext r₀
            change eS₀_2.symm ((1 : S₀) ⊗ₜ[R₀] (r₀ ⊗ₜ[R₂] (1 : B₂))) =
              algebraMap R₀ S₀ r₀ ⊗ₜ[R₂] (1 : B₂)
            dsimp only [eS₀_2]
            rw [AlgEquiv.symm_symm, Algebra.TensorProduct.cancelBaseChange_tmul,
              Algebra.smul_def, mul_one])
      have hlift₀₁_γ₁ : lift₀₁ ≫ γ₁L.hom = j₀₁ :=
        lift_comp_doubleBaseChangeSquareLeftIso hsq₁ V₁ hpb_C₁ eV₁ k₁ hk₁_w j₀₁
          (by dsimp only [j₀₁, j₁, base₁, eV₁L]
              rw [Category.assoc, hpb_C₁.isoPullback_inv_fst, pullback.lift_fst])
          (by dsimp only [j₀₁]
              rw [Category.assoc, hpb_C₁.isoPullback_inv_snd, pullback.lift_snd])
          lift₀₁ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      have hlift₀₂_γ₂ : lift₀₂ ≫ γ₂L.hom = j₀₂ :=
        lift_comp_doubleBaseChangeSquareLeftIso hsq₂ V₂ hpb_C₂ eV₂ k₂ hk₂_w j₀₂
          (by dsimp only [j₀₂, j₂, base₂, eV₂L]
              rw [Category.assoc, hpb_C₂.isoPullback_inv_fst, pullback.lift_fst])
          (by dsimp only [j₀₂]
              rw [Category.assoc, hpb_C₂.isoPullback_inv_snd, pullback.lift_snd])
          lift₀₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      have hj₀_compat : j₀₁ = Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ j₀₂ := by
        have hαL_γ : ((Over.pullback f₀).map αOver.hom).left ≫ γ₂L.hom = γ₁L.hom :=
          doubleBaseChangeAlphaLeftIso_comp_γ₂L V₁ V₂ γ₁L hγ₁L_snd γ₂L hγ₂L_snd γ₁
            (Iso.ext ((Etale.forgetFullyFaithful _).map_preimage _)) γ₂
            (Iso.ext ((Etale.forgetFullyFaithful _).map_preimage _)) α hα_map
        have hlift_eq : lift₀₁ ≫ ((Over.pullback f₀).map αOver.hom).left =
            Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ lift₀₂ := by
          apply pullback.hom_ext
          · have hL1 : (lift₀₁ ≫ ((Over.pullback f₀).map αOver.hom).left) ≫
                  pullback.fst (pullback.snd V₂.hom i₂₀) f₀ =
                (Spec.map (CommRingCat.ofHom eS₀_1.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                      (B := R₀ ⊗[R₁] B₁)).toRingHom) ≫
                  Spec.map (CommRingCat.ofHom θ.symm.toRingHom)) ≫
                  pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w := by
              have hf1 : ((Over.pullback f₀).map αOver.hom).left ≫
                    pullback.fst (pullback.snd V₂.hom i₂₀) f₀ =
                  pullback.fst (pullback.snd V₁.hom i₁₀) f₀ ≫ αL.hom :=
                pullback.lift_fst _ _ _
              refine ((Category.assoc _ _ _).trans (congrArg (lift₀₁ ≫ ·) hf1)).trans ?_
              refine ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ αL.hom) (pullback.lift_fst _ _ _))).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
                (congrArg (_ ≫ ·) hθ_compat))).trans ?_
              simp only [Category.assoc]
            have hR1 : (Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ lift₀₂) ≫
                  pullback.fst (pullback.snd V₂.hom i₂₀) f₀ =
                (Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom eS₀_2.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeRight (R := R₀) (A := S₀)
                      (B := R₀ ⊗[R₂] B₂)).toRingHom)) ≫
                  pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w := by
              refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                (pullback.lift_fst _ _ _))).trans ?_
              simp only [Category.assoc]
            refine hL1.trans (Eq.trans ?_ hR1.symm)
            rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
            refine congrArg (· ≫ pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w)
              (congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_))
            apply CommRingCat.hom_ext
            apply RingHom.ext
            intro x
            refine TensorProduct.inductionOn x (fun r₀ b₂ ↦ ?_) (fun u v hu hv ↦ by
              simp only [map_add, hu, hv])
            change eS₀_1.symm ((1 : S₀) ⊗ₜ[R₀] θ.symm (r₀ ⊗ₜ[R₂] b₂)) =
              θS₀.symm (eS₀_2.symm ((1 : S₀) ⊗ₜ[R₀] (r₀ ⊗ₜ[R₂] b₂)))
            dsimp only [θS₀]
            rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm eS₀_2,
              AlgEquiv.apply_symm_apply, ← Algebra.TensorProduct.congr_symm,
              Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
            rfl
          · have hL1 : (lift₀₁ ≫ ((Over.pullback f₀).map αOver.hom).left) ≫
                  pullback.snd (pullback.snd V₂.hom i₂₀) f₀ =
                Spec.map (CommRingCat.ofHom
                  (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
                    (A := S₀) (B := B₁)).toRingHom) :=
              ((Category.assoc _ _ _).trans (congrArg (lift₀₁ ≫ ·) (pullback.lift_snd _ _ _))).trans
                (pullback.lift_snd _ _ _)
            have hR1 : (Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ lift₀₂) ≫
                  pullback.snd (pullback.snd V₂.hom i₂₀) f₀ =
                Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂)
                      (A := S₀) (B := B₂)).toRingHom) :=
              (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
            refine hL1.trans (Eq.trans ?_ hR1.symm)
            rw [← Spec.map_comp]
            refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
            apply CommRingCat.hom_ext; ext s₀
            exact (θS₀.symm.commutes s₀).symm
        refine hlift₀₁_γ₁.symm.trans ?_
        refine (congrArg (lift₀₁ ≫ ·) hαL_γ.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
        refine (congrArg (· ≫ γ₂L.hom) hlift_eq).trans ((Category.assoc _ _ _).trans ?_)
        exact congrArg (Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ ·) hlift₀₂_γ₂
      -- Deduce the ring equality `θS₀ (base₁ (φ₁ (mk c))) = base₂ (φ₂ (mk c))` for all `c : C`.
      have hring_compat : ∀ c : C,
          θS₀ (base₁ (φ₁_cat.hom (Ideal.Quotient.mk JC₁ c))) =
            base₂ (φ₂_cat.hom (Ideal.Quotient.mk JC₂ c)) := by
        have h1 : j₀₁ ≫ c₁₀ = Spec.map (CommRingCat.ofHom base₁) ≫ Spec.map φ₁_cat := by
          rw [hφ₁]; dsimp only [j₀₁]; rw [Category.assoc, hpb_C₁.isoPullback_inv_fst,
            pullback.lift_fst]
        have h2 : j₀₂ ≫ c₂₀ = Spec.map (CommRingCat.ofHom base₂) ≫ Spec.map φ₂_cat := by
          rw [hφ₂]; dsimp only [j₀₂]; rw [Category.assoc, hpb_C₂.isoPullback_inv_fst,
            pullback.lift_fst]
        have hC_eq :
            Spec.map (CommRingCat.ofHom base₁) ≫ Spec.map φ₁_cat ≫
              Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁)) =
            Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫
              Spec.map (CommRingCat.ofHom base₂) ≫ Spec.map φ₂_cat ≫
              Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₂)) := by
          have hc1 : c₁₀ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁)) = iC₀ := by
            dsimp only [c₁₀, iC₀]; rw [← Spec.map_comp]; rfl
          have hc2 : c₂₀ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₂)) = iC₀ := by
            dsimp only [c₂₀, iC₀]; rw [← Spec.map_comp]; rfl
          calc Spec.map (CommRingCat.ofHom base₁) ≫ Spec.map φ₁_cat ≫
                  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁))
              = (Spec.map (CommRingCat.ofHom base₁) ≫ Spec.map φ₁_cat) ≫
                  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁)) :=
                (Category.assoc _ _ _).symm
            _ = (j₀₁ ≫ c₁₀) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁)) := by
                rw [← h1]
            _ = j₀₁ ≫ iC₀ := by rw [Category.assoc, hc1]
            _ = Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ (j₀₂ ≫ iC₀) := by
                rw [hj₀_compat, Category.assoc]
            _ = Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫
                  ((j₀₂ ≫ c₂₀) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₂))) :=
                congrArg (Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫ ·)
                  ((congrArg (j₀₂ ≫ ·) hc2.symm).trans (Category.assoc _ _ _).symm)
            _ = Spec.map (CommRingCat.ofHom θS₀.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom base₂) ≫ Spec.map φ₂_cat ≫
                  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₂)) := by
                rw [h2, Category.assoc]
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
          ← Spec.map_comp] at hC_eq
        have hhom := Quiver.Hom.op_inj (Scheme.Spec.map_injective hC_eq)
        intro c
        have hc := ConcreteCategory.congr_hom hhom c
        change base₁ (φ₁_cat.hom (Ideal.Quotient.mk JC₁ c)) =
          θS₀.symm (base₂ (φ₂_cat.hom (Ideal.Quotient.mk JC₂ c))) at hc
        rw [hc, AlgEquiv.apply_symm_apply]
      have hφ₁_S : ∀ s : S, φ₁_cat.hom (Ideal.Quotient.mk JC₁ (algebraMap S C s)) =
          Ideal.Quotient.mk J₁ s ⊗ₜ[R₁] (1 : B₁) := by
        have hring : CommRingCat.ofHom (algebraMap S₁ C₁) ≫ φ₁_cat =
            CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeft
                (R := R₁) (S := R₁) (A := S₁) (B := B₁)).toRingHom :=
          Quiver.Hom.op_inj (Scheme.Spec.map_injective (by
            change Spec.map (CommRingCat.ofHom (algebraMap S₁ C₁) ≫ φ₁_cat) = Spec.map _
            rw [Spec.map_comp, hφ₁]; exact hj₁_w))
        intro s
        exact ConcreteCategory.congr_hom hring (Ideal.Quotient.mk J₁ s)
      have hφ₂_S : ∀ s : S, φ₂_cat.hom (Ideal.Quotient.mk JC₂ (algebraMap S C s)) =
          Ideal.Quotient.mk J₂ s ⊗ₜ[R₂] (1 : B₂) := by
        have hring : CommRingCat.ofHom (algebraMap S₂ C₂) ≫ φ₂_cat =
            CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeft
                (R := R₂) (S := R₂) (A := S₂) (B := B₂)).toRingHom :=
          Quiver.Hom.op_inj (Scheme.Spec.map_injective (by
            change Spec.map (CommRingCat.ofHom (algebraMap S₂ C₂) ≫ φ₂_cat) = Spec.map _
            rw [Spec.map_comp, hφ₂]; exact hj₂_w))
        intro s
        exact ConcreteCategory.congr_hom hring (Ideal.Quotient.mk J₂ s)
      -- Assemble `ψ : C →ₐ[S] S ⊗[R] B` and open immersion `j = Spec(ψ)`.
      let eD₂ : (S₂ ⊗[S] (S ⊗[R] B)) ≃ₐ[S₂] (S₂ ⊗[R₂] B₂) :=
        (Algebra.TensorProduct.cancelBaseChange R S S₂ S₂ B).trans
          ((Algebra.TensorProduct.cancelBaseChange R R₂ S₂ S₂ B).symm.trans
            (Algebra.TensorProduct.congr AlgEquiv.refl e₂))
      obtain ⟨ψ, hψ₁, hψ₂⟩ := nondomain_build_glue_hom
        (R := R) (S := S) (C := C) (B := B) (B₁ := B₁) (B₂ := B₂)
        (I₁ := I₁) (I₂ := I₂) (I₀ := I₀) (J₁ := J₁) (J₂ := J₂) (J₀ := J₀)
        (JC₁ := JC₁) (JC₂ := JC₂)
        hJ₁₂_inf hJ₀_sup e₁ e₂ θ hθ_B φ₁_cat φ₂_cat hφ₁_S hφ₂_S hring_compat
      let j : Spec (.of (S ⊗[R] B)) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
      have _ : IsOpenImmersion j := nondomain_glue_isOpenImmersion habS hJ₁_span hJ₂_span
        eD₁.toRingEquiv eD₂.toRingEquiv ψ φ₁_cat φ₂_cat
        (hφ₁.symm ▸ hj₁_open) (hφ₂.symm ▸ hj₂_open) hψ₁ hψ₂
      have hj_w : j ≫ Spec.map fC = Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] B))) := by
        dsimp only [j]; rw [← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext s; exact ψ.commutes s
      -- Show `w ∈ j.opensRange` by tracing `w₀` through `pbLiftTensor` on `B₁`.
      have hw_j : w ∈ j.opensRange := by
        obtain ⟨z₀, hz₀⟩ := hv₀₁_B₁
        have hv₁_k₁ : pullback.fst V₁.hom i₁₀ v₀₁ ∈ Set.range k₁.base := by
          have : v₀₁ ∈ Set.range (pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w).base := ⟨z₀, hz₀⟩
          rw [range_pbLiftTensor] at this
          exact this
        let w₁ : Spec (.of C₁) := c₁₀ w₀
        have hw₁_pb : eV₁L.inv w₁ ∈
            Set.range (pbLiftTensor (R₀ := S₁) V₁.hom k₁ hk₁_w).base := by
          rw [range_pbLiftTensor]
          have hfst_eq :
              pullback.fst V₁.hom f₁ (eV₁L.inv w₁) = pullback.fst V₁.hom i₁₀ v₀₁ := by
            have hγ₁_fst : γ₁L.hom ≫ (c₁₀ ≫ eV₁L.inv) ≫ pullback.fst V₁.hom f₁ =
                pullback.fst (pullback.snd V₁.hom i₁₀) f₀ ≫ pullback.fst V₁.hom i₁₀ :=
              doubleBaseChangeSquareLeftIso_hom_fst hsq₁ V₁ hpb_C₁ eV₁
            have hpt := congrArg (fun m ↦ m (γ₁L.inv w₀)) hγ₁_fst
            change pullback.fst V₁.hom f₁ (eV₁L.inv (c₁₀ ((γ₁L.inv ≫ γ₁L.hom) w₀))) =
              pullback.fst V₁.hom i₁₀ v₀₁ at hpt
            rw [Iso.inv_hom_id] at hpt
            exact hpt
          change pullback.fst V₁.hom f₁ (eV₁L.inv w₁) ∈ Set.range k₁.base
          rw [hfst_eq]; exact hv₁_k₁
        obtain ⟨y₁, hy₁⟩ := hw₁_pb
        have hj₁_y₁ : j₁ y₁ = w₁ := by
          dsimp only [j₁]
          change eV₁L.hom (pbLiftTensor (R₀ := S₁) V₁.hom k₁ hk₁_w y₁) = w₁
          rw [hy₁]
          change (eV₁L.inv ≫ eV₁L.hom) w₁ = w₁
          rw [Iso.inv_hom_id]; rfl
        let iD₁ : Spec (.of (S₁ ⊗[R₁] B₁)) ⟶ Spec (.of (S ⊗[R] B)) :=
          Spec.map (CommRingCat.ofHom (eD₁.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := S) (A := S₁) (B := S ⊗[R] B)).toRingHom))
        have hiD₁_j : iD₁ ≫ j = j₁ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁)) := by
          rw [← hφ₁]; dsimp only [iD₁, j]
          rw [← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; ext c
          change eD₁ (Algebra.TensorProduct.includeRight (R := S) (A := S₁) (B := S ⊗[R] B) (ψ c)) =
            φ₁_cat.hom (Ideal.Quotient.mk JC₁ c)
          rw [hψ₁ c, AlgEquiv.apply_symm_apply]
        refine ⟨iD₁ y₁, ?_⟩
        change (iD₁ ≫ j) y₁ = w
        rw [hiD₁_j]
        change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁))) (j₁ y₁) = w
        rw [hj₁_y₁]
        have hc1 : c₁₀ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁)) = iC₀ := by
          dsimp only [c₁₀, iC₀]; rw [← Spec.map_comp]; rfl
        change (c₁₀ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC₁))) w₀ = w
        rw [hc1, hiC₀_w₀]
      exact local_lift_of_openImmersion_algEquiv (R := R) (T := S) (Spec.map fC) j hj_w
        AlgEquiv.refl w hw_j
    · -- Case 2: `b ∉ r_pt.asIdeal`. Use IH on `R ⧸ I₁`.
      exact local_lift_away_of_mul_eq_zero (mul_comm a b ▸ hab) hEss₁ w hb_mem
  · -- Case 1: `a ∉ r_pt.asIdeal`. Use IH on `R ⧸ I₂`.
    exact local_lift_away_of_mul_eq_zero hab hEss₂ w ha_mem

end NonDomainSplitting

/-! ### 4. Noetherian Induction and Full Global Assembly -/

section NoetherianInductionAndMain

/-- Transfer essential surjectivity of `smallEtaleBaseChange` across base ring isomorphisms. -/
private lemma essSurj_smallEtaleBaseChange_Spec_of_ringEquiv
    {R₁ R₂ S : Type u} [CommRing R₁] [CommRing R₂] [CommRing S]
    [Algebra R₁ S] [Algebra R₂ S] (e : R₁ ≃+* R₂)
    (he : ∀ r₁ : R₁, algebraMap R₂ S (e r₁) = algebraMap R₁ S r₁)
    (hEss : (Spec.map (CommRingCat.ofHom (algebraMap R₂ S))).smallEtaleBaseChange.EssSurj) :
    (Spec.map (CommRingCat.ofHom (algebraMap R₁ S))).smallEtaleBaseChange.EssSurj := by
  let f₁ : Spec (.of S) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ S))
  let f₂ : Spec (.of S) ⟶ Spec (.of R₂) := Spec.map (CommRingCat.ofHom (algebraMap R₂ S))
  let g : Spec (.of R₂) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom e.toRingHom)
  have _ : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have _ : IsIso g := Functor.map_isIso Scheme.Spec (CommRingCat.ofHom e.toRingHom).op
  have _ : g.smallEtaleBaseChange.EssSurj := essSurj_smallEtaleBaseChange_of_iso g
  have hcomp : f₂ ≫ g = f₁ := by
    dsimp only [f₁, f₂, g]; rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext r₁; exact he r₁
  change f₁.smallEtaleBaseChange.EssSurj
  rw [← hcomp]
  exact essSurj_smallEtaleBaseChange_comp f₂ g

/-- Transfer a finite universal homeomorphism along a ring isomorphism `e : R₁ ≃+* R₂`. -/
private lemma essSurj_smallEtaleBaseChange_Spec_of_ringEquiv_pullback
    {R₁ R₂ S : Type u} [CommRing R₁] [CommRing R₂] [CommRing S]
    [Algebra R₂ S] [Module.Finite R₂ S]
    [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₂ S)))]
    (e : R₁ ≃+* R₂)
    (hEss : ∀ [Algebra R₁ S] [Module.Finite R₁ S]
      [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₁ S)))],
      (Spec.map (CommRingCat.ofHom (algebraMap R₁ S))).smallEtaleBaseChange.EssSurj) :
    (Spec.map (CommRingCat.ofHom (algebraMap R₂ S))).smallEtaleBaseChange.EssSurj := by
  let _ : Algebra R₁ S := ((algebraMap R₂ S).comp e.toRingHom).toAlgebra
  have _ : Module.Finite R₁ S := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R₂) (M := S)
    refine Module.finite_def.mpr ⟨G, eq_top_iff.mpr fun s _ ↦ ?_⟩
    have hs : s ∈ Submodule.span R₂ (G : Set S) := hG.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun g hg ↦ Submodule.subset_span hg)
      (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun r x _ hx ↦ ?_) hs
    obtain ⟨r', rfl⟩ := e.surjective r
    have hsmul : e r' • x = r' • x := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [hsmul]; exact Submodule.smul_mem _ r' hx
  have _ : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₁ S))) := by
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R₂ S)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) =
        Spec.map (CommRingCat.ofHom (algebraMap R₁ S)) := by rw [← Spec.map_comp]; rfl
    have _ : IsIso (CommRingCat.ofHom e.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
    have _ : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
      Functor.map_isIso Scheme.Spec (CommRingCat.ofHom e.toRingHom).op
    rw [← hcomp]; infer_instance
  exact essSurj_smallEtaleBaseChange_Spec_of_ringEquiv e.symm
    (fun r ↦ by change algebraMap R₂ S (e (e.symm r)) = algebraMap R₂ S r; rw [e.apply_symm_apply])
    hEss

/-- **Noetherian finite case**: for every finite injective universal homeomorphism `R ↪ S` between
reduced Noetherian rings, `(Spec.map (algebraMap R S)).smallEtaleBaseChange.EssSurj` holds. -/
private theorem essSurj_smallEtaleBaseChange_Spec_of_noetherian_finite
    (R S : Type u) [CommRing R] [CommRing S] [IsNoetherianRing R]
    [Algebra R S] [Module.Finite R S]
    (_hinj : Function.Injective (algebraMap R S))
    (huh : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).smallEtaleBaseChange.EssSurj := by
  -- Prove by well-founded Noetherian induction on `I : Ideal R` for ALL finite UH over `R ⧸ I`.
  have hInd : ∀ I : Ideal R,
      ∀ (S' : Type u) [CommRing S'] [Algebra (R ⧸ I) S'] [Module.Finite (R ⧸ I) S']
        [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S')))],
        (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S'))).smallEtaleBaseChange.EssSurj := by
    intro I
    refine (IsNoetherian.wellFoundedGT (R := R) (M := R)).induction
      (motive := fun I ↦ ∀ (S' : Type u) [CommRing S'] [Algebra (R ⧸ I) S']
        [Module.Finite (R ⧸ I) S']
        [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S')))],
        (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S'))).smallEtaleBaseChange.EssSurj)
      I fun I hIH ↦ ?_
    intro S' _ _ _ _
    -- Step 1: Pass to reduced quotients `R̄ = (R ⧸ I) ⧸ nilradical` and `S̄ = S' ⧸ nilradical`.
    let R₁ := R ⧸ I
    let φ : CommRingCat.of R₁ ⟶ CommRingCat.of S' := CommRingCat.ofHom (algebraMap R₁ S')
    refine essSurj_smallEtaleBaseChange_Spec_of_quotient_nilradical φ ?_
    let Rbar := R₁ ⧸ _root_.nilradical R₁
    let Sbar := S' ⧸ _root_.nilradical S'
    let φ_red_hom : Rbar →+* Sbar :=
      Ideal.quotientMap (_root_.nilradical S') (algebraMap R₁ S')
        (nilradical_le_comap (algebraMap R₁ S'))
    let _ : Algebra Rbar Sbar := φ_red_hom.toAlgebra
    obtain ⟨huh_bar, hinj_bar⟩ := isUniversalHomeomorphism_Spec_quotient_nilradical φ
    have hred_Rbar : _root_.IsReduced Rbar :=
      (Ideal.isRadical_iff_quotient_reduced (_root_.nilradical R₁)).mp (Ideal.radical_isRadical ⊥)
    have hred_Sbar : _root_.IsReduced Sbar :=
      (Ideal.isRadical_iff_quotient_reduced (_root_.nilradical S')).mp (Ideal.radical_isRadical ⊥)
    have _ : Module.Finite Rbar Sbar := by
      have _ : IsScalarTower R₁ Rbar Sbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : Module.Finite R₁ Sbar :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ R₁ (_root_.nilradical S')).toLinearMap
          Ideal.Quotient.mk_surjective
      exact Module.Finite.of_restrictScalars_finite R₁ Rbar Sbar
    -- Step 2: Shift the induction hypothesis to all nonzero ideals `K ≠ ⊥` of `Rbar`.
    have hIH_bar : ∀ (K : Ideal Rbar), K ≠ ⊥ → ∀ (T' : Type u) [CommRing T']
        [Algebra (Rbar ⧸ K) T'] [Module.Finite (Rbar ⧸ K) T']
        [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap (Rbar ⧸ K) T')))],
        (Spec.map (CommRingCat.ofHom (algebraMap (Rbar ⧸ K) T'))).smallEtaleBaseChange.EssSurj := by
      intro K hK_ne T' _ _ _ _
      let q_tot : R →+* (Rbar ⧸ K) :=
        (Ideal.Quotient.mk K).comp
          ((Ideal.Quotient.mk (_root_.nilradical R₁)).comp (Ideal.Quotient.mk I))
      have hq_surj : Function.Surjective q_tot :=
        Ideal.Quotient.mk_surjective.comp
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      let I' : Ideal R := RingHom.ker q_tot
      have hI_lt : I < I' := by
        refine lt_of_le_of_ne ?_ ?_
        · intro r hr
          change Ideal.Quotient.mk K (Ideal.Quotient.mk (_root_.nilradical R₁)
            (Ideal.Quotient.mk I r)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, map_zero]
        · intro heq
          apply hK_ne
          apply le_antisymm _ bot_le
          intro x hx
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hr_ker : r ∈ I' := by
            change Ideal.Quotient.mk K (Ideal.Quotient.mk (_root_.nilradical R₁)
              (Ideal.Quotient.mk I r)) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
          rw [← heq] at hr_ker
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr_ker, map_zero]
          exact Ideal.zero_mem _
      exact essSurj_smallEtaleBaseChange_Spec_of_ringEquiv_pullback
        (RingHom.quotientKerEquivOfSurjective hq_surj) (hIH I' hI_lt T')
    -- Step 3: Split into subsingleton, domain, and reduced non-domain cases on `Rbar`.
    by_cases hnt : Nontrivial Rbar
    · by_cases hdom : IsDomain Rbar
      · have _ : IsDomain Sbar := isDomain_of_reduced_uh_domain huh_bar
        exact essSurj_smallEtaleBaseChange_Spec_of_domain hinj_bar huh_bar hIH_bar
      · exact essSurj_smallEtaleBaseChange_Spec_of_nondomain hdom hinj_bar huh_bar hIH_bar
    · have _ : Subsingleton Rbar := not_nontrivial_iff_subsingleton.mp hnt
      have _ : Subsingleton Sbar := subsingleton_of_zero_eq_one (by
        have h01 : (0 : Rbar) = 1 := Subsingleton.elim 0 1
        simpa using congrArg (algebraMap Rbar Sbar) h01)
      have _ : IsIso (CommRingCat.ofHom (algebraMap Rbar Sbar)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr
          ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
      have _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap Rbar Sbar))) :=
        Functor.map_isIso Scheme.Spec (CommRingCat.ofHom (algebraMap Rbar Sbar)).op
      exact essSurj_smallEtaleBaseChange_of_iso _
  -- Specialize `hInd` to `I = ⊥` via `RingEquiv.quotientBot R : R ⧸ ⊥ ≃+* R`.
  exact essSurj_smallEtaleBaseChange_Spec_of_ringEquiv_pullback (RingEquiv.quotientBot R)
    (hInd ⊥ S)

/-- **Grothendieck Topological Invariance of the Small Étale Site (pure-proof in Lean with standard
axioms)**:
for every universal homeomorphism `f : X ⟶ Y`, `f.smallEtaleBaseChange` is essentially
surjective. -/
public theorem essSurj_smallEtaleBaseChange_of_isUniversalHomeomorphism_proof
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f] :
    f.smallEtaleBaseChange.EssSurj := by
  refine essSurj_smallEtaleBaseChange_of_forall_Spec (fun R S φ _ ↦ ?_) f
  refine essSurj_smallEtaleBaseChange_Spec_of_quotient_nilradical φ ?_
  obtain ⟨huh_red, hinj_red⟩ := isUniversalHomeomorphism_Spec_quotient_nilradical φ
  let Rbar := R ⧸ _root_.nilradical R
  let Sbar := S ⧸ _root_.nilradical S
  let φ_red_hom : Rbar →+* Sbar :=
    Ideal.quotientMap (_root_.nilradical S) φ.hom (nilradical_le_comap φ.hom)
  let _ : Algebra Rbar Sbar := φ_red_hom.toAlgebra
  have _ : _root_.IsReduced Rbar :=
    (Ideal.isRadical_iff_quotient_reduced (_root_.nilradical R)).mp (Ideal.radical_isRadical ⊥)
  have _ : _root_.IsReduced Sbar :=
    (Ideal.isRadical_iff_quotient_reduced (_root_.nilradical S)).mp (Ideal.radical_isRadical ⊥)
  exact essSurj_smallEtaleBaseChange_Spec_of_forall_noetherian_finite
    (fun R₀ S₀ _ _ _ _ _ _ _ hinj₀ huh₀ ↦
      essSurj_smallEtaleBaseChange_Spec_of_noetherian_finite R₀ S₀ hinj₀ huh₀)
    hinj_red huh_red

end NoetherianInductionAndMain

end AlgebraicGeometry.Scheme.Hom
