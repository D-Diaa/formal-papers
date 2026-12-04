/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import PaperLib.AlgebraicGeometry.Sites.ZariskiComparison

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Slice Restriction of Sheaves and Cohomology Localization

For a scheme `X` and an étale `X`-scheme `U = (U₀ ⟶ X)`, this module defines slice restriction
of small étale and small Nisnevich sheaves along `etaleLocalizationEquiv U : U.left.Etale ≌ Over U`,
establishes exact abelian sheafification, Grothendieck abelian sheaf categories, and exact
localization adjunctions on the localized `Over U` sites, and identifies the cohomology presheaf
`H^n(U, F)` with global slice cohomology `H^n((U₀)_ét, F|_{U₀})` (together with Nisnevich and
open-subscheme analogues). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace PaperLib.AlgebraicGeometry.Cohomology`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleSliceRestrict`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichSliceRestrict`: restriction of sheaves on
  `X.smallEtaleTopology` and `X.smallNisnevichTopology` to `U.left`.
* `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleCohomologyPresheafIsoSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichCohomologyPresheafIsoSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleH'IsoSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichH'IsoSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleH'AddEquivSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichH'AddEquivSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleH'OpensAddEquivSliceH`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichH'OpensAddEquivSliceH`:
  cohomology localization identifications and open-subscheme specializations.

## Main results

* `PaperLib.AlgebraicGeometry.Cohomology.instHasSheafifySmallEtaleTopologyOver`,
  `PaperLib.AlgebraicGeometry.Cohomology.instHasSheafifySmallNisnevichTopologyOver`,
  `PaperLib.AlgebraicGeometry.Cohomology.instAbelianSheafSmallEtaleTopologyOver`,
  `PaperLib.AlgebraicGeometry.Cohomology.instAbelianSheafSmallNisnevichTopologyOver`,
  `PaperLib.AlgebraicGeometry.Cohomology.instIsGrothendieckAbelianSheafSmallEtaleTopologyOver`,
  `PaperLib.AlgebraicGeometry.Cohomology.instIsGrothendieckAbelianSheafSmallNisnevichTopologyOver`:
  sheafification and Grothendieck abelian structure on localized slice sites.
* `PaperLib.AlgebraicGeometry.Cohomology.instPreservesFiniteColimitsOverPullbackSmallEtaleTopology`,
  `instPreservesFiniteColimitsOverPullbackSmallNisnevichTopology`,
  `PaperLib.AlgebraicGeometry.Cohomology.instIsRightAdjointOverPullbackSmallEtaleTopology`,
  `PaperLib.AlgebraicGeometry.Cohomology.instIsRightAdjointOverPullbackSmallNisnevichTopology`,
  `instPreservesFiniteLimitsOverForgetSheafPullbackSmallEtaleTopology`,
  `instPreservesFiniteLimitsOverForgetSheafPullbackSmallNisnevichTopology`
  (in `PaperLib.AlgebraicGeometry.Cohomology`): exactness of localization pullback and
  extension-by-zero along `Over.forget U`.
* `PaperLib.AlgebraicGeometry.Cohomology.smallEtaleH'AddEquivSliceH_naturality`,
  `PaperLib.AlgebraicGeometry.Cohomology.smallNisnevichH'AddEquivSliceH_naturality`:
  naturality of the cohomology localization equivalences in the coefficient sheaf.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale
  des schémas (SGA 4), Tome 1: Exposés I à IV*][sga-4-tome-1], 2e éd. (1972), Lecture Notes in
  Mathematics 269, Springer, Cham, Exposés III–IV, doi:10.1007/BFb0081551, Zbl 0234.00007.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 16–18, doi:10.1007/3-540-27950-4.
* [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes*][goertz-wedhorn-2]
  (2023), Springer Studium Mathematik -- Master, Springer Spektrum, Wiesbaden, Ch. 21,
  doi:10.1007/978-3-658-43031-3, ISBN 978-3-658-43031-3.

## Tags

étale cohomology, Nisnevich cohomology, slice localization, sheafification, Grothendieck abelian
-/

public section

open CategoryTheory Limits Opposite
open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u w u'

namespace PaperLib.AlgebraicGeometry.Cohomology

noncomputable section

section SliceRestrict

variable (X : Scheme.{u}) (U : X.Etale)

private lemma sliceRestrict_comp_sheafToPresheaf_eq {J : GrothendieckTopology X.Etale}
    {K : GrothendieckTopology U.left.Etale} {A : Type u'} [Category.{w} A]
    {e : Sheaf K A ≌ Sheaf (J.over U) A}
    [(X.etaleLocalizationEquiv U).inverse.IsDenseSubsite (J.over U) K]
    (he : e = (X.etaleLocalizationEquiv U).sheafCongr K (J.over U) A) :
    (J.overPullback A U ⋙ e.inverse) ⋙ sheafToPresheaf K A =
      sheafToPresheaf J A ⋙ (Functor.whiskeringLeft U.left.Etaleᵒᵖ X.Etaleᵒᵖ A).obj
        (X.etaleLocalizationFunctor U ⋙ CategoryTheory.Over.forget U).op := by
  subst he
  have h1 : ((X.etaleLocalizationEquiv U).sheafCongr K (J.over U) A).inverse ⋙ sheafToPresheaf K A =
      sheafToPresheaf (J.over U) A ⋙
        (Functor.whiskeringLeft U.left.Etaleᵒᵖ (CategoryTheory.Over U)ᵒᵖ A).obj
          (X.etaleLocalizationEquiv U).functor.op := rfl
  rw [Functor.assoc, h1, X.etaleLocalizationEquiv_functor]; rfl

private lemma sliceRestrict_obj_map_of_eq {J : GrothendieckTopology X.Etale}
    {K : GrothendieckTopology U.left.Etale} {A : Type u'} [Category.{w} A]
    {S : Sheaf J A ⥤ Sheaf K A} (hS : S ⋙ sheafToPresheaf K A = sheafToPresheaf J A ⋙
      (Functor.whiskeringLeft U.left.Etaleᵒᵖ X.Etaleᵒᵖ A).obj
        (X.etaleLocalizationFunctor U ⋙ CategoryTheory.Over.forget U).op)
    (F : Sheaf J A) {V₁ V₂ : U.left.Etaleᵒᵖ} (φ : V₁ ⟶ V₂)
    (h₁ : (S.obj F).obj.obj V₁ = F.obj.obj (op (Scheme.Etale.mk (V₁.unop.hom ≫ U.hom))))
    (h₂ : (S.obj F).obj.obj V₂ = F.obj.obj (op (Scheme.Etale.mk (V₂.unop.hom ≫ U.hom)))) :
    (S.obj F).obj.map φ = eqToHom h₁ ≫
      F.obj.map (((X.etaleLocalizationFunctor U).map φ.unop).left).op ≫ eqToHom h₂.symm := by
  let I := eqToIso hS
  have ha₁ : (I.hom.app F).app V₁ = eqToHom h₁ := by
    simp only [I, eqToIso.hom, eqToHom_app]; rfl
  have ha₂ : (I.inv.app F).app V₂ = eqToHom h₂.symm := by
    simp only [I, eqToIso.inv, eqToHom_app]; rfl
  have hinv : (I.hom.app F).app V₂ ≫ (I.inv.app F).app V₂ = 𝟙 _ :=
    congr($(I.hom_inv_id).app F |>.app V₂)
  refine (Category.comp_id _).symm.trans ((congrArg ((S.obj F).obj.map φ ≫ ·) hinv.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (I.inv.app F).app V₂) ((I.hom.app F).naturality φ)).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (· ≫ _) ha₁).trans (congrArg (eqToHom h₁ ≫ ·) (congrArg (_ ≫ ·) ha₂)))

private lemma sliceRestrict_map_hom_app_of_eq {J : GrothendieckTopology X.Etale}
    {K : GrothendieckTopology U.left.Etale} {A : Type u'} [Category.{w} A]
    {S : Sheaf J A ⥤ Sheaf K A} (hS : S ⋙ sheafToPresheaf K A = sheafToPresheaf J A ⋙
      (Functor.whiskeringLeft U.left.Etaleᵒᵖ X.Etaleᵒᵖ A).obj
        (X.etaleLocalizationFunctor U ⋙ CategoryTheory.Over.forget U).op)
    {F G : Sheaf J A} (η : F ⟶ G) (V : U.left.Etaleᵒᵖ)
    (hF : (S.obj F).obj.obj V = F.obj.obj (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom))))
    (hG : (S.obj G).obj.obj V = G.obj.obj (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom)))) :
    (S.map η).hom.app V =
      eqToHom hF ≫ η.hom.app (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom))) ≫ eqToHom hG.symm := by
  let I := eqToIso hS
  have haF : (I.hom.app F).app V = eqToHom hF := by
    simp only [I, eqToIso.hom, eqToHom_app]; rfl
  have haG : (I.inv.app G).app V = eqToHom hG.symm := by
    simp only [I, eqToIso.inv, eqToHom_app]; rfl
  have hinv : (I.hom.app G).app V ≫ (I.inv.app G).app V = 𝟙 _ :=
    congr($(I.hom_inv_id).app G |>.app V)
  refine (Category.comp_id _).symm.trans ((congrArg ((S.map η).hom.app V ≫ ·) hinv.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (I.inv.app G).app V) (congr($(I.hom.naturality η).app V))).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (· ≫ _) haF).trans (congrArg (eqToHom hF ≫ ·) (congrArg (_ ≫ ·) haG)))

/-- Restricts `A`-valued sheaves on `X.smallEtaleTopology` to `U.left.smallEtaleTopology`. -/
@[expose] def smallEtaleSliceRestrict (A : Type u') [Category.{w} A] :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf U.left.smallEtaleTopology A :=
  X.smallEtaleTopology.overPullback A U ⋙ (X.etaleSliceSheafEquiv U A).inverse

/-- Definitional expansion of `smallEtaleSliceRestrict`. -/
theorem smallEtaleSliceRestrict_def (A : Type u') [Category.{w} A] :
    smallEtaleSliceRestrict X U A =
      X.smallEtaleTopology.overPullback A U ⋙ (X.etaleSliceSheafEquiv U A).inverse := rfl

/-- Evaluates `(smallEtaleSliceRestrict X U A).obj F` at `V : U.left.Etaleᵒᵖ` as `F` evaluated at
`V.unop.hom ≫ U.hom`. -/
@[simp, grind =] lemma smallEtaleSliceRestrict_obj_obj {A : Type u'} [Category.{w} A]
    (F : Sheaf X.smallEtaleTopology A) (V : U.left.Etaleᵒᵖ) :
    ((smallEtaleSliceRestrict X U A).obj F).obj.obj V =
      F.obj.obj (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom))) :=
  (X.etaleSliceSheafEquiv_inverse_obj_obj U A _ V).trans rfl

/-- Restriction maps of `(smallEtaleSliceRestrict X U A).obj F` agree with those of `F` along
`X.etaleLocalizationFunctor U`, up to `eqToHom`. -/
@[simp, grind =] lemma smallEtaleSliceRestrict_obj_map {A : Type u'} [Category.{w} A]
    (F : Sheaf X.smallEtaleTopology A) {V₁ V₂ : U.left.Etaleᵒᵖ} (φ : V₁ ⟶ V₂) :
    ((smallEtaleSliceRestrict X U A).obj F).obj.map φ =
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F V₁) ≫
        F.obj.map (((X.etaleLocalizationFunctor U).map φ.unop).left).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U F V₂).symm :=
  sliceRestrict_obj_map_of_eq (S := smallEtaleSliceRestrict X U A) X U
    (sliceRestrict_comp_sheafToPresheaf_eq X U (X.etaleSliceSheafEquiv_def U A)) F φ
    (smallEtaleSliceRestrict_obj_obj X U F V₁) (smallEtaleSliceRestrict_obj_obj X U F V₂)

/-- Action of `smallEtaleSliceRestrict` on sheaf morphisms, evaluated at `V : U.left.Etaleᵒᵖ`, up
to `eqToHom`. -/
@[simp, grind =] lemma smallEtaleSliceRestrict_map_hom_app {A : Type u'} [Category.{w} A]
    {F G : Sheaf X.smallEtaleTopology A} (η : F ⟶ G) (V : U.left.Etaleᵒᵖ) :
    ((smallEtaleSliceRestrict X U A).map η).hom.app V =
      eqToHom (smallEtaleSliceRestrict_obj_obj X U F V) ≫
        η.hom.app (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom))) ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj X U G V).symm :=
  sliceRestrict_map_hom_app_of_eq (S := smallEtaleSliceRestrict X U A) X U
    (sliceRestrict_comp_sheafToPresheaf_eq X U (X.etaleSliceSheafEquiv_def U A)) η V
    (smallEtaleSliceRestrict_obj_obj X U F V) (smallEtaleSliceRestrict_obj_obj X U G V)

/-- Restricts `A`-sheaves on `X.smallNisnevichTopology` to `U.left.smallNisnevichTopology`. -/
@[expose] def smallNisnevichSliceRestrict (A : Type u') [Category.{w} A] :
    Sheaf X.smallNisnevichTopology A ⥤ Sheaf U.left.smallNisnevichTopology A :=
  X.smallNisnevichTopology.overPullback A U ⋙ (X.nisnevichSliceSheafEquiv U A).inverse

/-- Definitional expansion of `smallNisnevichSliceRestrict`. -/
theorem smallNisnevichSliceRestrict_def (A : Type u') [Category.{w} A] :
    smallNisnevichSliceRestrict X U A =
      X.smallNisnevichTopology.overPullback A U ⋙ (X.nisnevichSliceSheafEquiv U A).inverse := rfl

/-- Evaluates `(smallNisnevichSliceRestrict X U A).obj F` at `V : U.left.Etaleᵒᵖ` as `F` evaluated
at `V.unop.hom ≫ U.hom`. -/
@[simp, grind =] lemma smallNisnevichSliceRestrict_obj_obj {A : Type u'} [Category.{w} A]
    (F : Sheaf X.smallNisnevichTopology A) (V : U.left.Etaleᵒᵖ) :
    ((smallNisnevichSliceRestrict X U A).obj F).obj.obj V =
      F.obj.obj (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom))) :=
  (X.nisnevichSliceSheafEquiv_inverse_obj_obj U A _ V).trans rfl

/-- Restriction maps of `(smallNisnevichSliceRestrict X U A).obj F` agree with those of `F` along
`X.etaleLocalizationFunctor U`, up to `eqToHom`. -/
@[simp, grind =] lemma smallNisnevichSliceRestrict_obj_map {A : Type u'} [Category.{w} A]
    (F : Sheaf X.smallNisnevichTopology A) {V₁ V₂ : U.left.Etaleᵒᵖ} (φ : V₁ ⟶ V₂) :
    ((smallNisnevichSliceRestrict X U A).obj F).obj.map φ =
      eqToHom (smallNisnevichSliceRestrict_obj_obj X U F V₁) ≫
        F.obj.map (((X.etaleLocalizationFunctor U).map φ.unop).left).op ≫
        eqToHom (smallNisnevichSliceRestrict_obj_obj X U F V₂).symm :=
  sliceRestrict_obj_map_of_eq (S := smallNisnevichSliceRestrict X U A) X U
    (sliceRestrict_comp_sheafToPresheaf_eq X U (X.nisnevichSliceSheafEquiv_def U A)) F φ
    (smallNisnevichSliceRestrict_obj_obj X U F V₁) (smallNisnevichSliceRestrict_obj_obj X U F V₂)

/-- Action of `smallNisnevichSliceRestrict` on sheaf morphisms, evaluated at `V : U.left.Etaleᵒᵖ`,
up to `eqToHom`. -/
@[simp, grind =] lemma smallNisnevichSliceRestrict_map_hom_app {A : Type u'} [Category.{w} A]
    {F G : Sheaf X.smallNisnevichTopology A} (η : F ⟶ G) (V : U.left.Etaleᵒᵖ) :
    ((smallNisnevichSliceRestrict X U A).map η).hom.app V =
      eqToHom (smallNisnevichSliceRestrict_obj_obj X U F V) ≫
        η.hom.app (op (Scheme.Etale.mk (V.unop.hom ≫ U.hom))) ≫
        eqToHom (smallNisnevichSliceRestrict_obj_obj X U G V).symm :=
  sliceRestrict_map_hom_app_of_eq (S := smallNisnevichSliceRestrict X U A) X U
    (sliceRestrict_comp_sheafToPresheaf_eq X U (X.nisnevichSliceSheafEquiv_def U A)) η V
    (smallNisnevichSliceRestrict_obj_obj X U F V) (smallNisnevichSliceRestrict_obj_obj X U G V)

private lemma preservesFiniteColimits_overPullback_of_sliceEquiv {J : GrothendieckTopology X.Etale}
    {K : GrothendieckTopology U.left.Etale} {A : Type u'} [Category.{w} A]
    (e : Sheaf K A ≌ Sheaf (J.over U) A)
    [(X.etaleLocalizationEquiv U).inverse.IsDenseSubsite (J.over U) K]
    [U.hom.smallEtaleBaseChange.IsContinuous J K]
    (he : e = (X.etaleLocalizationEquiv U).sheafCongr K (J.over U) A) :
    PreservesFiniteColimits (J.overPullback A U) := by
  let adj₀ : X.etaleLocalizationFunctor U ⋙ CategoryTheory.Over.forget U ⊣
      U.hom.smallEtaleBaseChange :=
    (CategoryTheory.Over.mapPullbackAdj U.hom).restrictFullyFaithful
      (Scheme.Etale.forgetFullyFaithful U.left) (Scheme.Etale.forgetFullyFaithful X)
      (Iso.refl _) U.hom.smallEtaleBaseChangeCompForgetIso.symm
  let adj₁ : J.overPullback A U ⋙ e.inverse ⊣
      U.hom.smallEtaleBaseChange.sheafPushforwardContinuous A J K :=
    (adj₀.op.whiskerLeft A).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf J A) (fullyFaithfulSheafToPresheaf K A)
      (eqToIso (sliceRestrict_comp_sheafToPresheaf_eq X U he).symm)
      (U.hom.smallEtaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  have := ((adj₁.comp e.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (J.overPullback A U) e.counitIso ≪≫
      Functor.rightUnitor _)).leftAdjoint_preservesColimits.{0, 0}
  infer_instance

/-- Localization `overPullback` on `X.smallEtaleTopology` at `U` preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsOverPullbackSmallEtaleTopology
    (A : Type u') [Category.{w} A] :
    PreservesFiniteColimits (X.smallEtaleTopology.overPullback A U) :=
  have : U.hom.smallEtaleBaseChange.IsContinuous X.smallEtaleTopology U.left.smallEtaleTopology :=
    Scheme.Hom.instIsContinuousSmallEtaleBaseChangeEtale U.hom
  preservesFiniteColimits_overPullback_of_sliceEquiv X U (X.etaleSliceSheafEquiv U A)
    (X.etaleSliceSheafEquiv_def U A)

/-- Localization `overPullback` on `X.smallNisnevichTopology` at `U` preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsOverPullbackSmallNisnevichTopology
    (A : Type u') [Category.{w} A] :
    PreservesFiniteColimits (X.smallNisnevichTopology.overPullback A U) :=
  have : U.hom.smallEtaleBaseChange.IsContinuous X.smallNisnevichTopology
      U.left.smallNisnevichTopology :=
    Scheme.Hom.instIsContinuousSmallEtaleBaseChangeNisnevich U.hom
  preservesFiniteColimits_overPullback_of_sliceEquiv X U (X.nisnevichSliceSheafEquiv U A)
    (X.nisnevichSliceSheafEquiv_def U A)

end SliceRestrict

section OverForgetLan

private def overForgetOpDiscreteFunctor {C : Type*} [Category.{u} C] (U₀ : C) (Z : Cᵒᵖ) :
    Discrete (Z.unop ⟶ U₀) ⥤ CostructuredArrow (CategoryTheory.Over.forget U₀).op Z :=
  Discrete.functor fun h ↦ CostructuredArrow.mk (Y := op (CategoryTheory.Over.mk h)) (𝟙 Z)

private def overForgetOpCostructuredArrowInitial {C : Type*} [Category.{u} C] (U₀ : C) (Z : Cᵒᵖ)
    (X₀ : CostructuredArrow (CategoryTheory.Over.forget U₀).op Z) :
    StructuredArrow X₀ (overForgetOpDiscreteFunctor U₀ Z) :=
  StructuredArrow.mk (Y := Discrete.mk (X₀.hom.unop ≫ X₀.left.unop.hom))
    (CostructuredArrow.homMk
      (CategoryTheory.Over.homMk X₀.hom.unop rfl :
        CategoryTheory.Over.mk (X₀.hom.unop ≫ X₀.left.unop.hom) ⟶ X₀.left.unop).op
      (Category.comp_id _))

private def isInitialOverForgetOpCostructuredArrowInitial {C : Type*} [Category.{u} C] (U₀ : C)
    (Z : Cᵒᵖ) (X₀ : CostructuredArrow (CategoryTheory.Over.forget U₀).op Z) :
    IsInitial (overForgetOpCostructuredArrowInitial U₀ Z X₀) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ StructuredArrow.homMk
      (Discrete.eqToHom (by
        change X₀.hom.unop ≫ X₀.left.unop.hom = Y.right.as
        have hw : X₀.hom.unop = Y.hom.left.unop.left :=
          Quiver.Hom.op_inj (Y.hom.w.symm.trans (Category.comp_id _))
        exact (congrArg (· ≫ X₀.left.unop.hom) hw).trans (CategoryTheory.Over.w Y.hom.left.unop)))
      (by
        -- Step 1: reduce the comma-category triangle to comparing underlying `C`-morphisms.
        rcases Y with ⟨⟨⟩, ⟨h⟩, φ⟩
        have hw : X₀.hom.unop = φ.left.unop.left :=
          Quiver.Hom.op_inj (φ.w.symm.trans (Category.comp_id _))
        have hh : X₀.hom.unop ≫ X₀.left.unop.hom = h :=
          (congrArg (· ≫ X₀.left.unop.hom) hw).trans (CategoryTheory.Over.w φ.left.unop)
        subst hh; apply CostructuredArrow.hom_ext
        -- Step 2: eliminate `Discrete.eqToHom rfl` to identify the left components.
        let d₀ : Discrete (Z.unop ⟶ U₀) := Discrete.mk (X₀.hom.unop ≫ X₀.left.unop.hom)
        let C₀ := (overForgetOpDiscreteFunctor U₀ Z).obj d₀
        let f₀ : X₀.left ⟶ C₀.left := (CategoryTheory.Over.homMk X₀.hom.unop rfl).op
        have hleft :
            ((overForgetOpDiscreteFunctor U₀ Z).map (Discrete.eqToHom rfl : d₀ ⟶ d₀)).left =
              𝟙 C₀.left := congrArg CommaMorphism.left
          ((congrArg (overForgetOpDiscreteFunctor U₀ Z).map
            (Subsingleton.elim (Discrete.eqToHom rfl : d₀ ⟶ d₀) (𝟙 d₀))).trans
              (CategoryTheory.Functor.map_id (overForgetOpDiscreteFunctor U₀ Z) d₀))
        change f₀ ≫
          ((overForgetOpDiscreteFunctor U₀ Z).map (Discrete.eqToHom rfl : d₀ ⟶ d₀)).left = φ.left
        refine (congrArg (f₀ ≫ ·) hleft).trans ((Category.comp_id f₀).trans ?_)
        apply Quiver.Hom.unop_inj; ext1; exact hw))
    (fun _ _ ↦ by ext1; exact Subsingleton.elim _ _)

private instance instFinalOverForgetOpDiscreteFunctor {C : Type*} [Category.{u} C] (U₀ : C)
    (Z : Cᵒᵖ) : (overForgetOpDiscreteFunctor U₀ Z).Final where
  out X₀ :=
    have := (isInitialOverForgetOpCostructuredArrowInitial U₀ Z X₀).hasInitial
    isConnected_of_hasInitial _

private instance instHasPointwiseLeftKanExtensionOverForgetOp {C : Type*} [Category.{u} C] (U₀ : C)
    {A : Type*} [Category* A] [HasCoproducts.{u} A] (F : (CategoryTheory.Over U₀)ᵒᵖ ⥤ A) :
    (CategoryTheory.Over.forget U₀).op.HasPointwiseLeftKanExtension F := fun Z ↦
  Functor.Final.hasColimit_of_comp (overForgetOpDiscreteFunctor U₀ Z)

private def overForgetOpLanEvaluationIsoColim {C : Type*} [Category.{u} C] (U₀ : C) {A : Type*}
    [Category* A] [HasCoproducts.{u} A] (Z : Cᵒᵖ) :
    ((CategoryTheory.Over.forget U₀).op.lan : ((CategoryTheory.Over U₀)ᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ A) ⋙
      (CategoryTheory.evaluation Cᵒᵖ A).obj Z ≅
    (Functor.whiskeringLeft _ _ A).obj
      (overForgetOpDiscreteFunctor U₀ Z ⋙
        CostructuredArrow.proj (CategoryTheory.Over.forget U₀).op Z) ⋙ colim :=
  NatIso.ofComponents
    (fun F ↦ (CategoryTheory.Over.forget U₀).op.leftKanExtensionObjIsoColimit F Z ≪≫
      (Functor.Final.colimitIso (overForgetOpDiscreteFunctor U₀ Z) _).symm)
    (fun {F₁ F₂} φ ↦ by
      -- Step 1: check naturality against `leftKanExtensionObjIsoColimit` on comma cocones.
      let G := (CategoryTheory.Over.forget U₀).op
      let ψ : G.leftKanExtension F₁ ⟶ G.leftKanExtension F₂ :=
        Functor.descOfIsLeftKanExtension _ (G.leftKanExtensionUnit F₁)
          (G.leftKanExtension F₂) (φ ≫ G.leftKanExtensionUnit F₂)
      have hmid : ψ.app Z ≫ (G.leftKanExtensionObjIsoColimit F₂ Z).hom =
          (G.leftKanExtensionObjIsoColimit F₁ Z).hom ≫
            colimMap ((CostructuredArrow.proj G Z).whiskerLeft φ) := by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G F₁ Z).hom_ext; intro T
        have hnat := ψ.naturality T.hom
        have hunit : (G.leftKanExtensionUnit F₁).app T.left ≫ ψ.app (G.obj T.left) =
            φ.app T.left ≫ (G.leftKanExtensionUnit F₂).app T.left :=
          Functor.descOfIsLeftKanExtension_fac_app _ (G.leftKanExtensionUnit F₁)
            (G.leftKanExtension F₂) (φ ≫ G.leftKanExtensionUnit F₂) T.left
        change ((G.leftKanExtensionUnit F₁).app T.left ≫ (G.leftKanExtension F₁).map T.hom) ≫
            ψ.app Z ≫ (G.leftKanExtensionObjIsoColimit F₂ Z).hom =
          ((G.leftKanExtensionUnit F₁).app T.left ≫ (G.leftKanExtension F₁).map T.hom) ≫
            (G.leftKanExtensionObjIsoColimit F₁ Z).hom ≫
              colimMap ((CostructuredArrow.proj G Z).whiskerLeft φ)
        rw [Category.assoc, reassoc_of% hnat, ← Category.assoc, hunit, Category.assoc,
          Category.assoc, G.ι_leftKanExtensionObjIsoColimit_hom F₂ Z T,
          reassoc_of% (G.ι_leftKanExtensionObjIsoColimit_hom F₁ Z T), ι_colimMap,
          Functor.whiskerLeft_app]; rfl
      -- Step 2: transport naturality across the final discrete colimit comparison.
      have hcolim : colimMap ((CostructuredArrow.proj G Z).whiskerLeft φ) ≫
            (Functor.Final.colimitIso (overForgetOpDiscreteFunctor U₀ Z) _).inv =
          (Functor.Final.colimitIso (overForgetOpDiscreteFunctor U₀ Z) _).inv ≫
            colimMap ((overForgetOpDiscreteFunctor U₀ Z ⋙
              CostructuredArrow.proj G Z).whiskerLeft φ) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; ext ⟨h⟩; simp
      change ψ.app Z ≫ ((G.leftKanExtensionObjIsoColimit F₂ Z).hom ≫
          (Functor.Final.colimitIso (overForgetOpDiscreteFunctor U₀ Z) _).inv) =
        ((G.leftKanExtensionObjIsoColimit F₁ Z).hom ≫
          (Functor.Final.colimitIso (overForgetOpDiscreteFunctor U₀ Z) _).inv) ≫
          colimMap ((overForgetOpDiscreteFunctor U₀ Z ⋙ CostructuredArrow.proj G Z).whiskerLeft φ)
      rw [← Category.assoc, hmid, Category.assoc, Category.assoc, hcolim])

private lemma preservesFiniteLimits_overForget_sheafPullback {C : Type*} [Category.{u} C]
    (J : GrothendieckTopology C) (U₀ : C) [HasSheafify J AddCommGrpCat.{u}] :
    PreservesFiniteLimits
      ((CategoryTheory.Over.forget U₀).sheafPullback AddCommGrpCat.{u} (J.over U₀) J) := by
  -- Step 1: evaluation of `(Over.forget U₀).op.lan` is a discrete coproduct in `AddCommGrpCat`.
  have : PreservesFiniteLimits ((CategoryTheory.Over.forget U₀).op.lan :
      ((CategoryTheory.Over U₀)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    preservesFiniteLimits_of_evaluation _ fun Z ↦ by
      have : PreservesFiniteLimits
          (colim (J := Discrete (Z.unop ⟶ U₀)) (C := AddCommGrpCat.{u})) :=
        HasExactColimitsOfShape.preservesFiniteLimits
      have : PreservesFiniteLimits ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
          (overForgetOpDiscreteFunctor U₀ Z ⋙
            CostructuredArrow.proj (CategoryTheory.Over.forget U₀).op Z) ⋙ colim) :=
        comp_preservesFiniteLimits _ _
      exact preservesFiniteLimits_of_natIso (overForgetOpLanEvaluationIsoColim U₀ Z).symm
  -- Step 2: compose with exact sheafification `presheafToSheaf J AddCommGrpCat.{u}`.
  have : PreservesFiniteLimits
      ((CategoryTheory.Over.forget U₀).op.lan ⋙ presheafToSheaf J AddCommGrpCat.{u}) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback (CategoryTheory.Over.forget U₀)
        AddCommGrpCat.{u} (J.over U₀) J) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    (Functor.sheafPullbackConstruction.sheafPullbackIso (CategoryTheory.Over.forget U₀)
      AddCommGrpCat.{u} (J.over U₀) J).symm

end OverForgetLan

local instance instHasSheafifySmallEtaleTopologyLocal (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} :=
  inferInstance

local instance instHasExtSmallEtaleTopologyLocal (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  inferInstance

local instance instHasSheafifySmallNisnevichTopologyLocal (X : Scheme.{u}) :
    HasSheafify X.smallNisnevichTopology AddCommGrpCat.{u} :=
  inferInstance

local instance instHasExtSmallNisnevichTopologyLocal (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) :=
  inferInstance

section SliceCohomology

variable (X : Scheme.{u}) (U : X.Etale)

/-- Presheaves of abelian groups on `X.smallEtaleTopology.over U` admit exact sheafification. -/
scoped instance instHasSheafifySmallEtaleTopologyOver :
    HasSheafify (X.smallEtaleTopology.over U) AddCommGrpCat.{u} :=
  have : (X.etaleLocalizationEquiv U).symm.inverse.IsDenseSubsite
      U.left.smallEtaleTopology (X.smallEtaleTopology.over U) :=
    X.instIsDenseSubsiteEtaleLocalizationFunctorEtale U
  (X.etaleLocalizationEquiv U).symm.hasSheafify _ U.left.smallEtaleTopology AddCommGrpCat.{u}

/-- Presheaves of abelian groups on `X.smallNisnevichTopology.over U` admit exact sheafification. -/
scoped instance instHasSheafifySmallNisnevichTopologyOver :
    HasSheafify (X.smallNisnevichTopology.over U) AddCommGrpCat.{u} :=
  have : (X.etaleLocalizationEquiv U).symm.inverse.IsDenseSubsite
      U.left.smallNisnevichTopology (X.smallNisnevichTopology.over U) :=
    X.instIsDenseSubsiteEtaleLocalizationFunctorNisnevich U
  (X.etaleLocalizationEquiv U).symm.hasSheafify _ U.left.smallNisnevichTopology AddCommGrpCat.{u}

/-- Abelian sheaves on `X.smallEtaleTopology.over U` form an abelian category. -/
scoped instance instAbelianSheafSmallEtaleTopologyOver :
    Abelian (Sheaf (X.smallEtaleTopology.over U) AddCommGrpCat.{u}) := inferInstance

/-- Abelian sheaves on `X.smallNisnevichTopology.over U` form an abelian category. -/
scoped instance instAbelianSheafSmallNisnevichTopologyOver :
    Abelian (Sheaf (X.smallNisnevichTopology.over U) AddCommGrpCat.{u}) := inferInstance

/-- Abelian sheaves on `X.smallEtaleTopology.over U` form a Grothendieck abelian category. -/
scoped instance instIsGrothendieckAbelianSheafSmallEtaleTopologyOver :
    IsGrothendieckAbelian.{u} (Sheaf (X.smallEtaleTopology.over U) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.of_equivalence (X.etaleSliceSheafEquiv U AddCommGrpCat.{u})

/-- Abelian sheaves on `X.smallNisnevichTopology.over U` form a Grothendieck abelian category. -/
scoped instance instIsGrothendieckAbelianSheafSmallNisnevichTopologyOver :
    IsGrothendieckAbelian.{u} (Sheaf (X.smallNisnevichTopology.over U) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.of_equivalence (X.nisnevichSliceSheafEquiv U AddCommGrpCat.{u})

local instance instHasExtSheafSmallEtaleTopologyOverLocal :
    HasExt.{u} (Sheaf (X.smallEtaleTopology.over U) AddCommGrpCat.{u}) :=
  inferInstance

local instance instHasExtSheafSmallNisnevichTopologyOverLocal :
    HasExt.{u} (Sheaf (X.smallNisnevichTopology.over U) AddCommGrpCat.{u}) :=
  inferInstance

/-- Localization `overPullback` on `X.smallEtaleTopology` at `U` is a right adjoint. -/
scoped instance instIsRightAdjointOverPullbackSmallEtaleTopology :
    (X.smallEtaleTopology.overPullback AddCommGrpCat.{u} U).IsRightAdjoint :=
  inferInstanceAs (((CategoryTheory.Over.forget U).sheafPushforwardContinuous AddCommGrpCat.{u}
    (X.smallEtaleTopology.over U) X.smallEtaleTopology).IsRightAdjoint)

/-- Localization `overPullback` on `X.smallNisnevichTopology` at `U` is a right adjoint. -/
scoped instance instIsRightAdjointOverPullbackSmallNisnevichTopology :
    (X.smallNisnevichTopology.overPullback AddCommGrpCat.{u} U).IsRightAdjoint :=
  inferInstanceAs (((CategoryTheory.Over.forget U).sheafPushforwardContinuous AddCommGrpCat.{u}
    (X.smallNisnevichTopology.over U) X.smallNisnevichTopology).IsRightAdjoint)

/-- `(Over.forget U).sheafPullback` on `X.smallEtaleTopology` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsOverForgetSheafPullbackSmallEtaleTopology :
    PreservesFiniteLimits ((CategoryTheory.Over.forget U).sheafPullback AddCommGrpCat.{u}
      (X.smallEtaleTopology.over U) X.smallEtaleTopology) :=
  preservesFiniteLimits_overForget_sheafPullback X.smallEtaleTopology U

/-- `(Over.forget U).sheafPullback` on `X.smallNisnevichTopology` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsOverForgetSheafPullbackSmallNisnevichTopology :
    PreservesFiniteLimits ((CategoryTheory.Over.forget U).sheafPullback AddCommGrpCat.{u}
      (X.smallNisnevichTopology.over U) X.smallNisnevichTopology) :=
  preservesFiniteLimits_overForget_sheafPullback X.smallNisnevichTopology U

private def cohomologyPresheafIsoSliceHAux (J : GrothendieckTopology X.Etale)
    (K : GrothendieckTopology U.left.Etale) (e : Sheaf K AddCommGrpCat.{u} ≌ Sheaf (J.over U) _)
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [HasSheafify K AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (J.over U) AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [(J.overPullback AddCommGrpCat.{u} U).IsRightAdjoint]
    [PreservesFiniteColimits (J.overPullback AddCommGrpCat.{u} U)]
    [PreservesFiniteLimits ((CategoryTheory.Over.forget U).sheafPullback AddCommGrpCat.{u}
      (J.over U) J)]
    [(X.etaleLocalizationEquiv U).inverse.IsDenseSubsite (J.over U) K]
    [(X.etaleLocalizationEquiv U).symm.inverse.IsDenseSubsite K (J.over U)]
    (he : e = (X.etaleLocalizationEquiv U).sheafCongr K (J.over U) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.cohomologyPresheafFunctor J n ⋙
        (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      (J.overPullback AddCommGrpCat.{u} U ⋙ e.inverse) ⋙ Sheaf.functorH K n :=
  let d := (X.etaleLocalizationEquiv U).symm
  let hT₀ : IsTerminal (Scheme.Etale.mk (𝟙 U.left) : U.left.Etale) :=
    Scheme.Etale.mkIdTerminal U.left
  J.cohomologyPresheafEvaluationIsoFunctorOverH U n ≪≫
    Functor.isoWhiskerLeft (J.overPullback AddCommGrpCat.{u} U)
      ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (J.over U) n
          (hT₀.isTerminalObj d.inverse)).symm ≪≫
        (TauCeti.CategoryTheory.cohomologyPresheafEvaluationIsoSheafCongr (J.over U) K d n
          (Scheme.Etale.mk (𝟙 U.left))).symm ≪≫
        Functor.isoWhiskerLeft (d.sheafCongr (J.over U) K AddCommGrpCat.{u}).functor
          (Sheaf.cohomologyPresheafEvaluationIsoFunctorH K n hT₀)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (J.overPullback AddCommGrpCat.{u} U)
        (eqToIso (congrArg Equivalence.inverse he.symm))) (Sheaf.functorH K n)

/-- Identifies the étale cohomology presheaf at `U : X.Etale` with slice `H^n` on `U.left`. -/
def smallEtaleCohomologyPresheafIsoSliceH (n : ℕ) :
    Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n ⋙
        (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      smallEtaleSliceRestrict X U AddCommGrpCat.{u} ⋙
        Sheaf.functorH U.left.smallEtaleTopology n :=
  have : (X.etaleLocalizationEquiv U).symm.inverse.IsDenseSubsite
      U.left.smallEtaleTopology (X.smallEtaleTopology.over U) :=
    X.instIsDenseSubsiteEtaleLocalizationFunctorEtale U
  cohomologyPresheafIsoSliceHAux X U X.smallEtaleTopology U.left.smallEtaleTopology
    (X.etaleSliceSheafEquiv U AddCommGrpCat.{u}) (X.etaleSliceSheafEquiv_def U AddCommGrpCat.{u}) n

/-- Identifies the Nisnevich cohomology presheaf at `U : X.Etale` with slice `H^n` on `U.left`. -/
def smallNisnevichCohomologyPresheafIsoSliceH (n : ℕ) :
    Sheaf.cohomologyPresheafFunctor X.smallNisnevichTopology n ⋙
        (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      smallNisnevichSliceRestrict X U AddCommGrpCat.{u} ⋙
        Sheaf.functorH U.left.smallNisnevichTopology n :=
  have : (X.etaleLocalizationEquiv U).symm.inverse.IsDenseSubsite
      U.left.smallNisnevichTopology (X.smallNisnevichTopology.over U) :=
    X.instIsDenseSubsiteEtaleLocalizationFunctorNisnevich U
  cohomologyPresheafIsoSliceHAux X U X.smallNisnevichTopology U.left.smallNisnevichTopology
    (X.nisnevichSliceSheafEquiv U AddCommGrpCat.{u})
    (X.nisnevichSliceSheafEquiv_def U AddCommGrpCat.{u}) n

/-- Objectwise isomorphism between `F.H' n U` and global étale cohomology of `F|_{U₀}`. -/
@[expose] def smallEtaleH'IsoSliceH (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    F.H' n U ≅
      AddCommGrpCat.of (((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F).H n) :=
  (smallEtaleCohomologyPresheafIsoSliceH X U n).app F

/-- Definitional expansion of `smallEtaleH'IsoSliceH`. -/
theorem smallEtaleH'IsoSliceH_def (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleH'IsoSliceH X U F n = (smallEtaleCohomologyPresheafIsoSliceH X U n).app F := rfl

/-- Objectwise isomorphism between `G.H' n U` and global Nisnevich cohomology of `G|_{U₀}`. -/
@[expose] def smallNisnevichH'IsoSliceH
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    G.H' n U ≅
      AddCommGrpCat.of (((smallNisnevichSliceRestrict X U AddCommGrpCat.{u}).obj G).H n) :=
  (smallNisnevichCohomologyPresheafIsoSliceH X U n).app G

/-- Definitional expansion of `smallNisnevichH'IsoSliceH`. -/
theorem smallNisnevichH'IsoSliceH_def
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    smallNisnevichH'IsoSliceH X U G n =
      (smallNisnevichCohomologyPresheafIsoSliceH X U n).app G := rfl

/-- Canonical additive equivalence `H^n(U, F) ≃+ H^n((U₀)_ét, F|_{U₀})` for any `U : X.Etale`. -/
@[expose] def smallEtaleH'AddEquivSliceH
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    F.H' n U ≃+ ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F).H n :=
  (smallEtaleH'IsoSliceH X U F n).addCommGroupIsoToAddEquiv

/-- Definitional expansion of `smallEtaleH'AddEquivSliceH`. -/
theorem smallEtaleH'AddEquivSliceH_def (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleH'AddEquivSliceH X U F n =
      (smallEtaleH'IsoSliceH X U F n).addCommGroupIsoToAddEquiv := rfl

/-- Evaluates `smallEtaleH'AddEquivSliceH` via `(smallEtaleH'IsoSliceH X U F n).hom`. -/
@[simp, grind =] lemma smallEtaleH'AddEquivSliceH_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (x : F.H' n U) :
    smallEtaleH'AddEquivSliceH X U F n x = (smallEtaleH'IsoSliceH X U F n).hom x := rfl

/-- Evaluates `(smallEtaleH'AddEquivSliceH X U F n).symm` via
`(smallEtaleH'IsoSliceH X U F n).inv`. -/
@[simp, grind =] lemma smallEtaleH'AddEquivSliceH_symm_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (y : ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).obj F).H n) :
    (smallEtaleH'AddEquivSliceH X U F n).symm y = (smallEtaleH'IsoSliceH X U F n).inv y := rfl

/-- Naturality of `smallEtaleH'AddEquivSliceH` in the coefficient sheaf. -/
theorem smallEtaleH'AddEquivSliceH_naturality
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F₁ ⟶ F₂) (n : ℕ) (x : F₁.H' n U) :
    smallEtaleH'AddEquivSliceH X U F₂ n
        (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).app (op U) x) =
      Sheaf.H.map ((smallEtaleSliceRestrict X U AddCommGrpCat.{u}).map φ) n
        (smallEtaleH'AddEquivSliceH X U F₁ n x) :=
  ConcreteCategory.congr_hom ((smallEtaleCohomologyPresheafIsoSliceH X U n).hom.naturality φ) x

/-- Canonical additive equivalence `H^n_Nis(U, G) ≃+ H^n((U₀)_Nis, G|_{U₀}^Nis)`. -/
@[expose] def smallNisnevichH'AddEquivSliceH
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    G.H' n U ≃+ ((smallNisnevichSliceRestrict X U AddCommGrpCat.{u}).obj G).H n :=
  (smallNisnevichH'IsoSliceH X U G n).addCommGroupIsoToAddEquiv

/-- Definitional expansion of `smallNisnevichH'AddEquivSliceH`. -/
theorem smallNisnevichH'AddEquivSliceH_def
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    smallNisnevichH'AddEquivSliceH X U G n =
      (smallNisnevichH'IsoSliceH X U G n).addCommGroupIsoToAddEquiv := rfl

/-- Evaluates `smallNisnevichH'AddEquivSliceH` via `(smallNisnevichH'IsoSliceH X U G n).hom`. -/
@[simp, grind =] lemma smallNisnevichH'AddEquivSliceH_apply
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) (x : G.H' n U) :
    smallNisnevichH'AddEquivSliceH X U G n x = (smallNisnevichH'IsoSliceH X U G n).hom x := rfl

/-- Evaluates `(smallNisnevichH'AddEquivSliceH X U G n).symm` via
`(smallNisnevichH'IsoSliceH X U G n).inv`. -/
@[simp, grind =] lemma smallNisnevichH'AddEquivSliceH_symm_apply
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ)
    (y : ((smallNisnevichSliceRestrict X U AddCommGrpCat.{u}).obj G).H n) :
    (smallNisnevichH'AddEquivSliceH X U G n).symm y =
      (smallNisnevichH'IsoSliceH X U G n).inv y := rfl

/-- Naturality of `smallNisnevichH'AddEquivSliceH` in the coefficient sheaf. -/
theorem smallNisnevichH'AddEquivSliceH_naturality
    {G₁ G₂ : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}} (φ : G₁ ⟶ G₂) (n : ℕ)
    (x : G₁.H' n U) :
    smallNisnevichH'AddEquivSliceH X U G₂ n
        (((Sheaf.cohomologyPresheafFunctor X.smallNisnevichTopology n).map φ).app (op U) x) =
      Sheaf.H.map ((smallNisnevichSliceRestrict X U AddCommGrpCat.{u}).map φ) n
        (smallNisnevichH'AddEquivSliceH X U G₁ n x) :=
  ConcreteCategory.congr_hom ((smallNisnevichCohomologyPresheafIsoSliceH X U n).hom.naturality φ) x

end SliceCohomology

section OpensSliceSpecialization

variable (X : Scheme.{u}) (V : X.Opens)

/-- Specialization of `smallEtaleH'AddEquivSliceH` at an open subscheme `X.opensToEtale.obj V`. -/
@[expose] def smallEtaleH'OpensAddEquivSliceH
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    F.H' n (X.opensToEtale.obj V) ≃+
      ((smallEtaleSliceRestrict X (X.opensToEtale.obj V) AddCommGrpCat.{u}).obj F).H n :=
  smallEtaleH'AddEquivSliceH X (X.opensToEtale.obj V) F n

/-- Definitional expansion of `smallEtaleH'OpensAddEquivSliceH`. -/
theorem smallEtaleH'OpensAddEquivSliceH_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleH'OpensAddEquivSliceH X V F n =
      smallEtaleH'AddEquivSliceH X (X.opensToEtale.obj V) F n := rfl

/-- Evaluates `smallEtaleH'OpensAddEquivSliceH` via `smallEtaleH'AddEquivSliceH` at
`X.opensToEtale.obj V`. -/
@[grind =] lemma smallEtaleH'OpensAddEquivSliceH_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (x : F.H' n (X.opensToEtale.obj V)) :
    smallEtaleH'OpensAddEquivSliceH X V F n x =
      smallEtaleH'AddEquivSliceH X (X.opensToEtale.obj V) F n x := rfl

/-- Specialization of `smallNisnevichH'AddEquivSliceH` at `X.opensToEtale.obj V`. -/
@[expose] def smallNisnevichH'OpensAddEquivSliceH
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    G.H' n (X.opensToEtale.obj V) ≃+
      ((smallNisnevichSliceRestrict X (X.opensToEtale.obj V) AddCommGrpCat.{u}).obj G).H n :=
  smallNisnevichH'AddEquivSliceH X (X.opensToEtale.obj V) G n

/-- Definitional expansion of `smallNisnevichH'OpensAddEquivSliceH`. -/
theorem smallNisnevichH'OpensAddEquivSliceH_def
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    smallNisnevichH'OpensAddEquivSliceH X V G n =
      smallNisnevichH'AddEquivSliceH X (X.opensToEtale.obj V) G n := rfl

/-- Evaluates `smallNisnevichH'OpensAddEquivSliceH` via `smallNisnevichH'AddEquivSliceH` at
`X.opensToEtale.obj V`. -/
@[grind =] lemma smallNisnevichH'OpensAddEquivSliceH_apply
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ)
    (x : G.H' n (X.opensToEtale.obj V)) :
    smallNisnevichH'OpensAddEquivSliceH X V G n x =
      smallNisnevichH'AddEquivSliceH X (X.opensToEtale.obj V) G n x := rfl

end OpensSliceSpecialization

end

end PaperLib.AlgebraicGeometry.Cohomology
