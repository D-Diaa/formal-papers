/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjCupBase

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
/-!
# Ext-to-Hypercohomology Evaluation and Cup-Product Base-Change Compatibility

Building on `ProjCupBase`, we prove:
1. The single-complex homology isomorphism `singlePlusCompHomologyIso`
   (`singlePlusCompHomologyIso_hom_app`), together with naturality and shift compatibility of
   `extToSinglePlusHom` and `singlePlusRightDerivedComparison`.
2. The canonical evaluation map `evalExtToHyper X F m : F.H m →+ H^m(RΓ(X, F[0]))`
   (`evalExtToHyper_apply`, built from `constZEtaleSheaf` and `unitHyperGen`) and its bijectivity
   for every scheme `X`, abelian étale sheaf `F`, and degree `m : ℕ` (`bijective_evalExtToHyper`),
   compatible with `globalSectionsAddEquivH0` and Yoneda `Ext` composition
   (`evalExtToHyper_comp_ext`).
3. Cup-product compatibility of `projBaseChangeMap` with `projSpaceHigherDirectImageCupHom`
   (`projBaseChange_cup_compat`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open PaperLib PaperLib.EtaleCohomology
open scoped PaperLib

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private lemma instAdditive_eF' {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}).Additive :=
  (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).right_adjoint_additive

private lemma instPresLim_eF' {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}) :=
  have := (PaperLib.EtaleCohomology.smallEtaleAdjunction
    AddCommGrpCat.{u} f).rightAdjoint_preservesLimits
  inferInstance

attribute [local instance] instAdditive_eF' instPresLim_eF'

section ExtHypercohomologyComparison

@[reassoc]
private lemma extToSinglePlusHom_comp_mk₀ {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {X Y Z : C} {m : ℕ} (α : Ext.{u} X Y m) (f : Y ⟶ Z) :
    extToSinglePlusHom (α.comp (Ext.mk₀ f) (add_zero m)) =
      extToSinglePlusHom α ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ)) (add_neg_cancel (m : ℤ))
  change sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map
        (α.comp (Ext.mk₀ f) (add_zero m)).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Z) =
    (sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
        cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)) ≫
      (DerivedCategory.singleFunctor C 0).map f
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Functor.map_comp, Category.assoc]
  have hnat := cIso.hom.naturality ((DerivedCategory.singleFunctor C 0).map f)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat; rw [hnat]

@[reassoc]
private lemma extToSinglePlusHom_mk₀_comp {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {W X Y : C} {m : ℕ} (g : W ⟶ X) (α : Ext.{u} X Y m) :
    extToSinglePlusHom ((Ext.mk₀ g).comp α (zero_add m)) =
      (DerivedCategory.Plus.singleFunctor C (m : ℤ)).map g ≫ extToSinglePlusHom α := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ)) (add_neg_cancel (m : ℤ))
  change sIso.inv.app W ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map
        ((Ext.mk₀ g).comp α (zero_add m)).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y) =
    (DerivedCategory.singleFunctor C (m : ℤ)).map g ≫ sIso.inv.app X ≫
      (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Functor.map_comp, Category.assoc]
  have hnat := sIso.inv.naturality g; dsimp only [Functor.comp_map] at hnat; rw [← reassoc_of% hnat]

private lemma mapDPlusSingleIso_iota_inv' {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁]
    [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] (F : C₁ ⥤ C₂) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (p : ℤ) (X : C₁) :
    DerivedCategory.Plus.ι.map ((mapDPlusSingleIso F p).inv.app X) =
      (F.mapDerivedCategorySingleFunctor p).inv.app X :=
  (mapDPlusSingleIso_iota_inv F p X).trans <| (Category.id_comp _).trans <|
    (cA (_ ≫ ·) (F.mapDerivedCategory.map_id _)).trans (Category.comp_id _)

private lemma mapDPlus_extToSinglePlusHom {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    [HasExt.{u} C₁] [HasExt.{u} C₂] (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {X Y : C₁} {m : ℕ} (α : Ext.{u} X Y m) :
    (mapDPlusSingleIso G (m : ℤ)).inv.app X ≫ (mapDPlus G).map (extToSinglePlusHom α) =
      extToSinglePlusHom (α.mapExactFunctor G) ≫ (mapDPlusSingleIso G 0).inv.app Y := by
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  have hShift : (G.mapDerivedCategorySingleFunctor (m : ℤ)).inv.app X ≫
      G.mapDerivedCategory.map (((DerivedCategory.singleFunctors C₁).shiftIso (-(m : ℤ)) (m : ℤ) 0
          (neg_add_cancel (m : ℤ))).inv.app X) =
      ((DerivedCategory.singleFunctors C₂).shiftIso (-(m : ℤ)) (m : ℤ) 0
          (neg_add_cancel (m : ℤ))).inv.app (G.obj X) ≫
        (shiftFunctor (DerivedCategory C₂) (-(m : ℤ))).map
          ((G.mapDerivedCategorySingleFunctor 0).inv.app X) ≫
        (G.mapDerivedCategory.commShiftIso (-(m : ℤ))).inv.app
          ((DerivedCategory.singleFunctor C₁ 0).obj X) := by
    let K := (CochainComplex.singleFunctor C₁ 0).obj X
    have hCochain : (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) (m : ℤ)).inv.app X ≫
        (G.mapHomologicalComplex (.up ℤ)).map (((CochainComplex.singleFunctors C₁).shiftIso
            (-(m : ℤ)) (m : ℤ) 0 (neg_add_cancel (m : ℤ))).inv.app X) =
        ((CochainComplex.singleFunctors C₂).shiftIso (-(m : ℤ)) (m : ℤ) 0
            (neg_add_cancel (m : ℤ))).inv.app (G.obj X) ≫
          (shiftFunctor (CochainComplex C₂ ℤ) (-(m : ℤ))).map
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app X) ≫
          ((G.mapHomologicalComplex (.up ℤ)).commShiftIso (-(m : ℤ))).inv.app K := by
      ext k
      by_cases hk : k = (m : ℤ)
      · subst hk
        have hAt (z : ℤ) (hz : z = 0) :
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app X).f z =
              eqToHom (by subst hz; simp) := by
          subst hz
          simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
            HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHom_map, eqToHom_trans]
        have hAt' : ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app
              X⟦-(m : ℤ)⟧').f (m : ℤ) ≫ 𝟙 (((G.mapHomologicalComplex (.up ℤ) ⋙
              shiftFunctor (HomologicalComplex C₂ (.up ℤ)) (-(m : ℤ))).obj K).X (m : ℤ)) =
            eqToHom (by simp [K, CochainComplex.singleFunctor]) :=
          (Category.comp_id _).trans (hAt ((m : ℤ) + -(m : ℤ)) (add_neg_cancel (m : ℤ)))
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
          CochainComplex.singleFunctors, HomologicalComplex.singleObjXSelf,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_map,
          eqToHom_trans, NatIso.ofComponents_inv_app, HomologicalComplex.Hom.isoOfComponents_inv_f,
          Functor.mapHomologicalComplex_commShiftIso_inv_app_f]
        exact ((cA (_ ≫ ·) hAt').trans (eqToHom_trans _ _)).symm
      · have hk' : k + -(m : ℤ) ≠ 0 := by omega
        simp [CochainComplex.singleFunctors,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_ne G (.up ℤ) hk,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_ne G (.up ℤ) hk']
    have hQ := cA DerivedCategory.Q.map hCochain; simp only [Functor.map_comp] at hQ
    have hCS : (G.mapDerivedCategory.commShiftIso (-(m : ℤ))).inv.app
          ((DerivedCategory.singleFunctor C₁ 0).obj X) ≫
        G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (K⟦-(m : ℤ)⟧) =
        (G.mapDerivedCategoryFactors.hom.app K)⟦-(m : ℤ)⟧' ≫
          (DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app
            ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            (((G.mapHomologicalComplex (.up ℤ)).commShiftIso (-(m : ℤ))).inv.app K) := by
      have h1 := NatTrans.shift_app G.mapDerivedCategoryFactors.hom (-(m : ℤ)) K
      simp only [Functor.commShiftIso_comp_inv_app, Functor.commShiftIso_comp_hom_app,
        Category.assoc] at h1
      rw [h1, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Iso.hom_inv_id_app_assoc, ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
      exact cA (_ ≫ ·) (cA (_ ≫ ·) ((Category.comp_id _).symm.trans
        (cA (_ ≫ ·) (CategoryTheory.Functor.map_id DerivedCategory.Q _).symm)))
    rw [← cancel_mono (G.mapDerivedCategory.map
          ((DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (K⟦-(m : ℤ)⟧))]
    simp only [DerivedCategory.singleFunctors, SingleFunctors.postcomp_shiftIso_inv_app,
      Category.assoc]
    have hMid {A : DerivedCategory C₁} (f : A ⟶ DerivedCategory.Q.obj (K⟦-(m : ℤ)⟧)) :
        G.mapDerivedCategory.map (f ≫ (DerivedCategory.Q.commShiftIso (-(m : ℤ))).hom.app K) ≫
          G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (-(m : ℤ))).inv.app K) =
        G.mapDerivedCategory.map f := by
      rw [← G.mapDerivedCategory.map_comp]
      exact cA G.mapDerivedCategory.map ((Category.assoc _ _ _).trans <|
        (cA (f ≫ ·) (Iso.hom_inv_id_app (DerivedCategory.Q.commShiftIso (-(m : ℤ))) K)).trans
          (Category.comp_id _))
    rw [← Category.assoc (G.mapDerivedCategory.map _), hMid,
      G.mapDerivedCategoryFactors_hom_naturality, hCS]
    have hSinM : (G.mapDerivedCategorySingleFunctor (m : ℤ)).inv.app X ≫
        G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C₁ (m : ℤ)).obj X) =
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) (m : ℤ)).inv.app X) := by
      simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ]
    have hNatQ := (DerivedCategory.Q.commShiftIso (-(m : ℤ))).hom.naturality
      ((G.mapCochainComplexSingleFunctor 0).inv.app X); dsimp only [Functor.comp_map] at hNatQ
    rw [reassoc_of% hSinM, ← Functor.map_comp_assoc,
      Functor.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app,
      ← reassoc_of% hNatQ, Iso.hom_inv_id_app_assoc]; exact hQ
  let s1 := (DerivedCategory.singleFunctors C₁).shiftIso (-(m : ℤ)) (m : ℤ) 0 (neg_add_cancel _)
  let c1 := shiftFunctorCompIsoId (DerivedCategory C₁) (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)
  let s2 := (DerivedCategory.singleFunctors C₂).shiftIso (-(m : ℤ)) (m : ℤ) 0 (neg_add_cancel _)
  let c2 := shiftFunctorCompIsoId (DerivedCategory C₂) (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)
  have hBody : (G.mapDerivedCategorySingleFunctor (m : ℤ)).inv.app X ≫
      G.mapDerivedCategory.map (s1.inv.app X ≫ (shiftFunctor (DerivedCategory C₁) (-(m : ℤ))).map
          α.hom ≫ c1.hom.app ((DerivedCategory.singleFunctor C₁ 0).obj Y)) =
      (s2.inv.app (G.obj X) ≫ (shiftFunctor (DerivedCategory C₂) (-(m : ℤ))).map
          (α.mapExactFunctor G).hom ≫
          c2.hom.app ((DerivedCategory.singleFunctor C₂ 0).obj (G.obj Y))) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app Y := by
    have hNatCS := (G.mapDerivedCategory.commShiftIso (-(m : ℤ))).inv.naturality α.hom
    have hNatC2 := c2.hom.naturality ((G.mapDerivedCategorySingleFunctor 0).hom.app Y)
    dsimp only [Functor.comp_map, Functor.id_map] at hNatCS hNatC2
    simp only [Functor.map_comp, Category.assoc, Ext.mapExactFunctor_hom, ShiftedHom.map]
    rw [reassoc_of% hShift, ← reassoc_of% hNatCS, Functor.map_shiftFunctorCompIsoId_hom_app,
      Iso.inv_hom_id_app_assoc, reassoc_of% hNatC2, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]; rw [Category.comp_id]
  change DerivedCategory.Plus.ι.map ((mapDPlusSingleIso G (m : ℤ)).inv.app X ≫
      (mapDPlus G).map (extToSinglePlusHom α)) =
    DerivedCategory.Plus.ι.map (extToSinglePlusHom (α.mapExactFunctor G) ≫
      (mapDPlusSingleIso G 0).inv.app Y)
  rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp,
    mapDPlusSingleIso_iota_inv' G (m : ℤ) X, mapDPlusSingleIso_iota_inv' G 0 Y]
  exact hBody

/-- Canonical isomorphism `H^p(X[-p]) ≅ X` in `DerivedCategory.Plus C`. -/
@[expose] def singlePlusCompHomologyIso (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C p ⋙ DerivedCategory.Plus.homologyFunctor C p ≅ 𝟭 C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C p) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C p

/-- Constant abelian sheaf `ℤ` (universe-lifted) on the small étale site of `X`. -/
abbrev constZEtaleSheaf (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Canonical degree-`m` hypercohomology generator in `H^m(RΓ(X, ℤ[-m]))`. -/
@[expose] def unitHyperGen (X : Scheme.{u})
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)).obj
      ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).obj (constZEtaleSheaf X))) :=
  let ΓX := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}
  let u1 : ΓX.obj (constZEtaleSheaf X) :=
    ((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).unit.app
      (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1)
  ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)).map
    (singlePlusRightDerivedComparison ΓX (m : ℤ) (constZEtaleSheaf X)))
    (((singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv.app (ΓX.obj (constZEtaleSheaf X)))
      u1)

/-- Canonical evaluation map `H^m_ét(X, F) →+ H^m(RΓ(X, F[0]))` sending `α ∈ Ext^m(ℤ, F)` to the
image of `unitHyperGen X m` under `H^m(RΓ(extToSinglePlusHom α))`. -/
def evalExtToHyper (X : Scheme.{u})
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (m : ℕ) :
    F.H m →+
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)).obj
        ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) where
  toFun α :=
    ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)).map
      ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (extToSinglePlusHom α))) (unitHyperGen X m)
  map_zero' := by
    have h0 : extToSinglePlusHom (0 : F.H m) = 0 := by
      ext1
      change _ ≫ ((0 : F.H m).hom)⟦-(m : ℤ)⟧' ≫ _ = 0
      rw [show (0 : F.H m).hom = (0 : _ ⟶ _) from Ext.zero_hom _ _ _, Functor.map_zero]
      exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero
    rw [h0, Functor.map_zero, Functor.map_zero]; rfl
  map_add' α β := by
    have hadd : extToSinglePlusHom (α + β) = extToSinglePlusHom α + extToSinglePlusHom β := by
      ext1
      change _ ≫ ((α + β).hom)⟦-(m : ℤ)⟧' ≫ _ =
        (_ ≫ α.hom⟦-(m : ℤ)⟧' ≫ _) + (_ ≫ β.hom⟦-(m : ℤ)⟧' ≫ _)
      rw [show (α + β).hom = (α.hom : _ ⟶ _) + (β.hom : _ ⟶ _) from Ext.add_hom α β,
        Functor.map_add]
      exact (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
        (Preadditive.comp_add _ _ _ _ _ _)
    rw [hadd, Functor.map_add, Functor.map_add]; rfl

/-- Explicit evaluation formula for `evalExtToHyper`. -/
@[simp]
lemma evalExtToHyper_apply (X : Scheme.{u})
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (m : ℕ) (α : F.H m) :
    evalExtToHyper X F m α =
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)).map
        ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (extToSinglePlusHom α))) (unitHyperGen X m) := by rfl

private def sPlusObj (C : Type*) [Category* C] [Abelian C] (p : ℤ) (X : C) :
    CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C p).obj X, p, inferInstance⟩

private def sPlusToQ (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] (p : ℤ)
    (X : C) :
    (DerivedCategory.Plus.singleFunctor C p).obj X ≅ DerivedCategory.Plus.Q.obj (sPlusObj C p X) :=
  DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso C p).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C p).app X ≪≫
      (DerivedCategory.Plus.QCompιIso C).symm.app (sPlusObj C p X))

private lemma sPlusToQ_ι_hom {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) :
    DerivedCategory.Plus.ι.map (sPlusToQ C p X).hom =
      (DerivedCategory.singleFunctorIsoCompQ C p).hom.app X ≫
        (DerivedCategory.Plus.QCompιIso C).inv.app (sPlusObj C p X) := by
  change DerivedCategory.TStructure.t.plus.ι.map (sPlusToQ C p X).hom = _
  dsimp only [sPlusToQ]
  rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  exact Category.id_comp _

private lemma sPlusToQ_hom_naturality {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor C p).map φ ≫ (sPlusToQ C p Y).hom =
      (sPlusToQ C p X).hom ≫ DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        (X := sPlusObj C p X) (Y := sPlusObj C p Y)
        ((CochainComplex.singleFunctor C p).map φ)) := by
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  let φ' : sPlusObj C p X ⟶ sPlusObj C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  have h2 := (DerivedCategory.singleFunctorIsoCompQ C p).hom.naturality φ
  have h3 := (DerivedCategory.Plus.QCompιIso C).inv.naturality φ'
  dsimp only [Functor.comp_map] at h2 h3
  change DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C p).map φ ≫
      (sPlusToQ C p Y).hom) =
    DerivedCategory.Plus.ι.map ((sPlusToQ C p X).hom ≫ DerivedCategory.Plus.Q.map φ')
  rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp,
    sPlusToQ_ι_hom, sPlusToQ_ι_hom]
  have h2' : DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C p).map φ) ≫
        (DerivedCategory.singleFunctorIsoCompQ C p).hom.app Y =
      (DerivedCategory.singleFunctorIsoCompQ C p).hom.app X ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor C p).map φ) := h2
  exact (Category.assoc _ _ _).symm.trans <|
    (cA (· ≫ (DerivedCategory.Plus.QCompιIso C).inv.app (sPlusObj C p Y)) h2').trans <|
    (Category.assoc _ _ _).trans <|
    (cA ((DerivedCategory.singleFunctorIsoCompQ C p).hom.app X ≫ ·) h3).trans
      (Category.assoc _ _ _).symm

private lemma singlePlusRightDerivedComparison_naturality {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor D p).map (F.map φ) ≫
        singlePlusRightDerivedComparison F p Y =
      singlePlusRightDerivedComparison F p X ≫
        F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C p).map φ) := by
  let φC : sPlusObj C p X ⟶ sPlusObj C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  let φD : sPlusObj D p (F.obj X) ⟶ sPlusObj D p (F.obj Y) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor D p).map (F.map φ))
  let ψ (Z : C) : sPlusObj D p (F.obj Z) ⟶ F.mapCochainComplexPlus.obj (sPlusObj C p Z) :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app Z)
  have hToQC : (sPlusToQ C p X).inv ≫ (DerivedCategory.Plus.singleFunctor C p).map φ =
      DerivedCategory.Plus.Q.map φC ≫ (sPlusToQ C p Y).inv := by
    rw [← cancel_epi (sPlusToQ C p X).hom, Iso.hom_inv_id_assoc, ← cancel_mono (sPlusToQ C p Y).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, sPlusToQ_hom_naturality]
  have hMid : φD ≫ ψ Y = ψ X ≫ F.mapCochainComplexPlus.map φC := by
    ext1; exact (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.naturality φ
  have hUnit := F.rightDerivedFunctorPlusUnit.naturality φC; dsimp only [Functor.comp_map] at hUnit
  change (DerivedCategory.Plus.singleFunctor D p).map (F.map φ) ≫
      (sPlusToQ D p (F.obj Y)).hom ≫ DerivedCategory.Plus.Q.map (ψ Y) ≫
      F.rightDerivedFunctorPlusUnit.app (sPlusObj C p Y) ≫
      F.rightDerivedFunctorPlus.map (sPlusToQ C p Y).inv =
    ((sPlusToQ D p (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map (ψ X) ≫
      F.rightDerivedFunctorPlusUnit.app (sPlusObj C p X) ≫
      F.rightDerivedFunctorPlus.map (sPlusToQ C p X).inv) ≫ _
  rw [reassoc_of% (sPlusToQ_hom_naturality p (F.map φ)), ← DerivedCategory.Plus.Q.map_comp_assoc,
    hMid, DerivedCategory.Plus.Q.map_comp_assoc, reassoc_of% hUnit, Category.assoc, Category.assoc,
    Category.assoc, ← F.rightDerivedFunctorPlus.map_comp, ← hToQC,
    F.rightDerivedFunctorPlus.map_comp]

/-- Global-sections equivalence `G.H 0 ≃+ Γ(X, G)` compatible with `constantSheafΓAdj`. -/
@[expose] def globalSectionsAddEquivH0 (X : Scheme.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    G.H 0 ≃+ (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).obj G :=
  Ext.addEquiv₀.trans <|
    ((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).homAddEquiv _ G).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)

/-- Action of `evalExtToHyper` on `a.comp β` for `a ∈ G.H 0` and `β ∈ Ext^m(G, F)`. -/
lemma evalExtToHyper_comp_ext (X : Scheme.{u})
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    {G F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {m : ℕ} (a : G.H 0)
    (β : Ext.{u} G F m) :
    let ΓX := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}
    let Hm := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)
    evalExtToHyper X F m (a.comp β (zero_add m)) =
      (Hm.map (ΓX.rightDerivedFunctorPlus.map (extToSinglePlusHom β)))
        ((Hm.map (singlePlusRightDerivedComparison ΓX (m : ℤ) G))
          (((singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv.app (ΓX.obj G))
            (globalSectionsAddEquivH0 X G a))) := by
  intro ΓX Hm
  let g : constZEtaleSheaf X ⟶ G := Ext.addEquiv₀ a
  have ha : a = Ext.mk₀ g := (Ext.mk₀_homEquiv₀_apply a).symm
  have hge : ΓX.map g (((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).unit.app
        (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1)) = globalSectionsAddEquivH0 X G a := by
    have h := (constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv_unit
      (AddCommGrpCat.of (ULift.{u} ℤ)) G g
    exact (cH h (ULift.up 1)).symm
  change (Hm.map (ΓX.rightDerivedFunctorPlus.map (extToSinglePlusHom (a.comp β (zero_add m)))))
      (unitHyperGen X m) = _
  dsimp only [unitHyperGen]
  rw [ha, extToSinglePlusHom_mk₀_comp g β, ΓX.rightDerivedFunctorPlus.map_comp, Hm.map_comp,
    ConcreteCategory.comp_apply]
  congr 1
  have h1 := cA Hm.map (singlePlusRightDerivedComparison_naturality ΓX (m : ℤ) g)
  rw [Hm.map_comp, Hm.map_comp] at h1
  have h2 := ((singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv).naturality (ΓX.map g)
  dsimp only [Functor.comp_map, Functor.id_map] at h2
  have hEq : (singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv.app
        (ΓX.obj (constZEtaleSheaf X)) ≫
      Hm.map (singlePlusRightDerivedComparison ΓX (m : ℤ) (constZEtaleSheaf X)) ≫
      Hm.map (ΓX.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map g)) =
      ΓX.map g ≫ (singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv.app (ΓX.obj G) ≫
      Hm.map (singlePlusRightDerivedComparison ΓX (m : ℤ) G) := by
    rw [← h1, ← reassoc_of% h2]
  have hApp := cH hEq (((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).unit.app
    (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1))
  simp only [ConcreteCategory.comp_apply, hge] at hApp
  rw [← ha]
  exact hApp

private lemma plusShiftOne_ι_inv {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p q : ℤ) (hpq : 1 + p = q) (X : C) :
    DerivedCategory.Plus.ι.map
        (((DerivedCategory.Plus.singleFunctors C).shiftIso 1 p q hpq).inv.app X) =
      ((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
          ((DerivedCategory.Plus.singleFunctor C q).obj X) := by
  have hHom := SingleFunctors.map_lift_shiftIso_hom_app (F := DerivedCategory.singleFunctors C)
    (G := DerivedCategory.Plus.ι)
    (Φ := fun n ↦ DerivedCategory.TStructure.t.plus.lift (DerivedCategory.singleFunctor C n)
      (fun _ ↦ ⟨n, inferInstance⟩)) (hΦ := fun _ ↦ Iso.refl _) 1 p q hpq X
  have hHom' : DerivedCategory.Plus.ι.map
      (((DerivedCategory.Plus.singleFunctors C).shiftIso 1 p q hpq).hom.app X) =
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app _ ≫
        ((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).hom.app X := by
    change DerivedCategory.Plus.ι.map
        (((DerivedCategory.Plus.singleFunctors C).shiftIso 1 p q hpq).hom.app X) = _ at hHom
    exact hHom.trans <| cA (_ ≫ ·) <|
      (cA (· ≫ _) ((shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id _)).trans <|
        (Category.id_comp _).trans (Category.comp_id _)
  apply (cancel_mono (DerivedCategory.Plus.ι.map
      (((DerivedCategory.Plus.singleFunctors C).shiftIso 1 p q hpq).hom.app X))).mp
  rw [← DerivedCategory.Plus.ι.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id DerivedCategory.Plus.ι, hHom']
  exact (Iso.inv_hom_id_app ((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq) X).symm.trans <|
    (cA (((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫ ·)
      (Category.id_comp _).symm).trans <|
    (cA (((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫ ·)
      (cA (· ≫ ((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).hom.app X)
        (Iso.inv_hom_id_app (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ))
          ((DerivedCategory.Plus.singleFunctor C q).obj X)).symm)).trans <|
    (cA (((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫ ·)
      (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _).symm

private lemma extToSinglePlusHom_comp_extClass_shiftOne {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {X : C} {S : ShortComplex C} (hS : S.ShortExact)
    {m : ℕ} (β : Ext.{u} X S.X₃ m) :
    let hm1 : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    ((DerivedCategory.Plus.singleFunctors C).shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1).inv.app X ≫
        (shiftFunctor (DerivedCategory.Plus C) 1).map
          (extToSinglePlusHom (β.comp hS.extClass rfl)) =
      extToSinglePlusHom β ≫ (singleTrianglePlus hS).mor₃ := by
  intro hm1
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  let D := DerivedCategory C; let SF := DerivedCategory.singleFunctors C
  have hComm : DerivedCategory.Plus.ι.map ((shiftFunctor (DerivedCategory.Plus C) 1).map
        (extToSinglePlusHom (β.comp hS.extClass rfl))) =
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app _ ≫
        (shiftFunctor D 1).map (DerivedCategory.Plus.ι.map
          (extToSinglePlusHom (β.comp hS.extClass rfl))) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app _ := by
    have h := (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.naturality
      (extToSinglePlusHom (β.comp hS.extClass rfl))
    dsimp only [Functor.comp_map] at h
    rw [← cancel_epi ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app _),
      Iso.inv_hom_id_app_assoc]; exact h.symm
  have hMor3 : DerivedCategory.Plus.ι.map (singleTrianglePlus hS).mor₃ =
      hS.singleδ ≫ (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁) := by
    change DerivedCategory.TStructure.t.plus.ι.map (singleTrianglePlus hS).mor₃ = _
    exact (Category.id_comp _).trans <| cA (_ ≫ ·) <|
      (cA (· ≫ _) ((shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id _)).trans (Category.id_comp _)
  change DerivedCategory.Plus.ι.map (_ ≫ _) = DerivedCategory.Plus.ι.map (_ ≫ _)
  refine (DerivedCategory.Plus.ι.map_comp _ _).trans <|
    Eq.trans ?_ (DerivedCategory.Plus.ι.map_comp _ _).symm
  refine (congrArg₂ CategoryStruct.comp
    (plusShiftOne_ι_inv (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1 X) hComm).trans ?_
  refine Eq.trans ?_ (cA (_ ≫ ·) hMor3).symm
  refine (Category.assoc _ _ _).trans ?_
  refine (cA (((DerivedCategory.singleFunctors C).shiftIso 1 (m : ℤ)
    ((m + 1 : ℕ) : ℤ) hm1).inv.app X ≫ ·)
    (Iso.inv_hom_id_app_assoc (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ))
      ((DerivedCategory.Plus.singleFunctor C ((m + 1 : ℕ) : ℤ)).obj X) _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans <| Eq.trans ?_ (Category.assoc _ _ _)
  refine cA (· ≫ _) ?_
  rw [← hS.extClass_hom]
  let p : ℤ := (m : ℤ); let q : ℤ := ((m + 1 : ℕ) : ℤ)
  have hqp : -q + 1 = -p := by dsimp only [p, q]; omega
  have hpq : (1 : ℤ) + p = q := hm1
  have hAddSF := SF.shiftIso_add'_inv_app 1 (-q) (-p) hqp p q 0 hpq (neg_add_cancel q) X
  change (SF.shiftIso 1 p q hpq).inv.app X ≫
      (shiftFunctor D 1).map ((SF.shiftIso (-q) q 0 (neg_add_cancel q)).inv.app X ≫
        (shiftFunctor D (-q)).map (β.comp hS.extClass rfl).hom ≫
        (shiftFunctorCompIsoId D q (-q) (add_neg_cancel q)).hom.app _) =
    ((SF.shiftIso (-p) p 0 (neg_add_cancel p)).inv.app X ≫
      (shiftFunctor D (-p)).map β.hom ≫
      (shiftFunctorCompIsoId D p (-p) (add_neg_cancel p)).hom.app _) ≫ hS.extClass.hom
  simp only [Functor.map_comp, Category.assoc]
  have hNatA := (shiftFunctorAdd' D (-q) 1 (-p) hqp).hom.naturality (β.comp hS.extClass rfl).hom
  dsimp only [Functor.comp_map] at hNatA
  have hLeft : (SF.shiftIso 1 p q hpq).inv.app X ≫
        ((SF.shiftIso (-q) q 0 (neg_add_cancel q)).inv.app X)⟦(1 : ℤ)⟧' =
      (SF.shiftIso (-p) p 0 (neg_add_cancel p)).inv.app X ≫
        (shiftFunctorAdd' D (-q) 1 (-p) hqp).hom.app _ := by
    rw [hAddSF, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact (cA (_ ≫ ·) (Category.comp_id _)).symm
  rw [← Category.assoc ((SF.shiftIso 1 p q hpq).inv.app X), hLeft, Category.assoc]
  congr 1
  rw [← reassoc_of% hNatA]
  simp only [Ext.comp_hom, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  have hNatC := (shiftFunctorCompIsoId D p (-p) (add_neg_cancel p)).hom.naturality hS.extClass.hom
  dsimp only [Functor.comp_map, Functor.id_map] at hNatC
  rw [← hNatC]; congr 1; congr 1
  let Z := (DerivedCategory.singleFunctor C 0).obj S.X₁
  have h1 := shiftFunctorAdd'_assoc_inv_app (C := D) (1 : ℤ) p (-p) q 0 1 hpq (add_neg_cancel p)
    (by omega) Z
  have h2 := shiftFunctorAdd'_assoc_inv_app (C := D) q (-q) (1 : ℤ) 0 (-p) 1 (add_neg_cancel q) hqp
    (by omega) Z
  have hL0 : ((shiftFunctorAdd' D 0 1 1 (zero_add 1)).inv.app Z) =
      ((shiftFunctorZero D ℤ).hom.app Z)⟦(1 : ℤ)⟧' := by
    rw [shiftFunctorAdd'_zero_add_inv_app]
  have hR0 : ((shiftFunctorAdd' D 1 0 1 (add_zero 1)).inv.app Z) =
      (shiftFunctorZero D ℤ).hom.app (Z⟦(1 : ℤ)⟧) := by
    rw [shiftFunctorAdd'_add_zero_inv_app]
  rw [hL0] at h2; rw [hR0] at h1
  have hComp1 : (shiftFunctorCompIsoId D q (-q) (add_neg_cancel q)).hom.app Z =
      (shiftFunctorAdd' D q (-q) 0 (add_neg_cancel q)).inv.app Z ≫
        (shiftFunctorZero D ℤ).hom.app Z := rfl
  have hComp2 : (shiftFunctorCompIsoId D p (-p) (add_neg_cancel p)).hom.app (Z⟦(1 : ℤ)⟧) =
      (shiftFunctorAdd' D p (-p) 0 (add_neg_cancel p)).inv.app (Z⟦(1 : ℤ)⟧) ≫
        (shiftFunctorZero D ℤ).hom.app (Z⟦(1 : ℤ)⟧) := rfl
  have hStep : (shiftFunctorAdd' D (-q) 1 (-p) hqp).hom.app (Z⟦q⟧) ≫
      (shiftFunctorCompIsoId D q (-q) (add_neg_cancel q)).hom.app Z⟦(1 : ℤ)⟧' =
      (shiftFunctorAdd' D q (-p) 1 (by omega)).inv.app Z := by
    rw [← cancel_epi ((shiftFunctorAdd' D (-q) 1 (-p) hqp).inv.app (Z⟦q⟧)),
      Iso.inv_hom_id_app_assoc, hComp1, Functor.map_comp, h2.symm]
  rw [hStep]
  exact h1.trans hComp2.symm

private lemma sPlusToQ_shiftOne {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p q : ℤ) (hpq : 1 + p = q) (X : C) :
    let sh : sPlusObj C p X ⟶ (sPlusObj C q X)⟦(1 : ℤ)⟧ :=
      (CochainComplex.Plus.fullyFaithfulι C).preimage
        (((CochainComplex.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫
          ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (sPlusObj C q X))
    ((DerivedCategory.Plus.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫
        (sPlusToQ C q X).hom⟦(1 : ℤ)⟧' =
      (sPlusToQ C p X).hom ≫ DerivedCategory.Plus.Q.map sh ≫
        (DerivedCategory.Plus.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X) := by
  intro sh
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  have hNat := (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.naturality (sPlusToQ C q X).hom
  dsimp only [Functor.comp_map] at hNat
  change DerivedCategory.Plus.ι.map (_ ≫ _) = DerivedCategory.Plus.ι.map (_ ≫ _ ≫ _)
  rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp,
    DerivedCategory.Plus.ι.map_comp, plusShiftOne_ι_inv p q hpq X]
  let sf (r : ℤ) : (DerivedCategory.singleFunctor C r).obj X ⟶
      DerivedCategory.Q.obj (sPlusObj C r X).obj :=
    (DerivedCategory.singleFunctorIsoCompQ C r).hom.app X
  let eQ (r : ℤ) : DerivedCategory.Q.obj (sPlusObj C r X).obj ⟶
      DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (sPlusObj C r X)) :=
    (DerivedCategory.Plus.QCompιIso C).inv.app (sPlusObj C r X)
  have hSq (r : ℤ) : DerivedCategory.Plus.ι.map (sPlusToQ C r X).hom = sf r ≫ eQ r :=
    sPlusToQ_ι_hom r X
  refine (Category.assoc _ _ _).trans ?_
  refine (cA (((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫ ·)
    hNat.symm).trans ?_
  refine (cA (((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫ ·)
    (cA (· ≫ _) (cA (shiftFunctor (DerivedCategory C) 1).map (hSq q)))).trans ?_
  refine Eq.trans ?_ (cA (· ≫ _) (hSq p)).symm
  have hNatQ : eQ p ≫ DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map sh) =
      DerivedCategory.Q.map ((CochainComplex.Plus.ι C).map sh) ≫
        (DerivedCategory.Plus.QCompιIso C).inv.app ((sPlusObj C q X)⟦(1 : ℤ)⟧) :=
    ((DerivedCategory.Plus.QCompιIso C).inv.naturality sh).symm
  have hMapQ : ((sf q ≫ eQ q)⟦(1 : ℤ)⟧') = (sf q)⟦(1 : ℤ)⟧' ≫ (eQ q)⟦(1 : ℤ)⟧' :=
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_comp _ _
  have hS : ((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫
      (sf q)⟦(1 : ℤ)⟧' =
      sf p ≫ DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 p q hpq).inv.app
          X) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj :=
    (cA (_ ≫ ·) ((shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id _)).trans <|
      (Category.comp_id _).trans <|
      (SingleFunctors.postcomp_shiftIso_inv_app (CochainComplex.singleFunctors C)
        DerivedCategory.Q 1 p q hpq X).trans (Category.id_comp _).symm
  have hShι : DerivedCategory.Q.map ((CochainComplex.Plus.ι C).map sh) =
      DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 p q hpq).inv.app X) ≫
        DerivedCategory.Q.map (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app
          (sPlusObj C q X)) := by
    dsimp only [sh]; rw [Functor.FullyFaithful.map_preimage]
    exact DerivedCategory.Q.map_comp _ _
  have hCS_inv := NatTrans.shift_app_comm (DerivedCategory.Plus.QCompιIso C).inv (1 : ℤ)
    (sPlusObj C q X)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at hCS_inv
  have hQci : DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.Q.commShiftIso (1 : ℤ)).hom.app
        (sPlusObj C q X)) ≫ (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app _ =
      (DerivedCategory.Plus.QCompιIso C).hom.app _ ≫
        DerivedCategory.Q.map (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).hom.app
          (sPlusObj C q X)) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj ≫
        (eQ q)⟦(1 : ℤ)⟧' := by
    rw [← cancel_epi ((DerivedCategory.Plus.QCompιIso C).inv.app _), Iso.inv_hom_id_app_assoc]
    exact hCS_inv.symm
  have hMain : ((DerivedCategory.singleFunctors C).shiftIso 1 p q hpq).inv.app X ≫
      ((sf q)⟦(1 : ℤ)⟧' ≫ (eQ q)⟦(1 : ℤ)⟧') ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
        (DerivedCategory.Plus.Q.obj (sPlusObj C q X)) =
      (sf p ≫ eQ p) ≫ DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map sh) ≫
        DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.Q.commShiftIso (1 : ℤ)).hom.app
          (sPlusObj C q X)) := by
    apply (cancel_mono ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
      (DerivedCategory.Plus.Q.obj (sPlusObj C q X)))).mp
    simp only [Category.assoc]
    rw [reassoc_of% hS, reassoc_of% hNatQ, hShι]
    have hL1 : (DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 p q
            hpq).inv.app X) ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj) ≫
        (eQ q)⟦(1 : ℤ)⟧' ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
          (DerivedCategory.Plus.Q.obj (sPlusObj C q X)) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
          (DerivedCategory.Plus.Q.obj (sPlusObj C q X)) =
        DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 p q hpq).inv.app X) ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj ≫
          (eQ q)⟦(1 : ℤ)⟧' :=
      (cA (_ ≫ ·) ((cA ((eQ q)⟦(1 : ℤ)⟧' ≫ ·) (Iso.inv_hom_id_app
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ))
        (DerivedCategory.Plus.Q.obj (sPlusObj C q X)))).trans (Category.comp_id _))).trans
      (Category.assoc _ _ _)
    have hR1 : (DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 p q
            hpq).inv.app X) ≫
          DerivedCategory.Q.map (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app
            (sPlusObj C q X))) ≫
        (DerivedCategory.Plus.QCompιIso C).inv.app ((sPlusObj C q X)⟦(1 : ℤ)⟧) ≫
        DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.Q.commShiftIso (1 : ℤ)).hom.app
          (sPlusObj C q X)) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
          (DerivedCategory.Plus.Q.obj (sPlusObj C q X)) =
        DerivedCategory.Q.map (((CochainComplex.singleFunctors C).shiftIso 1 p q hpq).inv.app X) ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj ≫
          (eQ q)⟦(1 : ℤ)⟧' := by
      have hCancelQ : DerivedCategory.Q.map (((CochainComplex.Plus.ι C).commShiftIso
            (1 : ℤ)).inv.app (sPlusObj C q X)) ≫
          DerivedCategory.Q.map (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).hom.app
            (sPlusObj C q X)) = 𝟙 _ := by
        rw [← DerivedCategory.Q.map_comp, Iso.inv_hom_id_app, DerivedCategory.Q.map_id]
      rw [hQci, Iso.inv_hom_id_app_assoc, Category.assoc]
      exact cA (_ ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
        (cA (· ≫ _) hCancelQ).trans (Category.id_comp _)
    exact cA (sf p ≫ ·) (hL1.trans hR1.symm)
  exact (cA (_ ≫ ·) (cA (· ≫ _) hMapQ)).trans hMain

private lemma singlePlusRightDerivedComparison_shiftOne {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (m : ℕ) (X : C) :
    let hm1 : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    singlePlusRightDerivedComparison F (m : ℤ) X ≫
        F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.singleFunctors C).shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ)
            hm1).inv.app X) ≫
        (F.rightDerivedFunctorPlus.commShiftIso (1 : ℤ)).hom.app _ =
      ((DerivedCategory.Plus.singleFunctors D).shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ)
          hm1).inv.app (F.obj X) ≫
        (shiftFunctor (DerivedCategory.Plus D) 1).map
          (singlePlusRightDerivedComparison F ((m + 1 : ℕ) : ℤ) X) := by
  intro hm1
  let p : ℤ := (m : ℤ); let q : ℤ := ((m + 1 : ℕ) : ℤ)
  let shC : sPlusObj C p X ⟶ (sPlusObj C q X)⟦(1 : ℤ)⟧ :=
    (CochainComplex.Plus.fullyFaithfulι C).preimage
      (((CochainComplex.singleFunctors C).shiftIso 1 p q hm1).inv.app X ≫
        ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (sPlusObj C q X))
  let shD : sPlusObj D p (F.obj X) ⟶ (sPlusObj D q (F.obj X))⟦(1 : ℤ)⟧ :=
    (CochainComplex.Plus.fullyFaithfulι D).preimage
      (((CochainComplex.singleFunctors D).shiftIso 1 p q hm1).inv.app (F.obj X) ≫
        ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).inv.app (sPlusObj D q (F.obj X)))
  let ψ (r : ℤ) : sPlusObj D r (F.obj X) ⟶ F.mapCochainComplexPlus.obj (sPlusObj C r X) :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) r).inv.app X)
  have hShQ_D := sPlusToQ_shiftOne p q hm1 (F.obj X)
  have hShQ_C : (sPlusToQ C p X).inv ≫
      ((DerivedCategory.Plus.singleFunctors C).shiftIso 1 p q hm1).inv.app X =
      DerivedCategory.Plus.Q.map shC ≫
        (DerivedCategory.Plus.Q.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X) ≫
        (sPlusToQ C q X).inv⟦(1 : ℤ)⟧' := by
    rw [← cancel_epi (sPlusToQ C p X).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono ((sPlusToQ C q X).hom⟦(1 : ℤ)⟧'), Category.assoc, Category.assoc,
      Category.assoc, ← (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ)).map_comp,
      Iso.inv_hom_id, (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ)).map_id]
    exact (sPlusToQ_shiftOne p q hm1 X).trans (cA (_ ≫ ·) (cA (_ ≫ ·) (Category.comp_id _).symm))
  have hMid : ψ p ≫ F.mapCochainComplexPlus.map shC ≫
      (F.mapCochainComplexPlus.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X) =
      shD ≫ (ψ q)⟦(1 : ℤ)⟧' := by
    apply (CochainComplex.Plus.fullyFaithfulι D).map_injective
    have hNatι := ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).inv.naturality (ψ q)
    dsimp only [Functor.comp_map] at hNatι
    have hFcs := NatTrans.shift_app_comm (F.mapCochainComplexPlusCompι).hom (1 : ℤ)
      (sPlusObj C q X)
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at hFcs
    have hFmap : (CochainComplex.Plus.ι D).map
        (F.mapCochainComplexPlus.map shC ≫
          (F.mapCochainComplexPlus.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X)) =
        (F.mapHomologicalComplex (.up ℤ)).map
          (((CochainComplex.singleFunctors C).shiftIso 1 p q hm1).inv.app X) ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj ≫
        ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).inv.app
          (F.mapCochainComplexPlus.obj (sPlusObj C q X)) := by
      apply (cancel_mono (((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).hom.app
          (F.mapCochainComplexPlus.obj (sPlusObj C q X)))).mp
      simp only [Functor.map_comp, Category.assoc]
      have h1 : (CochainComplex.Plus.ι D).map (F.mapCochainComplexPlus.map shC) =
          (F.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.Plus.ι C).map shC) := rfl
      rw [h1]; dsimp only [shC]
      rw [Functor.FullyFaithful.map_preimage]
      have hMC := (F.mapHomologicalComplex (.up ℤ)).map_comp
        (((CochainComplex.singleFunctors C).shiftIso 1 p q hm1).inv.app X)
        (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (sPlusObj C q X))
      refine (cA (· ≫ _) hMC).trans ?_
      have h2 : (CochainComplex.Plus.ι D).map
            ((F.mapCochainComplexPlus.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X)) ≫
          ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).hom.app
            (F.mapCochainComplexPlus.obj (sPlusObj C q X)) =
          (F.mapHomologicalComplex (.up ℤ)).map
            (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X)) ≫
          ((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app
            (sPlusObj C q X).obj := by
        simpa [Functor.mapCochainComplexPlusCompι] using hFcs
      have hCancel : (F.mapHomologicalComplex (.up ℤ)).map
            (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (sPlusObj C q X)) ≫
          (F.mapHomologicalComplex (.up ℤ)).map
            (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X)) =
          𝟙 _ := by
        rw [← (F.mapHomologicalComplex (.up ℤ)).map_comp, Iso.inv_hom_id_app,
          (F.mapHomologicalComplex (.up ℤ)).map_id]
      let A := (F.mapHomologicalComplex (.up ℤ)).map
        (((CochainComplex.singleFunctors C).shiftIso 1 p q hm1).inv.app X)
      let B := ((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app
        (sPlusObj C q X).obj
      have hLHS : (A ≫ (F.mapHomologicalComplex (.up ℤ)).map
              (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (sPlusObj C q X))) ≫
          (CochainComplex.Plus.ι D).map
              ((F.mapCochainComplexPlus.commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X)) ≫
            ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).hom.app
              (F.mapCochainComplexPlus.obj (sPlusObj C q X)) = A ≫ B := by
        refine (cA (_ ≫ ·) h2).trans <| (Category.assoc A _ _).trans <|
          (cA (A ≫ ·) (Category.assoc _ _ B).symm).trans ?_
        exact (cA (A ≫ ·) (cA (· ≫ B) hCancel)).trans (cA (A ≫ ·) (Category.id_comp B))
      have hRHS : (A ≫ B ≫ ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).inv.app
              (F.mapCochainComplexPlus.obj (sPlusObj C q X))) ≫
          ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).hom.app
            (F.mapCochainComplexPlus.obj (sPlusObj C q X)) = A ≫ B :=
        (Category.assoc A _ _).trans <| (cA (A ≫ ·) (Category.assoc B _ _)).trans <|
          (cA (A ≫ ·) (cA (B ≫ ·) (Iso.inv_hom_id_app
            ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ))
            (F.mapCochainComplexPlus.obj (sPlusObj C q X))))).trans
          (cA (A ≫ ·) (Category.comp_id B))
      exact hLHS.trans hRHS.symm
    rw [(CochainComplex.Plus.ι D).map_comp (ψ p), (CochainComplex.Plus.ι D).map_comp shD, hFmap]
    dsimp only [shD]; rw [Functor.FullyFaithful.map_preimage]
    let A := (F.mapHomologicalComplex (.up ℤ)).map
      (((CochainComplex.singleFunctors C).shiftIso 1 p q hm1).inv.app X)
    let B := ((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj
    let E := ((CochainComplex.Plus.ι D).commShiftIso (1 : ℤ)).inv.app
      (F.mapCochainComplexPlus.obj (sPlusObj C q X))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (cA (_ ≫ ·) hNatι)
    refine (cA ((CochainComplex.Plus.ι D).map (ψ p) ≫ ·) (Category.assoc A B E).symm).trans <|
      (Category.assoc ((CochainComplex.Plus.ι D).map (ψ p)) (A ≫ B) E).symm.trans <|
      Eq.trans ?_ (Category.assoc _ _ E)
    refine cA (· ≫ E) ?_
    ext k
    by_cases hk : k = p
    · subst hk
      have hAt (z : ℤ) (hz : z = q) :
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app X).f z =
            eqToHom (by subst hz; simp) := by
        subst hz
        simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
          eqToHom_map, eqToHom_trans]
      have hAt' : ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app X).f
            (p + 1) = eqToHom (by rw [show p + 1 = q by omega]; simp) := hAt (p + 1) (by omega)
      change ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X).f p ≫
          F.map ((((CochainComplex.singleFunctors C).shiftIso 1 p q hm1).inv.app X).f p) ≫
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app (sPlusObj C q X).obj).f
            p =
        (((CochainComplex.singleFunctors D).shiftIso 1 p q hm1).inv.app (F.obj X)).f p ≫
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app X).f (p + 1)
      simp only [CochainComplex.singleFunctors, HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_map,
        eqToHom_trans, NatIso.ofComponents_inv_app, HomologicalComplex.Hom.isoOfComponents_inv_f,
        Functor.mapHomologicalComplex_commShiftIso_hom_app_f, hAt']
      exact (cA (_ ≫ ·) (Category.comp_id _)).trans (eqToHom_trans _ _)
    · have hk' : k + 1 ≠ q := by omega
      change ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X).f k ≫ _ =
        (((CochainComplex.singleFunctors D).shiftIso 1 p q hm1).inv.app (F.obj X)).f k ≫
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app X).f (k + 1)
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_ne F (.up ℤ) hk,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_ne F (.up ℤ) hk']
      exact Limits.zero_comp.trans Limits.comp_zero.symm
  have hUnitSh := NatTrans.shift_app_comm F.rightDerivedFunctorPlusUnit (1 : ℤ) (sPlusObj C q X)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at hUnitSh
  have hNatU := F.rightDerivedFunctorPlusUnit.naturality shC
  have hNatCS :=
    (F.rightDerivedFunctorPlus.commShiftIso (1 : ℤ)).hom.naturality (sPlusToQ C q X).inv
  dsimp only [Functor.comp_map] at hNatU hNatCS
  change ((sPlusToQ D p (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map (ψ p) ≫
      F.rightDerivedFunctorPlusUnit.app (sPlusObj C p X) ≫
      F.rightDerivedFunctorPlus.map (sPlusToQ C p X).inv) ≫ _ =
    _ ≫ ((sPlusToQ D q (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map (ψ q) ≫
      F.rightDerivedFunctorPlusUnit.app (sPlusObj C q X) ≫
      F.rightDerivedFunctorPlus.map (sPlusToQ C q X).inv)⟦(1 : ℤ)⟧'
  simp only [Functor.map_comp, Category.assoc]
  have hNatQ := (DerivedCategory.Plus.Q.commShiftIso (1 : ℤ)).hom.naturality (ψ q)
  dsimp only [Functor.comp_map] at hNatQ
  rw [← F.rightDerivedFunctorPlus.map_comp_assoc, hShQ_C, F.rightDerivedFunctorPlus.map_comp_assoc,
    F.rightDerivedFunctorPlus.map_comp_assoc, hNatCS, ← reassoc_of% hNatU, ← reassoc_of% hUnitSh,
    ← DerivedCategory.Plus.Q.map_comp_assoc, ← DerivedCategory.Plus.Q.map_comp_assoc,
    Category.assoc (ψ p), hMid, DerivedCategory.Plus.Q.map_comp_assoc,
    ← Category.assoc ((sPlusToQ D p (F.obj X)).hom), reassoc_of% hShQ_D, reassoc_of% hNatQ]
  simp only [Category.assoc]; rfl

private lemma natIso_id_ab_eq_zsmul (φ : 𝟭 AddCommGrpCat.{u} ≅ 𝟭 AddCommGrpCat.{u}) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ (M : AddCommGrpCat.{u}) (x : M), φ.hom.app M x = u • x := by
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let u : ℤ := (φ.hom.app Z (ULift.up 1)).down
  let v : ℤ := (φ.inv.app Z (ULift.up 1)).down
  have hsmul (k : ℤ) : k • (ULift.up.{u} (1 : ℤ)) = ULift.up.{u} k := by
    apply ULift.ext; simp [zsmul_eq_mul]
  have hInv (k : ℤ) : (φ.inv.app Z (ULift.up k)).down = k * v := by
    have h : φ.inv.app Z (k • ULift.up.{u} (1 : ℤ)) = k • φ.inv.app Z (ULift.up.{u} 1) :=
      map_zsmul (φ.inv.app Z).hom k (ULift.up.{u} 1)
    rw [hsmul] at h
    exact (cA ULift.down h).trans (by change (k • ULift.up.{u} v).down = k * v; simp [zsmul_eq_mul])
  have huv : u * v = 1 := by
    have h := cA ULift.down (cH (φ.hom_inv_id_app Z) (ULift.up 1))
    have h1 : (φ.inv.app Z (φ.hom.app Z (ULift.up 1))).down = u * v := by
      have hu : φ.hom.app Z (ULift.up 1) = ULift.up u := rfl
      rw [hu, hInv]
    exact h1.symm.trans h
  have hu : u = 1 ∨ u = -1 := Int.isUnit_iff.mp ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, rfl⟩
  refine ⟨u, hu, fun M x ↦ ?_⟩
  let f : Z ⟶ M := AddCommGrpCat.ofHom
    { toFun := fun z ↦ z.down • x, map_zero' := zero_zsmul x,
      map_add' := fun a b ↦ add_zsmul x a.down b.down }
  have hnat := cH (φ.hom.naturality f) (ULift.up 1)
  have hL : (f ≫ φ.hom.app M) (ULift.up 1) = φ.hom.app M x := by
    change φ.hom.app M ((1 : ℤ) • x) = φ.hom.app M x; rw [one_zsmul]
  have hR : (φ.hom.app Z ≫ f) (ULift.up 1) = u • x := rfl
  exact hL.symm.trans (hnat.trans hR)

/-- **Bijectivity of `evalExtToHyper`**: for every scheme `X`, abelian étale sheaf `F`, and degree
`m : ℕ`, `evalExtToHyper X F m : F.H m →+ H^m(RΓ(X, F[0]))` is bijective. -/
theorem bijective_evalExtToHyper (X : Scheme.{u})
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (m : ℕ) :
    Function.Bijective (evalExtToHyper X F m) := by
  let ΓX := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}
  let RΓ := ΓX.rightDerivedFunctorPlus
  let H0 := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 0
  induction m generalizing F with
  | zero =>
    let e0 : F.H 0 ≃+ ΓX.obj F := globalSectionsAddEquivH0 X F
    have hIsoC : IsIso (H0.map (singlePlusRightDerivedComparison ΓX 0 F)) := by
      rw [singlePlusRightDerivedComparison_zero]
      exact isIso_homology_zero_singleZeroComparison ΓX F
    have hEq : ⇑(evalExtToHyper X F 0) =
        ⇑(H0.map (singlePlusRightDerivedComparison ΓX 0 F)) ∘
        ⇑((singlePlusCompHomologyIso AddCommGrpCat.{u} 0).inv.app (ΓX.obj F)) ∘ ⇑e0 := by
      funext a
      have h := evalExtToHyper_comp_ext X a (Ext.mk₀ (𝟙 F))
      rw [Ext.comp_mk₀_id] at h
      have hid : extToSinglePlusHom (Ext.mk₀ (𝟙 F)) = 𝟙 _ := by
        ext1
        change ((DerivedCategory.singleFunctors _).shiftIso (0 : ℤ) (0 : ℤ) 0
              (zero_add 0)).inv.app F ≫
            (shiftFunctor _ (0 : ℤ)).map (Ext.mk₀ (𝟙 F)).hom ≫
            (shiftFunctorCompIsoId _ (0 : ℤ) (0 : ℤ)
              (add_zero 0)).hom.app _ = 𝟙 _
        rw [Ext.mk₀_hom, ShiftedHom.mk₀, (DerivedCategory.singleFunctor _ 0).map_id,
          Category.id_comp]
        simp [SingleFunctors.shiftIso_zero_inv_app, shiftFunctorZero',
          shiftFunctorCompIsoId, shiftFunctorAdd'_zero_add_inv_app]
      change (evalExtToHyper X F 0) a =
        (H0.map (RΓ.map (extToSinglePlusHom (Ext.mk₀ (𝟙 F)))))
          ((H0.map (singlePlusRightDerivedComparison ΓX 0 F))
            (((singlePlusCompHomologyIso AddCommGrpCat.{u} 0).inv.app (ΓX.obj F)) (e0 a))) at h
      rw [hid, RΓ.map_id, H0.map_id, ConcreteCategory.id_apply] at h
      exact h
    rw [hEq]
    exact ((ConcreteCategory.isIso_iff_bijective _).mp hIsoC).comp <|
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).comp e0.bijective
  | succ m ih =>
    let I := Injective.under F; let Q := cokernel (Injective.ι F)
    let S : ShortComplex (EtSh X) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact (Injective.ι F)
    let T := singleTrianglePlus hS
    have hT : T ∈ Pretriangulated.distinguishedTriangles := singleTrianglePlus_distinguished hS
    have hTR : RΓ.mapTriangle.obj T ∈ Pretriangulated.distinguishedTriangles :=
      RΓ.map_distinguished T hT
    have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hm1' : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hRI_zero : IsZero ((H0.shift ((m + 1 : ℕ) : ℤ)).obj (RΓ.mapTriangle.obj T).obj₂) :=
      AddCommGrpCat.isZero_iff_subsingleton.mpr
        ((smallEtaleHypercohomologyPushforwardIso (𝟙 X)
            ((DerivedCategory.Plus.singleFunctor _ 0).obj I)
            ((m + 1 : ℕ) : ℤ)).addCommGroupIsoToAddEquiv.trans
          (smallEtaleHypercohomologyPushforwardSingleZeroAddEquiv (𝟙 X) I (m + 1))).subsingleton
    let φAb : 𝟭 AddCommGrpCat.{u} ≅ 𝟭 AddCommGrpCat.{u} :=
      (singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).symm ≪≫
        Functor.isoWhiskerRight
          (((DerivedCategory.Plus.singleFunctors AddCommGrpCat.{u}).shiftIso 1 (m : ℤ)
            ((m + 1 : ℕ) : ℤ) hm1').symm) (H0.shift (m : ℤ)) ≪≫
        Functor.associator
          ((DerivedCategory.Plus.singleFunctors AddCommGrpCat.{u}).functor ((m + 1 : ℕ) : ℤ))
          (shiftFunctor (DerivedCategory.Plus AddCommGrpCat.{u}) 1) (H0.shift (m : ℤ)) ≪≫
        Functor.isoWhiskerLeft
          ((DerivedCategory.Plus.singleFunctors AddCommGrpCat.{u}).functor ((m + 1 : ℕ) : ℤ))
          (H0.shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1') ≪≫
        singlePlusCompHomologyIso AddCommGrpCat.{u} ((m + 1 : ℕ) : ℤ)
    obtain ⟨u, hu, hφAb⟩ := natIso_id_ab_eq_zsmul φAb
    let θC := ((DerivedCategory.Plus.singleFunctors (EtSh X)).shiftIso 1 (m : ℤ)
      ((m + 1 : ℕ) : ℤ) hm1').inv.app (constZEtaleSheaf X)
    let ψ_m : (H0.shift (m : ℤ)).obj (RΓ.obj ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).obj
          (constZEtaleSheaf X))) ⟶
        (H0.shift ((m + 1 : ℕ) : ℤ)).obj (RΓ.obj ((DerivedCategory.Plus.singleFunctor _
          ((m + 1 : ℕ) : ℤ)).obj (constZEtaleSheaf X))) :=
      (H0.shift (m : ℤ)).map (RΓ.map θC ≫ (RΓ.commShiftIso (1 : ℤ)).hom.app _) ≫
        (H0.shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1').hom.app _
    have hψ_unit : ψ_m (unitHyperGen X m) = u • unitHyperGen X (m + 1) := by
      let u1 : ΓX.obj (constZEtaleSheaf X) :=
        ((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).unit.app
          (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1)
      have hSh := singlePlusRightDerivedComparison_shiftOne ΓX m (constZEtaleSheaf X)
      have hH := cA (H0.shift (m : ℤ)).map hSh
      simp only [Functor.map_comp] at hH
      have hNatIso := (H0.shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1').hom.naturality
        (singlePlusRightDerivedComparison ΓX ((m + 1 : ℕ) : ℤ) (constZEtaleSheaf X))
      dsimp only [Functor.comp_map] at hNatIso
      have hφAb_app (M : AddCommGrpCat.{u}) : φAb.hom.app M =
          (singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv.app M ≫
            (H0.shift (m : ℤ)).map (((DerivedCategory.Plus.singleFunctors
              AddCommGrpCat.{u}).shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1').inv.app M) ≫
            (H0.shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1').hom.app
              (((DerivedCategory.Plus.singleFunctors AddCommGrpCat.{u}).functor
                ((m + 1 : ℕ) : ℤ)).obj M) ≫
            (singlePlusCompHomologyIso AddCommGrpCat.{u} ((m + 1 : ℕ) : ℤ)).hom.app M :=
        cA (_ ≫ ·) (cA (_ ≫ ·) (Category.id_comp _))
      have hComp : (singlePlusCompHomologyIso AddCommGrpCat.{u} (m : ℤ)).inv.app _ ≫
          (H0.shift (m : ℤ)).map (singlePlusRightDerivedComparison ΓX (m : ℤ)
            (constZEtaleSheaf X)) ≫ ψ_m =
          φAb.hom.app (ΓX.obj (constZEtaleSheaf X)) ≫
          (singlePlusCompHomologyIso AddCommGrpCat.{u} ((m + 1 : ℕ) : ℤ)).inv.app _ ≫
          (H0.shift ((m + 1 : ℕ) : ℤ)).map
            (singlePlusRightDerivedComparison ΓX ((m + 1 : ℕ) : ℤ) (constZEtaleSheaf X)) := by
        rw [hφAb_app]
        dsimp only [ψ_m, RΓ, θC, EtSh]
        rw [(H0.shift (m : ℤ)).map_comp, Category.assoc, Category.assoc]
        refine (cA (_ ≫ ·) ((reassoc_of% hH) _)).trans ?_
        rw [hNatIso]
        refine cA (_ ≫ ·) <| Eq.trans ?_ (Category.assoc _ _ _).symm
        refine cA (_ ≫ ·) <| Eq.trans ?_ (Category.assoc _ _ _).symm
        refine cA (_ ≫ ·) ?_
        exact (Category.id_comp _).symm.trans <|
          (cA (· ≫ _) (Iso.hom_inv_id_app (singlePlusCompHomologyIso AddCommGrpCat.{u}
            ((m + 1 : ℕ) : ℤ)) (ΓX.obj (constZEtaleSheaf X))).symm).trans
          (Category.assoc _ _ _)
      have hApp := cH hComp u1
      simp only [ConcreteCategory.comp_apply, hφAb (ΓX.obj (constZEtaleSheaf X)) u1] at hApp
      exact hApp.trans <|
        map_zsmul (((singlePlusCompHomologyIso AddCommGrpCat.{u} ((m + 1 : ℕ) : ℤ)).inv.app
            (ΓX.obj (constZEtaleSheaf X)) ≫
          (H0.shift ((m + 1 : ℕ) : ℤ)).map
            (singlePlusRightDerivedComparison ΓX ((m + 1 : ℕ) : ℤ)
              (constZEtaleSheaf X))).hom) u u1
    have hDelta (β : Q.H m) :
        H0.homologySequenceδ (RΓ.mapTriangle.obj T) (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1
            (evalExtToHyper X Q m β) =
          u • evalExtToHyper X F (m + 1) (β.comp hS.extClass rfl) := by
      have hExt := extToSinglePlusHom_comp_extClass_shiftOne hS β
      have hR : RΓ.map θC ≫ (RΓ.commShiftIso (1 : ℤ)).hom.app _ ≫
          (RΓ.map (extToSinglePlusHom (β.comp hS.extClass rfl)))⟦(1 : ℤ)⟧' =
          RΓ.map (extToSinglePlusHom β) ≫ (RΓ.mapTriangle.obj T).mor₃ := by
        have hNatCS := (RΓ.commShiftIso (1 : ℤ)).hom.naturality
          (extToSinglePlusHom (β.comp hS.extClass rfl))
        dsimp only [Functor.comp_map] at hNatCS
        rw [← hNatCS, ← RΓ.map_comp_assoc, hExt]
        exact (cA (· ≫ _) (RΓ.map_comp _ _)).trans (Category.assoc _ _ _)
      have hSM := cA (fun k ↦ H0.shiftMap k (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1') hR
      have hL : H0.shiftMap (RΓ.map θC ≫ (RΓ.commShiftIso (1 : ℤ)).hom.app _ ≫
            (RΓ.map (extToSinglePlusHom (β.comp hS.extClass rfl)))⟦(1 : ℤ)⟧')
            (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1' =
          ψ_m ≫ (H0.shift ((m + 1 : ℕ) : ℤ)).map
            (RΓ.map (extToSinglePlusHom (β.comp hS.extClass rfl))) := by
        dsimp only [Functor.shiftMap, ψ_m]
        have hN := (H0.shiftIso 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1').hom.naturality
          (RΓ.map (extToSinglePlusHom (β.comp hS.extClass rfl)))
        dsimp only [Functor.comp_map] at hN
        rw [← Category.assoc (RΓ.map θC), Functor.map_comp, Category.assoc, hN, Category.assoc]
      have hRHS : H0.shiftMap (RΓ.map (extToSinglePlusHom β) ≫ (RΓ.mapTriangle.obj T).mor₃)
            (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1' =
          (H0.shift (m : ℤ)).map (RΓ.map (extToSinglePlusHom β)) ≫
            H0.homologySequenceδ (RΓ.mapTriangle.obj T) (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1 := by
        dsimp only [Functor.shiftMap, Functor.homologySequenceδ]
        exact (cA (· ≫ _) ((H0.shift (m : ℤ)).map_comp _ _)).trans (Category.assoc _ _ _)
      have hEv := cH (hL.symm.trans (hSM.trans hRHS)) (unitHyperGen X m)
      have hEv' : (H0.shift ((m + 1 : ℕ) : ℤ)).map
            (RΓ.map (extToSinglePlusHom (β.comp hS.extClass rfl))) (ψ_m (unitHyperGen X m)) =
          H0.homologySequenceδ (RΓ.mapTriangle.obj T) (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1
            (evalExtToHyper X Q m β) := hEv
      rw [hψ_unit] at hEv'
      have hSmul := map_zsmul ((H0.shift ((m + 1 : ℕ) : ℤ)).map
        (RΓ.map (extToSinglePlusHom (β.comp hS.extClass rfl)))).hom u (unitHyperGen X (m + 1))
      exact (hSmul.symm.trans hEv').symm
    let f₁ : AddCommGrpCat.of (I.H m) ⟶ AddCommGrpCat.of (Q.H m) :=
      AddCommGrpCat.ofHom (Sheaf.H.map S.g m)
    let g₁ : AddCommGrpCat.of (Q.H m) ⟶ AddCommGrpCat.of (F.H (m + 1)) :=
      AddCommGrpCat.ofHom
        { toFun := fun β ↦ u • (β.comp hS.extClass rfl),
          map_zero' := by simp, map_add' := fun a b ↦ by simp [smul_add] }
    let f₂ := (H0.shift (m : ℤ)).map (RΓ.mapTriangle.obj T).mor₂
    let g₂ := H0.homologySequenceδ (RΓ.mapTriangle.obj T) (m : ℤ) ((m + 1 : ℕ) : ℤ) hm1
    have h1 : f₁ ≫ AddCommGrpCat.ofHom (evalExtToHyper X Q m) =
        AddCommGrpCat.ofHom (evalExtToHyper X I m) ≫ f₂ := by
      apply AddCommGrpCat.hom_ext; ext α
      change evalExtToHyper X Q m (α.comp (Ext.mk₀ S.g) (add_zero m)) =
        f₂ (evalExtToHyper X I m α)
      dsimp only [evalExtToHyper, AddMonoidHom.coe_mk, ZeroHom.coe_mk, f₂]
      rw [extToSinglePlusHom_comp_mk₀, RΓ.map_comp, Functor.map_comp]; rfl
    have h2 : g₁ ≫ AddCommGrpCat.ofHom (evalExtToHyper X F (m + 1)) =
        AddCommGrpCat.ofHom (evalExtToHyper X Q m) ≫ g₂ := by
      apply AddCommGrpCat.hom_ext; ext β
      change evalExtToHyper X F (m + 1) (u • (β.comp hS.extClass rfl)) =
        g₂ (evalExtToHyper X Q m β)
      rw [map_zsmul, hDelta β]
    have hfg1 : f₁ ≫ g₁ = 0 := by
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro α
      change u • ((α.comp (Ext.mk₀ S.g) (add_zero m)).comp hS.extClass rfl) = 0
      have h0 : (α.comp (Ext.mk₀ S.g) (add_zero m)).comp hS.extClass rfl = 0 := by
        simp only [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
          Ext.comp_zero]
      rw [h0, smul_zero]
    have hg1 : Function.Surjective g₁ := fun c ↦ by
      have hc0 : c.comp (Ext.mk₀ S.f) (add_zero (m + 1)) = 0 := Subsingleton.elim _ _
      obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ (constZEtaleSheaf X) hS c hc0 rfl
      refine ⟨u • β, ?_⟩
      change u • ((u • β).comp hS.extClass rfl) = c
      rcases hu with rfl | rfl <;> simp [hβ]
    have hExR3 := H0.homologySequence_exact₃ (RΓ.mapTriangle.obj T) hTR (m : ℤ) _ hm1
    have hExR1 := H0.homologySequence_exact₁ (RΓ.mapTriangle.obj T) hTR (m : ℤ) _ hm1
    have hg2 : Function.Surjective g₂ :=
      (AddCommGrpCat.epi_iff_surjective _).mp (hExR1.epi_f (hRI_zero.eq_of_tgt _ _))
    exact bijective_of_rightExactSquare h1 h2 hfg1 hg1 hg2
      ((ShortComplex.ab_exact_iff _).mp hExR3) (ih I).2 (ih Q)

/-- Explicit formula for the `hom` component of `singlePlusCompHomologyIso`. -/
theorem singlePlusCompHomologyIso_hom_app {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) (Y : C) :
    (singlePlusCompHomologyIso C p).hom.app Y =
      (DerivedCategory.homologyFunctorFactors C p).hom.app
          ((CochainComplex.singleFunctor C p).obj Y) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p Y).hom := by
  exact (Category.id_comp _).trans <|
    (cA (· ≫ _) ((DerivedCategory.homologyFunctor C p).map_id _)).trans <|
    (Category.id_comp _).trans <|
    (cA (· ≫ _) ((DerivedCategory.homologyFunctor C p).map_id _)).trans <|
    (Category.id_comp _).trans (Category.id_comp _)

private lemma mapDPlusSingleIso_inv_comp_homologyIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ) (X : C₁) :
    (DerivedCategory.Plus.homologyFunctor C₂ p).map ((mapDPlusSingleIso G p).inv.app X) ≫
        (mapDPlusHomologyIso G p).hom.app ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) ≫
        G.map ((singlePlusCompHomologyIso C₁ p).hom.app X) =
      (singlePlusCompHomologyIso C₂ p).hom.app (G.obj X) := by
  let K := (CochainComplex.singleFunctor C₁ p).obj X
  have hL : (DerivedCategory.Plus.homologyFunctor C₂ p).map ((mapDPlusSingleIso G p).inv.app X) =
      (DerivedCategory.homologyFunctor C₂ p).map
        ((G.mapDerivedCategorySingleFunctor p).inv.app X) :=
    cA (DerivedCategory.homologyFunctor C₂ p).map (mapDPlusSingleIso_iota_inv' G p X)
  have hSingle : (DerivedCategory.homologyFunctor C₂ p).map
        ((G.mapDerivedCategorySingleFunctor p).inv.app X) ≫
      (DerivedCategory.homologyFunctor C₂ p).map (G.mapDerivedCategoryFactors.hom.app K) =
      (DerivedCategory.homologyFunctor C₂ p).map (DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X)) := by
    rw [← Functor.map_comp]; congr 1
    simp [K, Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ]
  let L₁ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor C₂ p) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (G.mapHomologicalComplex (.up ℤ))
        (DerivedCategory.homologyFunctorFactors C₂ p)⟩
  let L₂ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
      (DerivedCategory.homologyFunctor C₁ p ⋙ G) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ p) G⟩
  have hLift := @Localization.liftNatTrans_app _ _ _ _ DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (.up ℤ)) _ _ _ _ _
    (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p)
    (DerivedCategory.homologyFunctor C₁ p ⋙ G) L₁ L₂
    (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom K
  have hApp : (mapDPlusHomologyIso G p).hom.app ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
      (DerivedCategory.homologyFunctor C₂ p).map (G.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors C₂ p).hom.app
          ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom.app K ≫
        G.map ((DerivedCategory.homologyFunctorFactors C₁ p).inv.app K) := by
    have hMap : (mapDPlusHomologyIso G p).hom.app
          ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
        (@Localization.liftNatIso _ _ _ _ DerivedCategory.Q
          (HomologicalComplex.quasiIso C₁ (.up ℤ)) _ _ _ _ _
          (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p)
          (DerivedCategory.homologyFunctor C₁ p ⋙ G) L₁ L₂
          (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p)).hom.app
          (DerivedCategory.Q.obj K) := by
      exact (Category.id_comp _).trans <|
        (cA (· ≫ _) ((DerivedCategory.homologyFunctor C₂ p).map_id _)).trans <|
        (Category.id_comp _).trans <| (Category.id_comp _).trans (Category.comp_id _)
    rw [hMap, Localization.liftNatIso_hom, hLift]
    dsimp only [Localization.Lifting.iso, L₁, L₂]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.assoc,
      Category.id_comp, Category.comp_id]
    rfl
  have h1 : (DerivedCategory.Plus.homologyFunctor C₂ p).map ((mapDPlusSingleIso G p).inv.app X) ≫
      (mapDPlusHomologyIso G p).hom.app ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
      (DerivedCategory.homologyFunctor C₂ p).map (DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X)) ≫
      (DerivedCategory.homologyFunctorFactors C₂ p).hom.app
        ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
      (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom.app K ≫
      G.map ((DerivedCategory.homologyFunctorFactors C₁ p).inv.app K) := by
    refine (congrArg₂ CategoryStruct.comp hL hApp).trans ?_
    exact (Category.assoc _ _ _).symm.trans (cA (· ≫ _) hSingle)
  let L := (CochainComplex.singleFunctor C₂ p).obj (G.obj X)
  let φ := (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X
  have hMid : ((DerivedCategory.homologyFunctor C₂ p).map (DerivedCategory.Q.map φ) ≫
        (DerivedCategory.homologyFunctorFactors C₂ p).hom.app
          ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom.app K ≫
        G.map ((DerivedCategory.homologyFunctorFactors C₁ p).inv.app K)) ≫
      G.map ((DerivedCategory.homologyFunctorFactors C₁ p).hom.app K ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p X).hom) =
      (DerivedCategory.homologyFunctorFactors C₂ p).hom.app L ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p (G.obj X)).hom := by
    simp only [Functor.map_comp, Category.assoc]
    have hNatC2 := (DerivedCategory.homologyFunctorFactors C₂ p).hom.naturality φ
    dsimp only [Functor.comp_map] at hNatC2
    rw [reassoc_of% hNatC2, ← G.map_comp_assoc, Iso.inv_hom_id_app, G.map_id, Category.id_comp]
    congr 1
    rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
    apply (cancel_epi (L.homologyπ p)).mp
    rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    have hπNat : L.homologyπ p ≫ (HomologicalComplex.homologyFunctor C₂ (.up ℤ) p).map φ =
        HomologicalComplex.cyclesMap φ p ≫
          ((G.mapHomologicalComplex (.up ℤ)).obj K).homologyπ p :=
      HomologicalComplex.homologyπ_naturality φ p
    have hMapπ : ((G.mapHomologicalComplex (.up ℤ)).obj K).homologyπ p ≫
          ((K.sc p).mapHomologyIso G).hom =
        ((K.sc p).mapCyclesIso G).hom ≫ G.map (K.homologyπ p) := by
      let hl := (K.sc p).homologyData.left
      change ((K.sc p).map G).homologyπ ≫ ((K.sc p).mapHomologyIso G).hom =
        ((K.sc p).mapCyclesIso G).hom ≫ G.map ((K.sc p).homologyπ)
      rw [hl.mapHomologyIso_eq G, hl.mapCyclesIso_eq G]
      simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Iso.symm_hom, Iso.symm_inv,
        ShortComplex.homologyπ, ShortComplex.LeftHomologyData.homologyIso, Category.assoc,
        Iso.hom_inv_id_assoc,
        ShortComplex.LeftHomologyData.leftHomologyπ_comp_leftHomologyIso_hom_assoc,
        ShortComplex.LeftHomologyData.map_π, ← G.map_comp,
        ShortComplex.LeftHomologyData.π_comp_leftHomologyIso_inv_assoc]
    rw [reassoc_of% hπNat, reassoc_of% hMapπ, ← G.map_comp,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    apply (cancel_mono (G.map (HomologicalComplex.singleObjXSelf (.up ℤ) p X).inv)).mp
    have hCycI : ((K.sc p).mapCyclesIso G).hom ≫ G.map (K.iCycles p) =
        ((G.mapHomologicalComplex (.up ℤ)).obj K).iCycles p :=
      ShortComplex.mapCyclesIso_hom_iCycles (K.sc p) G
    rw [Category.assoc, Category.assoc, ← G.map_comp,
      HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, hCycI, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc]
    exact cA (L.iCycles p ≫ ·)
      (HomologicalComplex.singleMapHomologicalComplex_inv_app_self G (.up ℤ) p X)
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg₂ CategoryStruct.comp h1 (cA G.map (singlePlusCompHomologyIso_hom_app p X))).trans <|
    hMid.trans (singlePlusCompHomologyIso_hom_app p (G.obj X)).symm

/-- **Cup-product compatibility of `projBaseChangeMap`**: over a strictly Henselian local base
`f : Spec A ⟶ S`, transporting `projSpaceHigherDirectImageCupHom` through `projBaseChangeMap` and
`evalExtToHyper` agrees with Yoneda composition with `projSpaceHyperplaneExtClass` over `Spec A`
applied to the transported `H⁰` class on `ℙ^{N-1}_A`. -/
theorem projBaseChange_cup_compat {S : Scheme.{u}} (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S) (N n : ℕ) [NeZero n]
    (hnS : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (j : Fin N)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
      AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] :
    let πS := projSpaceProj S N
    let fP := projSpaceBaseChangeMap f N
    let hnPS := isUnit_natCast_of_hom πS hnS; let hnA := isUnit_natCast_of_hom f hnS
    let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
    let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
    let H2j := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} ((2 * j.val : ℕ) : ℤ)
    let eRec := (πS.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
      S.smallEtaleTopology (projSpaceOver S N).smallEtaleTopology (2 * j.val)).app
      (smallEtaleTateTwist (projSpaceOver S N) n i)
    let G₁ := PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙ ΓA
    let tPf_S := smallEtaleTateTwistPushforwardHom πS n hnS (i - j.val)
    let tPb_ij := smallEtaleTateTwistPullbackHom fP n hnPS (i - j.val)
    let F_ijS := smallEtaleTateTwist (projSpaceOver S N) n (i - j.val)
    let F_ijA := smallEtaleTateTwist (projSpaceOver (Spec (.of A)) N) n (i - j.val)
    ∀ x : G₁.obj (smallEtaleTateTwist S n (i - j.val)),
      (H2j.map (ΓPA.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor _ 0).map
            (smallEtaleTateTwistPullbackHom fP n hnPS i))))
        (projBaseChangeMap A f N ((2 * j.val : ℕ) : ℤ)
          (smallEtaleTateTwist (projSpaceOver S N) n i)
          (G₁.map (projSpaceHigherDirectImageCupHom S N n hnS i j ≫ eRec.inv) x)) =
      evalExtToHyper (projSpaceOver (Spec (.of A)) N)
        (smallEtaleTateTwist (projSpaceOver (Spec (.of A)) N) n i) (2 * j.val)
        (((globalSectionsAddEquivH0 (projSpaceOver (Spec (.of A)) N) F_ijA).symm
            ((G₁.map tPf_S ≫ (projBaseChangeNat A f N).app F_ijS ≫ ΓPA.map tPb_ij) x)).comp
          (projSpaceHyperplaneExtClass (Spec (.of A)) N n hnA i j.val)
          (zero_add (2 * j.val))) := by
  intro πS fP hnPS hnA ΓA ΓPA H2j eRec G₁ tPf_S tPb_ij F_ijS F_ijA x
  let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
  let p : ℤ := ((2 * j.val : ℕ) : ℤ)
  let F_iS := smallEtaleTateTwist (projSpaceOver S N) n i
  let F_iA := smallEtaleTateTwist (projSpaceOver (Spec (.of A)) N) n i
  let γS := projSpaceHyperplaneExtClass S N n hnS i j.val
  let γA := projSpaceHyperplaneExtClass (Spec (.of A)) N n hnA i j.val
  let tPb_i := smallEtaleTateTwistPullbackHom fP n hnPS i
  let spl : (DerivedCategory.Plus.singleFunctor _ p).obj (smallEtaleTateTwist S n (i - j.val)) ⟶
      (πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS) :=
    projSpaceDerivedSplittingSummand S N n hnS i j
  have hSpl : spl =
      (DerivedCategory.Plus.singleFunctor _ p).map tPf_S ≫
        singlePlusRightDerivedComparison (πS.smallEtalePushforward AddCommGrpCat.{u}) p F_ijS ≫
        (πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          (extToSinglePlusHom γS) := rfl
  have hCup : projSpaceHigherDirectImageCupHom S N n hnS i j ≫ eRec.inv =
      ((singlePlusCompHomologyIso _ p).inv.app (smallEtaleTateTwist S n (i - j.val))) ≫
        (DerivedCategory.Plus.homologyFunctor _ p).map spl := by
    have h1 : projSpaceHigherDirectImageCupHom S N n hnS i j ≫ eRec.inv =
        ((singlePlusCompHomologyIso _ p).inv.app (smallEtaleTateTwist S n (i - j.val))) ≫
          ((DerivedCategory.Plus.homologyFunctor _ p).map spl ≫ eRec.hom) ≫ eRec.inv :=
      Category.assoc _ _ _
    have h2 : ((DerivedCategory.Plus.homologyFunctor _ p).map spl ≫ eRec.hom) ≫ eRec.inv =
        (DerivedCategory.Plus.homologyFunctor _ p).map spl :=
      (Category.assoc _ _ _).trans <|
        (cA ((DerivedCategory.Plus.homologyFunctor _ p).map spl ≫ ·) eRec.hom_inv_id).trans
        (Category.comp_id _)
    exact h1.trans (cA (((singlePlusCompHomologyIso _ p).inv.app _) ≫ ·) h2)
  have hNatH : G₁.map ((DerivedCategory.Plus.homologyFunctor _ p).map spl) ≫
      (mapDPlusHomologyIso G₁ p).inv.app
        ((πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS)) =
      (mapDPlusHomologyIso G₁ p).inv.app
        ((DerivedCategory.Plus.singleFunctor _ p).obj (smallEtaleTateTwist S n (i - j.val))) ≫
      H2j.map ((mapDPlus G₁).map spl) :=
    (mapDPlusHomologyIso G₁ p).inv.naturality spl
  have hSinH : G₁.map ((singlePlusCompHomologyIso _ p).inv.app
          (smallEtaleTateTwist S n (i - j.val))) ≫
        (mapDPlusHomologyIso G₁ p).inv.app _ =
      (singlePlusCompHomologyIso AddCommGrpCat.{u} p).inv.app
          (G₁.obj (smallEtaleTateTwist S n (i - j.val))) ≫
        H2j.map ((mapDPlusSingleIso G₁ p).inv.app (smallEtaleTateTwist S n (i - j.val))) := by
    apply (cancel_mono ((mapDPlusHomologyIso G₁ p).hom.app _)).mp
    apply (cancel_mono (G₁.map ((singlePlusCompHomologyIso _ p).hom.app _))).mp
    have hL : (G₁.map ((singlePlusCompHomologyIso _ p).inv.app
            (smallEtaleTateTwist S n (i - j.val))) ≫
          (mapDPlusHomologyIso G₁ p).inv.app _) ≫
        (mapDPlusHomologyIso G₁ p).hom.app _ ≫
        G₁.map ((singlePlusCompHomologyIso _ p).hom.app _) =
        𝟙 (G₁.obj (smallEtaleTateTwist S n (i - j.val))) := by
      rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← G₁.map_comp, Iso.inv_hom_id_app, G₁.map_id]
      rfl
    have hR : ((singlePlusCompHomologyIso AddCommGrpCat.{u} p).inv.app
            (G₁.obj (smallEtaleTateTwist S n (i - j.val))) ≫
          (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} p).map
            ((mapDPlusSingleIso G₁ p).inv.app (smallEtaleTateTwist S n (i - j.val)))) ≫
        (mapDPlusHomologyIso G₁ p).hom.app _ ≫
        G₁.map ((singlePlusCompHomologyIso _ p).hom.app _) =
        𝟙 (G₁.obj (smallEtaleTateTwist S n (i - j.val))) := by
      rw [Category.assoc,
        mapDPlusSingleIso_inv_comp_homologyIso G₁ p (smallEtaleTateTwist S n (i - j.val)),
        Iso.inv_hom_id_app]
      rfl
    rw [Category.assoc, Category.assoc]
    exact hL.trans hR.symm
  have hD : (mapDPlusSingleIso G₁ p).inv.app (smallEtaleTateTwist S n (i - j.val)) ≫
      (mapDPlus G₁).map spl ≫
      (projBaseChangeDerived A f N).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS) ≫
      ΓPA.rightDerivedFunctorPlus.map ((mapDPlusSingleIso (eB fP) 0).hom.app F_iS) ≫
      ΓPA.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor _ 0).map tPb_i) =
      (DerivedCategory.Plus.singleFunctor AddCommGrpCat.{u} p).map
        (G₁.map tPf_S ≫ (projBaseChangeNat A f N).app F_ijS ≫ ΓPA.map tPb_ij) ≫
      singlePlusRightDerivedComparison ΓPA p F_ijA ≫
      ΓPA.rightDerivedFunctorPlus.map (extToSinglePlusHom γA) := by
    rw [hSpl]
    simp only [Functor.map_comp, Category.assoc]
    have hNatM := (mapDPlusSingleIso G₁ p).inv.naturality tPf_S
    have hNatBC := (projBaseChangeDerived A f N).naturality (extToSinglePlusHom γS)
    dsimp only [Functor.comp_map] at hNatM hNatBC
    have hId : extToSinglePlusHom (Ext.mapExactFunctor (eB fP) γS) ≫
        (mapDPlusSingleIso (eB fP) 0).inv.app (smallEtaleTateTwist (projSpaceOver S N) n i) ≫
        (mapDPlusSingleIso (eB fP) 0).hom.app (smallEtaleTateTwist (projSpaceOver S N) n i) =
        extToSinglePlusHom (Ext.mapExactFunctor (eB fP) γS) :=
      (cA (_ ≫ ·) (Iso.inv_hom_id_app (mapDPlusSingleIso (eB fP) 0) _)).trans (Category.comp_id _)
    dsimp only [F_iS]
    rw [← reassoc_of% hNatM, reassoc_of% hNatBC,
      reassoc_of% (projBaseChangeDerived_singlePlusComparison A f N p F_ijS),
      ← ΓPA.rightDerivedFunctorPlus.map_comp_assoc,
      ← ΓPA.rightDerivedFunctorPlus.map_comp_assoc,
      mapDPlus_extToSinglePlusHom (eB fP) γS,
      Category.assoc, hId,
      ← ΓPA.rightDerivedFunctorPlus.map_comp,
      ← extToSinglePlusHom_comp_mk₀,
      projSpaceHyperplaneExtClass_pullback_exact f N n hnS i j.val,
      extToSinglePlusHom_mk₀_comp,
      ΓPA.rightDerivedFunctorPlus.map_comp,
      ← reassoc_of% (singlePlusRightDerivedComparison_naturality ΓPA p tPb_ij)]
  rw [evalExtToHyper_comp_ext, (globalSectionsAddEquivH0 _ F_ijA).apply_symm_apply]
  have hFinal : G₁.map (projSpaceHigherDirectImageCupHom S N n hnS i j ≫ eRec.inv) ≫
      projBaseChangeMap A f N p F_iS ≫
      H2j.map (ΓPA.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor _ 0).map tPb_i)) =
      (G₁.map tPf_S ≫ (projBaseChangeNat A f N).app F_ijS ≫ ΓPA.map tPb_ij) ≫
      (singlePlusCompHomologyIso AddCommGrpCat.{u} p).inv.app (ΓPA.obj F_ijA) ≫
      H2j.map (singlePlusRightDerivedComparison ΓPA p F_ijA) ≫
      H2j.map (ΓPA.rightDerivedFunctorPlus.map (extToSinglePlusHom γA)) := by
    have hCupG : G₁.map (projSpaceHigherDirectImageCupHom S N n hnS i j ≫ eRec.inv) =
        G₁.map ((singlePlusCompHomologyIso _ p).inv.app (smallEtaleTateTwist S n (i - j.val))) ≫
          G₁.map ((DerivedCategory.Plus.homologyFunctor _ p).map spl) :=
      (cA G₁.map hCup).trans (G₁.map_comp _ _)
    have hPBC : projBaseChangeMap A f N p F_iS =
        (mapDPlusHomologyIso G₁ p).inv.app
            ((πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS)) ≫
          H2j.map ((projBaseChangeDerived A f N).app
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS)) ≫
          H2j.map (ΓPA.rightDerivedFunctorPlus.map
              ((mapDPlusSingleIso (eB fP) 0).hom.app F_iS)) := rfl
    have hFinal' : (G₁.map ((singlePlusCompHomologyIso _ p).inv.app
            (smallEtaleTateTwist S n (i - j.val))) ≫
          G₁.map ((DerivedCategory.Plus.homologyFunctor _ p).map spl)) ≫
        ((mapDPlusHomologyIso G₁ p).inv.app
            ((πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS)) ≫
          H2j.map ((projBaseChangeDerived A f N).app
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F_iS)) ≫
          H2j.map (ΓPA.rightDerivedFunctorPlus.map
              ((mapDPlusSingleIso (eB fP) 0).hom.app F_iS))) ≫
        H2j.map (ΓPA.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor _ 0).map tPb_i)) =
        (G₁.map tPf_S ≫ (projBaseChangeNat A f N).app F_ijS ≫ ΓPA.map tPb_ij) ≫
        (singlePlusCompHomologyIso AddCommGrpCat.{u} p).inv.app (ΓPA.obj F_ijA) ≫
        H2j.map (singlePlusRightDerivedComparison ΓPA p F_ijA) ≫
        H2j.map (ΓPA.rightDerivedFunctorPlus.map (extToSinglePlusHom γA)) := by
      simp only [Category.assoc]
      rw [reassoc_of% hNatH, reassoc_of% hSinH]
      have hHD := cA H2j.map hD
      simp only [Functor.map_comp, Category.assoc] at hHD ⊢
      have hNatS := ((singlePlusCompHomologyIso AddCommGrpCat.{u} p).inv).naturality
        (G₁.map tPf_S ≫ (projBaseChangeNat A f N).app F_ijS ≫ ΓPA.map tPb_ij)
      dsimp only [Functor.comp_map, Functor.id_map] at hNatS
      simp only [Functor.map_comp, Category.assoc] at hNatS
      dsimp only [H2j] at hHD ⊢
      rw [hHD, ← reassoc_of% hNatS]
    exact (congrArg₂ CategoryStruct.comp hCupG (cA (· ≫ _) hPBC)).trans hFinal'
  have hFinalX := cH hFinal x
  simp only [ConcreteCategory.comp_apply] at hFinalX
  exact hFinalX

end ExtHypercohomologyComparison

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
