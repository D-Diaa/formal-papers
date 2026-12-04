/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.HigherDirectImage
public import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
public import TauCeti.RingTheory.StrictHenselization.Algebra
public import TauCeti.RingTheory.StrictHenselization.Henselian

import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.Etale.Basic
import TauCeti.Algebra.Category.CommAlgCat.SmallFilteredColimit
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Derived Functor Transport and Single-Sheaf Pullback Spreading-Out

We establish the bounded-below derived functor transport infrastructure and the SGA 4 Exposé VII
§5.8 single-sheaf pullback spreading-out and Čech acyclicity theorem needed for stalk-level proper
base change on `π : ℙ^{N-1}_{Spec R} → Spec R`:

1. Bounded-below derived functor transport (`mapDPlus`, `rightDerivedPlusCompExactIso`,
   `singleTrianglePlus`).
2. Preservation of injective abelian étale sheaves along étale pullbacks (`etalePullback_injective`)
   and single-sheaf pullback spreading-out / Čech acyclicity (`pb_vanish_descend`,
   `pb_section_descend`, `subsingleton_H_succ_pullback_injective`) over cofiltered QCQS limits with
   affine transitions.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme TauCeti.StrictHenselization
open PaperLib
open scoped PaperLib

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

private abbrev Ab := AddCommGrpCat
private abbrev etT (S : Scheme.{u}) := S.smallEtaleTopology
private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology Ab.{u}
private abbrev sb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange
private abbrev sP {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f
private abbrev sbP {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f
private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePushforward f Ab.{u}
private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePullback Ab.{u} f
private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleAdjunction Ab.{u} f
private abbrev pC := @PaperLib.EtaleCohomology.smallEtalePushforwardComp
private abbrev pE := @PaperLib.EtaleCohomology.smallEtalePushforwardEq
private abbrev bC := @PaperLib.EtaleCohomology.smallEtalePullbackComp
private abbrev bE := @PaperLib.EtaleCohomology.smallEtalePullbackEq
private abbrev bCE {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : k = f ≫ g) :=
  (PaperLib.EtaleCohomology.smallEtaleBaseChangeEq h).trans
    (PaperLib.EtaleCohomology.smallEtaleBaseChangeComp f g)
private abbrev cbc := @PaperLib.EtaleCohomology.coneBaseChangeIso
private abbrev uZ (G : Ab.{u}) := AddCommGrpCat.uliftZMultiplesAddEquiv G
private abbrev qcs (X : Scheme.{u}) := CompactSpace X ∧ QuasiSeparatedSpace X
private abbrev UL (m : ℕ) := ULift.{u} (Fin m)
private abbrev etFgt (X : Scheme.{u}) := Scheme.Etale.forget X ⋙ Over.forget X
private abbrev cA := @congrArg
private abbrev cH := @ConcreteCategory.congr_hom

/-! ### 1. Bounded-Below Derived Functor Transport and Single-Complex Triangles -/

section DerivedHelpers
variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
/-- Lift an exact additive functor `G : C₁ ⥤ C₂` to
`DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂`. -/
@[expose] def mapDPlus [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  ObjectProperty.lift _ (DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory) fun K ↦ by
    obtain ⟨n, hn⟩ := K.property; have : K.obj.IsGE n := hn
    obtain ⟨K₀, _, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj n
    have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (.up ℤ)).obj K₀) n := inferInstance
    let eObj : DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj K₀) ≅
        G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj K) :=
      G.mapDerivedCategoryFactors.symm.app K₀ ≪≫ G.mapDerivedCategory.mapIso eK.symm
    exact ⟨n, DerivedCategory.TStructure.t.isGE_of_iso eObj n⟩
instance instCommShiftMapDPlus [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (mapDPlus G).CommShift ℤ := ObjectProperty.commShiftLift ..
/-- Compatibility of `mapDPlus G` with `DerivedCategory.Plus.ι`. -/
@[expose] def mapDPlusCompIotaIso [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    mapDPlus G ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory :=
  ObjectProperty.liftCompιIso ..
instance instCommShiftMapDPlusCompIotaIso [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    NatTrans.CommShift (mapDPlusCompIotaIso G).hom ℤ :=
  ObjectProperty.commShift_liftCompιIso_hom ..
instance instIsTriangulatedMapDPlus [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (mapDPlus G).IsTriangulated := by
  rw [Functor.isTriangulated_iff_comp_right (mapDPlusCompIotaIso G)]
  infer_instance
/-- Factorization isomorphism `G.mapCochainComplexPlus ⋙ Q ≅ Q ⋙ mapDPlus G`. -/
@[expose] def mapDPlusFactors [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅ DerivedCategory.Plus.Q ⋙ mapDPlus G :=
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G.mapCochainComplexPlus
      (DerivedCategory.Plus.QCompιIso C₂) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapCochainComplexPlusCompι DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (CochainComplex.Plus.ι C₁)
        G.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C₁).symm G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft DerivedCategory.Plus.Q (mapDPlusCompIotaIso G).symm
instance instCommShiftMapDPlusFactors [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    NatTrans.CommShift (mapDPlusFactors G).hom ℤ := by
  let a₁ := (Functor.associator G.mapCochainComplexPlus DerivedCategory.Plus.Q
      DerivedCategory.Plus.ι).hom ≫
    Functor.whiskerLeft G.mapCochainComplexPlus (DerivedCategory.Plus.QCompιIso C₂).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight G.mapCochainComplexPlusCompι.hom DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom
  let b₁ := Functor.whiskerLeft (CochainComplex.Plus.ι C₁) G.mapDerivedCategoryFactors.inv ≫
    (Functor.associator _ _ _).inv
  let c₁ := Functor.whiskerRight (DerivedCategory.Plus.QCompιIso C₁).inv G.mapDerivedCategory
  let c₂ := (Functor.associator DerivedCategory.Plus.Q DerivedCategory.Plus.ι
      G.mapDerivedCategory).hom ≫
    Functor.whiskerLeft DerivedCategory.Plus.Q (mapDPlusCompIotaIso G).inv ≫
    (Functor.associator _ _ _).inv
  have _ := NatTrans.CommShift.of_iso_inv (mapDPlusCompIotaIso G) ℤ
  have _ : NatTrans.CommShift a₁ ℤ := inferInstance
  have _ : NatTrans.CommShift b₁ ℤ := inferInstance
  have _ : NatTrans.CommShift c₁ ℤ := inferInstance
  have _ : NatTrans.CommShift c₂ ℤ := inferInstance
  refine NatTrans.CommShift.of_comp_faithful DerivedCategory.Plus.ι ?_
  have hEq : Functor.whiskerRight (mapDPlusFactors G).hom DerivedCategory.Plus.ι =
      a₁ ≫ b₁ ≫ c₁ ≫ c₂ := by ext K; dsimp [mapDPlusFactors, a₁, b₁, c₁, c₂]; simp
  rw [hEq]; infer_instance
/-- Commutation of `mapDPlus G` with `DerivedCategory.Plus.singleFunctor`. -/
@[expose] def mapDPlusSingleIso [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C₁ p ⋙ mapDPlus G ≅
      G ⋙ DerivedCategory.Plus.singleFunctor C₂ p :=
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C₁ p) (mapDPlusCompIotaIso G) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₁ p) G.mapDerivedCategory ≪≫
      G.mapDerivedCategorySingleFunctor p ≪≫
      Functor.isoWhiskerLeft G (DerivedCategory.Plus.singleFunctorιIso C₂ p).symm ≪≫
      (Functor.associator _ _ _).symm
private lemma ffWR_hom {C D J : Type*} [Category* C] [Category* D] [Category* J] {F : C ⥤ D}
    (hF : F.FullyFaithful) {G H : J ⥤ C} (e : G ⋙ F ≅ H ⋙ F) (X : J) :
    F.map (((hF.whiskeringRight J).preimageIso e).hom.app X) = e.hom.app X :=
  NatTrans.congr_app ((hF.whiskeringRight J).map_preimage e.hom) X
private lemma ffWR_inv {C D J : Type*} [Category* C] [Category* D] [Category* J] {F : C ⥤ D}
    (hF : F.FullyFaithful) {G H : J ⥤ C} (e : G ⋙ F ≅ H ⋙ F) (X : J) :
    F.map (((hF.whiskeringRight J).preimageIso e).inv.app X) = e.inv.app X :=
  NatTrans.congr_app ((hF.whiskeringRight J).map_preimage e.inv) X
/-- Action of `DerivedCategory.Plus.ι` on `(mapDPlusFactors F).inv`. -/
lemma mapDPlusFactors_iota_inv [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus C₁) :
    DerivedCategory.Plus.ι.map ((mapDPlusFactors F).inv.app K) =
      F.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso C₁).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K.obj ≫
        (DerivedCategory.Plus.QCompιIso C₂).inv.app (F.mapCochainComplexPlus.obj K) := by
  change DerivedCategory.TStructure.t.plus.ι.map ((mapDPlusFactors F).inv.app K) = _
  rw [mapDPlusFactors, ffWR_inv]
  simp only [mapDPlusCompIotaIso, ObjectProperty.liftCompιIso, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.mapCochainComplexPlusCompι_inv_app, Category.id_comp,
    Category.comp_id, Category.assoc]
  dsimp only [Iso.symm, Iso.refl, NatTrans.id_app, ObjectProperty.ι_obj]
  rw [show DerivedCategory.Q.map (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K.obj)) ≫
      (DerivedCategory.Plus.QCompιIso C₂).inv.app (F.mapCochainComplexPlus.obj K) =
      (DerivedCategory.Plus.QCompιIso C₂).inv.app (F.mapCochainComplexPlus.obj K) from
    (cA (· ≫ _) (CategoryTheory.Functor.map_id DerivedCategory.Q _)).trans (Category.id_comp _)]
  exact Category.id_comp _
/-- Action of `DerivedCategory.Plus.ι` on `(mapDPlusFactors F).hom`. -/
lemma mapDPlusFactors_iota_hom [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus C₁) :
    DerivedCategory.Plus.ι.map ((mapDPlusFactors F).hom.app K) =
      (DerivedCategory.Plus.QCompιIso C₂).hom.app (F.mapCochainComplexPlus.obj K) ≫
        F.mapDerivedCategoryFactors.inv.app K.obj ≫
        F.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso C₁).inv.app K) := by
  change DerivedCategory.TStructure.t.plus.ι.map ((mapDPlusFactors F).hom.app K) = _
  rw [mapDPlusFactors, ffWR_hom]
  simp only [mapDPlusCompIotaIso, ObjectProperty.liftCompιIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.mapCochainComplexPlusCompι_hom_app, Category.id_comp]
  dsimp only [Iso.symm, Iso.refl, NatTrans.id_app, ObjectProperty.ι_obj]
  exact cA (_ ≫ ·) <| ((cA (· ≫ _) (CategoryTheory.Functor.map_id DerivedCategory.Q _)).trans
    (Category.id_comp _)).trans (cA (_ ≫ ·) (Category.comp_id _))
/-- Action of `DerivedCategory.Plus.ι` on `(mapDPlusSingleIso F p).inv`. -/
lemma mapDPlusSingleIso_iota_inv [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : ℤ) (X : C₁) :
    DerivedCategory.Plus.ι.map ((mapDPlusSingleIso F p).inv.app X) =
      (DerivedCategory.Plus.singleFunctorιIso C₂ p).hom.app (F.obj X) ≫
        (F.mapDerivedCategorySingleFunctor p).inv.app X ≫
        F.mapDerivedCategory.map ((DerivedCategory.Plus.singleFunctorιIso C₁ p).inv.app X) := by
  change DerivedCategory.TStructure.t.plus.ι.map ((mapDPlusSingleIso F p).inv.app X) = _
  rw [mapDPlusSingleIso, ffWR_inv]
  simp only [mapDPlusCompIotaIso, ObjectProperty.liftCompιIso, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]
  dsimp only [Iso.symm, Iso.refl, NatTrans.id_app]
  exact cA (_ ≫ ·) (cA (_ ≫ ·) (Category.comp_id _))
/-- Commutation of `mapDPlus G` with `DerivedCategory.Plus.homologyFunctor`. -/
@[expose] def mapDPlusHomologyIso [HasDerivedCategory C₁] [HasDerivedCategory C₂] (G : C₁ ⥤ C₂)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (n : ℤ) :
    mapDPlus G ⋙ DerivedCategory.Plus.homologyFunctor C₂ n ≅
      DerivedCategory.Plus.homologyFunctor C₁ n ⋙ G := by
  let L₁ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) n)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor C₂ n) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (G.mapHomologicalComplex (.up ℤ))
        (DerivedCategory.homologyFunctorFactors C₂ n)⟩
  let L₂ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) n ⋙ G)
      (DerivedCategory.homologyFunctor C₁ n ⋙ G) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n) G⟩
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapDPlusCompIotaIso G) (DerivedCategory.homologyFunctor C₂ n) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ)) _ _ _ _
        (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) n)) ≪≫
    (Functor.associator _ _ _).symm
/-- Composition isomorphism on `CochainComplex.Plus` induced by `F ⋙ G ≅ H`. -/
@[expose] def mapCochainComplexPlusCompIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₁ ⥤ C₃)
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
  ((CochainComplex.Plus.fullyFaithfulι C₃).whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.mapCochainComplexPlus G.mapCochainComplexPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapCochainComplexPlusCompι _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Plus.ι C₁)
        (Functor.mapHomologicalComplexCompIso e _) ≪≫ H.mapCochainComplexPlusCompι.symm
instance instCommShiftMapCochainComplexPlusCompIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₁ ⥤ C₃)
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) :
    NatTrans.CommShift (mapCochainComplexPlusCompIso F G H e).hom ℤ := by
  let a₁ := (Functor.associator F.mapCochainComplexPlus G.mapCochainComplexPlus
      (CochainComplex.Plus.ι C₃)).hom ≫
    Functor.whiskerLeft F.mapCochainComplexPlus G.mapCochainComplexPlusCompι.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight F.mapCochainComplexPlusCompι.hom (G.mapHomologicalComplex (.up ℤ))
  let a₂ := (Functor.associator (CochainComplex.Plus.ι C₁) (F.mapHomologicalComplex (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ))).hom ≫
    Functor.whiskerLeft (CochainComplex.Plus.ι C₁)
      (Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom ≫ H.mapCochainComplexPlusCompι.inv
  have _ : NatTrans.CommShift a₁ ℤ := inferInstance
  have _ : NatTrans.CommShift a₂ ℤ := inferInstance
  refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι C₃) ?_
  have hEq : Functor.whiskerRight (mapCochainComplexPlusCompIso F G H e).hom
      (CochainComplex.Plus.ι C₃) = a₁ ≫ a₂ := by
    ext K; dsimp [mapCochainComplexPlusCompIso, a₁, a₂]; simp; rfl
  rw [hEq]; infer_instance
/-- Postcomposition of `F₁₂.rightDerivedFunctorPlus` with an exact functor `F₂₃`. -/
def rightDerivedPlusCompExactIso [EnoughInjectives C₁] [HasDerivedCategory C₁]
    [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F₁₂ : C₁ ⥤ C₂) (F₂₃ : C₂ ⥤ C₃) [F₁₂.Additive] [F₂₃.Additive]
    [PreservesFiniteLimits F₂₃] [PreservesFiniteColimits F₂₃] :
    (F₁₂ ⋙ F₂₃).rightDerivedFunctorPlus ≅ F₁₂.rightDerivedFunctorPlus ⋙ mapDPlus F₂₃ := by
  let ePlus := mapCochainComplexPlusCompIso F₁₂ F₂₃ (F₁₂ ⋙ F₂₃) (Iso.refl _)
  let τ : (F₁₂ ⋙ F₂₃).rightDerivedFunctorPlus ⟶ F₁₂.rightDerivedFunctorPlus ⋙ mapDPlus F₂₃ :=
    Functor.natTransOfIsRightDerivedFunctorComp ePlus DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁) F₁₂.rightDerivedFunctorPlusUnit
      (mapDPlusFactors F₂₃).hom (F₁₂ ⋙ F₂₃).rightDerivedFunctorPlusUnit
  have _ (K : DerivedCategory.Plus C₁) : IsIso (τ.app K) := by
    obtain ⟨n, hn⟩ := K.property; have : K.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff K n).mp hn
    obtain ⟨L, _, ⟨eL⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
    let L₁ := (InjectiveObject.ι C₁).mapCochainComplexPlus.obj L
    have hQL : IsIso (τ.app (DerivedCategory.Plus.Q.obj L₁)) :=
      Functor.isIso_natTransOfIsRightDerivedFunctorComp_app ePlus DerivedCategory.Plus.Q
        DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁)
        F₁₂.rightDerivedFunctorPlusUnit (mapDPlusFactors F₂₃).hom
        (F₁₂ ⋙ F₂₃).rightDerivedFunctorPlusUnit L₁ inferInstance inferInstance inferInstance
    have : IsIso ((F₁₂ ⋙ F₂₃).rightDerivedFunctorPlus.map eL.hom ≫ τ.app K) := by
      rw [τ.naturality eL.hom]; infer_instance
    exact IsIso.of_isIso_comp_left ((F₁₂ ⋙ F₂₃).rightDerivedFunctorPlus.map eL.hom) (τ.app K)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ; exact asIso τ
instance instCommShiftRightDerivedPlusCompExactIso [EnoughInjectives C₁] [HasDerivedCategory C₁]
    [HasDerivedCategory C₂] [HasDerivedCategory C₃] (F₁₂ : C₁ ⥤ C₂) (F₂₃ : C₂ ⥤ C₃)
    [F₁₂.Additive] [F₂₃.Additive] [PreservesFiniteLimits F₂₃] [PreservesFiniteColimits F₂₃] :
    NatTrans.CommShift (rightDerivedPlusCompExactIso F₁₂ F₂₃).hom ℤ := by
  dsimp only [rightDerivedPlusCompExactIso, asIso_hom]; infer_instance
/-- Compatibility of `rightDerivedPlusCompExactIso` with `rightDerivedFunctorPlusUnit`. -/
lemma unit_comp_rightDerivedPlusCompExactIso_hom [EnoughInjectives C₁] [HasDerivedCategory C₁]
    [HasDerivedCategory C₂] [HasDerivedCategory C₃] (F₁₂ : C₁ ⥤ C₂) (F₂₃ : C₂ ⥤ C₃)
    [F₁₂.Additive] [F₂₃.Additive] [PreservesFiniteLimits F₂₃] [PreservesFiniteColimits F₂₃]
    (K : CochainComplex.Plus C₁) :
    (F₁₂ ⋙ F₂₃).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPlusCompExactIso F₁₂ F₂₃).hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map
          ((mapCochainComplexPlusCompIso F₁₂ F₂₃ (F₁₂ ⋙ F₂₃) (Iso.refl _)).inv.app K) ≫
        (mapDPlusFactors F₂₃).hom.app (F₁₂.mapCochainComplexPlus.obj K) ≫
        (mapDPlus F₂₃).map (F₁₂.rightDerivedFunctorPlusUnit.app K) := by
  have h := Functor.comp_natTransOfIsRightDerivedFunctorComp_app
    (mapCochainComplexPlusCompIso F₁₂ F₂₃ (F₁₂ ⋙ F₂₃) (Iso.refl _))
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C₁) F₁₂.rightDerivedFunctorPlusUnit
    (mapDPlusFactors F₂₃).hom (F₁₂ ⋙ F₂₃).rightDerivedFunctorPlusUnit K
  simpa only [rightDerivedPlusCompExactIso, asIso_hom, Functor.comp_obj, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app] using h
/-- Lift of `ShortComplex.ShortExact.singleTriangle` into `DerivedCategory.Plus C`. -/
@[expose] def singleTrianglePlus [HasDerivedCategory C₁] {S : ShortComplex C₁} (hS : S.ShortExact) :
    Pretriangulated.Triangle (DerivedCategory.Plus C₁) :=
  Pretriangulated.Triangle.mk ((DerivedCategory.Plus.singleFunctor C₁ 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C₁ 0).map S.g)
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimage <|
      (DerivedCategory.Plus.singleFunctorιIso C₁ 0).hom.app S.X₃ ≫ hS.singleδ ≫
        (shiftFunctor (DerivedCategory C₁) (1 : ℤ)).map
          ((DerivedCategory.Plus.singleFunctorιIso C₁ 0).inv.app S.X₁) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app _)
/-- `singleTrianglePlus hS` is a distinguished triangle in `DerivedCategory.Plus C₁`. -/
lemma singleTrianglePlus_distinguished [HasDerivedCategory C₁] {S : ShortComplex C₁}
    (hS : S.ShortExact) :
    singleTrianglePlus hS ∈ Pretriangulated.distinguishedTriangles := by
  let e : DerivedCategory.Plus.ι.mapTriangle.obj (singleTrianglePlus hS) ≅ hS.singleTriangle :=
    Pretriangulated.Triangle.isoMk _ _
      ((DerivedCategory.Plus.singleFunctorιIso C₁ 0).app S.X₁)
      ((DerivedCategory.Plus.singleFunctorιIso C₁ 0).app S.X₂)
      ((DerivedCategory.Plus.singleFunctorιIso C₁ 0).app S.X₃)
      ((DerivedCategory.Plus.singleFunctorιIso C₁ 0).hom.naturality S.f)
      ((DerivedCategory.Plus.singleFunctorιIso C₁ 0).hom.naturality S.g)
      (by dsimp [singleTrianglePlus]; simp)
  exact Pretriangulated.isomorphic_distinguished _ hS.singleTriangle_distinguished _ e
/-- For any left-exact additive functor `F : C ⥤ D` out of an abelian category with enough
injectives, `H⁰(F.singleZeroRightDerivedFunctorPlusComparison.app E)` is an isomorphism. -/
lemma isIso_homology_zero_singleZeroComparison {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (E : C) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (F.singleZeroRightDerivedFunctorPlusComparison.app E)) := by
  let H0 : DerivedCategory.Plus D ⥤ D := DerivedCategory.Plus.homologyFunctor D 0
  let F0 : C ⥤ D := F ⋙ DerivedCategory.Plus.singleFunctor D 0 ⋙ H0
  let R0 : C ⥤ D := DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ H0
  let η : F0 ⟶ R0 := Functor.whiskerRight F.singleZeroRightDerivedFunctorPlusComparison H0
  have hInj : ∀ (I : C) [Injective I], IsIso (η.app I) := fun I _ ↦ by
    have _ : IsIso (F.singleZeroRightDerivedFunctorPlusComparison.app I) :=
      F.isIso_singleZeroRightDerivedFunctorPlusComparison_app I fun i ↦
        F.isZero_rightDerived_obj_injective_succ i I
    exact H0.map_isIso _
  let eF0 : F0 ≅ F :=
    Functor.isoWhiskerLeft F ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso D 0) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso D 0) ≪≫ Functor.rightUnitor F
  have _ : PreservesFiniteLimits F0 := preservesFiniteLimits_of_natIso eF0.symm
  have hR0_exact : ∀ {S : ShortComplex C} (_ : S.ShortExact),
      Mono (R0.map S.f) ∧ (ShortComplex.mk (R0.map S.f) (R0.map S.g) (by
        rw [← R0.map_comp, S.zero, R0.map_zero])).Exact := fun {S} hS ↦ by
    let T := singleTrianglePlus hS
    let T' := F.rightDerivedFunctorPlus.mapTriangle.obj T
    have hT' : T' ∈ Pretriangulated.distinguishedTriangles :=
      F.rightDerivedFunctorPlus.map_distinguished T (singleTrianglePlus_distinguished hS)
    have hGe0 : T.obj₃.IsGE 0 := by
      change ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₃).IsGE 0; infer_instance
    have hGe : T'.obj₃.IsGE 0 := F.isGE_rightDerivedFunctorPlus_obj T.obj₃ 0
    have hZ : IsZero ((H0.shift (-1 : ℤ)).obj T'.obj₃) :=
      DerivedCategory.Plus.isZero_homology_of_isGE T'.obj₃ 0 (-1) (by omega)
    have hM : Mono (H0.map T'.mor₁) :=
      (H0.homologySequence_exact₁ T' hT' (-1) 0 (by omega)).mono_g (hZ.eq_of_src _ _)
    have hE := H0.homologySequence_exact₂ T' hT' 0
    exact ⟨hM, hE⟩
  let I₀ := Injective.under E; let ι₀ := Injective.ι E
  let Q := cokernel ι₀; let π₀ := cokernel.π ι₀
  let I₁ := Injective.under Q; let ι₁ := Injective.ι Q
  let d : I₀ ⟶ I₁ := π₀ ≫ ι₁
  have hS1 : (ShortComplex.mk ι₀ π₀ (cokernel.condition ι₀)).ShortExact :=
    TauCeti.cokernelSequence_shortExact ι₀
  have hS2 : (ShortComplex.mk ι₁ (cokernel.π ι₁) (cokernel.condition ι₁)).ShortExact :=
    TauCeti.cokernelSequence_shortExact ι₁
  have hd0 : ι₀ ≫ d = 0 := by dsimp only [d]; rw [← Category.assoc, cokernel.condition, zero_comp]
  have hLimC : IsLimit (KernelFork.ofι ι₀ hd0) :=
    KernelFork.IsLimit.ofι _ _
      (fun u hu ↦ hS1.exact.lift u ((cancel_mono ι₁).mp (by simpa [d] using hu)))
      (fun u hu ↦ hS1.exact.lift_f u _)
      (fun u hu m hm ↦ (cancel_mono ι₀).mp (hm.trans (hS1.exact.lift_f u _).symm))
  have hLimF : IsLimit (KernelFork.ofι (F0.map ι₀) (by rw [← F0.map_comp, hd0, F0.map_zero])) :=
    IsLimit.ofIsoLimit (KernelFork.isLimitMapConeEquiv _ _ (isLimitOfPreserves F0 hLimC))
      (Fork.ext (Iso.refl _) (by simp))
  have _ : Mono (F0.map ι₀) := (F0.map_mono ι₀)
  obtain ⟨hMR1, hExR1⟩ := hR0_exact hS1
  obtain ⟨hMR2, _⟩ := hR0_exact hS2
  have _ : IsIso (η.app I₀) := hInj I₀
  have _ : IsIso (η.app I₁) := hInj I₁
  have hηd : F0.map d ≫ η.app I₁ = η.app I₀ ≫ R0.map d := η.naturality d
  have hηι : F0.map ι₀ ≫ η.app I₀ = η.app E ≫ R0.map ι₀ := η.naturality ι₀
  have hW : R0.map ι₀ ≫ inv (η.app I₀) ≫ F0.map d = 0 := by
    rw [← cancel_mono (η.app I₁), zero_comp, Category.assoc, Category.assoc,
      hηd, IsIso.inv_hom_id_assoc, ← R0.map_comp, hd0, R0.map_zero]
  let invH : R0.obj E ⟶ F0.obj E :=
    hLimF.lift (KernelFork.ofι (R0.map ι₀ ≫ inv (η.app I₀)) (by simpa [Category.assoc] using hW))
  have hinv_ι : invH ≫ F0.map ι₀ = R0.map ι₀ ≫ inv (η.app I₀) :=
    hLimF.fac (KernelFork.ofι (R0.map ι₀ ≫ inv (η.app I₀)) _) WalkingParallelPair.zero
  change IsIso (η.app E)
  refine ⟨⟨invH, ?_, ?_⟩⟩
  · apply (cancel_mono (F0.map ι₀)).mp
    rw [Category.id_comp, Category.assoc, hinv_ι, ← Category.assoc, ← hηι,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · apply (cancel_mono (R0.map ι₀)).mp
    rw [Category.id_comp, Category.assoc, ← hηι, ← Category.assoc, hinv_ι,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
end DerivedHelpers

/-! ### 2. Étale Injective Pullback and Single-Sheaf Pullback Spreading-Out -/
section EtaleInjectiveAndLimit
/-- Terminal object witness for the base change of `Scheme.Etale.mk (𝟙 Y)` along `f : X ⟶ Y`. -/
def isTerminalBaseChangeMkId {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsTerminal (f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y))) := by
  let T₀ := (sb f).obj (Scheme.Etale.mk (𝟙 Y))
  have h1 : IsIso (pullback.snd (𝟙 Y) f) := MorphismProperty.pullback_snd
    (P := MorphismProperty.isomorphisms Scheme.{u}) (𝟙 Y) f inferInstance
  have hT₀ : IsIso T₀.hom :=
    Eq.mp (cA IsIso (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app (Scheme.Etale.mk (𝟙 Y)))))
      (@IsIso.comp_isIso _ _ _ _ _ _ _
        (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 Y)))).isIso_hom
        h1)
  exact IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk (U.hom ≫ inv T₀.hom)
      ((Category.assoc _ _ _).trans
        ((cA (U.hom ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))
    (fun U m ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono T₀.hom).mp <|
      (MorphismProperty.Over.w m).trans <| ((Category.comp_id U.hom).symm.trans <|
        (cA (U.hom ≫ ·) (IsIso.inv_hom_id _).symm).trans (Category.assoc _ _ _).symm))
private abbrev overSig {X : Scheme.{u}} {U W : X.Etale} (P : (Over U)ᵒᵖ ⥤ Ab.{u}) (g : W ⟶ U) :=
  Sigma.ι (fun k : W ⟶ U ↦ P.obj (op (Over.mk k))) g
private abbrev omk {X : Scheme.{u}} {U A B : X.Etale} {g₁ : A ⟶ U} {g₂ : B ⟶ U}
    (h : A ⟶ B) (w : h ≫ g₂ = g₁) : Over.mk g₁ ⟶ Over.mk g₂ := Over.homMk h w

private lemma over_sigma_eq {X : Scheme.{u}} {U W : X.Etale} (P : (Over U)ᵒᵖ ⥤ Ab.{u})
    {g₁ g₂ : W ⟶ U} (h : g₁ = g₂) :
    P.map (omk (g₁ := g₁) (g₂ := g₂) (𝟙 W) (by simp [h])).op ≫ overSig P g₁ = overSig P g₂ := by
  subst h; rw [show omk (g₁ := g₁) (𝟙 W) (by simp) = 𝟙 _ by ext; rfl,
    op_id, P.map_id, Category.id_comp]

private def extZ {X : Scheme.{u}} (U : X.Etale) :
    ((Over U)ᵒᵖ ⥤ Ab.{u}) ⥤ (X.Etaleᵒᵖ ⥤ Ab.{u}) where
  obj P :=
    ⟨fun W ↦ ∐ fun g : W.unop ⟶ U ↦ P.obj (op (Over.mk g)),
     fun h ↦ Sigma.desc fun g ↦ P.map (omk h.unop rfl).op ≫ overSig P (h.unop ≫ g),
     fun _ ↦ Sigma.hom_ext _ _ fun g ↦ by
       simp only [Sigma.ι_comp_desc, Category.comp_id, unop_id]
       exact over_sigma_eq P (Category.id_comp g),
     fun {W₃ W₂ W₁} h₁ h₂ ↦ Sigma.hom_ext _ _ fun g ↦ by
       simp only [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc, unop_comp]
       rw [show omk (g₂ := g) (h₂.unop ≫ h₁.unop) rfl =
           omk (g₁ := (h₂.unop ≫ h₁.unop) ≫ g) (g₂ := h₂.unop ≫ h₁.unop ≫ g) (𝟙 _)
             (by simp [Category.assoc]) ≫ omk h₂.unop rfl ≫ omk h₁.unop rfl by ext; simp,
         op_comp, op_comp, P.map_comp, P.map_comp, Category.assoc, Category.assoc]
       congr 2; exact over_sigma_eq P (Category.assoc _ _ _)⟩
  map α := ⟨fun _ ↦ Sigma.desc fun g ↦ α.app (op (Over.mk g)) ≫ overSig _ g,
    fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp [NatTrans.naturality_assoc]⟩
  map_id _ := NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ by simp)

private def extZAdj {X : Scheme.{u}} (U : X.Etale) :
    extZ U ⊣ (Functor.whiskeringLeft (Over U)ᵒᵖ X.Etaleᵒᵖ Ab.{u}).obj (Over.forget U).op :=
  Adjunction.mkOfHomEquiv
    ⟨fun P Q ↦
      ⟨fun φ ↦ ⟨fun V ↦ overSig P V.unop.hom ≫ φ.app (op V.unop.left), fun {V₂ V₁} h ↦ by
         have hw := Over.w h.unop
         have he : (omk (g₂ := V₂.unop.hom) h.unop.left rfl : _ ⟶ V₂.unop) =
             omk (g₁ := h.unop.left ≫ V₂.unop.hom) (g₂ := V₁.unop.hom) (𝟙 _) (by simp [hw]) ≫
               h.unop := by ext; simp
         have hL : P.map (omk (g₂ := V₂.unop.hom) h.unop.left rfl).op ≫
             overSig P (h.unop.left ≫ V₂.unop.hom) = P.map h ≫ overSig P V₁.unop.hom := by
           rw [he, op_comp, P.map_comp, Category.assoc, over_sigma_eq P hw]; rfl
         exact (Category.assoc _ _ _).symm.trans <|
           (cA (· ≫ φ.app (op V₁.unop.left)) hL.symm).trans <|
           (cA (· ≫ _) (Sigma.ι_comp_desc _ V₂.unop.hom).symm).trans <|
           (Category.assoc _ _ _).trans <|
           (cA (_ ≫ ·) (φ.naturality h.unop.left.op)).trans (Category.assoc _ _ _).symm⟩,
       fun ψ ↦ ⟨fun W ↦ Sigma.desc fun g : W.unop ⟶ U ↦ ψ.app (op (Over.mk g)),
         fun {W₂ W₁} h ↦ Sigma.hom_ext _ _ fun g ↦ by
           dsimp [extZ]; rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc,
             Sigma.ι_comp_desc_assoc]; exact ψ.naturality (omk (g₂ := g) h.unop rfl).op⟩,
       fun _ ↦ NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun g ↦ Sigma.ι_comp_desc _ g),
       fun _ ↦ NatTrans.ext (funext fun V ↦ by
         cases V with | op v => cases v with | mk _ _ h => exact Sigma.ι_comp_desc _ h)⟩,
     fun f _ ↦ NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun g ↦ by
       change Sigma.ι _ g ≫ Sigma.desc _ = Sigma.ι _ g ≫ Sigma.desc _ ≫ Sigma.desc _
       rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]; rfl),
     fun _ _ ↦ NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).symm)⟩

private lemma presFL_extZ {X : Scheme.{u}} (U : X.Etale) : PreservesFiniteLimits (extZ U) :=
  ⟨fun J _ _ ↦ preservesLimitsOfShape_of_evaluation (extZ U) J fun W ↦
    preservesLimitsOfShape_of_natIso (NatIso.ofComponents
      (F := extZ U ⋙ (evaluation X.Etaleᵒᵖ Ab.{u}).obj W)
      (G := (Functor.whiskeringLeft (Discrete (W.unop ⟶ U)) (Over U)ᵒᵖ Ab.{u}).obj
        (Discrete.functor fun g ↦ op (Over.mk g)) ⋙ colim)
      (fun P ↦ HasColimit.isoOfNatIso (Discrete.compNatIsoDiscrete (fun g ↦ op (Over.mk g)) P).symm)
      (fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [extZ, HasColimit.ι_isoOfNatIso_hom_assoc])).symm⟩

private lemma injOver {X : Scheme.{u}} (U : X.Etale) (E : EtSh X) [Injective E] :
    Injective (E.over U).obj :=
  have : Injective E.obj := (sheafificationAdjunction _ _).map_injective E inferInstance
  have := presFL_extZ U; (extZAdj U).map_injective E.obj inferInstance

/-- Étale pullback along any étale morphism `j : U ⟶ X` preserves injective abelian sheaves. -/
lemma etalePullback_injective {X U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] :
    Injective ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} j).obj I) := by
  let U₀ : X.Etale := Scheme.Etale.mk j
  have _ : HasSheafify ((etT X).over U₀) Ab.{u} :=
    (Scheme.Etale.overEquivalence U₀).hasSheafify ((etT X).over U₀) (etT U₀.left) Ab.{u}
  have _ := presFL_extZ U₀
  let adjSheaf : (sheafToPresheaf ((etT X).over U₀) Ab.{u} ⋙
      extZ U₀ ⋙ presheafToSheaf (etT X) Ab.{u}) ⊣ (etT X).overPullback Ab.{u} U₀ :=
    ((extZAdj U₀).comp (sheafificationAdjunction (etT X) Ab.{u})).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  have hInjOver : Injective (I.over U₀) := adjSheaf.map_injective I inferInstance
  let eEquiv := (Scheme.Etale.sheafEquivOver U₀ Ab.{u}).symm
  have _ : eEquiv.functor.PreservesMonomorphisms := ⟨fun {A B} f _ ↦ ⟨fun {Z} g₁ g₂ h ↦ by
    apply eEquiv.inverse.map_injective
    have h1 := cA eEquiv.inverse.map h; simp only [Functor.map_comp] at h1
    have hnat : eEquiv.inverse.map (eEquiv.functor.map f) ≫ eEquiv.unitIso.inv.app B =
        eEquiv.unitIso.inv.app A ≫ f := eEquiv.unitIso.inv.naturality f
    have h2 : (eEquiv.inverse.map g₁ ≫ eEquiv.unitIso.inv.app A) ≫ f =
        (eEquiv.inverse.map g₂ ≫ eEquiv.unitIso.inv.app A) ≫ f := by
      rw [Category.assoc, Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc, h1]
    exact (cancel_mono (eEquiv.unitIso.inv.app A)).mp ((cancel_mono f).mp h2)⟩⟩
  let eRest := (etaleSheafRestrictAdj j Ab.{u}).leftAdjointUniq (eA j)
  exact Injective.of_iso (eRest.app I) (eEquiv.toAdjunction.map_injective (I.over U₀) hInjOver)

/-- Relative projective-space diagram `i ↦ ℙ^{N-1}_{D.obj i}` over a scheme diagram `D`. -/
@[expose] def projSpaceDiagram {I : Type u} [SmallCategory I] (D : I ⥤ Scheme.{u}) (N : ℕ) :
    I ⥤ Scheme.{u} :=
  ⟨fun i ↦ projSpaceOver (D.obj i) N, fun f ↦ projSpaceBaseChangeMap (D.map f) N, by simp, by simp⟩

/-- Limit cone `ℙ^{N-1}_{c.pt} ⟶ ℙ^{N-1}_{D.obj i}` induced by a cone `c` over `D`. -/
@[expose] def projSpaceCone {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (c : Cone D)
    (N : ℕ) : Cone (projSpaceDiagram D N) :=
  ⟨projSpaceOver c.pt N, ⟨fun i ↦ projSpaceBaseChangeMap (c.π.app i) N, fun _ _ f ↦ by
    dsimp [projSpaceDiagram]; rw [Category.id_comp, ← projSpaceBaseChangeMap_comp, c.w f]⟩⟩

/-- `projSpaceCone c N` is a limit cone whenever `c` is a cofiltered limit cone. -/
def isLimitProjSpaceCone {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} (c : Cone D) (hc : IsLimit c) (N : ℕ) : IsLimit (projSpaceCone c N) :=
  have : IsConnected I := IsCofiltered.isConnected I
  let ι : projSpaceDiagram D N ⟶ D :=
    ⟨fun i ↦ projSpaceProj (D.obj i) N, fun _ _ f ↦ projSpaceBaseChangeMap_proj (D.map f) N⟩
  isLimitOfIsPullbackOfIsConnected ι (projSpaceCone c N) c
    ⟨projSpaceProj c.pt N, fun i ↦ (projSpaceBaseChangeMap_proj (c.π.app i) N).symm⟩
    (fun i ↦ isPullback_projSpaceBaseChange (c.π.app i) N) hc

/-- Cofiltered diagram of spectra of pointed étale neighbourhoods of `(R, Ω₀)`. -/
@[expose] def strictHenselizationBaseDiagram (R Ω₀ : Type u) [CommRing R] [Field Ω₀]
    [Algebra R Ω₀] : (SmallModel (Neighbourhood R Ω₀))ᵒᵖ ⥤ Scheme.{u} :=
  (TauCeti.StrictHenselization.diagram R Ω₀ ⋙
    forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).op ⋙ Scheme.Spec

/-- Limit cone with vertex `Spec (StrictHenselization.algebra R Ω₀)` over
`strictHenselizationBaseDiagram R Ω₀`. -/
@[expose] def strictHenselizationBaseCone (R Ω₀ : Type u) [CommRing R] [Field Ω₀] [Algebra R Ω₀] :
    Cone (strictHenselizationBaseDiagram R Ω₀) where
  pt := Spec (.of (TauCeti.StrictHenselization.algebra R Ω₀))
  π :=
    ⟨fun j ↦ Spec.map (CommRingCat.ofHom
        (TauCeti.StrictHenselization.stage R Ω₀
          ((equivSmallModel (Neighbourhood R Ω₀)).inverse.obj j.unop)).toRingHom),
     fun {j k} g ↦ by
       change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
       rw [Category.id_comp, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext x
       exact (TauCeti.StrictHenselization.stage_hom_apply R Ω₀
         ((equivSmallModel (Neighbourhood R Ω₀)).inverse.map g.unop) x).symm⟩

/-- `strictHenselizationBaseCone R Ω₀` is a limit cone in `Scheme`. -/
def isLimitStrictHenselizationBaseCone (R Ω₀ : Type u) [CommRing R] [Field Ω₀]
    [Algebra R Ω₀] : IsLimit (strictHenselizationBaseCone R Ω₀) := by
  let _ := IsFiltered.of_equivalence (equivSmallModel (Neighbourhood R Ω₀))
  let D := TauCeti.StrictHenselization.diagram R Ω₀
  let F := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  have _ : ReflectsColimitsOfShape (SmallModel (Neighbourhood R Ω₀)) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have _ : PreservesColimitsOfShape (SmallModel (Neighbourhood R Ω₀)) F :=
    have : PreservesColimitsOfShape (SmallModel (Neighbourhood R Ω₀))
        (F ⋙ forget CommRingCat.{u}) :=
      preservesColimitsOfShape_of_natIso (eqToIso HasForget₂.forget_comp).symm
    preservesColimitsOfShape_of_reflects_of_preserves F (forget CommRingCat.{u})
  let cAlg : Cocone D :=
    { pt := TauCeti.StrictHenselization.algebra R Ω₀
      ι :=
        { app := fun j ↦ CommAlgCat.ofHom (TauCeti.StrictHenselization.stage R Ω₀
            ((equivSmallModel (Neighbourhood R Ω₀)).inverse.obj j))
          naturality := fun {j k} g ↦ by
            ext x; exact TauCeti.StrictHenselization.stage_hom_apply R Ω₀
              ((equivSmallModel (Neighbourhood R Ω₀)).inverse.map g) x } }
  have hcAlg : IsColimit cAlg := IsColimit.ofIsoColimit (colimit.isColimit D)
    (Cocone.ext (TauCeti.StrictHenselization.algebraIsoColimitDiagram R Ω₀).symm fun j ↦ by
      ext x; exact DFunLike.congr_fun
        (TauCeti.StrictHenselization.algebraIsoColimitDiagram_inv_comp_ι R Ω₀ j) x)
  exact isLimitOfPreserves Scheme.Spec (isColimitOfPreserves F hcAlg).op
private lemma cofiltBnd {I : Type u} [SmallCategory I] [IsCofiltered I] {α : Type*}
    (s : Finset α) (i₀ : I) (k : α → I) (f : ∀ a, k a ⟶ i₀) :
    ∃ (l : I) (u : l ⟶ i₀), ∀ a ∈ s, ∃ h : l ⟶ k a, h ≫ f a = u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i₀, 𝟙 i₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨l₁, u₁, hu₁⟩ := ih; let e₁ := IsCofiltered.minToLeft l₁ (k a)
    let e₂ := IsCofiltered.minToRight l₁ (k a); let q := IsCofiltered.eqHom (e₁ ≫ u₁) (e₂ ≫ f a)
    refine ⟨IsCofiltered.eq (e₁ ≫ u₁) (e₂ ≫ f a), q ≫ e₁ ≫ u₁, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ⟨q ≫ e₂, by rw [Category.assoc, ← IsCofiltered.eq_condition]⟩
    · obtain ⟨h, hh⟩ := hu₁ b hbs; exact ⟨q ≫ e₁ ≫ h, by rw [Category.assoc, Category.assoc, hh]⟩
private lemma shFor_fin {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale)
    (f : ∀ a, V a ⟶ U) (hcov : ⋃ a, Set.range (f a).left = Set.univ) :
    Presieve.IsSheafFor (G.obj ⋙ forget Ab.{u}) (Presieve.ofArrows V f) :=
  (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (Presieve.ofArrows V f) G.obj).mpr fun E ↦
    (Presieve.isSheafFor_iff_generate _).2 (G.property E.unop _
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov))
private lemma sh_sep {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale)
    (f : ∀ a, V a ⟶ U) (hcov : ⋃ a, Set.range (f a).left = Set.univ) {s : G.obj.obj (op U)}
    (hs : ∀ a, G.obj.map (f a).op s = 0) : s = 0 := by
  obtain ⟨_, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff (G.obj ⋙ forget Ab.{u}) f).mp
    (shFor_fin G V f hcov) (fun _ ↦ (0 : G.obj.obj (op (V _))))
    (fun _ _ _ _ _ _ ↦ (map_zero (G.obj.map _).hom).trans (map_zero (G.obj.map _).hom).symm)
  exact (huniq s hs).trans (huniq 0 fun a ↦ map_zero (G.obj.map (f a).op).hom).symm
private lemma sh_glue {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale)
    (f : ∀ a, V a ⟶ U) (hcov : ⋃ a, Set.range (f a).left = Set.univ)
    (x : ∀ a, G.obj.obj (op (V a)))
    (hx : ∀ a b, G.obj.map (pullback.fst (f a) (f b)).op (x a) =
      G.obj.map (pullback.snd (f a) (f b)).op (x b)) :
    ∃ s : G.obj.obj (op U), ∀ a, G.obj.map (f a).op s = x a :=
  let ⟨s, hs, _⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks (G.obj ⋙ forget Ab.{u}) f).mp
    (shFor_fin G V f hcov) x hx; ⟨s, hs⟩
private lemma piAb_ext {J : Type*} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)]
    {x y : (∏ᶜ G : Ab.{u})} (h : ∀ j, Pi.π G j x = Pi.π G j y) : x = y :=
  (uZ (∏ᶜ G)).symm.injective <| Pi.hom_ext _ _ fun j ↦ (uZ (G j)).injective <| by
    change Pi.π G j (uZ (∏ᶜ G) ((uZ (∏ᶜ G)).symm x)) = Pi.π G j (uZ (∏ᶜ G) ((uZ (∏ᶜ G)).symm y))
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; exact h j
private def piAb_mk {J : Type*} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)]
    (s : ∀ j, G j) : (∏ᶜ G : Ab.{u}) := Pi.lift (fun j ↦ (uZ (G j)).symm (s j)) ⟨1⟩

private lemma piAb_mk_π {J : Type*} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)]
    (s : ∀ j, G j) (j : J) : Pi.π G j (piAb_mk G s) = s j := by
  dsimp only [piAb_mk]; rw [← ConcreteCategory.comp_apply, limit.lift_π]
  exact (uZ (G j)).apply_symm_apply (s j)

private lemma qIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] [CompactSpace Y]
    [QuasiSeparatedSpace Y] : qcs X :=
  ⟨QuasiCompact.compactSpace_of_compactSpace e, quasiSeparatedSpace_of_quasiSeparated e⟩

private lemma qcqsP {X : Scheme.{u}} (Z : PaperLib.EtaleCohomology.EtaleQCQS X) :
    qcs Z.obj.left := (PaperLib.EtaleCohomology.isQCQSEtale_iff Z.obj).mp Z.property

private abbrev qMk {X : Scheme.{u}} (Z : X.Etale) (h : qcs Z.left) :
    PaperLib.EtaleCohomology.EtaleQCQS X :=
  ⟨Z, (PaperLib.EtaleCohomology.isQCQSEtale_iff Z).mpr h⟩

private abbrev qbc {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (Z : PaperLib.EtaleCohomology.EtaleQCQS Y) : PaperLib.EtaleCohomology.EtaleQCQS X :=
  qMk ((sb f).obj Z.obj) <| by
    have : CompactSpace ((𝟭 Scheme).obj Z.obj.left) := (qcqsP Z).1
    have : QuasiSeparatedSpace ((𝟭 Scheme).obj Z.obj.left) := (qcqsP Z).2
    have := (PaperLib.EtaleCohomology.compact_qs_pullback_of_isAffineHom f Z.obj.hom).1
    have := (PaperLib.EtaleCohomology.compact_qs_pullback_of_isAffineHom f Z.obj.hom).2
    exact qIso (sbP f Z.obj).hom

private abbrev qPb {X : Scheme.{u}} {U V W : PaperLib.EtaleCohomology.EtaleQCQS X}
    (f : U ⟶ W) (g : V ⟶ W) := qMk (pullback f.hom g.hom) <| by
  obtain ⟨_, _⟩ := qcqsP U; obtain ⟨_, _⟩ := qcqsP V; have := (qcqsP W).2
  let e : (pullback f.hom g.hom).left ≅ pullback f.hom.left g.hom.left :=
    PreservesPullback.iso (etFgt X) f.hom g.hom
  have := PaperLib.EtaleCohomology.compactSpace_pullback_of_qcqs f.hom.left g.hom.left
  have := PaperLib.EtaleCohomology.quasiSeparatedSpace_pullback_of_qcqs f.hom.left g.hom.left
  exact qIso e.hom

private lemma shMap {X : Scheme.{u}} (F : EtSh X) {U V W : X.Etale} (f : U ⟶ V) (g : V ⟶ W) (s) :
    F.obj.map f.op (F.obj.map g.op s) = F.obj.map (f ≫ g).op s := by
  rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]

private lemma shIH {X : Scheme.{u}} (F : EtSh X) {U V : X.Etale} (e : U ≅ V) (s) :
    F.obj.map e.inv.op (F.obj.map e.hom.op s) = s := by
  rw [shMap, Iso.inv_hom_id, op_id, F.obj.map_id, ConcreteCategory.id_apply]

private lemma shHI {X : Scheme.{u}} (F : EtSh X) {U V : X.Etale} (e : U ≅ V) (s) :
    F.obj.map e.hom.op (F.obj.map e.inv.op s) = s := by
  rw [shMap, Iso.hom_inv_id, op_id, F.obj.map_id, ConcreteCategory.id_apply]

private lemma cbc_hom_eq {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (c : Cone D)
    {j i : I} (f : j ⟶ i) (U : (D.obj i).Etale) :
    (cbc c f U).hom = (bCE (c.w f).symm).hom.app U :=
  PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext (c.π.app j) <|
    PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext (D.map f) U
      (by have h1 : (((bCE (c.w f).symm).hom.app U).left ≫ sP (c.π.app j) _) ≫ sP (D.map f) U =
            sP (c.π.app i) U := by
            change ((((PaperLib.EtaleCohomology.smallEtaleBaseChangeEq _).hom.app U).left ≫
              ((PaperLib.EtaleCohomology.smallEtaleBaseChangeComp _ _).hom.app U).left) ≫ _) ≫ _ = _
            rw [Category.assoc, Category.assoc,
              PaperLib.EtaleCohomology.smallEtaleBaseChangeComp_hom_proj,
              PaperLib.EtaleCohomology.smallEtaleBaseChangeEq_hom_proj]
          rw [Category.assoc, PaperLib.EtaleCohomology.coneBaseChangeIso_hom_proj_left, h1])
      (let p := PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom (c.π.app j)
         ((sb (D.map f)).obj U)
       (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) p).trans <| (Category.assoc _ _ _).symm.trans <|
         (cA (· ≫ c.π.app j) ((Over.w (cbc c f U).hom.hom).trans
           (Over.w ((bCE (c.w f).symm).hom.app U).hom).symm)).trans <|
         (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) p.symm).trans (Category.assoc _ _ _).symm)

private lemma cbc_nat {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (c : Cone D)
    {j i : I} (f : j ⟶ i) {U V : (D.obj i).Etale} (u : U ⟶ V) :
    (sb (c.π.app i)).map u ≫ (cbc c f V).hom =
      (cbc c f U).hom ≫ (sb (c.π.app j)).map ((sb (D.map f)).map u) := by
  rw [cbc_hom_eq, cbc_hom_eq]; exact (bCE (c.w f).symm).hom.naturality u

private lemma presProdOver {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [PreservesFiniteLimits F] (B : C) (n : ℕ) :
    PreservesLimitsOfShape (Discrete (Fin n)) (Over.post (X := B) F) := by
  open Over.ConstructProducts in
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let eDiag : widePullbackDiagramOfDiagramOver B K ⋙ F ≅
      widePullbackDiagramOfDiagramOver (F.obj B) (K ⋙ Over.post F) :=
    NatIso.ofComponents (fun x ↦ match x with | none => Iso.refl _ | some _ => Iso.refl _)
      (fun {x y} f ↦ by cases f with
        | id => cases x <;> (change F.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rw [F.map_id, Category.id_comp])
        | term j => change F.map (K.obj ⟨j⟩).hom ≫ 𝟙 _ = 𝟙 _ ≫ F.map (K.obj ⟨j⟩).hom; simp)
  let cT := (Cone.postcompose eDiag.hom).obj (F.mapCone (conesEquivInverseObj B K c))
  have hcT : IsLimit cT := (IsLimit.postcomposeHomEquiv eDiag _).symm (isLimitOfPreserves F
    (IsLimit.ofRightAdjoint (conesEquiv B K).toAdjunction hc))
  exact ⟨IsLimit.ofIsoLimit (IsLimit.ofRightAdjoint
      (conesEquiv (F.obj B) (K ⋙ Over.post F)).symm.toAdjunction hcT)
    (Cone.ext (c' := (Over.post F).mapCone c) (Over.isoMk (Iso.refl (F.obj c.pt.left))
      ((Category.id_comp _).trans (Category.comp_id _).symm))
      fun ⟨j⟩ ↦ by ext1; exact (Category.comp_id _).trans (Category.id_comp _).symm)⟩

private lemma piCompIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Z : Y.Etale} {U : X.Etale}
    (eZ : (sb f).obj Z ≅ U) {m r : ℕ} (W : UL m → Over Z) (a : Fin (r + 1) → UL m) :
    IsIso (piComparison (Over.post (sb f) ⋙ Over.map eZ.hom) fun j ↦ W (a j)) := by
  have := PaperLib.EtaleCohomology.preservesFiniteLimits_smallEtaleBaseChange f
  have := presProdOver (sb f) Z (r + 1)
  have : (Over.map eZ.hom).IsEquivalence := (CategoryTheory.Equivalence.mk (Over.map eZ.hom)
    (Over.map eZ.inv) (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _) (by simp))
    (by intros; ext; simp)) (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _) (by simp))
    (by intros; ext; simp))).isEquivalence_functor
  exact inferInstance

private lemma qcqs_pi_over {X : Scheme.{u}} {U : X.Etale} [CompactSpace U.left]
    [QuasiSeparatedSpace U.left] {ι : Type*} (V : ι → Over U) (hV : ∀ a, qcs (V a).left.left)
    (n : ℕ) (a : Fin (n + 1) → ι) : qcs (∏ᶜ fun j : Fin (n + 1) ↦ V (a j)).left.left := by
  have qOver {A B : Over U} (e : A ≅ B) [CompactSpace B.left.left]
      [QuasiSeparatedSpace B.left.left] : qcs A.left.left := by
    have : IsIso e.hom.left.left := (etFgt X).map_isIso ((Over.forget U).map e.hom)
    exact qIso e.hom.left.left
  induction n with
  | zero =>
    have : Unique (Fin 1) := Fin.instUnique
    exact @qOver _ _ (productUniqueIso fun j : Fin 1 ↦ V (a j)) (hV _).1 (hV _).2
  | succ n ih =>
    let P := ∏ᶜ fun j : Fin (n + 1) ↦ V (a j.castSucc); obtain ⟨_, _⟩ := ih (fun j ↦ a j.castSucc)
    let Q := V (a (Fin.last (n + 1))); obtain ⟨_, _⟩ := hV (a (Fin.last (n + 1)))
    let pb : Over U := Over.mk (pullback.fst P.hom Q.hom ≫ P.hom)
    let qP : pb ⟶ P := Over.homMk (pullback.fst P.hom Q.hom) rfl
    let qQ : pb ⟶ Q := Over.homMk (pullback.snd P.hom Q.hom) pullback.condition.symm
    let cPb : Fan fun j : Fin (n + 2) ↦ V (a j) := Fan.mk pb fun j ↦ Fin.lastCases qQ
      (fun i ↦ qP ≫ Pi.π (fun k : Fin (n + 1) ↦ V (a k.castSucc)) i) j
    have hcL : cPb.proj (Fin.last (n + 1)) = qQ := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_last ..
    have hcC (i : Fin (n + 1)) : cPb.proj i.castSucc =
        qP ≫ Pi.π (fun k : Fin (n + 1) ↦ V (a k.castSucc)) i := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_castSucc ..
    let fk (s : Fan fun j : Fin (n + 2) ↦ V (a j)) :=
      Fan.mk s.pt fun (k : Fin (n + 1)) ↦ s.proj k.castSucc
    let hLim : IsLimit cPb := Fan.IsLimit.mk cPb
      (fun s ↦ Over.homMk (pullback.lift (Pi.lift fun i ↦ s.proj i.castSucc : s.pt ⟶ P).left
        (s.proj (Fin.last _)).left ((Over.w _).trans (Over.w _).symm))
        (by change pullback.lift _ _ _ ≫ pullback.fst P.hom Q.hom ≫ P.hom = _
            rw [pullback.lift_fst_assoc]; exact Over.w _))
      (fun s j ↦ Fin.lastCases (by rw [hcL]; exact Over.OverMorphism.ext (pullback.lift_snd ..))
        (fun i ↦ by rw [hcC i]; exact Over.OverMorphism.ext <|
          (pullback.lift_fst_assoc ..).trans (cA CommaMorphism.left (limit.lift_π (fk s) ⟨i⟩))) j)
      (fun s m hm ↦ Over.OverMorphism.ext <| pullback.hom_ext ((cA CommaMorphism.left
        (Pi.hom_ext _ _ fun i ↦ (Category.assoc m qP _).trans <|
          ((hcC i ▸ hm i.castSucc) : m ≫ qP ≫ _ = _).trans (limit.lift_π (fk s) ⟨i⟩).symm)).trans
          (pullback.lift_fst ..).symm)
        ((cA CommaMorphism.left ((hcL ▸ hm (Fin.last _)) : m ≫ qQ = _)).trans
          (pullback.lift_snd ..).symm))
    have hpb := qcqsP (qPb (U := qMk P.left ⟨‹_›, ‹_›⟩) (V := qMk Q.left ⟨‹_›, ‹_›⟩)
      (W := qMk U ⟨‹_›, ‹_›⟩) (ObjectProperty.homMk P.hom) (ObjectProperty.homMk Q.hom))
    have : CompactSpace cPb.pt.left.left := hpb.1
    have : QuasiSeparatedSpace cPb.pt.left.left := hpb.2
    exact qOver ((limit.isLimit _).conePointUniqueUpToIso hLim)

private lemma cHE_app {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : C₂ ⥤ C₃} {R₂ : C₃ ⥤ C₂} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    {X : C₁} {Y : C₃} (u : L₂.obj (L₁.obj X) ⟶ Y) :
    (a₁.comp a₂).homEquiv X Y u = a₁.homEquiv X (R₂.obj Y) (a₂.homEquiv (L₁.obj X) Y u) := by
  simp [Adjunction.homEquiv_apply, Adjunction.comp]

private lemma pEr {X Y : Scheme.{u}} (h : X ⟶ Y) (E : EtSh X) :
    (pE (rfl : h = h)).hom.app E = 𝟙 _ := by
  rw [← cancel_mono ((pE (rfl : h = h)).hom.app E), Category.id_comp]
  exact (PaperLib.EtaleCohomology.smallEtalePushforwardEq_hom_trans rfl rfl E).symm

private lemma bEr {X Y : Scheme.{u}} (h : X ⟶ Y) (E : EtSh Y) :
    (bE (rfl : h = h)).hom.app E = 𝟙 _ := ((eA h).homEquiv _ _).injective <| by
  rw [← Category.comp_id ((bE (rfl : h = h)).hom.app E),
    PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackEq rfl,
    PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_eq_symm, pEr, Category.comp_id]

private lemma pb_coh {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (p : Y ⟶ Z) {fg : W ⟶ Y}
    (hfg : f ≫ g = fg) {gp : X ⟶ Z} (hgp : g ≫ p = gp) {fgp : W ⟶ Z} (h1 : fg ≫ p = fgp)
    (h2 : f ≫ gp = fgp) (F : EtSh Z) :
    (bE hfg.symm).hom.app ((eB p).obj F) ≫ (bC f g).hom.app ((eB p).obj F) ≫
      (eB f).map ((bC g p).inv.app F ≫ (bE hgp).hom.app F) ≫ (bC f gp).inv.app F ≫
      (bE h2).hom.app F = (bC fg p).inv.app F ≫ (bE h1).hom.app F := by
  subst hfg hgp h1; let Fp := (eB p).obj F; let G := (eB ((f ≫ g) ≫ p)).obj F
  simp only [bEr, Category.id_comp, Category.comp_id]
  rw [← cancel_epi ((bC f g).inv.app Fp), Iso.inv_hom_id_app_assoc,
    ← cancel_epi ((eB f).map ((bC g p).hom.app F)), ← (eB f).map_comp_assoc, Iso.hom_inv_id_app,
    (eB f).map_id, Category.id_comp, ← cancel_epi ((bC f (g ≫ p)).hom.app F),
    Iso.hom_inv_id_app_assoc]
  apply ((eA (f ≫ g ≫ p)).homEquiv F G).injective
  have hFG : ((eA g).comp (eA f)).homEquiv Fp G ((bC f g).inv.app Fp ≫ (bC (f ≫ g) p).inv.app F) =
      (eA (f ≫ g)).homEquiv Fp G ((bC (f ≫ g) p).inv.app F) ≫ (pC f g).hom.app G := by
    rw [show (pC f g).hom.app G = ((pC f g).app G).hom from rfl, ← Iso.comp_inv_eq]
    exact (PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp f g _).symm.trans
      (by rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp])
  have hFGP : ((eA p).comp (eA (f ≫ g))).homEquiv F G ((bC (f ≫ g) p).inv.app F) =
      (eA ((f ≫ g) ≫ p)).homEquiv F G (𝟙 G) ≫ (pC (f ≫ g) p).hom.app G := by
    rw [show (pC (f ≫ g) p).hom.app G = ((pC (f ≫ g) p).app G).hom from rfl, ← Iso.comp_inv_eq]
    exact (PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp (f ≫ g) p _).symm.trans
      (by rw [Iso.hom_inv_id_app])
  rw [← Category.comp_id ((bE h2).hom.app F),
    PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackEq h2 (𝟙 _),
    PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp f _, cHE_app,
    Adjunction.homEquiv_naturality_left,
    PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp g p, cHE_app]
  dsimp only [Functor.comp_obj]
  rw [← cHE_app (eA g) (eA f), hFG, Adjunction.homEquiv_naturality_right,
    ← cHE_app (eA p) (eA (f ≫ g)), hFGP,
    PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_eq_symm h2 G]
  have hcoh := PaperLib.EtaleCohomology.smallEtalePushforward_coherence_comp f (f ≫ g) _ g p
    (g ≫ p) rfl rfl rfl h2 G
  simp only [PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_eq_symm, pEr,
    Category.id_comp, Category.comp_id] at hcoh
  have hstep := cA (fun α ↦ (pC (f ≫ g) p).hom.app G ≫ (eF p).map ((pC f g).hom.app G) ≫
    α ≫ (pE h2.symm).hom.app G) hcoh
  simp only [Category.assoc] at hstep
  have hstep2 : (pC (f ≫ g) p).hom.app G ≫ (eF p).map ((pC f g).hom.app G) ≫
      (pC g p).inv.app ((eF f).obj G) ≫ (pC f (g ≫ p)).inv.app G = (pE h2.symm).hom.app G := by
    have hL : (pC (f ≫ g) p).hom.app G ≫ (eF p).map ((pC f g).hom.app G) ≫
        (eF p).map ((pC f g).inv.app G) ≫ (pC (f ≫ g) p).inv.app G ≫ (pE h2.symm).hom.app G =
        (pE h2.symm).hom.app G := by
      rw [← (eF p).map_comp_assoc, Iso.hom_inv_id_app, (eF p).map_id, Category.id_comp,
        Iso.hom_inv_id_app_assoc]
    have hR : (pC (f ≫ g) p).hom.app G ≫ (eF p).map ((pC f g).hom.app G) ≫
        (pC g p).inv.app ((eF f).obj G) ≫ (pC f (g ≫ p)).inv.app G ≫
        (pE h2).hom.app G ≫ (pE h2.symm).hom.app G =
        (pC (f ≫ g) p).hom.app G ≫ (eF p).map ((pC f g).hom.app G) ≫
        (pC g p).inv.app ((eF f).obj G) ≫ (pC f (g ≫ p)).inv.app G := by
      rw [← PaperLib.EtaleCohomology.smallEtalePushforwardEq_hom_trans h2 h2.symm, pEr,
        Category.comp_id]
    exact hR.symm.trans (hstep.trans hL)
  simpa only [Category.assoc] using cA (_ ≫ ·) hstep2.symm

section SinglePullbackSpreadingOut

variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
  {X₀ : Scheme.{u}} (p : ∀ i, D.obj i ⟶ X₀) (hp : ∀ {j i} (f : j ⟶ i), D.map f ≫ p i = p j)
  (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u})

/-- Stagewise pullback sheaf `p_i^* F` on `D.obj i`. -/
abbrev pbStage (i : I) : Sheaf (D.obj i).smallEtaleTopology AddCommGrpCat.{u} :=
  (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} (p i)).obj F

/-- Stage-to-stage pullback transition isomorphism `(D.map f)^* (p_i^* F) ≅ p_j^* F`. -/
def pbTransIso {j i : I} (f : j ⟶ i) :
    (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} (D.map f)).obj
        (pbStage p F i) ≅ pbStage p F j :=
  (PaperLib.EtaleCohomology.smallEtalePullbackComp (D.map f) (p i)).symm.app F ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackEq (hp f)).app F

/-- Unfolding formula for `(pbTransIso p hp F f).hom`. -/
lemma pbTransIso_hom {j i : I} (f : j ⟶ i) :
    (pbTransIso p hp F f).hom =
      (PaperLib.EtaleCohomology.smallEtalePullbackComp (D.map f) (p i)).inv.app F ≫
        (PaperLib.EtaleCohomology.smallEtalePullbackEq (hp f)).hom.app F := by
  rfl

/-- Adjoint stage-to-stage sheaf transition morphism `p_i^* F ⟶ (D.map f)_* (p_j^* F)`. -/
def pbTrans {j i : I} (f : j ⟶ i) :
    pbStage p F i ⟶
      (PaperLib.EtaleCohomology.smallEtalePushforward (D.map f) AddCommGrpCat.{u}).obj
        (pbStage p F j) :=
  (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} (D.map f)).homEquiv _ _
    (pbTransIso p hp F f).hom

/-- Adjunction `homEquiv` formula for `pbTrans`. -/
lemma pbTrans_homEquiv {j i : I} (f : j ⟶ i) :
    pbTrans p hp F f =
      (PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} (D.map f)).homEquiv _ _
        (pbTransIso p hp F f).hom := by
  rfl

private lemma pbTrans_comp {k j i : I} (g : k ⟶ j) (f : j ⟶ i) (U : (D.obj i).Etale) :
    (pbTrans p hp F (g ≫ f)).hom.app (op U) =
      (pbTrans p hp F f).hom.app (op U) ≫
        (pbTrans p hp F g).hom.app (op ((sb (D.map f)).obj U)) ≫
        (pbStage p F k).obj.map ((bCE (D.map_comp g f)).hom.app U).op := by
  have h1 := pb_coh (D.map g) (D.map f) (p i) (D.map_comp g f).symm (hp f) (hp (g ≫ f)) (hp g) F
  have h2 := cA ((eA (D.map (g ≫ f))).homEquiv _ _) h1
  rw [PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackEq (D.map_comp g f),
    PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp (D.map g) (D.map f)] at h2
  have hstep : ((eA (D.map f)).comp (eA (D.map g))).homEquiv _ _
      ((eB (D.map g)).map (pbTransIso p hp F f).hom ≫ (pbTransIso p hp F g).hom) =
      pbTrans p hp F f ≫ (eF (D.map f)).map (pbTrans p hp F g) := by
    rw [cHE_app, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]; rfl
  change (((eA (D.map f)).comp (eA (D.map g))).homEquiv _ _
      ((eB (D.map g)).map (pbTransIso p hp F f).hom ≫ (pbTransIso p hp F g).hom) ≫ _ ≫ _) =
    pbTrans p hp F (g ≫ f) at h2
  rw [hstep] at h2
  have happ := cA (fun α : pbStage p F i ⟶ (eF (D.map (g ≫ f))).obj (pbStage p F k) ↦
    α.hom.app (op U)) h2.symm
  have hpf : (((pC (D.map g) (D.map f)).inv.app (pbStage p F k) ≫
      (pE (D.map_comp g f)).inv.app (pbStage p F k)).hom.app (op U)) =
      (pbStage p F k).obj.map ((bCE (D.map_comp g f)).hom.app U).op :=
    (congrArg₂ (· ≫ ·)
      (PaperLib.EtaleCohomology.smallEtalePushforwardComp_inv_app_app ..)
      (PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_app_app ..)).trans
      ((pbStage p F k).obj.map_comp _ _).symm
  exact happ.trans ((Category.assoc _ _ _).trans <|
    cA ((pbTrans p hp F f).hom.app (op U) ≫ (pbTrans p hp F g).hom.app _ ≫ ·) hpf)

private lemma pbTrans_zero {k j i : I} {h : k ⟶ j} {g : j ⟶ i} {w : k ⟶ i} (hw : h ≫ g = w)
    {U : (D.obj i).Etale} {s : (pbStage p F i).obj.obj (op U)}
    (hs : (pbTrans p hp F g).hom.app (op U) s = 0) :
    (pbTrans p hp F w).hom.app (op U) s = 0 := by
  subst hw; rw [cH (pbTrans_comp p hp F h g U) s]
  change ((pbStage p F k).obj.map _ ((pbTrans p hp F h).hom.app _
    ((pbTrans p hp F g).hom.app (op U) s))) = 0
  rw [hs]
  exact (cA ((pbStage p F k).obj.map _).hom (map_zero ((pbTrans p hp F h).hom.app _).hom)).trans
    (map_zero _)

/-- Stage-to-limit pullback isomorphism `(c.π.app i)^* (p_i^* F) ≅ pLim^* F`. -/
@[expose] def pbLimIso (c : Cone D) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    (i : I) :
    (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} (c.π.app i)).obj
        (pbStage p F i) ≅
      (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F :=
  (PaperLib.EtaleCohomology.smallEtalePullbackComp (c.π.app i) (p i)).symm.app F ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackEq (hpLim i)).app F

/-- Stage-to-limit section map `(p_i^* F)(U) ⟶ (pLim^* F)((c.π.app i)^* U)`. -/
@[expose] def pbToLim (c : Cone D) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    (i : I) (U : (D.obj i).Etale) :
    (pbStage p F i).obj.obj (op U) ⟶
      ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F).obj.obj
        (op ((c.π.app i).smallEtaleBaseChange.obj U)) :=
  ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} (c.π.app i)).homEquiv _ _
    (pbLimIso p F c pLim hpLim i).hom).hom.app (op U)

/-- Adjunction unit formula for `pbToLim`. -/
lemma pbToLim_eq (c : Cone D) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    (i : I) (U : (D.obj i).Etale) :
    pbToLim p F c pLim hpLim i U =
      ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} (c.π.app i)).unit.app
        (pbStage p F i)).hom.app (op U) ≫
        (pbLimIso p F c pLim hpLim i).hom.hom.app (op ((c.π.app i).smallEtaleBaseChange.obj U)) :=
  cA (fun α : pbStage p F i ⟶ (eF (c.π.app i)).obj ((eB pLim).obj F) ↦ α.hom.app (op U))
    (Adjunction.homEquiv_unit (eA (c.π.app i)) _ _ _)

/-- Naturality of `pbToLim` with respect to étale morphisms `v : V ⟶ U`. -/
lemma pbToLim_nat (c : Cone D) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    (i : I) {U V : (D.obj i).Etale} (v : V ⟶ U) :
    (pbStage p F i).obj.map v.op ≫ pbToLim p F c pLim hpLim i V =
      pbToLim p F c pLim hpLim i U ≫
        ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F).obj.map
          ((c.π.app i).smallEtaleBaseChange.map v).op :=
  ((eA (c.π.app i)).homEquiv _ _ (pbLimIso p F c pLim hpLim i).hom).hom.naturality v.op

/-- Compatibility of `pbToLim` with stage transitions `pbTrans`. -/
@[simp] lemma pbToLim_comp (c : Cone D) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    {j i : I} (f : j ⟶ i) (U : (D.obj i).Etale) :
    (pbTrans p hp F f).hom.app (op U) ≫
      pbToLim p F c pLim hpLim j ((D.map f).smallEtaleBaseChange.obj U) ≫
      ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F).obj.map
        (PaperLib.EtaleCohomology.coneBaseChangeIso c f U).hom.op =
      pbToLim p F c pLim hpLim i U := by
  have h1 := pb_coh (c.π.app j) (D.map f) (p i) (c.w f) (hp f) (hpLim i) (hpLim j) F
  have h2 := cA ((eA (c.π.app i)).homEquiv _ _) h1
  rw [PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackEq (c.w f).symm,
    PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp (c.π.app j) (D.map f)] at h2
  have hstep : ((eA (D.map f)).comp (eA (c.π.app j))).homEquiv _ _
      ((eB (c.π.app j)).map (pbTransIso p hp F f).hom ≫ (pbLimIso p F c pLim hpLim j).hom) =
      pbTrans p hp F f ≫ (eF (D.map f)).map
        ((eA (c.π.app j)).homEquiv _ _ (pbLimIso p F c pLim hpLim j).hom) := by
    rw [cHE_app, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]; rfl
  change (((eA (D.map f)).comp (eA (c.π.app j))).homEquiv _ _
      ((eB (c.π.app j)).map (pbTransIso p hp F f).hom ≫ (pbLimIso p F c pLim hpLim j).hom) ≫
        _ ≫ _) = ((eA (c.π.app i)).homEquiv _ _ (pbLimIso p F c pLim hpLim i).hom) at h2
  rw [hstep] at h2
  have happ := cA (fun α : pbStage p F i ⟶ (eF (c.π.app i)).obj ((eB pLim).obj F) ↦
    α.hom.app (op U)) h2
  have hpf : (((pC (c.π.app j) (D.map f)).inv.app ((eB pLim).obj F) ≫
      (pE (c.w f).symm).inv.app ((eB pLim).obj F)).hom.app (op U)) =
      ((eB pLim).obj F).obj.map (cbc c f U).hom.op := by
    rw [cbc_hom_eq]
    exact (congrArg₂ (· ≫ ·)
      (PaperLib.EtaleCohomology.smallEtalePushforwardComp_inv_app_app ..)
      (PaperLib.EtaleCohomology.smallEtalePushforwardEq_inv_app_app ..)).trans
      (((eB pLim).obj F).obj.map_comp _ _).symm
  exact (Category.assoc _ _ _).symm.trans <|
    (cA ((pbTrans p hp F f).hom.app (op U) ≫ pbToLim p F c pLim hpLim j _ ≫ ·) hpf.symm).trans <|
    (Category.assoc _ _ _).symm.trans happ

/-- Vanishing descent for sections of a single-sheaf pullback over a cofiltered affine-transition
limit. -/
lemma pb_vanish_descend [IsCofiltered I] [∀ {j i} (f : j ⟶ i), IsAffineHom (D.map f)]
    (c : Cone D) (hc : IsLimit c) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    {i₀ : I} (Z₀ : PaperLib.EtaleCohomology.EtaleQCQS (D.obj i₀))
    (s : (pbStage p F i₀).obj.obj (op Z₀.obj)) (hs : pbToLim p F c pLim hpLim i₀ Z₀.obj s = 0) :
    ∃ (k : I) (g : k ⟶ i₀), (pbTrans p hp F g).hom.app (op Z₀.obj) s = 0 := by
  classical
  let π₀ := c.π.app i₀; have : IsAffineHom π₀ := isAffineHom_π_app D c hc i₀
  have hunit : ((eA π₀).unit.app (pbStage p F i₀)).hom.app (op Z₀.obj) s = 0 := by
    have he := (cH (pbToLim_eq p F c pLim hpLim i₀ Z₀.obj) s).symm.trans hs
    have hinv := cH (cA (fun α : (eB π₀).obj (pbStage p F i₀) ⟶ _ ↦
      α.hom.app (op ((sb π₀).obj Z₀.obj))) (pbLimIso p F c pLim hpLim i₀).hom_inv_id)
        (((eA π₀).unit.app (pbStage p F i₀)).hom.app (op Z₀.obj) s)
    exact hinv.symm.trans ((ConcreteCategory.comp_apply _ _ _).trans <|
      (cA ((pbLimIso p F c pLim hpLim i₀).inv.hom.app _) he).trans (map_zero _))
  have : CompactSpace ((sb π₀).obj Z₀.obj).left := (qcqsP (qbc π₀ Z₀)).1
  choose V v hv_zero hv_mem using fun x : ((sb π₀).obj Z₀.obj).left ↦
    PaperLib.EtaleCohomology.exists_etale_vanish_of_unit_eq_zero π₀ (pbStage p F i₀) Z₀.obj s
      hunit x
  obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ Set.range ((sb π₀).map (v x)).left)
    (fun x ↦ ((sb π₀).map (v x)).left.isOpenMap.isOpen_range.mem_nhds (hv_mem x))
  let Ω : Z₀.obj.left.Opens :=
    ⨆ x ∈ fin, ⟨Set.range (v x).left, (v x).left.isOpenMap.isOpen_range⟩
  let D' := PaperLib.EtaleCohomology.pullbackDiagram D i₀ Z₀.obj.hom
  let c' := PaperLib.EtaleCohomology.pullbackCone D c i₀ Z₀.obj.hom
  have : CompactSpace ((𝟭 Scheme).obj Z₀.obj.left) := (qcqsP Z₀).1
  have : QuasiSeparatedSpace ((𝟭 Scheme).obj Z₀.obj.left) := (qcqsP Z₀).2
  have (m : Over i₀) := PaperLib.EtaleCohomology.compactSpace_pullbackDiagram_obj D i₀ Z₀.obj.hom m
  have (m : Over i₀) :=
    PaperLib.EtaleCohomology.quasiSeparatedSpace_pullbackDiagram_obj D i₀ Z₀.obj.hom m
  let eZ₀ := sbP π₀ Z₀.obj; let s2 := pullback.snd (D.map (𝟙 i₀)) Z₀.obj.hom
  let Ω₀ : (D'.obj (Over.mk (𝟙 i₀))).Opens := s2 ⁻¹ᵁ Ω
  have hΩtop : c'.π.app (Over.mk (𝟙 i₀)) ⁻¹ᵁ Ω₀ = ⊤ := Opens.ext <| by
    rw [Opens.coe_top, Scheme.Hom.coe_preimage]; ext y; simp only [Set.mem_preimage, Set.mem_univ,
      iff_true]
    obtain ⟨x, hxfin, z, hz⟩ := Set.mem_iUnion₂.mp (show eZ₀.inv y ∈ ⋃ x ∈ fin,
      Set.range ((sb π₀).map (v x)).left by rw [hfin]; trivial)
    change (PaperLib.EtaleCohomology.pbBaseMap π₀ (c.w (𝟙 i₀)) Z₀.obj.hom ≫ s2) y ∈
      (Ω : Set Z₀.obj.left)
    rw [PaperLib.EtaleCohomology.pbBaseMap_snd]
    simp only [Ω, Opens.coe_iSup, Opens.coe_mk, Set.mem_iUnion]
    refine ⟨x, hxfin, sP π₀ (V x) z, (cA (fun φ : _ ⟶ Z₀.obj.left ↦ φ z)
      (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj π₀ (v x)).symm).trans <|
      (cA (sP π₀ Z₀.obj) hz).trans <| (cA (fun φ : _ ⟶ Z₀.obj.left ↦ φ (eZ₀.inv y))
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd π₀ Z₀.obj).symm).trans <|
      (Scheme.Hom.comp_apply eZ₀.inv _ y).symm.trans (by rw [Iso.inv_hom_id_assoc])⟩
  obtain ⟨k, fkj, hk⟩ := AlgebraicGeometry.exists_map_eq_top D' c'
    (PaperLib.EtaleCohomology.isLimitPullbackCone D c hc i₀ Z₀.obj.hom) Ω₀ hΩtop
  let g : k.left ⟶ i₀ := k.hom; let dg := D.map g; refine ⟨k.left, g, ?_⟩
  let eFin : Fin fin.card ≃ fin := (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  refine sh_sep (pbStage p F k.left) (fun a ↦ (sb dg).obj (V (eFin a).1))
    (fun a ↦ (sb dg).map (v (eFin a).1)) ?_ fun a ↦
    (cH ((pbTrans p hp F g).hom.naturality (v (eFin a).1).op) s).symm.trans <|
      (cA ((pbTrans p hp F g).hom.app _) (hv_zero (eFin a).1)).trans (map_zero _)
  ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; let eZk := sbP dg Z₀.obj
  have hmemΩ : sP dg Z₀.obj y ∈ (Ω : Set Z₀.obj.left) := Eq.mp (cA (· ∈ (Ω : Set Z₀.obj.left)) <|
    (Scheme.Hom.comp_apply (D'.map fkj) s2 (eZk.hom y)).symm.trans <| (cA (fun φ : _ ⟶ Z₀.obj.left ↦
    φ (eZk.hom y)) ((cA (· ≫ s2) (PaperLib.EtaleCohomology.pullbackDiagram_map D i₀ Z₀.obj.hom
      fkj)).trans (PaperLib.EtaleCohomology.pbBaseMap_snd ..))).trans <|
    (Scheme.Hom.comp_apply eZk.hom (pullback.snd dg Z₀.obj.hom) y).symm.trans <|
    cA (fun φ : _ ⟶ Z₀.obj.left ↦ φ y)
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd dg Z₀.obj))
    (Eq.mp (cA (fun U : (D'.obj k).Opens ↦ eZk.hom y ∈ U) hk.symm) trivial)
  simp only [Ω, Opens.coe_iSup, Opens.coe_mk, Set.mem_iUnion] at hmemΩ
  obtain ⟨x, hx, hz⟩ := hmemΩ; let q := eFin.symm ⟨x, hx⟩
  exact ⟨q, by rw [PaperLib.EtaleCohomology.range_smallEtaleBaseChange_map,
    show (eFin q).1 = x from cA Subtype.val (eFin.apply_symm_apply _)]; exact hz⟩

include hp in
/-- Section descent for a single-sheaf pullback over a cofiltered affine-transition limit. -/
lemma pb_section_descend [IsCofiltered I] [∀ {j i} (f : j ⟶ i), IsAffineHom (D.map f)]
    (c : Cone D) (hc : IsLimit c) (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    {i₀ : I} (Z₀ : PaperLib.EtaleCohomology.EtaleQCQS (D.obj i₀))
    (t : ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F).obj.obj
      (op ((c.π.app i₀).smallEtaleBaseChange.obj Z₀.obj))) :
    ∃ (l : I) (f : l ⟶ i₀)
      (s : (pbStage p F l).obj.obj (op ((D.map f).smallEtaleBaseChange.obj Z₀.obj))),
      ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F).obj.map
        (PaperLib.EtaleCohomology.coneBaseChangeIso c f Z₀.obj).hom.op
          (pbToLim p F c pLim hpLim l _ s) = t := by
  classical
  let L := (eB pLim).obj F; let π₀ := c.π.app i₀; let F0 := pbStage p F i₀
  have htrans {a b : I} (f : b ⟶ a) (Za : PaperLib.EtaleCohomology.EtaleQCQS (D.obj a))
      (ta : L.obj.obj (op ((sb (c.π.app a)).obj Za.obj))) :
      (∃ (l : I) (g : l ⟶ b) (s : (pbStage p F l).obj.obj _),
        L.obj.map (cbc c g _).hom.op (pbToLim p F c pLim hpLim l _ s) =
          L.obj.map (cbc c f Za.obj).inv.op ta) →
      ∃ (l : I) (h : l ⟶ a) (s : (pbStage p F l).obj.obj _),
        L.obj.map (cbc c h Za.obj).hom.op (pbToLim p F c pLim hpLim l _ s) = ta :=
    fun ⟨l, g, s, hs⟩ ↦
      ⟨l, g ≫ f, (pbStage p F l).obj.map ((bCE (D.map_comp g f)).hom.app Za.obj).op s, by
        let eComp := (bCE (D.map_comp g f)).hom.app Za.obj
        have hN := (ConcreteCategory.comp_apply _ _ s).symm.trans
          ((cH (pbToLim_nat p F c pLim hpLim l eComp) s).trans (ConcreteCategory.comp_apply _ _ s))
        rw [hN, shMap, PaperLib.EtaleCohomology.coneBaseChangeIso_comp c g f Za.obj, ← shMap]
        dsimp only [Functor.comp_obj]; rw [hs, shHI]⟩
  have : IsAffineHom π₀ := isAffineHom_π_app D c hc i₀
  have : CompactSpace ((sb π₀).obj Z₀.obj).left := (qcqsP (qbc π₀ Z₀)).1
  let eL0 := pbLimIso p F c pLim hpLim i₀
  let t₀ := eL0.inv.hom.app (op ((sb π₀).obj Z₀.obj)) t
  have ht₀ : eL0.hom.hom.app (op ((sb π₀).obj Z₀.obj)) t₀ = t :=
    (ConcreteCategory.comp_apply _ _ t).symm.trans (cH (cA (fun α : L ⟶ L ↦ α.hom.app _)
      eL0.inv_hom_id) t)
  choose Vx rx Wx hWx ax bx hbm hbO hgm using
    PaperLib.EtaleCohomology.exists_etale_germ_eq_of_pullback π₀ F0 Z₀.obj t₀
  obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ Set.range (bx x).left)
    (fun x ↦ (bx x).left.isOpenMap.isOpen_range.mem_nhds (hbm x))
  let eFin : Fin fin.card ≃ fin := (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  let V (a) := Vx (eFin a).1; let r (a) := rx (eFin a).1; let W (a) : c.pt.Etale := Wx (eFin a).1
  have : ∀ a, IsAffine (W a).left := fun a ↦ hWx (eFin a).1
  let aM (a) := ax (eFin a).1; let bM (a) := bx (eFin a).1
  have hcW : ⋃ a, Set.range (bM a).left = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp (Eq.mp (cA (y ∈ ·) hfin.symm) trivial)
    let q := eFin.symm ⟨x, hx⟩
    exact ⟨q, by change y ∈ Set.range (bx (eFin q).1).left
                 rw [show (eFin q).1 = x from cA Subtype.val (eFin.apply_symm_apply _)]; exact hz⟩
  obtain ⟨k₁, u₁, U₁, g₁c, hc₁, heW⟩ :=
    PaperLib.EtaleCohomology.exists_etale_cover_descend c hc Z₀ W bM (fun a ↦ hbO _) hcW
  apply htrans u₁ Z₀ t; choose eWa heWa using heW
  let d₁ := D.map u₁; let t₂ := L.obj.map (cbc c u₁ Z₀.obj).inv.op t
  choose k₂ u₂ α₂ hα₂ using fun a ↦ PaperLib.EtaleCohomology.exists_etale_hom_descend_smallEtale
    c hc (U₁ a) _ ((eWa a).hom ≫ aM a ≫ (cbc c u₁ (V a)).hom)
  obtain ⟨k₃, u₃, hu₃⟩ := cofiltBnd Finset.univ k₁ k₂ u₂; apply htrans u₃ (qbc d₁ Z₀) t₂
  let d₃ := D.map u₃; let F₃ := sb (c.π.app k₃); let Z₃ := qbc d₃ (qbc d₁ Z₀)
  let c1 (A) := cbc c u₁ A; let c3 (A) := cbc c u₃ A; let S1 := sb d₁; let Fk := pbStage p F k₃
  let t₃ := L.obj.map (c3 (S1.obj Z₀.obj)).inv.op t₂; let U₃ (a) := qbc d₃ (U₁ a)
  let g₃ (a) : (U₃ a).obj ⟶ Z₃.obj := (sb d₃).map (g₁c a)
  have hcov₃ := PaperLib.EtaleCohomology.range_baseChange_cover d₃ hc₁
  have hsec₃ (a) : ∃ s₃ : Fk.obj.obj (op (U₃ a).obj),
      pbToLim p F c pLim hpLim k₃ (U₃ a).obj s₃ = L.obj.map (F₃.map (g₃ a)).op t₃ := by
    obtain ⟨h, hh⟩ := hu₃ a (Finset.mem_univ a)
    let eU := (bCE (by rw [← D.map_comp, hh])).app (U₁ a).obj
    let eV := (bCE (by rw [← D.map_comp, hh])).app (S1.obj (V a))
    let α₃ : (U₃ a).obj ⟶ (sb d₃).obj (S1.obj (V a)) := eU.hom ≫ (sb (D.map h)).map (α₂ a) ≫ eV.inv
    let r₁ : (pbStage p F k₁).obj.obj (op (S1.obj (V a))) :=
      (pbTrans p hp F u₁).hom.app (op (V a)) (r a)
    let r₃ : Fk.obj.obj (op ((sb d₃).obj (S1.obj (V a)))) :=
      (pbTrans p hp F u₃).hom.app (op (S1.obj (V a))) r₁
    refine ⟨Fk.obj.map α₃.op r₃, ?_⟩
    have hNr := (ConcreteCategory.comp_apply _ _ r₃).symm.trans
      ((cH (pbToLim_nat p F c pLim hpLim k₃ α₃) r₃).trans (ConcreteCategory.comp_apply _ _ r₃))
    refine hNr.trans ?_
    have hCa {j i} (w : j ⟶ i) (A) (x) : L.obj.map (cbc c w A).hom.op
        (pbToLim p F c pLim hpLim j _ ((pbTrans p hp F w).hom.app (op A) x)) =
        pbToLim p F c pLim hpLim i A x :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans <|
        (ConcreteCategory.comp_apply _ _ x).symm.trans (cH (pbToLim_comp p hp F c pLim hpLim w A) x)
    have hr3_lim : pbToLim p F c pLim hpLim k₃ _ r₃ =
        L.obj.map (c3 _).inv.op (L.obj.map (c1 (V a)).inv.op
          (pbToLim p F c pLim hpLim i₀ (V a) (r a))) :=
      (shIH L (c3 _) _).symm.trans (cA (L.obj.map (c3 _).inv.op) <| (hCa u₃ (S1.obj (V a)) r₁).trans
        <| (shIH L (c1 (V a)) _).symm.trans (cA (L.obj.map (c1 (V a)).inv.op) (hCa u₁ (V a) (r a))))
    have hα₃_lim : (c3 (U₁ a).obj).hom ≫ F₃.map α₃ =
        (eWa a).hom ≫ aM a ≫ (c1 (V a)).hom ≫ (c3 (S1.obj (V a))).hom := by
      have hUV (A) : (c3 A).hom ≫ F₃.map (((bCE (by rw [← D.map_comp, hh])).app A).hom) =
          (cbc c (u₂ a) A).hom ≫ (cbc c h _).hom := by
        subst hh; exact PaperLib.EtaleCohomology.coneBaseChangeIso_comp c h (u₂ a) A
      rw [← cancel_mono (F₃.map eV.hom), Category.assoc,
        show F₃.map α₃ ≫ F₃.map eV.hom = F₃.map eU.hom ≫ F₃.map ((sb (D.map h)).map (α₂ a)) by
          rw [← Functor.map_comp]; dsimp only [α₃]
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp],
        ← Category.assoc]
      dsimp only [eU, eV]; rw [hUV _, Category.assoc, (cbc_nat c h (α₂ a)).symm, ← Category.assoc,
        hα₂ a]; simp only [Category.assoc]; rw [hUV _]
    have hg₃_lim : (c3 (U₁ a).obj).hom ≫ F₃.map (g₃ a) =
        (eWa a).hom ≫ bM a ≫ (c1 Z₀.obj).hom ≫ (c3 (S1.obj Z₀.obj)).hom := by
      rw [(cbc_nat c u₃ (g₁c a)).symm, heWa a, Category.assoc, Category.assoc]
    have hg : L.obj.map (aM a).op (pbToLim p F c pLim hpLim i₀ _ (r a)) =
        L.obj.map (bM a).op t := by
      rw [cH (pbToLim_eq p F c pLim hpLim i₀ (V a)) (r a), ← ht₀]
      exact (cH (eL0.hom.hom.naturality (aM a).op) _).symm.trans <|
        (cA (eL0.hom.hom.app _) (hgm (eFin a).1)).trans (cH (eL0.hom.hom.naturality (bM a).op) t₀)
    have hmor {A : (D.obj i₀).Etale} {φ : (U₃ a).obj ⟶ (sb d₃).obj (S1.obj A)}
        {ψ : W a ⟶ (sb π₀).obj A}
        (hφ : (c3 (U₁ a).obj).hom ≫ F₃.map φ = (eWa a).hom ≫ ψ ≫ (c1 A).hom ≫ (c3 (S1.obj A)).hom) :
        F₃.map φ ≫ (c3 _).inv ≫ (c1 A).inv = (c3 (U₁ a).obj).inv ≫ (eWa a).hom ≫ ψ := by
      rw [Iso.eq_inv_comp, ← Category.assoc, hφ]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hr3_lim, shMap, shMap, Category.assoc, hmor hα₃_lim,
      show t₃ = L.obj.map (c3 _).inv.op (L.obj.map (c1 Z₀.obj).inv.op t) from rfl,
      shMap, shMap, Category.assoc, hmor hg₃_lim, ← shMap, ← shMap, ← shMap, ← shMap, hg]
  choose s₃ hs₃ using hsec₃
  have hov (q : Fin fin.card × Fin fin.card) : ∃ (lp : I) (wp : lp ⟶ k₃),
      (pbTrans p hp F wp).hom.app _
        (Fk.obj.map (pullback.fst (g₃ q.1) (g₃ q.2)).op (s₃ q.1) -
          Fk.obj.map (pullback.snd (g₃ q.1) (g₃ q.2)).op (s₃ q.2)) = 0 := by
    refine pb_vanish_descend p hp F c hc pLim hpLim
      (qPb (ObjectProperty.homMk (g₃ q.1)) (ObjectProperty.homMk (g₃ q.2))) _ ?_
    rw [map_sub, sub_eq_zero]
    have hNa {U V} (v : V ⟶ U) (x) :=
      (ConcreteCategory.comp_apply _ _ x).symm.trans (cH (pbToLim_nat p F c pLim hpLim k₃ v) x)
    exact (hNa _ (s₃ q.1)).trans <| (cA _ (hs₃ q.1)).trans <| (shMap ..).trans <|
      (cA (fun φ : _ ⟶ _ ↦ L.obj.map φ.op t₃)
        (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])).trans <|
      (shMap ..).symm.trans <| (cA _ (hs₃ q.2).symm).trans (hNa _ (s₃ q.2)).symm
  choose lp wp hwp using hov; obtain ⟨l, w, hw⟩ := cofiltBnd Finset.univ k₃ lp wp
  let dw := D.map w; let Fl := pbStage p F l; let Ul (a) := (sb dw).obj (U₃ a).obj
  let gl (a) : Ul a ⟶ (sb dw).obj Z₃.obj := (sb dw).map (g₃ a)
  obtain ⟨s_l, hs_l⟩ := sh_glue Fl Ul gl (PaperLib.EtaleCohomology.range_baseChange_cover dw hcov₃)
    (fun a ↦ (pbTrans p hp F w).hom.app (op (U₃ a).obj) (s₃ a)) fun a b ↦ by
      have := PaperLib.EtaleCohomology.preservesFiniteLimits_smallEtaleBaseChange dw
      let eP := PreservesPullback.iso (sb dw) (g₃ a) (g₃ b)
      apply (AddCommGrpCat.mono_iff_injective (Fl.obj.map eP.hom.op)).1 inferInstance
      let pf := pullback.fst (g₃ a) (g₃ b); let ps := pullback.snd (g₃ a) (g₃ b)
      refine (shMap Fl _ _ _).trans <| (cA (fun φ : _ ⟶ _ ↦ Fl.obj.map φ.op _)
        (PreservesPullback.iso_hom_fst (sb dw) (g₃ a) (g₃ b))).trans <| Eq.trans ?_
        ((cA (fun φ : _ ⟶ _ ↦ Fl.obj.map φ.op _)
          (PreservesPullback.iso_hom_snd (sb dw) (g₃ a) (g₃ b))).symm.trans (shMap Fl _ _ _).symm)
      have hnat {A B : (D.obj k₃).Etale} (q : A ⟶ B) (x) :=
        (ConcreteCategory.comp_apply _ _ x).symm.trans <|
          (cH ((pbTrans p hp F w).hom.naturality q.op) x).symm.trans
            (ConcreteCategory.comp_apply _ _ x)
      refine sub_eq_zero.mp <| ((congrArg₂ (· - ·) (hnat pf (s₃ a)) (hnat ps (s₃ b))).trans
        (map_sub ((pbTrans p hp F w).hom.app _).hom _ _).symm).trans ?_
      obtain ⟨h, hh⟩ := hw (a, b) (Finset.mem_univ _)
      exact pbTrans_zero p hp F hh (hwp (a, b))
  refine ⟨l, w, s_l, sub_eq_zero.mp <| sh_sep L (fun a ↦ F₃.obj (U₃ a).obj) (fun a ↦ F₃.map (g₃ a))
    (PaperLib.EtaleCohomology.range_baseChange_cover (c.π.app k₃) hcov₃) fun a ↦
    (map_sub _ _ _).trans (sub_eq_zero.mpr ?_)⟩
  have hNa := (ConcreteCategory.comp_apply _ _ s_l).symm.trans
    ((cH (pbToLim_nat p F c pLim hpLim l (gl a)) s_l).trans (ConcreteCategory.comp_apply _ _ s_l))
  have hCa := (ConcreteCategory.comp_apply _ _ _).symm.trans <|
    (ConcreteCategory.comp_apply _ _ (s₃ a)).symm.trans
      (cH (pbToLim_comp p hp F c pLim hpLim w (U₃ a).obj) (s₃ a))
  rw [← hs₃ a, shMap, cbc_nat c w (g₃ a), ← shMap]
  change L.obj.map (cbc c w (U₃ a).obj).hom.op
    (L.obj.map ((sb (c.π.app l)).map (gl a)).op (pbToLim p F c pLim hpLim l ((sb dw).obj Z₃.obj)
      s_l)) = _
  rw [← hNa]; exact (cA (L.obj.map (cbc c w (U₃ a).obj).hom.op) (cA _ (hs_l a))).trans hCa

private def Modeled (c : Cone D) (U : c.pt.Etale) : Prop :=
  ∃ (i : I) (Z : PaperLib.EtaleCohomology.EtaleQCQS (D.obj i)),
    Nonempty ((sb (c.π.app i)).obj Z.obj ≅ U)

private def ModeledCover (c : Cone D) {U : c.pt.Etale} {m : ℕ} (V : UL m → Over U) : Prop :=
  ∃ (k : I) (Zk : PaperLib.EtaleCohomology.EtaleQCQS (D.obj k))
    (eZk : (sb (c.π.app k)).obj Zk.obj ≅ U) (Wk : UL m → Over Zk.obj),
    (∀ a, qcs (Wk a).left.left) ∧ V = (Over.post (sb (c.π.app k)) ⋙ Over.map eZk.hom).obj ∘ Wk

private lemma mRef [IsCofiltered I] [∀ {j i} (f : j ⟶ i), IsAffineHom (D.map f)]
    (c : Cone D) (hc : IsLimit c) (U : c.pt.Etale) (hU : Modeled c U) {R : Sieve U}
    (hR : R ∈ etT c.pt U) : ∃ (m : ℕ) (V : UL m → Over U), ModeledCover c V ∧
      (⋃ a, Set.range (V a).hom.left = Set.univ) ∧ ∀ a, R (V a).hom := by
  have etIsoIH {X : Scheme.{u}} {A B : X.Etale} (e : A ≅ B) : e.inv.left ≫ e.hom.left = 𝟙 B.left :=
    cA CommaMorphism.left ((Scheme.Etale.forget X).congr_map e.inv_hom_id)
  obtain ⟨i₀, Z₀, ⟨eU₀⟩⟩ := hU; let π₀ := c.π.app i₀; let Zb := (sb π₀).obj Z₀.obj
  have : IsAffineHom π₀ := isAffineHom_π_app D c hc i₀
  have : CompactSpace Zb.left := (qcqsP (qbc π₀ Z₀)).1
  have : IsIso eU₀.inv.left := ((etFgt c.pt).mapIso eU₀.symm).isIso_hom
  have : IsIso eU₀.hom.left := ((etFgt c.pt).mapIso eU₀).isIso_hom
  have : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace eU₀.inv.left
  obtain ⟨m, W, f, hWf, hcov⟩ :=
    PaperLib.EtaleCohomology.exists_fin_affine_etale_cover_of_mem_smallEtaleTopology hR
  have (a : Fin m) : IsAffine (W a).left := (hWf a).1; let b (a : Fin m) : W a ⟶ Zb := f a ≫ eU₀.inv
  have hO (a : Fin m) :
      ∃ O : Zb.left.Opens, IsAffineOpen O ∧ Set.range (b a).left ⊆ (O : Set _) := by
    obtain ⟨O, hOaff, hOsub⟩ := (hWf a).2.2
    refine ⟨eU₀.hom.left ⁻¹ᵁ O, hOaff.preimage_of_isIso eU₀.hom.left, fun _ ⟨z, hz⟩ ↦ ?_⟩
    subst hz; change eU₀.hom.left (eU₀.inv.left ((f a).left z)) ∈ O
    rw [← Scheme.Hom.comp_apply, etIsoIH eU₀]; exact hOsub ⟨z, rfl⟩
  have hcovb : ⋃ a, Set.range (b a).left = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨a, z, hz⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (eU₀.hom.left x))
    exact ⟨a, z, by change eU₀.inv.left ((f a).left z) = x; rw [hz, ← Scheme.Hom.comp_apply,
      show eU₀.hom.left ≫ eU₀.inv.left = 𝟙 _ from etIsoIH eU₀.symm]; rfl⟩
  obtain ⟨k, u, Uk, gk, hcovk, heW⟩ :=
    PaperLib.EtaleCohomology.exists_etale_cover_descend c hc Z₀ W b hO hcovb
  let πk := c.π.app k; let Zk := qbc (D.map u) Z₀; let eZk := (cbc c u Z₀.obj).symm ≪≫ eU₀
  let Wk (a : UL m) : Over Zk.obj := Over.mk (gk a.down)
  let V (a : UL m) : Over U := (Over.post (sb πk) ⋙ Over.map eZk.hom).obj (Wk a)
  refine ⟨m, V, ⟨k, Zk, eZk, Wk, fun a ↦ qcqsP (Uk a.down), rfl⟩, ?_, fun a ↦ ?_⟩
  · have hrc := PaperLib.EtaleCohomology.range_baseChange_cover πk hcovk
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨a, z, hz⟩ := Set.mem_iUnion.mp (hrc.symm ▸ Set.mem_univ (eZk.inv.left x))
    exact ⟨⟨a⟩, z, by change eZk.hom.left (((sb πk).map (gk a)).left z) = x
                      rw [hz, ← Scheme.Hom.comp_apply, etIsoIH eZk]; rfl⟩
  · obtain ⟨eW, heW⟩ := heW a.down
    rw [show (V a).hom = eW.hom ≫ f a.down by
      change (sb πk).map (gk a.down) ≫ (cbc c u Z₀.obj).inv ≫ eU₀.hom = _
      rw [heW]
      simp only [b, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]]
    exact R.downward_closed (hWf a.down).2.1 eW.hom

private lemma mProd (c : Cone D) (U : c.pt.Etale) {m : ℕ} (V : UL m → Over U)
    (hV : ModeledCover c V) (r : ℕ) (a : Fin (r + 1) → UL m) :
    Modeled c (∏ᶜ fun j ↦ V (a j)).left := by
  obtain ⟨k, Zk, eZk, Wk, hWk, rfl⟩ := hV; have := piCompIso (c.π.app k) eZk Wk a
  obtain ⟨_, _⟩ := qcqsP Zk
  exact ⟨k, qMk (∏ᶜ fun j ↦ Wk (a j)).left (qcqs_pi_over Wk hWk r a),
    ⟨(Over.forget U).mapIso
      (asIso (piComparison (Over.post (sb (c.π.app k)) ⋙ Over.map eZk.hom) fun j ↦ Wk (a j)))⟩⟩

include hp in
/-- **SGA 4 Exposé VII §5.8 acyclicity for pullbacks of injectives**: if `c` is a cofiltered limit
of QCQS schemes with affine transitions and every `p i^* F` is injective, then `pLim^* F` has
vanishing positive-degree small étale cohomology `H^{q+1}(c.pt, pLim^* F) = 0`. -/
theorem subsingleton_H_succ_pullback_injective [IsCofiltered I]
    [∀ {j i} (f : j ⟶ i), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c)
    (pLim : c.pt ⟶ X₀) (hpLim : ∀ i, c.π.app i ≫ p i = pLim)
    (hInj : ∀ i, Injective ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u}
      (p i)).obj F)) (q : ℕ) :
    Subsingleton (((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} pLim).obj F).H
      (q + 1)) := by
  classical
  let L := (eB pLim).obj F
  have hEx : ∀ (U : c.pt.Etale), Modeled c U → ∀ (m : ℕ) (V : UL m → Over U), ModeledCover c V →
      ∀ n : ℕ, ((cechComplexFunctor V).obj (L.over U).obj).ExactAt (n + 1) := by
    intro U _ m V hV n; obtain ⟨k₀, Zk₀, eZk₀, Wk₀, hWk₀, rfl⟩ := hV; obtain ⟨_, _⟩ := qcqsP Zk₀
    let Z := Zk₀.obj; let Ix (r : ℕ) := Fin (r + 1) → UL m
    let C := cechComplexFunctor (A := Ab.{u}) Wk₀
    let P₀ : Over Z ⥤ Over U := Over.post (sb (c.π.app k₀)) ⋙ Over.map eZk₀.hom
    let cmP (l : I) (f : l ⟶ k₀) : (Over Z)ᵒᵖ ⥤ Ab.{u} :=
      (Over.post (sb (D.map f))).op ⋙ ((pbStage p F l).over ((sb (D.map f)).obj Z)).obj
    let cmL (l : I) (f : l ⟶ k₀) : cmP l f ⟶ P₀.op ⋙ (L.over U).obj :=
      ⟨fun X ↦ pbToLim p F c pLim hpLim l _ ≫ L.obj.map (cbc c f X.unop.left).hom.op,
       fun _ _ u ↦ by
         change (pbStage p F l).obj.map ((sb (D.map f)).map u.unop.left).op ≫
             pbToLim p F c pLim hpLim l _ ≫ _ =
           pbToLim p F c pLim hpLim l _ ≫ L.obj.map _ ≫
             L.obj.map ((sb (c.π.app k₀)).map u.unop.left).op
         rw [← Category.assoc, pbToLim_nat, Category.assoc, ← L.obj.map_comp, ← op_comp,
           ← L.obj.map_comp, ← op_comp, cbc_nat c f u.unop.left]⟩
    let cmS {l₁ l₂ : I} (f₁ : l₁ ⟶ k₀) (g : l₂ ⟶ l₁) : cmP l₁ f₁ ⟶ cmP l₂ (g ≫ f₁) :=
      ⟨fun X ↦ (pbTrans p hp F g).hom.app (op ((sb (D.map f₁)).obj X.unop.left)) ≫
          (pbStage p F l₂).obj.map ((bCE (D.map_comp g f₁)).hom.app X.unop.left).op,
       fun _ _ u ↦ (Category.assoc _ _ _).symm.trans <|
         (cA (· ≫ _) ((pbTrans p hp F g).hom.naturality _)).trans <|
         (Category.assoc _ _ _).trans <| cA (_ ≫ ·) <|
         ((pbStage p F l₂).obj.map_comp _ _).symm.trans <|
         (cA (pbStage p F l₂).obj.map (cA Quiver.Hom.op
           ((bCE (D.map_comp g f₁)).hom.naturality u.unop.left).symm)).trans
           ((pbStage p F l₂).obj.map_comp _ _)⟩
    have cmS_L {l₁ l₂ : I} (f₁ : l₁ ⟶ k₀) (g : l₂ ⟶ l₁) : cmS f₁ g ≫ cmL l₂ (g ≫ f₁) = cmL l₁ f₁ :=
      NatTrans.ext (funext fun X ↦ (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) <|
        (Category.assoc _ _ _).symm.trans <| (cA (· ≫ _) (pbToLim_nat p F c pLim hpLim l₂ _)).trans
        <| (Category.assoc _ _ _).trans <| cA (_ ≫ ·) <| (L.obj.map_comp _ _).symm.trans <|
        (cA L.obj.map ((cA Quiver.Hom.op (PaperLib.EtaleCohomology.coneBaseChangeIso_comp c g f₁
          X.unop.left)).trans op_comp)).trans (L.obj.map_comp _ _)).trans <|
        (cA (_ ≫ ·) (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans
        (cA (· ≫ L.obj.map (cbc c f₁ X.unop.left).hom.op)
          (pbToLim_comp p hp F c pLim hpLim g ((sb (D.map f₁)).obj X.unop.left))))
    change ((cechComplexFunctor fun i ↦ P₀.obj (Wk₀ i)).obj (L.over U).obj).ExactAt (n + 1)
    rw [← Functor.exactAt_cechComplexFunctor_obj_comp_iff P₀ Wk₀ (L.over U).obj
      (fun _ a ↦ piCompIso (c.π.app k₀) eZk₀ Wk₀ a) (n + 1),
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.ab_exact_iff]
    let Qlim := P₀.op ⋙ (L.over U).obj; intro z hz
    let PW {r : ℕ} (a : Ix r) := ∏ᶜ fun j ↦ Wk₀ (a j)
    let Tlim (a' : Ix (n + 1)) := Qlim.obj (op (PW a'))
    have hlift (a : Ix (n + 1)) : ∃ (la : I) (fa : la ⟶ k₀) (sa : (cmP la fa).obj (op (PW a))),
        (cmL la fa).app (op (PW a)) sa = Pi.π Tlim a z :=
      pb_section_descend p hp F c hc pLim hpLim
        (qMk (PW a).left (qcqs_pi_over Wk₀ hWk₀ (n + 1) a)) _
    choose la fa sa hsa using hlift; obtain ⟨l₁, f₁, hf₁⟩ := cofiltBnd Finset.univ k₀ la fa
    let Q₁ := cmP l₁ f₁; let α₁ := cmL l₁ f₁
    let cπ := TauCeti.CategoryTheory.cechComplexFunctor_map_f_π (A := Ab.{u}) Wk₀
    have hs₁_ex (a) : ∃ s₁ : Q₁.obj (op (PW a)), α₁.app (op (PW a)) s₁ = Pi.π Tlim a z := by
      obtain ⟨ha, hha⟩ := hf₁ a (Finset.mem_univ a); subst hha
      exact ⟨(cmS (fa a) ha).app (op (PW a)) (sa a),
        (cH (cA (fun τ ↦ τ.app (op _)) (cmS_L (fa a) ha)) (sa a)).trans (hsa a)⟩
    choose s₁ hs₁ using hs₁_ex; let T₁ (a' : Ix (n + 1)) := Q₁.obj (op (PW a'))
    let z₁ : (C.obj Q₁).X (n + 1) := piAb_mk T₁ s₁
    have hz₁_lim : (C.map α₁).f (n + 1) z₁ = z := piAb_ext Tlim fun a ↦
      (cH (cπ Q₁ α₁ (n + 1) a) z₁).trans <| (cA (α₁.app _) (piAb_mk_π T₁ s₁ a)).trans (hs₁ a)
    let w₁ := (C.obj Q₁).d (n + 1) (n + 2) z₁; let W₁ (b' : Ix (n + 2)) := Q₁.obj (op (PW b'))
    let Wlim (b' : Ix (n + 2)) := Qlim.obj (op (PW b'))
    have hw₁_lim : (C.map α₁).f (n + 2) w₁ = 0 :=
      (cH ((C.map α₁).comm (n + 1) (n + 2)) z₁).symm.trans <|
        (cA ((C.obj Qlim).d (n + 1) (n + 2)) hz₁_lim).trans hz
    have hwk (b : Ix (n + 2)) : ∃ (lb : I) (gb : lb ⟶ l₁),
        (pbTrans p hp F gb).hom.app _ (Pi.π W₁ b w₁) = 0 := by
      refine pb_vanish_descend p hp F c hc pLim hpLim
        (qbc (D.map f₁) (qMk (PW b).left (qcqs_pi_over Wk₀ hWk₀ (n + 2) b))) _ ?_
      have h0 : α₁.app (op (PW b)) (Pi.π W₁ b w₁) = 0 :=
        (cH (cπ Q₁ α₁ (n + 2) b) w₁).symm.trans <|
          (cA (Pi.π Wlim b) hw₁_lim).trans (map_zero (Pi.π Wlim b).hom)
      exact (shIH L (cbc c f₁ (PW b).left) _).symm.trans <|
        (cA (L.obj.map (cbc c f₁ (PW b).left).inv.op) h0).trans (map_zero _)
    choose lb gb hgb using hwk; obtain ⟨l₂, g₂, hg₂⟩ := cofiltBnd Finset.univ l₁ lb gb
    let Q₂ := cmP l₂ (g₂ ≫ f₁); let β := cmS f₁ g₂; let α₂ := cmL l₂ (g₂ ≫ f₁)
    let z₂ := (C.map β).f (n + 1) z₁
    have hz₂ : (C.obj Q₂).d (n + 1) (n + 2) z₂ = 0 := by
      rw [show (C.obj Q₂).d _ _ z₂ = (C.map β).f (n + 2) w₁ from
        cH ((C.map β).comm (n + 1) (n + 2)) z₁]
      refine piAb_ext (fun b' : Ix (n + 2) ↦ Q₂.obj (op (PW b'))) fun b ↦
        ((cH (cπ Q₁ β (n + 2) b) w₁).trans ?_).trans (map_zero _).symm
      obtain ⟨hb, hhb⟩ := hg₂ b (Finset.mem_univ b)
      exact (cA ((pbStage p F l₂).obj.map _) (pbTrans_zero p hp F hhb (hgb b))).trans (map_zero _)
    have hEx₂ : (C.obj Q₂).ExactAt (n + 1) := by
      let d := D.map (g₂ ≫ f₁)
      have := PaperLib.EtaleCohomology.preservesFiniteLimits_smallEtaleBaseChange d
      have hP₂ (r) (a : Ix r) : IsIso (piComparison (Over.post (sb d)) fun j ↦ Wk₀ (a j)) :=
        have := presProdOver (sb d) Z (r + 1); inferInstance
      dsimp only [C, Q₂, cmP]
      rw [Functor.exactAt_cechComplexFunctor_obj_comp_iff (Over.post (sb d) (X := Z)) Wk₀ _ hP₂ _]
      have := hInj l₂
      exact @TauCeti.CategoryTheory.exactAt_cechComplexFunctor_obj_of_injective
        _ _ _ _ _ _ (injOver _ (pbStage p F l₂)) n
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp
      ((HomologicalComplex.exactAt_iff' _ n _ _ (by simp) (by simp)).mp hEx₂) z₂ hz₂
    let f2 := C.map α₂
    refine ⟨f2.f n y, (cH (f2.comm n (n + 1)) y).trans <| (cA (f2.f (n + 1)) hy).trans <|
      (cH (show (C.map β).f (n + 1) ≫ f2.f (n + 1) = (C.map α₁).f (n + 1) by
        rw [← HomologicalComplex.comp_f, ← C.map_comp, cmS_L f₁ g₂]) z₁).trans hz₁_lim⟩
  let i₀ : I := IsCofiltered.nonempty.some
  have hTop : Modeled c (Scheme.Etale.mk (𝟙 c.pt)) :=
    ⟨i₀, qMk (Scheme.Etale.mk (𝟙 (D.obj i₀)))
        ⟨show CompactSpace (D.obj i₀) from inferInstance,
         show QuasiSeparatedSpace (D.obj i₀) from inferInstance⟩,
      ⟨(isTerminalBaseChangeMkId (c.π.app i₀)).uniqueUpToIso (Scheme.Etale.mkIdTerminal c.pt)⟩⟩
  have := PaperLib.EtaleCohomology.subsingleton_H'_of_cech_exact (Modeled c) (ModeledCover c)
    (mRef c hc) (fun U _ _ V hV k a ↦ mProd c U V hV k a) L hEx q (Scheme.Etale.mk (𝟙 c.pt)) hTop
  exact (Sheaf.cohomologyPresheafObjIsoH L (q + 1)
    (Scheme.Etale.mkIdTerminal c.pt)).addCommGroupIsoToAddEquiv.symm.subsingleton

end SinglePullbackSpreadingOut

end EtaleInjectiveAndLimit


end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
