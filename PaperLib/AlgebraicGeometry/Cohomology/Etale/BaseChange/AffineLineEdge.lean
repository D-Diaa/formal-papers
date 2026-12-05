/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.AffineLinePurity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.HigherDirectImage
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Derived Edge Maps and Diagonal `Ext` Interchange on `ℙ¹_A ×_A ℙ¹_A`

For any strictly Henselian local ring `A` and `n ≥ 1` with `IsUnit (n : A)`, establishes on
`Scheme.smallEtaleTopology`:
1. Full faithfulness of `forgetModSheaf` for `ZModLift n` (`liftZModSheafHom`).
2. Additivity and left/right naturality of the degree-`2` derived-pushforward edge map
   `rightDerivedEdgeTwoAb`.
3. The diagonal-lift `Ext` tensor-interchange theorem on `ℙ¹_A ×_A ℙ¹_A`
   (Milne, *Étale Cohomology*, Ch. VI §5.1; SGA 4 Exposé XVI §3.7).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open Category (assoc id_comp comp_id)
open Ext (mk₀ mapExactFunctor comp_assoc mk₀_comp_mk₀ mapExactFunctor_comp mapExactFunctor_mk₀
  mapExactFunctor_comp_mk₀_natTransApp)
open Functor.Monoidal (εIso)
open Scheme (smallEtaleTopology pointSmallEtale smallEtaleMu)
open projectiveLine (infinitySection)
open scoped TensorProduct PaperLib Polynomial

universe u

namespace PaperLib

section

/-- Local `HasExt` instance on abelian étale sheaves aligned with the ambient `Abelian` instance. -/
local instance (priority := high) instHasExtSmallEtaleAbEdge (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasExt.{u} _

/-- Local `HasExt` instance on module étale sheaves aligned with the ambient `Abelian` instance. -/
local instance (priority := high) instHasExtSmallEtaleModEdge (X : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] : HasExt.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  IsGrothendieckAbelian.hasExt.{u} _

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtAb (S : Scheme.{u}) := Sheaf S.smallEtaleTopology Ab.{u}

private abbrev ModC (Λ : Type u) [CommRing Λ] := ModuleCat.{u} Λ

private abbrev EtMod (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :=
  Sheaf S.smallEtaleTopology (ModC Λ)

private abbrev pbMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :=
  f.smallEtalePullback (ModC Λ)

private abbrev pfMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :=
  f.smallEtalePushforward (ModC Λ)

private abbrev adjMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :=
  f.smallEtaleAdjunction (ModC Λ)

private abbrev pbAb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev pfAb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev adjAb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}

/-! ### Section 0: Full Faithfulness, Degree-`2` Edge Map, and Diagonal Interchange -/

attribute [-instance] ULift.ring in
/-- Every abelian-sheaf morphism between `ZModLift n`-module sheaves is automatically
`ZModLift n`-linear, so `forgetModSheaf X (ZModLift n)` is full. -/
@[expose] def liftZModSheafHom (X : Scheme.{u}) (n : ℕ) [NeZero n]
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))}
    (φ : (forgetModSheaf X (ZModLift.{u} n)).obj F ⟶
      (forgetModSheaf X (ZModLift.{u} n)).obj G) : F ⟶ G :=
  ObjectProperty.homMk
    { app U :=
        let fU : F.obj.obj U →+ G.obj.obj U := (φ.hom.app U).hom
        ModuleCat.ofHom
          { toFun := fU
            map_add' := fU.map_add'
            map_smul' c x := by
              change fU (c • x) = c • fU x
              rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
              exact map_nsmul fU c.down.val x }
      naturality {U V} g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
        ConcreteCategory.congr_hom (φ.hom.naturality g) x }

attribute [-instance] ULift.ring in
/-- Applying `forgetModSheaf` to `liftZModSheafHom` recovers the original abelian morphism. -/
@[simp] theorem forgetModSheaf_map_liftZModSheafHom (X : Scheme.{u}) (n : ℕ) [NeZero n]
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))}
    (φ : (forgetModSheaf X (ZModLift.{u} n)).obj F ⟶
      (forgetModSheaf X (ZModLift.{u} n)).obj G) :
    (forgetModSheaf X (ZModLift.{u} n)).map (liftZModSheafHom X n φ) = φ := by
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun x ↦ rfl

private def singlePlusObj' (C : Type*) [Category* C] [Abelian C] (p : ℤ) (X : C) :
    CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C p).obj X, p, inferInstance⟩

private def singlePlusToQ' (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) :
    (DerivedCategory.Plus.singleFunctor C p).obj X ≅
      DerivedCategory.Plus.Q.obj (singlePlusObj' C p X) :=
  DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso C p).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C p).app X ≪≫
      (DerivedCategory.Plus.QCompιIso C).symm.app (singlePlusObj' C p X))

private theorem singlePlusToQ'_hom_nat {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor C p).map φ ≫ (singlePlusToQ' C p Y).hom =
      (singlePlusToQ' C p X).hom ≫
        DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C p).map φ) :
            singlePlusObj' C p X ⟶ singlePlusObj' C p Y) := by
  ext1
  let e1 := DerivedCategory.Plus.singleFunctorιIso C p
  let e2 := DerivedCategory.singleFunctorIsoCompQ C p
  let e3 := DerivedCategory.Plus.QCompιIso C
  let φ' : singlePlusObj' C p X ⟶ singlePlusObj' C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  exact (assoc _ _ _).symm.trans <|
    (congrArg (· ≫ e2.hom.app Y ≫ e3.inv.app (singlePlusObj' C p Y)) (e1.hom.naturality φ)).trans <|
    (assoc _ _ _).trans <| (congrArg (e1.hom.app X ≫ ·) <|
      (assoc _ _ _).symm.trans <|
      (congrArg (· ≫ e3.inv.app (singlePlusObj' C p Y)) (e2.hom.naturality φ)).trans <|
      (assoc _ _ _).trans <| (congrArg (e2.hom.app X ≫ ·) (e3.inv.naturality φ')).trans
        (assoc _ _ _).symm).trans (assoc _ _ _).symm

private theorem singlePlusToQ'_inv_nat {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (singlePlusToQ' C p X).inv ≫ (DerivedCategory.Plus.singleFunctor C p).map φ =
      DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C p).map φ) :
            singlePlusObj' C p X ⟶ singlePlusObj' C p Y) ≫
        (singlePlusToQ' C p Y).inv := by
  rw [← cancel_epi (singlePlusToQ' C p X).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (singlePlusToQ' C p Y).hom, assoc, assoc, Iso.inv_hom_id, comp_id,
    singlePlusToQ'_hom_nat]

private theorem singlePlusRightDerivedComparison_nat {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor D p).map (F.map φ) ≫
        singlePlusRightDerivedComparison F p Y =
      singlePlusRightDerivedComparison F p X ≫
        F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C p).map φ) := by
  let φC : singlePlusObj' C p X ⟶ singlePlusObj' C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  let φD : singlePlusObj' D p (F.obj X) ⟶ singlePlusObj' D p (F.obj Y) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor D p).map (F.map φ))
  let ψ (Z : C) :
      singlePlusObj' D p (F.obj Z) ⟶ F.mapCochainComplexPlus.obj (singlePlusObj' C p Z) :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app Z)
  have hMid : φD ≫ ψ Y = ψ X ≫ F.mapCochainComplexPlus.map φC := by
    ext1; exact (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.naturality φ
  have hUnit := F.rightDerivedFunctorPlusUnit.naturality φC
  dsimp only [Functor.comp_map] at hUnit
  change (DerivedCategory.Plus.singleFunctor D p).map (F.map φ) ≫
      (singlePlusToQ' D p (F.obj Y)).hom ≫ DerivedCategory.Plus.Q.map (ψ Y) ≫
      F.rightDerivedFunctorPlusUnit.app (singlePlusObj' C p Y) ≫
      F.rightDerivedFunctorPlus.map (singlePlusToQ' C p Y).inv =
    ((singlePlusToQ' D p (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map (ψ X) ≫
      F.rightDerivedFunctorPlusUnit.app (singlePlusObj' C p X) ≫
      F.rightDerivedFunctorPlus.map (singlePlusToQ' C p X).inv) ≫ _
  rw [reassoc_of% (singlePlusToQ'_hom_nat p (F.map φ)),
    ← DerivedCategory.Plus.Q.map_comp_assoc, hMid, DerivedCategory.Plus.Q.map_comp_assoc,
    reassoc_of% hUnit, ← F.rightDerivedFunctorPlus.map_comp, ← singlePlusToQ'_inv_nat p φ,
    F.rightDerivedFunctorPlus.map_comp]
  simp only [assoc]

private theorem extToSinglePlusHom_add {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {X Y : C} {m : ℕ} (α β : Ext.{u} X Y m) :
    extToSinglePlusHom (α + β) = extToSinglePlusHom α + extToSinglePlusHom β := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ))
    (add_neg_cancel (m : ℤ))
  change sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map (α + β).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y) =
    (sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)) +
    (sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map β.hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y))
  rw [Ext.add_hom, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

private theorem extToSinglePlusHom_mk₀_comp' {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {W X Y : C} {m : ℕ} (g : W ⟶ X) (α : Ext.{u} X Y m) :
    extToSinglePlusHom ((mk₀ g).comp α (zero_add m)) =
      (DerivedCategory.Plus.singleFunctor C (m : ℤ)).map g ≫ extToSinglePlusHom α := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ))
    (add_neg_cancel (m : ℤ))
  change sIso.inv.app W ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map
      ((mk₀ g).comp α (zero_add m)).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y) =
    (DerivedCategory.singleFunctor C (m : ℤ)).map g ≫ sIso.inv.app X ≫
      (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Functor.map_comp, assoc]
  have hnat := sIso.inv.naturality g; dsimp only [Functor.comp_map] at hnat
  rw [← reassoc_of% hnat]

private theorem extToSinglePlusHom_comp_mk₀' {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {X Y Z : C} {m : ℕ} (α : Ext.{u} X Y m) (h : Y ⟶ Z) :
    extToSinglePlusHom (α.comp (mk₀ h) (add_zero m)) =
      extToSinglePlusHom α ≫ (DerivedCategory.Plus.singleFunctor C 0).map h := by
  ext1
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ))
    (add_neg_cancel (m : ℤ))
  change sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map
      (α.comp (mk₀ h) (add_zero m)).hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Z) =
    (sIso.inv.app X ≫ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map α.hom ≫
      cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)) ≫
      (DerivedCategory.singleFunctor C 0).map h
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Functor.map_comp, assoc]
  have hnat := cIso.hom.naturality ((DerivedCategory.singleFunctor C 0).map h)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat; rw [hnat]

/-- Canonical identification `(singleFunctor C p ⋙ homologyFunctor C p) ≅ 𝟭 C` on `D^+(C)`. -/
@[expose] def singlePlusCompHomologyIso (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C p ⋙ DerivedCategory.Plus.homologyFunctor C p ≅ 𝟭 C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C p) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C p

/-- Degree-`2` comparison morphism `H²(R⁺ f_* (N[0])) ⟶ R² f_* N` typed with
`DerivedCategory.Plus.homologyFunctor` explicitly so rewrites remain type-correct at implicit
transparency. -/
@[expose] def singleZeroHyperToHigherTwo {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (DerivedCategory.Plus.homologyFunctor (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
        (2 : ℤ)).obj
        ((f.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
            0).obj N)) ⟶
      (f.smallEtaleHigherDirectImage 2).obj N :=
  ((f.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology 2).app N).hom

private theorem singleZeroHyperToHigherTwo_nat {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {N K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (h : N ⟶ K) :
    (DerivedCategory.Plus.homologyFunctor (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
        (2 : ℤ)).map
        ((f.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
            0).map h)) ≫ singleZeroHyperToHigherTwo f K =
      singleZeroHyperToHigherTwo f N ≫ (f.smallEtaleHigherDirectImage 2).map h :=
  (f.smallEtaleBaseChange.singleZeroCompSheafHyperDirectImageIso AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology 2).hom.naturality h

/-- Abstract degree-`2` derived-functor edge morphism
`F M ⟶ H²(R⁺ F (N[0]))` attached to an extension class `α ∈ Ext²_C(M, N)`. -/
@[expose] def rightDerivedEdgeTwo {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasExt.{u} C]
    (F : C ⥤ D) [F.Additive] {M N : C} (α : Ext.{u} M N 2) :
    F.obj M ⟶ (DerivedCategory.Plus.homologyFunctor D (2 : ℤ)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj N)) :=
  ((singlePlusCompHomologyIso D 2).app (F.obj M)).inv ≫
    (DerivedCategory.Plus.homologyFunctor D (2 : ℤ)).map
      (singlePlusRightDerivedComparison F (2 : ℤ) M ≫
        F.rightDerivedFunctorPlus.map (extToSinglePlusHom α))

private theorem rightDerivedEdgeTwo_add {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasExt.{u} C]
    (F : C ⥤ D) [F.Additive] {M N : C} (α β : Ext.{u} M N 2) :
    rightDerivedEdgeTwo F (α + β) =
      rightDerivedEdgeTwo F α + rightDerivedEdgeTwo F β := by
  dsimp only [rightDerivedEdgeTwo]
  rw [extToSinglePlusHom_add, Functor.map_add, Preadditive.comp_add, Functor.map_add,
    Preadditive.comp_add]

private theorem rightDerivedEdgeTwo_mkZero_comp {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasExt.{u} C]
    (F : C ⥤ D) [F.Additive] {W M N : C} (g : W ⟶ M) (α : Ext.{u} M N 2) :
    rightDerivedEdgeTwo F ((mk₀ g).comp α (zero_add 2)) =
      F.map g ≫ rightDerivedEdgeTwo F α := by
  have hext : extToSinglePlusHom ((mk₀ g).comp α (zero_add 2)) =
      (DerivedCategory.Plus.singleFunctor C (2 : ℤ)).map g ≫ extToSinglePlusHom α :=
    extToSinglePlusHom_mk₀_comp' g α
  dsimp only [rightDerivedEdgeTwo]
  rw [hext, F.rightDerivedFunctorPlus.map_comp,
    ← assoc (singlePlusRightDerivedComparison F (2 : ℤ) W),
    ← singlePlusRightDerivedComparison_nat F (2 : ℤ) g, assoc,
    (DerivedCategory.Plus.homologyFunctor D (2 : ℤ)).map_comp, ← assoc]
  have hnat := (singlePlusCompHomologyIso D 2).inv.naturality (F.map g)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  change ((singlePlusCompHomologyIso D 2).inv.app (F.obj W) ≫ _) ≫ _ = _
  rw [← hnat, assoc]; rfl

private theorem rightDerivedEdgeTwo_comp_mkZero {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasExt.{u} C]
    (F : C ⥤ D) [F.Additive] {M N K : C} (α : Ext.{u} M N 2) (h : N ⟶ K) :
    rightDerivedEdgeTwo F (α.comp (mk₀ h) (add_zero 2)) =
      rightDerivedEdgeTwo F α ≫
        (DerivedCategory.Plus.homologyFunctor D (2 : ℤ)).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map h)) := by
  dsimp only [rightDerivedEdgeTwo]
  rw [extToSinglePlusHom_comp_mk₀', F.rightDerivedFunctorPlus.map_comp,
    ← assoc (singlePlusRightDerivedComparison F (2 : ℤ) M),
    (DerivedCategory.Plus.homologyFunctor D (2 : ℤ)).map_comp, assoc]

/-- Canonical degree-`2` derived-pushforward edge morphism
`f_* M ⟶ R² f_* N` attached to an abelian small-étale extension class `α ∈ Ext²_X(M, N)`. -/
@[expose] def rightDerivedEdgeTwoAb {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : Ext.{u} M N 2) :
    (f.smallEtalePushforward AddCommGrpCat.{u}).obj M ⟶
      (f.smallEtaleHigherDirectImage 2).obj N :=
  rightDerivedEdgeTwo (f.smallEtalePushforward AddCommGrpCat.{u}) α ≫
    singleZeroHyperToHigherTwo f N

/-- `rightDerivedEdgeTwoAb` is additive in the `Ext²` class. -/
theorem rightDerivedEdgeTwoAb_add {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α β : Ext.{u} M N 2) :
    rightDerivedEdgeTwoAb f (α + β) = rightDerivedEdgeTwoAb f α + rightDerivedEdgeTwoAb f β := by
  dsimp only [rightDerivedEdgeTwoAb]
  rw [rightDerivedEdgeTwo_add, Preadditive.add_comp]

/-- `rightDerivedEdgeTwoAb` maps `0` to `0`. -/
@[simp] theorem rightDerivedEdgeTwoAb_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    rightDerivedEdgeTwoAb f (0 : Ext.{u} M N 2) = 0 := by
  have h := rightDerivedEdgeTwoAb_add f (0 : Ext.{u} M N 2) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Left naturality of `rightDerivedEdgeTwoAb` under precomposition with `mk₀ g`. -/
theorem rightDerivedEdgeTwoAb_mkZero_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {W M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (g : W ⟶ M) (α : Ext.{u} M N 2) :
    rightDerivedEdgeTwoAb f ((mk₀ g).comp α (zero_add 2)) =
      (f.smallEtalePushforward AddCommGrpCat.{u}).map g ≫ rightDerivedEdgeTwoAb f α := by
  dsimp only [rightDerivedEdgeTwoAb]
  rw [rightDerivedEdgeTwo_mkZero_comp, assoc]

/-- Right naturality of `rightDerivedEdgeTwoAb` under postcomposition with `mk₀ h`. -/
theorem rightDerivedEdgeTwoAb_comp_mkZero {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {M N K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : Ext.{u} M N 2) (h : N ⟶ K) :
    rightDerivedEdgeTwoAb f (α.comp (mk₀ h) (add_zero 2)) =
      rightDerivedEdgeTwoAb f α ≫ (f.smallEtaleHigherDirectImage 2).map h := by
  dsimp only [rightDerivedEdgeTwoAb]
  rw [rightDerivedEdgeTwo_comp_mkZero, assoc, singleZeroHyperToHigherTwo_nat f h, assoc]

private theorem eq_of_eq_neg_one_pow_mul_two_zsmul {A : Type*} [AddCommGroup A] (q : ℕ) {x y : A}
    (h : x = ((-1 : ℤ) ^ (q * 2)) • y) : x = y := by
  rwa [mul_comm, pow_mul, neg_one_sq, one_pow, one_zsmul] at h

private theorem pullback_diag_abstract {E₁ E₂ H₁ H₂ : Type*} (f₁ : E₁ → H₁) (f₂ : E₂ → H₂)
    (hf₁ : Function.Injective f₁) (pbE : E₂ → E₁) (pbH : H₂ → H₁)
    (hcomm : ∀ ω, f₁ (pbE ω) = pbH (f₂ ω)) (ξ : E₁) (sumE : E₂) (ξH : H₁) (sumH : H₂)
    (hξ : f₁ ξ = ξH) (hsum : f₂ sumE = sumH) (hpb : pbH sumH = ξH) : pbE sumE = ξ :=
  hf₁ ((hcomm sumE).trans ((congrArg pbH hsum).trans (hpb.trans hξ.symm)))

private theorem exists_lift_closedImmersion_of_field' {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ X)
    (hx : xbar default ∈ Set.range i) : ∃ zbar : Spec (.of Ω) ⟶ Z, zbar ≫ i = xbar := by
  obtain ⟨z, hz⟩ := hx
  have hker : i.ker ≤ xbar.ker := Scheme.IdealSheafData.le_def.mpr fun U s hs ↦ by
    by_cases hmem : xbar default ∈ U.1
    · have hi0 : i.stalkMap z (X.presheaf.germ U.1 (i z) (hz ▸ hmem) s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, show i.app U.1 s = 0 by simpa [Scheme.Hom.ker_apply]
          using hs, map_zero]
      have hmem' : X.presheaf.germ U.1 (xbar default) hmem s ∈ IsLocalRing.maximalIdeal _ :=
        (fun (y : X) (hy : y ∈ U.1) (heq : y = xbar default)
            (h : X.presheaf.germ U.1 y hy s ∈ IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h)
          (i z) (hz ▸ hmem) hz (by_contra fun hu ↦
            not_isUnit_zero (hi0 ▸ (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom))
      have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := MulEquiv.isField (Field.toIsField Ω)
        (((Spec (.of Ω)).presheaf.mapIso (eqToIso (eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a
        default ▸ hmem).symm).op ≪≫ Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
      rw [Scheme.Hom.ker_apply]; by_contra hne
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem' (isUnit_of_map_unit (xbar.stalkMap
        default).hom _ (by rw [Scheme.Hom.germ_stalkMap_apply]; exact (isUnit_iff_exists_inv.mpr
        (hF.mul_inv_cancel hne)).map ((Spec (.of Ω)).presheaf.germ _ default hmem).hom))
    · have hU_bot : xbar ⁻¹ᵁ U.1 = ⊥ := eq_bot_iff.mpr fun a ha ↦ hmem (Subsingleton.elim a default
        ▸ ha)
      have hsub : Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := by rw [hU_bot]; infer_instance
      rw [Scheme.Hom.ker_apply]; exact hsub.elim _ _
  exact ⟨IsClosedImmersion.lift i xbar hker, IsClosedImmersion.lift_fac i xbar hker⟩

private theorem epi_closedPushforwardUnitHom' {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (Λ : Type u) [CommRing Λ] : Epi (closedPushforwardUnitHom i Λ) := by
  refine epi_of_epi_forgetModSheaf Λ _ <| (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale'
    Y).jointlyReflectEpimorphisms Ab.{u}).epi_iff _).mpr fun ⟨_, ⟨y⟩⟩ ↦ ?_
  let Ω := SeparableClosure (Y.residueField y)
  let xbar := (Scheme.SpecToEquivOfField Ω Y).2 ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y)
    Ω)⟩
  have h1 : Epi ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i Λ)) := by
    by_cases hmem : xbar default ∈ Set.range i
    · obtain ⟨zbar, hz⟩ := exists_lift_closedImmersion_of_field' i xbar hmem
      rw [← hz]
      have h1' : (etaleStalk Λ (zbar ≫ i)).map (closedPushforwardUnitHom i Λ) =
          (etaleStalk Λ (zbar ≫ i)).map ((adjMod i Λ).unit.app (𝟙_ _)) ≫
            (etaleStalk Λ (zbar ≫ i)).map ((pfMod i Λ).map (εIso (pbMod i Λ)).inv) := by
        rw [← Functor.map_comp]; rfl
      have _ := instIsIsoStalkClosedPushforwardModUnit i Λ (𝟙_ _) zbar
      rw [h1']; exact inferInstance
    · exact ⟨fun _ _ _ ↦ (isZero_closedPushforwardModStalk_of_notMem i Λ (𝟙_ _) xbar hmem).eq_of_src
        _ _⟩
  have _ : Epi ((forget₂ (ModC Λ) Ab.{u}).map ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i
    Λ))) := (AddCommGrpCat.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective _).mp h1)
  have hnat := (forgetModSheafStalkIso Λ xbar).hom.naturality (closedPushforwardUnitHom i Λ)
  dsimp only [Functor.comp_map] at hnat
  have _ : Epi ((pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y Λ).map
    (closedPushforwardUnitHom i Λ)) ≫ (forgetModSheafStalkIso Λ xbar).hom.app _) := hnat.symm ▸
    epi_comp _ _
  have hcomp : Epi (((pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y Λ).map
      (closedPushforwardUnitHom i Λ)) ≫ (forgetModSheafStalkIso Λ xbar).hom.app _) ≫
      (forgetModSheafStalkIso Λ xbar).inv.app _) := epi_comp _ _
  have hEq : (((pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y Λ).map
      (closedPushforwardUnitHom i Λ)) ≫ (forgetModSheafStalkIso Λ xbar).hom.app _) ≫
      (forgetModSheafStalkIso Λ xbar).inv.app _) =
      (pointSmallEtale xbar).sheafFiber.map ((forgetModSheaf Y Λ).map
        (closedPushforwardUnitHom i Λ)) := by
    rw [assoc, (forgetModSheafStalkIso Λ xbar).hom_inv_id_app]; exact comp_id _
  exact hEq ▸ hcomp

private theorem projLineHorizSection_pullback_sum_mu (A : Type u) [CommRing A] (n : ℕ)
    (hn : IsUnit (n : A)) :
    smallEtaleMuCohomologyPullback (projLineHorizSection A) n 2
      (smallEtaleMuCohomologyPullback (projLineSelfProdFst A) n 2
          (projSpaceHyperplaneClassScheme A 2 n hn) +
        smallEtaleMuCohomologyPullback (projLineSelfProdSnd A) n 2
          (projSpaceHyperplaneClassScheme A 2 n hn)) =
      projSpaceHyperplaneClassScheme A 2 n hn := by
  let P := projectiveLine A; let L := projSpaceO1Scheme A 2
  have hnP : IsUnit (n : Γ(P, ⊤)) := isUnit_natCast_of_hom (P ↘ Spec (.of A)) (by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  have hcomp {Y : Scheme.{u}} (f : P ⟶ Y) (g : Y ⟶ P) :
      smallEtaleMuCohomologyPullback f n 2
          (smallEtaleMuCohomologyPullback g n 2 (projSpaceHyperplaneClassScheme A 2 n hn)) =
        etaleFirstChernClass P n hnP
          (Additive.ofMul (LineBundleClass.pullback (f ≫ g) (LineBundleClass.mk L))) :=
    (congrArg (smallEtaleMuCohomologyPullback f n 2)
      (etaleFirstChernClass_pullback g n hnP (Additive.ofMul (LineBundleClass.mk L)))).trans <|
    (etaleFirstChernClass_pullback f n (isUnit_natCast_of_hom g hnP) _).trans <|
      congrArg (fun c ↦ etaleFirstChernClass P n hnP (Additive.ofMul c))
        (LineBundleClass.pullback_comp f g (LineBundleClass.mk L))
  have h1 : smallEtaleMuCohomologyPullback (projLineHorizSection A) n 2
      (smallEtaleMuCohomologyPullback (projLineSelfProdFst A) n 2
        (projSpaceHyperplaneClassScheme A 2 n hn)) = 0 := by
    let x₁ : Γ(L.obj, ⊤) := Proj.toTwistingSheaf (projSpaceGrading A 2) rfl ⊤
      ⟨projectiveLine.coord A 1, projectiveLine.coord_mem A 1⟩
    have htop : ((InvertibleSheaf.pullback (projLineHorizSection A ≫
        projLineSelfProdFst A)).obj L).obj.nonvanishingLocus
        (pullbackGlobalSection _ L.obj x₁) = ⊤ := top_unique <|
      (preimage_nonvanishingLocus_le_pullbackGlobalSection _ L x₁).trans' fun z _ ↦ by
        rw [show L.obj.nonvanishingLocus x₁ = (projectiveLine.polynomialChartι A 1).opensRange by
          rw [projectiveLine.opensRange_polynomialChartι]
          exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
            (fun j : ULift.{u} (Fin 2) ↦ projectiveLine.coord A j.down)
            (fun j ↦ projectiveLine.coord_mem A j.down)
            (by rw [iSup_ulift]; exact projectiveLine.iSup_basicOpen_coord_eq_top A) 1 _]
        change (projLineHorizSection A ≫ projLineSelfProdFst A) z ∈
          Set.range (projectiveLine.polynomialChartι A 1)
        rw [projLineHorizSection_fst, projectiveLine.infinitySection_def, ← assoc]
        exact ⟨((P ↘ Spec (.of A)) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))) z, rfl⟩
    exact (hcomp (projLineHorizSection A) (projLineSelfProdFst A)).trans <|
      (congrArg (fun c ↦ etaleFirstChernClass P n hnP (Additive.ofMul c))
        (LineBundleClass.pullback_mk _ L)).trans
      (etaleFirstChernClass_eq_zero_of_nonvanishing_top _ _ htop n hnP)
  have h2 : smallEtaleMuCohomologyPullback (projLineHorizSection A) n 2
      (smallEtaleMuCohomologyPullback (projLineSelfProdSnd A) n 2
        (projSpaceHyperplaneClassScheme A 2 n hn)) = projSpaceHyperplaneClassScheme A 2 n hn :=
    (hcomp (projLineHorizSection A) (projLineSelfProdSnd A)).trans <|
      congrArg (fun c ↦ etaleFirstChernClass P n hnP (Additive.ofMul c)) <|
        (congrArg (fun k ↦ LineBundleClass.pullback k (LineBundleClass.mk L))
          (projLineHorizSection_snd A)).trans (LineBundleClass.pullback_id _)
  exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (zero_add _))

private theorem projLineInfty_cart_iΔ (A : Type u) [CommRing A] (Ω : Type u) [Field Ω]
    (xbar : Spec (.of Ω) ⟶ projectiveLine A) :
    xbar default ∈ Set.range (infinitySection A) ↔
      (xbar ≫ projLineHorizSection A) default ∈ Set.range (projLineDiag A) :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨infinitySection A z, by
      change (infinitySection A ≫ projLineDiag A) z = _
      rw [infinitySection_comp_diag_eq_horizSection A, Scheme.Hom.comp_apply, hz]; rfl⟩,
    fun ⟨y, hy⟩ ↦ by
      have h1 := congrArg (projLineSelfProdFst A) hy
      have h2 := congrArg (projLineSelfProdSnd A) hy
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, projLineDiag_fst, assoc,
        projLineHorizSection_fst] at h1
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, projLineDiag_snd, assoc,
        projLineHorizSection_snd, comp_id] at h2
      exact ⟨(projectiveLine A ↘ Spec (.of A)) (xbar default), by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]; exact h1.symm.trans h2⟩⟩

private theorem projLineInfty_cart_Δi (A : Type u) [CommRing A] (Ω : Type u) [Field Ω]
    (xbar : Spec (.of Ω) ⟶ projectiveLine A) :
    xbar default ∈ Set.range (infinitySection A) ↔
      (xbar ≫ projLineDiag A) default ∈ Set.range (projLineHorizSection A) :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨infinitySection A z, by
      change (infinitySection A ≫ projLineHorizSection A) z = _
      rw [← infinitySection_comp_diag_eq_horizSection A, Scheme.Hom.comp_apply, hz]; rfl⟩,
    fun ⟨y, hy⟩ ↦ ⟨(projectiveLine A ↘ Spec (.of A)) y, by
      have h1 := congrArg (projLineSelfProdFst A) hy
      rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, projLineHorizSection_fst, assoc,
        projLineDiag_fst, comp_id] at h1⟩⟩

private theorem projLineInfty_cart_p₁ (A : Type u) [CommRing A] (Ω : Type u) [Field Ω]
    (xbar : Spec (.of Ω) ⟶ projLineSelfProd A) :
    xbar default ∈ Set.range (projLineHorizSection A) ↔
      (xbar ≫ projLineSelfProdFst A) default ∈ Set.range (infinitySection A) :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨(projectiveLine A ↘ Spec (.of A)) y, by
      change ((projectiveLine A ↘ Spec (.of A)) ≫ infinitySection A) y = _
      rw [← projLineHorizSection_fst, Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]⟩,
    fun hmem ↦ by
      obtain ⟨zbar, hzbar⟩ :=
        exists_lift_closedImmersion_of_field' (infinitySection A) (xbar ≫ projLineSelfProdFst A)
          hmem
      have h1 (f : Spec (.of Ω) ⟶ projLineSelfProd A) : f ≫ pullback.fst _ _ =
          (f ≫ projLineSelfProdFst A) ≫ (projSpaceSchemeIsoOver A 2).hom ≫
            projSpaceToZ (Spec (.of A)) 2 := by
        change _ = (f ≫ projSpaceBaseChangeMap (projectiveLine A ↘ Spec (.of A)) 2 ≫
          (projSpaceSchemeIsoOver A 2).inv) ≫ _
        rw [assoc, assoc, Iso.inv_hom_id_assoc, projSpaceBaseChangeMap_toZ]
      have hp1_eq : xbar ≫ projLineSelfProdFst A =
          ((xbar ≫ projLineSelfProdSnd A) ≫ projLineHorizSection A) ≫ projLineSelfProdFst A := by
        rw [assoc, projLineHorizSection_fst, assoc, ← assoc (projLineSelfProdSnd A),
          ← projLineSelfProd_fst_comp_over, assoc, ← assoc xbar (projLineSelfProdFst A) _, ← hzbar,
          assoc, ← assoc (infinitySection A), projectiveLine.infinitySection_over, id_comp]
      have hXeq : xbar = (xbar ≫ projLineSelfProdSnd A) ≫ projLineHorizSection A :=
        pullback.hom_ext
          (by rw [h1 xbar, h1 ((xbar ≫ projLineSelfProdSnd A) ≫ projLineHorizSection A), hp1_eq])
          (by rw [assoc, projLineHorizSection_snd, comp_id])
      exact ⟨(xbar ≫ projLineSelfProdSnd A) default, by
        conv_rhs => rw [hXeq]
        exact (Scheme.Hom.comp_apply _ _ default).symm⟩⟩

private def projLineInfty_e_iΔ (A : Type u) [CommRing A] (Λ : Type u) [CommRing Λ] :=
  closedUnitBaseChangeIso (infinitySection A) (projLineDiag A) (infinitySection A)
    (projLineHorizSection A) (infinitySection_comp_diag_eq_horizSection A).symm
    (projLineInfty_cart_iΔ A) Λ

private def projLineInfty_e_Δi (A : Type u) [CommRing A] (Λ : Type u) [CommRing Λ] :=
  closedUnitBaseChangeIso (infinitySection A) (projLineHorizSection A) (infinitySection A)
    (projLineDiag A) (infinitySection_comp_diag_eq_horizSection A)
    (projLineInfty_cart_Δi A) Λ

private theorem projLineInfty_tau_eq (A : Type u) [CommRing A] (Λ : Type u) [CommRing Λ] :
    let s := infinitySection A; let p₂ := projLineSelfProdSnd A
    let Δ := projLineDiag A; let i₁ := projLineHorizSection A
    let Ms := (pfMod s Λ).obj (𝟙_ _); let MΔ := (pfMod Δ Λ).obj (𝟙_ _)
    let Mi := (pfMod i₁ Λ).obj (𝟙_ _)
    let e₁ : Mi ⊗ MΔ ≅ (pfMod i₁ Λ).obj Ms :=
      (closedPushforwardTensorIso i₁ Λ).app MΔ ≪≫ (pfMod i₁ Λ).mapIso (projLineInfty_e_iΔ A Λ)
    let e₂ : Mi ⊗ MΔ ≅ (pfMod Δ Λ).obj Ms :=
      ((BraidedCategory.tensorLeftIsoTensorRight MΔ).symm ≪≫
        closedPushforwardTensorIso Δ Λ).app Mi ≪≫ (pfMod Δ Λ).mapIso (projLineInfty_e_Δi A Λ)
    (sectionPullbackToPushforwardNat Δ p₂ (projLineDiag_snd A) Λ).app Ms ≫ e₂.inv =
      (sectionPullbackToPushforwardNat i₁ p₂ (projLineHorizSection_snd A) Λ).app Ms ≫ e₁.inv := by
  intro s p₂ Δ i₁ Ms MΔ Mi e₁ e₂; let uX := 𝟙_ (EtMod (projLineSelfProd A) Λ)
  have _ : Epi (closedPushforwardUnitHom s Λ) := epi_closedPushforwardUnitHom' s Λ
  have _ : Epi ((pbMod p₂ Λ).map (closedPushforwardUnitHom s Λ)) := inferInstance
  apply (cancel_epi ((pbMod p₂ Λ).map (closedPushforwardUnitHom s Λ))).mp
  have hStep {j₁ j₂ : projectiveLine A ⟶ projLineSelfProd A} [IsClosedImmersion j₁]
      [IsClosedImmersion j₂] (hj₁ : j₁ ≫ p₂ = 𝟙 _)
      (e : (pbMod j₁ Λ).obj ((pfMod j₂ Λ).obj (𝟙_ _)) ≅ Ms)
      (he : (pbMod j₁ Λ).map (closedPushforwardUnitHom j₂ Λ) ≫ e.hom =
        (εIso (pbMod j₁ Λ)).inv ≫ closedPushforwardUnitHom s Λ) :
      (pbMod p₂ Λ).map (closedPushforwardUnitHom s Λ) ≫
          (sectionPullbackToPushforwardNat j₁ p₂ hj₁ Λ).app Ms =
        (εIso (pbMod p₂ Λ)).inv ≫ (λ_ uX).inv ≫
          (closedPushforwardUnitHom j₁ Λ ⊗ₘ closedPushforwardUnitHom j₂ Λ) ≫
          (closedPushforwardTensorIso j₁ Λ).hom.app ((pfMod j₂ Λ).obj (𝟙_ _)) ≫
          (pfMod j₁ Λ).map e.hom := by
    rw [(sectionPullbackToPushforwardNat j₁ p₂ hj₁ Λ).naturality (closedPushforwardUnitHom s Λ),
      sectionPullbackToPushforwardNat_app_unit, assoc]
    congr 1
    have hnat := (closedPushforwardTensorIso j₁ Λ).hom.naturality (closedPushforwardUnitHom j₂ Λ)
    dsimp only [curriedTensor_obj_map, Functor.comp_map] at hnat
    rw [tensorHom_def, assoc, ← assoc ((pfMod j₁ Λ).obj (𝟙_ _) ◁ _), hnat, assoc,
      ← (pfMod j₁ Λ).map_comp, he, (pfMod j₁ Λ).map_comp, ← assoc, ← assoc, assoc (λ_ _).inv,
      show (λ_ uX).inv ≫ (closedPushforwardUnitHom j₁ Λ ▷ 𝟙_ _) ≫
          (closedPushforwardTensorIso j₁ Λ).hom.app (𝟙_ _) = (adjMod j₁ Λ).unit.app (𝟙_ _) from
        closedPushforwardUnitHom_whiskerRight_comp_tensorIso ..,
      ← assoc, ← (adjMod j₁ Λ).homEquiv_unit]; rfl
  have h1 : (pbMod p₂ Λ).map (closedPushforwardUnitHom s Λ) ≫
      (sectionPullbackToPushforwardNat i₁ p₂ (projLineHorizSection_snd A) Λ).app Ms =
      (εIso (pbMod p₂ Λ)).inv ≫ (λ_ uX).inv ≫
        (closedPushforwardUnitHom i₁ Λ ⊗ₘ closedPushforwardUnitHom Δ Λ) ≫ e₁.hom :=
    hStep (projLineHorizSection_snd A) (projLineInfty_e_iΔ A Λ) (closedUnitBaseChangeIso_unit ..)
  have h2 : (pbMod p₂ Λ).map (closedPushforwardUnitHom s Λ) ≫
      (sectionPullbackToPushforwardNat Δ p₂ (projLineDiag_snd A) Λ).app Ms =
      (εIso (pbMod p₂ Λ)).inv ≫ (λ_ uX).inv ≫
        (closedPushforwardUnitHom i₁ Λ ⊗ₘ closedPushforwardUnitHom Δ Λ) ≫ e₂.hom := by
    rw [hStep (projLineDiag_snd A) (projLineInfty_e_Δi A Λ) (closedUnitBaseChangeIso_unit ..)]
    congr 1
    change (λ_ uX).inv ≫ (closedPushforwardUnitHom Δ Λ ⊗ₘ closedPushforwardUnitHom i₁ Λ) ≫
        (closedPushforwardTensorIso Δ Λ).hom.app Mi ≫
        (pfMod Δ Λ).map (projLineInfty_e_Δi A Λ).hom =
      (λ_ uX).inv ≫ (closedPushforwardUnitHom i₁ Λ ⊗ₘ closedPushforwardUnitHom Δ Λ) ≫
        ((β_ MΔ Mi).inv ≫ (closedPushforwardTensorIso Δ Λ).hom.app Mi) ≫
        (pfMod Δ Λ).map (projLineInfty_e_Δi A Λ).hom
    rw [assoc (β_ MΔ Mi).inv, ← assoc (closedPushforwardUnitHom i₁ Λ ⊗ₘ _),
      braiding_inv_naturality, assoc (β_ uX uX).inv,
      ← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_tensorUnit_left_assoc,
      ← assoc (λ_ uX).inv, Iso.inv_hom_id_assoc, ← unitors_inv_equal, assoc]
  rw [← assoc, h2, ← assoc ((pbMod p₂ Λ).map _), h1, assoc, assoc, assoc, assoc, assoc, assoc,
    Iso.hom_inv_id, Iso.hom_inv_id]

private theorem exists_projLineInfty_interchange_of_lift (A : Type u) [CommRing A] (Λ : Type u)
    [CommRing Λ]
    (ξ : Ext.{u} (𝟙_ (EtMod (projectiveLine A) Λ)) (𝟙_ (EtMod (projectiveLine A) Λ)) 2)
    (δΔ : Ext.{u} ((pfMod (projLineDiag A) Λ).obj (𝟙_ _)) (𝟙_ (EtMod (projLineSelfProd A) Λ)) 2)
    (hξ : modUnitExtPullback (projLineHorizSection A) Λ 2
      ((mk₀ (closedPushforwardUnitHom (projLineDiag A) Λ)).comp δΔ (zero_add 2)) = ξ) :
    let P := projectiveLine A; let X := projLineSelfProd A
    let s := infinitySection A; let p₂ := projLineSelfProdSnd A
    let Δ := projLineDiag A; let i₁ := projLineHorizSection A
    let Ms := (pfMod s Λ).obj (𝟙_ _); let Mi := (pfMod i₁ Λ).obj (𝟙_ _)
    let τΔ := sectionPullbackToPushforwardNat Δ p₂ (projLineDiag_snd A) Λ
    let τi := sectionPullbackToPushforwardNat i₁ p₂ (projLineHorizSection_snd A) Λ
    ∃ ηInf : Ext.{u} Ms (𝟙_ (EtMod P Λ)) 2,
      ((mk₀ (closedPushforwardUnitHom s Λ)).comp ηInf (zero_add 2) = ξ) ∧
      ∀ (q : ℕ) (α : Ext.{u} Ms (𝟙_ (EtMod P Λ)) q),
        ∃ α' : Ext.{u} Mi (𝟙_ (EtMod X Λ)) q,
          (mk₀ (τΔ.app Ms)).comp ((mapExactFunctor (pfMod Δ Λ) α).comp δΔ rfl) (zero_add (q + 2)) =
            (mk₀ (τi.app Ms)).comp ((mapExactFunctor (pfMod i₁ Λ) ηInf).comp α' (add_comm 2 q))
              (zero_add (q + 2)) := by
  intro P X s p₂ Δ i₁ Ms Mi τΔ τi
  let p₁ := projLineSelfProdFst A; let MΔ := (pfMod Δ Λ).obj (𝟙_ _)
  let e_p₁ := closedUnitBaseChangeIso i₁ s (P ↘ Spec (.of A)) p₁ (projLineHorizSection_fst A)
    (projLineInfty_cart_p₁ A) Λ
  let e_Δp₁ : pbMod p₁ Λ ⋙ pbMod Δ Λ ≅ 𝟭 (EtMod P Λ) :=
    (((adjMod p₁ Λ).comp (adjMod Δ Λ)).ofNatIsoRight
      (sectionPushforwardCompIso Δ p₁ (projLineDiag_fst A) Λ)).leftAdjointUniq Adjunction.id
  have h_eΔp₁_unit := sectionPullbackCompIso_unit Δ p₁ (projLineDiag_fst A) Λ
  have h_eΔp₁_Ms : (pbMod Δ Λ).map e_p₁.hom ≫ (projLineInfty_e_Δi A Λ).hom = e_Δp₁.hom.app Ms := by
    have _ : Epi (closedPushforwardUnitHom s Λ) := epi_closedPushforwardUnitHom' s Λ
    have _ : Epi ((pbMod Δ Λ).map ((pbMod p₁ Λ).map (closedPushforwardUnitHom s Λ))) :=
      inferInstance
    apply (cancel_epi ((pbMod Δ Λ).map ((pbMod p₁ Λ).map (closedPushforwardUnitHom s Λ)))).mp
    rw [← (pbMod Δ Λ).map_comp_assoc, closedUnitBaseChangeIso_unit, (pbMod Δ Λ).map_comp, assoc,
      show (pbMod Δ Λ).map (closedPushforwardUnitHom i₁ Λ) ≫ (projLineInfty_e_Δi A Λ).hom =
          (εIso (pbMod Δ Λ)).inv ≫ closedPushforwardUnitHom s Λ from
        closedUnitBaseChangeIso_unit .., ← assoc, h_eΔp₁_unit]
    exact (e_Δp₁.hom.naturality (closedPushforwardUnitHom s Λ)).symm
  have hFlat_U : IsStalkFlat Λ (𝟙_ (EtMod X Λ)) := isStalkFlat_tensorUnit Λ
  have hFlat_Mi := isStalkFlat_closedPushforwardMod i₁ Λ (isStalkFlat_tensorUnit Λ)
  have hFlat_MΔ := isStalkFlat_closedPushforwardMod Δ Λ (isStalkFlat_tensorUnit Λ)
  have _ := preservesFiniteLimits_tensorLeft_of_isStalkFlat Λ hFlat_Mi
  have _ := preservesFiniteColimits_tensorLeft_of_isStalkFlat Λ hFlat_Mi
  have _ := preservesFiniteLimits_tensorLeft_of_isStalkFlat Λ hFlat_U
  have _ := preservesFiniteColimits_tensorLeft_of_isStalkFlat Λ hFlat_U
  have _ := preservesFiniteLimits_tensorRight_of_isStalkFlat Λ hFlat_MΔ
  have _ := preservesFiniteColimits_tensorRight_of_isStalkFlat Λ hFlat_MΔ
  have _ := preservesFiniteLimits_tensorRight_of_isStalkFlat Λ hFlat_U
  have _ := preservesFiniteColimits_tensorRight_of_isStalkFlat Λ hFlat_U
  have _ : IsFinite i₁ := inferInstance; have _ : IsFinite Δ := inferInstance
  exact exists_diag_interchange_abstract (pbMod i₁ Λ) (pbMod Δ Λ) (pbMod p₁ Λ) (pfMod i₁ Λ)
    (pfMod Δ Λ) (closedPushforwardTensorIso i₁ Λ)
    ((BraidedCategory.tensorLeftIsoTensorRight MΔ).symm ≪≫ closedPushforwardTensorIso Δ Λ)
    (projLineInfty_e_iΔ A Λ) (projLineInfty_e_Δi A Λ) e_p₁ e_Δp₁ (εIso (pbMod i₁ Λ))
    (εIso (pbMod Δ Λ)) (εIso (pbMod p₁ Λ)) (closedPushforwardUnitHom s Λ)
    (closedPushforwardUnitHom Δ Λ) (closedUnitBaseChangeIso_unit ..) h_eΔp₁_Ms h_eΔp₁_unit
    (closedPushforwardTensorIso_unit i₁ Λ) (closedPushforwardTensorRightIso_unit Δ Λ)
    (τΔ.app Ms) (τi.app Ms) (projLineInfty_tau_eq A Λ) δΔ ξ hξ
    (fun q α' ↦ eq_of_eq_neg_one_pow_mul_two_zsmul q
      (ext_tensor_interchange Λ rfl (add_comm 2 q) hFlat_Mi hFlat_MΔ α' δΔ))

attribute [-instance] ULift.ring in
/-- **Diagonal Lift and `Ext` Tensor Interchange** on `ℙ¹_A ×_A ℙ¹_A`: over any strictly Henselian
local ring `A` with `n ∈ Aˣ`, there exist `δ_Δ ∈ Ext²_X(Δ_* Λ, Λ)` lifting `p₁^* ξ + p₂^* ξ` and
`η_∞ ∈ Ext²_{ℙ¹_A}(∞_* Λ, Λ)` lifting `ξ` such that every `α ∈ Ext^q_{ℙ¹_A}(∞_* Λ, Λ)` satisfies
the `p₂`-pullback interchange identity `δ_Δ ∘ (Δ_* α) ∘ τ_Δ = α' ∘ ((i₁)_* η_∞) ∘ τ_{i₁}`. -/
theorem exists_projLineInfty_diag_interchange (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    let Λ := ZModLift.{u} n; let P := projectiveLine A; let X := projLineSelfProd A
    let s := infinitySection A; let p₁ := projLineSelfProdFst A; let p₂ := projLineSelfProdSnd A
    let Δ := projLineDiag A; let i₁ := projLineHorizSection A
    let Ms := (s.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _)
    let MΔ := (Δ.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _)
    let Mi := (i₁.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _)
    let τΔ := sectionPullbackToPushforwardNat Δ p₂ (projLineDiag_snd A) Λ
    let τi := sectionPullbackToPushforwardNat i₁ p₂ (projLineHorizSection_snd A) Λ
    ∃ ξ : Ext.{u} (𝟙_ (Sheaf (smallEtaleTopology P) (ModuleCat.{u} Λ)))
      (𝟙_ (Sheaf (smallEtaleTopology P) (ModuleCat.{u} Λ))) 2,
    ∃ δΔ : Ext.{u} MΔ (𝟙_ (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) 2,
    ∃ ηInf : Ext.{u} Ms (𝟙_ (Sheaf (smallEtaleTopology P) (ModuleCat.{u} Λ))) 2,
      (modUnitToMuH (P ↘ Spec (.of A)) n hn 2 ξ = projSpaceHyperplaneClassScheme A 2 n hn) ∧
      ((mk₀ (closedPushforwardUnitHom Δ Λ)).comp δΔ (zero_add 2) =
        modUnitExtPullback p₁ Λ 2 ξ + modUnitExtPullback p₂ Λ 2 ξ) ∧
      ((mk₀ (closedPushforwardUnitHom s Λ)).comp ηInf (zero_add 2) = ξ) ∧
      ∀ (q : ℕ) (α : Ext.{u} Ms (𝟙_ (Sheaf (smallEtaleTopology P) (ModuleCat.{u} Λ))) q),
        ∃ α' : Ext.{u} Mi (𝟙_ (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) q,
          (mk₀ (τΔ.app Ms)).comp ((mapExactFunctor (Δ.smallEtalePushforward (ModuleCat.{u} Λ))
              α).comp δΔ rfl) (zero_add (q + 2)) =
            (mk₀ (τi.app Ms)).comp ((mapExactFunctor (i₁.smallEtalePushforward (ModuleCat.{u} Λ))
              ηInf).comp α' (add_comm 2 q)) (zero_add (q + 2)) := by
  intro Λ P X s p₁ p₂ Δ i₁ Ms MΔ Mi τΔ τi
  let π := P ↘ Spec (.of A); let πX := p₂ ≫ π; let ξAb := projSpaceHyperplaneClassScheme A 2 n hn
  let sumAb := smallEtaleMuCohomologyPullback p₁ n 2 ξAb + smallEtaleMuCohomologyPullback p₂ n 2 ξAb
  obtain ⟨ξ, hξ_mu⟩ := (bijective_modUnitToMuH π n hn 2).2 ξAb
  let sumMod := modUnitExtPullback p₁ Λ 2 ξ + modUnitExtPullback p₂ Λ 2 ξ
  have hsum : modUnitToMuH πX n hn 2 sumMod = sumAb := by
    dsimp only [sumMod, sumAb]
    rw [map_add, modUnitToMuH_pullback p₁ π (projLineSelfProd_fst_comp_over A) n hn 2 ξ,
      modUnitToMuH_pullback p₂ π rfl n hn 2 ξ, hξ_mu]
  obtain ⟨δΔ, hδΔ⟩ := exists_closed_ext_lift_of_open_vanish πX (projLineDiagOpenCompl A).ι Δ
    (by rw [Opens.range_ι]; rfl) n hn 2 sumMod sumAb hsum
    (projLineDiagOpenCompl_pullback_sum_hyperplaneClass_eq_zero A n hn)
  obtain ⟨ηInf, hηInf, hint⟩ := exists_projLineInfty_interchange_of_lift A Λ ξ δΔ <|
    (congrArg (modUnitExtPullback i₁ Λ 2) hδΔ).trans <|
    pullback_diag_abstract (modUnitToMuH π n hn 2) (modUnitToMuH πX n hn 2)
      (bijective_modUnitToMuH π n hn 2).1 (modUnitExtPullback i₁ Λ 2)
      (smallEtaleMuCohomologyPullback i₁ n 2)
      (modUnitToMuH_pullback i₁ πX (by rw [projLineHorizSection_snd_assoc]) n hn 2)
      ξ sumMod ξAb sumAb hξ_mu hsum (projLineHorizSection_pullback_sum_mu A n hn)
  exact ⟨ξ, δΔ, ηInf, hξ_mu, hδΔ, hηInf, hint⟩


end

end PaperLib
