/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleProjSpace
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative

import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Closed-Immersion Module Pushforward and Stalkwise-Flat `Ext` Interchange

Small-étale sheaf-of-modules foundations for relative purity along closed sections
(Milne, *Étale Cohomology*, Ch. VI §5.1; SGA 4 Exposé XVI §3.7):

1. Faithfulness/reflection of `forgetModSheaf`, commutation with small-étale pullback,
   exactness and stalk formulas for finite and closed-immersion pushforward `i_*` in
   `Sh(Y_ét, Mod_Λ)`, and stalkwise flatness of `i_* G`.
2. Canonical identification of the relative free module sheaf `relativeFreeModuleYonedaSheaf j`
   with `i_* Λ_Z` for complementary open `j : U ↪ Y` and closed `i : Z ↪ Y`.
3. Stalkwise-flat `Ext` tensor-interchange formula (in standard right-to-left composition):
   `(Y₁ ◁ β) ∘ (α ▷ X₂) = (-1)^{p q} • ((α ▷ Y₂) ∘ (X₁ ◁ β))`, i.e., in Mathlib's diagrammatic
   `Ext.comp`, `(α ▷ X₂).comp (Y₁ ◁ β) = (-1)^{p q} • ((X₁ ◁ β).comp (α ▷ Y₂))`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 3, LNM 305, Springer, 1973,
  Exposé XVI §3.7.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. VI §5.1.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open Category (assoc id_comp comp_id)
open scoped TensorProduct PaperLib Polynomial

universe u w

namespace PaperLib

/-! ### Section 1: Closed-Immersion Module Pushforward and Relative Free Module Sheaves -/

section ClosedModPushforward

private abbrev EtMod (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :=
  Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)

/-- Small étale pushforward on sheaves of `Λ`-modules is additive. -/
scoped instance instAdditiveSmallEtalePushforwardMod {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] : (f.smallEtalePushforward (ModuleCat.{u} Λ)).Additive :=
  (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).right_adjoint_additive

/-- Compatibility of geometric stalks with `forgetModSheaf`. -/
@[expose] def forgetModSheafStalkIso {X : Scheme.{u}} (Λ : Type u) [CommRing Λ] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    forgetModSheaf X Λ ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      etaleStalk Λ s ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} :=
  (Scheme.pointSmallEtale s).sheafFiberCompIso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})

/-- `forgetModSheaf X Λ` reflects isomorphisms. -/
theorem isIso_of_isIso_forgetModSheaf {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G)
    (h : IsIso ((forgetModSheaf X Λ).map φ)) : IsIso φ := by
  refine isIso_of_forall_isIso_etaleStalk φ fun Ω _ _ s ↦ ?_
  let e := forgetModSheafStalkIso Λ s
  have hnat : ((Scheme.pointSmallEtale s).sheafFiber.map ((forgetModSheaf X Λ).map φ)) ≫
      e.hom.app G = e.hom.app F ≫ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        ((etaleStalk Λ s).map φ) := e.hom.naturality φ
  have : IsIso (e.hom.app F ≫ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      ((etaleStalk Λ s).map φ)) := hnat ▸ IsIso.comp_isIso
  have : IsIso ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map ((etaleStalk Λ s).map φ)) :=
    IsIso.of_isIso_comp_left (e.hom.app F) _
  exact isIso_of_reflects_iso ((etaleStalk Λ s).map φ) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})

/-- `forgetModSheaf X Λ` reflects epimorphisms. -/
theorem epi_of_epi_forgetModSheaf {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G)
    (h : Epi ((forgetModSheaf X Λ).map φ)) : Epi φ :=
  ⟨fun {H} g₁ g₂ hg ↦ by
    have hfg : (forgetModSheaf X Λ).map g₁ = (forgetModSheaf X Λ).map g₂ :=
      (cancel_epi ((forgetModSheaf X Λ).map φ)).mp (by
        rw [← (forgetModSheaf X Λ).map_comp, hg, (forgetModSheaf X Λ).map_comp])
    exact Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      ConcreteCategory.congr_hom (congrArg
        (fun τ : (forgetModSheaf X Λ).obj G ⟶ (forgetModSheaf X Λ).obj H ↦ τ.hom.app U) hfg) x⟩

/-- Natural morphism `forgetModSheaf Y Λ ⋙ f^*_{Ab} ⟶ f^*_{Mod} ⋙ forgetModSheaf X Λ`. -/
@[expose] def smallEtalePullbackForgetNat {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] :
    forgetModSheaf Y Λ ⋙ f.smallEtalePullback AddCommGrpCat.{u} ⟶
      f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf X Λ where
  app F := ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).symm
    ((forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
      (forgetModSheafPushforwardIso f Λ).hom.app _)
  naturality {F G} g := by
    let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
    let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
    let ePF := forgetModSheafPushforwardIso f Λ
    apply (adjAb.homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj G))).injective
    change adjAb.homEquiv _ _ ((f.smallEtalePullback AddCommGrpCat.{u}).map
        ((forgetModSheaf Y Λ).map g) ≫ (adjAb.homEquiv _ _).symm
          ((forgetModSheaf Y Λ).map (adjMod.unit.app G) ≫ ePF.hom.app _)) =
      adjAb.homEquiv _ _ ((adjAb.homEquiv _ _).symm
        ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫ ePF.hom.app _) ≫
        (forgetModSheaf X Λ).map ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g))
    have hn := ePF.hom.naturality ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g)
    have hnu := adjMod.unit.naturality g; dsimp only [Functor.comp_map, Functor.id_map] at hn hnu
    rw [← adjAb.homEquiv_naturality_left_symm, ← adjAb.homEquiv_naturality_right_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, assoc, ← hn, ← assoc, ← assoc,
      ← (forgetModSheaf Y Λ).map_comp, ← (forgetModSheaf Y Λ).map_comp, hnu]

/-- `smallEtalePullbackForgetNat f Λ` is a natural isomorphism (verified via geometric stalks). -/
instance isIso_smallEtalePullbackForgetNat {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] : IsIso (smallEtalePullbackForgetNat f Λ) := by
  have (F : EtMod Y Λ) : IsIso ((smallEtalePullbackForgetNat f Λ).app F) := by
    refine isIso_of_stalks_isIso _ fun Ω _ _ s ↦ ?_
    let ΦX := Scheme.pointSmallEtale s; let ΦY := Scheme.pointSmallEtale (s ≫ f)
    let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
    let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
    let adjX := ΦX.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
    let adjY := ΦY.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
    let eMod := smallEtalePullbackStalkIsoMod f Λ s
    let eFX := forgetModSheafStalkIso Λ s; let eFY := forgetModSheafStalkIso Λ (s ≫ f)
    let Uf := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
    let eC := smallEtaleBaseChangeFiberIso f s
    let A := ΦX.sheafFiber.obj ((f.smallEtalePullback AddCommGrpCat.{u}).obj
      ((forgetModSheaf Y Λ).obj F))
    let B := ΦX.sheafFiber.obj ((forgetModSheaf X Λ).obj
      ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))
    let α : A ⟶ B := ΦX.sheafFiber.map ((smallEtalePullbackForgetNat f Λ).app F)
    let eB : ΦY.sheafFiber.obj ((forgetModSheaf Y Λ).obj F) ≅ B :=
      eFY.app F ≪≫ Uf.mapIso (eMod.symm.app F) ≪≫ (eFX.app _).symm
    let skyIso (M : AddCommGrpCat.{u}) :
        (f.smallEtalePushforward AddCommGrpCat.{u}).obj (ΦX.skyscraperSheaf M) ≅
          ΦY.skyscraperSheaf M :=
      (fullyFaithfulSheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).preimageIso
        (Functor.isoWhiskerRight (NatIso.op eC.symm) (Limits.piConst.obj M))
    have hpre (M : AddCommGrpCat.{u}) : Function.Bijective (fun g : B ⟶ M ↦ α ≫ g) := by
      let eqv : (B ⟶ M) ≃ (A ⟶ M) :=
        ((Iso.homCongr eB (Iso.refl M)).symm.trans (adjY.homEquiv _ M)).trans <|
          (Iso.homCongr (Iso.refl _) (skyIso M).symm).trans <|
            (adjAb.homEquiv _ _).symm.trans (adjX.homEquiv _ M).symm
      have heqv (g : B ⟶ M) : eqv g = α ≫ g := by
        apply (adjX.homEquiv _ M).injective; apply (adjAb.homEquiv _ _).injective
        apply (Iso.homCongr (Iso.refl _) (skyIso M)).injective
        refine (by simp [eqv] : (Iso.homCongr (Iso.refl _) (skyIso M)) ((adjAb.homEquiv _ _)
            ((adjX.homEquiv _ M) (eqv g))) = adjY.homEquiv _ M (eB.hom ≫ g)).trans ?_
        have hR : (Iso.homCongr (Iso.refl _) (skyIso M)) ((adjAb.homEquiv _ _)
            ((adjX.homEquiv _ M) (α ≫ g))) =
            ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫
              (forgetModSheafPushforwardIso f Λ).hom.app _ ≫
              (f.smallEtalePushforward AddCommGrpCat.{u}).map (adjX.homEquiv _ M g)) ≫
              (skyIso M).hom := by
          change ((adjAb.homEquiv _ _) ((adjX.homEquiv _ M) (α ≫ g))) ≫ (skyIso M).hom = _
          congr 1; rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
          dsimp only [smallEtalePullbackForgetNat, adjAb, adjMod, Functor.comp_obj]
          rw [Equiv.apply_symm_apply, assoc]
        rw [hR]; apply Sheaf.hom_ext
        refine NatTrans.ext (funext fun ⟨U⟩ ↦
          Limits.Pi.hom_ext (f := fun _ : ΦY.fiber.obj U ↦ M) _ _ fun u ↦ ?_)
        have hLπ : (adjY.homEquiv _ M (eB.hom ≫ g)).hom.app (op U) ≫
            Limits.Pi.π (fun _ : ΦY.fiber.obj U ↦ M) u =
            ΦY.toPresheafFiber U u ((forgetModSheaf Y Λ).obj F).obj ≫ eB.hom ≫ g :=
          (congrArg (fun η : ((forgetModSheaf Y Λ).obj F).obj ⟶ _ ↦
              η.app (op U) ≫ Limits.Pi.π (fun _ : ΦY.fiber.obj U ↦ M) u)
            (ΦY.skyscraperSheafAdjunction_homEquiv_apply_hom (eB.hom ≫ g))).trans
            (ΦY.skyscraperPresheafHomEquiv_app_π (eB.hom ≫ g) U u)
        have hXπ : (adjX.homEquiv _ M g).hom.app (op (f.smallEtaleBaseChange.obj U)) ≫
            Limits.Pi.π (fun _ : ΦX.fiber.obj (f.smallEtaleBaseChange.obj U) ↦ M)
              (eC.inv.app U u) =
            ΦX.toPresheafFiber (f.smallEtaleBaseChange.obj U) (eC.inv.app U u)
              ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F)).obj ≫
              g :=
          (congrArg (fun η : ((forgetModSheaf X Λ).obj
              ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F)).obj ⟶ _ ↦
              η.app (op (f.smallEtaleBaseChange.obj U)) ≫
                Limits.Pi.π (fun _ : ΦX.fiber.obj (f.smallEtaleBaseChange.obj U) ↦ M)
                  (eC.inv.app U u))
            (ΦX.skyscraperSheafAdjunction_homEquiv_apply_hom g)).trans
            (ΦX.skyscraperPresheafHomEquiv_app_π g (f.smallEtaleBaseChange.obj U) (eC.inv.app U u))
        have hpi : ((Limits.piConst.obj M).map (eC.inv.app U).op) ≫
            Limits.Pi.π (fun _ : ΦY.fiber.obj U ↦ M) u =
            Limits.Pi.π (fun _ : ΦX.fiber.obj (f.smallEtaleBaseChange.obj U) ↦ M)
              (eC.inv.app U u) := by
          rw [Limits.piConst_obj_map, Limits.Pi.map'_comp_π, comp_id]; rfl
        have hRπ : (((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫
              (forgetModSheafPushforwardIso f Λ).hom.app _ ≫
              (f.smallEtalePushforward AddCommGrpCat.{u}).map (adjX.homEquiv _ M g)) ≫
              (skyIso M).hom).hom.app (op U) ≫ Limits.Pi.π (fun _ : ΦY.fiber.obj U ↦ M) u =
            ((forgetModSheaf Y Λ).map (adjMod.unit.app F)).hom.app (op U) ≫
            ΦX.toPresheafFiber (f.smallEtaleBaseChange.obj U) (eC.inv.app U u)
              ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F)).obj ≫
            g :=
          (assoc ..).trans <| congrArg (((forgetModSheaf Y Λ).map (adjMod.unit.app F)).hom.app
            (op U) ≫ ·) <| (assoc ..).trans <| (congrArg
              (((adjX.homEquiv _ M g).hom.app (op (f.smallEtaleBaseChange.obj U))) ≫ ·) hpi).trans
            hXπ
        refine hLπ.trans (Eq.trans ?_ hRπ.symm)
        have hunit_symm : ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv F _).symm
            ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) = 𝟙 _ :=
          ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv F _).injective (by
            rw [Equiv.apply_symm_apply, Adjunction.homEquiv_id])
        have hRm0 := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map
          f Λ s ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) U u
        dsimp only [Functor.id_obj] at hRm0
        rw [hunit_symm, CategoryTheory.Functor.map_id] at hRm0
        have hRm : Uf.map ((Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u F.obj ≫
              eMod.inv.app F) =
            Uf.map ((adjMod.unit.app F).hom.app (op U) ≫
              (Scheme.pointSmallEtale s).toPresheafFiber (f.smallEtaleBaseChange.obj U)
                (eC.inv.app U u) ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F).obj) :=
          congrArg Uf.map ((congrArg ((Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u F.obj
            ≫ ·) (comp_id (eMod.inv.app F))).symm.trans hRm0)
        have hto (Z : Scheme.{u}) (t : Spec (.of Ω) ⟶ Z) (H : EtMod Z Λ) (V : Z.Etale)
            (v : (Scheme.pointSmallEtale t).fiber.obj V) :
            (Scheme.pointSmallEtale t).toPresheafFiber V v ((forgetModSheaf Z Λ).obj H).obj ≫
              (forgetModSheafStalkIso Λ t).hom.app H =
            Uf.map ((Scheme.pointSmallEtale t).toPresheafFiber V v H.obj) := by
          change (Scheme.pointSmallEtale t).toPresheafFiber V v (H.obj ⋙ Uf) ≫
            ((Scheme.pointSmallEtale t).presheafFiberCompIso Uf).hom.app H.obj ≫ 𝟙 _ = _
          rw [comp_id]
          exact (Scheme.pointSmallEtale t).toPresheafFiber_presheafFiberCompIso_hom_app Uf V v H.obj
        suffices hbase : ΦY.toPresheafFiber U u ((forgetModSheaf Y Λ).obj F).obj ≫ eB.hom =
            ((forgetModSheaf Y Λ).map (adjMod.unit.app F)).hom.app (op U) ≫
            ΦX.toPresheafFiber (f.smallEtaleBaseChange.obj U) (eC.inv.app U u)
              ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F)).obj from
          (assoc ..).symm.trans ((congrArg (· ≫ g) hbase).trans (assoc ..))
        apply (cancel_mono (eFX.hom.app _)).mp
        have h1 : eB.hom ≫ eFX.hom.app _ = eFY.hom.app F ≫ Uf.map (eMod.inv.app F) := by
          dsimp only [eB, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [assoc, assoc, show (eFX.app _).inv ≫ eFX.hom.app _ = 𝟙 _ from eFX.inv_hom_id_app _]
          exact congrArg (eFY.hom.app F ≫ ·) (comp_id (Uf.map (eMod.inv.app F)))
        refine (assoc ..).trans <| (congrArg (ΦY.toPresheafFiber U u ((forgetModSheaf Y Λ).obj
            F).obj ≫ ·) h1).trans <| (assoc ..).symm.trans <|
          (congrArg (· ≫ Uf.map (eMod.inv.app F)) (hto Y (s ≫ f) F U u)).trans <|
          (CategoryTheory.Functor.map_comp Uf ((Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber
            U u F.obj) (eMod.inv.app F)).symm.trans <| hRm.trans <|
          (CategoryTheory.Functor.map_comp Uf ((adjMod.unit.app F).hom.app (op U))
            ((Scheme.pointSmallEtale s).toPresheafFiber (f.smallEtaleBaseChange.obj U)
              (eC.inv.app U u) _)).trans <|
          (congrArg (Uf.map ((adjMod.unit.app F).hom.app (op U)) ≫ ·)
            (hto X s _ _ _).symm).trans (assoc ..).symm
      rw [show (fun g ↦ α ≫ g) = eqv from funext fun g ↦ (heqv g).symm]; exact eqv.bijective
    obtain ⟨r, hr⟩ := (hpre A).2 (𝟙 A); dsimp only at hr
    exact ⟨r, hr, (hpre B).1 (by change α ≫ r ≫ α = α ≫ 𝟙 B; rw [← assoc, hr, id_comp, comp_id])⟩
  exact NatIso.isIso_of_isIso_app _

/-- Natural isomorphism `forgetModSheaf Y Λ ⋙ f^*_{Ab} ≅ f^*_{Mod} ⋙ forgetModSheaf X Λ`. -/
@[expose] def smallEtalePullbackForgetIso {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] :
    forgetModSheaf Y Λ ⋙ f.smallEtalePullback AddCommGrpCat.{u} ≅
      f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf X Λ :=
  asIso (smallEtalePullbackForgetNat f Λ)

/-- Compatibility of `smallEtalePullbackForgetNat` with the counit `f^* f_* ⟶ 𝟙`. -/
theorem smallEtalePullbackForgetNat_comp_counit {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] (G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (smallEtalePullbackForgetNat f Λ).app ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) ≫
        (forgetModSheaf X Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).counit.app G) =
      (f.smallEtalePullback AddCommGrpCat.{u}).map ((forgetModSheafPushforwardIso f Λ).hom.app G) ≫
        (f.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app ((forgetModSheaf X Λ).obj G) := by
  let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let ePF := forgetModSheafPushforwardIso f Λ
  apply (adjAb.homEquiv ((forgetModSheaf Y Λ).obj
    ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) ((forgetModSheaf X Λ).obj G)).injective
  have hL : adjAb.homEquiv _ _ ((smallEtalePullbackForgetNat f Λ).app
      ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) ≫
      (forgetModSheaf X Λ).map (adjMod.counit.app G)) =
      (forgetModSheaf Y Λ).map (adjMod.unit.app ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj G))
        ≫ ePF.hom.app _ ≫ (f.smallEtalePushforward AddCommGrpCat.{u}).map
          ((forgetModSheaf X Λ).map (adjMod.counit.app G)) := by
    rw [Adjunction.homEquiv_naturality_right]
    dsimp only [smallEtalePullbackForgetNat, adjAb, adjMod, ePF, Functor.comp_obj, Functor.id_obj]
    rw [Equiv.apply_symm_apply, assoc]
  have hR : adjAb.homEquiv _ _ ((f.smallEtalePullback AddCommGrpCat.{u}).map (ePF.hom.app G) ≫
      adjAb.counit.app ((forgetModSheaf X Λ).obj G)) = ePF.hom.app G := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    dsimp only [adjAb, Functor.comp_obj, Functor.id_obj]
    rw [adjAb.right_triangle_components, comp_id]
  have hnat := ePF.hom.naturality (adjMod.counit.app G)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hL hR hnat ⊢
  rw [hL, hR, ← hnat, ← assoc, ← (forgetModSheaf Y Λ).map_comp,
    adjMod.right_triangle_components, (forgetModSheaf Y Λ).map_id, id_comp]

/-- Finite small-étale pushforward on `Λ`-module sheaves preserves epimorphisms. -/
scoped instance instPreservesEpimorphismsSmallEtalePushforwardModOfIsFinite {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (Λ : Type u) [CommRing Λ] :
    (f.smallEtalePushforward (ModuleCat.{u} Λ)).PreservesEpimorphisms where
  preserves {F G} φ _ := by
    refine epi_of_epi_forgetModSheaf Λ _ ?_; let ePF := forgetModSheafPushforwardIso f Λ
    have h1 : Epi ((forgetModSheaf Y Λ).map ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map φ) ≫
        ePF.hom.app G) := (ePF.hom.naturality φ).symm ▸ epi_comp (ePF.hom.app F) _
    have h2 : Epi (((forgetModSheaf Y Λ).map ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map φ) ≫
        ePF.hom.app G) ≫ ePF.inv.app G) := epi_comp _ (ePF.inv.app G)
    rw [assoc, Iso.hom_inv_id_app] at h2; dsimp only [Functor.comp_obj] at h2; rwa [comp_id] at h2

/-- Finite small-étale pushforward on `Λ`-module sheaves preserves finite colimits (is exact). -/
scoped instance instPreservesFiniteColimitsSmallEtalePushforwardModOfIsFinite {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (Λ : Type u) [CommRing Λ] :
    PreservesFiniteColimits (f.smallEtalePushforward (ModuleCat.{u} Λ)) :=
  have : (f.smallEtalePushforward (ModuleCat.{u} Λ)).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- For a closed immersion `i : Z ⟶ Y`, the counit `i^* i_* G ⟶ G` is an isomorphism in
`Sh(Z_ét, Mod_Λ)`. -/
scoped instance instIsIsoClosedPushforwardModCounit {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).counit.app G) := by
  refine isIso_of_isIso_forgetModSheaf Λ _ ?_
  have : IsIso ((smallEtalePullbackForgetNat i Λ).app
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) ≫
      (forgetModSheaf Z Λ).map ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).counit.app G)) :=
    (smallEtalePullbackForgetNat_comp_counit i Λ G) ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left ((smallEtalePullbackForgetNat i Λ).app _) _

/-- Outside `Set.range i`, the geometric stalk `(i_* G)_{x̄}` vanishes in `ModuleCat Λ`. -/
theorem isZero_closedPushforwardModStalk_of_notMem {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ Y) (hx : xbar default ∉ Set.range i) :
    IsZero ((etaleStalk Λ xbar).obj ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) := by
  have hzModAb : IsZero ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
      ((etaleStalk Λ xbar).obj ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G))) :=
    IsZero.of_iso (isZero_closedPushforwardStalk_of_notMem i ((forgetModSheaf Z Λ).obj G) xbar hx)
      ((forgetModSheafStalkIso Λ xbar).symm.app _ ≪≫
        (Scheme.pointSmallEtale xbar).sheafFiber.mapIso ((forgetModSheafPushforwardIso i Λ).app G))
  have hsub : Subsingleton ((etaleStalk Λ xbar).obj
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp hzModAb
  rw [IsZero.iff_id_eq_zero]; exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ hsub.elim _ _

/-- Over `z̄ : Spec Ω ⟶ Z`, `(i_* G)_{z̄ ≫ i} ≅ G_{z̄}` in `ModuleCat Λ`. -/
@[expose] def closedPushforwardModStalkIsoOfMem {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (zbar : Spec (.of Ω) ⟶ Z) (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (etaleStalk Λ (zbar ≫ i)).obj ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) ≅
      (etaleStalk Λ zbar).obj G :=
  (smallEtalePullbackStalkIsoMod i Λ zbar).symm.app
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) ≪≫
    (etaleStalk Λ zbar).mapIso (asIso ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).counit.app G))

/-- Over `z̄ : Spec Ω ⟶ Z`, the unit `F ⟶ i_* i^* F` is an isomorphism on stalks at `z̄ ≫ i`. -/
scoped instance instIsIsoStalkClosedPushforwardModUnit {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (zbar : Spec (.of Ω) ⟶ Z) :
    IsIso ((etaleStalk Λ (zbar ≫ i)).map
      ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F)) := by
  let adj := i.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let pb := i.smallEtalePullback (ModuleCat.{u} Λ); let e := smallEtalePullbackStalkIsoMod i Λ zbar
  have : IsIso (pb.map (adj.unit.app F) ≫ adj.counit.app (pb.obj F)) := by
    rw [adj.left_triangle_components F]; exact IsIso.id _
  have : IsIso (pb.map (adj.unit.app F)) :=
    IsIso.of_isIso_comp_right (pb.map (adj.unit.app F)) (adj.counit.app (pb.obj F))
  have : IsIso (e.hom.app F ≫ (etaleStalk Λ (zbar ≫ i)).map (adj.unit.app F)) := by
    have hn := e.hom.naturality (adj.unit.app F)
    dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map] at hn; rw [← hn]
    have : IsIso ((etaleStalk Λ zbar).map (pb.map (adj.unit.app F))) :=
      Functor.map_isIso (etaleStalk Λ zbar) _
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left (e.hom.app F) _

/-- Exposed stalkwise-flatness predicate for small étale sheaves of `Λ`-modules. -/
@[expose] def IsStalkFlat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
    Module.Flat Λ ((etaleStalk Λ s).obj F)

/-- Stalkwise flatness is invariant under isomorphism. -/
theorem isStalkFlat_of_iso {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (e : F ≅ G) (hF : IsStalkFlat Λ F) :
    IsStalkFlat Λ G := fun Ω _ _ s ↦
  have : Module.Flat Λ ((etaleStalk Λ s).obj F) := hF Ω s
  Module.Flat.of_linearEquiv ((etaleStalk Λ s).mapIso e).symm.toLinearEquiv

/-- The monoidal unit sheaf `𝟙_` is stalkwise flat. -/
@[simp] theorem isStalkFlat_tensorUnit {S : Scheme.{u}} (Λ : Type u) [CommRing Λ] :
    IsStalkFlat Λ (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) := fun _ _ _ s ↦
  Module.Flat.of_linearEquiv (Functor.Monoidal.εIso (etaleStalk Λ s)).symm.toLinearEquiv

private theorem exact_tensorLeft_of_isStalkFlat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (hF : IsStalkFlat Λ F) :
    PreservesFiniteLimits (tensorLeft F) ∧ PreservesFiniteColimits (tensorLeft F) := by
  have hiff := (Functor.exact_tfae (tensorLeft F)).out 2 4
  rw [← hiff]; intro K hK
  rw [ShortComplex.exact_iff_forall_exact_map_etaleStalk]; intro Ω _ _ s
  have : Module.Flat Λ ((etaleStalk Λ s).obj F) := hF Ω s
  exact (ShortComplex.exact_iff_of_iso <| ShortComplex.isoMk
    (Functor.Monoidal.μIso (etaleStalk Λ s) F K.X₁)
    (Functor.Monoidal.μIso (etaleStalk Λ s) F K.X₂)
    (Functor.Monoidal.μIso (etaleStalk Λ s) F K.X₃)
    (Functor.LaxMonoidal.μ_natural_right (etaleStalk Λ s) F K.f).symm
    (Functor.LaxMonoidal.μ_natural_right (etaleStalk Λ s) F K.g).symm).mp
    (Module.Flat.lTensor_shortComplex_exact ((etaleStalk Λ s).obj F) _ (hK.map (etaleStalk Λ s)))

/-- Left tensoring by a stalkwise-flat sheaf preserves finite limits. -/
theorem preservesFiniteLimits_tensorLeft_of_isStalkFlat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (hF : IsStalkFlat Λ F) :
    PreservesFiniteLimits (tensorLeft F) := (exact_tensorLeft_of_isStalkFlat Λ hF).1

/-- Left tensoring by a stalkwise-flat sheaf preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft_of_isStalkFlat {S : Scheme.{u}} (Λ : Type u)
    [CommRing Λ] {F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (hF : IsStalkFlat Λ F) :
    PreservesFiniteColimits (tensorLeft F) := (exact_tensorLeft_of_isStalkFlat Λ hF).2

/-- Right tensoring by a stalkwise-flat sheaf preserves finite limits. -/
theorem preservesFiniteLimits_tensorRight_of_isStalkFlat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (hF : IsStalkFlat Λ F) :
    PreservesFiniteLimits (tensorRight F) :=
  have := preservesFiniteLimits_tensorLeft_of_isStalkFlat Λ hF
  preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight F)

/-- Right tensoring by a stalkwise-flat sheaf preserves finite colimits. -/
theorem preservesFiniteColimits_tensorRight_of_isStalkFlat {S : Scheme.{u}} (Λ : Type u)
    [CommRing Λ] {F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (hF : IsStalkFlat Λ F) :
    PreservesFiniteColimits (tensorRight F) :=
  have := preservesFiniteColimits_tensorLeft_of_isStalkFlat Λ hF
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight F)

private theorem ker_le_ker_of_mem_range {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ Y) (hx : xbar default ∈ Set.range i) :
    i.ker ≤ xbar.ker := by
  obtain ⟨z, hz⟩ := hx; refine Scheme.IdealSheafData.le_def.mpr fun U s hs ↦ ?_
  by_cases hmem : xbar default ∈ U.1
  · have hi0 : i.stalkMap z (Y.presheaf.germ U.1 (i z) (hz ▸ hmem) s) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, show i.app U.1 s = 0 by
        simpa only [Scheme.Hom.ker_apply, RingHom.mem_ker] using hs, map_zero]
    have hmem' : Y.presheaf.germ U.1 (xbar default) hmem s ∈ IsLocalRing.maximalIdeal _ :=
      (fun (y : Y) (hy : y ∈ U.1) (heq : y = xbar default)
        (h : Y.presheaf.germ U.1 y hy s ∈ IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h)
        (i z) (hz ▸ hmem) hz (by by_contra hu; exact not_isUnit_zero (hi0 ▸
          (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom))
    have hU_top : xbar ⁻¹ᵁ U.1 = ⊤ := eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a default ▸ hmem
    have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := MulEquiv.isField (Field.toIsField Ω)
      (((Spec (.of Ω)).presheaf.mapIso (eqToIso hU_top.symm).op ≪≫
        Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
    rw [Scheme.Hom.ker_apply]; by_contra hne
    have hu_st : IsUnit (xbar.stalkMap default (Y.presheaf.germ U.1 (xbar default) hmem s)) :=
      (Scheme.Hom.germ_stalkMap_apply ..).symm ▸ (isUnit_iff_exists_inv.mpr
        (hF.mul_inv_cancel hne)).map ((Spec (.of Ω)).presheaf.germ (xbar ⁻¹ᵁ U.1) default hmem).hom
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem'
      (isUnit_of_map_unit (xbar.stalkMap default).hom _ hu_st)
  · have hU_bot : xbar ⁻¹ᵁ U.1 = ⊥ :=
      eq_bot_iff.mpr fun a ha ↦ hmem (Subsingleton.elim a default ▸ ha)
    have hsub : Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := by rw [hU_bot]; infer_instance
    rw [Scheme.Hom.ker_apply]; exact hsub.elim _ _

/-- Closed-immersion pushforward preserves stalkwise flatness. -/
theorem isStalkFlat_closedPushforwardMod {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]
    {G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)} (hG : IsStalkFlat Λ G) :
    IsStalkFlat Λ ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) := fun Ω _ _ xbar ↦ by
  by_cases hx : xbar default ∈ Set.range i
  · have hker := ker_le_ker_of_mem_range i xbar hx
    let zbar : Spec (.of Ω) ⟶ Z := IsClosedImmersion.lift i xbar hker
    have : Module.Flat Λ ((etaleStalk Λ zbar).obj G) := hG Ω zbar
    have hflat : Module.Flat Λ ((etaleStalk Λ (zbar ≫ i)).obj
        ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) :=
      Module.Flat.of_linearEquiv (closedPushforwardModStalkIsoOfMem i Λ zbar G).toLinearEquiv
    rwa [IsClosedImmersion.lift_fac i xbar hker] at hflat
  · have hzero := isZero_closedPushforwardModStalk_of_notMem i Λ G xbar hx
    have : Subsingleton ((etaleStalk Λ xbar).obj
        ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) :=
      ⟨fun a b ↦ (ConcreteCategory.congr_hom (hzero.eq_of_src (𝟙 _) 0) a).trans
        (ConcreteCategory.congr_hom (hzero.eq_of_src (𝟙 _) 0) b).symm⟩
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofSubsingleton (R := Λ)
      (M := ((etaleStalk Λ xbar).obj ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)))
      (M₂ := PUnit.{u + 1}))

/-- Canonical unit morphism `Λ_Y ⟶ i_* Λ_Z` for a scheme morphism `i : Z ⟶ Y`. -/
@[expose] def closedPushforwardUnitHom {Z Y : Scheme.{u}} (i : Z ⟶ Y) (Λ : Type u) [CommRing Λ] :
    𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶
      (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
        (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))) :=
  (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv (𝟙_ _) (𝟙_ _)
    (Functor.Monoidal.εIso (i.smallEtalePullback (ModuleCat.{u} Λ))).inv

/-- Canonical global unit section of `𝟙_ (Sh(Y_ét, Mod_Λ))` over the terminal étale object. -/
@[expose] def modUnitGlobalSection (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))).obj.obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  (toSheafify Y.smallEtaleTopology (𝟙_ (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) ≫
    (Functor.Monoidal.εIso (presheafToSheaf Y.smallEtaleTopology
      (ModuleCat.{u} Λ))).inv.hom).app (op (Scheme.Etale.mk (𝟙 Y))) (1 : Λ)

private def unitSectionLift (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] (F : EtMod Y Λ)
    (s : F.obj.obj (op (Scheme.Etale.mk (𝟙 Y)))) : 𝟙_ (EtMod Y Λ) ⟶ F :=
  let hT := Scheme.Etale.mkIdTerminal Y
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let ad := sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)
  (Functor.Monoidal.εIso L).hom ≫ (ad.homEquiv _ F).symm
    { app := fun W ↦ ModuleCat.ofHom
        (LinearMap.toSpanSingleton Λ _ (F.obj.map (hT.from W.unop).op s))
      naturality := fun {W₁ W₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ by
        change r • F.obj.map (hT.from W₂.unop).op s =
          F.obj.map g (r • F.obj.map (hT.from W₁.unop).op s)
        rw [map_smul, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← Quiver.Hom.op_unop g,
          ← op_comp, hT.hom_ext (g.unop ≫ hT.from W₁.unop) (hT.from W₂.unop)] }

private theorem unitSectionLift_eval (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] (F : EtMod Y Λ)
    (s : F.obj.obj (op (Scheme.Etale.mk (𝟙 Y)))) :
    (unitSectionLift Y Λ F s).hom.app (op (Scheme.Etale.mk (𝟙 Y)))
      (modUnitGlobalSection Y Λ) = s := by
  let T := Scheme.Etale.mk (𝟙 Y); let hT := Scheme.Etale.mkIdTerminal Y
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let ad := sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let secNat : 𝟙_ (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ F.obj :=
    { app := fun W ↦ ModuleCat.ofHom
        (LinearMap.toSpanSingleton Λ _ (F.obj.map (hT.from W.unop).op s))
      naturality := fun {W₁ W₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ by
        change r • F.obj.map (hT.from W₂.unop).op s =
          F.obj.map g (r • F.obj.map (hT.from W₁.unop).op s)
        rw [map_smul, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← Quiver.Hom.op_unop g,
          ← op_comp, hT.hom_ext (g.unop ≫ hT.from W₁.unop) (hT.from W₂.unop)] }
  let ψ := (ad.homEquiv _ F).symm secNat
  have h1 : (((Functor.Monoidal.εIso L).hom ≫ ψ).hom.app (op T)) (modUnitGlobalSection Y Λ) =
      (ad.homEquiv _ F ψ).app (op T) (1 : Λ) := by
    have hu := ad.homEquiv_unit (𝟙_ (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) F ψ
    dsimp only [modUnitGlobalSection]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, assoc]
    have hc : (Functor.Monoidal.εIso L).inv.hom ≫ ((Functor.Monoidal.εIso L).hom ≫ ψ).hom = ψ.hom :=
      by change ((Functor.Monoidal.εIso L).inv ≫ (Functor.Monoidal.εIso L).hom ≫ ψ).hom = _
         rw [Iso.inv_hom_id_assoc]
    rw [hc]; exact (ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.app (op T)) hu) (1 : Λ)).symm
  refine h1.trans ?_; dsimp only [ψ]; rw [Equiv.apply_symm_apply]
  change (1 : Λ) • F.obj.map (hT.from T).op s = s
  rw [hT.hom_ext (hT.from T) (𝟙 T), op_id, F.obj.map_id, one_smul]; rfl

/-- Canonical isomorphism between the free `Λ`-module sheaf on `id_Y` and the unit sheaf `Λ_Y`. -/
def freeModYonedaTerminalIso (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    (freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj (Scheme.Etale.mk (𝟙 Y)) ≅
      𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  let T := Scheme.Etale.mk (𝟙 Y); let hT := Scheme.Etale.mkIdTerminal Y
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let ad := sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let evFun (F : EtMod Y Λ) (g : 𝟙_ (EtMod Y Λ) ⟶ F) : F.obj.obj (op T) :=
    g.hom.app (op T) (modUnitGlobalSection Y Λ)
  let ev (F : EtMod Y Λ) : (𝟙_ (EtMod Y Λ) ⟶ F) ≃ F.obj.obj (op T) :=
    { toFun := evFun F, invFun := unitSectionLift Y Λ F
      left_inv := fun g ↦ by
        dsimp only [evFun, unitSectionLift]
        apply (cancel_epi (Functor.Monoidal.εIso L).inv).mp
        rw [← assoc, Iso.inv_hom_id, id_comp]; apply (ad.homEquiv _ F).injective
        rw [Equiv.apply_symm_apply]
        refine NatTrans.ext <| funext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ ?_
        let η := ad.homEquiv _ F ((Functor.Monoidal.εIso L).inv ≫ g)
        have hηT : η.app (op T) (1 : Λ) = g.hom.app (op T) (modUnitGlobalSection Y Λ) :=
          ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.app (op T))
            (ad.homEquiv_unit (𝟙_ (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) F
              ((Functor.Monoidal.εIso L).inv ≫ g))) (1 : Λ)
        have hn : η.app W (1 : Λ) = F.obj.map (hT.from W.unop).op (η.app (op T) (1 : Λ)) := by
          have h := ConcreteCategory.congr_hom (η.naturality (hT.from W.unop).op) (1 : Λ)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
        change r • F.obj.map (hT.from W.unop).op (g.hom.app (op T) (modUnitGlobalSection Y Λ)) =
          η.app W r
        rw [← hηT, ← hn, ← map_smul, smul_eq_mul, mul_one]
      right_inv := unitSectionLift_eval Y Λ F }
  let R := (freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj T
  let eqR (F : EtMod Y Λ) : (R ⟶ F) ≃ (𝟙_ (EtMod Y Λ) ⟶ F) :=
    (freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ T F).toEquiv.trans (ev F).symm
  have heqR_nat {F G : EtMod Y Λ} (g : R ⟶ F) (h : F ⟶ G) : eqR G (g ≫ h) = eqR F g ≫ h := by
    apply (ev G).injective
    change evFun G (eqR G (g ≫ h)) = h.hom.app (op T) (evFun F (eqR F g))
    dsimp only [eqR, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
    change ev G ((ev G).symm _) = h.hom.app (op T) (ev F ((ev F).symm _))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      freeModuleYonedaSheafSectionsEquiv_naturality_right]
  refine ⟨(eqR (𝟙_ _)).symm (𝟙 _), eqR R (𝟙 R), ?_, ?_⟩
  · have h1 := heqR_nat ((eqR (𝟙_ _)).symm (𝟙 _)) (eqR R (𝟙 R))
    exact (eqR R).injective (by rw [h1, Equiv.apply_symm_apply, id_comp])
  · have h1 := heqR_nat (𝟙 R) ((eqR (𝟙_ _)).symm (𝟙 _))
    rw [id_comp, Equiv.apply_symm_apply] at h1; exact h1.symm

/-- `(freeModYonedaTerminalIso Y Λ).inv` sends `modUnitGlobalSection Y Λ` to the canonical
generator of the free `Λ`-module sheaf on `id_Y`. -/
@[simp] theorem freeModYonedaTerminalIso_inv_unitSection (Y : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] :
    (freeModYonedaTerminalIso Y Λ).inv.hom.app (op (Scheme.Etale.mk (𝟙 Y)))
        (modUnitGlobalSection Y Λ) =
      freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ (Scheme.Etale.mk (𝟙 Y)) _ (𝟙 _) :=
  unitSectionLift_eval Y Λ _ _

private theorem isZero_freeModYoneda_stalk_of_notMem {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (Λ : Type u) [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xbar : Spec (.of Ω) ⟶ Y) (hx : xbar default ∉ Set.range j) :
    IsZero ((etaleStalk Λ xbar).obj
      ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj (Scheme.Etale.mk j))) := by
  have hEmp : IsEmpty ((Scheme.pointSmallEtale xbar).fiber.obj (Scheme.Etale.mk j)) :=
    ⟨fun v ↦ by
      let vl : Spec (.of Ω) ⟶ U := v.left
      exact hx ⟨vl default, (Scheme.Hom.comp_apply vl j default).symm.trans
        (congrArg (fun ψ : Spec (.of Ω) ⟶ Y ↦ ψ default) (Over.w v))⟩⟩
  let Φ := Scheme.pointSmallEtale xbar
  let A := (etaleStalk Λ xbar).obj
    ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj (Scheme.Etale.mk j))
  have hsub : Subsingleton ((Φ.skyscraperSheaf A).obj.obj (op (Scheme.Etale.mk j))) := by
    have hz : IsZero ((Φ.skyscraperSheaf A).obj.obj (op (Scheme.Etale.mk j))) := by
      rw [IsZero.iff_id_eq_zero]; exact Limits.Pi.hom_ext _ _ fun u ↦ hEmp.elim u
    exact ⟨fun a b ↦ (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a).trans
      (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) b).symm⟩
  let e := ((Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).homEquiv _ A).trans
    (freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ (Scheme.Etale.mk j)
      (Φ.skyscraperSheaf A)).toEquiv
  rw [IsZero.iff_id_eq_zero]; exact e.injective (hsub.elim _ _)

/-- For complementary open `j : U ↪ Y` and closed `i : Z ↪ Y`, `relativeFreeModuleYonedaSheaf j`
is canonically isomorphic to `i_* Λ_Z` in `Sh(Y_ét, Mod_Λ)`. -/
def relativeFreeModIsoClosedPushforward {U Z Y : Scheme.{u}} (j : U ⟶ Y) (i : Z ⟶ Y)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (Λ : Type u) [CommRing Λ] :
    relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) ≅
      (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
        (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))) := by
  let jHom : Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 Y) :=
    (Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)
  have : Mono jHom := ⟨fun {W} f g _ ↦ MorphismProperty.Over.Hom.ext
    ((cancel_mono j).mp (f.w.trans g.w.symm))⟩
  let S := (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
    (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))
  let eTop := freeModYonedaTerminalIso Y Λ
  have hzero_j : (freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom ≫
      eTop.hom ≫ closedPushforwardUnitHom i Λ = 0 := by
    apply hom_ext_of_forall_etaleStalk Λ; intro Ω _ _ xbar
    rw [Functor.map_comp, Functor.map_comp, Functor.map_zero]
    by_cases hx : xbar default ∈ Set.range i
    · exact (isZero_freeModYoneda_stalk_of_notMem j Λ xbar
        (by rw [hcompl]; exact not_not.mpr hx)).eq_of_src _ _
    · exact (isZero_closedPushforwardModStalk_of_notMem i Λ (𝟙_ _) xbar hx).eq_of_tgt _ _
  let φ : relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ jHom ⟶ S :=
    cokernel.desc _ (eTop.hom ≫ closedPushforwardUnitHom i Λ) hzero_j
  have hIso : IsIso φ := by
    refine isIso_of_forall_isIso_etaleStalk φ fun Ω _ _ xbar ↦ ?_
    let Φ := Scheme.pointSmallEtale xbar
    have hSE := (relativeFreeModuleYonedaSequence_shortExact Y.smallEtaleTopology Λ jHom).map
      (etaleStalk Λ xbar)
    by_cases hx : xbar default ∈ Set.range i
    · have hz := isZero_freeModYoneda_stalk_of_notMem j Λ xbar
        (by rw [hcompl]; exact not_not.mpr hx)
      let πj := cokernel.π ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom)
      have : IsIso ((etaleStalk Λ xbar).map πj) := by
        have : Mono ((etaleStalk Λ xbar).map πj) :=
          (ModuleCat.mono_iff_injective _).mpr <| (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
            obtain ⟨b, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSE.exact a ha
            have h0 : (etaleStalk Λ xbar).map
                ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom) = 0 :=
              hz.eq_of_src _ _
            change ((etaleStalk Λ xbar).map
              ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom)) b = 0
            rw [h0]; rfl
        have : Epi ((etaleStalk Λ xbar).map πj) := hSE.epi_g; exact isIso_of_mono_of_epi _
      have : IsIso ((etaleStalk Λ xbar).map (closedPushforwardUnitHom i Λ)) := by
        rw [← IsClosedImmersion.lift_fac i xbar (ker_le_ker_of_mem_range i xbar hx)]
        dsimp only [closedPushforwardUnitHom]; rw [Adjunction.homEquiv_unit, Functor.map_comp]
        exact IsIso.comp_isIso
      have : IsIso ((etaleStalk Λ xbar).map πj ≫ (etaleStalk Λ xbar).map φ) := by
        rw [← Functor.map_comp, cokernel.π_desc, Functor.map_comp]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_left ((etaleStalk Λ xbar).map πj) _
    · have hsub : Set.range xbar ⊆ Set.range j := fun _ ⟨z, hz⟩ ↦
        hz ▸ Subsingleton.elim z default ▸ (hcompl.symm ▸ hx)
      let ubar : Spec (.of Ω) ⟶ U := IsOpenImmersion.lift j xbar hsub
      have hubar : ubar ≫ j = xbar := IsOpenImmersion.lift_fac j xbar hsub
      have hbij : Function.Bijective (Φ.fiber.map jHom) :=
        ⟨fun a b _ ↦ Over.OverMorphism.ext ((cancel_mono j).mp ((Over.w a).trans (Over.w b).symm)),
         fun b ↦ ⟨Over.homMk ubar hubar, Over.OverMorphism.ext
           ((Over.w (Φ.fiber.map jHom (Over.homMk ubar hubar))).trans (Over.w b).symm)⟩⟩
      let fSt := (etaleStalk Λ xbar).map
        ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom)
      have hpre (M : ModuleCat.{u} Λ) : Function.Bijective (fun g : _ ⟶ M ↦ fSt ≫ g) := by
        let adjPt := Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
        let e1 := (adjPt.homEquiv _ M).trans (freeModuleYonedaSheafSectionsEquiv
          Y.smallEtaleTopology Λ (Scheme.Etale.mk (𝟙 Y)) (Φ.skyscraperSheaf M)).toEquiv
        let e2 := (adjPt.homEquiv _ M).trans (freeModuleYonedaSheafSectionsEquiv
          Y.smallEtaleTopology Λ (Scheme.Etale.mk j) (Φ.skyscraperSheaf M)).toEquiv
        have hsq : ∀ g, e2 (fSt ≫ g) = (Φ.skyscraperSheaf M).obj.map jHom.op (e1 g) := fun g ↦ by
          dsimp only [e1, e2, fSt, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
          rw [Adjunction.homEquiv_naturality_left,
            freeModuleYonedaSheafSectionsEquiv_naturality_left]
        have : IsIso (Φ.fiber.map jHom) := (isIso_iff_bijective _).mpr hbij
        have hbijSky : Function.Bijective ((Φ.skyscraperSheaf M).obj.map jHom.op) :=
          (ConcreteCategory.isIso_iff_bijective _).mp
            (Functor.map_isIso (Limits.piConst.obj M) (Φ.fiber.map jHom).op)
        rw [show (fun g ↦ fSt ≫ g) = e2.symm ∘ ((Φ.skyscraperSheaf M).obj.map jHom.op) ∘ e1 from
          funext fun g ↦ (e2.symm_apply_apply _).symm.trans (congrArg e2.symm (hsq g))]
        exact e2.symm.bijective.comp (hbijSky.comp e1.bijective)
      have : IsIso fSt := by
        obtain ⟨r, hr⟩ := (hpre _).2 (𝟙 _); dsimp only at hr
        exact ⟨r, hr, (hpre _).1 (by change fSt ≫ r ≫ fSt = fSt ≫ 𝟙 _; rw [← assoc, hr, id_comp,
          comp_id])⟩
      have hz1 : IsZero ((etaleStalk Λ xbar).obj
          (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ jHom)) :=
        IsZero.of_iso (isZero_cokernel_of_epi _) (PreservesCokernel.iso (etaleStalk Λ xbar) _)
      exact ⟨0, hz1.eq_of_src _ _,
        (isZero_closedPushforwardModStalk_of_notMem i Λ (𝟙_ _) xbar hx).eq_of_src _ _⟩
  exact asIso φ

/-- Compatibility of `relativeFreeModIsoClosedPushforward` with the cokernel projection and
`closedPushforwardUnitHom`. -/
theorem cokernel_pi_comp_relativeFreeModIsoClosedPushforward_hom {U Z Y : Scheme.{u}}
    (j : U ⟶ Y) (i : Z ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion i]
    (hcompl : Set.range j = (Set.range i)ᶜ) (Λ : Type u) [CommRing Λ] :
    cokernel.π ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) ≫
        (relativeFreeModIsoClosedPushforward j i hcompl Λ).hom =
      (freeModYonedaTerminalIso Y Λ).hom ≫ closedPushforwardUnitHom i Λ :=
  cokernel.π_desc _ _ _

end ClosedModPushforward

/-! ### Section 2: Stalkwise-Flat `Ext` Tensor Interchange -/

section StalkFlatExtInterchange

private theorem ext_zsmul_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {X Y Z : C} {a b c : ℕ} (k : ℤ) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a + b = c) :
    (k • α).comp β h = k • (α.comp β h) :=
  (AddMonoidHom.mk' (fun γ : Ext.{w} X Y a ↦ γ.comp β h)
    (fun γ₁ γ₂ ↦ Ext.add_comp γ₁ γ₂ β h)).map_zsmul k α

private theorem ext_comp_zsmul {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {X Y Z : C} {a b c : ℕ} (k : ℤ) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a + b = c) :
    α.comp (k • β) h = k • (α.comp β h) :=
  (AddMonoidHom.mk' (fun γ : Ext.{w} Y Z b ↦ α.comp γ h)
    (fun γ₁ γ₂ ↦ Ext.comp_add α γ₁ γ₂ h)).map_zsmul k β

private theorem ext_epi_kill {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {X Y : C} {p : ℕ} (α : Ext.{w} X Y (p + 1)) :
    ∃ (Q : C) (q : Q ⟶ X), Epi q ∧ (Ext.mk₀ q).comp α (zero_add (p + 1)) = 0 := by
  let _ : HasDerivedCategory C := HasDerivedCategory.standard C
  let n' : ℤ := -(p + 1 : ℤ); let sf := CochainComplex.singleFunctor C
  let Q := DerivedCategory.Q (C := C); let up := ComplexShape.up ℤ
  let sI := ((DerivedCategory.singleFunctors C).shiftIso (p + 1) n' 0 (by omega)).hom.app Y
  let φ : Q.obj ((sf 0).obj X) ⟶ Q.obj ((sf n').obj Y) := α.hom ≫ sI
  obtain ⟨K, _, π, hπ, g, hφ⟩ := DerivedCategory.right_fac_of_isStrictlyLE φ 0
  have : QuasiIso π := (DerivedCategory.isIso_Q_map_iff_quasiIso C π).mp hπ
  have : QuasiIsoAt π 0 := inferInstance
  let z0 := K.isZero_of_isStrictlyLE 0 1 (by simp)
  let e := K.iCyclesIso 0 1 (by simp) (z0.eq_of_tgt _ _)
  let q : K.X 0 ⟶ X := e.inv ≫ K.homologyπ 0 ≫ HomologicalComplex.homologyMap π 0 ≫
    (HomologicalComplex.singleObjHomologySelfIso _ _ _).hom
  have hπ0 : π.f 0 = q ≫ (HomologicalComplex.singleObjXSelf up 0 X).inv := by
    rw [← cancel_epi e.hom]; dsimp only [q, e]
    rw [assoc, assoc, assoc, Iso.hom_inv_id_assoc, HomologicalComplex.iCyclesIso_hom,
      HomologicalComplex.homologyπ_naturality_assoc]
    dsimp [sf, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc,
      ← HomologicalComplex.cyclesMap_i]
  let ι : (sf 0).obj (K.X 0) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (𝟙 (K.X 0)) (by rintro _ rfl; exact z0.eq_of_tgt _ _)
  have hιπ : ι ≫ π = (sf 0).map q := HomologicalComplex.from_single_hom_ext (by
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f, assoc, id_comp, hπ0]
    exact (HomologicalComplex.single_map_f_self up 0 q).symm)
  have hιg : ι ≫ g = 0 := HomologicalComplex.from_single_hom_ext
    ((((sf n').obj Y).isZero_of_isStrictlyLE n' 0 (by omega)).eq_of_tgt _ _)
  exact ⟨K.X 0, q, inferInstance, Ext.ext ((cancel_mono sI).1 (by
    rw [Ext.zero_hom, zero_comp, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, assoc]
    change (DerivedCategory.singleFunctor C 0).map q ≫ φ = 0
    rw [show (DerivedCategory.singleFunctor C 0).map q = Q.map (ι ≫ π) by rw [hιπ]; rfl,
      hφ, Functor.map_comp, assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, hιg,
      Functor.map_zero]))⟩

private abbrev biExtShortComplex {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] (S₁ S₂ : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (biprod.lift (S₁.f ▷ S₂.X₁) (-(S₁.X₁ ◁ S₂.f)))
    (kernel.lift (S₁.g ⊗ₘ S₂.g) (biprod.desc (S₁.X₂ ◁ S₂.f) (S₁.f ▷ S₂.X₂))
      (biprod.hom_ext' _ _ (by simp [tensorHom_def', ← whiskerLeft_comp_assoc, S₂.zero])
        (by simp [tensorHom_def, ← comp_whiskerRight_assoc, S₁.zero])))
    (equalizer.hom_ext (by simp [← tensorHom_def, ← tensorHom_def']))

private theorem ext1_anti_abs {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    [MonoidalCategory C] [MonoidalPreadditive C] {S₁ S₂ : ShortComplex C}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    [PreservesFiniteLimits (tensorRight S₂.X₂)] [PreservesFiniteColimits (tensorRight S₂.X₂)]
    [PreservesFiniteLimits (tensorRight S₂.X₃)] [PreservesFiniteColimits (tensorRight S₂.X₃)]
    [PreservesFiniteLimits (tensorLeft S₁.X₁)] [PreservesFiniteColimits (tensorLeft S₁.X₁)]
    [PreservesFiniteLimits (tensorLeft S₁.X₃)] [PreservesFiniteColimits (tensorLeft S₁.X₃)]
    [PreservesFiniteLimits (tensorRight S₂.X₁)] [PreservesFiniteColimits (tensorRight S₂.X₁)]
    (hDb : (biExtShortComplex S₁ S₂).ShortExact) :
    (hS₁.extClass.mapExactFunctor (tensorRight S₂.X₃)).comp
        (hS₂.extClass.mapExactFunctor (tensorLeft S₁.X₁)) rfl =
      -((hS₂.extClass.mapExactFunctor (tensorLeft S₁.X₃)).comp
        (hS₁.extClass.mapExactFunctor (tensorRight S₂.X₁)) rfl) := by
  let f13 := S₁.f ▷ S₂.X₃; let g12 := S₁.g ▷ S₂.X₂; let g13 := S₁.g ▷ S₂.X₃
  let f23 := S₁.X₃ ◁ S₂.f; let g22 := S₁.X₂ ◁ S₂.g; let g23 := S₁.X₃ ◁ S₂.g
  let gg := S₁.g ⊗ₘ S₂.g; let kι := kernel.ι gg
  have e13 := hS₁.map_of_exact (tensorRight S₂.X₃)
  have e12 := hS₁.map_of_exact (tensorRight S₂.X₂)
  have e23 := hS₂.map_of_exact (tensorLeft S₁.X₃)
  have : Epi gg := by
    rw [show gg = g12 ≫ g23 from tensorHom_def _ _]
    have : Epi g12 := e12.epi_g; have : Epi g23 := e23.epi_g; exact epi_comp _ _
  let Dt : ShortComplex C := ShortComplex.mk kι gg (kernel.condition gg)
  have hDt : Dt.ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel Dt (kernelIsKernel gg))
  have := e13.mono_f; have := e23.mono_f
  have : Mono f13 := e13.mono_f; have : Mono f23 := e23.mono_f
  let pR := e13.1.fIsKernel.lift (KernelFork.ofι (kι ≫ g22)
    ((assoc kι g22 g13).trans ((congrArg (kι ≫ ·) (tensorHom_def' S₁.g S₂.g).symm).trans
      (kernel.condition gg))))
  have hpR : pR ≫ f13 = kι ≫ g22 := e13.1.fIsKernel.fac _ .zero
  let pL := e23.1.fIsKernel.lift (KernelFork.ofι (kι ≫ g12)
    ((assoc kι g12 g23).trans ((congrArg (kι ≫ ·) (tensorHom_def S₁.g S₂.g).symm).trans
      (kernel.condition gg))))
  have hpL : pL ≫ f23 = kι ≫ g12 := e23.1.fIsKernel.fac _ .zero
  let φR : Dt ⟶ S₁.map (tensorRight S₂.X₃) :=
    ⟨pR, g22, 𝟙 _, hpR, (tensorHom_def' S₁.g S₂.g).symm.trans (comp_id gg).symm⟩
  let ψR : biExtShortComplex S₁ S₂ ⟶ S₂.map (tensorLeft S₁.X₁) :=
    ⟨-𝟙 _, biprod.snd, pR, (by simp), (cancel_mono f13).1 (biprod.hom_ext' _ _
      (by simp [hpR, g22, kι, gg, ← whiskerLeft_comp, S₂.zero])
      (by simp [hpR, g22, f13, kι, gg, ← tensorHom_def, tensorHom_def']))⟩
  let φL : Dt ⟶ S₂.map (tensorLeft S₁.X₃) :=
    ⟨pL, g12, 𝟙 _, hpL, (tensorHom_def S₁.g S₂.g).symm.trans (comp_id gg).symm⟩
  let ψL : biExtShortComplex S₁ S₂ ⟶ S₁.map (tensorRight S₂.X₁) :=
    ⟨𝟙 _, biprod.fst, pL, (by simp), (cancel_mono f23).1 (biprod.hom_ext' _ _
      (by simp [hpL, g12, f23, kι, gg, ← tensorHom_def', tensorHom_def])
      (by simp [hpL, g12, kι, gg, ← comp_whiskerRight, S₁.zero]))⟩
  have h1 := hDt.extClass_naturality e13 φR
  have h2 := hDb.extClass_naturality (hS₂.map_of_exact (tensorLeft S₁.X₁)) ψR
  have h3 := hDt.extClass_naturality e23 φL
  have h4 := hDb.extClass_naturality (hS₁.map_of_exact (tensorRight S₂.X₁)) ψL
  simp only [φR, ψR, φL, ψL, Ext.mk₀_id_comp, Ext.mk₀_neg, Ext.comp_neg,
    Ext.mapExactFunctor_extClass] at h1 h2 h3 h4 ⊢
  rw [← h1, Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) rfl, ← h2, Ext.comp_neg, h4,
    ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) rfl, h3]

private theorem exists_epi_stalkFlat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    (F : EtMod S Λ) : ∃ (P : EtMod S Λ) (p : P ⟶ F), IsStalkFlat Λ P ∧ Epi p := by
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let ad := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
  let fL := ModuleCat.free Λ; let SM := SmallModel.{u} S.AffineEtale
  let eS := equivSmallModel.{u} S.AffineEtale; let fA := Scheme.AffineEtale.Spec S
  let ob (A : SM) := fA.obj (eS.inverse.obj A); let ι := Σ A : SM, F.obj.obj (op (ob A))
  let Rp (x : ι) := yoneda.obj (ob x.1) ⋙ fL
  let aW := Adjunction.whiskerRight S.Etaleᵒᵖ (ModuleCat.adj Λ)
  let mkH (x : ι) : Rp x ⟶ F.obj :=
    (aW.homEquiv (yoneda.obj (ob x.1)) F.obj).symm (yonedaEquiv.symm x.2)
  let P := L.obj (∐ Rp); let p : P ⟶ F := (ad.homEquiv (∐ Rp) F).symm (Sigma.desc mkH)
  have hPf : IsStalkFlat Λ P := fun Ω _ _ s ↦ by
    let Φ := Scheme.pointSmallEtale s; have := (ModuleCat.adj Λ).isLeftAdjoint
    have : PreservesFilteredColimitsOfSize.{u, u} fL := ⟨fun _ _ _ ↦ inferInstance⟩
    let T (x : ι) := Φ.presheafFiber.obj (yoneda.obj (ob x.1))
    let iso : (etaleStalk Λ s).obj P ≅ fL.obj (∐ T) :=
      (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app (∐ Rp) ≪≫
      PreservesCoproduct.iso Φ.presheafFiber Rp ≪≫
      (Sigma.mapIso fun x ↦ (Φ.presheafFiberCompIso fL).app (yoneda.obj (ob x.1))) ≪≫
      (PreservesCoproduct.iso fL T).symm
    have : Module.Flat Λ (fL.obj (∐ T)) :=
      @Module.Flat.of_free Λ ((∐ T) →₀ Λ) _ _ _ (Module.Free.finsupp _ _ _)
    exact Module.Flat.of_linearEquiv iso.toLinearEquiv
  refine ⟨P, p, hPf, ⟨fun {G} g₁ g₂ hg ↦ ?_⟩⟩
  have hA (A₀ : SM) : g₁.hom.app (op (ob A₀)) = g₂.hom.app (op (ob A₀)) :=
    ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
      let x : ι := ⟨A₀, s⟩
      have h1 : mkH x ≫ g₁.hom = mkH x ≫ g₂.hom := by
        have hstep (g : F ⟶ G) : ad.homEquiv (Rp x) G (L.map (Sigma.ι Rp x) ≫ p ≫ g) =
            mkH x ≫ g.hom := by
          rw [← assoc, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
          change Sigma.ι Rp x ≫ ad.homEquiv (∐ Rp) F p ≫ g.hom = mkH x ≫ g.hom
          rw [Equiv.apply_symm_apply, ← assoc, Sigma.ι_comp_desc]
        simpa only [hstep] using
          congrArg (fun φ ↦ ad.homEquiv (Rp x) G (L.map (Sigma.ι Rp x) ≫ φ)) hg
      have h2 := congrArg (fun ψ ↦ yonedaEquiv (aW.homEquiv (yoneda.obj (ob A₀)) G.obj ψ)) h1
      rwa [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
        yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
    G.2.hom_ext ⟨_, fA.is_cover_of_isCoverDense S.smallEtaleTopology U.unop⟩
      (g₁.hom.app U) (g₂.hom.app U) fun I ↦ by
      rcases I.hf with ⟨A, f₁, f₂, hgf⟩; let eA := fA.mapIso (eS.unitIso.app A).symm
      rw [← g₁.hom.naturality, ← g₂.hom.naturality,
        show I.f = (f₁ ≫ eA.inv) ≫ (eA.hom ≫ f₂) by rw [assoc, Iso.inv_hom_id_assoc, hgf],
        op_comp, Functor.map_comp, assoc, assoc, g₁.hom.naturality, g₂.hom.naturality]
      exact congrArg (F.obj.map (eA.hom ≫ f₂).op ≫ · ≫ G.obj.map (f₁ ≫ eA.inv).op)
        (hA (eS.functor.obj A))

private theorem flat_ext_factor {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {X Y : EtMod S Λ} (hX : IsStalkFlat Λ X) {p : ℕ} (α : Ext.{u} X Y (p + 1)) :
    ∃ (K P : EtMod S Λ) (f : K ⟶ P) (g : P ⟶ X) (w : f ≫ g = 0)
      (hT : (ShortComplex.mk f g w).ShortExact), IsStalkFlat Λ K ∧ IsStalkFlat Λ P ∧
      ∃ α' : Ext.{u} K Y p, hT.extClass.comp α' (add_comm 1 p) = α := by
  obtain ⟨Q, q, hq, hq0⟩ := ext_epi_kill α; obtain ⟨P, r, hP, hr⟩ := exists_epi_stalkFlat Λ Q
  let T := ShortComplex.mk (kernel.ι (r ≫ q)) (r ≫ q) (kernel.condition (r ≫ q))
  have : Epi (r ≫ q) := epi_comp r q
  have hT : T.ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel T (kernelIsKernel (r ≫ q)))
  have hrq0 : (Ext.mk₀ (r ≫ q)).comp α (zero_add (p + 1)) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (p + 1)) (zero_add (p + 1)),
      hq0, Ext.comp_zero]
  obtain ⟨α', hα'⟩ := Ext.contravariant_sequence_exact₃ hT Y α hrq0 (add_comm 1 p)
  have hK : IsStalkFlat Λ T.X₁ := fun Ω _ _ s ↦ by
    have hS := (ShortComplex.shortExact_iff_forall_shortExact_map_etaleStalk T).mp hT Ω s
    let t := T.map (etaleStalk Λ s); have : Module.Flat Λ t.X₂ := hP Ω s
    have : Module.Flat Λ t.X₃ := hX Ω s
    exact Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr fun A B _ _ _ _ h hh ↦
      Function.Injective.of_comp (f := t.f.hom.lTensor B) (by
        change Function.Injective ((t.f.hom.lTensor B).comp (h.rTensor t.X₁))
        rw [show (t.f.hom.lTensor B).comp (h.rTensor t.X₁) =
            (h.rTensor t.X₂).comp (t.f.hom.lTensor A) by ext; rfl, LinearMap.coe_comp]
        exact (Module.Flat.rTensor_preserves_injective_linearMap h hh).comp
          (LinearMap.lTensor_injective_of_exact_of_flat t.g.hom
            ((ModuleCat.epi_iff_surjective _).mp hS.epi_g) t.f.hom
            ((ModuleCat.mono_iff_injective _).mp hS.mono_f)
            ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact) A))
  exact ⟨_, P, _, _, _, hT, hK, hP, α', hα'⟩

private theorem ext1_anti_stalkFlat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {S₁ S₂ : ShortComplex (EtMod S Λ)} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₁₂ : IsStalkFlat Λ S₁.X₂) (h₂₂ : IsStalkFlat Λ S₂.X₂)
    [PreservesFiniteLimits (tensorRight S₂.X₃)] [PreservesFiniteColimits (tensorRight S₂.X₃)]
    [PreservesFiniteLimits (tensorLeft S₁.X₁)] [PreservesFiniteColimits (tensorLeft S₁.X₁)]
    [PreservesFiniteLimits (tensorLeft S₁.X₃)] [PreservesFiniteColimits (tensorLeft S₁.X₃)]
    [PreservesFiniteLimits (tensorRight S₂.X₁)] [PreservesFiniteColimits (tensorRight S₂.X₁)] :
    (hS₁.extClass.mapExactFunctor (tensorRight S₂.X₃)).comp
        (hS₂.extClass.mapExactFunctor (tensorLeft S₁.X₁)) rfl =
      -((hS₂.extClass.mapExactFunctor (tensorLeft S₁.X₃)).comp
        (hS₁.extClass.mapExactFunctor (tensorRight S₂.X₁)) rfl) := by
  have := preservesFiniteLimits_tensorRight_of_isStalkFlat Λ h₂₂
  have := preservesFiniteColimits_tensorRight_of_isStalkFlat Λ h₂₂
  have := preservesFiniteLimits_tensorLeft_of_isStalkFlat Λ h₁₂
  have := preservesFiniteColimits_tensorLeft_of_isStalkFlat Λ h₁₂
  let f11 := S₁.f ▷ S₂.X₁; let f12 := S₁.f ▷ S₂.X₂; let g11 := S₁.g ▷ S₂.X₁; let g12 := S₁.g ▷ S₂.X₂
  let f21 := S₁.X₁ ◁ S₂.f; let f22 := S₁.X₂ ◁ S₂.f; let f23 := S₁.X₃ ◁ S₂.f; let g23 := S₁.X₃ ◁ S₂.g
  let kι := kernel.ι (S₁.g ⊗ₘ S₂.g); let fb := (biExtShortComplex S₁ S₂).f
  let gr := biprod.desc f22 f12; let gb := (biExtShortComplex S₁ S₂).g
  have hDb : (biExtShortComplex S₁ S₂).ShortExact :=
    (ShortComplex.shortExact_iff_forall_shortExact_map_etaleStalk _).mpr fun Ω _ _ s ↦ by
      let F := etaleStalk Λ s; let M {A B} (h : A ⟶ B) := F.map h
      let T := (S₁.X₂ ⊗ S₂.X₁) ⊞ (S₁.X₁ ⊗ S₂.X₂)
      let p1 : T ⟶ _ := biprod.fst; let p2 : T ⟶ _ := biprod.snd
      let i1 : _ ⟶ T := biprod.inl; let i2 : _ ⟶ T := biprod.inr
      have hc {A B C} (f : A ⟶ B) (g : B ⟶ C) (x) : M g (M f x) = M (f ≫ g) x := by
        dsimp only [M]; rw [Functor.map_comp, CategoryTheory.comp_apply]
      have st {K : ShortComplex (EtMod S Λ)} (h : K.ShortExact) :=
        (ShortComplex.shortExact_iff_forall_shortExact_map_etaleStalk K).mp h Ω s
      have s12 := st (hS₁.map_of_exact (tensorRight S₂.X₂))
      have s11 := st (hS₁.map_of_exact (tensorRight S₂.X₁))
      have s23 := st (hS₂.map_of_exact (tensorLeft S₁.X₃))
      have inj {K : ShortComplex (ModuleCat.{u} Λ)} (h : K.ShortExact) :=
        (ModuleCat.mono_iff_injective K.f).mp h.mono_f
      have ex {K : ShortComplex (ModuleCat.{u} Λ)} (h : K.ShortExact) :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact K).mp h.exact
      have hM0 : ∀ {A B}, M (0 : A ⟶ B) = 0 := fun {_ _} ↦ F.map_zero _ _
      have hgf : f22 ≫ g12 = g11 ≫ f23 :=
        (tensorHom_def' S₁.g S₂.f).symm.trans (tensorHom_def S₁.g S₂.f)
      refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr fun z hz ↦ ?_)
        ((ModuleCat.mono_iff_injective _).mpr fun a b hab ↦ inj s11 <| by
          have h : M p1 (M fb a) = M p1 (M fb b) := congrArg (M p1) hab
          change M f11 a = M f11 b
          rwa [hc, hc, show fb ≫ p1 = f11 by simp [fb, p1, f11]] at h)
        ((ModuleCat.epi_iff_surjective _).mpr fun k ↦ ?_)
      · have hz0 : M gr z = 0 := by
          have h1 : M kι (M gb z) = M kι 0 := congrArg (M kι) hz
          rwa [map_zero, hc, kernel.lift_ι] at h1
        let z₁ := M p1 z; let z₂ := M p2 z
        have hze : M f22 z₁ + M f12 z₂ = 0 := by
          simpa [show gr = p1 ≫ f22 + p2 ≫ f12 from biprod.hom_ext' _ _
            (by simp [gr, p1, p2]) (by simp [gr, p1, p2]), M, z₁, z₂] using hz0
        have hz₁g : M g11 z₁ = 0 := inj s23 <| by
          rw [map_zero]; change M f23 (M g11 z₁) = 0; rw [hc, ← hgf, ← hc]
          simpa [hc f12, show f12 ≫ g12 = 0 by rw [← comp_whiskerRight, S₁.zero,
            MonoidalPreadditive.zero_whiskerRight], hM0] using congrArg (M g12) hze
        obtain ⟨a, ha⟩ := (ex s11 z₁).mp hz₁g; refine ⟨a, ?_⟩
        change M f11 a = z₁ at ha; change M fb a = z
        have hz₂e : z₂ = -M f21 a := eq_neg_of_add_eq_zero_right <| inj s12 (by
          rw [map_zero]; change M f12 (M f21 a + z₂) = 0
          rw [map_add, hc, show f21 ≫ f12 = f11 ≫ f22 by rw [← tensorHom_def', tensorHom_def],
            ← hc, ha, hze])
        have hid (v : F.obj T) : M i1 (M p1 v) + M i2 (M p2 v) = v := by
          rw [hc, hc]; exact congrArg (· v) (show M (p1 ≫ i1) + M (p2 ≫ i2) = 𝟙 _ by
            rw [← Functor.map_add, biprod.total, F.map_id])
        rw [← hid (M fb a), ← hid z, show M p1 (M fb a) = z₁ by rw [hc]; simpa [fb, p1] using ha,
          show M p2 (M fb a) = z₂ by rw [hc]; simp [M, fb, p2, hz₂e, f21]]
      · let w := M kι k
        obtain ⟨u, hu⟩ := (ex s23 _).mp (by
          change M g23 (M g12 w) = 0; rw [hc, ← tensorHom_def, hc, kernel.condition, hM0]; rfl)
        obtain ⟨v₁, hv₁⟩ := (ModuleCat.epi_iff_surjective _).mp s11.epi_g u
        change M f23 u = M g12 w at hu; change M g11 v₁ = u at hv₁
        obtain ⟨v₂, hv₂⟩ := (ex s12 (w - M f22 v₁)).mp (by
          change M g12 (w - M f22 v₁) = 0; rw [map_sub, hc f22, hgf, ← hc, hv₁, hu, sub_self])
        change M f12 v₂ = w - M f22 v₁ at hv₂
        refine ⟨M i1 v₁ + M i2 v₂, (ModuleCat.mono_iff_injective (F.map kι)).mp inferInstance ?_⟩
        change M kι (M gb (M i1 v₁ + M i2 v₂)) = M kι k
        rw [map_add, map_add, hc, hc, hc, hc, kernel.lift_ι, biprod.inl_desc, biprod.inr_desc, hv₂]
        abel
  exact ext1_anti_abs hS₁ hS₂ hDb

private theorem ext_tensor_interchange_abs {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    [MonoidalCategory C] [MonoidalPreadditive C] (P : C → Prop)
    (hEx : ∀ {F : C}, P F → PreservesFiniteLimits (tensorLeft F) ∧
      PreservesFiniteColimits (tensorLeft F) ∧ PreservesFiniteLimits (tensorRight F) ∧
      PreservesFiniteColimits (tensorRight F))
    (hFac : ∀ {X Y : C}, P X → ∀ {p : ℕ} (α : Ext.{w} X Y (p + 1)),
      ∃ (K Q : C) (f : K ⟶ Q) (g : Q ⟶ X) (w : f ≫ g = 0)
        (hT : (ShortComplex.mk f g w).ShortExact), P K ∧ P Q ∧
        ∃ α' : Ext.{w} K Y p, hT.extClass.comp α' (add_comm 1 p) = α)
    (hAnti : ∀ {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact),
      P S₁.X₂ → P S₂.X₂ →
      [PreservesFiniteLimits (tensorRight S₂.X₃)] → [PreservesFiniteColimits (tensorRight S₂.X₃)] →
      [PreservesFiniteLimits (tensorLeft S₁.X₁)] → [PreservesFiniteColimits (tensorLeft S₁.X₁)] →
      [PreservesFiniteLimits (tensorLeft S₁.X₃)] → [PreservesFiniteColimits (tensorLeft S₁.X₃)] →
      [PreservesFiniteLimits (tensorRight S₂.X₁)] → [PreservesFiniteColimits (tensorRight S₂.X₁)] →
      (hS₁.extClass.mapExactFunctor (tensorRight S₂.X₃)).comp
          (hS₂.extClass.mapExactFunctor (tensorLeft S₁.X₁)) rfl =
        -((hS₂.extClass.mapExactFunctor (tensorLeft S₁.X₃)).comp
          (hS₁.extClass.mapExactFunctor (tensorRight S₂.X₁)) rfl))
    {p q r : ℕ} (hpq : p + q = r) (hqp : q + p = r) {X₁ Y₁ X₂ Y₂ : C} (hX₁ : P X₁) (hX₂ : P X₂)
    [PreservesFiniteLimits (tensorLeft X₁)] [PreservesFiniteColimits (tensorLeft X₁)]
    [PreservesFiniteLimits (tensorLeft Y₁)] [PreservesFiniteColimits (tensorLeft Y₁)]
    [PreservesFiniteLimits (tensorRight X₂)] [PreservesFiniteColimits (tensorRight X₂)]
    [PreservesFiniteLimits (tensorRight Y₂)] [PreservesFiniteColimits (tensorRight Y₂)]
    (α : Ext.{w} X₁ Y₁ p) (β : Ext.{w} X₂ Y₂ q) :
    (α.mapExactFunctor (tensorRight X₂)).comp (β.mapExactFunctor (tensorLeft Y₁)) hpq =
      ((-1 : ℤ) ^ (p * q)) •
        ((β.mapExactFunctor (tensorLeft X₁)).comp (α.mapExactFunctor (tensorRight Y₂)) hqp) := by
  have hd1 : ∀ {S₁ : ShortComplex C} (hS₁ : S₁.ShortExact) (_ : P S₁.X₂)
      [PreservesFiniteLimits (tensorLeft S₁.X₁)] [PreservesFiniteColimits (tensorLeft S₁.X₁)]
      [PreservesFiniteLimits (tensorLeft S₁.X₃)] [PreservesFiniteColimits (tensorLeft S₁.X₃)]
      {q : ℕ} {X₂ Y₂ : C} (_ : P X₂)
      [PreservesFiniteLimits (tensorRight X₂)] [PreservesFiniteColimits (tensorRight X₂)]
      [PreservesFiniteLimits (tensorRight Y₂)] [PreservesFiniteColimits (tensorRight Y₂)]
      (β : Ext.{w} X₂ Y₂ q),
      (hS₁.extClass.mapExactFunctor (tensorRight X₂)).comp
          (β.mapExactFunctor (tensorLeft S₁.X₁)) (add_comm 1 q) =
        ((-1 : ℤ) ^ q) • ((β.mapExactFunctor (tensorLeft S₁.X₃)).comp
          (hS₁.extClass.mapExactFunctor (tensorRight Y₂)) rfl) := by
    intro S₁ hS₁ h₁₂ _ _ _ _ q
    induction q with
    | zero =>
      intro X₂ Y₂ _ _ _ _ _ β; obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X₂ Y₂).2 β
      let τ : tensorRight X₂ ⟶ tensorRight Y₂ :=
        ⟨fun Z ↦ Z ◁ g, fun _ _ f ↦ by
          change (f ▷ X₂) ≫ (_ ◁ g) = (_ ◁ g) ≫ (f ▷ Y₂); rw [← tensorHom_def, ← tensorHom_def']⟩
      rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, pow_zero, one_zsmul]
      exact Ext.mapExactFunctor_comp_mk₀_natTransApp hS₁.extClass τ
    | succ q ih =>
      intro X₂ Y₂ hX₂ _ _ _ _ β
      obtain ⟨_, _, _, _, _, hT₂, h₂₁, h₂₂, β', rfl⟩ := hFac hX₂ β; have ⟨_, _, _, _⟩ := hEx h₂₁
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
        ← Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega), hAnti hS₁ hT₂ h₁₂ h₂₂, Ext.neg_comp,
        Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega), ih h₂₁ β', ext_comp_zsmul,
        ← Ext.comp_assoc _ _ _ (add_comm 1 q) rfl (by omega), ← neg_one_zsmul, smul_smul,
        ← pow_succ']
  induction p generalizing X₁ r with
  | zero =>
    obtain rfl : r = q := by omega
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X₁ Y₁).2 α
    let τ : tensorLeft X₁ ⟶ tensorLeft Y₁ :=
      ⟨fun Z ↦ f ▷ Z, fun _ _ g ↦ by
        change (X₁ ◁ g) ≫ (f ▷ _) = (f ▷ _) ≫ (Y₁ ◁ g); rw [← tensorHom_def', ← tensorHom_def]⟩
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, zero_mul, pow_zero, one_zsmul]
    exact (Ext.mapExactFunctor_comp_mk₀_natTransApp β τ).symm
  | succ p ih =>
    obtain ⟨_, _, _, _, _, hT₁, h₁₁, h₁₂, α', rfl⟩ := hFac hX₁ α; have ⟨_, _, _, _⟩ := hEx h₁₁
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.comp_assoc _ _ _ (add_comm 1 p) rfl (by omega), ih rfl (add_comm q p) h₁₁ α',
      ext_comp_zsmul, ← Ext.comp_assoc _ _ _ (add_comm 1 q) (add_comm q p) (by omega),
      hd1 hT₁ h₁₂ hX₂ β, ext_zsmul_comp, smul_smul, ← pow_add,
      show p * q + q = (p + 1) * q by ring, Ext.comp_assoc _ _ _ rfl (add_comm 1 p) (by omega)]

/-- **Stalkwise-Flat `Ext` Tensor Interchange**: for stalkwise-flat `X₁, X₂` and sheaves `Y₁, Y₂`
in `Sh(S_ét, Mod_Λ)` such that `X₁ ⊗ -`, `Y₁ ⊗ -`, `- ⊗ X₂`, and `- ⊗ Y₂` are exact,
`(Y₁ ◁ β) ∘ (α ▷ X₂) = (-1)^{p q} • ((α ▷ Y₂) ∘ (X₁ ◁ β))` (written diagrammatically via
`Ext.comp` as `(α ▷ X₂).comp (Y₁ ◁ β) = (-1)^{p q} • ((X₁ ◁ β).comp (α ▷ Y₂))`). -/
theorem ext_tensor_interchange {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    {p q r : ℕ} (hpq : p + q = r) (hqp : q + p = r)
    {X₁ Y₁ X₂ Y₂ : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)}
    (hX₁ : IsStalkFlat Λ X₁) (hX₂ : IsStalkFlat Λ X₂)
    [PreservesFiniteLimits (tensorLeft X₁)] [PreservesFiniteColimits (tensorLeft X₁)]
    [PreservesFiniteLimits (tensorLeft Y₁)] [PreservesFiniteColimits (tensorLeft Y₁)]
    [PreservesFiniteLimits (tensorRight X₂)] [PreservesFiniteColimits (tensorRight X₂)]
    [PreservesFiniteLimits (tensorRight Y₂)] [PreservesFiniteColimits (tensorRight Y₂)]
    (α : Ext.{u} X₁ Y₁ p) (β : Ext.{u} X₂ Y₂ q) :
    (α.mapExactFunctor (tensorRight X₂)).comp (β.mapExactFunctor (tensorLeft Y₁)) hpq =
      ((-1 : ℤ) ^ (p * q)) •
        ((β.mapExactFunctor (tensorLeft X₁)).comp (α.mapExactFunctor (tensorRight Y₂)) hqp) :=
  ext_tensor_interchange_abs (IsStalkFlat Λ)
    (fun hF ↦ ⟨preservesFiniteLimits_tensorLeft_of_isStalkFlat Λ hF,
      preservesFiniteColimits_tensorLeft_of_isStalkFlat Λ hF,
      preservesFiniteLimits_tensorRight_of_isStalkFlat Λ hF,
      preservesFiniteColimits_tensorRight_of_isStalkFlat Λ hF⟩)
    (fun {_ _} hX {_} α ↦ flat_ext_factor Λ hX α)
    (fun hS₁ hS₂ h₁₂ h₂₂ ↦ ext1_anti_stalkFlat Λ hS₁ hS₂ h₁₂ h₂₂)
    hpq hqp hX₁ hX₂ α β

end StalkFlatExtInterchange

end PaperLib
