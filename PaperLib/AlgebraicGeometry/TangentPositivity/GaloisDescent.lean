/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.GaloisCover

import PaperLib.AlgebraicGeometry.TangentPositivity.BundleSplit
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

/-!
# Descent of Projectively Trivial Vector Bundles along Finite Surjective Morphisms

This module completes the proof of the Andreatta–Wiśniewski finite-pullback descent theorem
(`AlgebraicGeometry.andreatta_wisniewski_projBundle_descent_proof`): over an algebraically closed
field $K$ of characteristic zero, if $f : Y \to X$ is a finite surjective $K$-morphism from a
smooth projective variety $Y$ onto a smooth Fano variety $X$ and $\mathcal{E}$ is a fixed-rank
vector bundle on $X$ of rank $r \ge 1$ such that $f^* \mathcal{E}$ is projectively trivial,
then $\mathcal{E}$ is projectively trivial and splits as $\mathcal{L}^{\oplus r}$ for some
invertible sheaf $\mathcal{L}$ on $X$.
-/

@[expose] public section

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

namespace AlgebraicGeometry

noncomputable section

private noncomputable def ihomPreIso' {C : Type*} [Category C] [MonoidalCategory C]
    {M N : C} [Closed M] [Closed N] (e : M ≅ N) (Z : C) :
    (ihom M).obj Z ≅ (ihom N).obj Z where
  hom := (pre e.inv).app Z
  inv := (pre e.hom).app Z
  hom_inv_id := by
    apply uncurry_injective
    simp [uncurry_pre_app, ← MonoidalCategory.comp_whiskerRight_assoc, uncurry_id_eq_ev]
  inv_hom_id := by
    apply uncurry_injective
    simp [uncurry_pre_app, ← MonoidalCategory.comp_whiskerRight_assoc, uncurry_id_eq_ev]

private lemma ratPoint_appTop_injective (K : Type u) [Field K] [IsAlgClosed K]
    (Z : Scheme.{u}) [Z.Over (Spec (.of K))] [IsIntegral Z]
    [IsProper (Z ↘ Spec (.of K))]
    (z : Spec (.of K) ⟶ Z) (hz : z ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    Function.Injective z.appTop := by
  have _ : Z.IsProperVarietyOver K := Scheme.IsProperVarietyOver.of_isProper K
  have _ : Z.IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed K Z
  have hbijΓ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K Z) :=
    Scheme.bijective_baseRingToGlobalSections_of_isProperVarietyOver K Z
  let eΓ : K ≃+* Γ(Z, ⊤) := RingEquiv.ofBijective _ hbijΓ
  let eΓSpec : Γ(Spec (.of K), ⊤) ≃+* K :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hz_base : ∀ c : K, z.appTop (eΓ c) = eΓSpec.symm c := by
    intro c
    have hc : eΓ c = (Z ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c) :=
      Scheme.Modules.baseRingToGlobalSections_apply K Z c
    have hcomp : (Z ↘ Spec (.of K)).appTop ≫ z.appTop = 𝟙 (Γ(Spec (.of K), ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, hz, Scheme.Hom.id_appTop]
    have h1 := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of K)).inv c)
    change z.appTop ((Z ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
      eΓSpec.symm c at h1
    rw [← hc] at h1
    exact h1
  intro a b hab
  apply eΓ.symm.injective
  have ha := congrArg eΓSpec (hz_base (eΓ.symm a))
  have hb := congrArg eΓSpec (hz_base (eΓ.symm b))
  simp only [eΓ.apply_symm_apply, eΓSpec.apply_symm_apply] at ha hb
  rw [← ha, ← hb, hab]

private lemma pullbackSectionsLE_top_injective_of_iso_free {K : Type u} [Field K]
    {Z : Scheme.{u}} {m : ℕ} {P : Z.Modules}
    (e : P ≅ (FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin m))).obj)
    (z : Spec (.of K) ⟶ Z) (hz_inj : Function.Injective z.appTop) :
    Function.Injective (z.pullbackSectionsLE P ⊤ ⊤ z.preimage_top.ge) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  let F : Z.Modules := (FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin m))).obj
  let s' : Γ(F, ⊤) := e.hom.app ⊤ s
  have hs'0 : z.pullbackSectionsLE F ⊤ ⊤ z.preimage_top.ge s' = 0 := by
    dsimp [s']
    rw [← z.pullbackSectionsLE_naturality P ⊤ ⊤ z.preimage_top.ge e.hom s, hs, map_zero]
  let u : 𝟙_ Z.Modules ⟶ F := (Scheme.Modules.unitHomEquivTop F).symm s'
  let oneZ : Γ(𝟙_ Z.Modules, ⊤) :=
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (X := Z) ⊤) (1 : Γ(Z, ⊤))
  let oneK : Γ(𝟙_ (Spec (.of K)).Modules, ⊤) :=
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor ⊤) (1 : Γ(Spec (.of K), ⊤))
  have hu_app : u.app ⊤ oneZ = s' := by
    have hε : oneZ = (1 : Γ(Z, ⊤)) := by
      dsimp [oneZ]; rw [Scheme.Modules.sectionsFunctor_ε]; rfl
    erw [hε, ← Scheme.Modules.unitHomEquivTop_apply F u]
    exact (Scheme.Modules.unitHomEquivTop F).apply_symm_apply s'
  let v := FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin m)) u
  let pbFreeIso : (Scheme.Modules.pullback z).obj F ≅
      (FiniteLocallyFreeSheaf.free (Spec (.of K)) (ULift.{u} (Fin m))).obj :=
    _root_.SheafOfModules.pullbackObjFreeIso z.toRingCatSheafHom (ULift.{u} (Fin m))
  have hunit_pb : z.pullbackSectionsLE (𝟙_ Z.Modules) ⊤ ⊤ z.preimage_top.ge oneZ =
      (Scheme.Modules.pullbackObjUnitIso z).inv.app ⊤ oneK := by
    apply (ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.pullbackObjUnitIso z).hom.app ⊤)).1
    have h1 := z.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ (1 : Γ(Z, ⊤))
    have h1' : (Scheme.Modules.pullbackObjUnitIso z).hom.app (z ⁻¹ᵁ ⊤)
        (z.pullbackSections (𝟙_ Z.Modules) ⊤ oneZ) =
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (z ⁻¹ᵁ ⊤))
          (1 : Γ(Spec (.of K), z ⁻¹ᵁ ⊤)) :=
      h1.trans (congrArg _ (map_one _))
    have hhom_inv : (Scheme.Modules.pullbackObjUnitIso z).hom.app ⊤
        ((Scheme.Modules.pullbackObjUnitIso z).inv.app ⊤ oneK) = oneK := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have hε1 : Functor.LaxMonoidal.ε
          (Scheme.Modules.sectionsFunctor (X := Spec (.of K)) (z ⁻¹ᵁ ⊤))
          (1 : Γ(Spec (.of K), z ⁻¹ᵁ ⊤)) = (1 : Γ(Spec (.of K), z ⁻¹ᵁ ⊤)) := by
      rw [Scheme.Modules.sectionsFunctor_ε]; rfl
    have hε2 : oneK = (1 : Γ(Spec (.of K), ⊤)) := by
      dsimp [oneK]; rw [Scheme.Modules.sectionsFunctor_ε]; rfl
    have hmap1 : (𝟙_ (Spec (.of K)).Modules).presheaf.map (homOfLE z.preimage_top.ge).op
        (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (z ⁻¹ᵁ ⊤))
          (1 : Γ(Spec (.of K), z ⁻¹ᵁ ⊤))) = oneK := by
      rw [hε1]
      change ((Spec (.of K)).presheaf.map (homOfLE z.preimage_top.ge).op)
          (1 : Γ(Spec (.of K), z ⁻¹ᵁ ⊤)) = oneK
      rw [map_one, hε2]
    calc (Scheme.Modules.pullbackObjUnitIso z).hom.app ⊤
          (z.pullbackSectionsLE (𝟙_ Z.Modules) ⊤ ⊤ z.preimage_top.ge oneZ)
      _ = (Scheme.Modules.pullbackObjUnitIso z).hom.app ⊤
            (((Scheme.Modules.pullback z).obj (𝟙_ Z.Modules)).presheaf.map
              (homOfLE z.preimage_top.ge).op (z.pullbackSections (𝟙_ Z.Modules) ⊤ oneZ)) := by
          rw [Scheme.Hom.pullbackSectionsLE_apply]
      _ = (𝟙_ (Spec (.of K)).Modules).presheaf.map (homOfLE z.preimage_top.ge).op
            ((Scheme.Modules.pullbackObjUnitIso z).hom.app (z ⁻¹ᵁ ⊤)
              (z.pullbackSections (𝟙_ Z.Modules) ⊤ oneZ)) :=
          PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso z).hom.val
            (homOfLE z.preimage_top.ge).op (z.pullbackSections (𝟙_ Z.Modules) ⊤ oneZ)
      _ = (𝟙_ (Spec (.of K)).Modules).presheaf.map (homOfLE z.preimage_top.ge).op
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (z ⁻¹ᵁ ⊤))
              (1 : Γ(Spec (.of K), z ⁻¹ᵁ ⊤))) := by rw [h1']
      _ = oneK := hmap1
      _ = (Scheme.Modules.pullbackObjUnitIso z).hom.app ⊤
            ((Scheme.Modules.pullbackObjUnitIso z).inv.app ⊤ oneK) := hhom_inv.symm
  have hmap_u : (((Scheme.Modules.pullbackObjUnitIso z).inv ≫
      (Scheme.Modules.pullback z).map u ≫ pbFreeIso.hom).app ⊤) oneK = 0 := by
    have hcomp1 : (((Scheme.Modules.pullbackObjUnitIso z).inv ≫
          (Scheme.Modules.pullback z).map u ≫ pbFreeIso.hom).app ⊤) oneK =
        pbFreeIso.hom.app ⊤ (((Scheme.Modules.pullback z).map u).app ⊤
          ((Scheme.Modules.pullbackObjUnitIso z).inv.app ⊤ oneK)) := rfl
    rw [hcomp1, ← hunit_pb,
      z.pullbackSectionsLE_naturality (𝟙_ Z.Modules) ⊤ ⊤ z.preimage_top.ge u oneZ]
    change pbFreeIso.hom.app ⊤
      (z.pullbackSectionsLE F ⊤ ⊤ z.preimage_top.ge (u.app ⊤ oneZ)) = 0
    rw [hu_app, hs'0, map_zero]
  let w : 𝟙_ (Spec (.of K)).Modules ⟶
      (FiniteLocallyFreeSheaf.free (Spec (.of K)) (ULift.{u} (Fin m))).obj :=
    (FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K))
      (ULift.{u} (Fin m))).symm (fun j ↦ z.appTop (v j))
  have hcomp_eq : (Scheme.Modules.pullbackObjUnitIso z).inv ≫
      (Scheme.Modules.pullback z).map u ≫ pbFreeIso.hom = w := by
    have hu0 : u = (FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin m))).symm v :=
      ((FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin m))).symm_apply_apply u).symm
    rw [← cancel_epi (Scheme.Modules.pullbackObjUnitIso z).hom,
      Iso.hom_inv_id_assoc, hu0, FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply,
      Functor.map_sum, Preadditive.sum_comp]
    dsimp [w]
    rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Scheme.Modules.pullback z).map
        ((𝟙_ Z.Modules).globalSectionsSmul (v j) ≫ _root_.SheafOfModules.ιFree j) ≫
        (_root_.SheafOfModules.pullbackObjFreeIso z.toRingCatSheafHom
          (ULift.{u} (Fin m))).hom =
      (Scheme.Modules.pullbackObjUnitIso z).hom ≫
        (𝟙_ (Spec (.of K)).Modules).globalSectionsSmul (z.appTop (v j)) ≫
          _root_.SheafOfModules.ιFree j
    exact Scheme.Modules.pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom
      z (v j) j
  rw [hcomp_eq] at hmap_u
  have hw0 : w = 0 := by
    let F' := (FiniteLocallyFreeSheaf.free (Spec (.of K)) (ULift.{u} (Fin m))).obj
    apply (Scheme.Modules.unitHomEquivTop F').injective
    have hw_apply : Scheme.Modules.unitHomEquivTop F' w = 0 := by
      have hεK : oneK = (1 : Γ(Spec (.of K), ⊤)) := by
        dsimp [oneK]; rw [Scheme.Modules.sectionsFunctor_ε]; rfl
      erw [Scheme.Modules.unitHomEquivTop_apply F' w, ← hεK, hmap_u]
    have h0_apply : Scheme.Modules.unitHomEquivTop F' (0 : 𝟙_ (Spec (.of K)).Modules ⟶ F') =
        0 := by
      erw [Scheme.Modules.unitHomEquivTop_apply F' (0 : 𝟙_ (Spec (.of K)).Modules ⟶ F')]
      rfl
    exact hw_apply.trans h0_apply.symm
  have hv0 : v = 0 := by
    ext j
    have hfun := congrFun (congrArg
      (FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K)) (ULift.{u} (Fin m))) hw0) j
    dsimp [w] at hfun
    rw [AddEquiv.apply_symm_apply, map_zero] at hfun
    exact hz_inj (hfun.trans (map_zero z.appTop.hom).symm)
  have hu0 : u = 0 := by
    have h1 := congrArg
      (FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin m))).symm hv0
    rw [AddEquiv.symm_apply_apply, map_zero] at h1
    exact h1
  have hs' : s' = 0 := by
    rw [← hu_app, hu0]
    rfl
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
  exact hs'.trans (map_zero (e.hom.app ⊤).hom).symm

private lemma pullbackAct_fixed_of_fixedPoint {K : Type u} [Field K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))]
    {f : Y ⟶ X}
    (S : GaloisDescentCover K X Y f) {g : S.G}
    (z : Spec (.of K) ⟶ S.Z) (hfix : z ≫ (S.σZ g).asIso.hom = z)
    (M : X.Modules) (s : Γ((Scheme.Modules.pullback S.q).obj M, ⊤)) :
    z.pullbackSectionsLE ((Scheme.Modules.pullback S.q).obj M) ⊤ ⊤ z.preimage_top.ge
        (pullbackSectionsAct S.hσZ M (.top S.σZ) g s) =
      z.pullbackSectionsLE ((Scheme.Modules.pullback S.q).obj M) ⊤ ⊤ z.preimage_top.ge s := by
  let φ := (S.σZ g⁻¹).asIso.hom
  have hfix_inv : z ≫ φ = z := by
    calc z ≫ (S.σZ g⁻¹).asIso.hom
      _ = (z ≫ (S.σZ g).asIso.hom) ≫ (S.σZ g⁻¹).asIso.hom := by rw [hfix]
      _ = z ≫ ((S.σZ g).asIso.hom ≫ (S.σZ g⁻¹).asIso.hom) := Category.assoc _ _ _
      _ = z ≫ (S.σZ (g⁻¹ * g)).asIso.hom := by rw [map_mul, Aut.mul_asIso, Iso.trans_hom]
      _ = z := by rw [inv_mul_cancel, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
  let P := (Scheme.Modules.pullback S.q).obj M
  rw [pullbackSectionsAct_apply,
    ← z.pullbackSectionsLE_naturality ((Scheme.Modules.pullback φ).obj P) ⊤ ⊤
      z.preimage_top.ge (pullbackActIso S.hσZ M g).hom]
  have hcomp_sec := (Scheme.Hom.pullbackSectionsLE_comp φ P ⊤ z ⊤
    (Scheme.Opens.IsInvariant.top S.σZ |>.preimage_eq g⁻¹).ge z.preimage_top.ge s).symm
  dsimp only [φ] at hcomp_sec
  rw [hcomp_sec, ← ConcreteCategory.comp_apply,
    ← Scheme.Modules.Hom.comp_app]
  have hcoh : (Scheme.Modules.pullbackComp z φ).inv.app P ≫
      (Scheme.Modules.pullback z).map (pullbackActIso S.hσZ M g).hom =
      (Scheme.Modules.pullbackCongr hfix_inv).hom.app P := by
    rw [pullbackActIso_hom, Functor.map_comp,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc
        z φ S.q M,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app
        z (S.hσZ g⁻¹) M]
    rw [← cancel_mono ((Scheme.Modules.pullbackComp z S.q).hom.app M),
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hfix_inv S.q M]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, eqToHom_trans]
  rw [hcoh]
  exact z.pullbackSectionsLE_congr (g := z ≫ φ) P ⊤ ⊤ _ hfix_inv s

private lemma endo_pullback_iso_free {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [Y.IsSmoothProjectiveVarietyOver K]
    {f : Y ⟶ X} {r : ℕ} (hr : 1 ≤ r) (E : FixedRank X r)
    (hTriv : ((FixedRank.pullback f).obj E).IsProjectivelyTrivial)
    {Z : Scheme.{u}} (zToY : Z ⟶ Y) (q : Z ⟶ X) (hzToYf : zToY ≫ f = q) :
    Nonempty ((Scheme.Modules.pullback q).obj (endo E).obj.obj ≅
      (FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin (r * r)))).obj) := by
  obtain ⟨L, ⟨eY⟩⟩ := exists_lineSum_iso_of_isProjectivelyTrivial K Y r hr
    ((FixedRank.pullback f).obj E) hTriv
  obtain ⟨eEndoL⟩ := endo_lineSum_iso_free L r
  let M : X.Modules := E.obj.obj
  let LSum := FixedRank.lineSum L r
  have _ : M.IsLocallyFree := E.obj.property.1
  have _ : M.IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := M
    have : F.IsFinitePresentation := E.obj.property.2
    inferInstanceAs F.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) M) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree M
  have _ : LSum.obj.obj.IsLocallyFree := LSum.obj.property.1
  have _ : LSum.obj.obj.IsFiniteType :=
    let F : _root_.SheafOfModules Y.ringCatSheaf := LSum.obj.obj
    have : F.IsFinitePresentation := LSum.obj.property.2
    inferInstanceAs F.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := Y.Modules) LSum.obj.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree LSum.obj.obj
  let e1 : (Scheme.Modules.pullback q).obj (endo E).obj.obj ≅
      (ihom ((Scheme.Modules.pullback q).obj M)).obj ((Scheme.Modules.pullback q).obj M) :=
    (Scheme.Modules.pullback q).mapIso
        (eqToIso (endo_obj_obj E) ≪≫
          ((asIso (TauCeti.dualTensorIhom (C := X.Modules) M)).app M)) ≪≫
      ((FiniteLocallyFreeSheaf.pullbackIhomIso E.obj q).app M)
  let eM : (Scheme.Modules.pullback q).obj M ≅
      (Scheme.Modules.pullback zToY).obj LSum.obj.obj :=
    ((Scheme.Modules.pullbackCongr hzToYf.symm).app M) ≪≫
      ((Scheme.Modules.pullbackComp zToY f).symm.app M) ≪≫
      (Scheme.Modules.pullback zToY).mapIso
        (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj f E.obj).symm.trans
          (congrArg (fun N : FiniteLocallyFreeSheaf Y ↦ N.obj)
            (FixedRank.pullback_obj_obj f E).symm)) ≪≫
          ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
            ((FixedRank.toFiniteLocallyFree Y r).mapIso eY)))
  let e2 : (ihom ((Scheme.Modules.pullback q).obj M)).obj ((Scheme.Modules.pullback q).obj M) ≅
      (ihom ((Scheme.Modules.pullback zToY).obj LSum.obj.obj)).obj
        ((Scheme.Modules.pullback zToY).obj LSum.obj.obj) :=
    ihomPreIso' eM _ ≪≫ (ihom _).mapIso eM
  let e3 : (ihom ((Scheme.Modules.pullback zToY).obj LSum.obj.obj)).obj
        ((Scheme.Modules.pullback zToY).obj LSum.obj.obj) ≅
      (Scheme.Modules.pullback zToY).obj (endo LSum).obj.obj :=
    ((FiniteLocallyFreeSheaf.pullbackIhomIso LSum.obj zToY).app LSum.obj.obj).symm ≪≫
      (Scheme.Modules.pullback zToY).mapIso
        (((asIso (TauCeti.dualTensorIhom (C := Y.Modules) LSum.obj.obj)).app
          LSum.obj.obj).symm ≪≫
          eqToIso (endo_obj_obj LSum).symm)
  let e4 : (Scheme.Modules.pullback zToY).obj (endo LSum).obj.obj ≅
      (FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin (r * r)))).obj :=
    (Scheme.Modules.pullback zToY).mapIso
        (((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
          ((FixedRank.toFiniteLocallyFree Y (r * r)).mapIso eEndoL)) ≪≫
          eqToIso (congrArg (fun N : FiniteLocallyFreeSheaf Y ↦ N.obj)
            (FixedRank.free_obj Y (r * r))) ≪≫
          eqToIso (FiniteLocallyFreeSheaf.free_obj Y (ULift.{u} (Fin (r * r))))) ≪≫
      _root_.SheafOfModules.pullbackObjFreeIso zToY.toRingCatSheafHom (ULift.{u} (Fin (r * r)))
  exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩

private lemma lift_ratPoint_to_galoisCover {K : Type u} [Field K]
    [IsAlgClosed K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))]
    {f : Y ⟶ X}
    (S : GaloisDescentCover K X Y f)
    (x : Spec (.of K) ⟶ X) (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    ∃ z₀ : Spec (.of K) ⟶ S.Z, z₀ ≫ S.q = x := by
  obtain ⟨pt0⟩ := (inferInstance : Nonempty (Spec (.of K)))
  obtain ⟨U, hxU, _, hU, hV, hinj, _⟩ := S.hbasis_Z (x.base pt0) ⊤ trivial
  have hsubSpec : Subsingleton (Spec (.of K)) :=
    ⟨fun a b ↦ PrimeSpectrum.ext
      (((Ideal.eq_bot_or_top a.asIdeal).resolve_right a.isPrime.ne_top).trans
        ((Ideal.eq_bot_or_top b.asIdeal).resolve_right b.isPrime.ne_top).symm)⟩
  have htopU : ⊤ ≤ x ⁻¹ᵁ U := fun u _ ↦ by
    change x.base u ∈ U
    rw [Subsingleton.elim u pt0]
    exact hxU
  let A := Γ(X, U)
  let B := Γ(S.Z, S.q ⁻¹ᵁ U)
  let _ : Algebra A B := (S.q.app U).hom.toAlgebra
  have _ : Module.Finite A B := IsFinite.finite_app S.q U hU
  have _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have _ : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  let ψA_hom : CommRingCat.of A ⟶ CommRingCat.of K :=
    x.appLE U ⊤ htopU ≫ (Scheme.ΓSpecIso (.of K)).hom
  let ψA : A →+* K := ψA_hom.hom
  have hUtop : U ≤ (X ↘ Spec (.of K)) ⁻¹ᵁ ⊤ :=
    le_top.trans_eq (Scheme.Hom.preimage_top _).symm
  let φK : K →+* A :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U hUtop).hom
  have hsec : ψA.comp φK = RingHom.id K := by
    have hcomp_hom :
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ U hUtop ≫
          x.appLE U ⊤ htopU ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 (CommRingCat.of K) := by
      have h1 : (X ↘ Spec (.of K)).appLE ⊤ U hUtop ≫ x.appLE U ⊤ htopU =
          (x ≫ (X ↘ Spec (.of K))).appLE ⊤ ⊤ (htopU.trans (Set.preimage_mono hUtop)) :=
        Scheme.Hom.appLE_comp_appLE x (X ↘ Spec (.of K)) ⊤ U ⊤ hUtop htopU
      have hcongr : ∀ {g : Spec (.of K) ⟶ Spec (.of K)} (hg : g = 𝟙 (Spec (.of K)))
          (hle : (⊤ : (Spec (.of K)).Opens) ≤ g ⁻¹ᵁ ⊤),
          g.appLE ⊤ ⊤ hle = 𝟙 Γ(Spec (.of K), ⊤) := fun hg hle ↦ by
        subst hg
        have hhom : homOfLE hle = 𝟙 ⊤ := Subsingleton.elim _ _
        erw [Scheme.Hom.appLE, Scheme.Hom.id_app, hhom, op_id,
          (Spec (.of K)).presheaf.map_id, Category.comp_id]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (Scheme.ΓSpecIso (.of K)).inv,
        h1, hcongr hx _, Category.comp_id, Iso.inv_hom_id]
    ext c
    exact ConcreteCategory.congr_hom hcomp_hom c
  have hψA_surj : Function.Surjective ψA := fun c ↦
    ⟨φK c, RingHom.congr_fun hsec c⟩
  let P : Ideal A := RingHom.ker ψA
  have _ : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ψA hψA_surj
  obtain ⟨⟨Q, hQp, hQP⟩⟩ := P.nonempty_primesOver (S := B)
  have _ : (Ideal.under A Q).IsMaximal := hQP.over ▸ (inferInstance : P.IsMaximal)
  have _ : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) (S := B) Q inferInstance
  let F := B ⧸ Q
  let _ : Field F := Ideal.Quotient.field Q
  let eQuot : (A ⧸ P) →+* F :=
    Ideal.quotientMap Q (algebraMap A B) (le_of_eq hQP.over)
  let _ : Algebra K F := ((eQuot.comp (Ideal.Quotient.mk P)).comp φK).toAlgebra
  have hKF_int : Algebra.IsIntegral K F := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp_mon, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p.map ψA, hp_mon.map ψA, ?_⟩
    have hcomp : RingHom.comp (algebraMap K F) ψA =
        RingHom.comp (Ideal.Quotient.mk Q) (algebraMap A B) := by
      ext a
      have hAP : φK (ψA a) - a ∈ P := by
        change ψA (φK (ψA a) - a) = 0
        have hsec_a := RingHom.congr_fun hsec (ψA a)
        dsimp at hsec_a
        rw [map_sub, hsec_a, sub_self]
      have hQ_sub : algebraMap A B (φK (ψA a)) - algebraMap A B a ∈ Q := by
        rw [← map_sub]
        have hAP' : φK (ψA a) - a ∈ Q.comap (algebraMap A B) := by
          simpa [P, Ideal.under] using (hQP.over ▸ hAP : φK (ψA a) - a ∈ Ideal.under A Q)
        exact hAP'
      change Ideal.Quotient.mk Q (algebraMap A B (φK (ψA a))) =
        Ideal.Quotient.mk Q (algebraMap A B a)
      exact Ideal.Quotient.eq.mpr hQ_sub
    rw [Polynomial.eval₂_map, hcomp,
      ← Polynomial.hom_eval₂ p (algebraMap A B) (Ideal.Quotient.mk Q) b,
      hp_eval, map_zero]
  let eKF : K ≃+* F :=
    RingEquiv.ofBijective (algebraMap K F) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ψB : B →+* K := eKF.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hψB_comp : ψB.comp (S.q.app U).hom = ψA := by
    ext a
    have hq_eq : Ideal.Quotient.mk Q (algebraMap A B a) =
        eQuot (Ideal.Quotient.mk P a) := rfl
    have hAP_eq : Ideal.Quotient.mk P a = Ideal.Quotient.mk P (φK (ψA a)) := by
      refine Ideal.Quotient.eq.mpr ?_
      change a - φK (ψA a) ∈ P
      have hsec_a := RingHom.congr_fun hsec (ψA a)
      dsimp at hsec_a
      rw [RingHom.mem_ker, map_sub, hsec_a, sub_self]
    change eKF.symm (Ideal.Quotient.mk Q (algebraMap A B a)) = ψA a
    rw [hq_eq, hAP_eq]
    change eKF.symm (eKF (ψA a)) = ψA a
    exact eKF.symm_apply_apply (ψA a)
  refine ⟨Spec.map (CommRingCat.ofHom ψB) ≫ hV.fromSpec, ?_⟩
  rw [Category.assoc,
    ← hU.SpecMap_appLE_fromSpec S.q hV le_rfl,
    ← Spec.map_comp_assoc]
  have hS_app : S.q.appLE U (S.q ⁻¹ᵁ U) le_rfl ≫ CommRingCat.ofHom ψB = ψA_hom := by
    ext a
    have h1 := RingHom.congr_fun hψB_comp a
    have hid : homOfLE (le_rfl : S.q ⁻¹ᵁ U ≤ S.q ⁻¹ᵁ U) = 𝟙 _ := rfl
    change ψB (((S.q.app U ≫ S.Z.presheaf.map (homOfLE le_rfl).op)).hom a) = ψA a
    rw [hid, op_id, S.Z.presheaf.map_id, Category.comp_id]
    exact h1
  rw [hS_app]
  dsimp only [ψA_hom]
  rw [Spec.map_comp, Category.assoc,
    hU.SpecMap_appLE_fromSpec x (isAffineOpen_top (Spec (.of K))) htopU,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc,
    Iso.inv_hom_id, Spec.map_id, Category.id_comp]

private def pullbackActEnd {K : Type u} [Field K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))]
    {f : Y ⟶ X}
    (S : GaloisDescentCover K X Y f) (M : X.Modules) :
    S.G →* AddMonoid.End Γ((Scheme.Modules.pullback S.q).obj M, ⊤) where
  toFun g := pullbackSectionsAct S.hσZ M (Scheme.Opens.IsInvariant.top S.σZ) g
  map_one' := AddMonoidHom.ext fun s ↦
    pullbackSectionsAct_one S.hσZ M (Scheme.Opens.IsInvariant.top S.σZ) s
  map_mul' g h := AddMonoidHom.ext fun s ↦
    pullbackSectionsAct_mul S.hσZ M (Scheme.Opens.IsInvariant.top S.σZ) g h s

private def unitHomTopZ (Z : Scheme.{u}) (M : Z.Modules) :
    (𝟙_ Z.Modules ⟶ M) ≃ Γ(M, ⊤) :=
  Scheme.Modules.unitHomEquivTop M

private lemma unitHomTopZ_apply (Z : Scheme.{u}) (M : Z.Modules) (f : 𝟙_ Z.Modules ⟶ M) :
    unitHomTopZ Z M f = f.app ⊤ (1 : Γ(Z, ⊤)) :=
  Scheme.Modules.unitHomEquivTop_apply M f

private lemma unitHomTopZ_add (Z : Scheme.{u}) (M : Z.Modules) (f g : 𝟙_ Z.Modules ⟶ M) :
    unitHomTopZ Z M (f + g) = unitHomTopZ Z M f + unitHomTopZ Z M g :=
  (unitHomTopZ_apply Z M (f + g)).trans
    ((unitHomTopZ_apply Z M f).symm ▸ (unitHomTopZ_apply Z M g).symm ▸ rfl)

private lemma unitHomTopZ_comp (Z : Scheme.{u}) {M N : Z.Modules}
    (f : 𝟙_ Z.Modules ⟶ M) (p : M ⟶ N) :
    unitHomTopZ Z N (f ≫ p) = p.app ⊤ (unitHomTopZ Z M f) :=
  Scheme.Modules.unitHomEquivTop_comp _ f p

private def freeGlobalSectionsLinearEquiv {K : Type u} [Field K]
    (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
    (hbijΓZ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K Z)) (m : ℕ) :
    Γ((FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin m))).obj, ⊤) ≃ₗ[K]
      (ULift.{u} (Fin m) → K) :=
  let eΓZ : K ≃+* Γ(Z, ⊤) := RingEquiv.ofBijective _ hbijΓZ
  let F_Z : Z.Modules := (FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin m))).obj
  { toFun := fun s i ↦ eΓZ.symm (FiniteLocallyFreeSheaf.unitHomFreeEquiv Z
      (ULift.{u} (Fin m)) ((unitHomTopZ Z F_Z).symm s) i)
    invFun := fun v ↦ (unitHomTopZ Z F_Z)
      ((FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin m))).symm
        (fun i ↦ eΓZ (v i)))
    left_inv := fun s ↦ by
      dsimp only
      have heq : (fun i ↦ eΓZ (eΓZ.symm (FiniteLocallyFreeSheaf.unitHomFreeEquiv Z
          (ULift.{u} (Fin m)) ((unitHomTopZ Z F_Z).symm s) i))) =
          FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin m))
            ((unitHomTopZ Z F_Z).symm s) := by
        ext i; exact eΓZ.apply_symm_apply _
      rw [heq, AddEquiv.symm_apply_apply, Equiv.apply_symm_apply]
    right_inv := fun v ↦ by
      dsimp only
      ext i
      rw [Equiv.symm_apply_apply (unitHomTopZ Z F_Z), AddEquiv.apply_symm_apply]
      exact eΓZ.symm_apply_apply (v i)
    map_add' := fun s₁ s₂ ↦ by
      ext i
      have hadd : (unitHomTopZ Z F_Z).symm (s₁ + s₂) =
          (unitHomTopZ Z F_Z).symm s₁ + (unitHomTopZ Z F_Z).symm s₂ := by
        apply (unitHomTopZ Z F_Z).injective
        rw [Equiv.apply_symm_apply, unitHomTopZ_add, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      rw [hadd, map_add, Pi.add_apply, map_add]; rfl
    map_smul' := fun c s ↦ by
      ext i
      have hsm : (unitHomTopZ Z F_Z).symm (c • s) =
          (𝟙_ Z.Modules).globalSectionsSmul (eΓZ c) ≫ (unitHomTopZ Z F_Z).symm s := by
        apply (unitHomTopZ Z F_Z).injective
        rw [Equiv.apply_symm_apply]
        have hnat : (𝟙_ Z.Modules).globalSectionsSmul (eΓZ c) ≫ (unitHomTopZ Z F_Z).symm s =
            (unitHomTopZ Z F_Z).symm s ≫ F_Z.globalSectionsSmul (eΓZ c) :=
          Scheme.Modules.globalSectionsSmul_naturality ((unitHomTopZ Z F_Z).symm s) (eΓZ c)
        rw [hnat, unitHomTopZ_comp, Equiv.apply_symm_apply]
        have h_app := ConcreteCategory.congr_hom
          (Scheme.Modules.globalSectionsSmul_app F_Z (eΓZ c) ⊤) s
        change c • s = ((Scheme.Modules.globalSectionsSmul F_Z (eΓZ c)).app ⊤) s
        rw [h_app, Scheme.Modules.base_smul_globalSections]
        change eΓZ c • s = (Z.presheaf.map (⊤ : Z.Opens).leTop.op (eΓZ c)) • s
        have hmap : Z.presheaf.map (⊤ : Z.Opens).leTop.op (eΓZ c) = eΓZ c := by
          rw [show (⊤ : Z.Opens).leTop = 𝟙 ⊤ from rfl, op_id, Z.presheaf.map_id]; rfl
        rw [hmap]
      rw [RingHom.id_apply, hsm,
        FiniteLocallyFreeSheaf.unitHomFreeEquiv_globalSectionsSmul_comp, Pi.smul_apply,
        smul_eq_mul, map_mul, eΓZ.symm_apply_apply, Pi.smul_apply, smul_eq_mul] }

private lemma finrank_endo_of_trivial_act {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))]
    [X.IsSmoothProjectiveVarietyOver K]
    {f : Y ⟶ X}
    (S : GaloisDescentCover K X Y f) {r : ℕ} (E : FixedRank X r)
    (eEndoZ : (Scheme.Modules.pullback S.q).obj (endo E).obj.obj ≅
      (FiniteLocallyFreeSheaf.free S.Z (ULift.{u} (Fin (r * r)))).obj)
    (hact_triv : ∀ (g : S.G) (s : Γ((Scheme.Modules.pullback S.q).obj (endo E).obj.obj, ⊤)),
      pullbackSectionsAct S.hσZ (endo E).obj.obj
        (Scheme.Opens.IsInvariant.top S.σZ) g s = s) :
    Module.finrank K Γ((endo E).obj.obj, ⊤) = r * r := by
  let M : X.Modules := (endo E).obj.obj
  let P : S.Z.Modules := (Scheme.Modules.pullback S.q).obj M
  have _ : M.IsQuasicoherent := ((toQuasicoherent X).obj (endo E).obj).property
  have _ : IsProper (S.Z ↘ Spec (.of K)) := by
    rw [← comp_over S.q (Spec (.of K))]; infer_instance
  have _ : LocallyOfFiniteType (S.Z ↘ Spec (.of K)) := by
    rw [← comp_over S.q (Spec (.of K))]; infer_instance
  let eInv : Γ(M, ⊤) ≃ₗ[K] ↥(invariantPullbackSectionsSubmodule (K := K) S.hσZ M) :=
    invariantGlobalSectionsLinearEquiv (K := K) S.hσZ S.hbasis_Z M
  let eSubTop : ↥(invariantPullbackSectionsSubmodule (K := K) S.hσZ M) ≃ₗ[K] Γ(P, ⊤) :=
    { toFun := fun s ↦ s.1
      invFun := fun s ↦ ⟨s, fun g ↦ hact_triv g s⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbijΓZ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K S.Z) := by
    have _ : S.Z.IsProperVarietyOver K := Scheme.IsProperVarietyOver.of_isProper K
    have _ : S.Z.IsGeometricallyIntegralVarietyOver K :=
      Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed K S.Z
    exact Scheme.bijective_baseRingToGlobalSections_of_isProperVarietyOver K S.Z
  let F_Z := (FiniteLocallyFreeSheaf.free S.Z (ULift.{u} (Fin (r * r)))).obj
  let ePF_lin : Γ(P, ⊤) ≃ₗ[K] Γ(F_Z, ⊤) :=
    { toAddEquiv := (Scheme.Modules.sectionsLinearEquiv eEndoZ ⊤).toAddEquiv
      map_smul' := fun c s ↦ by
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections]
        exact (Scheme.Modules.sectionsLinearEquiv eEndoZ ⊤).map_smul _ s }
  let ψFZ := freeGlobalSectionsLinearEquiv S.Z hbijΓZ (r * r)
  rw [eInv.finrank_eq, eSubTop.finrank_eq, ePF_lin.finrank_eq, ψFZ.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_ulift, Fintype.card_fin]

private lemma pullbackSectionsLE_top_injective_of_hbasis {K : Type u} [Field K] [CharZero K]
    {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    {q : Z ⟶ X} [q.IsOver (Spec (.of K))] {G : Type u} [Group G] [Finite G]
    {σ : G →* Aut Z} (hσ : ∀ g : G, (σ g).asIso.hom ≫ q = q)
    (hbasis : ∀ (x : X) (O : X.Opens), x ∈ O →
      ∃ U : X.Opens, x ∈ U ∧ U ≤ O ∧ IsAffineOpen U ∧ IsAffineOpen (q ⁻¹ᵁ U) ∧
        Function.Injective (q.app U).hom ∧
        (∀ b : Γ(Z, q ⁻¹ᵁ U),
          (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσ U)
            ∀ g : G, g • b = b) → b ∈ Set.range (q.app U).hom))
    (M : X.Modules) [M.IsQuasicoherent] :
    Function.Injective (q.pullbackSectionsLE M ⊤ ⊤ q.preimage_top.ge) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.section_ext
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) ⊤ s 0 fun x _ ↦ ?_
  obtain ⟨U, hxU, _, hU, hV, hinj, hrange⟩ := hbasis x ⊤ trivial
  let _ := Fintype.ofFinite G
  let hV_inv := preimage_isInvariant_of_comp_eq hσ U
  let _ := Scheme.sectionsMulSemiringAction σ hV_inv
  let A := Γ(X, U)
  let B := Γ(Z, q ⁻¹ᵁ U)
  let _ : Algebra A B := (q.app U).hom.toAlgebra
  let _ : Algebra K A := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let _ : Algebra K B := ((Z.baseRingToStructurePresheaf K).app (op (q ⁻¹ᵁ U))).hom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change ((Z.baseRingToStructurePresheaf K).app (op (q ⁻¹ᵁ U))).hom c =
      (q.app U).hom (((X.baseRingToStructurePresheaf K).app (op U)).hom c)
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, Scheme.Hom.app_eq_appLE]
    have hcomp_appLE : ∀ {f : Z ⟶ Spec (.of K)} (hf : f = Z ↘ Spec (.of K)),
        f.appLE ⊤ (q ⁻¹ᵁ U)
            (by subst hf; exact le_top.trans_eq (Scheme.Hom.preimage_top _).symm) =
          (Z ↘ Spec (.of K)).appLE ⊤ (q ⁻¹ᵁ U)
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) := fun hf ↦ by subst hf; rfl
    have h_eq : (Scheme.ΓSpecIso (.of K)).inv ≫
          (Z ↘ Spec (.of K)).appLE ⊤ (q ⁻¹ᵁ U)
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) =
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ U (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫
          q.appLE U (q ⁻¹ᵁ U) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE]
      congr 1
      exact (hcomp_appLE (comp_over q (Spec (.of K)))).symm
    exact congrArg (fun φ : CommRingCat.of K ⟶ Γ(Z, q ⁻¹ᵁ U) ↦ φ.hom c) h_eq
  have hfix_base : ∀ (g : G) (a : A),
      g • algebraMap A B a = algebraMap A B a := fun g a ↦ by
    change g • ((q.app U).hom a) = (q.app U).hom a
    rw [Scheme.sectionsMulSemiringAction_smul_def, Scheme.Hom.app_eq_appLE,
      ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    have heq_f : ∀ {f : Z ⟶ X} (hf : f = q),
        (f.appLE U (q ⁻¹ᵁ U) (by subst hf; exact le_rfl)).hom a =
          (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom a := fun hf ↦ by subst hf; rfl
    exact heq_f (hσ g⁻¹)
  let invCard : K := ((Fintype.card G : ℕ) : K)⁻¹
  have hcard0 : ((Fintype.card G : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : ∀ b : B, invCard • ∑ g : G, g • b ∈ Set.range (q.app U).hom := fun b ↦ by
    refine hrange _ fun h ↦ ?_
    have hinv_smul : invCard • (∑ g : G, g • b) =
        algebraMap K B invCard * ∑ g : G, g • b :=
      Algebra.smul_def invCard _
    have hfix_K : h • algebraMap K B invCard = algebraMap K B invCard := by
      rw [IsScalarTower.algebraMap_apply K A B invCard]
      exact hfix_base h _
    have hsum : h • (∑ g : G, g • b) = ∑ g : G, g • b := by
      rw [Finset.smul_sum]
      refine Finset.sum_equiv (Equiv.mulLeft h) (by simp) fun g _ ↦ ?_
      change h • (g • b) = (h * g) • b
      rw [mul_smul]
    rw [hinv_smul, smul_mul', hfix_K, hsum]
  let rFun : B → A := fun b ↦ Classical.choose (havg b)
  have hr_spec : ∀ b : B, algebraMap A B (rFun b) = invCard • ∑ g : G, g • b :=
    fun b ↦ Classical.choose_spec (havg b)
  have hinj_alg : Function.Injective (algebraMap A B) := hinj
  let r : B →ₗ[A] A :=
    { toFun := rFun
      map_add' := fun x y ↦ hinj_alg <| by
        rw [map_add, hr_spec, hr_spec, hr_spec]
        simp only [smul_add, Finset.sum_add_distrib]
      map_smul' := fun a b ↦ hinj_alg <| by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hr_spec, hr_spec]
        have hsm : ∑ g : G, g • (a • b) = algebraMap A B a * ∑ g : G, g • b := by
          simp only [Algebra.smul_def, smul_mul', hfix_base, Finset.mul_sum]
        rw [hsm, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc] }
  let ψ : TensorProduct A B Γ(M, U) →ₗ[A] Γ(M, U) := TensorProduct.lift
    { toFun := fun b ↦ r b • LinearMap.id
      map_add' := fun b₁ b₂ ↦ by ext m; simp [map_add, add_smul]
      map_smul' := fun a b ↦ by ext m; simp [map_smul, mul_smul] }
  have hψ_one : ∀ t : Γ(M, U), ψ ((1 : B) ⊗ₜ[A] t) = t := fun t ↦ by
    have hr1 : r 1 = 1 := hinj_alg <| by
      change algebraMap A B (rFun 1) = algebraMap A B 1
      rw [hr_spec 1, map_one]
      simp only [smul_one, Finset.sum_const, Finset.card_univ, Algebra.smul_def, mul_one]
      rw [show algebraMap ℕ B (Fintype.card G) =
          algebraMap K B ((Fintype.card G : ℕ) : K) by simp [map_natCast], ← map_mul]
      exact (congrArg (algebraMap K B) (inv_mul_cancel₀ hcard0)).trans (map_one _)
    change r 1 • t = t
    rw [hr1, one_smul]
  let sU : Γ(M, U) := M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s
  have hpbU : q.pullbackSections M U sU = 0 := by
    have hres_eq : ((Scheme.Modules.pullback q).obj M).presheaf.map
          (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op
          (q.pullbackSectionsLE M ⊤ ⊤ q.preimage_top.ge s) =
        q.pullbackSections M U sU := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← op_comp]
      have hhom : homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤) ≫ homOfLE q.preimage_top.ge =
          (TopologicalSpace.Opens.map q.base).map (homOfLE (le_top : U ≤ ⊤)) :=
        Subsingleton.elim _ _
      rw [hhom, Scheme.Hom.pullbackSections_restrict]
    rw [← hres_eq, hs, map_zero]
  have hsU : sU = 0 := by
    let eqP : TensorProduct A B Γ(M, U) ≃ₗ[B]
        Γ((Scheme.Modules.pullback q).obj M, q ⁻¹ᵁ U) :=
      q.pullbackSectionsEquiv M hU hV
    have h1 : eqP ((1 : B) ⊗ₜ[A] sU) = q.pullbackSections M U sU :=
      q.pullbackSectionsEquiv_one_tmul M hU hV sU
    have htm : (1 : B) ⊗ₜ[A] sU = 0 :=
      eqP.injective (h1.trans (hpbU.trans (map_zero _).symm))
    rw [← hψ_one sU, htm, map_zero]
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (le_top : U ≤ ⊤)) x hxU s,
    show M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = sU from rfl, hsU,
    map_zero, map_zero]

private lemma endo_pullback_ratPoint_injective {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.Over (Spec (.of K))]
    [X.IsSmoothProjectiveVarietyOver K]
    {f : Y ⟶ X}
    (S : GaloisDescentCover K X Y f) {r : ℕ} (E : FixedRank X r)
    (eEndoZ : (Scheme.Modules.pullback S.q).obj (endo E).obj.obj ≅
      (FiniteLocallyFreeSheaf.free S.Z (ULift.{u} (Fin (r * r)))).obj)
    (x : Spec (.of K) ⟶ X) (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (_hact_triv : ∀ (g : S.G) (s : Γ((Scheme.Modules.pullback S.q).obj (endo E).obj.obj, ⊤)),
      pullbackSectionsAct S.hσZ (endo E).obj.obj
        (Scheme.Opens.IsInvariant.top S.σZ) g s = s)
    (φ : CategoryTheory.End E.obj.obj)
    (hpbφ : (Scheme.Modules.pullback x).map φ.asHom = 0) :
    φ = 0 := by
  let M : X.Modules := (endo E).obj.obj
  let P : S.Z.Modules := (Scheme.Modules.pullback S.q).obj M
  have _ : M.IsQuasicoherent := ((toQuasicoherent X).obj (endo E).obj).property
  have _ : IsProper (S.Z ↘ Spec (.of K)) := by
    rw [← comp_over S.q (Spec (.of K))]; infer_instance
  obtain ⟨z₀, hz₀⟩ := lift_ratPoint_to_galoisCover S x hx
  have hz₀_over : z₀ ≫ (S.Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [← comp_over S.q (Spec (.of K)), ← Category.assoc, hz₀, hx]
  have hz₀_sec_inj :
      Function.Injective (z₀.pullbackSectionsLE P ⊤ ⊤ z₀.preimage_top.ge) :=
    pullbackSectionsLE_top_injective_of_iso_free eEndoZ z₀
      (ratPoint_appTop_injective K S.Z z₀ hz₀_over)
  let E₀ : X.Modules := E.obj.obj
  have _ : E₀.IsLocallyFree := E.obj.property.1
  have _ : E₀.IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := E₀
    have : F.IsFinitePresentation := E.obj.property.2
    inferInstanceAs F.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) E₀) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree E₀
  let eEndoIhom : (ihom E₀).obj E₀ ≅ M :=
    ((asIso (TauCeti.dualTensorIhom (C := X.Modules) E₀)).app E₀).symm ≪≫
      eqToIso (endo_obj_obj E).symm
  let cφ : 𝟙_ X.Modules ⟶ (ihom E₀).obj E₀ := curry ((ρ_ E₀).hom ≫ φ.asHom)
  have hpbc : (Scheme.Modules.pullback x).map cφ = 0 := by
    let _ : MonoidalPreadditive (Spec (.of K)).Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive (Spec (.of K)).sheaf
    have _ := FiniteLocallyFreeSheaf.isIso_pullbackIhomComparison E.obj x
    have _ : IsIso ((TauCeti.AlgebraicGeometry.pullbackIhomComparison E₀ x).app E₀) :=
      inferInstance
    have hinvδ :
        ((Scheme.Modules.pullback x).obj E₀ ◁ (Scheme.Modules.pullback x).map cφ) ≫
        inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback x) E₀ ((ihom E₀).obj E₀)) =
        inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback x) E₀ (𝟙_ X.Modules)) ≫
        (Scheme.Modules.pullback x).map (E₀ ◁ cφ) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
        ← Functor.OplaxMonoidal.δ_natural_right]
    have hev0 : (Scheme.Modules.pullback x).map (E₀ ◁ cφ) ≫
        (Scheme.Modules.pullback x).map ((ihom.ev E₀).app E₀) = 0 := by
      rw [← Functor.map_comp, ← uncurry_eq, uncurry_curry, Functor.map_comp, hpbφ, comp_zero]
    have hcomp : ((Scheme.Modules.pullback x).obj E₀ ◁
          ((Scheme.Modules.pullbackObjUnitIso x).inv ≫
            (Scheme.Modules.pullback x).map cφ)) ≫
        ((Scheme.Modules.pullback x).obj E₀ ◁
          (TauCeti.AlgebraicGeometry.pullbackIhomComparison E₀ x).app E₀) ≫
        (ihom.ev ((Scheme.Modules.pullback x).obj E₀)).app
          ((Scheme.Modules.pullback x).obj E₀) = 0 := by
      rw [TauCeti.AlgebraicGeometry.whiskerLeft_pullbackIhomComparison_app_comp_ev,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hinvδ, hev0,
        comp_zero, comp_zero]
    have hη0 : (Scheme.Modules.pullbackObjUnitIso x).inv ≫
        (Scheme.Modules.pullback x).map cφ ≫
        (TauCeti.AlgebraicGeometry.pullbackIhomComparison E₀ x).app E₀ = 0 := by
      apply uncurry_injective
      rw [uncurry_eq, ← Category.assoc ((Scheme.Modules.pullbackObjUnitIso x).inv),
        MonoidalCategory.whiskerLeft_comp, Category.assoc, hcomp, uncurry_eq,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    have h1 : (Scheme.Modules.pullback x).map cφ ≫
        (TauCeti.AlgebraicGeometry.pullbackIhomComparison E₀ x).app E₀ = 0 :=
      (cancel_epi (Scheme.Modules.pullbackObjUnitIso x).inv).1 (hη0.trans comp_zero.symm)
    exact (cancel_mono ((TauCeti.AlgebraicGeometry.pullbackIhomComparison E₀ x).app E₀)).1
      (h1.trans zero_comp.symm)
  let u : 𝟙_ X.Modules ⟶ M := cφ ≫ eEndoIhom.hom
  let secM : Γ(M, ⊤) := Scheme.Modules.unitHomEquivTop M u
  let oneX : Γ(𝟙_ X.Modules, ⊤) :=
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor ⊤) (1 : Γ(X, ⊤))
  have hsecM_eq : u.app ⊤ oneX = secM := by
    have hε : oneX = (1 : Γ(X, ⊤)) := by
      dsimp [oneX]; rw [Scheme.Modules.sectionsFunctor_ε]; rfl
    erw [hε, ← Scheme.Modules.unitHomEquivTop_apply M u]
  have hx_sec0 : x.pullbackSectionsLE M ⊤ ⊤ x.preimage_top.ge secM = 0 := by
    have hux : (Scheme.Modules.pullback x).map u = 0 := by
      dsimp [u]
      rw [Functor.map_comp, hpbc, zero_comp]
    rw [← hsecM_eq,
      ← x.pullbackSectionsLE_naturality (𝟙_ X.Modules) ⊤ ⊤ x.preimage_top.ge u oneX, hux]
    rfl
  have hcomp_sec := (Scheme.Hom.pullbackSectionsLE_comp S.q M ⊤ z₀ ⊤
    S.q.preimage_top.ge z₀.preimage_top.ge secM).symm
  have hcongr_sec : (z₀ ≫ S.q).pullbackSectionsLE M ⊤ ⊤
      (z₀ ≫ S.q).preimage_top.ge secM = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackCongr hz₀).hom.app M).app ⊤)).1
    rw [Scheme.Hom.pullbackSectionsLE_congr (z₀ ≫ S.q) M ⊤ ⊤ _ hz₀ secM,
      hx_sec0, map_zero]
  have hz₀_sec0 : z₀.pullbackSectionsLE P ⊤ ⊤ z₀.preimage_top.ge
      (S.q.pullbackSectionsLE M ⊤ ⊤ S.q.preimage_top.ge secM) = 0 := by
    dsimp [P]
    rw [hcomp_sec, hcongr_sec, map_zero]
  have hq_sec0 : S.q.pullbackSectionsLE M ⊤ ⊤ S.q.preimage_top.ge secM = 0 :=
    hz₀_sec_inj (hz₀_sec0.trans (map_zero _).symm)
  have hsecM0 : secM = 0 :=
    pullbackSectionsLE_top_injective_of_hbasis (K := K) S.hσZ S.hbasis_Z M
      (hq_sec0.trans (map_zero _).symm)
  have hu0 : u = 0 := by
    apply (Scheme.Modules.unitHomEquivTop M).injective
    have h0 : Scheme.Modules.unitHomEquivTop M (0 : 𝟙_ X.Modules ⟶ M) = 0 := by
      erw [Scheme.Modules.unitHomEquivTop_apply M (0 : 𝟙_ X.Modules ⟶ M)]; rfl
    exact hsecM0.trans h0.symm
  have hcφ0 : cφ = 0 := (cancel_mono eEndoIhom.hom).1 (hu0.trans zero_comp.symm)
  ext1
  apply (cancel_epi (ρ_ E₀).hom).1
  rw [End.zero_asHom, comp_zero, ← uncurry_curry ((ρ_ E₀).hom ≫ φ.asHom)]
  change uncurry cφ = 0
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [hcφ0, uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

private lemma projBundle_descent_of_galoisCover {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsSmoothProjectiveVarietyOver (X := X) K] [X.IsSmoothFanoOver K]
    [Scheme.IsSmoothProjectiveVarietyOver (X := Y) K]
    {f : Y ⟶ X}
    (S : GaloisDescentCover K X Y f) (Q : InertiaFreeQuotient S)
    {r : ℕ} (hr : 1 ≤ r) (E : FixedRank X r)
    (hTriv : ((FixedRank.pullback f).obj E).IsProjectivelyTrivial) :
    E.IsProjectivelyTrivial ∧
      ∃ L : InvertibleSheaf X, Nonempty (E ≅ FixedRank.lineSum L r) := by
  have hsub : Subsingleton (S.G ⧸ Q.N) :=
    subsingleton_of_free_quotient_isSmoothFanoOver K Q.hσW Q.hbasis_W Q.hfree_W
  have hmem_QN : ∀ g : S.G, g ∈ Q.N := fun g ↦ by
    have hg : g⁻¹ * 1 ∈ Q.N :=
      QuotientGroup.eq.mp (Subsingleton.elim (QuotientGroup.mk g) (QuotientGroup.mk 1))
    rw [mul_one] at hg
    exact Q.N.inv_mem_iff.mp hg
  obtain ⟨eEndoZ⟩ :=
    endo_pullback_iso_free (K := K) (Y := Y) hr E hTriv S.zToY S.q S.hzToYf
  let M : X.Modules := (endo E).obj.obj
  let P : S.Z.Modules := (Scheme.Modules.pullback S.q).obj M
  have _ : IsProper (S.Z ↘ Spec (.of K)) := by
    rw [← comp_over S.q (Spec (.of K))]; infer_instance
  let actHom : S.G →* AddMonoid.End Γ(P, ⊤) := pullbackActEnd S M
  let H : Subgroup S.G := actHom.ker
  have hH_norm : H.Normal := MonoidHom.normal_ker actHom
  have hgens_H : inertiaGens S ⊆ (H : Set S.G) := fun g hg ↦ by
    change actHom g = 1
    ext s
    obtain ⟨z, hz, hfix⟩ := exists_fixed_point_of_mem_inertiaGens S hg
    have hzinj : Function.Injective (z.pullbackSectionsLE P ⊤ ⊤ z.preimage_top.ge) :=
      pullbackSectionsLE_top_injective_of_iso_free eEndoZ z
        (ratPoint_appTop_injective K S.Z z hz)
    exact hzinj (pullbackAct_fixed_of_fixedPoint S z hfix M s)
  have hQN_le_H : Q.N ≤ H := Q.hN_le H hH_norm hgens_H
  have hact_triv : ∀ (g : S.G) (s : Γ(P, ⊤)),
      pullbackSectionsAct S.hσZ M (Scheme.Opens.IsInvariant.top S.σZ) g s = s := fun g s ↦ by
    have hgH : actHom g = 1 := hQN_le_H (hmem_QN g)
    exact congrArg (fun π : AddMonoid.End Γ(P, ⊤) ↦ π s) hgH
  have hfinEndo : Module.finrank K Γ(M, ⊤) = r * r :=
    finrank_endo_of_trivial_act S E eEndoZ hact_triv
  obtain ⟨x, hx⟩ := exists_ratPoint_of_isSmoothVarietyOver K X
  have hpb_inj : ∀ φ : CategoryTheory.End E.obj.obj,
      (Scheme.Modules.pullback x).map φ.asHom = 0 → φ = 0 :=
    endo_pullback_ratPoint_injective S E eEndoZ x hx hact_triv
  have _ : X.IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed K X
  obtain ⟨L, ⟨eL⟩⟩ :=
    exists_lineSum_iso_of_finrank_end_of_pullback_injective K X hr E x hx hfinEndo hpb_inj
  have hETriv : E.IsProjectivelyTrivial :=
    (FixedRank.isProjectivelyTrivial_iff_of_iso eL).mpr (isProjectivelyTrivial_lineSum L r)
  exact ⟨hETriv, L, ⟨eL⟩⟩

/-- **Andreatta–Wiśniewski finite-pullback descent for projectively trivial vector bundles**
(Andreatta–Wiśniewski 2001, *Invent. Math.* 146, 209–217): proved under standard Lean axioms from
Galois normalization covers, inertia-free quotients, Fano free-quotient triviality, and the
endomorphism splitting criterion. -/
@[nolint unusedArguments]
theorem andreatta_wisniewski_projBundle_descent_proof
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsSmoothProjectiveVarietyOver (X := X) K] [X.IsSmoothFanoOver K]
    [Scheme.IsSmoothProjectiveVarietyOver (X := Y) K]
    (f : Y ⟶ X) [IsFinite f] [f.IsOver (Spec (.of K))]
    (hsurj : Function.Surjective f.base)
    (r : ℕ) (hr : 1 ≤ r)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r)
    (hTriv : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).obj
      E).IsProjectivelyTrivial) :
    E.IsProjectivelyTrivial ∧
      ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        Nonempty (E ≅
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSum L r) := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : IsIntegral Y :=
    (inferInstance : Y.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : X.IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed K X
  by_cases h0 : X.varietyDim K = 0
  · obtain ⟨eFree⟩ := fixedRank_iso_free_of_varietyDim_eq_zero K X h0 E
    let L : InvertibleSheaf X := ⟨𝟙_ X.Modules, inferInstance⟩
    have eLine : FixedRank.lineSum L r ≅ FixedRank.free X r :=
      ObjectProperty.isoMk _ (ObjectProperty.isoMk _
        (eqToIso (FixedRank.lineSum_obj_obj L r) ≪≫
          (ρ_ (FixedRank.free X r).obj.obj)))
    have eE : E ≅ FixedRank.lineSum L r := eFree ≪≫ eLine.symm
    have hETriv : E.IsProjectivelyTrivial :=
      (FixedRank.isProjectivelyTrivial_iff_of_iso eE).mpr
        (isProjectivelyTrivial_lineSum L r)
    exact ⟨hETriv, L, ⟨eE⟩⟩
  · have hdim : 1 ≤ X.varietyDim K := Nat.pos_of_ne_zero h0
    let S := mkGaloisDescentCover K X Y f hsurj
    let Q := mkInertiaFreeQuotient S hdim
    exact projBundle_descent_of_galoisCover S Q hr E hTriv

end

end AlgebraicGeometry
