/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.Modules.UniverseLift
public import PaperLib.AlgebraicGeometry.Scheme.ULift
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent

/-!
# Scheme-Level Bridges for Module-Sheaf Universe Lifting

This module specializes `PaperLib.AlgebraicGeometry.Modules.uliftMod` to schemes `X₀ : Scheme.{0}`
via `uliftSchemeMod.{u} X₀ : X₀.Modules ⥤ (uliftScheme.{u, 0} X₀).Modules` and establishes
compatibility with `downIdealSheaf`, `IdealSheafData.effectiveCartierTensorComplex`,
`Scheme.relativeDifferentials`, and `canonicalSheaf`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Modules.uliftSchemeMod`: functor
  `X₀.Modules ⥤ (uliftScheme.{u, 0} X₀).Modules`.
* `PaperLib.AlgebraicGeometry.Modules.uliftModIdealIso`: compatibility with `downIdealSheaf`.
* `PaperLib.AlgebraicGeometry.Modules.uliftMod_effectiveCartierTensorComplex_sq`: compatibility with
  `IdealSheafData.effectiveCartierTensorComplex`.
* `PaperLib.AlgebraicGeometry.Modules.uliftModRelativeDifferentialsIso`: compatibility with
  `Scheme.relativeDifferentials`.
* `PaperLib.AlgebraicGeometry.Modules.uliftModCanonicalSheafIso`: compatibility with
  `canonicalSheaf`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.Scheme hiding uliftOpensEquiv uliftOpensInvFunctor
  commRingCatULift isSheaf_uliftTypePresheaf

namespace PaperLib.AlgebraicGeometry.Modules

/-- Functor lifting sheaves of `𝒪_{X₀}`-modules from `X₀ : Scheme.{0}` to
`(uliftScheme.{u, 0} X₀).Modules`. -/
@[expose] public def uliftSchemeMod.{u} (X₀ : Scheme.{0}) :
    X₀.Modules ⥤ (uliftScheme.{u, 0} X₀).Modules where
  obj M₀ := (uliftMod.{u, 0} X₀.ringCatSheaf).obj M₀
  map φ := (uliftMod.{u, 0} X₀.ringCatSheaf).map φ
  map_id _ := (uliftMod.{u, 0} X₀.ringCatSheaf).map_id _
  map_comp _ _ := (uliftMod.{u, 0} X₀.ringCatSheaf).map_comp _ _

/-- `uliftSchemeMod X₀` is fully faithful. -/
@[expose] public def uliftSchemeModFullyFaithful.{u} (X₀ : Scheme.{0}) :
    (uliftSchemeMod.{u} X₀).FullyFaithful where
  preimage φ := (uliftModFullyFaithful.{u, 0} X₀.ringCatSheaf).preimage φ
  map_preimage φ := (uliftModFullyFaithful.{u, 0} X₀.ringCatSheaf).map_preimage φ
  preimage_map φ := (uliftModFullyFaithful.{u, 0} X₀.ringCatSheaf).preimage_map φ

/-- Sections of `(uliftSchemeMod X₀).obj M₀` over `U` agree definitionally with `uliftModObjAt`. -/
@[simp] public theorem uliftSchemeMod_obj_val_obj.{u} (X₀ : Scheme.{0}) (M₀ : X₀.Modules)
    (U : (uliftScheme.{u, 0} X₀).Opensᵒᵖ) :
    ((uliftSchemeMod.{u} X₀).obj M₀).val.obj U =
      uliftModObjAt.{u, 0} X₀.ringCatSheaf M₀.val U := rfl

/-- Component action of the preimage under `uliftSchemeModFullyFaithful`. -/
public theorem uliftSchemeModFullyFaithful_preimage_val_app_apply.{u} (X₀ : Scheme.{0})
    {M₀ N₀ : X₀.Modules}
    (φ : (uliftSchemeMod.{u} X₀).obj M₀ ⟶ (uliftSchemeMod.{u} X₀).obj N₀)
    (U₀ : X₀.Opensᵒᵖ) (m₀ : M₀.val.obj U₀) :
    ((uliftSchemeModFullyFaithful.{u} X₀).preimage φ).val.app U₀ m₀ =
      (φ.val.app (op (uliftOpensEquiv.{u, 0} X₀.carrier U₀.unop)) (ULift.up m₀)).down := rfl

private def modValS.{w} {X : Scheme.{w}} (M : X.Modules) :
    PresheafOfModules.{w} X.ringCatSheaf.obj := M.val

private def modValMapS.{w} {X : Scheme.{w}} {M N : X.Modules} (f : M ⟶ N) :
    modValS M ⟶ modValS N := f.val

private def idealSheafι.{w} {X : Scheme.{w}} (I : X.IdealSheafData) : I.sheaf ⟶ 𝟙_ X.Modules :=
  I.sheafι

private lemma isIso_of_isIso_appS.{w} {X : Scheme.{w}} {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ U : X.Opensᵒᵖ, IsIso ((modValMapS f).app U)) : IsIso f := by
  let eVal : modValS M ≅ modValS N :=
    pshModIsoOfComponents (fun U ↦ @asIso _ _ _ _ ((modValMapS f).app U) (hf U))
      (fun i ↦ (modValMapS f).naturality i)
  have h1 : modValMapS f ≫ eVal.inv = 𝟙 _ := PresheafOfModules.hom_ext fun U ↦ by
    change (modValMapS f).app U ≫ (@asIso _ _ _ _ ((modValMapS f).app U) (hf U)).inv = 𝟙 _
    exact @IsIso.hom_inv_id _ _ _ _ ((modValMapS f).app U) (hf U)
  have h2 : eVal.inv ≫ modValMapS f = 𝟙 _ := PresheafOfModules.hom_ext fun U ↦ by
    change (@asIso _ _ _ _ ((modValMapS f).app U) (hf U)).inv ≫ (modValMapS f).app U = 𝟙 _
    exact @IsIso.inv_hom_id _ _ _ _ ((modValMapS f).app U) (hf U)
  exact ⟨⟨⟨eVal.inv⟩, SheafOfModules.hom_ext h1, SheafOfModules.hom_ext h2⟩⟩

private lemma uliftPresheaf_map_eqToHom_symm.{u} {X₀ : Scheme.{0}}
    (U : (uliftScheme.{u, 0} X₀).Opens) (r₀ : Γ(X₀, (uliftOpens.{u, 0} X₀).symm U)) :
    (uliftScheme.{u, 0} X₀).presheaf.map
      (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U).symm).op (ULift.up r₀) =
        ULift.up r₀ := by
  apply ULift.ext
  let f₀ : op ((uliftOpens.{u, 0} X₀).symm U) ⟶ op ((uliftOpens.{u, 0} X₀).symm U) :=
    (homOfLE ((uliftOpens.{u, 0} X₀).symm.monotone
      (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U).symm).le)).op
  change X₀.presheaf.map f₀ r₀ = r₀; rw [Subsingleton.elim f₀ (𝟙 _), X₀.presheaf.map_id]; rfl

private lemma uliftPresheaf_map_eqToHom.{u} {X₀ : Scheme.{0}} (U : (uliftScheme.{u, 0} X₀).Opens)
    (r : Γ(uliftScheme.{u, 0} X₀, U)) :
    (uliftScheme.{u, 0} X₀).presheaf.map
      (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U)).op r =
      ULift.up r.down := by
  apply ULift.ext
  let f₀ : op ((uliftOpens.{u, 0} X₀).symm U) ⟶ op ((uliftOpens.{u, 0} X₀).symm U) :=
    (homOfLE ((uliftOpens.{u, 0} X₀).symm.monotone
      (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U)).le)).op
  change X₀.presheaf.map f₀ r.down = r.down
  rw [Subsingleton.elim f₀ (𝟙 _), X₀.presheaf.map_id]; rfl

private lemma uliftSchemeMod_map_eqToHom_symm.{u} {X₀ : Scheme.{0}} (M₀ : X₀.Modules)
    (U : (uliftScheme.{u, 0} X₀).Opens)
    (y : (modValS M₀).obj (op ((uliftOpens.{u, 0} X₀).symm U))) :
    (modValS ((uliftSchemeMod.{u} X₀).obj M₀)).map
      (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U).symm).op (ULift.up y) = ULift.up y := by
  apply ULift.ext
  let f₀ : op ((uliftOpens.{u, 0} X₀).symm U) ⟶ op ((uliftOpens.{u, 0} X₀).symm U) :=
    (homOfLE ((uliftOpens.{u, 0} X₀).symm.monotone
      (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U).symm).le)).op
  change (modValS M₀).map f₀ y = y; rw [Subsingleton.elim f₀ (𝟙 _), (modValS M₀).map_id]; rfl

private lemma mem_downIdealSheaf_sections_symm_iff.{u} {X₀ : Scheme.{0}}
    (I : (uliftScheme.{u, 0} X₀).IdealSheafData) (U : (uliftScheme.{u, 0} X₀).Opens)
    (s₀ : Γ(X₀, (uliftOpens.{u, 0} X₀).symm U)) :
    s₀ ∈ (downIdealSheaf I).sections ((uliftOpens.{u, 0} X₀).symm U) ↔
      (ULift.up.{u} s₀ : Γ(uliftScheme.{u, 0} X₀, U)) ∈ I.sections U := by
  let U₀ : X₀.Opens := (uliftOpens.{u, 0} X₀).symm U
  have hU : uliftOpens.{u, 0} X₀ U₀ = U := (uliftOpens.{u, 0} X₀).apply_symm_apply U
  exact (mem_downIdealSheaf_sections_iff I U₀ s₀).trans
    ⟨fun h ↦ (uliftPresheaf_map_eqToHom_symm U s₀) ▸ I.map_mem_sections (eqToHom hU.symm) h,
     fun h ↦ (uliftPresheaf_map_eqToHom U (ULift.up s₀)) ▸ I.map_mem_sections (eqToHom hU) h⟩

/-- Canonical isomorphism `(uliftSchemeMod X₀).obj (downIdealSheaf I).sheaf ≅ I.sheaf`. -/
public def uliftModIdealIso.{u} {X₀ : Scheme.{0}} (I : (uliftScheme.{u, 0} X₀).IdealSheafData) :
    (uliftSchemeMod.{u} X₀).obj (downIdealSheaf I).sheaf ≅ I.sheaf := by
  let I₀ := downIdealSheaf I
  let φ : (uliftSchemeMod.{u} X₀).obj I₀.sheaf ⟶
      SheafOfModules.unit (uliftScheme.{u, 0} X₀).ringCatSheaf :=
    (uliftSchemeMod.{u} X₀).map I₀.sheafι ≫ (uliftModUnitIso.{u, 0} X₀.ringCatSheaf).hom
  have hφ : ∀ (U : (uliftScheme.{u, 0} X₀).Opens)
      (s : Γ((uliftSchemeMod.{u} X₀).obj I₀.sheaf, U)),
      Scheme.Modules.Hom.app φ U s ∈ I.sections U := fun U s ↦
    (mem_downIdealSheaf_sections_symm_iff I U _).mp (I₀.sheafι_app_mem _ s.down)
  let fwd : (uliftSchemeMod.{u} X₀).obj I₀.sheaf ⟶ I.sheaf := I.sheafLift φ hφ
  have hfwd : fwd ≫ I.sheafι = φ := I.sheafLift_ι φ hφ
  have hIso : IsIso fwd := isIso_of_isIso_appS fwd fun U ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hcomp : ∀ m : Γ((uliftSchemeMod.{u} X₀).obj I₀.sheaf, U.unop),
        Scheme.Modules.Hom.app I.sheafι U.unop ((modValMapS fwd).app U m) =
          ULift.up (Scheme.Modules.Hom.app I₀.sheafι ((uliftOpens.{u, 0} X₀).symm U.unop) m.down) :=
      fun m ↦ ConcreteCategory.congr_hom (congrArg
        (fun f : (uliftSchemeMod.{u} X₀).obj I₀.sheaf ⟶ _ ↦ (modValMapS f).app U) hfwd) m
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · apply ULift.ext; apply I₀.sheafι_app_injective ((uliftOpens.{u, 0} X₀).symm U.unop)
      apply ULift.up_injective
      exact (hcomp x).symm.trans ((congrArg (Scheme.Modules.Hom.app I.sheafι U.unop) hxy).trans
        (hcomp y))
    · have hs : (Scheme.Modules.Hom.app I.sheafι U.unop s).down ∈
          I₀.sections ((uliftOpens.{u, 0} X₀).symm U.unop) :=
        (mem_downIdealSheaf_sections_symm_iff I U.unop _).mpr (I.sheafι_app_mem U.unop s)
      refine ⟨ULift.up (I₀.sectionMk _ hs), I.sheafι_app_injective U.unop ?_⟩
      exact (hcomp _).trans (ULift.ext (I₀.sheafι_app_sectionMk _ hs))
  exact asIso fwd

/-- `uliftModIdealIso` commutes with the canonical inclusions into the structure sheaf. -/
public theorem uliftModIdealIso_hom_comp_sheafι.{u} {X₀ : Scheme.{0}}
    (I : (uliftScheme.{u, 0} X₀).IdealSheafData) :
    (uliftModIdealIso.{u} I).hom ≫ I.sheafι =
      (uliftSchemeMod.{u} X₀).map (downIdealSheaf I).sheafι ≫
        (uliftCommUnitIso.{u, 0} X₀.sheaf).hom :=
  I.sheafLift_ι _ _

private lemma effectiveCartierTensorComplex_f_formula.{w} {X : Scheme.{w}} (I : X.IdealSheafData)
    (F : X.Modules) :
    (I.effectiveCartierTensorComplex F).f =
      eqToHom (I.effectiveCartierTensorComplex_X₁ F) ≫
        (F ◁ idealSheafι I) ≫ (ρ_ F).hom ≫
        eqToHom (I.effectiveCartierTensorComplex_X₂ F).symm := by
  have haux : ∀ (T S : ShortComplex X.Modules) (h : T = S),
      T.f = eqToHom (congrArg ShortComplex.X₁ h) ≫ S.f ≫
        eqToHom (congrArg ShortComplex.X₂ h).symm := by rintro T _ rfl; simp
  exact (haux _ _ (I.effectiveCartierTensorComplex_def F)).trans (by simp [Category.assoc]; rfl)

/-- `uliftSchemeMod` commutes with `(I.effectiveCartierTensorComplex F).f` up to canonical
isomorphisms. -/
public theorem uliftMod_effectiveCartierTensorComplex_sq.{u} {X₀ : Scheme.{0}}
    (I : (uliftScheme.{u, 0} X₀).IdealSheafData) (F₀ : X₀.Modules) :
    ∃ (e₁ : (uliftSchemeMod.{u} X₀).obj
          ((downIdealSheaf I).effectiveCartierTensorComplex F₀).X₁ ≅
        (I.effectiveCartierTensorComplex ((uliftSchemeMod.{u} X₀).obj F₀)).X₁)
      (e₂ : (uliftSchemeMod.{u} X₀).obj
          ((downIdealSheaf I).effectiveCartierTensorComplex F₀).X₂ ≅
        (I.effectiveCartierTensorComplex ((uliftSchemeMod.{u} X₀).obj F₀)).X₂),
      (uliftSchemeMod.{u} X₀).map ((downIdealSheaf I).effectiveCartierTensorComplex F₀).f ≫
          e₂.hom =
        e₁.hom ≫ (I.effectiveCartierTensorComplex ((uliftSchemeMod.{u} X₀).obj F₀)).f := by
  let I₀ := downIdealSheaf I
  let F := (uliftSchemeMod.{u} X₀).obj F₀
  let eT : (uliftSchemeMod.{u} X₀).obj (F₀ ⊗ I₀.sheaf) ≅
      F ⊗ (uliftSchemeMod.{u} X₀).obj I₀.sheaf :=
    uliftModTensorIso.{u, 0} X₀.sheaf F₀ I₀.sheaf
  let e₁ : (uliftSchemeMod.{u} X₀).obj (I₀.effectiveCartierTensorComplex F₀).X₁ ≅
      (I.effectiveCartierTensorComplex F).X₁ :=
    (uliftSchemeMod.{u} X₀).mapIso (eqToIso (I₀.effectiveCartierTensorComplex_X₁ F₀)) ≪≫
      eT ≪≫ whiskerLeftIso F (uliftModIdealIso.{u} I) ≪≫
      eqToIso (I.effectiveCartierTensorComplex_X₁ F).symm
  let e₂ : (uliftSchemeMod.{u} X₀).obj (I₀.effectiveCartierTensorComplex F₀).X₂ ≅
      (I.effectiveCartierTensorComplex F).X₂ :=
    (uliftSchemeMod.{u} X₀).mapIso (eqToIso (I₀.effectiveCartierTensorComplex_X₂ F₀)) ≪≫
      eqToIso (I.effectiveCartierTensorComplex_X₂ F).symm
  refine ⟨e₁, e₂, ?_⟩
  rw [effectiveCartierTensorComplex_f_formula I₀ F₀, effectiveCartierTensorComplex_f_formula I F]
  simp only [e₁, e₂, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, whiskerLeftIso_hom,
    Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcancel :
      (uliftSchemeMod.{u} X₀).map (eqToHom (I₀.effectiveCartierTensorComplex_X₂ F₀).symm) ≫
      (uliftSchemeMod.{u} X₀).map (eqToHom (I₀.effectiveCartierTensorComplex_X₂ F₀)) = 𝟙 _ := by
    rw [← (uliftSchemeMod.{u} X₀).map_comp, eqToHom_trans, eqToHom_refl,
      (uliftSchemeMod.{u} X₀).map_id]
  rw [reassoc_of% hcancel]
  let eT1 : (uliftSchemeMod.{u} X₀).obj (F₀ ⊗ 𝟙_ X₀.Modules) ≅
      F ⊗ (uliftSchemeMod.{u} X₀).obj (𝟙_ X₀.Modules) :=
    uliftModTensorIso.{u, 0} X₀.sheaf F₀ (𝟙_ X₀.Modules)
  let uIso : (uliftSchemeMod.{u} X₀).obj (𝟙_ X₀.Modules) ≅
      𝟙_ (uliftScheme.{u, 0} X₀).Modules :=
    uliftCommUnitIso.{u, 0} X₀.sheaf
  have hnat : (uliftSchemeMod.{u} X₀).map (F₀ ◁ idealSheafι I₀) ≫ eT1.hom =
      eT.hom ≫ (F ◁ (uliftSchemeMod.{u} X₀).map (idealSheafι I₀)) := by
    have h0 := uliftModTensorIso_naturality.{u, 0} X₀.sheaf (𝟙 F₀) (idealSheafι I₀)
    change (uliftSchemeMod.{u} X₀).map (𝟙 F₀ ⊗ₘ idealSheafι I₀) ≫ eT1.hom =
      eT.hom ≫ ((uliftSchemeMod.{u} X₀).map (𝟙 F₀) ⊗ₘ
        (uliftSchemeMod.{u} X₀).map (idealSheafι I₀)) at h0
    rwa [id_tensorHom, (uliftSchemeMod.{u} X₀).map_id, id_tensorHom] at h0
  have hIdeal : (uliftModIdealIso.{u} I).hom ≫ idealSheafι I =
      (uliftSchemeMod.{u} X₀).map (idealSheafι I₀) ≫ uIso.hom :=
    uliftModIdealIso_hom_comp_sheafι I
  have hRU : eT1.hom ≫ (F ◁ uIso.hom) ≫ (ρ_ F).hom =
      (uliftSchemeMod.{u} X₀).map (ρ_ F₀).hom :=
    uliftModTensorIso_rightUnitor.{u, 0} X₀.sheaf F₀
  have hmid : eT.hom ≫ (F ◁ (uliftModIdealIso.{u} I).hom) ≫ (F ◁ idealSheafι I) ≫ (ρ_ F).hom =
      (uliftSchemeMod.{u} X₀).map (F₀ ◁ idealSheafι I₀) ≫
        (uliftSchemeMod.{u} X₀).map (ρ_ F₀).hom := by
    calc eT.hom ≫ (F ◁ (uliftModIdealIso.{u} I).hom) ≫ (F ◁ idealSheafι I) ≫ (ρ_ F).hom
        = eT.hom ≫ (F ◁ ((uliftModIdealIso.{u} I).hom ≫ idealSheafι I)) ≫ (ρ_ F).hom := by
            rw [whiskerLeft_comp_assoc]
      _ = eT.hom ≫ (F ◁ ((uliftSchemeMod.{u} X₀).map (idealSheafι I₀) ≫ uIso.hom)) ≫
            (ρ_ F).hom := by rw [hIdeal]
      _ = (eT.hom ≫ (F ◁ (uliftSchemeMod.{u} X₀).map (idealSheafι I₀))) ≫
            (F ◁ uIso.hom) ≫ (ρ_ F).hom := by rw [whiskerLeft_comp_assoc, Category.assoc]
      _ = ((uliftSchemeMod.{u} X₀).map (F₀ ◁ idealSheafι I₀) ≫ eT1.hom) ≫
            (F ◁ uIso.hom) ≫ (ρ_ F).hom := by rw [← hnat]
      _ = (uliftSchemeMod.{u} X₀).map (F₀ ◁ idealSheafι I₀) ≫ eT1.hom ≫
            (F ◁ uIso.hom) ≫ (ρ_ F).hom := Category.assoc _ _ _
      _ = (uliftSchemeMod.{u} X₀).map (F₀ ◁ idealSheafι I₀) ≫
            (uliftSchemeMod.{u} X₀).map (ρ_ F₀).hom := by rw [hRU]
  congr 1; simp only [← Category.assoc]
  exact congrArg (· ≫ eqToHom (I.effectiveCartierTensorComplex_X₂ F).symm)
    (by simpa only [Category.assoc] using hmid.symm)

private lemma small_sections_relativeDifferentials.{u} {R₀ : Type 0} {R : Type u} [CommRing R₀]
    [CommRing R] (eR : R₀ ≃+* R) (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of R₀))]
    (W : (uliftScheme.{u, 0} X₀).Opens) :
    let _ := uliftSchemeOver eR X₀
    Small.{0} Γ((uliftScheme.{u, 0} X₀).relativeDifferentials R, W) := by
  let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of R)) := uliftSchemeOver eR X₀
  let Y := uliftScheme.{u, 0} X₀; let Ω := Y.relativeDifferentials R
  let idx := { U : Y.affineOpens // U.1 ≤ W }
  have _ : Small.{0} idx :=
    small_of_injective (f := fun U : idx ↦ (uliftOpens.{u, 0} X₀).symm U.1.1) fun U V h ↦
      Subtype.ext (Subtype.ext ((uliftOpens.{u, 0} X₀).symm.injective h))
  have _ : ∀ U : idx, Small.{0} Γ(Ω, U.1.1) := fun U ↦ by
    let _ : Algebra R Γ(Y, U.1) :=
      ((Y.baseRingToStructurePresheaf R).app (op U.1.1)).hom.toAlgebra
    have _ : Small.{0} Γ(Y, U.1) :=
      small_of_injective (f := fun r : Γ(Y, U.1) ↦ r.down) fun _ _ h ↦ ULift.ext h
    let evalMap : (Γ(Y, U.1) →₀ Γ(Y, U.1)) →ₗ[Γ(Y, U.1)] Ω[Γ(Y, U.1)⁄R] :=
      Finsupp.linearCombination Γ(Y, U.1)
        (fun a : Γ(Y, U.1) ↦ KaehlerDifferential.D R Γ(Y, U.1) a)
    have hsurj : Function.Surjective evalMap := fun ω ↦ by
      have hω : ω ∈ (⊤ : Submodule Γ(Y, U.1) Ω[Γ(Y, U.1)⁄R]) := Submodule.mem_top
      rw [← KaehlerDifferential.span_range_derivation] at hω
      refine Submodule.span_induction (fun w hw ↦ ?_) ⟨0, map_zero _⟩
        (fun _ _ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩)
        (fun a _ _ ⟨f, hf⟩ ↦ ⟨a • f, by rw [map_smul, hf]⟩) hω
      rcases hw with ⟨a, rfl⟩; exact ⟨Finsupp.single a 1, by simp [evalMap]⟩
    have _ : Small.{0} Ω[Γ(Y, U.1)⁄R] := small_of_surjective hsurj
    exact small_of_surjective (relativeDifferentialsSectionsEquiv R Y U.1).surjective
  let res : Γ(Ω, W) → ∀ U : idx, Γ(Ω, U.1.1) := fun s U ↦ Ω.presheaf.map (homOfLE U.2).op s
  have hinj : Function.Injective res := fun s t hst ↦ Ω.isSheaf.section_ext fun x hx ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
    exact ⟨U, hUW, hxU, congrFun hst ⟨⟨U, hU⟩, hUW⟩⟩
  exact small_of_injective hinj

/-- `uliftSchemeMod` commutes with relative Kähler differentials `Scheme.relativeDifferentials`. -/
public def uliftModRelativeDifferentialsIso.{u} {R₀ : Type 0} {R : Type u} [CommRing R₀]
    [CommRing R] (eR : R₀ ≃+* R) (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of R₀))] :
    let _ := uliftSchemeOver eR X₀
    (uliftSchemeMod.{u} X₀).obj (X₀.relativeDifferentials R₀) ≅
      (uliftScheme.{u, 0} X₀).relativeDifferentials R := by
  let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of R)) := uliftSchemeOver eR X₀
  let Y := uliftScheme.{u, 0} X₀
  let Ω₀ : X₀.Modules := shrinkMod.{u, 0} X₀.ringCatSheaf (Y.relativeDifferentials R)
    (small_sections_relativeDifferentials eR X₀)
  let eΩ : (uliftSchemeMod.{u} X₀).obj Ω₀ ≅ Y.relativeDifferentials R :=
    uliftModShrinkModIso.{u, 0} X₀.ringCatSheaf (Y.relativeDifferentials R)
      (small_sections_relativeDifferentials eR X₀)
  let eΩH := modValMapS eΩ.hom; let eΩI := modValMapS eΩ.inv
  let dLift : ((uliftSchemeMod.{u} X₀).obj (X₀.relativeDifferentials R₀)).Derivation R :=
    { d := fun {U} ↦
        { toFun := fun a ↦ ULift.up ((X₀.universalDerivation R₀).d a.down)
          map_zero' := ULift.ext (map_zero _)
          map_add' := fun x y ↦ ULift.ext (map_add _ x.down y.down) }
      d_mul := fun a b ↦ ULift.ext ((X₀.universalDerivation R₀).d_mul a.down b.down)
      d_map := fun f x ↦ ULift.ext ((X₀.universalDerivation R₀).d_map
        (homOfLE ((uliftOpens.{u, 0} X₀).symm.monotone f.unop.le)).op x.down)
      d_app := fun {U} r ↦ ULift.ext (by
        rw [← eR.apply_symm_apply r,
          uliftScheme_baseRingToStructurePresheaf_app eR X₀ U.unop (eR.symm r)]
        exact (X₀.universalDerivation R₀).d_app (eR.symm r)) }
  let bwd : Y.relativeDifferentials R ⟶ (uliftSchemeMod.{u} X₀).obj (X₀.relativeDifferentials R₀) :=
    (Y.relativeDifferentialsHomEquiv R _).symm dLift
  let bwdP := modValMapS bwd
  let dYΩ₀ := (Y.universalDerivation R).postcomp eΩI
  let dDown : Ω₀.Derivation R₀ :=
    { d := fun {U₀} ↦
        { toFun := fun a₀ ↦ (dYΩ₀.d (X := op (uliftOpens.{u, 0} X₀ U₀.unop)) (ULift.up a₀)).down
          map_zero' := congrArg ULift.down (map_zero _)
          map_add' := fun x y ↦ congrArg ULift.down (map_add _ (ULift.up x) (ULift.up y)) }
      d_mul := fun {U₀} a₀ b₀ ↦ congrArg ULift.down
        (dYΩ₀.d_mul (X := op (uliftOpens.{u, 0} X₀ U₀.unop)) (ULift.up a₀) (ULift.up b₀))
      d_map := fun {U₀ V₀} f₀ x₀ ↦ congrArg ULift.down (dYΩ₀.d_map
        (X := op (uliftOpens.{u, 0} X₀ U₀.unop)) (Y := op (uliftOpens.{u, 0} X₀ V₀.unop))
        (homOfLE ((uliftOpens.{u, 0} X₀).monotone f₀.unop.le)).op (ULift.up x₀))
      d_app := fun {U₀} r₀ ↦ by
        have hEq := uliftScheme_baseRingToStructurePresheaf_app eR X₀
          (uliftOpens.{u, 0} X₀ U₀.unop) r₀
        exact (congrArg (fun z ↦ (dYΩ₀.d (X := op (uliftOpens.{u, 0} X₀ U₀.unop)) z).down)
          hEq.symm).trans (congrArg ULift.down (dYΩ₀.d_app (eR r₀))) }
  let fwd₀ : X₀.relativeDifferentials R₀ ⟶ Ω₀ := (X₀.relativeDifferentialsHomEquiv R₀ Ω₀).symm dDown
  let fwd₀P := modValMapS fwd₀
  let fwd : (uliftSchemeMod.{u} X₀).obj (X₀.relativeDifferentials R₀) ⟶
      Y.relativeDifferentials R :=
    (uliftSchemeMod.{u} X₀).map fwd₀ ≫ eΩ.hom
  have hfacBwd : ∀ (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U),
      bwdP.app U ((Y.universalDerivation R).d a) = dLift.d a := fun U a ↦
    congrArg (fun D : ((uliftSchemeMod.{u} X₀).obj
        (X₀.relativeDifferentials R₀)).Derivation R ↦ D.d (X := U) a)
      (Y.relativeDifferentialsHomEquiv_symm_fac R dLift)
  have hfacFwd₀ : ∀ (U₀ : X₀.Opensᵒᵖ) (a₀ : X₀.presheaf.obj U₀),
      fwd₀P.app U₀ ((X₀.universalDerivation R₀).d a₀) = dDown.d a₀ := fun U₀ a₀ ↦
    congrArg (fun D : Ω₀.Derivation R₀ ↦ D.d (X := U₀) a₀)
      (X₀.relativeDifferentialsHomEquiv_symm_fac R₀ dDown)
  refine
    { hom := fwd, inv := bwd
      hom_inv_id := by
        have hpre : (uliftSchemeModFullyFaithful.{u} X₀).preimage (fwd ≫ bwd) = 𝟙 _ := by
          have hcomp : (uliftSchemeModFullyFaithful.{u} X₀).preimage (fwd ≫ bwd) =
              fwd₀ ≫ (uliftSchemeModFullyFaithful.{u} X₀).preimage (eΩ.hom ≫ bwd) := by
            apply (uliftSchemeModFullyFaithful.{u} X₀).map_injective; simp [fwd]
          rw [hcomp]; apply X₀.relativeDifferentials_hom_ext R₀; intro U₀ a₀
          change ((modValMapS ((uliftSchemeModFullyFaithful.{u} X₀).preimage
              (eΩ.hom ≫ bwd))).app U₀) (fwd₀P.app U₀ ((X₀.universalDerivation R₀).d a₀)) = _
          rw [hfacFwd₀ U₀ a₀]; apply ULift.up_injective
          let uL : Y.Opensᵒᵖ := op (uliftOpens.{u, 0} X₀ U₀.unop)
          have hinv : eΩH.app uL (eΩI.app uL
              ((Y.universalDerivation R).d (X := uL) (ULift.up a₀))) =
              (Y.universalDerivation R).d (X := uL) (ULift.up a₀) :=
            ConcreteCategory.congr_hom
              (congrArg (fun f : Y.relativeDifferentials R ⟶ _ ↦ (modValMapS f).app uL)
                eΩ.inv_hom_id) _
          exact (congrArg (bwdP.app uL) hinv).trans (hfacBwd uL (ULift.up a₀))
        rw [← (uliftSchemeModFullyFaithful.{u} X₀).map_preimage (fwd ≫ bwd), hpre,
          (uliftSchemeMod.{u} X₀).map_id]
      inv_hom_id := by
        apply Y.relativeDifferentials_hom_ext R; intro U a
        let uS : Y.Opensᵒᵖ := op (uliftOpens.{u, 0} X₀ ((uliftOpens.{u, 0} X₀).symm U.unop))
        have h1 := congrArg (eΩH.app U)
          (congrArg ((modValMapS ((uliftSchemeMod.{u} X₀).map fwd₀)).app U) (hfacBwd U a))
        have h2 : eΩH.app U (ULift.up (fwd₀P.app (op ((uliftOpens.{u, 0} X₀).symm U.unop))
              ((X₀.universalDerivation R₀).d a.down))) =
            eΩH.app U (ULift.up (dDown.d a.down)) :=
          congrArg (fun z ↦ eΩH.app U (ULift.up z)) (hfacFwd₀ _ a.down)
        refine h1.trans (h2.trans ?_)
        let eqM : uS ⟶ U := (eqToHom ((uliftOpens.{u, 0} X₀).apply_symm_apply U.unop).symm).op
        have hnat := ConcreteCategory.congr_hom (eΩH.naturality eqM)
          (eΩI.app uS ((Y.universalDerivation R).d (X := uS) (ULift.up a.down)))
        have hinv : eΩH.app uS (eΩI.app uS
            ((Y.universalDerivation R).d (X := uS) (ULift.up a.down))) =
            (Y.universalDerivation R).d (X := uS) (ULift.up a.down) :=
          ConcreteCategory.congr_hom
            (congrArg (fun f : Y.relativeDifferentials R ⟶ _ ↦ (modValMapS f).app uS)
              eΩ.inv_hom_id) _
        have ha : Y.presheaf.map eqM (ULift.up a.down) = a :=
          uliftPresheaf_map_eqToHom_symm U.unop a.down
        exact (congrArg (eΩH.app U) (uliftSchemeMod_map_eqToHom_symm Ω₀ U.unop _).symm).trans
          (hnat.trans ((congrArg ((modValS (Y.relativeDifferentials R)).map eqM) hinv).trans
            (((Y.universalDerivation R).d_map eqM (ULift.up a.down)).symm.trans
              (congrArg (Y.universalDerivation R).d ha)))) }

/-- `uliftSchemeMod` commutes with canonical sheaves for smooth schemes of relative dimension
`d`. -/
public def uliftModCanonicalSheafIso.{u} {R₀ : Type 0} {R : Type u} [CommRing R₀] [CommRing R]
    (eR : R₀ ≃+* R) (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of R₀))] {d : ℕ}
    [SmoothOfRelativeDimension d (X₀ ↘ Spec (.of R₀))]
    (hsm : let _ := uliftSchemeOver eR X₀;
      SmoothOfRelativeDimension d (uliftScheme.{u, 0} X₀ ↘ Spec (.of R))) :
    let _ := uliftSchemeOver eR X₀
    let _ := SmoothOfRelativeDimension.smooth d (X₀ ↘ Spec (.of R₀))
    let _ := SmoothOfRelativeDimension.smooth d (uliftScheme.{u, 0} X₀ ↘ Spec (.of R))
    (uliftSchemeMod.{u} X₀).obj (canonicalSheaf R₀ X₀).obj ≅
      (canonicalSheaf R (uliftScheme.{u, 0} X₀)).obj := by
  let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of R)) := uliftSchemeOver eR X₀
  let _ : SmoothOfRelativeDimension d (uliftScheme.{u, 0} X₀ ↘ Spec (.of R)) := hsm
  let _ := SmoothOfRelativeDimension.smooth d (X₀ ↘ Spec (.of R₀))
  let _ := SmoothOfRelativeDimension.smooth d (uliftScheme.{u, 0} X₀ ↘ Spec (.of R))
  let e₀ : (canonicalSheaf R₀ X₀).obj ≅
      (SheafOfModules.exteriorPower X₀.sheaf d).obj (X₀.relativeDifferentials R₀) :=
    (SheafOfModules.isInvertible X₀).ι.mapIso (canonicalSheafIsoDeterminant R₀ X₀ d) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj _) ≪≫
      (SheafOfModules.exteriorPower X₀.sheaf d).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R₀ X₀))
  let e₁ : (canonicalSheaf R (uliftScheme.{u, 0} X₀)).obj ≅
      (SheafOfModules.exteriorPower (uliftScheme.{u, 0} X₀).sheaf d).obj
        ((uliftScheme.{u, 0} X₀).relativeDifferentials R) :=
    (SheafOfModules.isInvertible (uliftScheme.{u, 0} X₀)).ι.mapIso
        (canonicalSheafIsoDeterminant R (uliftScheme.{u, 0} X₀) d) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj _) ≪≫
      (SheafOfModules.exteriorPower (uliftScheme.{u, 0} X₀).sheaf d).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R (uliftScheme.{u, 0} X₀)))
  exact (uliftSchemeMod.{u} X₀).mapIso e₀ ≪≫
    uliftModExteriorPowerIso.{u, 0} X₀.sheaf d (X₀.relativeDifferentials R₀) ≪≫
    (SheafOfModules.exteriorPower (uliftScheme.{u, 0} X₀).sheaf d).mapIso
      (uliftModRelativeDifferentialsIso.{u} eR X₀) ≪≫
    e₁.symm

end PaperLib.AlgebraicGeometry.Modules
