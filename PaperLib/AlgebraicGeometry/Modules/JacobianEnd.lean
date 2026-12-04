/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Differential.JacobiZariski
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Quasicoherent

import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Jacobian Endomorphisms for Exterior Powers of Relative Differentials

For schemes `A, B` over `S` equipped with global trivializations of the `n`-th sheafified
exterior powers `⋀^n Ω_{A/S}` and `⋀^n Ω_{B/S}` (`n : ℕ`), this module defines the Jacobian
endomorphism `jacobianEnd` of `𝟙_ U.Modules` induced by a relative morphism `φ : U ⟶ B`
together with an étale morphism `hU : U ⟶ A` over `S`, and establishes invertibility
propagation, étale pullback functoriality, symmetry, a non-étale pullback chain rule, and
global-section scalar identities for unit-sheaf endomorphisms and open immersions. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.jacobianEnd`: Jacobian endomorphism `𝟙_ U.Modules ⟶ 𝟙_ U.Modules`
  for a relative morphism `φ : U ⟶ B` over `S` with étale reference `hU : U ⟶ A` and global
  trivializations of `⋀^n Ω_{A/S}` and `⋀^n Ω_{B/S}`.

## Main results

* `PaperLib.AlgebraicGeometry.jacobianEnd_def`: definitional eight-step unfolding of
  `jacobianEnd`.
* `PaperLib.AlgebraicGeometry.isIso_exteriorPower_of_isIso_jacobianEnd`: invertibility of
  `jacobianEnd` implies invertibility of `⋀^n(dφ)`.
* `PaperLib.AlgebraicGeometry.jacobianEnd_pullback`: étale pullback functoriality of
  `jacobianEnd`.
* `PaperLib.AlgebraicGeometry.jacobianEnd_comp_symm`: symmetry (`J_{B,A} ∘ J_{A,B} = id`) when
  both morphisms are étale.
* `PaperLib.AlgebraicGeometry.jacobianEnd_pullback_comp_chain`: non-étale pullback chain rule for
  `jacobianEnd`.
* `PaperLib.AlgebraicGeometry.pullback_unit_scalar`,
  `PaperLib.AlgebraicGeometry.comp_unit_app_top_one`,
  `PaperLib.AlgebraicGeometry.injective_appTop_of_isOpenImmersion`: unit-sheaf scalar
  evaluation on global sections and injectivity of `k.appTop` for open immersions from nonempty
  schemes into integral schemes.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag, 1977,
  Ch. II, §8.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Ch. 6.
* T. Matsusaka and D. Mumford, *Two fundamental theorems on deformations of polarized varieties*,
  Amer. J. Math. 86 (1964), 668–684.

## Tags

Jacobian endomorphism, Kähler differentials, exterior power, étale morphism, pullback functoriality
-/

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace PaperLib.AlgebraicGeometry

universe u

section Helpers

private noncomputable def homFromUnitSection {X : Scheme.{u}} {M : X.Modules} (s : Γ(M, ⊤)) :
    𝟙_ X.Modules ⟶ M :=
  M.unitHomEquivTop.symm s

private lemma homFromUnitSection_app_apply {X : Scheme.{u}} {M : X.Modules} (s : Γ(M, ⊤))
    (U : X.Opens) (r : Γ(X, U)) :
    (homFromUnitSection s).app U r = r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s :=
  M.unitHomEquivTop_symm_val_app s U r

private lemma homFromUnitSection_app_top_one {X : Scheme.{u}} {M : X.Modules} (s : Γ(M, ⊤)) :
    (homFromUnitSection s).app ⊤ (1 : Γ(X, ⊤)) = s := by
  have h := M.unitHomEquivTop_apply (M.unitHomEquivTop.symm s)
  exact h.symm.trans (M.unitHomEquivTop.apply_symm_apply s)

private theorem homFromUnit_ext {X : Scheme.{u}} {M : X.Modules} {φ ψ : 𝟙_ X.Modules ⟶ M}
    (h : φ.app ⊤ (1 : Γ(X, ⊤)) = ψ.app ⊤ (1 : Γ(X, ⊤))) : φ = ψ := by
  let φ' : SheafOfModules.unit X.ringCatSheaf ⟶ M := φ
  let ψ' : SheafOfModules.unit X.ringCatSheaf ⟶ M := ψ
  have h' : M.unitHomEquivTop φ' = M.unitHomEquivTop ψ' := by
    rw [M.unitHomEquivTop_apply, M.unitHomEquivTop_apply]
    exact h
  exact M.unitHomEquivTop.injective h'

private theorem isIso_mid {C : Type*} [Category C] {W X Y Z : C}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) [IsIso a] [IsIso c]
    (h : IsIso (a ≫ b ≫ c)) : IsIso b := by
  have _ : IsIso (b ≫ c) := IsIso.of_isIso_comp_left a (b ≫ c)
  exact IsIso.of_isIso_comp_right b c

private theorem differentialsPullback_congr_natural {S A B : Scheme.{u}}
    [Scheme.Over A S] [Scheme.Over B S]
    {U W : Scheme.{u}} (hU : U ⟶ A) (φ : U ⟶ B)
    (hφ : φ ≫ (B ↘ S) = hU ≫ (A ↘ S)) (k : W ⟶ U) :
    (Scheme.Modules.pullback k).map (Scheme.Hom.differentialsCongr hφ).hom ≫
      Scheme.Hom.differentialsPullback k (hU ≫ (A ↘ S)) =
    Scheme.Hom.differentialsPullback k (φ ≫ (B ↘ S)) ≫
      (Scheme.Hom.differentialsCongr (by rw [hφ])).hom := by
  apply Scheme.Hom.pullback_differentials_hom_ext
  intro V b
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change (Scheme.Hom.differentialsPullback k (hU ≫ (A ↘ S))).app (k ⁻¹ᵁ V)
      (((Scheme.Modules.pullback k).map (Scheme.Hom.differentialsCongr hφ).hom).app (k ⁻¹ᵁ V)
        (k.pullbackSections _ V ((φ ≫ (B ↘ S)).universalDerivation.d b))) =
    (Scheme.Hom.differentialsCongr (by rw [hφ])).hom.app (k ⁻¹ᵁ V)
      ((Scheme.Hom.differentialsPullback k (φ ≫ (B ↘ S))).app (k ⁻¹ᵁ V)
        (k.pullbackSections _ V ((φ ≫ (B ↘ S)).universalDerivation.d b)))
  rw [Scheme.Hom.differentialsPullback_app_pullbackSections_d,
    Scheme.Hom.differentialsCongr_hom_app_d]
  have hpb_sec := Scheme.Hom.pullbackSections_naturality k _ V
    (Scheme.Hom.differentialsCongr hφ).hom ((φ ≫ (B ↘ S)).universalDerivation.d b)
  rw [hpb_sec, Scheme.Hom.differentialsCongr_hom_app_d,
    Scheme.Hom.differentialsPullback_app_pullbackSections_d]

private theorem jacobian_tgt_chase {C : Type*} [Category C]
    {X0 X1 X2 X3 X4 Y1 Y2 Y3 Y4 : C}
    {a : X0 ⟶ X1} {a_inv : X1 ⟶ X0}
    {b : X1 ⟶ X2} {c : X2 ⟶ X3} {d : X3 ⟶ X4}
    {t0 : X2 ⟶ Y4} {t1 : X1 ⟶ Y3} {t1_inv : Y3 ⟶ X1}
    {e : X0 ⟶ Y1} {f : Y1 ⟶ Y2} {f_inv : Y2 ⟶ Y1}
    {g : Y2 ⟶ Y3} {g_inv : Y3 ⟶ Y2} {h : Y3 ⟶ Y4} {i : Y4 ⟶ X4}
    [IsIso a_inv] [IsIso f_inv] [IsIso g_inv]
    (ha : a_inv ≫ a = 𝟙 X1) (ht1 : t1 ≫ t1_inv = 𝟙 X1)
    (hf : f ≫ f_inv = 𝟙 Y1) (hg : g ≫ g_inv = 𝟙 Y2)
    (hpb : g_inv ≫ f_inv = t1_inv ≫ a_inv ≫ e)
    (hu : c ≫ d = t0 ≫ i) (hnat : b ≫ t0 = t1 ≫ h) :
    a ≫ b ≫ c ≫ d = e ≫ f ≫ g ≫ h ≫ i := by
  have hmid : a ≫ t1 = e ≫ f ≫ g := by
    rw [← cancel_epi a_inv, ← cancel_mono g_inv, ← cancel_mono f_inv]
    calc ((a_inv ≫ (a ≫ t1)) ≫ g_inv) ≫ f_inv
        = (a_inv ≫ a) ≫ t1 ≫ (g_inv ≫ f_inv) := by simp only [Category.assoc]
      _ = (t1 ≫ t1_inv) ≫ a_inv ≫ e := by
            rw [ha, Category.id_comp, hpb]; simp only [Category.assoc]
      _ = a_inv ≫ e := by rw [ht1, Category.id_comp]
      _ = a_inv ≫ e ≫ (f ≫ f_inv) := by rw [hf, Category.comp_id]
      _ = a_inv ≫ e ≫ f ≫ (g ≫ g_inv) ≫ f_inv := by rw [hg, Category.id_comp]
      _ = ((a_inv ≫ (e ≫ f ≫ g)) ≫ g_inv) ≫ f_inv := by simp only [Category.assoc]
  calc a ≫ b ≫ c ≫ d
      = a ≫ (b ≫ t0) ≫ i := by rw [hu]; simp only [Category.assoc]
    _ = (a ≫ t1) ≫ h ≫ i := by rw [hnat]; simp only [Category.assoc]
    _ = e ≫ f ≫ g ≫ h ≫ i := by rw [hmid]; simp only [Category.assoc]

private theorem jacobianEnd_pullback_tgt {S A : Scheme.{u}} [A.Over S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    {U W : Scheme.{u}} (hU : U ⟶ A) (k : W ⟶ U) :
    (Scheme.Modules.pullback k).map
        ((asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
          (A ↘ S).differentials)).inv) ≫
      (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback hU).map ωA.inv) ≫
      (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackObjUnitIso hU).hom ≫
      (Scheme.Modules.pullbackObjUnitIso k).hom =
    (Scheme.Modules.pullbackExteriorPowerComparison k n).app _ ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullbackComp k hU).hom.app (A ↘ S).differentials) ≫
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (k ≫ hU) n).app
        (A ↘ S).differentials)).inv ≫
      (Scheme.Modules.pullback (k ≫ hU)).map ωA.inv ≫
      (Scheme.Modules.pullbackObjUnitIso (k ≫ hU)).hom := by
  have hpb :
      (Scheme.Modules.pullbackExteriorPowerComparison (k ≫ hU) n).app (A ↘ S).differentials ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullbackComp k hU).inv.app (A ↘ S).differentials) =
      (Scheme.Modules.pullbackComp k hU).inv.app
          ((SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials) ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app (A ↘ S).differentials) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison k n).app
          ((Scheme.Modules.pullback hU).obj (A ↘ S).differentials) :=
    TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp k hU n (A ↘ S).differentials
  have hunit_hU : (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackObjUnitIso hU).hom ≫
      (Scheme.Modules.pullbackObjUnitIso k).hom =
      (Scheme.Modules.pullbackComp k hU).hom.app (𝟙_ A.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso (k ≫ hU)).hom := by
    rw [← Scheme.Modules.pullbackObjUnitIso_comp k hU, Iso.hom_inv_id_app_assoc]
  have hnat : (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback hU).map ωA.inv) ≫
      (Scheme.Modules.pullbackComp k hU).hom.app (𝟙_ A.Modules) =
      (Scheme.Modules.pullbackComp k hU).hom.app
        ((SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials) ≫
      (Scheme.Modules.pullback (k ≫ hU)).map ωA.inv :=
    (Scheme.Modules.pullbackComp k hU).hom.naturality ωA.inv
  have ha :
      (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app (A ↘ S).differentials) ≫
        (Scheme.Modules.pullback k).map
          ((asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
            (A ↘ S).differentials)).inv) = 𝟙 _ :=
    ((Scheme.Modules.pullback k).mapIso
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
        (A ↘ S).differentials))).hom_inv_id
  have ht1 :
      (Scheme.Modules.pullbackComp k hU).hom.app
          ((SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials) ≫
        (Scheme.Modules.pullbackComp k hU).inv.app
          ((SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials) = 𝟙 _ :=
    (Scheme.Modules.pullbackComp k hU).hom_inv_id_app _
  have hf :
      (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullbackComp k hU).hom.app (A ↘ S).differentials) ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullbackComp k hU).inv.app (A ↘ S).differentials) = 𝟙 _ :=
    ((SheafOfModules.exteriorPower W.sheaf n).mapIso
      ((Scheme.Modules.pullbackComp k hU).app (A ↘ S).differentials)).hom_inv_id
  have hg :
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (k ≫ hU) n).app
          (A ↘ S).differentials)).inv ≫
        (Scheme.Modules.pullbackExteriorPowerComparison (k ≫ hU) n).app
          (A ↘ S).differentials = 𝟙 _ :=
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (k ≫ hU) n).app
      (A ↘ S).differentials)).inv_hom_id
  have _ : IsIso ((Scheme.Modules.pullback k).map
      ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app (A ↘ S).differentials)) :=
    ((Scheme.Modules.pullback k).mapIso
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
        (A ↘ S).differentials))).isIso_hom
  have _ : @IsIso W.Modules _ _ _ ((SheafOfModules.exteriorPower W.sheaf n).map
      ((Scheme.Modules.pullbackComp k hU).inv.app (A ↘ S).differentials)) :=
    ((SheafOfModules.exteriorPower W.sheaf n).mapIso
      ((Scheme.Modules.pullbackComp k hU).app (A ↘ S).differentials).symm).isIso_hom
  exact jacobian_tgt_chase (C := W.Modules) ha ht1 hf hg hpb hunit_hU hnat

private theorem functor_map_comp4_eq_comp2 {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M₁ M₂ M₃ M₄ M₅ M₆ : C}
    (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : M₃ ⟶ M₄) (d : M₄ ⟶ M₅)
    (e : M₁ ⟶ M₆) (f : M₆ ⟶ M₅)
    (h : a ≫ b ≫ c ≫ d = e ≫ f) :
    F.map a ≫ F.map b ≫ F.map c ≫ F.map d = F.map e ≫ F.map f := by
  have h1 : F.map (a ≫ b ≫ c ≫ d) = F.map a ≫ F.map b ≫ F.map c ≫ F.map d := by
    simp only [CategoryTheory.Functor.map_comp]
  have h2 : F.map (e ≫ f) = F.map e ≫ F.map f := CategoryTheory.Functor.map_comp F e f
  exact h1.symm.trans ((congrArg F.map h).trans h2)

private theorem functor_map_comp4_eq_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M₁ M₂ M₃ M₄ : C}
    (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : M₃ ⟶ M₄) (d : M₄ ⟶ M₁)
    (h : a ≫ b ≫ c ≫ d = 𝟙 M₁) :
    F.map a ≫ F.map b ≫ F.map c ≫ F.map d = 𝟙 (F.obj M₁) := by
  have h1 : F.map (a ≫ b ≫ c ≫ d) = F.map a ≫ F.map b ≫ F.map c ≫ F.map d := by
    simp only [CategoryTheory.Functor.map_comp]
  exact h1.symm.trans ((congrArg F.map h).trans (CategoryTheory.Functor.map_id F M₁))

private theorem functor_map_comp6_eq_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M₁ M₂ M₃ M₄ M₅ M₆ : C} (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : M₃ ⟶ M₄)
    (d : M₄ ⟶ M₅) (e : M₅ ⟶ M₆) (f : M₆ ⟶ M₁)
    (h : a ≫ b ≫ c ≫ d ≫ e ≫ f = 𝟙 M₁) :
    (F.map a ≫ F.map b ≫ F.map c) ≫ F.map d ≫ F.map e ≫ F.map f = 𝟙 (F.obj M₁) := by
  have h1 : F.map (a ≫ b ≫ c ≫ d ≫ e ≫ f) =
      (F.map a ≫ F.map b ≫ F.map c) ≫ F.map d ≫ F.map e ≫ F.map f := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  exact h1.symm.trans ((congrArg F.map h).trans (CategoryTheory.Functor.map_id F M₁))

private theorem comp_assoc4 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  simp only [Category.assoc]

private theorem jacobianEnd_pullback_inner {S A B : Scheme.{u}} [Scheme.Over A S] [Scheme.Over B S]
    (n : ℕ) {U W : Scheme.{u}} (hU : U ⟶ A) [Etale hU] (φ : U ⟶ B)
    (hφ : φ ≫ (B ↘ S) = hU ≫ (A ↘ S)) (k : W ⟶ U) [Etale k]
    (hψW : (k ≫ φ) ≫ (B ↘ S) = (k ≫ hU) ≫ (A ↘ S)) :
    (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullbackComp k φ).inv.app (B ↘ S).differentials) ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullback k).map (Scheme.Hom.differentialsPullback φ (B ↘ S))) ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullback k).map
          ((Scheme.Hom.differentialsCongr hφ).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv)) ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullbackComp k hU).hom.app (A ↘ S).differentials) =
    (SheafOfModules.exteriorPower W.sheaf n).map
        (Scheme.Hom.differentialsPullback (k ≫ φ) (B ↘ S)) ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Hom.differentialsCongr hψW).hom ≫
          (Scheme.Hom.differentialsPullbackEtaleIso (k ≫ hU) (A ↘ S)).inv) := by
  have hcomp_pb := Scheme.Hom.pullbackComp_hom_app_comp_differentialsPullback k φ (B ↘ S)
  have hdp_hU :
      (Scheme.Modules.pullbackComp k hU).hom.app (A ↘ S).differentials ≫
        (Scheme.Hom.differentialsPullbackEtaleIso (k ≫ hU) (A ↘ S)).hom =
      (Scheme.Modules.pullback k).map
          (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).hom ≫
        (Scheme.Hom.differentialsPullbackEtaleIso k (hU ≫ (A ↘ S))).hom ≫
        (Scheme.Hom.differentialsCongr (Category.assoc k hU (A ↘ S)).symm).hom := by
    simpa only [Scheme.Hom.differentialsPullbackEtaleIso_hom] using
      Scheme.Hom.pullbackComp_hom_app_comp_differentialsPullback k hU (A ↘ S)
  have hmain :
      (Scheme.Modules.pullbackComp k φ).inv.app (B ↘ S).differentials ≫
        (Scheme.Modules.pullback k).map (Scheme.Hom.differentialsPullback φ (B ↘ S)) ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Hom.differentialsCongr hφ).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv) ≫
        (Scheme.Modules.pullbackComp k hU).hom.app (A ↘ S).differentials =
      Scheme.Hom.differentialsPullback (k ≫ φ) (B ↘ S) ≫
        ((Scheme.Hom.differentialsCongr hψW).hom ≫
          (Scheme.Hom.differentialsPullbackEtaleIso (k ≫ hU) (A ↘ S)).inv) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp k φ).hom.app _),
      Iso.hom_inv_id_app_assoc,
      ← cancel_mono (Scheme.Hom.differentialsPullbackEtaleIso (k ≫ hU) (A ↘ S)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp k φ).hom.app _), hcomp_pb, hdp_hU]
    simp only [Category.assoc, CategoryTheory.Functor.map_comp]
    rw [← Category.assoc ((Scheme.Modules.pullback k).map
        (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv),
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rw [Scheme.Hom.differentialsPullbackEtaleIso_hom, ← Category.assoc
        ((Scheme.Modules.pullback k).map (Scheme.Hom.differentialsCongr hφ).hom),
      differentialsPullback_congr_natural hU φ hφ k]
    simp only [Category.assoc]
    congr 2
    rw [Scheme.Hom.differentialsCongr_trans, Scheme.Hom.differentialsCongr_trans]
  exact functor_map_comp4_eq_comp2 (SheafOfModules.exteriorPower W.sheaf n) _ _ _ _ _ _ hmain

private theorem functor_map_comp8 {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X0 X1 X2 X3 X4 X5 X6 X7 X8 : C}
    (f1 : X0 ⟶ X1) (f2 : X1 ⟶ X2) (f3 : X2 ⟶ X3) (f4 : X3 ⟶ X4)
    (f5 : X4 ⟶ X5) (f6 : X5 ⟶ X6) (f7 : X6 ⟶ X7) (f8 : X7 ⟶ X8) :
    F.map (f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7 ≫ f8) =
      F.map f1 ≫ F.map f2 ≫ F.map f3 ≫ F.map f4 ≫
        F.map f5 ≫ F.map f6 ≫ F.map f7 ≫ F.map f8 := by
  simp only [Functor.map_comp]

private theorem jacobian_pullback_chase {C : Type*} [Category C]
    {X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 Y1 Y2 Y3 Y4 Y5 Y5' Y6 Y7 Z1 : C}
    {a0 : X0 ⟶ X1} {a1 : X1 ⟶ X2} {a2 : X2 ⟶ X3} {a3 : X3 ⟶ X4}
    {a4 : X4 ⟶ X5} {a5 : X5 ⟶ X6} {a6 : X6 ⟶ X7} {a7 : X7 ⟶ X8}
    {a8 : X8 ⟶ X9} {a9 : X9 ⟶ Z1}
    {b0 : X0 ⟶ Y1} {t1 : Y1 ⟶ X2} {b1 : Y1 ⟶ Y2} {t2 : Y2 ⟶ X3}
    {b2 : Y2 ⟶ Y3} {w1 : Y3 ⟶ Y4} {w2 : Y4 ⟶ Y5} {w3 : Y5 ⟶ Y6}
    {w4 : Y6 ⟶ Y7} {tail : Y7 ⟶ Z1}
    {c1 : X4 ⟶ Y4} {c2 : X5 ⟶ Y5} {c3 : X6 ⟶ Y6}
    {b3 : Y3 ⟶ Y5'} {b4 : Y5' ⟶ Y7}
    (h1 : a0 ≫ a1 = b0 ≫ t1) (h2 : t1 ≫ a2 = b1 ≫ t2)
    (h3 : a6 ≫ a7 ≫ a8 ≫ a9 = c3 ≫ w4 ≫ tail)
    (h4 : a5 ≫ c3 = c2 ≫ w3) (h5 : a4 ≫ c2 = c1 ≫ w2)
    (h6 : t2 ≫ a3 ≫ c1 = b2 ≫ w1) (h7 : w1 ≫ w2 ≫ w3 ≫ w4 = b3 ≫ b4) :
    a0 ≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ≫ a9 =
      b0 ≫ b1 ≫ b2 ≫ b3 ≫ b4 ≫ tail := by
  calc a0 ≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ≫ a9
      = (a0 ≫ a1) ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ (a6 ≫ a7 ≫ a8 ≫ a9) := by
          simp only [Category.assoc]
    _ = b0 ≫ (t1 ≫ a2) ≫ a3 ≫ a4 ≫ (a5 ≫ c3) ≫ w4 ≫ tail := by
        rw [h1, h3]; simp only [Category.assoc]
    _ = b0 ≫ b1 ≫ t2 ≫ a3 ≫ (a4 ≫ c2) ≫ w3 ≫ w4 ≫ tail := by
        rw [h2, h4]; simp only [Category.assoc]
    _ = b0 ≫ b1 ≫ (t2 ≫ a3 ≫ c1) ≫ w2 ≫ w3 ≫ w4 ≫ tail := by
        rw [h5]; simp only [Category.assoc]
    _ = b0 ≫ b1 ≫ b2 ≫ (w1 ≫ w2 ≫ w3 ≫ w4) ≫ tail := by
        rw [h6]; simp only [Category.assoc]
    _ = b0 ≫ b1 ≫ b2 ≫ b3 ≫ b4 ≫ tail := by
        rw [h7]; simp only [Category.assoc]

private theorem jacobian_symm_chase {C : Type*} [Category C]
    {X0 X1 X2 X3 X4 X4' X5 X6 X7 X8 : C}
    {uB_inv : X0 ⟶ X1} {pB_hom : X1 ⟶ X2} {cB : X2 ⟶ X3}
    {eB1 : X3 ⟶ X4} {eB2 : X4 ⟶ X5} {cA_inv : X5 ⟶ X6}
    {pA_inv : X6 ⟶ X7} {uA : X7 ⟶ X8}
    {uA_inv : X8 ⟶ X7} {pA_hom : X7 ⟶ X6} {cA : X6 ⟶ X5}
    {eA1 : X5 ⟶ X4'} {eA2 : X4' ⟶ X3} {cB_inv : X3 ⟶ X2}
    {pB_inv : X2 ⟶ X1} {uB : X1 ⟶ X0}
    (huA : uA ≫ uA_inv = 𝟙 X7) (hpA : pA_inv ≫ pA_hom = 𝟙 X6)
    (hcA : cA_inv ≫ cA = 𝟙 X5) (he : eB1 ≫ eB2 ≫ eA1 ≫ eA2 = 𝟙 X3)
    (hcB : cB ≫ cB_inv = 𝟙 X2) (hpB : pB_hom ≫ pB_inv = 𝟙 X1)
    (huB : uB_inv ≫ uB = 𝟙 X0) :
    (uB_inv ≫ pB_hom ≫ cB ≫ eB1 ≫ eB2 ≫ cA_inv ≫ pA_inv ≫ uA) ≫
      (uA_inv ≫ pA_hom ≫ cA ≫ eA1 ≫ eA2 ≫ cB_inv ≫ pB_inv ≫ uB) = 𝟙 X0 := by
  simp only [Category.assoc]
  rw [← Category.assoc uA, huA, Category.id_comp,
    ← Category.assoc pA_inv, hpA, Category.id_comp,
    ← Category.assoc cA_inv, hcA, Category.id_comp,
    ← Category.assoc eB1, ← Category.assoc (eB1 ≫ eB2),
    ← Category.assoc ((eB1 ≫ eB2) ≫ eA1),
    Category.assoc eB1, Category.assoc eB1, Category.assoc eB2, he, Category.id_comp,
    ← Category.assoc cB, hcB, Category.id_comp,
    ← Category.assoc pB_hom, hpB, Category.id_comp, huB]

end Helpers

public section

/-- The Jacobian endomorphism `𝟙_ U.Modules ⟶ 𝟙_ U.Modules` of a relative morphism `φ : U ⟶ B`
over `S` (with `hU : U ⟶ A` étale and `φ ≫ (B ↘ S) = hU ≫ (A ↘ S)`) induced by trivializations
`ωA, ωB` of `⋀^n Ω_{A/S}` and `⋀^n Ω_{B/S}`. -/
noncomputable def jacobianEnd {S A B : Scheme.{u}} [Scheme.Over A S] [Scheme.Over B S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    (ωB : 𝟙_ B.Modules ≅
      (SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials)
    {U : Scheme.{u}} (hU : U ⟶ A) [Etale hU] (φ : U ⟶ B)
    (hφ : φ ≫ (B ↘ S) = hU ≫ (A ↘ S)) :
    𝟙_ U.Modules ⟶ 𝟙_ U.Modules :=
  (Scheme.Modules.pullbackObjUnitIso φ).inv ≫
    (Scheme.Modules.pullback φ).map ωB.hom ≫
    (Scheme.Modules.pullbackExteriorPowerComparison φ n).app (B ↘ S).differentials ≫
    (SheafOfModules.exteriorPower U.sheaf n).map (Scheme.Hom.differentialsPullback φ (B ↘ S)) ≫
    (SheafOfModules.exteriorPower U.sheaf n).map
      ((Scheme.Hom.differentialsCongr hφ).hom ≫
        (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv) ≫
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
      (A ↘ S).differentials)).inv ≫
    (Scheme.Modules.pullback hU).map ωA.inv ≫
    (Scheme.Modules.pullbackObjUnitIso hU).hom

/-- Definitional unfolding of `jacobianEnd` into its eight-step composite of unit-sheaf pullback,
exterior-power pullback comparison, `n`-th exterior power of `differentialsPullback`, and
sheaf trivializations. -/
theorem jacobianEnd_def {S A B : Scheme.{u}} [Scheme.Over A S] [Scheme.Over B S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    (ωB : 𝟙_ B.Modules ≅
      (SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials)
    {U : Scheme.{u}} (hU : U ⟶ A) [Etale hU] (φ : U ⟶ B)
    (hφ : φ ≫ (B ↘ S) = hU ≫ (A ↘ S)) :
    jacobianEnd ωA ωB hU φ hφ =
      (Scheme.Modules.pullbackObjUnitIso φ).inv ≫
        (Scheme.Modules.pullback φ).map ωB.hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison φ n).app (B ↘ S).differentials ≫
        (SheafOfModules.exteriorPower U.sheaf n).map
          (Scheme.Hom.differentialsPullback φ (B ↘ S)) ≫
        (SheafOfModules.exteriorPower U.sheaf n).map
          ((Scheme.Hom.differentialsCongr hφ).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv) ≫
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
          (A ↘ S).differentials)).inv ≫
        (Scheme.Modules.pullback hU).map ωA.inv ≫
        (Scheme.Modules.pullbackObjUnitIso hU).hom := by
  rfl

/-- If `jacobianEnd ωA ωB hU φ hφ` is an isomorphism, then the induced map on `n`-th exterior
powers `(SheafOfModules.exteriorPower U.sheaf n).map (Scheme.Hom.differentialsPullback φ (B ↘ S))`
is an isomorphism. -/
theorem isIso_exteriorPower_of_isIso_jacobianEnd {S A B : Scheme.{u}}
    [Scheme.Over A S] [Scheme.Over B S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    (ωB : 𝟙_ B.Modules ≅
      (SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials)
    {U : Scheme.{u}} (hU : U ⟶ A) [Etale hU] (φ : U ⟶ B)
    (hφ : φ ≫ (B ↘ S) = hU ≫ (A ↘ S))
    (hIso : IsIso (jacobianEnd ωA ωB hU φ hφ)) :
    IsIso ((SheafOfModules.exteriorPower U.sheaf n).map
      (Scheme.Hom.differentialsPullback φ (B ↘ S))) := by
  have _ : IsIso ((Scheme.Modules.pullback φ).map ωB.hom) :=
    ((Scheme.Modules.pullback φ).mapIso ωB).isIso_hom
  have _ : IsIso ((Scheme.Modules.pullback hU).map ωA.inv) :=
    ((Scheme.Modules.pullback hU).mapIso ωA.symm).isIso_hom
  let c1 : (SheafOfModules.exteriorPower U.sheaf n).obj (φ ≫ (B ↘ S)).differentials ⟶
      (SheafOfModules.exteriorPower U.sheaf n).obj
        ((Scheme.Modules.pullback hU).obj (A ↘ S).differentials) :=
    (SheafOfModules.exteriorPower U.sheaf n).map
      ((Scheme.Hom.differentialsCongr hφ).hom ≫
        (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv)
  have _ : @IsIso U.Modules _ _ _ c1 :=
    ((SheafOfModules.exteriorPower U.sheaf n).mapIso
      (Scheme.Hom.differentialsCongr hφ ≪≫
        (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).symm)).isIso_hom
  let a : 𝟙_ U.Modules ⟶ _ := (Scheme.Modules.pullbackObjUnitIso φ).inv ≫
    (Scheme.Modules.pullback φ).map ωB.hom ≫
    (Scheme.Modules.pullbackExteriorPowerComparison φ n).app (B ↘ S).differentials
  let b : (SheafOfModules.exteriorPower U.sheaf n).obj
        ((Scheme.Modules.pullback φ).obj (B ↘ S).differentials) ⟶
      (SheafOfModules.exteriorPower U.sheaf n).obj (φ ≫ (B ↘ S)).differentials :=
    (SheafOfModules.exteriorPower U.sheaf n).map
      (Scheme.Hom.differentialsPullback φ (B ↘ S))
  let c : (SheafOfModules.exteriorPower U.sheaf n).obj (φ ≫ (B ↘ S)).differentials ⟶
      𝟙_ U.Modules :=
    c1 ≫
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
      (A ↘ S).differentials)).inv ≫
    (Scheme.Modules.pullback hU).map ωA.inv ≫
    (Scheme.Modules.pullbackObjUnitIso hU).hom
  have hEq : jacobianEnd ωA ωB hU φ hφ = a ≫ b ≫ c := by
    rw [jacobianEnd_def]
    dsimp only [a, b, c, c1]
    simp only [Category.assoc]
    rfl
  rw [hEq] at hIso
  have _ : @IsIso U.Modules _ _ _ a := by
    dsimp only [a]; exact IsIso.comp_isIso
  have _ : @IsIso U.Modules _ _ _ c := by
    dsimp only [c]
    have _ : @IsIso U.Modules _ _ _ ((Scheme.Modules.pullback hU).map ωA.inv ≫
        (Scheme.Modules.pullbackObjUnitIso hU).hom) := IsIso.comp_isIso
    have _ : @IsIso U.Modules _ _ _
        ((asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
          (A ↘ S).differentials)).inv ≫
        (Scheme.Modules.pullback hU).map ωA.inv ≫
        (Scheme.Modules.pullbackObjUnitIso hU).hom) := IsIso.comp_isIso
    exact IsIso.comp_isIso
  exact isIso_mid (C := U.Modules) a b c hIso

/-- Pulling back `jacobianEnd ωA ωB hU φ hφ` along an étale morphism `k : W ⟶ U` and conjugating
by `Scheme.Modules.pullbackObjUnitIso k` equals `jacobianEnd ωA ωB hW ψW hψW` whenever
`k ≫ hU = hW` (with `hW` étale) and `k ≫ φ = ψW`. -/
theorem jacobianEnd_pullback {S A B : Scheme.{u}} [Scheme.Over A S] [Scheme.Over B S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    (ωB : 𝟙_ B.Modules ≅
      (SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials)
    {U W : Scheme.{u}} (hU : U ⟶ A) [Etale hU] (φ : U ⟶ B)
    (hφ : φ ≫ (B ↘ S) = hU ≫ (A ↘ S))
    (k : W ⟶ U) [Etale k] (hW : W ⟶ A) [Etale hW] (ψW : W ⟶ B)
    (hkA : k ≫ hU = hW) (hkB : k ≫ φ = ψW)
    (hψW : ψW ≫ (B ↘ S) = hW ≫ (A ↘ S)) :
    (Scheme.Modules.pullbackObjUnitIso k).inv ≫
      (Scheme.Modules.pullback k).map (jacobianEnd ωA ωB hU φ hφ) ≫
      (Scheme.Modules.pullbackObjUnitIso k).hom =
    jacobianEnd ωA ωB hW ψW hψW := by
  subst hkA; subst hkB
  have hSrc_rew :
      (Scheme.Modules.pullbackComp k φ).inv.app
          ((SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials) ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackExteriorPowerComparison φ n).app (B ↘ S).differentials) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison k n).app
          ((Scheme.Modules.pullback φ).obj (B ↘ S).differentials) =
      (Scheme.Modules.pullbackExteriorPowerComparison (k ≫ φ) n).app (B ↘ S).differentials ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullbackComp k φ).inv.app (B ↘ S).differentials) :=
    (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp k φ n
      (B ↘ S).differentials).symm
  have hmid :
      (Scheme.Modules.pullback k).map
          ((SheafOfModules.exteriorPower U.sheaf n).map
            (Scheme.Hom.differentialsPullback φ (B ↘ S))) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison k n).app _ =
      (Scheme.Modules.pullbackExteriorPowerComparison k n).app _ ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullback k).map (Scheme.Hom.differentialsPullback φ (B ↘ S))) :=
    (Scheme.Modules.pullbackExteriorPowerComparison k n).naturality
      (Scheme.Hom.differentialsPullback φ (B ↘ S))
  have hright_nat :
      (Scheme.Modules.pullback k).map
          ((SheafOfModules.exteriorPower U.sheaf n).map
            ((Scheme.Hom.differentialsCongr hφ).hom ≫
              (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison k n).app _ =
      (Scheme.Modules.pullbackExteriorPowerComparison k n).app _ ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullback k).map ((Scheme.Hom.differentialsCongr hφ).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv)) :=
    (Scheme.Modules.pullbackExteriorPowerComparison k n).naturality
      ((Scheme.Hom.differentialsCongr hφ).hom ≫
        (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv)
  have hunit_φ : (Scheme.Modules.pullbackObjUnitIso k).inv ≫
      (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackObjUnitIso φ).inv =
      (Scheme.Modules.pullbackObjUnitIso (k ≫ φ)).inv ≫
        (Scheme.Modules.pullbackComp k φ).inv.app (𝟙_ B.Modules) := by
    rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp k φ, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hnat_ωB :
      (Scheme.Modules.pullbackComp k φ).inv.app (𝟙_ B.Modules) ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback φ).map ωB.hom) =
      (Scheme.Modules.pullback (k ≫ φ)).map ωB.hom ≫
        (Scheme.Modules.pullbackComp k φ).inv.app _ :=
    ((Scheme.Modules.pullbackComp k φ).inv.naturality ωB.hom).symm
  have hTgt := jacobianEnd_pullback_tgt ωA hU k
  have hInner := jacobianEnd_pullback_inner n hU φ hφ k hψW
  have hpb_eq :
      (Scheme.Modules.pullback k).map (jacobianEnd ωA ωB hU φ hφ) =
        (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackObjUnitIso φ).inv ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback φ).map ωB.hom) ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackExteriorPowerComparison φ n).app (B ↘ S).differentials) ≫
        (Scheme.Modules.pullback k).map
          ((SheafOfModules.exteriorPower U.sheaf n).map
            (Scheme.Hom.differentialsPullback φ (B ↘ S))) ≫
        (Scheme.Modules.pullback k).map
          ((SheafOfModules.exteriorPower U.sheaf n).map
            ((Scheme.Hom.differentialsCongr hφ).hom ≫
              (Scheme.Hom.differentialsPullbackEtaleIso hU (A ↘ S)).inv)) ≫
        (Scheme.Modules.pullback k).map
          (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU n).app
            (A ↘ S).differentials)).inv ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback hU).map ωA.inv) ≫
        (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackObjUnitIso hU).hom :=
    functor_map_comp8 (Scheme.Modules.pullback k) _ _ _ _ _ _ _ _
  refine (congrArg (fun m ↦ (Scheme.Modules.pullbackObjUnitIso k).inv ≫ m ≫
      (Scheme.Modules.pullbackObjUnitIso k).hom) hpb_eq).trans ?_
  exact jacobian_pullback_chase (C := W.Modules) hunit_φ hnat_ωB hTgt hright_nat hmid hSrc_rew
    hInner

/-- Composing `jacobianEnd ωA ωB hA hB hcomm` with `jacobianEnd ωB ωA hB hA hcomm.symm` when both
`hA : W ⟶ A` and `hB : W ⟶ B` are étale yields `𝟙 (𝟙_ W.Modules)`. -/
theorem jacobianEnd_comp_symm {S A B : Scheme.{u}} [Scheme.Over A S] [Scheme.Over B S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    (ωB : 𝟙_ B.Modules ≅
      (SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials)
    {W : Scheme.{u}} (hA : W ⟶ A) [Etale hA] (hB : W ⟶ B) [Etale hB]
    (hcomm : hB ≫ (B ↘ S) = hA ≫ (A ↘ S)) :
    jacobianEnd ωA ωB hA hB hcomm ≫ jacobianEnd ωB ωA hB hA hcomm.symm =
      𝟙 (𝟙_ W.Modules) := by
  have hpA : (Scheme.Modules.pullback hA).map ωA.inv ≫
      (Scheme.Modules.pullback hA).map ωA.hom = 𝟙 _ :=
    ((Scheme.Modules.pullback hA).mapIso ωA).inv_hom_id
  have hpB : (Scheme.Modules.pullback hB).map ωB.hom ≫
      (Scheme.Modules.pullback hB).map ωB.inv = 𝟙 _ :=
    ((Scheme.Modules.pullback hB).mapIso ωB).hom_inv_id
  have hcA :
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hA n).app
        (A ↘ S).differentials)).inv ≫
      (Scheme.Modules.pullbackExteriorPowerComparison hA n).app (A ↘ S).differentials = 𝟙 _ :=
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hA n).app
      (A ↘ S).differentials)).inv_hom_id
  have hcB :
      (Scheme.Modules.pullbackExteriorPowerComparison hB n).app (B ↘ S).differentials ≫
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hB n).app
        (B ↘ S).differentials)).inv = 𝟙 _ :=
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hB n).app
      (B ↘ S).differentials)).hom_inv_id
  have he :
      (SheafOfModules.exteriorPower W.sheaf n).map
          (Scheme.Hom.differentialsPullback hB (B ↘ S)) ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Hom.differentialsCongr hcomm).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hA (A ↘ S)).inv) ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          (Scheme.Hom.differentialsPullback hA (A ↘ S)) ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Hom.differentialsCongr hcomm.symm).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hB (B ↘ S)).inv) = 𝟙 _ := by
    have hinner :
        Scheme.Hom.differentialsPullback hB (B ↘ S) ≫
          ((Scheme.Hom.differentialsCongr hcomm).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hA (A ↘ S)).inv) ≫
          Scheme.Hom.differentialsPullback hA (A ↘ S) ≫
          ((Scheme.Hom.differentialsCongr hcomm.symm).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hB (B ↘ S)).inv) = 𝟙 _ := by
      have hA_inv : (Scheme.Hom.differentialsPullbackEtaleIso hA (A ↘ S)).inv ≫
          Scheme.Hom.differentialsPullback hA (A ↘ S) = 𝟙 _ := by
        rw [← Scheme.Hom.differentialsPullbackEtaleIso_hom, Iso.inv_hom_id]
      simp only [Category.assoc]
      rw [← Category.assoc (Scheme.Hom.differentialsPullbackEtaleIso hA (A ↘ S)).inv, hA_inv,
        Category.id_comp, ← Category.assoc (Scheme.Hom.differentialsCongr hcomm).hom,
        Scheme.Hom.differentialsCongr_trans, Scheme.Hom.differentialsCongr_refl, Iso.refl_hom,
        Category.id_comp, ← Scheme.Hom.differentialsPullbackEtaleIso_hom, Iso.hom_inv_id]
    exact functor_map_comp4_eq_id (SheafOfModules.exteriorPower W.sheaf n) _ _ _ _ hinner
  rw [jacobianEnd_def, jacobianEnd_def]
  exact jacobian_symm_chase (C := W.Modules) (Scheme.Modules.pullbackObjUnitIso hA).hom_inv_id
    hpA hcA he hcB hpB (Scheme.Modules.pullbackObjUnitIso hB).inv_hom_id

/-- Chain rule for `jacobianEnd` without requiring étaleness on the intermediate morphism `g` or
on `hB`: if `g ≫ hU₂ = hB` and `g ≫ φ₂ = hA` with `hU₂` and `hA` étale, then pulling back
`jacobianEnd ωB ωA hU₂ φ₂ hφ₂` along `g` and composing with `jacobianEnd ωA ωB hA hB hcomm`
equals `𝟙 (𝟙_ W.Modules)`. -/
theorem jacobianEnd_pullback_comp_chain {S A B : Scheme.{u}}
    [Scheme.Over A S] [Scheme.Over B S] {n : ℕ}
    (ωA : 𝟙_ A.Modules ≅
      (SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials)
    (ωB : 𝟙_ B.Modules ≅
      (SheafOfModules.exteriorPower B.sheaf n).obj (B ↘ S).differentials)
    {U₂ W : Scheme.{u}} (hU₂ : U₂ ⟶ B) [Etale hU₂] (φ₂ : U₂ ⟶ A)
    (hφ₂ : φ₂ ≫ (A ↘ S) = hU₂ ≫ (B ↘ S))
    (g : W ⟶ U₂) (hA : W ⟶ A) [Etale hA] (hB : W ⟶ B)
    (hgA : g ≫ φ₂ = hA) (hgB : g ≫ hU₂ = hB)
    (hcomm : hB ≫ (B ↘ S) = hA ≫ (A ↘ S)) :
    ((Scheme.Modules.pullbackObjUnitIso g).inv ≫
      (Scheme.Modules.pullback g).map (jacobianEnd ωB ωA hU₂ φ₂ hφ₂) ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom) ≫
    jacobianEnd ωA ωB hA hB hcomm = 𝟙 (𝟙_ W.Modules) := by
  subst hgA; subst hgB
  have hSrc_rew :
      (Scheme.Modules.pullbackComp g φ₂).inv.app
          ((SheafOfModules.exteriorPower A.sheaf n).obj (A ↘ S).differentials) ≫
        (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullbackExteriorPowerComparison φ₂ n).app (A ↘ S).differentials) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g n).app
          ((Scheme.Modules.pullback φ₂).obj (A ↘ S).differentials) =
      (Scheme.Modules.pullbackExteriorPowerComparison (g ≫ φ₂) n).app (A ↘ S).differentials ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullbackComp g φ₂).inv.app (A ↘ S).differentials) :=
    (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp g φ₂ n
      (A ↘ S).differentials).symm
  have hmid :
      (Scheme.Modules.pullback g).map
          ((SheafOfModules.exteriorPower U₂.sheaf n).map
            (Scheme.Hom.differentialsPullback φ₂ (A ↘ S))) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g n).app _ =
      (Scheme.Modules.pullbackExteriorPowerComparison g n).app _ ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullback g).map (Scheme.Hom.differentialsPullback φ₂ (A ↘ S))) :=
    (Scheme.Modules.pullbackExteriorPowerComparison g n).naturality
      (Scheme.Hom.differentialsPullback φ₂ (A ↘ S))
  have hright_nat :
      (Scheme.Modules.pullback g).map
          ((SheafOfModules.exteriorPower U₂.sheaf n).map
            ((Scheme.Hom.differentialsCongr hφ₂).hom ≫
              (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g n).app _ =
      (Scheme.Modules.pullbackExteriorPowerComparison g n).app _ ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Modules.pullback g).map ((Scheme.Hom.differentialsCongr hφ₂).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv)) :=
    (Scheme.Modules.pullbackExteriorPowerComparison g n).naturality
      ((Scheme.Hom.differentialsCongr hφ₂).hom ≫
        (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv)
  have hunit_φ₂ : (Scheme.Modules.pullbackObjUnitIso g).inv ≫
      (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso φ₂).inv =
      (Scheme.Modules.pullbackObjUnitIso (g ≫ φ₂)).inv ≫
        (Scheme.Modules.pullbackComp g φ₂).inv.app (𝟙_ A.Modules) := by
    rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp g φ₂, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hnat_ωA :
      (Scheme.Modules.pullbackComp g φ₂).inv.app (𝟙_ A.Modules) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback φ₂).map ωA.hom) =
      (Scheme.Modules.pullback (g ≫ φ₂)).map ωA.hom ≫
        (Scheme.Modules.pullbackComp g φ₂).inv.app _ :=
    ((Scheme.Modules.pullbackComp g φ₂).inv.naturality ωA.hom).symm
  have hTgt := jacobianEnd_pullback_tgt ωB hU₂ g
  have hpb_eq :
      (Scheme.Modules.pullback g).map (jacobianEnd ωB ωA hU₂ φ₂ hφ₂) =
        (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso φ₂).inv ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback φ₂).map ωA.hom) ≫
        (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullbackExteriorPowerComparison φ₂ n).app (A ↘ S).differentials) ≫
        (Scheme.Modules.pullback g).map
          ((SheafOfModules.exteriorPower U₂.sheaf n).map
            (Scheme.Hom.differentialsPullback φ₂ (A ↘ S))) ≫
        (Scheme.Modules.pullback g).map
          ((SheafOfModules.exteriorPower U₂.sheaf n).map
            ((Scheme.Hom.differentialsCongr hφ₂).hom ≫
              (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv)) ≫
        (Scheme.Modules.pullback g).map
          (asIso ((Scheme.Modules.pullbackExteriorPowerComparison hU₂ n).app
            (B ↘ S).differentials)).inv ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback hU₂).map ωB.inv) ≫
        (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso hU₂).hom :=
    functor_map_comp8 (Scheme.Modules.pullback g) _ _ _ _ _ _ _ _
  let mid1 :=
    (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullbackComp g φ₂).inv.app (A ↘ S).differentials) ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullback g).map (Scheme.Hom.differentialsPullback φ₂ (A ↘ S))) ≫
      (SheafOfModules.exteriorPower W.sheaf n).map
        ((Scheme.Modules.pullback g).map
          ((Scheme.Hom.differentialsCongr hφ₂).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv))
  let mid2 :=
    (SheafOfModules.exteriorPower W.sheaf n).map
      ((Scheme.Modules.pullbackComp g hU₂).hom.app (B ↘ S).differentials)
  have hfirst :
      (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (jacobianEnd ωB ωA hU₂ φ₂ hφ₂) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullbackObjUnitIso (g ≫ φ₂)).inv ≫
        (Scheme.Modules.pullback (g ≫ φ₂)).map ωA.hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison (g ≫ φ₂) n).app (A ↘ S).differentials ≫
        mid1 ≫ mid2 ≫
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (g ≫ hU₂) n).app
          (B ↘ S).differentials)).inv ≫
        (Scheme.Modules.pullback (g ≫ hU₂)).map ωB.inv ≫
        (Scheme.Modules.pullbackObjUnitIso (g ≫ hU₂)).hom := by
    refine (congrArg (fun m ↦ (Scheme.Modules.pullbackObjUnitIso g).inv ≫ m ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom) hpb_eq).trans ?_
    exact jacobian_pullback_chase (C := W.Modules) hunit_φ₂ hnat_ωA hTgt hright_nat hmid hSrc_rew
      (comp_assoc4 (C := W.Modules) _ _ _ _)
  rw [hfirst]
  have hpB : (Scheme.Modules.pullback (g ≫ hU₂)).map ωB.inv ≫
      (Scheme.Modules.pullback (g ≫ hU₂)).map ωB.hom = 𝟙 _ :=
    ((Scheme.Modules.pullback (g ≫ hU₂)).mapIso ωB).inv_hom_id
  have hpA : (Scheme.Modules.pullback (g ≫ φ₂)).map ωA.hom ≫
      (Scheme.Modules.pullback (g ≫ φ₂)).map ωA.inv = 𝟙 _ :=
    ((Scheme.Modules.pullback (g ≫ φ₂)).mapIso ωA).hom_inv_id
  have hcB :
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (g ≫ hU₂) n).app
        (B ↘ S).differentials)).inv ≫
      (Scheme.Modules.pullbackExteriorPowerComparison (g ≫ hU₂) n).app
        (B ↘ S).differentials = 𝟙 _ :=
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (g ≫ hU₂) n).app
      (B ↘ S).differentials)).inv_hom_id
  have hcA :
      (Scheme.Modules.pullbackExteriorPowerComparison (g ≫ φ₂) n).app (A ↘ S).differentials ≫
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (g ≫ φ₂) n).app
        (A ↘ S).differentials)).inv = 𝟙 _ :=
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison (g ≫ φ₂) n).app
      (A ↘ S).differentials)).hom_inv_id
  have he :
      mid1 ≫ mid2 ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          (Scheme.Hom.differentialsPullback (g ≫ hU₂) (B ↘ S)) ≫
        (SheafOfModules.exteriorPower W.sheaf n).map
          ((Scheme.Hom.differentialsCongr hcomm).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso (g ≫ φ₂) (A ↘ S)).inv) = 𝟙 _ := by
    have hinner :
        (Scheme.Modules.pullbackComp g φ₂).inv.app (A ↘ S).differentials ≫
          (Scheme.Modules.pullback g).map (Scheme.Hom.differentialsPullback φ₂ (A ↘ S)) ≫
          (Scheme.Modules.pullback g).map
            ((Scheme.Hom.differentialsCongr hφ₂).hom ≫
              (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv) ≫
          (Scheme.Modules.pullbackComp g hU₂).hom.app (B ↘ S).differentials ≫
          Scheme.Hom.differentialsPullback (g ≫ hU₂) (B ↘ S) ≫
          ((Scheme.Hom.differentialsCongr hcomm).hom ≫
            (Scheme.Hom.differentialsPullbackEtaleIso (g ≫ φ₂) (A ↘ S)).inv) = 𝟙 _ := by
      rw [← cancel_epi ((Scheme.Modules.pullbackComp g φ₂).hom.app _),
        ← cancel_mono (Scheme.Hom.differentialsPullbackEtaleIso (g ≫ φ₂) (A ↘ S)).hom]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← Category.assoc ((Scheme.Modules.pullbackComp g hU₂).hom.app _),
        Scheme.Hom.pullbackComp_hom_app_comp_differentialsPullback g hU₂ (B ↘ S)]
      simp only [Category.assoc, CategoryTheory.Functor.map_comp]
      rw [← Category.assoc ((Scheme.Modules.pullback g).map
          (Scheme.Hom.differentialsPullbackEtaleIso hU₂ (B ↘ S)).inv),
        ← CategoryTheory.Functor.map_comp,
        ← Scheme.Hom.differentialsPullbackEtaleIso_hom hU₂ (B ↘ S),
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← Category.assoc ((Scheme.Modules.pullback g).map
          (Scheme.Hom.differentialsCongr hφ₂).hom),
        differentialsPullback_congr_natural hU₂ φ₂ hφ₂ g]
      simp only [Category.assoc]
      rw [Scheme.Hom.differentialsCongr_trans, Scheme.Hom.differentialsCongr_trans,
        Scheme.Hom.differentialsPullbackEtaleIso_hom (g ≫ φ₂) (A ↘ S),
        Scheme.Hom.pullbackComp_hom_app_comp_differentialsPullback g φ₂ (A ↘ S)]
    exact functor_map_comp6_eq_id (SheafOfModules.exteriorPower W.sheaf n)
      _ _ _ _ _ _ hinner
  rw [jacobianEnd_def]
  exact jacobian_symm_chase (C := W.Modules)
    (Scheme.Modules.pullbackObjUnitIso (g ≫ hU₂)).hom_inv_id
    hpB hcB he hcA hpA (Scheme.Modules.pullbackObjUnitIso (g ≫ φ₂)).inv_hom_id

/-- Evaluating the pullback of a unit-sheaf endomorphism `α : 𝟙_ U.Modules ⟶ 𝟙_ U.Modules` along
`k : W ⟶ U` (conjugated by `Scheme.Modules.pullbackObjUnitIso k`) on global sections at `1` equals
`k.appTop (α.app ⊤ 1)`. -/
theorem pullback_unit_scalar {U W : Scheme.{u}} (k : W ⟶ U)
    (α : 𝟙_ U.Modules ⟶ 𝟙_ U.Modules) :
    ((Scheme.Modules.pullbackObjUnitIso k).inv ≫
      (Scheme.Modules.pullback k).map α ≫
      (Scheme.Modules.pullbackObjUnitIso k).hom).app ⊤ (1 : Γ(W, ⊤)) =
    k.appTop (α.app ⊤ (1 : Γ(U, ⊤))) := by
  let u : Γ(U, ⊤) := α.app ⊤ (1 : Γ(U, ⊤))
  have hα : α = Scheme.Modules.globalSectionsSmul (𝟙_ U.Modules) u := by
    apply homFromUnit_ext
    have happ := ConcreteCategory.congr_hom
      (Scheme.Modules.globalSectionsSmul_app (𝟙_ U.Modules) u ⊤) (1 : Γ(U, ⊤))
    refine Eq.trans rfl (happ.trans ?_).symm
    change U.presheaf.map (homOfLE (le_top : (⊤ : U.Opens) ≤ ⊤)).op u * 1 = u
    have hi : (homOfLE (le_top : (⊤ : U.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : U.Opens)) := rfl
    rw [hi, U.presheaf.map_id, CommRingCat.id_apply, mul_one]
  have heq : (Scheme.Modules.pullbackObjUnitIso k).inv ≫
      (Scheme.Modules.pullback k).map α ≫
      (Scheme.Modules.pullbackObjUnitIso k).hom =
      Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (k.appTop u) := by
    rw [hα, Scheme.Modules.pullback_map_globalSectionsSmul,
      Scheme.Modules.globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
  rw [heq]
  have happ := ConcreteCategory.congr_hom
    (Scheme.Modules.globalSectionsSmul_app (𝟙_ W.Modules) (k.appTop u) ⊤) (1 : Γ(W, ⊤))
  refine happ.trans ?_
  change W.presheaf.map (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)).op (k.appTop u) * 1 =
    k.appTop u
  have hi : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : W.Opens)) := rfl
  rw [hi, W.presheaf.map_id, CommRingCat.id_apply, mul_one]

/-- Evaluating the composition `α ≫ β` of two unit-sheaf endomorphisms on global sections at `1`
yields `b * a` when `α.app ⊤ 1 = a` and `β.app ⊤ 1 = b`. -/
theorem comp_unit_app_top_one {W : Scheme.{u}} (α β : 𝟙_ W.Modules ⟶ 𝟙_ W.Modules)
    (a b : Γ(W, ⊤)) (ha : α.app ⊤ (1 : Γ(W, ⊤)) = a)
    (hb : β.app ⊤ (1 : Γ(W, ⊤)) = b) :
    (α ≫ β).app ⊤ (1 : Γ(W, ⊤)) = b * a := by
  have h1 : (α ≫ β).app ⊤ (1 : Γ(W, ⊤)) = β.app ⊤ (α.app ⊤ (1 : Γ(W, ⊤))) := rfl
  rw [h1, ha]
  have hβ : β = homFromUnitSection (M := 𝟙_ W.Modules) b := by
    apply homFromUnit_ext
    exact hb.trans (homFromUnitSection_app_top_one (M := 𝟙_ W.Modules) b).symm
  rw [hβ]
  refine (homFromUnitSection_app_apply (M := 𝟙_ W.Modules) b ⊤ a).trans ?_
  change a * W.presheaf.map (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)).op b = b * a
  have hi : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : W.Opens)) := rfl
  rw [hi, W.presheaf.map_id, CommRingCat.id_apply, mul_comm]

/-- For an open immersion `k : G ⟶ U` with `G` nonempty and `U` integral, `k.appTop` is
injective. -/
theorem injective_appTop_of_isOpenImmersion {G U : Scheme.{u}} [hG : Nonempty G] [IsIntegral U]
    (k : G ⟶ U) [IsOpenImmersion k] : Function.Injective k.appTop := by
  intro a₁ a₂ ha
  have h1 : k.opensRange.ι.appTop a₁ = k.opensRange.ι.appTop a₂ := by
    have heq : k.appTop = k.opensRange.ι.appTop ≫ k.isoOpensRange.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, Scheme.Hom.isoOpensRange_hom_ι]
    rw [heq, CommRingCat.comp_apply, CommRingCat.comp_apply] at ha
    have hinv := congrArg k.isoOpensRange.inv.appTop ha
    have hcancel : ∀ x, k.isoOpensRange.inv.appTop (k.isoOpensRange.hom.appTop x) = x :=
      fun x ↦ by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
        Scheme.Hom.id_appTop, CommRingCat.id_apply]
    simpa only [hcancel] using hinv
  rw [Scheme.Opens.ι_appTop] at h1
  have _ : Nonempty (k.opensRange.ι ''ᵁ ⊤) :=
    ⟨⟨k hG.some, ⟨⟨k hG.some, ⟨hG.some, rfl⟩⟩, trivial, rfl⟩⟩⟩
  exact map_injective_of_isIntegral U (homOfLE le_top) h1

end

end PaperLib.AlgebraicGeometry
