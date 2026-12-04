/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Map
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
/-! # $\mathrm{GL}_N$-Equivariant Projective Spaces, $\mathcal{O}(1)$, and First Étale Chern Class
After Grothendieck (1958; SGA 4 VII--VIII), Artin (SGA 4 IX), and Soulé (1979): equivariant
pullbacks, `glMvProjAction`, `equivO1ShortComplex`, `equivFirstChern`, and `isUnit_natCast_spec`. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite CategoryTheory.Category pullback
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos HomogeneousIdeal AddCommGrpCat
open Additive (ofMul toMul)
open HomogeneousLocalization (val_injective)
open TopologicalSpace.Opens (mem_iSup)
open MvPolynomial (homogeneousSubmodule mem_homogeneousSubmodule isHomogeneous_X isHomogeneous_C
  isHomogeneous_C_mul_X algebraMap_eq aeval_X aeval_C map_X map_C eval₂Hom algHom_ext ringHom_ext
  aeval rename IsHomogeneous eval₂Hom_X' eval₂Hom_C aeval_rename aeval_X_left_apply rename_X
  rename_C isHomogeneous_zero)
open Scheme.Hom (comp_appTop id_appTop preimage_mono appLE_comp_appLE appLE_map map_appLE)
open GrothendieckTopology (Point)
open CategoryTheory.Functor (whiskerLeft_comp)
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
universe u
private abbrev Ab := AddCommGrpCat.{u}
private abbrev MC (Λ : Type u) [CommRing Λ] := ModuleCat.{u} Λ
private abbrev wL := @CategoryTheory.Functor.whiskerLeft
private abbrev ZAb : Ab.{u} := AddCommGrpCat.of (ULift ℤ)
private abbrev ES := @EquivEtaleSite
private abbrev ET := @equivEtaleTopology
private abbrev EBC := @equivBaseChangeFunctor
private abbrev gS := @gmEquivEtaleSheaf
private abbrev cZ {C : Type (u + 1)} [Category.{u} C] : Cᵒᵖ ⥤ Ab.{u} := (Functor.const _).obj ZAb
private abbrev p2s {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) [HasSheafify J
  Ab.{u}] := presheafToSheaf J Ab.{u}
private abbrev hSm (R : Type u) [CommRing R] (N : ℕ) := homogeneousSubmodule (Fin N) R
private abbrev uM {A B : CommRingCat.{u}} (f : A ⟶ B) := Units.map f.hom.toMonoidHom
private abbrev rU {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) := uM (Y.presheaf.map (homOfLE h).op)
private abbrev aU {X Y : Scheme.{u}} (f : X ⟶ Y) {U V} (h : V ≤ f ⁻¹ᵁ U) := uM (f.appLE U V h)
private lemma aE {A B : Ab} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)
private lemma iL {α : Type*} [SemilatticeInf α] {a b : α} : a ⊓ b ≤ a := inf_le_left
private lemma iR {α : Type*} [SemilatticeInf α] {a b : α} : a ⊓ b ≤ b := inf_le_right
private lemma uE {M : Type*} [Monoid M] {a b : Mˣ} (h : a.1 = b.1) : a = b := Units.ext h
private lemma sE {α} {p : α → Prop} {a b : Subtype p} (h : a.1 = b.1) : a = b := Subtype.ext h
private lemma cA {α β : Sort*} (f : α → β) {a b : α} (h : a = b) : f a = f b := congrArg f h
/-! ### 1. Equivariant Étale Topos Infrastructure and Exact Pullbacks -/
section EquivToposInfrastructure
/-- Canonical small-étale geometric point over `x : X`. -/
abbrev smallEtaleGeomPt (X : Scheme.{u}) (x : X) : Point.{u} (smallEtaleTopology X) :=
  pointSmallEtale ((SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm ⟨x,
  CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩)
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
instance isCocontinuous_forgetActionFunctor : (forgetActionFunctor H X ρ).IsCocontinuous
    (smallEtaleTopology X) (equivEtaleTopology H X ρ) := ⟨fun hS ↦ by
  rw [mem_equivEtaleTopology_iff] at hS; rwa [mem_smallEtaleTopology_iff]⟩
/-- Canonical geometric point on `EquivEtaleSite H X ρ` over `x : X`. -/
@[expose] def equivGeomPoint (x : X) : Point.{u} (equivEtaleTopology H X ρ) := (smallEtaleGeomPt X
  x).map (forgetActionFunctor H X ρ) (equivEtaleTopology H X ρ)
/-- `equivGeomPoint H X ρ` is a conservative family of points. -/
theorem isConservativeFamilyOfPoints_equivGeomPoint : (ObjectProperty.ofObj (equivGeomPoint H X
  ρ)).IsConservativeFamilyOfPoints := ⟨⟨fun {_ _} α hα ↦
  have : ∀ Φ : (ObjectProperty.ofObj (smallEtaleGeomPt X)).FullSubcategory, IsIso
    (Φ.obj.sheafFiber.map ((equivSheafForget H X ρ (Type u)).map α)) := fun ⟨_, ⟨x⟩⟩ ↦
    ((MorphismProperty.isomorphisms (Type u)).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _
    ).mapIso ((smallEtaleGeomPt X x).sheafFiberMapIso (forgetActionFunctor H X ρ) (ET H X ρ) (Type
    u))).app (Arrow.mk α))).mp (hα ⟨equivGeomPoint H X ρ x, ⟨x⟩⟩)
  have : IsIso ((equivSheafForget H X ρ (Type u)).map α) :=
    (isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms_type.isIso _
  isIso_of_reflects_iso α (equivSheafForget H X ρ _)⟩⟩
instance hasEnoughPoints_equivEtaleTopology : GrothendieckTopology.HasEnoughPoints.{u}
  (equivEtaleTopology H X ρ) := ⟨⟨ObjectProperty.ofObj (equivGeomPoint H X ρ), inferInstance,
  isConservativeFamilyOfPoints_equivGeomPoint H X ρ⟩⟩
/-- Equivalence between sheaves on the affine and full equivariant étale sites. -/
@[expose] def equivAffineSheafEquiv (A : Type*) [Category.{u} A] [HasLimits A] : Sheaf
  (equivAffineTopology H X ρ) A ≌ Sheaf (equivEtaleTopology H X ρ) A := ((equivAffineToEtale H X
  ρ).sheafPushforwardContinuous A _ _).asEquivalence.symm
instance isGrothendieckAbelian_equivEtaleTopology_ab : IsGrothendieckAbelian.{u} (Sheaf
    (equivEtaleTopology H X ρ) AddCommGrpCat.{u}) :=
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall (equivAffineTopology H X ρ) Ab.{u}
  IsGrothendieckAbelian.of_equivalence (equivAffineSheafEquiv H X ρ _)
/-- Equivariant small-étale `Λ`-module sheaves on `(X, ρ)`. -/
abbrev EquivModSheaf (Λ : Type u) [CommRing Λ] := Sheaf (equivEtaleTopology H X ρ) (ModuleCat.{u} Λ)
instance isGrothendieckAbelian_equivModSheaf (Λ : Type u) [CommRing Λ] : IsGrothendieckAbelian.{u}
    (EquivModSheaf H X ρ Λ) :=
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall (equivAffineTopology H X ρ) (MC Λ)
  IsGrothendieckAbelian.of_equivalence (equivAffineSheafEquiv H X ρ _)
end EquivToposInfrastructure
/-- Finite-colimit preservation detected on a conservative family of points. -/
theorem preservesFiniteColimits_of_points {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {J
  : GrothendieckTopology C} {K : GrothendieckTopology D} {A B : Type*} [Category.{u} A]
  [Category.{u} B] {FB : B → B → Type*} {CB : B → Type u} [∀ Y Z, FunLike (FB Y Z) (CB Y) (CB Z)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B] [PreservesLimitsOfSize.{u + 1, u + 1}
  (forget B)] [(forget B).ReflectsIsomorphisms] [PreservesFilteredColimitsOfSize.{u, u} (forget B)]
  [HasFiniteColimits (Sheaf J A)] [HasFiniteColimits (Sheaf K B)] (P : ObjectProperty (Point.{u} K))
  (hP : P.IsConservativeFamilyOfPoints) (F : Sheaf J A ⥤ Sheaf K B) (hF : ∀ Φ : P.FullSubcategory,
  PreservesFiniteColimits (F ⋙ Φ.obj.sheafFiber)) : PreservesFiniteColimits F := ⟨fun I _ _ ↦
  have := HasFiniteColimits.out (C := Sheaf J A) I; have := HasFiniteColimits.out (C := Sheaf K B) I
  ⟨fun {D'} ↦ have : ∀ Φ : P.FullSubcategory, IsIso (Φ.obj.sheafFiber.map (colimit.post D' F)) :=
    fun Φ ↦ have := (hF Φ).preservesFiniteColimits I; let sf := Φ.obj.sheafFiber
      have hc : colimit.post (D' ⋙ F) sf ≫ sf.map (colimit.post D' F) = colimit.post D' (F ⋙ sf) :=
        colimit.hom_ext fun _ ↦ by simp
      have : IsIso (colimit.post (D' ⋙ F) sf ≫ sf.map (colimit.post D' F)) := hc ▸ inferInstance
      IsIso.of_isIso_comp_left (colimit.post (D' ⋙ F) sf) _
    have : IsIso (colimit.post D' F) := (hP.jointlyReflectIsomorphisms B).isIso _
    preservesColimit_of_isIso_post (F := D') (G := F)⟩⟩
private theorem pFL {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {J : GrothendieckTopology
  C} {K : GrothendieckTopology D} (G : C ⥤ D) [G.IsContinuous J K] (A : Type*) [Category.{u} A]
  [HasFiniteLimits A] : PreservesFiniteLimits (G.sheafPushforwardContinuous A J K) := ⟨fun I _ _ ↦
  have := preservesLimitsOfShape_of_natIso (G.sheafPushforwardContinuousCompSheafToPresheafIso A J
    K).symm (J := I); preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J A)⟩
section EquivRestrictExact
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂] {Y : Scheme.{u}} (ρY : H₂ →* Aut Y) (φ : H₁ →* H₂)
instance additive_equivSheafRestrict (A : Type*) [Category.{u} A] [Preadditive A] :
  (equivSheafRestrict ρY φ A).Additive where
instance preservesFiniteLimits_equivSheafRestrict (A : Type*) [Category.{u} A] [HasFiniteLimits A] :
  PreservesFiniteLimits (equivSheafRestrict ρY φ A) := pFL _ A
/-- Natural isomorphism `equivSheafRestrict ρ φ A ⋙ equivSheafForget ≅ equivSheafForget`. -/
def equivSheafRestrictCompForgetIso (A : Type*) [Category.{u} A] : equivSheafRestrict ρY φ A ⋙
  equivSheafForget H₁ Y (ρY.comp φ) A ≅ equivSheafForget H₂ Y ρY A := NatIso.ofComponents (fun F ↦
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦ by
    change F.obj.map _ ≫ 𝟙 _ = 𝟙 _ ≫ F.obj.map _; rw [comp_id, id_comp]; congr 1
    exact cA Quiver.Hom.op (EquivEtaleHom.hom_ext H₂ Y ρY (map_one φ) rfl))) fun _ ↦ by
  ext _; exact (comp_id _).trans (id_comp _).symm
instance isCocontinuous_restrictActionFunctor : (restrictActionFunctor ρY φ).IsCocontinuous
    (equivEtaleTopology H₁ Y (ρY.comp φ)) (equivEtaleTopology H₂ Y ρY) := ⟨fun {U S} hS ↦ by
  rw [mem_equivEtaleTopology_iff] at hS ⊢; intro u; obtain ⟨V, ψ, v, hψ, hv⟩ := hS u
  exact ⟨V, ψ, v, (show S ((restrictActionFunctor ρY φ).map (ofEtaleHom H₁ Y _ ψ)) from
    (EquivEtaleHom.hom_ext H₂ Y ρY (map_one φ) rfl : (restrictActionFunctor ρY φ).map (ofEtaleHom
      H₁ Y (ρY.comp φ) (U := ⟨V⟩) (V := U) ψ) = ofEtaleHom H₂ Y ρY (U := ⟨V⟩) (V := ⟨U.toEtale⟩)
      ψ) ▸ hψ), hv⟩⟩
private def rSI (A : Type*) [Category.{u} A] [HasColimits A] (s : Y) :
  equivSheafRestrict ρY φ A ⋙ (equivGeomPoint H₁ Y (ρY.comp φ) s).sheafFiber ≅ (equivGeomPoint H₂ Y
  ρY s).sheafFiber := Functor.isoWhiskerLeft _ ((smallEtaleGeomPt Y s).sheafFiberMapIso
  (forgetActionFunctor H₁ Y (ρY.comp φ)) _ A) ≪≫ (Functor.associator ..).symm ≪≫
  Functor.isoWhiskerRight (equivSheafRestrictCompForgetIso ρY φ A) _ ≪≫ ((smallEtaleGeomPt Y
  s).sheafFiberMapIso (forgetActionFunctor H₂ Y ρY) _ A).symm
instance preservesFiniteColimits_equivSheafRestrict_ab : PreservesFiniteColimits (equivSheafRestrict
    ρY φ AddCommGrpCat.{u}) :=
  have := AddCommGrpCat.adj.{u}.rightAdjoint_preservesLimits
  preservesFiniteColimits_of_points _ (isConservativeFamilyOfPoints_equivGeomPoint H₁ Y _) _ fun
    ⟨_, ⟨s⟩⟩ ↦ preservesFiniteColimits_of_natIso (rSI ρY φ Ab.{u} s).symm
instance preservesFiniteColimits_equivSheafRestrict_mod (Λ : Type u) [CommRing Λ] :
    PreservesFiniteColimits (equivSheafRestrict ρY φ (ModuleCat.{u} Λ)) :=
  have := (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits
  preservesFiniteColimits_of_points _ (isConservativeFamilyOfPoints_equivGeomPoint H₁ Y _) _ fun
    ⟨_, ⟨s⟩⟩ ↦ preservesFiniteColimits_of_natIso (rSI ρY φ _ s).symm
section EquivSheafForgetExact
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (Λ : Type u) [CommRing Λ]
instance additive_equivSheafForget : (equivSheafForget H X ρ (ModuleCat.{u} Λ)).Additive where
instance preservesFiniteLimits_equivSheafForget : PreservesFiniteLimits (equivSheafForget H X ρ
  (ModuleCat.{u} Λ)) := pFL _ _
instance preservesFiniteColimits_equivSheafForget : PreservesFiniteColimits (equivSheafForget H X ρ
  (ModuleCat.{u} Λ)) := have := (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits;
  preservesFiniteColimits_of_points _ (isConservativeFamilyOfPoints_pointSmallEtale' X) _ fun
    ⟨_, ⟨x⟩⟩ ↦ preservesFiniteColimits_of_natIso ((smallEtaleGeomPt X x).sheafFiberMapIso
    (forgetActionFunctor H X ρ) _ (MC Λ))
end EquivSheafForgetExact
end EquivRestrictExact
section EquivBaseChangePullback
variable {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
  (f : X ⟶ Y) (hρ : ∀ h : H, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
private lemma aMH {Z : Scheme.{u}} (ρ : H →* Aut Z) (a b : H) (hab : b * a = 1) : (ρ a).asIso.hom ≫
  (ρ b).asIso.hom = 𝟙 Z := by
  rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, hab, map_one, Aut.one_asIso]; rfl
private lemma bcL {U V : Y.Etale} (g : U ⟶ V) : ((EBC f hρ).map (ofEtaleHom H Y ρY (U := ⟨U⟩)
  (V := ⟨V⟩) g)).left = ((etaleBaseChange f).map g).left := pullback.hom_ext ((lift_fst ..).trans
  (lift_fst ..).symm) ((lift_snd ..).trans <| (cA (snd U.hom f ≫ ·) (show (ρX 1).asIso.hom =
  𝟙 X by simp)).trans <| (comp_id _).trans (lift_snd ..).symm)
/-- `equivBaseChangeFunctor f hρ` preserves coverings in the equivariant small étale topology. -/
theorem coverPreserving_equivBaseChangeFunctor : CoverPreserving (equivEtaleTopology H Y ρY)
  (equivEtaleTopology H X ρX) (equivBaseChangeFunctor f hρ) := ⟨fun {U S} hS ↦ by
  have hcov := (mem_smallEtaleTopology_iff _).mp ((coverPreserving_etaleBaseChange f).cover_preserve
    ((isCocontinuous_forgetActionFunctor H Y ρY).cover_lift hS))
  rw [mem_equivEtaleTopology_iff]; intro x; obtain ⟨W, ψ, w, ⟨V, g, a, hg, hfac⟩, hw⟩ := hcov x
  exact ⟨W, ψ, w, ⟨⟨V⟩, ofEtaleHom H Y ρY (U := ⟨V⟩) (V := U) g, ofEtaleHom H X ρX (U := ⟨W⟩) (V :=
    (EBC f hρ).obj ⟨V⟩) a, hg, EquivEtaleHom.hom_ext H X ρX (mul_one (1 : H)).symm ((cA (·.left)
    hfac).trans (cA (a.left ≫ ·) (bcL f hρ g).symm))⟩, hw⟩⟩
/-- `equivBaseChangeFunctor f hρ` is representably flat. -/
instance representablyFlat_equivBaseChangeFunctor : RepresentablyFlat (equivBaseChangeFunctor f hρ)
  := ⟨fun U ↦ by
  have := preservesFiniteLimits_of_natIso (etaleBaseChangeCompForgetIso f).symm
  have := preservesFiniteLimits_of_reflects_of_preserves (etaleBaseChange f) (Etale.forget X)
  have : IsCofiltered (StructuredArrow U.toEtale (etaleBaseChange f)) :=
    (flat_of_preservesFiniteLimits (etaleBaseChange f)).cofiltered U.toEtale
  let eX {U' V' : ES H X ρX} {a b : U' ⟶ V'} := EquivEtaleHom.hom_ext H X ρX (f := a) (g := b)
  let eY {U' V' : ES H Y ρY} {a b : U' ⟶ V'} := EquivEtaleHom.hom_ext H Y ρY (f := a) (g := b)
  let S : StructuredArrow U.toEtale (etaleBaseChange f) ⥤ StructuredArrow U (EBC f hρ) := ⟨fun A ↦
    StructuredArrow.mk (ofEtaleHom H X ρX (U := U) (V := (EBC f hρ).obj ⟨A.right⟩) A.hom), fun α ↦
    StructuredArrow.homMk (ofEtaleHom H Y ρY (U := ⟨_⟩) (V := ⟨_⟩) α.right) (eX (mul_one 1) ((cA (_
    ≫ ·) (bcL f hρ α.right)).trans (cA (·.left) α.w))), fun _ ↦ StructuredArrow.hom_ext _ _ (eY rfl
    rfl), fun _ _ ↦ StructuredArrow.hom_ext _ _ (eY (mul_one 1).symm rfl)⟩
  have : S.Full := ⟨fun {A B} α ↦ by
    have hgp : α.right.groupElem = 1 := (mul_one _).symm.trans (cA (·.groupElem) α.w)
    exact ⟨StructuredArrow.homMk (mkEtaleHom Y α.right.left (α.right.w.symm.trans ((cA (A.right.hom
      ≫ ·) (show (ρY _).asIso.hom = 𝟙 Y by simp [hgp])).trans (comp_id _))))
      ((Etale.forget X).map_injective (Over.OverMorphism.ext <| (cA (A.hom.left ≫ ·) <|
      pullback.hom_ext ((lift_fst ..).trans (lift_fst ..).symm) ((lift_snd ..).trans <| (comp_id
      _).symm.trans <| (cA (snd A.right.hom f ≫ ·) (show 𝟙 X = (ρX _).asIso.hom by
        simp [hgp])).trans (lift_snd ..).symm)).trans (cA (·.left) α.w))),
      StructuredArrow.hom_ext _ _ (eY hgp.symm rfl)⟩⟩
  have : S.Faithful := ⟨fun h ↦ StructuredArrow.hom_ext _ _ <| (Etale.forget Y).map_injective <|
    Over.OverMorphism.ext (cA (fun α ↦ α.right.left) h)⟩
  have : S.EssSurj := ⟨fun A ↦ by
    have : Etale A.right.toEtale.hom := A.right.toEtale.prop
    let rH := A.right.toEtale.hom; let pL : U.toEtale.left ⟶ pullback rH f := A.hom.left
    let h := A.hom.groupElem; let V' : Y.Etale := Etale.mk (rH ≫ (ρY h⁻¹).asIso.hom)
    have hw : U.toEtale.hom ≫ (ρX h).asIso.hom = pL ≫ snd rH f := A.hom.w
    have hcond : (pL ≫ fst rH f) ≫ (rH ≫ (ρY h⁻¹).asIso.hom) = U.toEtale.hom ≫ f := by
      rw [← assoc, assoc pL, condition, ← assoc pL, ← hw]
      simp only [assoc, hρ h, aMH ρY h h⁻¹ (inv_mul_cancel h), comp_id]
    let lA : U.toEtale.left ⟶ pullback V'.hom f := lift (pL ≫ fst rH f) U.toEtale.hom hcond
    let eR : (⟨V'⟩ : ES H Y ρY) ≅ A.right := ⟨⟨h, 𝟙 _, (assoc ..).trans <| (cA (rH ≫ ·) (aMH ρY h⁻¹
      h (mul_inv_cancel h))).trans <| (comp_id _).trans (id_comp _).symm⟩, ⟨h⁻¹, 𝟙 _, (id_comp
      _).symm⟩, eY (inv_mul_cancel h) (id_comp _), eY (mul_inv_cancel h) (id_comp _)⟩
    exact ⟨StructuredArrow.mk (mkEtaleHom X lA (lift_snd ..)), ⟨StructuredArrow.isoMk eR (eX
      (mul_one h) <| pullback.hom_ext ((assoc ..).trans <| (cA (lA ≫ ·) ((lift_fst ..).trans
      (comp_id _))).trans (lift_fst ..)) ((assoc ..).trans <| (cA (lA ≫ ·) (lift_snd ..)).trans <|
      (assoc ..).symm.trans <| (cA (· ≫ (ρX h).asIso.hom) (lift_snd ..)).trans hw))⟩⟩⟩
  have : S.IsEquivalence := {}; exact IsCofiltered.of_equivalence S.asEquivalence⟩
instance final_equivBaseChangeFunctor : (equivBaseChangeFunctor f hρ).Final :=
  ⟨fun _ ↦ IsCofiltered.isConnected _⟩
/-- Composed point fiber elements along `equivBaseChangeFunctor f hρ` are initially `u`-small. -/
theorem initiallySmall_comap_elements (Φ : Point.{u} (equivEtaleTopology H X ρX)) :
  InitiallySmall.{u} ((equivBaseChangeFunctor f hρ ⋙ Φ.fiber).Elements) := by
  let i := equivAffineToEtale H Y ρY; let F := EBC f hρ
  have : EssentiallySmall.{u} (i ⋙ F ⋙ Φ.fiber).Elements := Functor.Elements.essentiallySmall _
  refine initiallySmall_of_essentiallySmall_weakly_initial_objectProperty (Functor.Elements.precomp
    i (F ⋙ Φ.fiber)).essImage fun x ↦ ?_; induction x with | @mk U u
  obtain ⟨_, _, ⟨_, _, b, ⟨⟨Z, p, q, hfac⟩⟩, rfl⟩, v, hv⟩ := Φ.jointly_surjective _
    ((coverPreserving_equivBaseChangeFunctor f hρ).cover_preserve (Functor.IsCoverDense.is_cover (G
    := i) U)) u
  refine ⟨Functor.elementsMk _ (i.obj Z) (Φ.fiber.map (F.map p) (Φ.fiber.map b v)),
    ⟨Functor.elementsMk _ Z _, ⟨Iso.refl _⟩⟩, ⟨⟨q, ?_⟩⟩⟩
  change (Φ.fiber.map (F.map p) ≫ Φ.fiber.map (F.map q)) (Φ.fiber.map b v) = u
  rw [← Functor.map_comp, ← Functor.map_comp, hfac]; rwa [Φ.fiber.map_comp] at hv
section ConcretePB
variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u} [∀ Y Z, FunLike
  (FA Y Z) (CA Y) (CA Z)] [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [(forget A).ReflectsIsomorphisms] [PreservesFilteredColimitsOfSize.{u, u} (forget A)]
private theorem rAdj [PreservesLimits (forget A)] : ((EBC f hρ).sheafPushforwardContinuous A (ET H Y
  ρY) (ET H X ρX)).IsRightAdjoint := let i := equivAffineToEtale H Y ρY; let G := i ⋙ EBC f hρ
  have := Functor.isContinuous_comp i (EBC f hρ) (equivAffineTopology H Y ρY) (ET H Y ρY) (ET H X
    ρX); have : ∀ P : (EquivAffineEtale H Y ρY)ᵒᵖ ⥤ A, G.op.HasLeftKanExtension P := fun _ ↦
    have : ∀ U, HasColimitsOfShape (CostructuredArrow G.op U) A := fun _ ↦
      hasColimitsOfShape_of_essentiallySmall _ _; inferInstance
  let eqAff := (equivAffineSheafEquiv H Y ρY A).symm; (Adjunction.ofNatIsoRight
    (eqAff.toAdjunction.comp (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A _ _))
    (Functor.isoWhiskerRight (Functor.sheafPushforwardContinuousComp i (EBC f hρ) A _ _ _).symm
    eqAff.inverse ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eqAff.unitIso.symm ≪≫
    Functor.rightUnitor _)).isRightAdjoint
private theorem pFLp [PreservesLimitsOfSize.{u + 1, u + 1} (forget A)] [∀ Φ : Point.{u} (ET H X
  ρX), PreservesFiniteLimits (Φ.sheafFiber (A := A))] [∀ Φ : Point.{u} (ET H Y ρY),
  PreservesFiniteLimits (Φ.sheafFiber (A := A))] [((EBC f hρ).sheafPushforwardContinuous A (ET H Y
  ρY) (ET H X ρX)).IsRightAdjoint] : PreservesFiniteLimits ((EBC f hρ).sheafPullback A (ET H Y ρY)
  (ET H X ρX)) := ⟨fun J _ _ ↦ ⟨fun {K} ↦
  let pb := (EBC f hρ).sheafPullback A (ET H Y ρY) (ET H X ρX)
  have : ∀ Φ : (ObjectProperty.ofObj (equivGeomPoint H X ρX)).FullSubcategory, IsIso
    (Φ.obj.sheafFiber.map (limit.post K pb)) := fun Φ ↦
    have := initiallySmall_comap_elements f hρ Φ.obj; let sf := Φ.obj.sheafFiber
    have := preservesLimitsOfShape_of_natIso (J := J) <| Φ.obj.sheafFiberComapIso (EBC f hρ)
      (coverPreserving_equivBaseChangeFunctor f hρ) A
    have hc : sf.map (limit.post K pb) ≫ limit.post (K ⋙ pb) sf = limit.post K (pb ⋙ sf) :=
      limit.hom_ext fun _ ↦ by simp
    have : IsIso (sf.map (limit.post K pb) ≫ limit.post (K ⋙ pb) sf) := hc ▸ inferInstance
    IsIso.of_isIso_comp_right _ (limit.post (K ⋙ pb) sf)
  have : IsIso (limit.post K pb) := ((isConservativeFamilyOfPoints_equivGeomPoint H X
    ρX).jointlyReflectIsomorphisms A).isIso _; preservesLimit_of_isIso_post (F := K) (G := pb)⟩⟩
end ConcretePB
instance isRightAdjoint_equivSheafPushforward_ab : ((equivBaseChangeFunctor f
  hρ).sheafPushforwardContinuous AddCommGrpCat.{u} (equivEtaleTopology H Y ρY) (equivEtaleTopology H
  X ρX)).IsRightAdjoint := rAdj f hρ
instance isRightAdjoint_equivSheafPushforward_mod (Λ : Type u) [CommRing Λ] :
  ((equivBaseChangeFunctor f hρ).sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H
  Y ρY) (equivEtaleTopology H X ρX)).IsRightAdjoint := rAdj f hρ
instance preservesFiniteLimits_equivBaseChange_sheafPullback_ab : PreservesFiniteLimits
  ((equivBaseChangeFunctor f hρ).sheafPullback AddCommGrpCat.{u} (equivEtaleTopology H Y ρY)
  (equivEtaleTopology H X ρX)) :=
  have := AddCommGrpCat.adj.{u}.rightAdjoint_preservesLimits; pFLp f hρ
instance preservesFiniteLimits_equivBaseChange_sheafPullback_mod (Λ : Type u) [CommRing Λ] :
  PreservesFiniteLimits ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} Λ)
  (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) :=
  have := (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits; pFLp f hρ
instance preservesFiniteColimits_equivBaseChange_sheafPullback_mod (Λ : Type u) [CommRing Λ] :
    PreservesFiniteColimits ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} Λ)
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) :=
  have := ((EBC f hρ).sheafAdjunctionContinuous (MC Λ) (ET H Y ρY)
    (ET H X ρX)).leftAdjoint_preservesColimits; inferInstance
instance additive_equivBaseChange_sheafPullback_mod (Λ : Type u) [CommRing Λ] :
  ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} Λ) (equivEtaleTopology H Y ρY)
  (equivEtaleTopology H X ρX)).Additive := ⟨fun {F G} α β ↦
  let adj := (EBC f hρ).sheafAdjunctionContinuous (MC Λ) (ET H Y ρY) (ET H X ρX)
  let pf := (EBC f hρ).sheafPushforwardContinuous (MC Λ) (ET H Y ρY) (ET H X ρX)
  have hpf {A B} (u v : A ⟶ B) : pf.map (u + v) = pf.map u + pf.map v := rfl
  have hn (h : F ⟶ G) : adj.unit.app F ≫ pf.map (((EBC f hρ).sheafPullback (MC Λ) _ _).map h) = h ≫
    adj.unit.app G := (adj.unit.naturality h).symm
  (adj.homEquiv F _).injective <| by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, hpf, Preadditive.comp_add, hn, hn, hn,
      Preadditive.add_comp]⟩
end EquivBaseChangePullback
/-! ### 1B. Equivariant Cohomology Restriction, Pullback, and Extension Functoriality -/
/-- Exposed equivariant Kummer connecting homomorphism `H^q_H(X, 𝔾_m) →+ H^{q+1}_H(X, μ_n)`. -/
@[expose] def equivKummerDelta {H : Type u} [Group H] {X : Scheme.{u}} (ρ : H →* Aut X) (n : ℕ) (hn
  : IsUnit (n : Γ(X, ⊤))) (q : ℕ) : Sheaf.H (gmEquivEtaleSheaf H X ρ) q →+ Sheaf.H
  (muEquivEtaleSheaf H X ρ n) (q + 1) := Sheaf.H.δ (shortExact_equivEtaleKummerSequence H X ρ n hn)
  q (q + 1) rfl
/-- Canonical unit element `1 ∈ H^0_H(X, ℤ)`. -/
@[expose] def equivConstOne (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) : Sheaf.H
  ((constantSheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))) 0
  := Abelian.Ext.addEquiv₀.symm (𝟙 _)
private def gE {H : Type u} [Group H] {X : Scheme.{u}} (ρ : H →* Aut X) (E : (ES H X ρ)ᵒᵖ ⥤ Ab.{u})
  (ι : (gS H X ρ).obj ⟶ E) (π : E ⟶ cZ) (hιπ : ι ≫ π = 0) : ShortComplex (Sheaf (ET H X ρ) Ab.{u})
  := ShortComplex.mk (ObjectProperty.homMk (ι ≫ toSheafify _ E)) ((p2s _).map π)
  (ObjectProperty.hom_ext _ <| (assoc ..).trans <| (cA (ι ≫ ·) (toSheafify_naturality _
    π).symm).trans <| (assoc ..).symm.trans <| (cA (· ≫ _) hιπ).trans zero_comp)
private lemma gEs {H : Type u} [Group H] {X : Scheme.{u}} (ρ : H →* Aut X) (E : (ES H X ρ)ᵒᵖ ⥤
  Ab.{u}) (ι : (gS H X ρ).obj ⟶ E) (π : E ⟶ cZ) (hιπ : ι ≫ π = 0) (hinj : ∀ U, Function.Injective
  (ι.app U)) (hker : ∀ U (e : E.obj U), π.app U e = 0 → ∃ g, ι.app U g = e) (hsurj :
  Presheaf.IsLocallySurjective (ET H X ρ) π) : (gE ρ E ι π hιπ).ShortExact :=
  let J := ET H X ρ; let L := p2s J; let adj := sheafificationAdjunction J Ab.{u}
  let F := gS H X ρ; have htri := adj.right_triangle_components F
  let eGm : L.obj F.obj ≅ F := ⟨adj.counit.app F, ObjectProperty.homMk (toSheafify J F.obj),
    (adj.homEquiv F.obj _).injective <| (assoc ..).symm.trans <| (cA (· ≫ toSheafify J F.obj)
    htri).trans <| (id_comp _).trans (comp_id _).symm, ObjectProperty.hom_ext _ htri⟩
  have hPre : IsLimit (KernelFork.ofι ι hιπ) := evaluationJointlyReflectsLimits _ fun U ↦
    (KernelFork.isLimitMapConeEquiv _ _).symm <|
    have : Mono (ι.app U) := (AddCommGrpCat.mono_iff_injective _).mpr (hinj U)
    ((ShortComplex.ab_exact_iff_function_exact (ShortComplex.mk (ι.app U) (π.app U)
      (cA (·.app U) hιπ))).mpr fun e ↦ ⟨hker U e, fun ⟨g, hg⟩ ↦
      hg ▸ ConcreteCategory.congr_hom (cA (·.app U) hιπ) g⟩).fIsKernel
  have h : IsLimit (KernelFork.ofι (gE ρ E ι π hιπ).f (gE ρ E ι π hιπ).zero) := IsLimit.ofIsoLimit
    (KernelFork.isLimitMapConeEquiv _ _ (isLimitOfPreserves L hPre)) (Fork.ext eGm <| (adj.homEquiv
    F.obj _).injective <| (assoc ..).symm.trans <| (cA (· ≫ (ι ≫ toSheafify J E)) htri).trans <|
    (id_comp _).trans (toSheafify_naturality J ι))
  have e : Epi (L.map π) := (Sheaf.isLocallySurjective_iff_epi' _ _).mp <|
    have := hsurj; have := Presheaf.isLocallySurjective_comp J π (toSheafify J _)
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (toSheafify_naturality J π).symm
  { exact := ShortComplex.exact_of_f_is_kernel _ h, mono_f := mono_of_isLimit_fork h, epi_g := e }
section GroupRestrict
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}} (ρ : H₂ →* Aut X) (φ : H₁ →* H₂)
/-- Canonical comparison map on constant sheaves under group restriction `φ : H₁ →* H₂`. -/
@[expose] def equivConstRestrict (M : AddCommGrpCat.{u}) : (constantSheaf (equivEtaleTopology H₁ X
  (ρ.comp φ)) AddCommGrpCat.{u}).obj M ⟶ (equivSheafRestrict ρ φ AddCommGrpCat.{u}).obj
  ((constantSheaf (equivEtaleTopology H₂ X ρ) AddCommGrpCat.{u}).obj M) :=
  ((sheafificationAdjunction _ _).homEquiv _ _).symm (Functor.whiskerLeft (restrictActionFunctor ρ
  φ).op (toSheafify (equivEtaleTopology H₂ X ρ) ((Functor.const _).obj M)))
/-- Group-restriction homomorphism on equivariant sheaf cohomology along `φ : H₁ →* H₂`. -/
@[expose] def equivCohomRestrict (G : Sheaf (equivEtaleTopology H₂ X ρ) AddCommGrpCat.{u}) (q : ℕ) :
  Sheaf.H G q →+ Sheaf.H ((equivSheafRestrict ρ φ AddCommGrpCat.{u}).obj G) q := Sheaf.H.pullback
  (equivSheafRestrict ρ φ _) (equivConstRestrict ρ φ _) G q
private def gRI : (equivSheafRestrict ρ φ Ab.{u}).obj (gS H₂ X ρ) ≅ gS H₁ X (ρ.comp φ) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext _; rfl))
/-- Canonical isomorphism identifying restricted `μ_n` with `μ_n` for `ρ.comp φ`. -/
@[expose] def equivMuRestrictIso (n : ℕ) : (equivSheafRestrict ρ φ AddCommGrpCat.{u}).obj
  (muEquivEtaleSheaf H₂ X ρ n) ≅ muEquivEtaleSheaf H₁ X (ρ.comp φ) n := ObjectProperty.isoMk _
  (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext _; rfl))
/-- Group restriction on `H^q_H(X, 𝔾_m)`. -/
def equivGmRestrict (q : ℕ) : Sheaf.H (gmEquivEtaleSheaf H₂ X ρ) q →+ Sheaf.H (gmEquivEtaleSheaf H₁
  X (ρ.comp φ)) q := (Sheaf.H.map (gRI ρ φ).hom q).comp (equivCohomRestrict ρ φ _ q)
/-- Group restriction on `H^q_H(X, μ_n)`. -/
@[expose] def equivMuRestrict (n q : ℕ) : Sheaf.H (muEquivEtaleSheaf H₂ X ρ n) q →+ Sheaf.H
  (muEquivEtaleSheaf H₁ X (ρ.comp φ) n) q := (Sheaf.H.map (equivMuRestrictIso ρ φ n).hom q).comp
  (equivCohomRestrict ρ φ _ q)
/-- Group restriction commutes with `equivKummerDelta`. -/
theorem equivMuRestrict_equivKummerDelta (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (q : ℕ) (x : Sheaf.H
  (gmEquivEtaleSheaf H₂ X ρ) q) : equivMuRestrict ρ φ n (q + 1) (equivKummerDelta ρ n hn q x) =
  equivKummerDelta (ρ.comp φ) n hn q (equivGmRestrict ρ φ q x) := Sheaf.H.map_pullback_δ
  (equivSheafRestrict ρ φ Ab.{u}) (equivConstRestrict ρ φ _) (shortExact_equivEtaleKummerSequence H₂
  X ρ n hn) (shortExact_equivEtaleKummerSequence H₁ X (ρ.comp φ) n hn) ⟨(equivMuRestrictIso ρ φ
  n).hom, (gRI ρ φ).hom, (gRI ρ φ).hom, by ext _ _; rfl, by ext _ _; rfl⟩ q (q + 1) rfl x
private lemma gRδ {E₂ : (ES H₂ X ρ)ᵒᵖ ⥤ Ab.{u}} {ι₂ : (gS H₂ X ρ).obj ⟶ E₂} {π₂ : E₂ ⟶ cZ} {h₂ : ι₂
  ≫ π₂ = 0} (hS₂ : (gE ρ E₂ ι₂ π₂ h₂).ShortExact) {E₁ : (ES H₁ X (ρ.comp φ))ᵒᵖ ⥤ Ab.{u}} {ι₁ : (gS
  H₁ X (ρ.comp φ)).obj ⟶ E₁} {π₁ : E₁ ⟶ cZ} {h₁ : ι₁ ≫ π₁ = 0} (hS₁ : (gE (ρ.comp φ) E₁ ι₁ π₁
  h₁).ShortExact) (α : E₁ ⟶ (restrictActionFunctor ρ φ).op ⋙ E₂) (hα₁ : ι₁ ≫ α = (gRI ρ φ).inv.hom
  ≫ wL (restrictActionFunctor ρ φ).op ι₂) (hα₂ : α ≫ wL (restrictActionFunctor ρ φ).op π₂ = π₁) :
  equivGmRestrict ρ φ 1 (Sheaf.H.δ hS₂ 0 1 rfl (equivConstOne H₂ X ρ)) = Sheaf.H.δ hS₁ 0 1 rfl
  (equivConstOne H₁ X (ρ.comp φ)) :=
  let u := restrictActionFunctor ρ φ; let R := equivSheafRestrict ρ φ Ab.{u}
  let J₁ := ET H₁ X (ρ.comp φ); let J₂ := ET H₂ X ρ; let c := equivConstRestrict ρ φ ZAb.{u}
  let adj₁ := sheafificationAdjunction J₁ Ab.{u}; let s₂ := wL u.op (toSheafify J₂ E₂)
  let τ₂ : (p2s J₁).obj E₁ ⟶ R.obj ((p2s J₂).obj E₂) := (adj₁.homEquiv E₁ _).symm (α ≫ s₂)
  have hτ₂ : toSheafify J₁ E₁ ≫ τ₂.hom = α ≫ s₂ := (adj₁.homEquiv E₁ _).apply_symm_apply _
  have h12 : (gRI ρ φ).inv ≫ R.map (gE ρ E₂ ι₂ π₂ h₂).f = (gE (ρ.comp φ) E₁ ι₁ π₁ h₁).f ≫ τ₂ :=
    ObjectProperty.hom_ext _ <| (cA ((gRI ρ φ).inv.hom ≫ ·) (whiskerLeft_comp u.op ι₂ _)).trans <|
    (assoc ..).symm.trans <| (cA (· ≫ s₂) hα₁.symm).trans <| (assoc ..).trans <| (cA (ι₁ ≫ ·)
    hτ₂.symm).trans (assoc ..).symm
  have h23 : τ₂ ≫ R.map (gE ρ E₂ ι₂ π₂ h₂).g = (gE (ρ.comp φ) E₁ ι₁ π₁ h₁).g ≫ c := (adj₁.homEquiv
    E₁ _).injective <|
      have hc : toSheafify J₁ _ ≫ c.hom = wL u.op (toSheafify J₂ cZ) :=
        (adj₁.homEquiv _ _).apply_symm_apply _
      (assoc ..).symm.trans <| (cA (· ≫ wL u.op (sheafifyMap J₂ π₂)) hτ₂).trans <| (assoc ..).trans
        <| (cA (α ≫ ·) ((whiskerLeft_comp u.op (toSheafify J₂ E₂) _).symm.trans <| (cA (wL u.op)
        (toSheafify_naturality J₂ π₂).symm).trans (whiskerLeft_comp u.op π₂ _))).trans <| (assoc
        ..).symm.trans <| (cA (· ≫ wL u.op (toSheafify J₂ _)) hα₂).trans <| (cA (π₁ ≫ ·)
        hc.symm).trans <| (assoc ..).symm.trans <| (cA (· ≫ c.hom) (toSheafify_naturality J₁
        π₁)).trans (assoc ..)
  have hc1 : Sheaf.H.map c 0 (equivConstOne H₁ X (ρ.comp φ)) = equivCohomRestrict ρ φ _ 0
    (equivConstOne H₂ X ρ) := Abelian.Ext.addEquiv₀.injective <| by
    rw [Sheaf.H.addEquiv₀_map, equivCohomRestrict, Sheaf.H.addEquiv₀_pullback, equivConstOne,
      equivConstOne, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, R.map_id, id_comp,
      comp_id]
  (cA (Sheaf.H.map (gRI ρ φ).hom 1) <| (Sheaf.H.pullback_δ R c hS₂ 0 1 rfl (equivConstOne H₂ X
    ρ)).trans <| (cA (Sheaf.H.δ (hS₂.map_of_exact R) 0 1 rfl) hc1.symm).trans <|
    Sheaf.H.δ_naturality 0 1 rfl hS₁ (hS₂.map_of_exact R) ⟨(gRI ρ φ).inv, τ₂, c, h12, h23⟩ _).trans
    <| (Sheaf.H.map_comp_apply ..).symm.trans <| (cA (fun f ↦ Sheaf.H.map f 1 _) (gRI ρ
    φ).inv_hom_id).trans (Sheaf.H.map_id_apply _)
end GroupRestrict
section SchemePullbackMaps
variable {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
  (f : X ⟶ Y) (hρ : ∀ h : H, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
/-- Canonical pullback homomorphism `H^q_H(Y, G) →+ H^q_H(X, f^* G)`. -/
@[expose] def equivCohomPullback (G : Sheaf (equivEtaleTopology H Y ρY) AddCommGrpCat.{u}) (q : ℕ) :
  Sheaf.H G q →+ Sheaf.H (((equivBaseChangeFunctor f hρ).sheafPullback AddCommGrpCat.{u}
  (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj G) q := Sheaf.H.pullback
  ((equivBaseChangeFunctor f hρ).sheafPullback AddCommGrpCat.{u} _ _) ((equivBaseChangeFunctor f
  hρ).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ (AddCommGrpCat.of (ULift ℤ))).inv G q
private lemma pFt {V W : (ES H Y ρY)ᵒᵖ} (ψ : V ⟶ W) : (fst V.unop.toEtale.hom f : ((EBC f hρ).obj
  V.unop).toEtale.left ⟶ _).appTop ≫ ((EBC f hρ).map ψ.unop).left.appTop = ψ.unop.left.appTop ≫ (fst
  W.unop.toEtale.hom f : ((EBC f hρ).obj W.unop).toEtale.left ⟶ _).appTop := (comp_appTop ((EBC f
  hρ).map ψ.unop).left _).symm.trans <| (cA Scheme.Hom.appTop (lift_fst ..)).trans <| comp_appTop
  (fst W.unop.toEtale.hom f) _
private def gPF : gS H Y ρY ⟶ ((EBC f hρ).sheafPushforwardContinuous Ab.{u} (ET H Y ρY) (ET H X
  ρX)).obj (gS H X ρX) := ⟨⟨fun V ↦ ofHom (uM (fst V.unop.toEtale.hom f : ((EBC f hρ).obj
  V.unop).toEtale.left ⟶ _).appTop).toAdditive, fun {V _} ψ ↦ aE fun u ↦ cA ofMul <| uE <| cA (fun φ
  : Γ(V.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom u.toMul.val) (pFt f hρ ψ).symm⟩⟩
/-- Pushforward comparison `μ_{n, Y} ⟶ f_* μ_{n, X}` on equivariant étale sites. -/
@[expose] def equivMuPushforward (n : ℕ) : muEquivEtaleSheaf H Y ρY n ⟶ ((equivBaseChangeFunctor f
  hρ).sheafPushforwardContinuous AddCommGrpCat.{u} (equivEtaleTopology H Y ρY) (equivEtaleTopology H
  X ρX)).obj (muEquivEtaleSheaf H X ρX n) := ⟨⟨fun V ↦ ofHom ⟨⟨fun u ↦ ofMul ⟨Units.map (fst
  V.unop.toEtale.hom f : ((equivBaseChangeFunctor f hρ).obj V.unop).toEtale.left ⟶
  _).appTop.hom.toMonoidHom u.toMul.1, (mem_rootsOfUnity n _).mpr <| (map_pow (Units.map _ : _ →* _)
  u.toMul.1 n).symm.trans <| (congrArg _ ((mem_rootsOfUnity n _).mp u.toMul.2)).trans (map_one _)⟩,
  Subtype.ext (map_one _)⟩, fun _ _ ↦ Subtype.ext (map_mul ..)⟩, fun {V _} ψ ↦ by
    exact aE fun u ↦ cA ofMul <| sE <| uE <| cA (fun φ : Γ(V.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom
      (toMul u : rootsOfUnity n Γ(V.unop.toEtale.left, ⊤)).1.val) (pFt f hρ ψ).symm⟩⟩
private def gPB : ((EBC f hρ).sheafPullback Ab.{u} (ET H Y ρY) (ET H X ρX)).obj (gS H Y ρY) ⟶ gS H X
  ρX := (((EBC f hρ).sheafAdjunctionContinuous Ab.{u} _ _).homEquiv _ _).symm (gPF f hρ)
/-- Adjoint pullback morphism `f^* μ_{n, Y} ⟶ μ_{n, X}` on equivariant étale sites. -/
@[expose] def equivMuPullbackHom (n : ℕ) : ((equivBaseChangeFunctor f hρ).sheafPullback
  AddCommGrpCat.{u} (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj (muEquivEtaleSheaf
  H Y ρY n) ⟶ muEquivEtaleSheaf H X ρX n := (((equivBaseChangeFunctor f
  hρ).sheafAdjunctionContinuous _ _ _).homEquiv _ _).symm (equivMuPushforward f hρ n)
/-- Equivariant scheme pullback `f^* : H^q_H(Y, 𝔾_m) →+ H^q_H(X, 𝔾_m)`. -/
def equivGmPullback (q : ℕ) : Sheaf.H (gmEquivEtaleSheaf H Y ρY) q →+ Sheaf.H (gmEquivEtaleSheaf H X
  ρX) q := (Sheaf.H.map (gPB f hρ) q).comp (equivCohomPullback f hρ _ q)
/-- Equivariant scheme pullback `f^* : H^q_H(Y, μ_n) →+ H^q_H(X, μ_n)`. -/
@[expose] def equivMuPullback (n q : ℕ) : Sheaf.H (muEquivEtaleSheaf H Y ρY n) q →+ Sheaf.H
  (muEquivEtaleSheaf H X ρX n) q := (Sheaf.H.map (equivMuPullbackHom f hρ n) q).comp
  (equivCohomPullback f hρ _ q)
/-- Equivariant scheme pullback commutes with `equivKummerDelta`. -/
theorem equivMuPullback_equivKummerDelta (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n :
  Γ(X, ⊤))) (q : ℕ) (x : Sheaf.H (gmEquivEtaleSheaf H Y ρY) q) : equivMuPullback f hρ n (q + 1)
  (equivKummerDelta ρY n hnY q x) = equivKummerDelta ρX n hnX q (equivGmPullback f hρ q x) :=
  let adj := (EBC f hρ).sheafAdjunctionContinuous Ab.{u} (ET H Y ρY) (ET H X ρX)
  let pb := (EBC f hρ).sheafPullback Ab.{u} (ET H Y ρY) (ET H X ρX)
  Sheaf.H.map_pullback_δ pb ((EBC f hρ).sheafPullbackConstantSheafIso Ab.{u} _ _ _).inv
    (shortExact_equivEtaleKummerSequence H Y ρY n hnY) (shortExact_equivEtaleKummerSequence H X ρX
    n hnX) ⟨equivMuPullbackHom f hρ n, gPB f hρ, gPB f hρ, (adj.homEquiv _ _).injective <| by
      change adj.homEquiv _ _ (equivMuPullbackHom f hρ n ≫ equivEtaleMuToGm H X ρX n) =
        adj.homEquiv _ _ (pb.map (equivEtaleMuToGm H Y ρY n) ≫ gPB f hρ)
      rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]; dsimp only [adj, gPB,
        equivMuPullbackHom]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply ObjectProperty.hom_ext; ext _ _; exact cA ofMul (uE rfl),
    (adj.homEquiv _ _).injective <| by
      change adj.homEquiv _ _ (gPB f hρ ≫ equivEtalePowHom H X ρX n) =
        adj.homEquiv _ _ (pb.map (equivEtalePowHom H Y ρY n) ≫ gPB f hρ)
      rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]; dsimp only [adj, gPB]
      rw [Equiv.apply_symm_apply]; ext V _
      exact cA ofMul <| uE (map_pow (fst V.unop.toEtale.hom f).appTop.hom _ n).symm⟩ q (q + 1) rfl x
private lemma gPδ {EY : (ES H Y ρY)ᵒᵖ ⥤ Ab.{u}} {ιY : (gS H Y ρY).obj ⟶ EY} {πY : EY ⟶ cZ} {hY : ιY
  ≫ πY = 0} (hSY : (gE ρY EY ιY πY hY).ShortExact) {EX : (ES H X ρX)ᵒᵖ ⥤ Ab.{u}} {ιX : (gS H X
  ρX).obj ⟶ EX} {πX : EX ⟶ cZ} {hX : ιX ≫ πX = 0} (hSX : (gE ρX EX ιX πX hX).ShortExact) (α : EY ⟶
  (EBC f hρ).op ⋙ EX) (hα₁ : ιY ≫ α = (gPF f hρ).hom ≫ wL (EBC f hρ).op ιX) (hα₂ : α ≫ wL (EBC f
  hρ).op πX = πY) : equivGmPullback f hρ 1 (Sheaf.H.δ hSY 0 1 rfl (equivConstOne H Y ρY)) =
  Sheaf.H.δ hSX 0 1 rfl (equivConstOne H X ρX) :=
  let u := EBC f hρ; let JY := ET H Y ρY; let JX := ET H X ρX
  let pb := u.sheafPullback Ab.{u} JY JX; let adj := u.sheafAdjunctionContinuous Ab.{u} JY JX
  let adjC := (sheafificationAdjunction JY Ab.{u}).comp adj; let sX := wL u.op (toSheafify JX EX)
  let cIso := u.sheafPullbackConstantSheafIso Ab.{u} JY JX ZAb.{u}
  let τ₂ := (adjC.homEquiv EY ((p2s JX).obj EX)).symm (α ≫ sX)
  have h12 : gPB f hρ ≫ (gE ρX EX ιX πX hX).f = pb.map (gE ρY EY ιY πY hY).f ≫ τ₂ := (adj.homEquiv _
    _).injective <| ((adj.homEquiv_naturality_right (gPB f hρ) _).trans <| cA (· ≫ _) ((adj.homEquiv
    _ _).apply_symm_apply (gPF f hρ))).trans <| (ObjectProperty.hom_ext _ <| (cA ((gPF f hρ).hom ≫
    ·) (whiskerLeft_comp u.op ιX _)).trans <| (assoc ..).symm.trans <| (cA (· ≫ sX) hα₁.symm).trans
    <| (assoc ..).trans <| (cA (ιY ≫ ·) ((adjC.homEquiv EY _).apply_symm_apply _).symm).trans (assoc
    ..).symm).trans (adj.homEquiv_naturality_left _ τ₂).symm
  have h23 : τ₂ ≫ (gE ρX EX ιX πX hX).g = pb.map (gE ρY EY ιY πY hY).g ≫ cIso.hom := (adjC.homEquiv
    EY _).injective <|
      have hL : adjC.homEquiv EY _ (τ₂ ≫ (p2s JX).map πX) = α ≫ wL u.op (πX ≫ toSheafify JX _) := by
        rw [adjC.homEquiv_naturality_right]; dsimp only [τ₂, adjC]; rw [Equiv.apply_symm_apply]
        exact (assoc ..).trans (cA (α ≫ ·) ((whiskerLeft_comp u.op _ _).symm.trans (cA (wL u.op)
          (toSheafify_naturality JX πX).symm)))
      have hR : adjC.homEquiv EY _ (pb.map ((p2s JY).map πY) ≫ cIso.hom) = πY ≫ wL u.op (toSheafify
        JX cZ) := by
        rw [show pb.map ((p2s JY).map πY) = (p2s JY ⋙ pb).map πY from rfl,
          adjC.homEquiv_naturality_left, u.sheafPullbackConstantSheafIso_hom Ab.{u} _ _]
        exact cA (πY ≫ ·) <| (comp_id _).symm.trans <| u.homEquiv_sheafPullbackConstantSheafHom_comp
          Ab.{u} JY JX ZAb.{u} (𝟙 _)
      hL.trans <| ((cA (α ≫ ·) (whiskerLeft_comp u.op πX _)).trans <| (assoc ..).symm.trans <| cA (·
        ≫ wL u.op (toSheafify JX _)) hα₂).trans hR.symm
  (Sheaf.H.map_pullback_δ pb cIso.inv hSY hSX ⟨gPB f hρ, τ₂, cIso.hom, h12, h23⟩ 0 1 rfl
  (equivConstOne H Y ρY)).trans <| cA (Sheaf.H.δ hSX 0 1 rfl) <| Abelian.Ext.addEquiv₀.injective <|
  by change Abelian.Ext.addEquiv₀ (Sheaf.H.map cIso.hom 0 (Sheaf.H.pullback pb cIso.inv _ 0
      (equivConstOne H Y ρY))) = Abelian.Ext.addEquiv₀ (equivConstOne H X ρX)
     rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_pullback, equivConstOne, equivConstOne,
       AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, pb.map_id, comp_id, cIso.inv_hom_id]
end SchemePullbackMaps
/-! ### 2. $\mathrm{GL}_N(R)$-Equivariant Projective Space `mvProjSpace R N` -/
section MvProjSpace
variable (R : Type u) [CommRing R]
private lemma mX (N : ℕ) (i : Fin N) : MvPolynomial.X i ∈ hSm R N 1 := (mem_homogeneousSubmodule 1
  _).mpr (isHomogeneous_X R i)
private lemma irX {N : ℕ} {I : Ideal (MvPolynomial (Fin N) R)} (hX : ∀ i : Fin N, MvPolynomial.X i ∈
  I) : (irrelevant (hSm R N)).toIdeal ≤ I := (toIdeal_irrelevant_le (hSm R N)).mpr fun d hd _ hq ↦
  have hle : hSm R N 1 ≤ I.restrictScalars R := (MvPolynomial.homogeneousSubmodule_one_eq_span_X
    (σ := Fin N) (R := R)).le.trans (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hX i)
  have hpow : ∀ k, (hSm R N 1) ^ (k + 1) ≤ I.restrictScalars R := Nat.rec (by simpa using hle) fun _
    h ↦ by rw [pow_succ]; exact Submodule.mul_le.mpr fun _ a _ _ ↦ I.mul_mem_right _ (h a)
  d.casesOn (fun hd ↦ absurd hd (lt_irrefl 0)) (fun k _ hq ↦ hpow k (by
    rwa [MvPolynomial.homogeneousSubmodule_one_pow])) hd hq
/-- The projective space $\mathbb{P}^{N-1}_R = \mathrm{Proj}\,R[X_0, \dots, X_{N-1}]$. -/
abbrev mvProjSpace (N : ℕ) : Scheme.{u} := Proj (homogeneousSubmodule (Fin N) R)
/-- Canonical structural morphism $\pi : \mathbb{P}^{N-1}_R \to \mathrm{Spec}\,R$. -/
@[expose] def mvProjToSpec (N : ℕ) : mvProjSpace R N ⟶ Spec (.of R) := Proj.toSpecCoeff _
/-- Standard affine open chart $D_+(X_i) \subseteq \mathbb{P}^{N-1}_R$. -/
@[expose] def mvProjBasicOpen (N : ℕ) (i : Fin N) : (mvProjSpace R N).Opens := Proj.basicOpen
  (homogeneousSubmodule (Fin N) R) (MvPolynomial.X i)
/-- The `N` standard affine charts `D₊(X_i)` cover `mvProjSpace R N`. -/
theorem iSup_mvProjBasicOpen_eq_top (N : ℕ) : ⨆ i : Fin N, mvProjBasicOpen R N i = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irX R fun i ↦ Ideal.subset_span ⟨i, rfl⟩)
private def lEv (N : ℕ) (M : Matrix (Fin N) (Fin N) R) : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial
  (Fin N) R := aeval fun j ↦ ∑ i, MvPolynomial.C (M i j) * MvPolynomial.X i
private lemma lE1 {N} : lEv R N 1 = .id R _ := algHom_ext fun _ ↦ by simp [lEv, Matrix.one_apply]
private lemma lEm (N : ℕ) (A B : Matrix (Fin N) (Fin N) R) : (lEv R N A).comp (lEv R N B) = lEv R N
  (A * B) := algHom_ext fun _ ↦ by
  simp only [AlgHom.comp_apply, lEv, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Linear `R`-algebra automorphism of `MvPolynomial (Fin N) R` attached to `g ∈ GL (Fin N) R`. -/
def glMvPolyAlgEquiv (N : ℕ) : GL (Fin N) R →* (MvPolynomial (Fin N) R ≃ₐ[R] MvPolynomial (Fin N) R)
  := ⟨⟨fun g ↦ AlgEquiv.ofAlgHom (lEv R N g.1) (lEv R N g⁻¹.1)
    (by rw [lEm, ← Units.val_mul, mul_inv_cancel]; exact lE1 R)
    (by rw [lEm, ← Units.val_mul, inv_mul_cancel]; exact lE1 R),
  AlgEquiv.coe_toAlgHom_injective (lE1 R)⟩, fun _ _ ↦
    AlgEquiv.coe_toAlgHom_injective (lEm ..).symm⟩
/-- Action of `glMvPolyAlgEquiv R N g` on coordinate `X_j`. -/
@[simp] theorem glMvPolyAlgEquiv_X (N : ℕ) (g : GL (Fin N) R) (j : Fin N) : glMvPolyAlgEquiv R N g
  (MvPolynomial.X j) = ∑ i : Fin N, MvPolynomial.C (g.1 i j) * MvPolynomial.X i := aeval_X _ j
/-- Graded ring homomorphism underlying `glMvPolyAlgEquiv R N g`. -/
@[expose] def glMvPolyGradedHom (N : ℕ) (g : GL (Fin N) R) : homogeneousSubmodule (Fin N) R →+*ᵍ
  homogeneousSubmodule (Fin N) R := ⟨(glMvPolyAlgEquiv R N g).toRingHom, fun {_ _} hp ↦ by
  rw [mem_homogeneousSubmodule] at hp ⊢; change (lEv R N g.1 _).IsHomogeneous _; dsimp only [lEv]
  simpa only [one_mul] using IsHomogeneous.aeval hp _ (n := 1) fun _ ↦ IsHomogeneous.sum _ _ _ fun i
    _ ↦ isHomogeneous_C_mul_X _ i⟩
private abbrev GLg := @glMvPolyAlgEquiv
private def gPI (N : ℕ) (g : GL (Fin N) R) : mvProjSpace R N ≅ mvProjSpace R N := Proj.mapIso
  (glMvPolyGradedHom R N g⁻¹) (glMvPolyGradedHom R N g)
  (fun p ↦ by change (GLg R N g⁻¹ * GLg R N g) p = p; simp)
  (fun p ↦ by change (GLg R N g * GLg R N g⁻¹) p = p; simp)
/-- **Canonical Left `GL_N(R)`-Action on `mvProjSpace R N`** by scheme automorphisms. -/
def glMvProjAction (N : ℕ) : GL (Fin N) R →* Aut (mvProjSpace R N) := ⟨⟨fun g ↦ Aut.of (gPI R N g),
  Aut.ext <| Iso.ext <| (Proj.mapIso_hom ..).trans <| (Proj.map_congr (GradedRingHom.ext fun p ↦ by
    change GLg R N (1 : GL (Fin N) R)⁻¹ p = p; simp) _ _).trans Proj.map_id⟩, fun g₁ g₂ ↦ Aut.ext <|
  Iso.ext <| by
    change (gPI R N (g₁ * g₂)).hom = (gPI R N g₂).hom ≫ (gPI R N g₁).hom
    simp only [gPI, Proj.mapIso_hom, ← Proj.map_comp]
    exact Proj.map_congr (GradedRingHom.ext fun p ↦ by
      change GLg R N (g₁ * g₂)⁻¹ p = GLg R N g₂⁻¹ (GLg R N g₁⁻¹ p)
      rw [mul_inv_rev, map_mul, AlgEquiv.mul_apply]) _ _⟩
/-- Underlying morphism of `glMvProjAction R N g`. -/
theorem glMvProjAction_hom_eq (N : ℕ) (g : GL (Fin N) R) : (glMvProjAction R N g).asIso.hom =
  Proj.map (glMvPolyGradedHom R N g⁻¹) (irrelevant_le_map_of_surjective _ (glMvPolyAlgEquiv R N
  g⁻¹).surjective) := Proj.mapIso_hom ..
/-- Every `g ∈ GL (Fin N) R` acts on `mvProjSpace R N` over `Spec R`. -/
@[reassoc (attr := simp)] theorem glMvProjAction_hom_mvProjToSpec (N : ℕ) (g : GL (Fin N) R) :
  (glMvProjAction R N g).asIso.hom ≫ mvProjToSpec R N = mvProjToSpec R N :=
  (cA (· ≫ _) (glMvProjAction_hom_eq R N g)).trans (Proj.map_toSpecCoeff _ _ _ fun r ↦
    sE (AlgEquiv.commutes (glMvPolyAlgEquiv R N g⁻¹) r))
private abbrev PS := @mvProjSpace
private abbrev GA := @glMvProjAction
/-! ### 3. Equivariant Twisting Extension, Torsor $\mathcal{O}(1)^\times$, and First Chern Class -/
section Sec3Helpers
variable {X Y Z W : Scheme.{u}}
private lemma aLC (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} {W' : X.Opens} (hg : V ≤ g ⁻¹ᵁ
  U) (hf : W' ≤ f ⁻¹ᵁ V) (x : Γ(Z, U)) : (f.appLE V W' hf).hom ((g.appLE U V hg).hom x) = ((f ≫
  g).appLE U W' (hf.trans (preimage_mono f hg))).hom x := cA (fun φ : Γ(Z, U) ⟶ _ ↦ φ.hom x)
  (appLE_comp_appLE f g U V W' hg hf)
private lemma aLT (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) (x : Γ(Y, ⊤)) : (f.appLE ⊤ ⊤ h).hom x = f.appTop.hom
  x := cA (fun φ : Γ(Y, ⊤) ⟶ _ ↦ φ.hom x) <| (cA (f.app ⊤ ≫ ·) <| (cA X.presheaf.map
  (Subsingleton.elim (homOfLE h).op (𝟙 _))).trans (X.presheaf.map_id _)).trans (comp_id _)
private lemma aUi {ι : Type u} (O : ι → X.Opens) (s : ∀ i, Γ(X, O i)ˣ) {i j : ι} (hij : j = i) (h :
  O i ≤ 𝟙 X ⁻¹ᵁ O j) : aU (𝟙 X) h (s j) = s i := hij ▸ uE (cA (fun φ : Γ(X, O j) ⟶ _ ↦ φ.hom
  (s j).val) <| ((cA (· ≫ _) (Scheme.Hom.id_app _)).trans (id_comp _)).trans <| (cA X.presheaf.map
  (Subsingleton.elim _ (𝟙 _))).trans (X.presheaf.map_id _))
private lemma aUc (f : X ⟶ Y) (g : Y ⟶ Z) {ι : Type u} (O : ι → Z.Opens) (s : ∀ i, Γ(Z, O i)ˣ) {i j
  : ι} (hij : i = j) {V : Y.Opens} {K : X.Opens} (h1 : V ≤ g ⁻¹ᵁ O j) (h2 : K ≤ f ⁻¹ᵁ V) (h12 : K ≤
  (f ≫ g) ⁻¹ᵁ O i) : aU (f ≫ g) h12 (s i) = aU f h2 (aU g h1 (s j)) := by
  subst hij; exact uE (aLC f g h1 h2 (s i).val).symm
private lemma aUk' {f₁ : X ⟶ Y} {g₁ : Y ⟶ W} {f₂ : X ⟶ Z} {g₂ : Z ⟶ W} (hsq : f₁ ≫ g₁ = f₂ ≫ g₂) {ι
  : Type u} (O : ι → W.Opens) (s : ∀ i, Γ(W, O i)ˣ) {i j : ι} (hij : i = j) {V₁ : Y.Opens} {V₂ :
  Z.Opens} {K : X.Opens} (hg₁ : V₁ ≤ g₁ ⁻¹ᵁ O i) (hf₁ : K ≤ f₁ ⁻¹ᵁ V₁) (hg₂ : V₂ ≤ g₂ ⁻¹ᵁ O j) (hf₂
  : K ≤ f₂ ⁻¹ᵁ V₂) : aU f₁ hf₁ (aU g₁ hg₁ (s i)) = aU f₂ hf₂ (aU g₂ hg₂ (s j)) := by
  subst hij; exact uE <| cA (fun φ : Γ(W, O i) ⟶ _ ↦ φ.hom (s i).val) <| (appLE_comp_appLE f₁ g₁ _ _
    _ hg₁ hf₁).trans <| ((show ∀ {f g : X ⟶ W}, f = g → ∀ {U V} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ
    U), f.appLE U V hf = g.appLE U V hg from fun h ↦ h ▸ fun _ _ ↦ rfl) hsq _ _).trans
    (appLE_comp_appLE f₂ g₂ ..).symm
private lemma aUk {f₁ : X ⟶ Y} {g₁ : Y ⟶ W} {f₂ : X ⟶ Z} {g₂ : Z ⟶ W} (hsq : f₁ ≫ g₁ = f₂ ≫ g₂) {O :
  W.Opens} {V₁ : Y.Opens} {V₂ : Z.Opens} {K : X.Opens} (hg₁ : V₁ ≤ g₁ ⁻¹ᵁ O) (hf₁ : K ≤ f₁ ⁻¹ᵁ V₁)
  (hg₂ : V₂ ≤ g₂ ⁻¹ᵁ O) (hf₂ : K ≤ f₂ ⁻¹ᵁ V₂) (s : Γ(W, O)ˣ) : aU f₁ hf₁ (aU g₁ hg₁ s) = aU f₂ hf₂
  (aU g₂ hg₂ s) := aUk' hsq (fun _ : PUnit ↦ O) (fun _ ↦ s) (i := .unit) (j := .unit) rfl hg₁ ..
private lemma aUr (f : X ⟶ Y) {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens} (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁) (h1
  : V₁ ≤ f ⁻¹ᵁ U₁) (h2 : V₂ ≤ f ⁻¹ᵁ U₂) (u : Γ(Y, U₁)ˣ) : rU hV (aU f h1 u) = aU f h2 (rU hU u) :=
  uE <| cA (fun φ : Γ(Y, U₁) ⟶ _ ↦ φ.hom u.val) <| (appLE_map f h1 (homOfLE hV).op).trans (map_appLE
  f h2 (homOfLE hU).op).symm
private lemma aUq (f : X ⟶ Y) {U₁ U₂ : Y.Opens} {V : X.Opens} (hU : U₂ ≤ U₁) (h1 : V ≤ f ⁻¹ᵁ U₁) (h2
  : V ≤ f ⁻¹ᵁ U₂) (u : Γ(Y, U₁)ˣ) : aU f h2 (rU hU u) = aU f h1 u := (aUr f hU le_rfl h1 h2
  u).symm.trans <| uE <| by simp [rU]
private lemma aUt (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (c : Γ(Y, ⊤)ˣ) : aU f h
  (rU le_top c) = rU le_top (uM f.appTop c) := (aUr f le_top le_top le_top h c).symm.trans <| cA (rU
  le_top) (uE (aLT f le_top c.val))
private def gUn {ι : Type*} (V : ι → Y.Opens) (U : Y.Opens) (hVU : ∀ i, V i ≤ U) (hcov : U ≤ ⨆ i, V
  i) (u : ∀ i, Γ(Y, V i)ˣ) (hcomp : ∀ i j, rU (iL : V i ⊓ V j ≤ _) (u i) = rU (iR : V i ⊓ V j ≤ _)
  (u j)) : { w : Γ(Y, U)ˣ // ∀ i, rU (hVU i) w = u i } :=
  let g f hf := Y.sheaf.existsUnique_gluing' V U (fun i ↦ homOfLE (hVU i)) hcov f hf
  let a := g (fun i ↦ (u i).val) fun i j ↦ cA Units.val (hcomp i j)
  let b := g (fun i ↦ ((u i)⁻¹ : Γ(Y, V i)ˣ).val) fun i j ↦ cA (fun x : Γ(Y, V i ⊓ V j)ˣ ↦
    (x⁻¹ : _).val) (hcomp i j)
  have hab : a.choose * b.choose = 1 := Y.sheaf.eq_of_locally_eq' V U (fun i ↦ homOfLE (hVU i)) hcov
    _ _ fun i ↦ (map_mul ..).trans <| (congrArg₂ (· * ·) (a.choose_spec.1 i) (b.choose_spec.1
    i)).trans <| (u i).mul_inv.trans (map_one _).symm
  ⟨⟨a.choose, b.choose, hab, mul_comm a.choose b.choose ▸ hab⟩, fun i ↦ uE (a.choose_spec.1 i)⟩
end Sec3Helpers
section LRat
variable (N : ℕ)
private abbrev LinF : Type u := hSm R N 1
private def cL (i : Fin N) : LinF R N := ⟨MvPolynomial.X i, mX R N i⟩
private def bO (ℓ : LinF R N) : (PS R N).Opens := Proj.basicOpen (hSm R N) ℓ.1
private abbrev lO (U : (PS R N).Etale) (ℓ : LinF R N) : U.left.Opens := U.hom ⁻¹ᵁ bO R N ℓ
private def lR (ℓ₁ ℓ₂ : LinF R N) (U : (PS R N).Opens) (h₁ : U ≤ bO R N ℓ₁) : Γ(PS R N, U) :=
  (Proj.sectionsLinearEquivTwistingSheafZero (hSm R N) U).symm (Proj.twistingSheaf.const (i := 1) (j
  := 1) (by omega) ℓ₂.1 ℓ₁.1 ℓ₂.2 ℓ₁.2 U h₁)
private lemma lRv (ℓ₁ ℓ₂ : LinF R N) (U : (PS R N).Opens) (h₁ : U ≤ bO R N ℓ₁) (x : U) : ((lR R N ℓ₁
  ℓ₂ U h₁).1 x).val = Localization.mk ℓ₂.1 ⟨ℓ₁.1, h₁ x.2⟩ :=
  Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := hSm R N) U _ x
private lemma lRm (ℓ₁ ℓ₂ ℓ₃ : LinF R N) (U : (PS R N).Opens) (h₁ : U ≤ bO R N ℓ₁) (h₂ : U ≤ bO R N
  ℓ₂) : lR R N ℓ₁ ℓ₂ U h₁ * lR R N ℓ₂ ℓ₃ U h₂ = lR R N ℓ₁ ℓ₃ U h₁ := sE <| funext fun x ↦
  val_injective _ <| (have := x.1.isPrime; (HomogeneousLocalization.val_mul _ _).trans <|
    (congrArg₂ (· * ·) (lRv R N ℓ₁ ℓ₂ U h₁ x) (lRv R N ℓ₂ ℓ₃ U h₂ x)).trans <| (Localization.mk_mul
    ..).trans <| (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by
    simp [Submonoid.coe_mul]; ring))).trans (lRv R N ℓ₁ ℓ₃ U h₁ x).symm)
private lemma lRr (ℓ₁ ℓ₂ : LinF R N) {U V : (PS R N).Opens} (hUV : U ≤ V) (h₁ : V ≤ bO R N ℓ₁) :
  ((PS R N).presheaf.map (homOfLE hUV).op).hom (lR R N ℓ₁ ℓ₂ V h₁) = lR R N ℓ₁ ℓ₂ U (hUV.trans h₁)
  := sE <| funext fun x ↦ val_injective _ <| (lRv R N ℓ₁ ℓ₂ V h₁ ⟨x.1, hUV x.2⟩).trans (lRv ..).symm
private def lUn (ℓ₁ ℓ₂ : LinF R N) (U : (PS R N).Opens) (h₁ : U ≤ bO R N ℓ₁) (h₂ : U ≤ bO R N ℓ₂) :
    Γ(PS R N, U)ˣ :=
  have hs ℓ (h : U ≤ bO R N ℓ) : lR R N ℓ ℓ U h = 1 := sE <| funext fun x ↦
    val_injective _ <| (lRv R N ℓ ℓ U h x).trans <| (Localization.mk_self ⟨ℓ.1, h x.2⟩).trans
    HomogeneousLocalization.val_one.symm
  ⟨lR R N ℓ₁ ℓ₂ U h₁, lR R N ℓ₂ ℓ₁ U h₂, (lRm ..).trans (hs ℓ₁ h₁), (lRm ..).trans (hs ℓ₂ h₂)⟩
private def lT (U : (PS R N).Etale) (ℓ₁ ℓ₂ : LinF R N) : Γ(U.left, lO R N U ℓ₁ ⊓ lO R N U ℓ₂)ˣ := aU
  U.hom (U := bO R N ℓ₁ ⊓ bO R N ℓ₂) (V := lO R N U ℓ₁ ⊓ lO R N U ℓ₂) le_rfl (lUn R N ℓ₁ ℓ₂ _ iL iR)
private def gL (g : GL (Fin N) R) (ℓ : LinF R N) : LinF R N := ⟨GLg R N g ℓ.1,
  (glMvPolyGradedHom R N g).2 ℓ.2⟩
private lemma gPl (g : GL (Fin N) R) (ℓ : LinF R N) : (GA R N g).asIso.hom ⁻¹ᵁ bO R N (gL R N g ℓ) =
    bO R N ℓ := by
  rw [glMvProjAction_hom_eq]; change Proj.basicOpen _ ((GLg R N g⁻¹ * GLg R N g) ℓ.1) = _; simp [bO]
private def lSb {I : Type u} (ι : I → LinF R N) (U : (PS R N).Etale) : AddSubgroup (ULift ℤ ×
    (∀ i : I, Additive Γ(U.left, lO R N U (ι i))ˣ)) where
  carrier := { p | ∀ i j : I, rU (iR : lO R N U (ι i) ⊓ lO R N U (ι j) ≤ _) (p.2 j).toMul =
    lT R N U (ι i) (ι j) ^ p.1.down * rU (iL : lO R N U (ι i) ⊓ lO R N U (ι j) ≤ _) (p.2 i).toMul }
  zero_mem' _ _ := by simp
  add_mem' ha hb i j := by simp only [Prod.fst_add, ULift.add_down, Prod.snd_add, Pi.add_apply,
    toMul_add, map_mul, zpow_add, ha i j, hb i j]; ac_rfl
  neg_mem' ha i j := by simp only [Prod.fst_neg, ULift.neg_down, Prod.snd_neg, Pi.neg_apply,
    toMul_neg, map_inv, zpow_neg, ha i j, mul_inv]
end LRat
private lemma pmR {R' : Type u} [CommRing R'] {M N : ℕ} (F : hSm R N →+*ᵍ hSm R' M) (hF : irrelevant
  _ ≤ (irrelevant _).map F) (ℓ₁ ℓ₂ : LinF R N) (ℓ₁' ℓ₂' : LinF R' M) (e₁ : F ℓ₁.1 = ℓ₁'.1) (e₂ : F
  ℓ₂.1 = ℓ₂'.1) {U : (PS R N).Opens} (h₁ : U ≤ bO R N ℓ₁) {V : (PS R' M).Opens} (hV : V ≤ Proj.map F
  hF ⁻¹ᵁ U) (h₁' : V ≤ bO R' M ℓ₁') : (Proj.map F hF).appLE U V hV (lR R N ℓ₁ ℓ₂ U h₁) = lR R' M ℓ₁'
  ℓ₂' V h₁' := sE <| funext fun y ↦ val_injective _ <| (Proj.twistingSheaf.val_map_appLE_apply (𝒜 :=
  hSm R N) (ℬ := hSm R' M) F hF hV _ y).trans <| (cA
  (ProjectiveSpectrum.TwistingSheaf.localizationsMap F hF y.1) (lRv R N ℓ₁ ℓ₂ U h₁ ⟨_, hV
  y.2⟩)).trans <| (ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk F hF y.1 ℓ₂.1 ⟨ℓ₁.1, h₁ (hV
  y.2)⟩).trans <| (congrArg₂ Localization.mk e₂ (sE e₁)).trans (lRv R' M ℓ₁' ℓ₂' V h₁' y).symm
private structure LFD (H : Type u) (N : ℕ) where
  Idx : Type u
  form : Idx → LinF R N
  act : H → Idx → Idx
private def ILF {H : Type u} [Group H] {N : ℕ} (D : LFD R H N) (φ : H →* GL (Fin N) R) : Prop := (∀
  i, D.act 1 i = i) ∧ (∀ h₂ h₁ i, D.act (h₂ * h₁) i = D.act h₂ (D.act h₁ i)) ∧ (∀ h i, D.form (D.act
  h i) = gL R N (φ h) (D.form i))
private def flF {H : Type u} [Group H] (N : ℕ) (φ : H →* GL (Fin N) R) : LFD R H N := ⟨LinF R N, id,
  fun h ℓ ↦ gL R N (φ h) ℓ⟩
private lemma fLF {H : Type u} [Group H] (N : ℕ) (φ : H →* GL (Fin N) R) : ILF R (flF R
  N φ) φ := ⟨fun ℓ ↦ sE (by change GLg R N (φ 1) ℓ.1 = ℓ.1; simp), fun h₂ h₁ ℓ ↦
  sE <| (cA (fun g ↦ GLg R N g ℓ.1) (φ.map_mul h₂ h₁)).trans (cA (· ℓ.1)
    ((GLg R N).map_mul (φ h₂) (φ h₁))), fun _ _ ↦ rfl⟩
private lemma lE {N : ℕ} {I : Type u} {ι : I → LinF R N} {U : (PS R N).Etale} {a b : lSb R N ι U}
  (h1 : a.1.1 = b.1.1) (h2 : ∀ i, (a.1.2 i).toMul = (b.1.2 i).toMul) : a = b := sE (Prod.ext h1
  (funext fun i ↦ toMul.injective (h2 i)))
private lemma rUt {Y : Scheme.{u}} {U V W : Y.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (u : Γ(Y, U)ˣ) : rU
  h2 (rU h1 u) = rU (h2.trans h1) u := uE <| cA (fun φ : Γ(Y, U) ⟶ _ ↦ φ.hom u.val)
  (Y.presheaf.map_comp _ _).symm
section LinFormExt
variable {H : Type u} [Group H] {N : ℕ} {ρ : H →* Aut (mvProjSpace R N)} {φ : H →* GL (Fin N) R}
  (hρφ : ∀ h, ρ h = glMvProjAction R N (φ h))
include hρφ
private lemma lTp {W U : ES H (PS R N) ρ} (ψ : W ⟶ U) (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : LinF R N) (e₁ : ℓ₁' = gL R N
  (φ ψ.groupElem) ℓ₁) (e₂ : ℓ₂' = gL R N (φ ψ.groupElem) ℓ₂) (hO : lO R N W.toEtale ℓ₁ ⊓ lO R N
  W.toEtale ℓ₂ ≤ ψ.left ⁻¹ᵁ (lO R N U.toEtale ℓ₁' ⊓ lO R N U.toEtale ℓ₂')) : aU ψ.left hO (lT R N
  U.toEtale ℓ₁' ℓ₂') = lT R N W.toEtale ℓ₁ ℓ₂ := by
  subst e₁; subst e₂; let g := φ ψ.groupElem; let b := bO R N
  let hs := irrelevant_le_map_of_surjective (glMvPolyGradedHom R N g⁻¹) (GLg R N g⁻¹).surjective
  let gm := Proj.map (glMvPolyGradedHom R N g⁻¹) hs
  have hw : ψ.left ≫ U.toEtale.hom = W.toEtale.hom ≫ gm := by rw [← ψ.w, hρφ, glMvProjAction_hom_eq]
  have hpre : b ℓ₁ ⊓ b ℓ₂ ≤ gm ⁻¹ᵁ (b (gL R N g ℓ₁) ⊓ b (gL R N g ℓ₂)) := by
    dsimp [gm]; rw [← glMvProjAction_hom_eq]; exact fun _ hx ↦ ⟨(gPl ..).ge hx.1, (gPl ..).ge hx.2⟩
  have hinv (ℓ : LinF R N) : glMvPolyGradedHom R N g⁻¹ (gL R N g ℓ).1 = ℓ.1 := by
    change (GLg R N g⁻¹ * GLg R N g) ℓ.1 = ℓ.1; simp
  exact (aUk hw le_rfl hO hpre le_rfl (lUn R N _ _ _ iL iR)).trans <| cA (aU W.toEtale.hom le_rfl)
    (uE <| pmR R _ hs _ _ ℓ₁ ℓ₂ (hinv ℓ₁) (hinv ℓ₂) iL hpre iL)
private lemma lH {D : LFD R H N} (hD : ILF R D φ) {W U : ES H (PS R N) ρ} (ψ : W ⟶ U) (i : D.Idx) :
  lO R N W.toEtale (D.form i) ≤ ψ.left ⁻¹ᵁ lO R N U.toEtale (D.form (D.act ψ.groupElem i)) :=
  (hD.2.2 _ _).symm ▸ fun x hx ↦ (cA (·.base x ∈ bO R N _) (ψ.w.symm.trans (cA (fun a ↦
    W.toEtale.hom ≫ a.asIso.hom) (hρφ _)))).mpr ((gPl R N (φ ψ.groupElem) (D.form i)).ge hx)
private def lP {D : LFD R H N} (hD : ILF R D φ) : (ES H (PS R N) ρ)ᵒᵖ ⥤ Ab.{u} := ⟨fun U ↦
  AddCommGrpCat.of (lSb R N D.form U.unop.toEtale), fun {U W} ψ ↦ ofHom ⟨⟨fun a ↦ ⟨(a.1.1, fun i ↦
  ofMul <| aU ψ.unop.left (lH R hρφ hD ψ.unop i) (a.1.2 (D.act ψ.unop.groupElem i)).toMul), fun i₁
  i₂ ↦ by
    dsimp only; let h := ψ.unop.groupElem; let W₀ := W.unop.toEtale; let U₀ := U.unop.toEtale
    have hO : lO R N W₀ (D.form i₁) ⊓ lO R N W₀ (D.form i₂) ≤ ψ.unop.left ⁻¹ᵁ (lO R N U₀ (D.form
      (D.act h i₁)) ⊓ lO R N U₀ (D.form (D.act h i₂))) := fun _ hx ↦ ⟨lH R hρφ hD ψ.unop i₁ hx.1, lH
      R hρφ hD ψ.unop i₂ hx.2⟩
    have ha := cA (aU ψ.unop.left hO) (a.2 (D.act h i₁) (D.act h i₂))
    rw [map_mul, map_zpow, lTp R hρφ ψ.unop _ _ _ _ (hD.2.2 h i₁) (hD.2.2 h i₂) hO] at ha
    rw [toMul_ofMul, toMul_ofMul, aUr ψ.unop.left iR iR (lH R hρφ hD ψ.unop i₂) hO, aUr ψ.unop.left
      iL iL (lH R hρφ hD ψ.unop i₁) hO, ha]⟩, lE R rfl fun i ↦ map_one (aU ψ.unop.left (lH R hρφ hD
      ψ.unop i))⟩, fun _ _ ↦ lE R rfl fun i ↦ map_mul (aU ψ.unop.left (lH R hρφ hD ψ.unop i)) ..⟩,
  fun U ↦ aE fun a ↦ lE R rfl fun i ↦ aUi (fun j ↦ lO R N U.unop.toEtale (D.form j)) (fun j ↦ (a.1.2
  j).toMul) (hD.1 i) _, fun {U _ _} ψ₂ ψ₁ ↦ aE fun a ↦ lE R rfl fun i ↦ aUc ψ₁.unop.left
  ψ₂.unop.left (fun j ↦ lO R N U.unop.toEtale (D.form j)) (fun j ↦ (a.1.2 j).toMul) (hD.2.1 ..) ..⟩
private def lI {D : LFD R H N} (hD : ILF R D φ) : (gS H (PS R N) ρ).obj ⟶ lP R hρφ hD := ⟨fun _ ↦
  ofHom ⟨⟨fun c ↦ ⟨(⟨0⟩, fun _ ↦ ofMul (rU le_top c.toMul)), fun _ _ ↦ by
    rw [zpow_zero, one_mul]; exact (rUt le_top _ _).trans (rUt le_top _ _).symm⟩, lE R rfl fun _ ↦
    map_one (rU le_top)⟩, fun c₁ c₂ ↦ lE R rfl fun _ ↦ map_mul (rU le_top) c₁.toMul c₂.toMul⟩, fun
    {_ _} ψ ↦ aE fun c ↦ lE R rfl fun _ ↦ (aUt ψ.unop.left _ c.toMul).symm⟩
private def lSC {D : LFD R H N} (hD : ILF R D φ) : ShortComplex (Sheaf (ET H (PS R N) ρ) Ab.{u}) :=
  gE ρ (lP R hρφ hD) (lI R hρφ hD) ⟨fun _ ↦ ofHom ⟨⟨(·.1.1), rfl⟩, fun _ _ ↦ rfl⟩, fun _ _ _ ↦
    aE fun _ ↦ rfl⟩ (by ext _ _; rfl)
private lemma lSe {D : LFD R H N} (hD : ILF R D φ) (cIdx : Fin N → D.Idx) (hc : ∀ k, D.form (cIdx k)
  = cL R N k) : (lSC R hρφ hD).ShortExact :=
  have hcovC (U : (PS R N).Etale) : ⨆ k : Fin N, lO R N U (D.form (cIdx k)) = ⊤ := top_le_iff.mp
    fun x _ ↦ let ⟨k, hk⟩ := mem_iSup.mp ((iSup_mvProjBasicOpen_eq_top R N).ge (Set.mem_univ
      (U.hom.base x))); mem_iSup.mpr ⟨k, (hc k).symm ▸ hk⟩
  gEs ρ _ _ _ (by ext _ _; rfl) (fun U _ _ h ↦ toMul.injective <| uE <|
    U.unop.toEtale.left.sheaf.eq_of_locally_eq' (fun k ↦ lO R N U.unop.toEtale (D.form (cIdx k))) ⊤
    (fun _ ↦ homOfLE le_top) (hcovC U.unop.toEtale).ge _ _ fun k ↦ cA (fun x : lSb R N D.form
    U.unop.toEtale ↦ (x.1.2 (cIdx k)).toMul.val) h) (fun U a ha ↦
    let U₀ := U.unop.toEtale; let O i := lO R N U₀ (D.form i)
    have htr0 i₁ i₂ : rU (iR : O i₁ ⊓ O i₂ ≤ _) (a.1.2 i₂).toMul = rU (iL : O i₁ ⊓ O i₂ ≤ _) (a.1.2
      i₁).toMul := by simpa [show a.1.1.down = 0 from cA ULift.down ha] using a.2 i₁ i₂
    let u := gUn (fun k ↦ O (cIdx k)) ⊤ (fun _ ↦ le_top) (hcovC U₀).ge (fun k ↦ (a.1.2 (cIdx
      k)).toMul) fun k j ↦ (htr0 (cIdx k) (cIdx j)).symm
    ⟨ofMul u.1, lE R ha.symm fun i ↦ uE <| U₀.left.sheaf.eq_of_locally_eq' (fun k ↦ O (cIdx k) ⊓ O
      i) (O i) (fun _ ↦ homOfLE iR) (fun x hx ↦ (mem_iSup.mp ((hcovC U₀).ge (Set.mem_univ x))).elim
      fun k hk ↦ mem_iSup.mpr ⟨k, hk, hx⟩) _ _ fun k ↦ Eq.trans (cA Units.val ((rUt ..).trans (rUt
      ..).symm)) ((cA (fun z : Γ(U₀.left, O (cIdx k))ˣ ↦ (rU (iL : O (cIdx k) ⊓ O i ≤ _) z).val)
      (u.2 k)).trans (cA Units.val (htr0 (cIdx k) i)).symm)⟩) ⟨fun {U} d ↦
    (mem_equivEtaleTopology_iff H (PS R N) ρ _).mpr fun x ↦ (mem_iSup.mp ((hcovC U.toEtale).ge
    (Set.mem_univ x))).elim fun k hxk ↦
      let ℓk := D.form (cIdx k); let B := bO R N; let b i := B (D.form i)
      let Uk : (PS R N).Etale := Etale.mk ((lO R N U.toEtale ℓk).ι ≫ U.toEtale.hom)
      let fUk : Uk.left ⟶ PS R N := Uk.hom; let lU i := lO R N Uk (D.form i)
      have hUk : (⊤ : Uk.left.Opens) ≤ fUk ⁻¹ᵁ B ℓk := fun y _ ↦ y.2
      let e : lSb R N D.form Uk := ⟨(d, fun i ↦ ofMul <| (aU fUk (U := B ℓk ⊓ b i) (V := lU i)
        (le_inf (le_top.trans hUk) le_rfl) (lUn R N ℓk (D.form i) _ iL iR)) ^ d.down), fun i j ↦ by
        dsimp only; let O := B ℓk ⊓ (b i ⊓ b j)
        have hO : lU i ⊓ lU j ≤ fUk ⁻¹ᵁ O := fun _ hy ↦ ⟨hUk trivial, hy.1, hy.2⟩
        have h2 : O ≤ B ℓk ⊓ b j := fun _ h ↦ ⟨h.1, h.2.2⟩
        have h1 : O ≤ B ℓk ⊓ b i := fun _ h ↦ ⟨h.1, h.2.1⟩
        rw [toMul_ofMul, toMul_ofMul, map_zpow, map_zpow, ← mul_zpow]; congr 1
        have hU : rU h2 (lUn R N ℓk (D.form j) _ iL iR) = rU (iR : O ≤ b i ⊓ b j) (lUn R N (D.form
          i) (D.form j) _ iL iR) * rU h1 (lUn R N ℓk (D.form i) _ iL iR) := uE <| (lRr ..).trans <|
          (lRm R N ℓk (D.form i) (D.form j) O (fun _ h ↦ h.1) (fun _ h ↦ h.2.1)).symm.trans <|
          (mul_comm ..).trans (congrArg₂ (· * ·) (lRr ..).symm (lRr ..).symm)
        exact (aUr fUk h2 iR _ hO _).trans <| (cA (aU fUk hO) hU).trans <| (map_mul ..).trans <|
          congrArg₂ (· * ·) (aUq fUk (iR : O ≤ b i ⊓ b j) le_rfl hO _) (aUr fUk h1 iL _ hO _).symm⟩
      ⟨Uk, mkEtaleHom (PS R N) (lO R N U.toEtale ℓk).ι rfl, ⟨x, hxk⟩, ⟨e, rfl⟩, rfl⟩⟩
end LinFormExt
private abbrev o1C (N : ℕ) := lSC R (ρ := GA R N) (φ := MonoidHom.id _) (fun _ ↦ rfl) (fLF R N _)
/-- Middle equivariant twisting extension sheaf `ℰ_{𝒪(1)}` on `mvProjSpace R N`. -/
def equivO1Sheaf (N : ℕ) : Sheaf (equivEtaleTopology (GL (Fin N) R) (mvProjSpace R N)
  (glMvProjAction R N)) AddCommGrpCat.{u} := (o1C R N).X₂
/-- Canonical inclusion `𝔾_m ⟶ ℰ_{𝒪(1)}` in the equivariant twisting extension. -/
def equivO1Incl (N : ℕ) : gmEquivEtaleSheaf (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) ⟶
  equivO1Sheaf R N := (o1C R N).f
/-- Canonical degree projection `ℰ_{𝒪(1)} ⟶ ℤ` in the equivariant twisting extension. -/
def equivO1Proj (N : ℕ) : equivO1Sheaf R N ⟶ (constantSheaf _ _).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (o1C R N).g
/-- **Canonical Equivariant Twisting Short Exact Sequence** `0 → 𝔾_m → ℰ_{𝒪(1)} → ℤ → 0`. -/
@[expose] def equivO1ShortComplex (N : ℕ) : ShortComplex (Sheaf (equivEtaleTopology (GL (Fin N) R)
  (mvProjSpace R N) (glMvProjAction R N)) AddCommGrpCat.{u}) := ShortComplex.mk (equivO1Incl R N)
  (equivO1Proj R N) (by exact (o1C R N).zero)
/-- First term of `equivO1ShortComplex R N` is `𝔾_m`. -/
@[simp] theorem equivO1ShortComplex_X₁ (N : ℕ) : (equivO1ShortComplex R N).X₁ = gmEquivEtaleSheaf
  (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) := rfl
/-- Third term of `equivO1ShortComplex R N` is the constant sheaf `ℤ`. -/
@[simp] theorem equivO1ShortComplex_X₃ (N : ℕ) : (equivO1ShortComplex R N).X₃ =
  (constantSheaf _ _).obj (AddCommGrpCat.of (ULift ℤ)) := rfl
/-- `equivO1ShortComplex R N` is short exact. -/
theorem shortExact_equivO1ShortComplex (N : ℕ) : (equivO1ShortComplex R N).ShortExact := lSe R (ρ :=
  GA R N) (φ := MonoidHom.id _) (fun _ ↦ rfl) (fLF R N (MonoidHom.id _)) (cL R N) (fun _ ↦ rfl)
/-- **Canonical Equivariant Twisting Class** `[𝒪(1)] ∈ H^1_et(GL_N(R), ℙ^{N-1}_R; 𝔾_m)`. -/
@[expose] def equivO1Class (N : ℕ) : Sheaf.H (gmEquivEtaleSheaf (GL (Fin N) R) (mvProjSpace R N)
  (glMvProjAction R N)) 1 :=
  Sheaf.H.δ (shortExact_equivO1ShortComplex R N) 0 1 rfl (equivConstOne _ _ _)
/-- Characterization of `equivO1Class R N` as the coboundary of `1 ∈ H^0(ℤ)`. -/
theorem equivO1Class_eq_delta (N : ℕ) : equivO1Class R N = Sheaf.H.δ
  (shortExact_equivO1ShortComplex R N) 0 1 rfl (equivConstOne _ _ _) := rfl
/-- **Canonical `GL_N(R)`-Equivariant Twisting `𝔾_m`-Torsor** `Isom(𝒪(1), 𝒪)` on `ℙ^{N-1}_R`. -/
@[expose] def equivO1Torsor (N : ℕ) : Sheaf.Torsor ((abelianSheafToGrpSheaf _).obj
  (gmEquivEtaleSheaf (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N))) :=
  (shortExact_equivO1ShortComplex R N).isGroupExtension.lifts (Sheaf.H.zeroMulEquivSections _
    (.ofAdd (equivConstOne _ _ _)))
/-- Characterization of `equivO1Torsor R N` as the extension-lift torsor of `1 ∈ H^0(ℤ)`. -/
theorem equivO1Torsor_eq_lifts (N : ℕ) : equivO1Torsor R N = (shortExact_equivO1ShortComplex R
  N).isGroupExtension.lifts (Sheaf.H.zeroMulEquivSections _ (.ofAdd (equivConstOne _ _ _))) := rfl
/-- The nonabelian `H^1` class of `equivO1Torsor R N` equals `equivO1Class R N`. -/
theorem equivO1Torsor_class_eq (N : ℕ) : Sheaf.NonabelianH1.equivSheafH _ (Sheaf.NonabelianH1.mk
  (equivO1Torsor R N)) = equivO1Class R N := by
  have h := Sheaf.NonabelianH1.equivSheafH_connecting (shortExact_equivO1ShortComplex R N)
    (Sheaf.H.zeroMulEquivSections _ (.ofAdd (equivConstOne _ _ _)))
  rw [Sheaf.NonabelianH1.connecting_def, MulEquiv.symm_apply_apply] at h; exact h
/-- **Equivariant First Étale Chern Class** `ξ = c_1^{eq}(𝒪(1))`. -/
@[expose] def equivFirstChern (N n : ℕ) (hn : IsUnit (n : Γ(mvProjSpace R N, ⊤))) : Sheaf.H
  (muEquivEtaleSheaf (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n) 2 := equivKummerDelta
  (glMvProjAction R N) n hn 1 (equivO1Class R N)
/-- Invertibility of `n` in `R` transfers to `Γ(Spec (.of R), ⊤)`. -/
theorem isUnit_natCast_spec {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : Γ(Spec (.of R), ⊤)) :=
  (map_natCast (ΓSpecIso (.of R)).inv.hom n) ▸ hn.map (ΓSpecIso (.of R)).inv.hom
/-- Invertibility of `n` in `R` transfers to `Γ(mvProjSpace R N, ⊤)`. -/
theorem isUnit_natCast_mvProjSpace {N n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : Γ(mvProjSpace R N,
  ⊤)) := (map_natCast (mvProjToSpec R N).appTop.hom n) ▸ (isUnit_natCast_spec R hn).map _
private lemma gRO {H₁ : Type u} [Group H₁] (N : ℕ) (φ : H₁ →* GL (Fin N) R) (D : LFD R H₁ N) (hD :
  ILF R D φ) (cIdx : Fin N → D.Idx) (hc : ∀ k, D.form (cIdx k) = cL R N k) : equivGmRestrict (GA R
  N) φ 1 (equivO1Class R N) = Sheaf.H.δ (lSe R (ρ := (GA R N).comp φ) (fun _ ↦ rfl) hD cIdx hc) 0 1
  rfl (equivConstOne _ _ _) := by
  let ρ₁ := (GA R N).comp φ; let J := ET H₁ (PS R N) ρ₁; let hSF := lSe R (ρ := ρ₁) (fun _ ↦ rfl)
    (fLF R N φ) (cL R N) (fun _ ↦ rfl)
  refine (gRδ (GA R N) φ (h₂ := by ext _ _; rfl) (shortExact_equivO1ShortComplex R N) hSF
    ⟨fun _ ↦ 𝟙 _, fun {_ _} _ ↦ by ext _; rfl⟩ (by ext _ _; rfl) (by ext _ _; rfl)).trans ?_
  let res : lP R (ρ := ρ₁) (fun _ ↦ rfl) (fLF R N φ) ⟶ lP R (ρ := ρ₁) (fun _ ↦ rfl) hD := ⟨fun _ ↦
    ofHom ⟨⟨fun a ↦ ⟨(a.1.1, fun i ↦ a.1.2 (D.form i)), fun _ _ ↦ a.2 ..⟩, rfl⟩, fun _ _ ↦ rfl⟩, fun
    {_ _} ψ ↦ aE fun a ↦ lE R rfl fun i ↦ (show ∀ {ℓ₁ ℓ₂ : LinF R N}, ℓ₁ = ℓ₂ → ∀ {V} (h1 : V ≤
    ψ.unop.left ⁻¹ᵁ lO R N _ ℓ₁) h2, aU ψ.unop.left h1 (a.1.2 ℓ₁).toMul = aU ψ.unop.left h2 (a.1.2
    ℓ₂).toMul from fun h ↦ h ▸ fun _ _ ↦ rfl) (hD.2.2 _ i).symm _ _⟩
  exact (Sheaf.H.map_id_apply _).symm.trans <| (Sheaf.H.δ_naturality 0 1 rfl hSF (lSe R (ρ := ρ₁)
    (fun _ ↦ rfl) hD cIdx hc) ⟨𝟙 _, (p2s J).map res, 𝟙 _, ObjectProperty.hom_ext _ <| by
      change 𝟙 _ ≫ lI R (ρ := ρ₁) _ hD ≫ toSheafify J _ = (lI R (ρ := ρ₁) _ _ ≫ toSheafify J _) ≫
        sheafifyMap J res; rw [id_comp, assoc, ← toSheafify_naturality, ← assoc]; congr 1,
    ((p2s J).map_comp res _).symm.trans (comp_id _).symm⟩ (equivConstOne _ _ _)).symm.trans <|
    cA (Sheaf.H.δ _ 0 1 rfl) (Sheaf.H.map_id_apply _)
private lemma gPlf {R' : Type u} [CommRing R'] {H : Type u} [Group H] {M N : ℕ} {ρ₁ : H →* Aut (PS
  R' M)} {φ₁ : H →* GL (Fin M) R'} (hρφ₁ : ∀ h, ρ₁ h = GA R' M (φ₁ h)) {ρ₂ : H →* Aut (PS R N)} {φ₂
  : H →* GL (Fin N) R} (hρφ₂ : ∀ h, ρ₂ h = GA R N (φ₂ h)) (F : hSm R N →+*ᵍ hSm R' M) (hF :
  irrelevant _ ≤ (irrelevant _).map F) (hρ : ∀ h, (ρ₁ h).asIso.hom ≫ Proj.map F hF = Proj.map F hF ≫
  (ρ₂ h).asIso.hom) {D₁ : LFD R' H M} (hD₁ : ILF R' D₁ φ₁) (c₁ : Fin M → D₁.Idx) (hc₁ : ∀ k, D₁.form
  (c₁ k) = cL R' M k) (emb : D₁.Idx → LinF R N) (hemb_act : ∀ h i, gL R N (φ₂ h) (emb i) = emb
  (D₁.act h i)) (hemb_F : ∀ i, F (emb i).1 = (D₁.form i).1) : equivGmPullback (Proj.map F hF) hρ 1
  (Sheaf.H.δ (lSe R hρφ₂ (fLF R N φ₂) (cL R N) (fun _ ↦ rfl)) 0 1 rfl (equivConstOne H (PS R N) ρ₂))
  = Sheaf.H.δ (lSe R' hρφ₁ hD₁ c₁ hc₁) 0 1 rfl (equivConstOne H (PS R' M) ρ₁) :=
  let f := Proj.map F hF; let u := EBC f hρ
  have hpre (i : D₁.Idx) : f ⁻¹ᵁ bO R N (emb i) = bO R' M (D₁.form i) := by
    change Proj.basicOpen _ (F (emb i).1) = _; rw [hemb_F i]; rfl
  have hle (V : (ES H (PS R N) ρ₂)ᵒᵖ) (i : D₁.Idx) : lO R' M (u.obj V.unop).toEtale (D₁.form i) ≤
    (fst V.unop.toEtale.hom f) ⁻¹ᵁ lO R N V.unop.toEtale (emb i) := fun x hx ↦
    (cA (·.base x ∈ bO R N _) (condition (f := V.unop.toEtale.hom) (g := f))).mpr ((hpre i).ge hx)
  gPδ f hρ (lSe R hρφ₂ (fLF R N φ₂) (cL R N) (fun _ ↦ rfl)) (lSe R' hρφ₁ hD₁ c₁ hc₁) ⟨fun V ↦
    let V₀ := V.unop.toEtale; let uV := (u.obj V.unop).toEtale; let p₁ := fst V₀.hom f
    ofHom ⟨⟨fun a ↦ ⟨(a.1.1, fun i ↦ ofMul <| aU p₁ (hle V i) (a.1.2 (emb i)).toMul), fun i j ↦
      let d₁ := D₁.form i; let d₂ := D₁.form j; let L := lO R' M uV; let LV := lO R N V₀
      have hO : L d₁ ⊓ L d₂ ≤ p₁ ⁻¹ᵁ (LV (emb i) ⊓ LV (emb j)) := fun _ x ↦ ⟨hle V i x.1, hle V j
        x.2⟩; have hpo : bO R' M d₁ ⊓ bO R' M d₂ ≤ f ⁻¹ᵁ (bO R N (emb i) ⊓ bO R N (emb j)) := fun _
        z ↦ ⟨(hpre i).ge z.1, (hpre j).ge z.2⟩
      have htr : aU p₁ hO (lT R N V₀ (emb i) (emb j)) = lT R' M uV d₁ d₂ := (aUk (condition (f :=
        V₀.hom) (g := f)) le_rfl hO hpo le_rfl (lUn R N _ _ _ iL iR)).trans <| cA (aU (uV.hom :
        uV.left ⟶ _) le_rfl) <| uE <| pmR R F hF _ _ _ _ (hemb_F i) (hemb_F j) iL hpo iL
      (aUr p₁ iR iR (hle V j) hO _).trans <| (cA (aU p₁ hO) (a.2 (emb i) (emb j))).trans <|
        (map_mul ..).trans <| congrArg₂ (· * ·) ((map_zpow (aU p₁ hO) ..).trans (cA (· ^ _) htr))
        (aUr p₁ iL iL (hle V i) hO _).symm⟩, lE R' rfl fun i ↦ map_one (aU p₁ (hle V i))⟩,
      fun _ _ ↦ lE R' rfl fun i ↦ map_mul (aU p₁ (hle V i)) ..⟩,
    fun {V W} ψ ↦ aE fun a ↦ lE R' rfl fun i ↦ aUk' (lift_fst .. : (u.map ψ.unop).left ≫ fst
      V.unop.toEtale.hom f = fst W.unop.toEtale.hom f ≫ ψ.unop.left).symm (fun j ↦ lO R N
      V.unop.toEtale j) _ (hemb_act ..) ..⟩ (NatTrans.ext <| funext fun _ ↦ aE fun c ↦ lE R' rfl
    fun _ ↦ aUt _ _ c.toMul) (by ext _ _; rfl)
/-! ### 4(a). Functoriality: Diagonal Torus and Coordinate Sections -/
/-- The split diagonal torus $T_N(R) = (R^\times)^N$. -/
abbrev DiagTorus (N : ℕ) : Type u := Fin N → Rˣ
/-- Diagonal embedding $T_N(R) \hookrightarrow \mathrm{GL}_N(R)$. -/
@[expose] def diagTorusToGL (N : ℕ) : DiagTorus R N →* GL (Fin N) R where
  toFun t := ⟨Matrix.diagonal fun i ↦ (t i : R), Matrix.diagonal fun i ↦ ((t i)⁻¹ : Rˣ).val,
    by rw [Matrix.diagonal_mul_diagonal]; ext _ _; simp [Matrix.one_apply],
    by rw [Matrix.diagonal_mul_diagonal]; ext _ _; simp [Matrix.one_apply]⟩
  map_one' := Units.ext (by ext _ _; simp [Matrix.one_apply])
  map_mul' _ _ := Units.ext (by rw [Units.val_mul, Matrix.diagonal_mul_diagonal]; rfl)
private abbrev DT := @DiagTorus
private abbrev dT := @diagTorusToGL
private abbrev ρDT (N : ℕ) := (GA R N).comp (dT R N)
private lemma dGL (N : ℕ) (t : DT R N) (i : Fin N) : (gL R N (dT R N t) (cL R N i)).1 =
  MvPolynomial.C (t i : R) * MvPolynomial.X i := (glMvPolyAlgEquiv_X R N _ i).trans <| by
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [diagTorusToGL, h]) (fun h ↦ absurd
    (Finset.mem_univ i) h)]; simp [diagTorusToGL]
private def sU {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (U : X.Etale) : Rˣ →* Γ(U.left, ⊤)ˣ := uM
  ((ΓSpecIso (.of R)).inv ≫ (U.hom ≫ p).appTop)
private def cP {X : Scheme.{u}} {N : ℕ} {ρX : DT R N →* Aut X} (p : X ⟶ Spec (.of R)) (hp : ∀ t, (ρX
  t).asIso.hom ≫ p = p) (i : Fin N) : (ES (DT R N) X ρX)ᵒᵖ ⥤ Ab.{u} := ⟨fun U ↦ AddCommGrpCat.of
  (ULift ℤ × Additive Γ(U.unop.toEtale.left, ⊤)ˣ), fun {_ W} ψ ↦ ofHom ⟨⟨fun q ↦ (q.1, ofMul (sU R p
  W.unop.toEtale (ψ.unop.groupElem i) ^ q.1.down * uM ψ.unop.left.appTop q.2.toMul)), Prod.ext rfl
  (cA ofMul (by simp))⟩, fun _ _ ↦ Prod.ext rfl (cA ofMul <| by simp only [Prod.fst_add,
  ULift.add_down, Prod.snd_add, toMul_add, toMul_ofMul, map_mul, zpow_add]; ac_rfl)⟩, fun U ↦ aE fun
  q ↦ Prod.ext rfl <| cA ofMul <| (congrArg₂ (· * ·) ((cA (· ^ q.1.down) (map_one _)).trans
  (one_zpow _)) (uE <| cA (fun φ : Γ(U.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom q.2.toMul.val)
  id_appTop)).trans (one_mul _), fun {U V W} ψ₂ ψ₁ ↦ aE fun q ↦ Prod.ext rfl <| cA ofMul <| by
    let g₁ := ψ₁.unop; let g₂ := ψ₂.unop; let f₁ := uM g₁.left.appTop
    let sW := sU R p W.unop.toEtale; let h₁ := g₁.groupElem i; let h₂ := g₂.groupElem i
    have hsc : f₁ (sU R p V.unop.toEtale h₂) = sW h₂ := uE <| by
      change ((ΓSpecIso (.of R)).inv ≫ (V.unop.toEtale.hom ≫ p).appTop ≫ g₁.left.appTop).hom _ = _
      rw [← comp_appTop, ← assoc]; exact cA (fun θ : W.unop.toEtale.left ⟶ _ ↦ ((ΓSpecIso (.of
        R)).inv ≫ θ.appTop).hom _) (by rw [← g₁.w, assoc, hp])
    exact (congrArg₂ (· * ·) (cA (· ^ q.1.down) (map_mul sW h₂ h₁)) (uE <| cA (fun φ :
      Γ(U.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom q.2.toMul.val) (comp_appTop g₁.left g₂.left))).trans <|
      (by rw [mul_zpow]; ac_rfl : (sW h₂ * sW h₁) ^ q.1.down * f₁ _ = sW h₁ ^ q.1.down * (sW h₂ ^
      q.1.down * f₁ _)).trans <| cA (sW h₁ ^ q.1.down * ·) <| (cA (· * f₁ _) ((cA (· ^ q.1.down)
      hsc.symm).trans (map_zpow f₁ ..).symm)).trans (map_mul f₁ ..).symm⟩
private def cS {X : Scheme.{u}} {N : ℕ} {ρX : DT R N →* Aut X} (p : X ⟶ Spec (.of R)) (hp : ∀ t, (ρX
  t).asIso.hom ≫ p = p) (i : Fin N) : ShortComplex (Sheaf (ET (DT R N) X ρX) Ab.{u}) := gE ρX (cP R
  p hp i) ⟨fun _ ↦ ofHom ⟨⟨fun c ↦ (⟨0⟩, c), rfl⟩, fun _ _ ↦ rfl⟩, fun {_ _} ψ ↦ aE fun c ↦ Prod.ext
  rfl <| cA ofMul (by change _ = _ ^ (0 : ℤ) * _; rw [zpow_zero, one_mul]; rfl)⟩
  ⟨fun _ ↦ ofHom ⟨⟨Prod.fst, rfl⟩, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ aE fun _ ↦ rfl⟩ (by ext _ _; rfl)
private lemma cSe {X : Scheme.{u}} {N : ℕ} {ρX : DT R N →* Aut X} (p : X ⟶ Spec (.of R)) (hp : ∀ t,
  (ρX t).asIso.hom ≫ p = p) (i : Fin N) : (cS R p hp i).ShortExact := gEs ρX (cP R p hp i) _ _
  (by ext _ _; rfl) (fun _ _ _ h ↦ cA Prod.snd h) (fun _ q hq ↦ ⟨q.2, Prod.ext hq.symm rfl⟩) ⟨fun
  {U} d ↦ GrothendieckTopology.superset_covering _ (fun _ _ _ ↦ ⟨(d, 0), rfl⟩)
  (GrothendieckTopology.top_mem _ U)⟩
private abbrev chP (N : ℕ) (i : Fin N) := cP R (ρX := 1) (𝟙 _) (fun _ ↦ by simp) i
private abbrev chC (N : ℕ) (i : Fin N) := cS R (ρX := 1) (𝟙 _) (fun _ ↦ by simp) i
/-- Explicit character-twisted presheaf `U ↦ ℤ × Γ(U, ⊤)ˣ` for `χ_i(t) = t_i` on `Spec R`. -/
@[expose] def charExtPresheaf (N : ℕ) (i : Fin N) : (EquivEtaleSite (DiagTorus R N) (Spec (.of R))
    1)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ⟨fun U ↦ AddCommGrpCat.of (ULift.{u} ℤ × Additive Γ(U.unop.toEtale.left, ⊤)ˣ),
   fun {_ W} ψ ↦ AddCommGrpCat.ofHom ⟨⟨fun q ↦ (q.1, Additive.ofMul
     (Units.map (((ΓSpecIso (.of R)).inv ≫ (W.unop.toEtale.hom ≫ 𝟙 _).appTop : _ ⟶
       Γ(W.unop.toEtale.left, ⊤)).hom.toMonoidHom) (ψ.unop.groupElem i) ^ q.1.down * Units.map
       ψ.unop.left.appTop.hom.toMonoidHom q.2.toMul)),
     by exact ((chP R N i).map ψ).hom.map_zero'⟩, by exact ((chP R N i).map ψ).hom.map_add'⟩,
   by exact (chP R N i).map_id, by exact (chP R N i).map_comp⟩
/-- Restriction along `ψ : W ⟶ U` twists degree-`d` sections by `χ_i(ψ.groupElem)^d`. -/
theorem charExtPresheaf_map_apply (N : ℕ) (i : Fin N) {U W : (EquivEtaleSite (DiagTorus R N) (Spec
    (.of R)) 1)ᵒᵖ} (ψ : U ⟶ W) (q : ULift.{u} ℤ × Additive Γ(U.unop.toEtale.left, ⊤)ˣ) :
    ((charExtPresheaf R N i).map ψ).hom q = (q.1, Additive.ofMul (Units.map (((ΓSpecIso (.of
      R)).inv ≫ W.unop.toEtale.hom.appTop : _ ⟶ Γ(W.unop.toEtale.left, ⊤)).hom.toMonoidHom)
      (ψ.unop.groupElem i) ^ q.1.down * Units.map ψ.unop.left.appTop.hom.toMonoidHom q.2.toMul)) :=
  by change (_, Additive.ofMul (_ ^ _ * _)) = _; rw [comp_id]
/-- Canonical inclusion `𝔾_m ⟶ ℰ_{χ_i}` in the character extension. -/
def charExtIncl (N : ℕ) (i : Fin N) : gmEquivEtaleSheaf (DiagTorus R N) (Spec (.of R)) 1 ⟶
  (presheafToSheaf _ _).obj (charExtPresheaf R N i) := (chC R N i).f
/-- Canonical degree projection `ℰ_{χ_i} ⟶ ℤ` in the character extension. -/
def charExtProj (N : ℕ) (i : Fin N) : (presheafToSheaf (equivEtaleTopology (DiagTorus R N) (Spec
  (.of R)) 1) AddCommGrpCat.{u}).obj (charExtPresheaf R N i) ⟶ (constantSheaf _ _).obj
  (AddCommGrpCat.of (ULift ℤ)) := (chC R N i).g
/-- Short exact sequence `0 → 𝔾_m → ℰ_{χ_i} → ℤ → 0` for the `i`-th diagonal character `χ_i`. -/
@[expose] def charShortComplex (N : ℕ) (i : Fin N) : ShortComplex (Sheaf (equivEtaleTopology
  (DiagTorus R N) (Spec (.of R)) 1) AddCommGrpCat.{u}) := ShortComplex.mk (charExtIncl R N i)
  (charExtProj R N i) (by exact (chC R N i).zero)
/-- First term of `charShortComplex R N i` is `𝔾_m`. -/
@[simp] theorem charShortComplex_X₁ (N : ℕ) (i : Fin N) : (charShortComplex R N i).X₁ =
  gmEquivEtaleSheaf (DiagTorus R N) (Spec (.of R)) 1 := rfl
/-- Middle term of `charShortComplex R N i` is the sheafification of `charExtPresheaf R N i`. -/
@[simp] theorem charShortComplex_X₂ (N : ℕ) (i : Fin N) : (charShortComplex R N i).X₂ =
  (presheafToSheaf _ _).obj (charExtPresheaf R N i) := rfl
/-- Third term of `charShortComplex R N i` is the constant sheaf `ℤ`. -/
@[simp] theorem charShortComplex_X₃ (N : ℕ) (i : Fin N) : (charShortComplex R N i).X₃ =
  (constantSheaf _ _).obj (AddCommGrpCat.of (ULift ℤ)) := rfl
/-- `charShortComplex R N i` is short exact. -/
theorem shortExact_charShortComplex (N : ℕ) (i : Fin N) : (charShortComplex R N i).ShortExact :=
  cSe R (ρX := 1) (𝟙 _) (fun _ ↦ by simp) i
/-- Equivariant `H^1` class `[χ_i] ∈ H^1_et(T_N(R), Spec R; 𝔾_m)` of the `i`-th character. -/
@[expose] def equivCharClass (N : ℕ) (i : Fin N) : Sheaf.H (gmEquivEtaleSheaf (DiagTorus R N) (Spec
  (.of R)) 1) 1 := Sheaf.H.δ (shortExact_charShortComplex R N i) 0 1 rfl (equivConstOne _ _ 1)
/-- Characterization of `equivCharClass R N i` as the coboundary of `1 ∈ H^0(ℤ)` for `χ_i`. -/
theorem equivCharClass_eq_delta (N : ℕ) (i : Fin N) : equivCharClass R N i = Sheaf.H.δ
  (shortExact_charShortComplex R N i) 0 1 rfl (equivConstOne _ _ 1) := rfl
/-- Equivariant Kummer first Chern class `c_1^{eq}(χ_i) ∈ H^2_et(T_N(R), Spec R; μ_n)`. -/
@[expose] def equivFirstChernChar (N : ℕ) (i : Fin N) (n : ℕ) (hn : IsUnit (n : Γ(Spec (.of R), ⊤)))
  : Sheaf.H (muEquivEtaleSheaf (DiagTorus R N) (Spec (.of R)) 1 n) 2 := equivKummerDelta 1 n hn 1
  (equivCharClass R N i)
private def cE (N : ℕ) (i : Fin N) : MvPolynomial (Fin N) R →+* Γ(Spec (.of R), ⊤) := eval₂Hom
  (ΓSpecIso (.of R)).inv.hom fun j ↦ if j = i then 1 else 0
private lemma cEI (N : ℕ) (i : Fin N) : (irrelevant (hSm R N)).toIdeal.map (cE R N i) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem (𝒜 := hSm R N) one_pos
  (mX R N i))) (by simp [cE])
/-- The `i`-th torus-fixed coordinate section `e_i : Spec R ⟶ ℙ^{N-1}_R`. -/
def coordSection (N : ℕ) (i : Fin N) : Spec (.of R) ⟶ mvProjSpace R N := Proj.fromOfGlobalSections
  (hSm R N) (cE R N i) (cEI R N i)
/-- Every coordinate section `e_i` is `T_N(R)`-equivariant (trivial action on `Spec R`). -/
theorem coordSection_equivariant (N : ℕ) (i : Fin N) (t : DiagTorus R N) : ((1 : DiagTorus R N →*
  Aut (Spec (.of R))) t).asIso.hom ≫ coordSection R N i = coordSection R N i ≫ ((glMvProjAction R
  N).comp (diagTorusToGL R N) t).asIso.hom := by
  rw [MonoidHom.one_apply, Aut.one_asIso, Iso.refl_hom, id_comp, MonoidHom.comp_apply,
    glMvProjAction_hom_eq, coordSection, Proj.fromOfGlobalSections_map]
  refine (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling _ (cE R N i) ((cE R N
    i).comp (glMvPolyGradedHom R N (dT R N t)⁻¹).toRingHom) (uM (ΓSpecIso (.of R)).inv (t i)⁻¹) (fun
    d p hp ↦ ?_) (cEI R N i)).symm
  rw [show (cE R N i).comp (glMvPolyGradedHom R N (dT R N t)⁻¹).toRingHom = eval₂Hom (ΓSpecIso (.of
    R)).inv.hom ((ΓSpecIso (.of R)).inv.hom ((t i)⁻¹ : Rˣ).val • fun j ↦ if j = i then 1 else 0)
    from ringHom_ext (fun r ↦ by
      change cE R N i (GLg R N (dT R N t)⁻¹ (algebraMap R _ r)) = _
      rw [AlgEquiv.commutes]; simp [cE, algebraMap_eq]) fun j ↦ by
      change cE R N i (GLg R N (dT R N t)⁻¹ (MvPolynomial.X j)) = _
      rw [glMvPolyAlgEquiv_X, map_sum, Finset.sum_eq_single i (fun _ _ h ↦ by simp [cE, h])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      by_cases hji : j = i <;> simp [cE, diagTorusToGL, hji, Ne.symm]]
  rw [mem_homogeneousSubmodule] at hp; simpa [cE, map_pow] using hp.eval₂_smul (ΓSpecIso (.of
    R)).inv.hom ((t i)⁻¹ : Rˣ).val fun j ↦ if j = i then 1 else 0
/-- The coordinate section `e_i` is a section of `mvProjToSpec R N`. -/
theorem coordSection_mvProjToSpec (N : ℕ) (i : Fin N) : coordSection R N i ≫ mvProjToSpec R N = 𝟙
  (Spec (.of R)) := by
  let ev : MvPolynomial (Fin N) R →+* R := eval₂Hom (RingHom.id R) fun j ↦ if j = i then 1 else 0
  have hev : (ΓSpecIso (.of R)).inv.hom.comp ev = cE R N i := ringHom_ext (fun _ ↦ by simp [ev, cE])
    fun j ↦ by simp only [RingHom.comp_apply, ev, cE, eval₂Hom_X']; split_ifs <;> simp
  have hirr : (irrelevant (hSm R N)).toIdeal.map ev = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem (𝒜 := hSm R N) one_pos (mX R N i))) (by
      simp [ev]); have hu : IsUnit (ev (MvPolynomial.X i)) := by simp [ev]
  rw [coordSection, show Proj.fromOfGlobalSections (hSm R N) (cE R N i) (cEI R N i) =
    Proj.fromOfGlobalSections (hSm R N) ((ΓSpecIso (.of R)).inv.hom.comp ev) (by
      rw [← Ideal.map_map, hirr, Ideal.map_top]) from by simp only [← hev],
    Proj.fromOfGlobalSections_Spec_eq_awayLift ev hirr one_pos (mX R N i) hu, assoc, mvProjToSpec,
    Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← Spec.map_id]
  congr 1; apply CommRingCat.hom_ext; ext r; exact (HomogeneousLocalization.Away.lift_algebraMap (𝒜
    := hSm R N) ev hu ⟨MvPolynomial.C r, (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _
    r)⟩).trans (by simp [ev])
/-- `coordSection R N i` equals `Proj.fromOfGlobalSections` for `X_j ↦ δ_{j,i}` over `Spec R`. -/
theorem coordSection_eq_fromOfGlobalSections (N : ℕ) (i : Fin N) (f : MvPolynomial (Fin N) R →+*
  Γ(Spec (.of R), ⊤)) (hfC : ∀ r : R, f (MvPolynomial.C r) = (ΓSpecIso (.of R)).inv.hom r) (hfX :
  ∀ j : Fin N, f (MvPolynomial.X j) = if j = i then 1 else 0) (hI : (HomogeneousIdeal.irrelevant
  (homogeneousSubmodule (Fin N) R)).toIdeal.map f = ⊤) : coordSection R N i =
  Proj.fromOfGlobalSections (homogeneousSubmodule (Fin N) R) f hI := by
  have heq : cE R N i = f := ringHom_ext (fun r ↦ (eval₂Hom_C _ _ r).trans (hfC r).symm) fun j ↦
    (eval₂Hom_X' _ _ j).trans (hfX j).symm; subst heq; rfl
/-- The `i`-th coordinate section lands inside `D_+(X_i)` and misses `D_+(X_j)` for `j ≠ i`. -/
@[simp] theorem coordSection_preimage_mvProjBasicOpen (N : ℕ) (i j : Fin N) : coordSection R N i
  ⁻¹ᵁ mvProjBasicOpen R N j = if j = i then ⊤ else ⊥ := by
  rw [coordSection, mvProjBasicOpen, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (mX
    R N j), cE, eval₂Hom_X']; split_ifs <;> simp
private def cAl {X : Scheme.{u}} {N : ℕ} {ρX : DT R N →* Aut X} (i : Fin N) (g : X ⟶ PS R N) (hg : ∀
  t, (ρX t).asIso.hom ≫ g = g ≫ (ρDT R N t).asIso.hom) (p : X ⟶ Spec (.of R)) (hp : ∀ t, (ρX
  t).asIso.hom ≫ p = p) (hgp : g ≫ mvProjToSpec R N = p) (hpre : g ⁻¹ᵁ bO R N (cL R N i) = ⊤) : lP R
  (ρ := ρDT R N) (fun _ ↦ rfl) (fLF R N (dT R N)) ⟶ (EBC g hg).op ⋙ cP R p hp i :=
  let u := EBC g hg; let ℓi := cL R N i
  have hle (V : (ES (DT R N) (PS R N) (ρDT R N))ᵒᵖ) : (⊤ : (u.obj V.unop).toEtale.left.Opens) ≤ (fst
    V.unop.toEtale.hom g) ⁻¹ᵁ lO R N V.unop.toEtale ℓi := fun x _ ↦
    (cA (·.base x ∈ bO R N ℓi) (condition (f := V.unop.toEtale.hom) (g := g))).mpr (hpre.ge trivial)
  ⟨fun V ↦ ofHom ⟨⟨fun a ↦ (a.1.1, ofMul (aU (fst V.unop.toEtale.hom g) (hle V) (a.1.2 ℓi).toMul)),
    Prod.ext rfl (cA ofMul (map_one _))⟩, fun _ _ ↦ Prod.ext rfl (cA ofMul (map_mul ..))⟩, fun {V W}
    ψ ↦ aE fun a ↦ Prod.ext rfl <| cA ofMul <|
    let t := ψ.unop.groupElem; let ℓt := gL R N (dT R N t) ℓi; let LV := lO R N V.unop.toEtale
    let V₀ := V.unop.toEtale; let W₀ := W.unop.toEtale; let uW := (u.obj W.unop).toEtale
    let pW : uW.left ⟶ W₀.left := fst W₀.hom g; let qW := pW ≫ ψ.unop.left; let pV := fst V₀.hom g
    have hqW : qW ≫ V₀.hom = uW.hom ≫ g ≫ (ρDT R N t).asIso.hom := (assoc ..).trans <| (cA (pW ≫ ·)
      ψ.unop.w.symm).trans <| (assoc ..).symm.trans <| (cA (· ≫ _) (condition (f := W₀.hom) (g :=
      g))).trans (assoc ..)
    have hO : (⊤ : uW.left.Opens) ≤ qW ⁻¹ᵁ (LV ℓi ⊓ LV ℓt) := fun x _ ↦
      have h1 : (qW ≫ V₀.hom).base x ∈ bO R N ℓi := by rw [hqW, ← hg t]; exact hpre.ge trivial
      ⟨h1, show ℓt.1 ∉ _ by
        rw [dGL]; exact fun hm ↦ (((qW ≫ V₀.hom).base x).isPrime.mul_mem_iff_mem_or_mem.mp hm).elim
          (fun hc ↦ ((qW ≫ V₀.hom).base x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ((t
          i).isUnit.map MvPolynomial.C))) h1⟩
    have htr : aU qW hO (lT R N V₀ ℓi ℓt) = sU R p uW (t i) := uE <|
      have hdiag : lR R N ℓi ℓt (bO R N ℓi ⊓ bO R N ℓt) iL = (mvProjToSpec R N).appLE ⊤ _ le_top
          ((ΓSpecIso (.of R)).inv (t i : R)) := sE <| funext fun x ↦ val_injective _ <|
        have := x.1.isPrime; (lRv R N ℓi ℓt _ iL x).trans <| Eq.trans (by
            rw [dGL, algebraMap_eq]; change Localization.mk (MvPolynomial.C (t i : R) *
              MvPolynomial.X i) ⟨MvPolynomial.X i, _⟩ = _; exact Localization.mk_eq_mk_iff.mpr
              (Localization.r_of_eq (by simp; ring)))
          (Proj.val_toSpecCoeff_appTop_apply (hSm R N) (t i : R) ⟨x.1, trivial⟩).symm
      have heq : (qW ≫ V₀.hom) ≫ mvProjToSpec R N = uW.hom ≫ p := (cA (· ≫ mvProjToSpec R N)
        hqW).trans <| (assoc ..).trans <| (cA (uW.hom ≫ ·) <| (assoc ..).trans <| (cA (g ≫ ·)
        (glMvProjAction_hom_mvProjToSpec R N _)).trans hgp)
      (aLC qW _ (U := bO R N ℓi ⊓ bO R N ℓt) (V := LV ℓi ⊓ LV ℓt) le_rfl hO _).trans <| (cA ((qW ≫
        V₀.hom).appLE _ ⊤ _).hom hdiag).trans <| (aLC _ (mvProjToSpec R N) (U := ⊤) le_top _
        _).trans <| (aLT _ le_top _).trans <| cA (fun θ : uW.left ⟶ _ ↦ ((ΓSpecIso (.of R)).inv ≫
        θ.appTop).hom (t i : R)) heq
    have ha : aU qW (hO.trans (preimage_mono qW iR)) (a.1.2 ℓt).toMul = sU R p uW (t i) ^ a.1.1.down
      * aU qW (hO.trans (preimage_mono qW iL)) (a.1.2 ℓi).toMul := (aUq qW iR _ hO _).symm.trans <|
      (cA (aU qW hO) (a.2 ℓi ℓt)).trans <| (map_mul (aU qW hO) ..).trans <| congrArg₂ (· * ·)
      ((map_zpow (aU qW hO) ..).trans (cA (· ^ _) htr)) (aUq qW iL _ hO _)
    have hO₁ : (⊤ : uW.left.Opens) ≤ pW ⁻¹ᵁ (ψ.unop.left ⁻¹ᵁ LV ℓi) := fun _ _ ↦ (hO trivial).1
    (cA (aU pW (hle W)) (toMul_ofMul _)).trans <| (aUc pW ψ.unop.left LV (fun ℓ ↦ (a.1.2 ℓ).toMul)
      rfl _ (hle W) _).symm.trans <| ha.trans <| cA (sU R p uW (t i) ^ a.1.1.down * ·) <| (aUc pW
      ψ.unop.left LV (fun ℓ ↦ (a.1.2 ℓ).toMul) rfl le_rfl hO₁ _).trans <| (aUk (lift_fst .. : (u.map
      ψ.unop).left ≫ pV = pW ≫ ψ.unop.left).symm le_rfl hO₁ (hle V) le_top _).trans <| uE (aLT
      (u.map ψ.unop).left le_top _)⟩
private lemma gPo {X : Scheme.{u}} {N : ℕ} {ρX : DT R N →* Aut X} (i : Fin N) (g : X ⟶ PS R N) (hg :
  ∀ t, (ρX t).asIso.hom ≫ g = g ≫ (ρDT R N t).asIso.hom) (p : X ⟶ Spec (.of R)) (hp : ∀ t, (ρX
  t).asIso.hom ≫ p = p) (hgp : g ≫ mvProjToSpec R N = p) (hpre : g ⁻¹ᵁ bO R N (cL R N i) = ⊤) :
  equivGmPullback g hg 1 (equivGmRestrict (GA R N) (dT R N) 1 (equivO1Class R N)) = Sheaf.H.δ (cSe R
  p hp i) 0 1 rfl (equivConstOne _ _ _) := (cA (equivGmPullback g hg 1) (gRO R N (dT R N) _ (fLF R N
  (dT R N)) (cL R N) (fun _ ↦ rfl))).trans <| gPδ g hg (lSe R (ρ := ρDT R N) (fun _ ↦ rfl) (fLF R N
  (dT R N)) (cL R N) (fun _ ↦ rfl)) (cSe R p hp i) (cAl R i g hg p hp hgp hpre) (NatTrans.ext <|
  funext fun V ↦ aE fun c ↦ Prod.ext rfl <| cA ofMul <|
    let p₁ : ((EBC g hg).obj V.unop).toEtale.left ⟶ V.unop.toEtale.left := fst V.unop.toEtale.hom g
    (aUq p₁ le_top le_top _ c.toMul).trans <| uE (aLT p₁ le_top _)) (by ext _ _; rfl)
/-- **Pullback of `[𝒪(1)]|_{T_N}` into `D_+(X_i)` equals pullback of `[χ_i]`**. -/
theorem equivGmPullback_of_preimage_basicOpen_eq_top {X : Scheme.{u}} {N : ℕ} {ρX : DiagTorus R N →*
  Aut X} (i : Fin N) (g : X ⟶ mvProjSpace R N) (hg : ∀ t, (ρX t).asIso.hom ≫ g = g ≫
  ((glMvProjAction R N).comp (diagTorusToGL R N) t).asIso.hom) (hp' : ∀ t, (ρX t).asIso.hom ≫ (g ≫
  mvProjToSpec R N) = (g ≫ mvProjToSpec R N) ≫ ((1 : DiagTorus R N →* Aut (Spec (.of R)))
  t).asIso.hom) (hpre : g ⁻¹ᵁ mvProjBasicOpen R N i = ⊤) : equivGmPullback g hg 1 (equivGmRestrict
  (glMvProjAction R N) (diagTorusToGL R N) 1 (equivO1Class R N)) = equivGmPullback (g ≫ mvProjToSpec
  R N) hp' 1 (equivCharClass R N i) :=
  let p := g ≫ mvProjToSpec R N; have hp t : (ρX t).asIso.hom ≫ p = p := (assoc ..).symm.trans <|
    (cA (· ≫ _) (hg t)).trans <| (assoc ..).trans <| cA (g ≫ ·) (glMvProjAction_hom_mvProjToSpec R N
    _); (gPo R i g hg p hp rfl hpre).trans <| (gPδ p hp' (cSe R (𝟙 _) (fun _ ↦ by simp) i) (cSe R p
    hp i) ⟨fun V ↦ ofHom ⟨⟨fun q ↦ (q.1, ofMul (uM (fst V.unop.toEtale.hom p).appTop q.2.toMul)),
    Prod.ext rfl (cA ofMul (map_one _))⟩, fun _ _ ↦ Prod.ext rfl (cA ofMul (map_mul ..))⟩, fun {V W}
    ψ ↦ aE fun q ↦ Prod.ext rfl <| cA ofMul <|
      let pW : ((EBC p hp').obj W.unop).toEtale.left ⟶ W.unop.toEtale.left := fst W.unop.toEtale.hom
        p; let ti := ψ.unop.groupElem i
      have hsp : uM pW.appTop (sU R (𝟙 _) W.unop.toEtale ti) = sU R p ((EBC p hp').obj
        W.unop).toEtale ti := uE <| cA (fun φ : CommRingCat.of R ⟶ _ ↦ φ.hom ti.val) <| cA
        ((ΓSpecIso (.of R)).inv ≫ ·) <| (cA (· ≫ pW.appTop) (cA Scheme.Hom.appTop (comp_id
        W.unop.toEtale.hom))).trans <| (comp_appTop pW W.unop.toEtale.hom).symm.trans (cA
        Scheme.Hom.appTop condition)
      (map_mul (uM pW.appTop) ..).trans <| congrArg₂ (· * ·) ((map_zpow ..).trans (cA (· ^ _) hsp))
        (uE <| cA (fun φ : Γ(V.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom q.2.toMul.val) (pFt p hp'
        ψ).symm)⟩ (by ext _ _; rfl) (by ext _ _; rfl)).symm
/-- **Pullback of `ξ|_{T_N}` into `D_+(X_i)` equals pullback of `c_1^{eq}(χ_i)`**. -/
theorem equivMuPullback_of_preimage_basicOpen_eq_top {X : Scheme.{u}} {N : ℕ} {ρX : DiagTorus R N →*
  Aut X} (i : Fin N) (g : X ⟶ mvProjSpace R N) (hg : ∀ t, (ρX t).asIso.hom ≫ g = g ≫
  ((glMvProjAction R N).comp (diagTorusToGL R N) t).asIso.hom) (hp' : ∀ t, (ρX t).asIso.hom ≫ (g ≫
  mvProjToSpec R N) = (g ≫ mvProjToSpec R N) ≫ ((1 : DiagTorus R N →* Aut (Spec (.of R)))
  t).asIso.hom) (hpre : g ⁻¹ᵁ mvProjBasicOpen R N i = ⊤) (n : ℕ) (hnP : IsUnit (n : Γ(mvProjSpace R
  N, ⊤))) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) : equivMuPullback g
  hg n 2 (equivMuRestrict (glMvProjAction R N) (diagTorusToGL R N) n 2 (equivFirstChern R N n hnP))
  = equivMuPullback (g ≫ mvProjToSpec R N) hp' n 2 (equivFirstChernChar R N i n hnS) := by
  rw [equivFirstChern, equivFirstChernChar, equivMuRestrict_equivKummerDelta,
    equivMuPullback_equivKummerDelta g hg n hnP hnX, equivMuPullback_equivKummerDelta _ hp' n hnS
    hnX, equivGmPullback_of_preimage_basicOpen_eq_top R i g hg hp' hpre]
/-- **Torus Coordinate Pullback of `[𝒪(1)]`**: `e_i^*([𝒪(1)]|_{T_N}) = [χ_i]`. -/
theorem equivGmPullback_coordSection_equivO1Class (N : ℕ) (i : Fin N) : equivGmPullback
    (coordSection R N i) (coordSection_equivariant R N i) 1 (equivGmRestrict (glMvProjAction R N)
    (diagTorusToGL R N) 1 (equivO1Class R N)) = equivCharClass R N i :=
  gPo R i (coordSection R N i) (coordSection_equivariant R N i) (𝟙 _) (fun _ ↦ by simp)
    (coordSection_mvProjToSpec R N i) ((coordSection_preimage_mvProjBasicOpen R N i i).trans
    (by simp))
/-- **Torus Normalization of `ξ = c_1^{eq}(𝒪(1))`**: `e_i^*(ξ|_{T_N}) = c_1^{eq}(χ_i)`. -/
theorem equivMuPullback_coordSection_equivFirstChern (N : ℕ) (i : Fin N) (n : ℕ) (hnP : IsUnit (n :
  Γ(mvProjSpace R N, ⊤))) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) : equivMuPullback (coordSection R
  N i) (coordSection_equivariant R N i) n 2 (equivMuRestrict (glMvProjAction R N) (diagTorusToGL R
  N) n 2 (equivFirstChern R N n hnP)) = equivFirstChernChar R N i n hnS := by
  rw [equivFirstChern, equivMuRestrict_equivKummerDelta, equivMuPullback_equivKummerDelta,
    equivGmPullback_coordSection_equivO1Class]; rfl
/-! #### 4(b). Block-Diagonal `GL_{N₁} × GL_{N₂}` and Linear Subspace `ℙ^{N₁-1} ⟶ ℙ^{N₁+N₂-1}` -/
/-- Block-diagonal embedding `GL (Fin N₁) R × GL (Fin N₂) R →* GL (Fin (N₁ + N₂)) R`. -/
@[expose] def blockDiagGL (N₁ N₂ : ℕ) : GL (Fin N₁) R × GL (Fin N₂) R →* GL (Fin (N₁ + N₂)) R :=
  (Units.map (Matrix.reindexAlgEquiv R R finSumFinEquiv).toRingHom.toMonoidHom).comp ⟨⟨fun p ↦
    ⟨Matrix.fromBlocks p.1.1 0 0 p.2.1, Matrix.fromBlocks p.1⁻¹.1 0 0 p.2⁻¹.1, by
      rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one], by
      rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]⟩,
    Units.ext (by simp [← Matrix.fromBlocks_one])⟩, fun _ _ ↦ Units.ext (by
      rw [Units.val_mul, Matrix.fromBlocks_multiply]; simp)⟩
private def pLG (N₁ N₂ : ℕ) : hSm R (N₁ + N₂) →+*ᵍ hSm R N₁ := ⟨(aeval fun j : Fin (N₁ + N₂) ↦
  (finSumFinEquiv.symm j).elim MvPolynomial.X fun _ ↦ (0 : MvPolynomial (Fin N₁) R)).toRingHom, fun
  {_ _} hp ↦ (mem_homogeneousSubmodule _ _).mpr <| by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, one_mul] using IsHomogeneous.aeval
      ((mem_homogeneousSubmodule _ _).mp hp) _ (n := 1) fun j ↦ by
        cases finSumFinEquiv.symm j with
        | inl k => exact isHomogeneous_X R k | inr _ => exact isHomogeneous_zero _ R 1⟩
private lemma pLI (N₁ N₂ : ℕ) : irrelevant (hSm R N₁) ≤ (irrelevant (hSm R (N₁ + N₂))).map (pLG R
  N₁ N₂) := irX R fun j ↦ (show pLG R N₁ N₂ (MvPolynomial.X (Fin.castAdd N₂ j)) = MvPolynomial.X j
  from (aeval_X _ _).trans (by simp [finSumFinEquiv_symm_apply_castAdd])) ▸ Ideal.mem_map_of_mem _
  (mem_irrelevant_of_mem (𝒜 := hSm R _) one_pos (mX R _ _))
/-- Linear subspace closed immersion `ℙ^{N₁-1}_R ⟶ ℙ^{N₁+N₂-1}_R` on the first `N₁` coordinates. -/
def linearSubspaceLeft (N₁ N₂ : ℕ) : mvProjSpace R N₁ ⟶ mvProjSpace R (N₁ + N₂) := Proj.map (pLG R
  N₁ N₂) (pLI R N₁ N₂)
/-- `linearSubspaceLeft R N₁ N₂` is `Proj.map` of coordinate projection onto the first `N₁` vars. -/
theorem linearSubspaceLeft_eq_map (N₁ N₂ : ℕ) (f : homogeneousSubmodule (Fin (N₁ + N₂)) R →+*ᵍ
  homogeneousSubmodule (Fin N₁) R) (hfC : ∀ r : R, f (MvPolynomial.C r) = MvPolynomial.C r) (hfX :
  ∀ j : Fin (N₁ + N₂), f (MvPolynomial.X j) = (finSumFinEquiv.symm j).elim MvPolynomial.X fun _ ↦ 0)
  (hI : HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin N₁) R) ≤ (HomogeneousIdeal.irrelevant
  (homogeneousSubmodule (Fin (N₁ + N₂)) R)).map f) : linearSubspaceLeft R N₁ N₂ = Proj.map f hI :=
  Proj.map_congr (GradedRingHom.ext fun q ↦ RingHom.congr_fun (ringHom_ext (fun r ↦ (aeval_C _
    r).trans (hfC r).symm) fun j ↦ (aeval_X _ j).trans (hfX j).symm) q) _ _
/-- Preimage of `D_+(X_j)` under `linearSubspaceLeft`: `D_+(X_k)` for `j = castAdd k`, else `⊥`. -/
theorem linearSubspaceLeft_preimage_mvProjBasicOpen (N₁ N₂ : ℕ) (j : Fin (N₁ + N₂)) :
  linearSubspaceLeft R N₁ N₂ ⁻¹ᵁ mvProjBasicOpen R (N₁ + N₂) j = (finSumFinEquiv.symm j).elim
  (mvProjBasicOpen R N₁) fun _ ↦ ⊥ :=
  (Proj.map_preimage_basicOpen ..).trans <| (cA (Proj.basicOpen _) (aeval_X _ j)).trans <| by
    cases finSumFinEquiv.symm j with | inl _ => rfl | inr _ => exact Proj.basicOpen_zero _
/-- `linearSubspaceLeft R N₁ N₂` is a closed immersion of schemes. -/
theorem isClosedImmersion_linearSubspaceLeft (N₁ N₂ : ℕ) : IsClosedImmersion (linearSubspaceLeft R
  N₁ N₂) := Proj.isClosedImmersion_map (pLG R N₁ N₂) (pLI R N₁ N₂) fun q ↦ ⟨rename (Fin.castAdd N₂)
  q, (aeval_rename ..).trans <| (cA (aeval · q) (funext fun _ ↦ by
    simp [finSumFinEquiv_symm_apply_castAdd])).trans (aeval_X_left_apply q)⟩
/-- `linearSubspaceLeft` is `(GL_{N₁} × GL_{N₂})`-equivariant. -/
theorem linearSubspaceLeft_equivariant (N₁ N₂ : ℕ) (p : GL (Fin N₁) R × GL (Fin N₂) R) :
  ((glMvProjAction R N₁).comp (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) p).asIso.hom ≫
  linearSubspaceLeft R N₁ N₂ = linearSubspaceLeft R N₁ N₂ ≫ ((glMvProjAction R (N₁ + N₂)).comp
  (blockDiagGL R N₁ N₂) p).asIso.hom := by
  change (GA R N₁ p.1).asIso.hom ≫ linearSubspaceLeft R N₁ N₂ = linearSubspaceLeft R N₁ N₂ ≫ (GA R
    (N₁ + N₂) (blockDiagGL R N₁ N₂ p)).asIso.hom
  rw [glMvProjAction_hom_eq, glMvProjAction_hom_eq, linearSubspaceLeft, ← Proj.map_comp, ←
    Proj.map_comp]; refine Proj.map_congr (GradedRingHom.ext fun q ↦ ?_) _ _
  change ((GLg R N₁ p.1⁻¹).toAlgHom.comp (aeval _)) q = ((aeval _).comp (GLg R (N₁ + N₂)
    (blockDiagGL R N₁ N₂ p)⁻¹).toAlgHom) q
  exact cA (fun f : _ →ₐ[R] _ ↦ f q) (algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, aeval_X, glMvPolyAlgEquiv_X, map_sum,
      map_mul, aeval_C, algebraMap_eq]; cases hj : finSumFinEquiv.symm j with
    | inl _ => simp only [Sum.elim_inl, glMvPolyAlgEquiv_X]; rw [← finSumFinEquiv.sum_comp,
      Fintype.sum_sum_type]; simp [blockDiagGL, Matrix.reindex_apply, hj]
    | inr _ => simp only [Sum.elim_inr, map_zero]; exact (Finset.sum_eq_zero fun c _ ↦ by
        cases hc : finSumFinEquiv.symm c with
        | inl _ => simp [blockDiagGL, Matrix.reindex_apply, hc, hj] | inr _ => simp).symm)
/-- `linearSubspaceLeft` lies over `Spec R`. -/
theorem linearSubspaceLeft_mvProjToSpec (N₁ N₂ : ℕ) : linearSubspaceLeft R N₁ N₂ ≫ mvProjToSpec R
  (N₁ + N₂) = mvProjToSpec R N₁ := Proj.map_toSpecCoeff _ _ _ fun r ↦ sE (aeval_C _ r)
/-- **Block-Diagonal Linear Subspace Pullback of `[𝒪(1)]`**. -/
theorem equivGmPullback_linearSubspaceLeft_equivO1Class (N₁ N₂ : ℕ) : equivGmPullback
  (linearSubspaceLeft R N₁ N₂) (linearSubspaceLeft_equivariant R N₁ N₂) 1 (equivGmRestrict
  (glMvProjAction R (N₁ + N₂)) (blockDiagGL R N₁ N₂) 1 (equivO1Class R (N₁ + N₂))) = equivGmRestrict
  (glMvProjAction R N₁) (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) 1 (equivO1Class R N₁) := by
  let fstH := MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)
  rw [gRO R _ _ _ (fLF R _ _) (cL R _) (fun _ ↦ rfl), gRO R N₁ fstH _ (fLF R _ _) (cL R N₁)
    (fun _ ↦ rfl)]
  refine gPlf R (ρ₁ := (GA R N₁).comp fstH) (fun _ ↦ rfl) (ρ₂ := (GA R (N₁ + N₂)).comp (blockDiagGL
    R N₁ N₂)) (fun _ ↦ rfl) (pLG R N₁ N₂) (pLI R N₁ N₂) (linearSubspaceLeft_equivariant R N₁ N₂)
    (fLF R N₁ fstH) (cL R N₁) (fun _ ↦ rfl) (fun ℓ ↦ ⟨rename (Fin.castAdd N₂) ℓ.1,
    (mem_homogeneousSubmodule 1 _).mpr ((mem_homogeneousSubmodule 1 _).mp
    ℓ.2).rename_isHomogeneous⟩) (fun p ℓ ↦ sE <| cA (fun h : _ →ₐ[R] _ ↦ h ℓ.1) (show ((GLg R (N₁ +
    N₂) (blockDiagGL R N₁ N₂ p)).toAlgHom.comp (rename (Fin.castAdd N₂))) = ((rename (Fin.castAdd
    N₂)).comp (GLg R N₁ p.1).toAlgHom) from algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, rename_X, glMvPolyAlgEquiv_X, map_sum,
        map_mul, rename_C]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [blockDiagGL, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_apply_left])) fun ℓ ↦ (aeval_rename ..).trans <| (cA (aeval · ℓ.1) (funext
    fun _ ↦ by simp [finSumFinEquiv_symm_apply_castAdd])).trans (aeval_X_left_apply ℓ.1)
/-- **Block-Diagonal Linear Subspace Pullback of `ξ = c_1^{eq}(𝒪(1))`**. -/
theorem equivMuPullback_linearSubspaceLeft_equivFirstChern (N₁ N₂ n : ℕ) (hn12 : IsUnit (n :
  Γ(mvProjSpace R (N₁ + N₂), ⊤))) (hn1 : IsUnit (n : Γ(mvProjSpace R N₁, ⊤))) : equivMuPullback
  (linearSubspaceLeft R N₁ N₂) (linearSubspaceLeft_equivariant R N₁ N₂) n 2 (equivMuRestrict
  (glMvProjAction R (N₁ + N₂)) (blockDiagGL R N₁ N₂) n 2 (equivFirstChern R (N₁ + N₂) n hn12)) =
  equivMuRestrict (glMvProjAction R N₁) (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) n 2
  (equivFirstChern R N₁ n hn1) := by
  rw [equivFirstChern, equivFirstChern, equivMuRestrict_equivKummerDelta,
    equivMuRestrict_equivKummerDelta, equivMuPullback_equivKummerDelta,
    equivGmPullback_linearSubspaceLeft_equivO1Class]
/-! #### 4(c). Arbitrary Base Change `φ : R →+* R'` -/
section BaseChange
variable {R' : Type u} [CommRing R'] (φ : R →+* R') (N : ℕ)
/-- Induced group homomorphism `GL_N(R) →* GL_N(R')` along `φ : R →+* R'`. -/
@[expose] def glMapRingHom : GL (Fin N) R →* GL (Fin N) R' := Units.map (φ.mapMatrix : Matrix (Fin
  N) (Fin N) R →+* _).toMonoidHom
private def bG : hSm R N →+*ᵍ hSm R' N := ⟨MvPolynomial.map φ, fun hp ↦ (mem_homogeneousSubmodule _
  _).mpr <| ((mem_homogeneousSubmodule _ _).mp hp).map φ⟩
private lemma bGI : irrelevant (hSm R' N) ≤ (irrelevant (hSm R N)).map (bG R φ N) := irX R' fun j ↦
  (map_X φ j : bG R φ N (MvPolynomial.X j) = _) ▸ Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem (𝒜
  := hSm R N) one_pos (mX R N j))
/-- Base-change morphism `ℙ^{N-1}_{R'} ⟶ ℙ^{N-1}_R` induced by `φ : R →+* R'`. -/
def mvProjBaseChange : mvProjSpace R' N ⟶ mvProjSpace R N := Proj.map (bG R φ N) (bGI R φ N)
/-- `mvProjBaseChange R φ N` is `Proj.map` of any graded hom equal to `MvPolynomial.map φ`. -/
theorem mvProjBaseChange_eq_map (f : homogeneousSubmodule (Fin N) R →+*ᵍ homogeneousSubmodule (Fin
  N) R') (hf : f.toRingHom = MvPolynomial.map φ) (hI : HomogeneousIdeal.irrelevant
  (homogeneousSubmodule (Fin N) R') ≤ (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin N)
  R)).map f) : mvProjBaseChange R φ N = Proj.map f hI := Proj.map_congr (GradedRingHom.ext fun q ↦
  (RingHom.congr_fun hf q).symm) _ _
/-- Preimage of `D_+(X_j)` under `mvProjBaseChange φ N` is `D_+(X_j)` over `R'`. -/
@[simp] theorem mvProjBaseChange_preimage_mvProjBasicOpen (j : Fin N) : mvProjBaseChange R φ N ⁻¹ᵁ
  mvProjBasicOpen R N j = mvProjBasicOpen R' N j := (Proj.map_preimage_basicOpen ..).trans
  (cA (Proj.basicOpen _) (map_X φ j))
private lemma mGA (g : GL (Fin N) R) (q : MvPolynomial (Fin N) R) : GLg R' N (glMapRingHom R φ N g)
  (MvPolynomial.map φ q) = MvPolynomial.map φ (GLg R N g q) := RingHom.congr_fun (show (GLg R' N
  (glMapRingHom R φ N g)).toRingHom.comp (MvPolynomial.map φ) = (MvPolynomial.map φ).comp (GLg R N
  g).toRingHom from ringHom_ext (fun r ↦ by
    change GLg R' N _ (MvPolynomial.map φ _) = MvPolynomial.map φ (GLg R N g _)
    rw [map_C, ← algebraMap_eq, AlgEquiv.commutes, ← algebraMap_eq, AlgEquiv.commutes,
      algebraMap_eq, algebraMap_eq, map_C]) fun j ↦
      by simp [glMvPolyAlgEquiv_X, map_sum, glMapRingHom]) q
/-- `mvProjBaseChange φ N` is `GL_N(R)`-equivariant. -/
theorem mvProjBaseChange_equivariant (g : GL (Fin N) R) : ((glMvProjAction R' N).comp (glMapRingHom
  R φ N) g).asIso.hom ≫ mvProjBaseChange R φ N = mvProjBaseChange R φ N ≫ (glMvProjAction R N
  g).asIso.hom := by
  change (GA R' N (glMapRingHom R φ N g)).asIso.hom ≫ mvProjBaseChange R φ N = _
  rw [glMvProjAction_hom_eq, glMvProjAction_hom_eq, mvProjBaseChange, ← Proj.map_comp, ←
    Proj.map_comp]; exact Proj.map_congr (GradedRingHom.ext fun q ↦ by
    change GLg R' N (glMapRingHom R φ N g)⁻¹ (MvPolynomial.map φ q) = _
    rw [← map_inv]; exact mGA R φ N g⁻¹ q) _ _
/-- `mvProjBaseChange φ N` commutes with the projections to `Spec R'` and `Spec R`. -/
theorem mvProjBaseChange_mvProjToSpec : mvProjBaseChange R φ N ≫ mvProjToSpec R N = mvProjToSpec R'
  N ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [mvProjBaseChange, mvProjToSpec, mvProjToSpec, Proj.toSpecCoeff_def, Proj.toSpecCoeff_def,
    Proj.map_toSpecZero_assoc, assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact cA (_ ≫ Spec.map ·) (CommRingCat.hom_ext (RingHom.ext fun r ↦ sE (map_C φ r)))
/-- **Base-Change Pullback of `[𝒪(1)]`** along an arbitrary ring homomorphism `φ : R →+* R'`. -/
theorem equivGmPullback_mvProjBaseChange_equivO1Class : equivGmPullback (mvProjBaseChange R φ N)
  (mvProjBaseChange_equivariant R φ N) 1 (equivO1Class R N) = equivGmRestrict (glMvProjAction R' N)
  (glMapRingHom R φ N) 1 (equivO1Class R' N) :=
  let D' : LFD R' (GL (Fin N) R) N := ⟨LinF R N, fun ℓ ↦ ⟨MvPolynomial.map φ ℓ.1, (bG R φ N).2 ℓ.2⟩,
    gL R N⟩
  have hD' : ILF R' D' (glMapRingHom R φ N) := ⟨(fLF R N (MonoidHom.id _)).1, (fLF R N (MonoidHom.id
    _)).2.1, fun g ℓ ↦ sE (mGA R φ N g ℓ.1).symm⟩
  (gPlf R (ρ₁ := (GA R' N).comp (glMapRingHom R φ N)) (fun _ ↦ rfl) (ρ₂ := GA R N) (φ₂ :=
    MonoidHom.id _) (fun _ ↦ rfl) (bG R φ N) (bGI R φ N) (mvProjBaseChange_equivariant R φ N) hD'
    (cL R N) (fun k ↦ sE (map_X φ k)) id (fun _ _ ↦ rfl) (fun _ ↦ rfl)).trans (gRO R' N _ D' hD' (cL
    R N) (fun k ↦ sE (map_X φ k))).symm
/-- **Base-Change Pullback of `ξ = c_1^{eq}(𝒪(1))`** along `φ : R →+* R'`. -/
theorem equivMuPullback_mvProjBaseChange_equivFirstChern (n : ℕ) (hnR : IsUnit (n : Γ(mvProjSpace R
  N, ⊤))) (hnR' : IsUnit (n : Γ(mvProjSpace R' N, ⊤))) : equivMuPullback (mvProjBaseChange R φ N)
  (mvProjBaseChange_equivariant R φ N) n 2 (equivFirstChern R N n hnR) = equivMuRestrict
  (glMvProjAction R' N) (glMapRingHom R φ N) n 2 (equivFirstChern R' N n hnR') := by
  rw [equivFirstChern, equivFirstChern, equivMuPullback_equivKummerDelta,
    equivMuRestrict_equivKummerDelta, equivGmPullback_mvProjBaseChange_equivO1Class]
end BaseChange
/-! #### 4(d). Iterated Projective Product Towers -/
/-- Canonical `H`-action on a fiber product `pullback f g` of equivariant morphisms. -/
def pullbackEquivAction {H : Type u} [Group H] {X Y S : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut
  Y} {ρS : H →* Aut S} (f : X ⟶ S) (g : Y ⟶ S) (hf : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρS
  h).asIso.hom) (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρS h).asIso.hom) : H →* Aut (pullback f g) :=
  ⟨⟨fun h ↦ Aut.of ⟨pullback.map _ _ _ _ (ρX h).asIso.hom (ρY h).asIso.hom (ρS h).asIso.hom (hf
  h).symm (hg h).symm, pullback.map _ _ _ _ (ρX h).asIso.inv (ρY h).asIso.inv (ρS h).asIso.inv (by
  rw [Iso.comp_inv_eq, assoc, ← hf, Iso.inv_hom_id_assoc]) (by rw [Iso.comp_inv_eq, assoc, ← hg,
  Iso.inv_hom_id_assoc]), pullback.hom_ext (by simp) (by simp), pullback.hom_ext (by simp) (by
  simp)⟩, Aut.ext <| Iso.ext <| pullback.hom_ext (by simp) (by simp)⟩, fun _ _ ↦ Aut.ext <| Iso.ext
  <| pullback.hom_ext (by simp [map_mul, Aut.mul_asIso]) (by simp [map_mul, Aut.mul_asIso])⟩
/-- Iterated projective product tower `(X, X ⟶ Spec R)` over `Spec R` with dimensions `ds`. -/
@[expose] def iterProjPair : List ℕ → Σ X : Scheme.{u}, X ⟶ Spec (.of R)
  | [] => ⟨Spec (.of R), 𝟙 _⟩
  | m :: ms => ⟨pullback (iterProjPair ms).2 (mvProjToSpec R m), snd _ _ ≫ mvProjToSpec R m⟩
/-- Iterated projective product tower space over `Spec R`. -/
abbrev iterProjSpace (ds : List ℕ) : Scheme.{u} := (iterProjPair R ds).1
/-- Structural projection from `iterProjSpace R ds` to `Spec R`. -/
@[expose] def iterProjToBase (d : List ℕ) : iterProjSpace R d ⟶ Spec (.of R) := (iterProjPair R d).2
/-- Descending dimension list `[N, N-1, ..., 1]` for the iterated product `∏_{k=1}^N ℙ^{k-1}_R`. -/
@[expose] def splitFlagDims : ℕ → List ℕ | 0 => [] | N + 1 => (N + 1) :: splitFlagDims N
/-- Iterated projective product `∏_{k=1}^N ℙ^{k-1}_R = (⋯(Spec R ×_S ℙ^0_R)⋯) ×_S ℙ^{N-1}_R`. -/
abbrev splitFlagSpace (N : ℕ) : Scheme.{u} := iterProjSpace R (splitFlagDims N)
/-- Structural projection `∏_{k=1}^N ℙ^{k-1}_R ⟶ Spec R`. -/
@[expose] def splitFlagToBase (N : ℕ) : splitFlagSpace R N ⟶ Spec (.of R) := iterProjToBase R _
/-- Projection `∏_{j=1}^{k+1} ℙ^{j-1}_R ⟶ ℙ^k_R` onto the top projective factor. -/
@[expose] def splitFlagHeadProj (k : ℕ) : splitFlagSpace R (k + 1) ⟶ mvProjSpace R (k + 1) := snd
  (splitFlagToBase R k) (mvProjToSpec R (k + 1))
/-- Recursive tower step `∏_{j=1}^{k+1} ℙ^{j-1}_R ⟶ ∏_{j=1}^k ℙ^{j-1}_R`. -/
@[expose] def splitFlagStep (k : ℕ) : splitFlagSpace R (k + 1) ⟶ splitFlagSpace R k := fst
  (splitFlagToBase R k) (mvProjToSpec R (k + 1))
/-- Restriction homomorphism `T_N(R) →* GL_k(R)` on the first `k` diagonal entries. -/
@[expose] def diagTorusPrefixGL (N k : ℕ) (hk : k ≤ N) : DiagTorus R N →* GL (Fin k) R :=
  (diagTorusToGL R k).comp ⟨⟨fun t j ↦ t (Fin.castLE hk j), rfl⟩, fun _ _ ↦ rfl⟩
private def sfP (N : ℕ) : ∀ k (_ : k ≤ N), { ρ : DT R N →* Aut (splitFlagSpace R k) // ∀ t, (ρ
  t).asIso.hom ≫ splitFlagToBase R k = splitFlagToBase R k ≫ ((1 : DT R N →* Aut (Spec (.of R)))
  t).asIso.hom }
  | 0, _ => ⟨1, fun _ ↦ by simp [splitFlagToBase, iterProjToBase]⟩
  | k + 1, hk => ⟨pullbackEquivAction (splitFlagToBase R k) (mvProjToSpec R (k + 1)) (ρX := (sfP N k
    (Nat.le_of_succ_le hk)).1) (ρY := (GA R (k + 1)).comp (diagTorusPrefixGL R N (k + 1) hk)) (ρS :=
    1) (sfP N k (Nat.le_of_succ_le hk)).2 (fun _ ↦ by simp [glMvProjAction_hom_mvProjToSpec]), fun _
    ↦ (assoc ..).symm.trans <| (cA (· ≫ mvProjToSpec R (k + 1)) (lift_snd ..)).trans <| (assoc
    ..).trans <| (cA (snd _ _ ≫ ·) (glMvProjAction_hom_mvProjToSpec ..)).trans (comp_id _).symm⟩
/-- Canonical prefix `T_N(R)`-action on `splitFlagSpace R k` (`k ≤ N`). -/
def splitFlagAction (N k : ℕ) (hk : k ≤ N) : DiagTorus R N →* Aut (splitFlagSpace R k) :=
  (sfP R N k hk).1
/-- `splitFlagToBase R k` is `T_N(R)`-equivariant. -/
theorem splitFlagToBase_equivariant (N k : ℕ) (hk : k ≤ N) (t : DiagTorus R N) : (splitFlagAction R
  N k hk t).asIso.hom ≫ splitFlagToBase R k = splitFlagToBase R k ≫ ((1 : DiagTorus R N →* Aut (Spec
  (.of R))) t).asIso.hom := (sfP R N k hk).2 t
/-- `splitFlagHeadProj R k` is `T_N(R)`-equivariant for `k + 1 ≤ N`. -/
theorem splitFlagHeadProj_equivariant (N k : ℕ) (hk : k + 1 ≤ N) (t : DiagTorus R N) :
  (splitFlagAction R N (k + 1) hk t).asIso.hom ≫ splitFlagHeadProj R k = splitFlagHeadProj R k ≫
  ((glMvProjAction R (k + 1)).comp (diagTorusPrefixGL R N (k + 1) hk) t).asIso.hom := lift_snd ..
/-- `splitFlagStep R k` is `T_N(R)`-equivariant for `k + 1 ≤ N`. -/
theorem splitFlagStep_equivariant (N k : ℕ) (hk : k + 1 ≤ N) (t : DiagTorus R N) : (splitFlagAction
  R N (k + 1) hk t).asIso.hom ≫ splitFlagStep R k = splitFlagStep R k ≫ (splitFlagAction R N k
  (Nat.le_of_succ_le hk) t).asIso.hom := lift_fst ..
/-- Pulled-back hyperplane first Chern class on `splitFlagSpace R (k + 1)` from `ℙ^k_R`. -/
@[expose] def splitFlagChern (N k n : ℕ) (hk : k + 1 ≤ N) (hnP : IsUnit (n : Γ(mvProjSpace R (k +
  1), ⊤))) : Sheaf.H (muEquivEtaleSheaf (DiagTorus R N) (splitFlagSpace R (k + 1)) (splitFlagAction
  R N (k + 1) hk) n) 2 := equivMuPullback (splitFlagHeadProj R k) (splitFlagHeadProj_equivariant R N
  k hk) n 2 (equivMuRestrict (glMvProjAction R (k + 1)) (diagTorusPrefixGL R N (k + 1) hk) n 2
  (equivFirstChern R (k + 1) n hnP))
end MvProjSpace
/-! ### 5. Closed Ground Realizations and Drop-One Sharpness Probes -/
/-- Closed ground realization: `N = 1, 2, 3` twisting sequences & `N = 3` torus pullback (`r=3`). -/
theorem ground_equivFirstChern_r3 : let R := ZMod 7; let hn : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl,
  rfl⟩, rfl⟩; (equivO1ShortComplex R 1).ShortExact ∧ (equivO1ShortComplex R 2).ShortExact ∧
  (equivO1ShortComplex R 3).ShortExact ∧ equivMuPullback (coordSection R 3 0)
  (coordSection_equivariant R 3 0) 3 2 (equivMuRestrict (glMvProjAction R 3) (diagTorusToGL R 3) 3 2
  (equivFirstChern R 3 3 (isUnit_natCast_mvProjSpace R hn))) = equivFirstChernChar R 3 0 3
  (isUnit_natCast_spec R hn) := ⟨shortExact_equivO1ShortComplex _ 1, shortExact_equivO1ShortComplex
  _ 2, shortExact_equivO1ShortComplex _ 3, equivMuPullback_coordSection_equivFirstChern _ 3 0 3 _ _⟩
/-- Closed ground realization (`r=5`): `ℙ^0 ↪ ℙ^2` on `ZMod 11`, `ZMod 33 → ZMod 11` base change. -/
theorem ground_equivFirstChern_r5 :
  let R := ZMod 11; let R₀ := ZMod 33; let φ : R₀ →+* R := ZMod.castHom ⟨3, rfl⟩ R
  let hn : IsUnit ((5 : ℕ) : R) := ⟨⟨5, 9, rfl, rfl⟩, rfl⟩
  let hn₀ : IsUnit ((5 : ℕ) : R₀) := ⟨⟨5, 20, rfl, rfl⟩, rfl⟩
  let h {S : Type} [CommRing S] {N} := @isUnit_natCast_mvProjSpace S _ N 5
  equivMuPullback (linearSubspaceLeft R 1 2) (linearSubspaceLeft_equivariant R 1 2) 5 2
  (equivMuRestrict (glMvProjAction R 3) (blockDiagGL R 1 2) 5 2 (equivFirstChern R 3 5 (h hn))) =
  equivMuRestrict (glMvProjAction R 1) (MonoidHom.fst (GL (Fin 1) R) (GL (Fin 2) R)) 5 2
  (equivFirstChern R 1 5 (h hn)) ∧ equivMuPullback (mvProjBaseChange R₀ φ 2)
  (mvProjBaseChange_equivariant R₀ φ 2) 5 2 (equivFirstChern R₀ 2 5 (h hn₀)) = equivMuRestrict
  (glMvProjAction R 2) (glMapRingHom R₀ φ 2) 5 2 (equivFirstChern R 2 5 (h hn)) :=
  ⟨equivMuPullback_linearSubspaceLeft_equivFirstChern _ 1 2 5 _ _,
   equivMuPullback_mvProjBaseChange_equivFirstChern _ _ 2 5 _ _⟩
/-- Drop-one sharpness probe (invertibility): `2` fails `IsUnit` in `Γ(ℙ^0_{ZMod 2}, ⊤)`. -/
theorem sharpness_not_isUnit_two_ZMod2 : ¬ IsUnit ((2 : ℕ) : Γ(mvProjSpace (ZMod 2) 1, ⊤)) :=
  fun h ↦ Nat.zero_ne_one <| cA ZMod.val <| isUnit_zero_iff.mp <| show IsUnit (0 : ZMod 2) from by
    simpa only [map_natCast, ZMod.natCast_self] using h.map ((coordSection (ZMod 2) 1 0).appTop ≫
      (ΓSpecIso _).hom).hom
/-- Drop-one sharpness probe (`N ≥ 1`): `mvProjSpace (ZMod 7) 0` is empty. -/
theorem sharpness_isEmpty_mvProjSpace_zero : IsEmpty (mvProjSpace (ZMod 7) 0) := ⟨fun x ↦
  (mem_iSup.mp ((iSup_mvProjBasicOpen_eq_top _ 0).ge (Set.mem_univ x))).elim fun i _ ↦ i.elim0⟩
/-- Drop-one sharpness probe (torus): swapping coordinates in `GL_2` does not fix `e_0`. -/
theorem sharpness_swap_not_fix_coordSection : let swap : GL (Fin 2) (ZMod 7) := ⟨!![0, 1; 1, 0],
  !![0, 1; 1, 0], Matrix.ext (by simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]),
  Matrix.ext (by simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two])⟩; coordSection
  (ZMod 7) 2 0 ≫ (glMvProjAction (ZMod 7) 2 swap).asIso.hom ≠ coordSection (ZMod 7) 2 0 := by
  intro swap heq; have h1 := cA (· ⁻¹ᵁ mvProjBasicOpen (ZMod 7) 2 0) heq
  rw [Scheme.Hom.comp_preimage, glMvProjAction_hom_eq, coordSection_preimage_mvProjBasicOpen,
    mvProjBasicOpen, Proj.map_preimage_basicOpen, show glMvPolyGradedHom (ZMod 7) 2 swap⁻¹
    (MvPolynomial.X 0) = MvPolynomial.X 1 from (glMvPolyAlgEquiv_X _ 2 _ 0).trans (by
      rw [Fin.sum_univ_two]; simp [swap]), ← mvProjBasicOpen, coordSection_preimage_mvProjBasicOpen,
    ite_eq_right_iff.mpr fun h ↦ absurd (cA Fin.val h) Nat.one_ne_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
  have : Nontrivial (ZMod 7) := ⟨⟨0, 1, fun h ↦ Nat.zero_ne_one (cA ZMod.val h)⟩⟩
  exact (Ideal.exists_maximal (ZMod 7)).elim fun m hm ↦ (h1.symm ▸ trivial : (⟨m, hm.isPrime⟩ : Spec
    (.of (ZMod 7))) ∈ (⊥ : (Spec (.of (ZMod 7))).Opens))
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
