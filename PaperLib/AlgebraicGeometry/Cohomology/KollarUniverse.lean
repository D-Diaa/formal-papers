/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarLefschetz
public import PaperLib.AlgebraicGeometry.Modules.UniverseLiftScheme

import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Universe-Polymorphic Kollár Injectivity Theorem

This module builds on `PaperLib.AlgebraicGeometry.Scheme.ULift` and
`PaperLib.AlgebraicGeometry.Modules.UniverseLiftScheme` to:
1. descend invertible sheaves, Picard classes, and global generation across
   `uliftScheme : Scheme.{0} → Scheme.{u}`;
2. compare Čech cohomology across `uliftSchemeMod : X₀.Modules ⥤ (uliftScheme.{u, 0} X₀).Modules`;
3. transfer Kollár's injectivity theorem from `ℂ : Type 0` to `ULift.{u} ℂ : Type u`; and
4. combine this transfer with `KollarLefschetz.kollar_injectivity_of_uliftComplex` to deduce
   Kollár's injectivity theorem over every characteristic-zero field `k : Type u` in any
   universe `u`.

## Main declarations

* `AlgebraicGeometry.Kollar.kollar_injectivity_uliftComplex_of_complex`: universe transfer of
  Kollár's injectivity theorem from `ℂ : Type 0` to `ULift.{u} ℂ : Type u`.
* `AlgebraicGeometry.Kollar.kollar_injectivity_of_complex_univ`: universe-polymorphic Lefschetz
  principle deducing Kollár's injectivity theorem over any characteristic-zero field `k : Type u`
  from the base case over `ℂ : Type 0`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open AlgebraicGeometry.Scheme.Modules (homologyCechComplexIsoCohomology
  homologyMap_comp_homologyCechComplexIsoCohomology_hom)

universe u

namespace AlgebraicGeometry.Kollar

open PaperLib.AlgebraicGeometry.Scheme
open PaperLib.AlgebraicGeometry.Modules hiding uliftOpensEquiv uliftOpensInvFunctor
  commRingCatULift isSheaf_uliftTypePresheaf

/-! ### Section 1: Invertible Sheaf Descent, Picard Classes, and Global Generation -/

section InvertibleDescent

/-- Sections of an invertible sheaf on `uliftScheme X₀` over any open are `Small.{0}`. -/
private lemma small_sections_of_isInvertible {X₀ : Scheme.{0}}
    (M : InvertibleSheaf (uliftScheme.{u, 0} X₀)) (U : (uliftScheme.{u, 0} X₀).Opens) :
    Small.{0} Γ(M.obj, U) := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
    (R := (uliftScheme.{u, 0} X₀).ringCatSheaf) M.obj
  have hcov : ∀ x : uliftScheme.{u, 0} X₀, ∃ i : t.I, x ∈ t.X i := fun x ↦
    Opens.mem_iSup.mp (((Opens.coversTop_iff _ t.X).mp t.coversTop).iSup_eq_top.symm ▸
      Opens.mem_top x)
  let V : U → (uliftScheme.{u, 0} X₀).Opens := fun x ↦ U ⊓ t.X (hcov x.1).choose
  have hVx : ∀ x : U, x.1 ∈ V x := fun x ↦ ⟨x.2, (hcov x.1).choose_spec⟩
  let resMap : Γ(M.obj, U) → ∀ x : U, Γ(M.obj, V x) := fun s x ↦
    M.obj.presheaf.map (homOfLE inf_le_left).op s
  have hinj : Function.Injective resMap := fun s t hst ↦
    M.obj.isSheaf.section_ext fun y hy ↦
      ⟨V ⟨y, hy⟩, inf_le_left, hVx ⟨y, hy⟩, congrFun hst ⟨y, hy⟩⟩
  have hSmallU : Small.{0} U :=
    small_of_injective (f := fun x : U ↦ x.1.down) fun x y h ↦ Subtype.ext (ULift.ext h)
  have hSmallV : ∀ x : U, Small.{0} Γ(M.obj, V x) := fun x ↦ by
    let e := Scheme.Modules.trivializationCoordinate M.obj (t.iso (hcov x.1).choose)
      (homOfLE inf_le_right : V x ⟶ t.X (hcov x.1).choose)
    exact small_of_injective (f := fun s ↦ (e s).down) fun a b h ↦ e.injective (ULift.ext h)
  exact @small_of_injective _ _ (@small_Pi _ _ hSmallU hSmallV) _ hinj

/-- Build an isomorphism of sheaves of modules on `Over U` from componentwise isomorphisms and
naturality of the forward maps. -/
private def overSheafModIsoOfComponents {X : Scheme.{u}} {U : X.Opens}
    {M N : _root_.SheafOfModules (X.ringCatSheaf.over U)}
    (e : ∀ W : (Over U)ᵒᵖ, M.val.obj W ≅ N.val.obj W)
    (hnat : ∀ {W₁ W₂ : (Over U)ᵒᵖ} (i : W₁ ⟶ W₂),
      M.val.map i ≫ (ModuleCat.restrictScalars ((X.ringCatSheaf.over U).obj.map i).hom).map
        (e W₂).hom = (e W₁).hom ≫ N.val.map i) : M ≅ N :=
  let eVal : M.val ≅ N.val := pshModIsoOfComponents e hnat
  { hom := ⟨eVal.hom⟩
    inv := ⟨eVal.inv⟩
    hom_inv_id := SheafOfModules.hom_ext eVal.hom_inv_id
    inv_hom_id := SheafOfModules.hom_ext eVal.inv_hom_id }

/-- Invertibility of a sheaf of modules on `X₀` is equivalent to invertibility of its universe
lift on `uliftScheme X₀`. -/
private lemma isInvertible_uliftMod_iff {X₀ : Scheme.{0}} (M₀ : X₀.Modules) :
    SheafOfModules.isInvertible (uliftScheme.{u, 0} X₀) ((uliftSchemeMod.{u} X₀).obj M₀) ↔
      SheafOfModules.isInvertible X₀ M₀ := by
  let eo := uliftOpens.{u, 0} X₀
  let Y := uliftScheme.{u, 0} X₀
  let M : Y.Modules := (uliftSchemeMod.{u} X₀).obj M₀
  constructor
  · intro hM
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (R := Y.ringCatSheaf) M
    have hcov : ∀ x : Y, ∃ i : t.I, x ∈ t.X i := fun x ↦
      Opens.mem_iSup.mp (((Opens.coversTop_iff _ t.X).mp t.coversTop).iSup_eq_top.symm ▸
        Opens.mem_top x)
    let V₀ : X₀ → X₀.Opens := fun x₀ ↦ eo.symm (t.X (hcov (ULift.up x₀)).choose)
    have hV₀ : ∀ x₀ : X₀, x₀ ∈ V₀ x₀ := fun x₀ ↦ (hcov (ULift.up x₀)).choose_spec
    refine (TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X₀ V₀ hV₀
      fun x₀ ↦ ?_).isInvertible
    let i := (hcov (ULift.up x₀)).choose
    let c (W : (Over (V₀ x₀))ᵒᵖ) :=
      Scheme.Modules.trivializationCoordinate M (t.iso i)
        (homOfLE ((eo.monotone W.unop.hom.le).trans_eq (eo.apply_symm_apply (t.X i))) :
          eo W.unop.left ⟶ t.X i)
    refine overSheafModIsoOfComponents (fun W ↦
      let A := (_root_.SheafOfModules.unit (X₀.ringCatSheaf.over (V₀ x₀))).val.obj W
      let B := (M₀.over (V₀ x₀)).val.obj W
      { hom := ModuleCat.ofHom (X := A) (Y := B)
          { toFun := fun r₀ ↦ ((c W).symm (ULift.up r₀)).down
            map_add' := fun a b ↦ congrArg ULift.down (map_add (c W).symm (ULift.up a) (ULift.up b))
            map_smul' := fun r₀ a ↦ by
              let r' : Γ(Y, eo W.unop.left) := ULift.up r₀
              let a' : Γ(Y, eo W.unop.left) := ULift.up a
              exact congrArg ULift.down (map_smul (c W).symm r' a') }
        inv := ModuleCat.ofHom (X := B) (Y := A)
          { toFun := fun m₀ ↦ ((c W) (ULift.up m₀)).down
            map_add' := fun a b ↦ congrArg ULift.down (map_add (c W) (ULift.up a) (ULift.up b))
            map_smul' := fun r₀ a ↦ by
              let r' : Γ(Y, eo W.unop.left) := ULift.up r₀
              let a' : Γ(M, eo W.unop.left) := ULift.up a
              exact congrArg ULift.down (map_smul (c W) r' a') }
        hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun r₀ ↦
          congrArg ULift.down ((c W).apply_symm_apply (ULift.up r₀))
        inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun m₀ ↦
          congrArg ULift.down ((c W).symm_apply_apply (ULift.up m₀)) })
      (fun {W₁ W₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun r₀ ↦ by
        let j : eo W₂.unop.left ⟶ eo W₁.unop.left := homOfLE (eo.monotone f.unop.left.le)
        exact (congrArg ULift.down
          (Scheme.Modules.map_trivializationCoordinate_symm M (t.iso i) _ j (ULift.up r₀))).symm)
  · intro hM₀
    let t₀ := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (R := X₀.ringCatSheaf) M₀
    have hcov₀ : ∀ x₀ : X₀, ∃ i₀ : t₀.I, x₀ ∈ t₀.X i₀ := fun x₀ ↦
      Opens.mem_iSup.mp (((Opens.coversTop_iff _ t₀.X).mp t₀.coversTop).iSup_eq_top.symm ▸
        Opens.mem_top x₀)
    let V : Y → Y.Opens := fun x ↦ eo (t₀.X (hcov₀ x.down).choose)
    have hV : ∀ x : Y, x ∈ V x := fun x ↦ (hcov₀ x.down).choose_spec
    refine (TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem Y V hV
      fun x ↦ ?_).isInvertible
    let i₀ := (hcov₀ x.down).choose
    let c₀ (W : (Over (V x))ᵒᵖ) :=
      Scheme.Modules.trivializationCoordinate M₀ (t₀.iso i₀)
        (homOfLE (eo.symm.monotone W.unop.hom.le) : eo.symm W.unop.left ⟶ t₀.X i₀)
    refine overSheafModIsoOfComponents (fun W ↦
      let A := (_root_.SheafOfModules.unit (Y.ringCatSheaf.over (V x))).val.obj W
      let B := (M.over (V x)).val.obj W
      { hom := ModuleCat.ofHom (X := A) (Y := B)
          { toFun := fun r ↦ ULift.up ((c₀ W).symm r.down)
            map_add' := fun a b ↦ ULift.ext (map_add (c₀ W).symm a.down b.down)
            map_smul' := fun r a ↦ by
              let r₀ : Γ(X₀, eo.symm W.unop.left) := r.down
              let a₀ : Γ(X₀, eo.symm W.unop.left) := a.down
              exact ULift.ext (map_smul (c₀ W).symm r₀ a₀) }
        inv := ModuleCat.ofHom (X := B) (Y := A)
          { toFun := fun m ↦ ULift.up ((c₀ W) m.down)
            map_add' := fun a b ↦ ULift.ext (map_add (c₀ W) a.down b.down)
            map_smul' := fun r a ↦ by
              let r₀ : Γ(X₀, eo.symm W.unop.left) := r.down
              let a₀ : Γ(M₀, eo.symm W.unop.left) := a.down
              exact ULift.ext (map_smul (c₀ W) r₀ a₀) }
        hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun ⟨r₀⟩ ↦
          ULift.ext ((c₀ W).apply_symm_apply r₀)
        inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun ⟨m₀⟩ ↦
          ULift.ext ((c₀ W).symm_apply_apply m₀) })
      (fun {W₁ W₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun ⟨r₀⟩ ↦ by
        let j₀ : eo.symm W₂.unop.left ⟶ eo.symm W₁.unop.left :=
          homOfLE (eo.symm.monotone f.unop.left.le)
        exact ULift.ext
          (Scheme.Modules.map_trivializationCoordinate_symm M₀ (t₀.iso i₀) _ j₀ r₀).symm)

/-- Underlying abelian presheaf identification for `(uliftSchemeMod X₀).obj M₀`, exposed
locally so its components reduce definitionally to the identity map. -/
private def uliftModPresheafIso (X₀ : Scheme.{0}) (M₀ : X₀.Modules) :
    ((uliftSchemeMod.{u} X₀).obj M₀).presheaf ≅
      (uliftOpensInvFunctor.{u, 0} X₀.carrier).op ⋙ M₀.presheaf ⋙
        AddCommGrpCat.uliftFunctor.{u, 0} :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := AddCommGrpCat.ofHom { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        inv := AddCommGrpCat.ofHom { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)

/-- Lift an `InvertibleSheaf X₀` to `InvertibleSheaf (uliftScheme X₀)`. -/
private def uliftInvertibleSheaf {X₀ : Scheme.{0}} (L₀ : InvertibleSheaf X₀) :
    InvertibleSheaf (uliftScheme.{u, 0} X₀) :=
  ⟨(uliftSchemeMod.{u} X₀).obj L₀.obj,
    (isInvertible_uliftMod_iff.{u} L₀.obj).mpr L₀.property⟩

/-- Descend an `InvertibleSheaf (uliftScheme X₀)` to `InvertibleSheaf X₀`. -/
private def shrinkInvertibleSheaf {X₀ : Scheme.{0}} (L : InvertibleSheaf (uliftScheme.{u, 0} X₀)) :
    InvertibleSheaf X₀ :=
  ⟨shrinkMod.{u, 0} X₀.ringCatSheaf L.obj (small_sections_of_isInvertible L),
    (isInvertible_uliftMod_iff.{u} _).mp
      ((SheafOfModules.isInvertible (uliftScheme.{u, 0} X₀)).prop_of_iso
        (uliftModShrinkModIso.{u, 0} X₀.ringCatSheaf L.obj
          (small_sections_of_isInvertible L)).symm L.property)⟩

/-- `uliftInvertibleSheaf` of `shrinkInvertibleSheaf L` is isomorphic to `L`. -/
private def uliftShrinkInvertibleSheafIso {X₀ : Scheme.{0}}
    (L : InvertibleSheaf (uliftScheme.{u, 0} X₀)) :
    (uliftInvertibleSheaf.{u} (shrinkInvertibleSheaf L)).obj ≅ L.obj :=
  uliftModShrinkModIso.{u, 0} X₀.ringCatSheaf L.obj (small_sections_of_isInvertible L)

/-- `uliftInvertibleSheaf` commutes with `InvertibleSheaf.tensorProduct`. -/
private def uliftInvertibleSheafTensorIso {X₀ : Scheme.{0}} (L₀ K₀ : InvertibleSheaf X₀) :
    (uliftInvertibleSheaf.{u} (L₀.tensorProduct K₀)).obj ≅
      ((uliftInvertibleSheaf.{u} L₀).tensorProduct (uliftInvertibleSheaf.{u} K₀)).obj :=
  (uliftSchemeMod.{u} X₀).mapIso (L₀.tensorProductObjIso K₀) ≪≫
    uliftModTensorIso.{u, 0} X₀.sheaf L₀.obj K₀.obj ≪≫
    ((uliftInvertibleSheaf.{u} L₀).tensorProductObjIso (uliftInvertibleSheaf.{u} K₀)).symm

/-- `uliftInvertibleSheaf` commutes with `InvertibleSheaf.trivial`. -/
private def uliftInvertibleSheafTrivialIso (X₀ : Scheme.{0}) :
    (uliftInvertibleSheaf.{u} (InvertibleSheaf.trivial X₀)).obj ≅
      (InvertibleSheaf.trivial (uliftScheme.{u, 0} X₀)).obj :=
  (uliftSchemeMod.{u} X₀).mapIso (InvertibleSheaf.trivialObjIsoUnit X₀) ≪≫
    uliftModUnitIso.{u, 0} X₀.ringCatSheaf ≪≫
    (InvertibleSheaf.trivialObjIsoUnit (uliftScheme.{u, 0} X₀)).symm

/-- `uliftInvertibleSheaf` commutes with `InvertibleSheaf.dual` on `LineBundleClass`. -/
private lemma lineBundleClass_uliftInvertibleSheaf_dual {X₀ : Scheme.{0}}
    (L₀ : InvertibleSheaf X₀) :
    LineBundleClass.mk (uliftInvertibleSheaf.{u} L₀.dual) =
      (LineBundleClass.mk (uliftInvertibleSheaf.{u} L₀))⁻¹ := by
  have hmul : LineBundleClass.mk (uliftInvertibleSheaf.{u} L₀) *
      LineBundleClass.mk (uliftInvertibleSheaf.{u} L₀.dual) = 1 := by
    rw [← LineBundleClass.mk_tensorProduct, ← LineBundleClass.mk_trivial,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨(uliftInvertibleSheafTensorIso.{u} L₀ L₀.dual).symm ≪≫
      (uliftSchemeMod.{u} X₀).mapIso
        ((SheafOfModules.isInvertible X₀).ι.mapIso (InvertibleSheaf.tensorDualIso L₀)) ≪≫
      uliftInvertibleSheafTrivialIso.{u} X₀⟩
  exact eq_inv_of_mul_eq_one_right hmul

/-- `uliftInvertibleSheaf` commutes with `InvertibleSheaf.npow`. -/
private def uliftInvertibleSheafNpowIso {X₀ : Scheme.{0}} (L₀ : InvertibleSheaf X₀) :
    ∀ r : ℕ, (uliftInvertibleSheaf.{u} (L₀.npow r)).obj ≅
      ((uliftInvertibleSheaf.{u} L₀).npow r).obj
  | 0 => uliftInvertibleSheafTrivialIso.{u} X₀
  | r + 1 =>
    uliftInvertibleSheafTensorIso.{u} (L₀.npow r) L₀ ≪≫
      (SheafOfModules.isInvertible (uliftScheme.{u, 0} X₀)).ι.mapIso
        (InvertibleSheaf.tensorProductCongrLeft
          (ObjectProperty.isoMk (SheafOfModules.isInvertible (uliftScheme.{u, 0} X₀))
            (uliftInvertibleSheafNpowIso L₀ r)))

/-- `uliftInvertibleSheaf` is injective on `LineBundleClass`. -/
private lemma lineBundleClass_eq_of_uliftInvertibleSheaf {X₀ : Scheme.{0}}
    {L₀ K₀ : InvertibleSheaf X₀}
    (h : LineBundleClass.mk (uliftInvertibleSheaf.{u} L₀) =
      LineBundleClass.mk (uliftInvertibleSheaf.{u} K₀)) :
    LineBundleClass.mk L₀ = LineBundleClass.mk K₀ := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  exact LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(uliftSchemeModFullyFaithful.{u} X₀).preimageIso e⟩

/-- `uliftInvertibleSheaf` sends `L₀.npow r` to `[uliftInvertibleSheaf L₀] ^ r`. -/
private lemma lineBundleClass_uliftInvertibleSheaf_npow {X₀ : Scheme.{0}}
    (L₀ : InvertibleSheaf X₀) (r : ℕ) :
    LineBundleClass.mk (uliftInvertibleSheaf.{u} (L₀.npow r)) =
      (LineBundleClass.mk (uliftInvertibleSheaf.{u} L₀)) ^ r := by
  rw [← InvertibleSheaf.mk_npow, LineBundleClass.mk_eq_mk_iff]
  exact ⟨uliftInvertibleSheafNpowIso.{u} L₀ r⟩

/-- Global generation of `L₀` is equivalent to global generation of `uliftInvertibleSheaf L₀`. -/
private lemma isGloballyGenerated_uliftInvertibleSheaf_iff {X₀ : Scheme.{0}}
    (L₀ : InvertibleSheaf X₀) :
    (uliftInvertibleSheaf.{u} L₀).IsGloballyGenerated ↔ L₀.IsGloballyGenerated := by
  let Y := uliftScheme.{u, 0} X₀
  let L := uliftInvertibleSheaf.{u} L₀
  let eR (x₀ : X₀) : Y.presheaf.stalk (ULift.up x₀ : Y) ≃+* X₀.presheaf.stalk x₀ :=
    (uliftStalkIso.{u, 0} X₀.toSheafedSpace x₀).commRingCatIsoToRingEquiv.trans ULift.ringEquiv
  let eMIso (x₀ : X₀) :
      L.obj.presheaf.stalk (ULift.up x₀ : Y) ≅ AddCommGrpCat.uliftFunctor.{u, 0}.obj
        (L₀.obj.presheaf.stalk x₀) :=
    let x : TopCat.uliftFunctor.{u, 0}.obj X₀.carrier := ULift.up x₀
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      (uliftModPresheafIso.{u} X₀ L₀.obj) ≪≫ uliftAddStalkIso.{u, 0} L₀.obj.presheaf x₀
  let eM (x₀ : X₀) : L.obj.presheaf.stalk (ULift.up x₀ : Y) ≃+ L₀.obj.presheaf.stalk x₀ :=
    (eMIso x₀).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift
  have hgerm (x₀ : X₀) (U : Y.Opens) (hx : (ULift.up x₀ : Y) ∈ U)
      (m₀ : Γ(L₀.obj, (uliftOpens.{u, 0} X₀).symm U)) :
      eM x₀ (L.obj.presheaf.germ U (ULift.up x₀ : Y) hx (ULift.up m₀)) =
        L₀.obj.presheaf.germ ((uliftOpens.{u, 0} X₀).symm U) x₀ hx m₀ := by
    let x : TopCat.uliftFunctor.{u, 0}.obj X₀.carrier := ULift.up x₀
    have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
      (uliftModPresheafIso.{u} X₀ L₀.obj).hom (ULift.up m₀)
    have h2 : (uliftAddStalkIso.{u, 0} L₀.obj.presheaf x₀).hom
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (uliftModPresheafIso.{u} X₀ L₀.obj).hom
          (L.obj.presheaf.germ U x hx (ULift.up m₀))) =
        ULift.up (L₀.obj.presheaf.germ ((uliftOpens.{u, 0} X₀).symm U) x₀ hx m₀) :=
      (congrArg (uliftAddStalkIso.{u, 0} L₀.obj.presheaf x₀).hom h1).trans
        (germ_comp_uliftAddStalkIso_hom.{u, 0} L₀.obj.presheaf x₀ U hx m₀)
    exact congrArg ULift.down h2
  have hsmul (x₀ : X₀) (r : Y.presheaf.stalk (ULift.up x₀ : Y))
      (m : L.obj.presheaf.stalk (ULift.up x₀ : Y)) :
      let _ : Module (Y.presheaf.stalk (ULift.up x₀ : Y))
          (L.obj.presheaf.stalk (ULift.up x₀ : Y)) :=
        L.obj.stalkModule (ULift.up x₀ : Y)
      eM x₀ (r • m) = eR x₀ r • eM x₀ m := by
    let x : Y := ULift.up x₀
    dsimp only
    let _ : Module (Y.presheaf.stalk x) (L.obj.presheaf.stalk x) := L.obj.stalkModule x
    obtain ⟨U, hxU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, m₀, rfl⟩ := L.obj.presheaf.exists_germ_eq m
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    have hrW := (TopCat.Presheaf.germ_res_apply Y.presheaf
      (homOfLE (inf_le_left : W ≤ U)) x hxW r₀).symm
    have hmW := (TopCat.Presheaf.germ_res_apply L.obj.presheaf
      (homOfLE (inf_le_right : W ≤ V)) x hxW m₀).symm
    let rW := Y.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op r₀
    let mW := L.obj.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op m₀
    let rW₀ : Γ(X₀, (uliftOpens.{u, 0} X₀).symm W) := rW.down
    let mW₀ : Γ(L₀.obj, (uliftOpens.{u, 0} X₀).symm W) := mW.down
    have hsm : Y.presheaf.germ W x hxW rW • L.obj.presheaf.germ W x hxW mW =
        L.obj.presheaf.germ W x hxW (rW • mW) :=
      (Scheme.Modules.germ_smul L.obj x W hxW rW mW).symm
    have hRgerm : eR x₀ (Y.presheaf.germ W x hxW rW) =
        X₀.presheaf.germ ((uliftOpens.{u, 0} X₀).symm W) x₀ hxW rW₀ :=
      congrArg ULift.down
        (ConcreteCategory.congr_hom
          (germ_comp_uliftStalkIso_hom.{u, 0} X₀.toSheafedSpace W x₀ hxW) rW)
    have hEqW : eM x₀ (Y.presheaf.germ W x hxW rW • L.obj.presheaf.germ W x hxW mW) =
        eR x₀ (Y.presheaf.germ W x hxW rW) • eM x₀ (L.obj.presheaf.germ W x hxW mW) :=
      (congrArg (eM x₀) hsm).trans <|
        (hgerm x₀ W hxW (rW₀ • mW₀)).trans <|
        (Scheme.Modules.germ_smul L₀.obj x₀ ((uliftOpens.{u, 0} X₀).symm W) hxW rW₀ mW₀).trans
        (congrArg₂ (· • ·) hRgerm.symm (hgerm x₀ W hxW mW₀).symm)
    exact (congrArg (eM x₀) (congrArg₂ (· • ·) hrW hmW)).trans <|
      hEqW.trans (congrArg₂ (· • ·) (congrArg (eR x₀) hrW.symm) (congrArg (eM x₀) hmW.symm))
  have hgt (x₀ : X₀) (s₀ : Γ(L₀.obj, ⊤)) :
      eM x₀ (L.obj.presheaf.germ (⊤ : Y.Opens) (ULift.up x₀ : Y) (Opens.mem_top _)
        (ULift.up s₀)) = L₀.obj.presheaf.germ (⊤ : X₀.Opens) x₀ (Opens.mem_top x₀) s₀ :=
    hgerm x₀ ⊤ (Opens.mem_top _) s₀
  rw [InvertibleSheaf.isGloballyGenerated_iff, InvertibleSheaf.isGloballyGenerated_iff]
  constructor
  · intro h x₀
    let x : Y := ULift.up x₀
    let _ : Module (Y.presheaf.stalk x) (L.obj.presheaf.stalk x) := L.obj.stalkModule x
    obtain ⟨⟨s₀⟩, hs⟩ := h x
    refine ⟨s₀, ?_⟩
    have hSpan : Submodule.span (Y.presheaf.stalk x)
        {L.obj.presheaf.germ (⊤ : Y.Opens) x (Opens.mem_top x) (ULift.up s₀)} = ⊤ :=
      (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x)).mp hs
    refine (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x₀)).mpr ?_
    rw [eq_top_iff]; intro m _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (by rw [hSpan]; trivial : (eM x₀).symm m ∈ _)
    refine Submodule.mem_span_singleton.mpr ⟨eR x₀ r, ?_⟩
    have hEq : eM x₀ (r • L.obj.presheaf.germ (⊤ : Y.Opens) x (Opens.mem_top x) (ULift.up s₀)) =
        eM x₀ ((eM x₀).symm m) := congrArg (eM x₀) hr
    rw [hsmul, hgt x₀ s₀, (eM x₀).apply_symm_apply] at hEq
    exact hEq
  · intro h ⟨x₀⟩
    let x : Y := ULift.up x₀
    let _ : Module (Y.presheaf.stalk x) (L.obj.presheaf.stalk x) := L.obj.stalkModule x
    obtain ⟨s₀, hs₀⟩ := h x₀
    refine ⟨ULift.up s₀, ?_⟩
    have hSpan₀ : Submodule.span (X₀.presheaf.stalk x₀)
        {L₀.obj.presheaf.germ (⊤ : X₀.Opens) x₀ (Opens.mem_top x₀) s₀} = ⊤ :=
      (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x₀)).mp hs₀
    refine (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x)).mpr ?_
    rw [eq_top_iff]; intro m _
    obtain ⟨r₀, hr₀⟩ := Submodule.mem_span_singleton.mp
      (by rw [hSpan₀]; trivial : eM x₀ m ∈ _)
    refine Submodule.mem_span_singleton.mpr ⟨(eR x₀).symm r₀, ?_⟩
    apply (eM x₀).injective
    rw [hsmul, (eR x₀).apply_symm_apply, hgt x₀ s₀, hr₀]

end InvertibleDescent

/-! ### Section 2: Čech Cohomology Comparison Across Universe Lifting -/

section CechTransfer

/-- The degree-`n` term of a Čech complex, explicitly identified with a categorical product so
`Pi.hom_ext` and `Pi.lift_π` apply directly. -/
private def cechTermIso.{w} {C : Type*} [Category C] [HasFiniteProducts C]
    {A : Type*} [Category A] [Preadditive A] [HasProducts.{w} A]
    {ι : Type w} (U : ι → C) (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    ((cechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j))) :=
  Iso.refl _

/-- Reindexing isomorphism in degree `n` for Čech complexes along `e : ι₁ ≃ ι₂`. -/
private def cechReindexXIso.{w₁, w₂} {C : Type*} [Category C] [HasFiniteProducts C]
    {A : Type*} [Category A] [Preadditive A] [HasProducts.{w₁} A] [HasProducts.{w₂} A]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (e : ι₁ ≃ ι₂) (U : ι₂ → C) (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    ((cechComplexFunctor (U ∘ e)).obj P).X n ≅ ((cechComplexFunctor U).obj P).X n :=
  let eProd : (∏ᶜ fun a : Fin (n + 1) → ι₁ ↦ P.obj (op (∏ᶜ fun j ↦ U (e (a j))))) ≅
      (∏ᶜ fun a : Fin (n + 1) → ι₂ ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) :=
    { hom := Pi.lift fun a ↦ Pi.π _ (fun j ↦ e.symm (a j)) ≫
        P.map (eqToHom (by
          congr 1; funext j; exact congrArg U (e.apply_symm_apply (a j)).symm)).op
      inv := Pi.lift fun a ↦ Pi.π _ (fun j ↦ e (a j))
      hom_inv_id := by
        refine Pi.hom_ext _ _ fun a ↦ ?_
        rw [Category.id_comp, Category.assoc]
        erw [Pi.lift_comp_π, Pi.lift_comp_π]
        have haux : ∀ (b : Fin (n + 1) → ι₁) (hb : b = a),
            Pi.π (fun c : Fin (n + 1) → ι₁ ↦ P.obj (op (∏ᶜ fun j ↦ U (e (c j))))) b ≫
              P.map (eqToHom (by subst hb; rfl)).op =
            Pi.π (fun c : Fin (n + 1) → ι₁ ↦ P.obj (op (∏ᶜ fun j ↦ U (e (c j))))) a := by
          rintro _ rfl
          rw [eqToHom_refl, op_id, P.map_id, Category.comp_id]
        exact haux _ (funext fun j ↦ e.symm_apply_apply (a j))
      inv_hom_id := by
        refine Pi.hom_ext _ _ fun a ↦ ?_
        rw [Category.id_comp, Category.assoc]
        erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc]
        have haux : ∀ (b : Fin (n + 1) → ι₂) (hb : b = a),
            Pi.π (fun c : Fin (n + 1) → ι₂ ↦ P.obj (op (∏ᶜ fun j ↦ U (c j)))) b ≫
              P.map (eqToHom (by subst hb; rfl)).op =
            Pi.π (fun c : Fin (n + 1) → ι₂ ↦ P.obj (op (∏ᶜ fun j ↦ U (c j)))) a := by
          rintro _ rfl
          rw [eqToHom_refl, op_id, P.map_id, Category.comp_id]
        exact haux _ (funext fun j ↦ e.apply_symm_apply (a j)) }
  cechTermIso (U ∘ e) P n ≪≫ eProd ≪≫ (cechTermIso U P n).symm

/-- Projection identity for `cechReindexXIso` through `cechTermIso`. -/
@[reassoc]
private lemma cechReindexXIso_hom_π.{w₁, w₂} {C : Type*} [Category C] [HasFiniteProducts C]
    {A : Type*} [Category A] [Preadditive A] [HasProducts.{w₁} A] [HasProducts.{w₂} A]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (e : ι₁ ≃ ι₂) (U : ι₂ → C) (P : Cᵒᵖ ⥤ A) (n : ℕ)
    (a : Fin (n + 1) → ι₂) :
    (cechReindexXIso e U P n).hom ≫ (cechTermIso U P n).hom ≫ Pi.π _ a =
      (cechTermIso (U ∘ e) P n).hom ≫
        Pi.π (fun c : Fin (n + 1) → ι₁ ↦ P.obj (op (∏ᶜ fun j ↦ (U ∘ e) (c j))))
          (fun j ↦ e.symm (a j)) ≫
        P.map (eqToHom (by
          congr 1; funext j; exact congrArg U (e.apply_symm_apply (a j)).symm)).op := by
  simp only [cechReindexXIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Pi.lift_comp_π, Function.comp_apply]

/-- `cechComplexFunctor_obj_d_comp_π` stated through `cechTermIso`. -/
@[reassoc]
private lemma cechComplexFunctor_obj_d_comp_cechTermIso_hom_π.{w} {C : Type*} [Category C]
    [HasFiniteProducts C] {A : Type*} [Category A] [Preadditive A] [HasProducts.{w} A]
    {ι : Type w} (U : ι → C) (P : Cᵒᵖ ⥤ A) (n : ℕ) (k : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj P).d n (n + 1) ≫ (cechTermIso U P (n + 1)).hom ≫ Pi.π _ k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • ((cechTermIso U P n).hom ≫
        Pi.π _ (k ∘ m.succAbove) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op) :=
  (_ ≫= Category.id_comp _).trans <|
    (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U P n k).trans <|
    Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Category.id_comp _).symm

/-- `cechComplexFunctor_map_f_π` stated through `cechTermIso`. -/
@[reassoc]
private lemma cechComplexFunctor_map_f_cechTermIso_hom_π.{w} {C : Type*} [Category C]
    [HasFiniteProducts C] {A : Type*} [Category A] [Preadditive A] [HasProducts.{w} A]
    {ι : Type w} (U : ι → C) {P Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).map α).f n ≫ (cechTermIso U Q n).hom ≫ Pi.π _ a =
      (cechTermIso U P n).hom ≫ Pi.π _ a ≫ α.app (op (∏ᶜ fun j ↦ U (a j))) :=
  (_ ≫= Category.id_comp _).trans <|
    (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U P α n a).trans
    (Category.id_comp _).symm

/-- Reindexing isomorphism for Čech complexes along an equivalence `e : ι₁ ≃ ι₂` of indexing
types (possibly in different universes). -/
private def cechComplexReindexIso.{w₁, w₂} {C : Type*} [Category C] [HasFiniteProducts C]
    {A : Type*} [Category A] [Preadditive A] [HasProducts.{w₁} A] [HasProducts.{w₂} A]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (e : ι₁ ≃ ι₂) (U : ι₂ → C) (P : Cᵒᵖ ⥤ A) :
    (cechComplexFunctor (U ∘ e)).obj P ≅ (cechComplexFunctor U).obj P := by
  refine HomologicalComplex.Hom.isoOfComponents (cechReindexXIso e U P) fun n _ h ↦ ?_
  obtain rfl : n + 1 = _ := h
  rw [← cancel_mono (cechTermIso U P (n + 1)).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [Category.assoc]
  rw [cechReindexXIso_hom_π, cechComplexFunctor_obj_d_comp_cechTermIso_hom_π,
    cechComplexFunctor_obj_d_comp_cechTermIso_hom_π_assoc]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.assoc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [cechReindexXIso_hom_π_assoc]
  simp only [← Functor.map_comp, ← op_comp]
  congr 3
  have hlift : ∀ (f g : Fin (n + 2) → ι₂) (hfg : f = g),
      (Pi.lift fun x : Fin (n + 1) ↦ Pi.π (fun j ↦ U (f j)) (m.succAbove x)) ≫
        eqToHom (by subst hfg; rfl) =
      eqToHom (by subst hfg; rfl) ≫
        (Pi.lift fun x : Fin (n + 1) ↦ Pi.π (fun j ↦ U (g j)) (m.succAbove x)) := by
    rintro _ _ rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact congrArg Quiver.Hom.op (hlift a (fun j ↦ e (e.symm (a j)))
    (funext fun j ↦ (e.apply_symm_apply (a j)).symm))

/-- Naturality of `cechComplexReindexIso` in `P`. -/
private lemma cechComplexReindexIso_naturality.{w₁, w₂} {C : Type*} [Category C]
    [HasFiniteProducts C] {A : Type*} [Category A] [Preadditive A]
    [HasProducts.{w₁} A] [HasProducts.{w₂} A]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (e : ι₁ ≃ ι₂) (U : ι₂ → C) {P Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) :
    (cechComplexFunctor (U ∘ e)).map α ≫ (cechComplexReindexIso e U Q).hom =
      (cechComplexReindexIso e U P).hom ≫ (cechComplexFunctor U).map α := by
  ext n : 1
  rw [← cancel_mono (cechTermIso U Q n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, cechComplexReindexIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, Category.assoc]
  rw [cechReindexXIso_hom_π, cechComplexFunctor_map_f_cechTermIso_hom_π,
    cechComplexFunctor_map_f_cechTermIso_hom_π_assoc, cechReindexXIso_hom_π_assoc]
  simp only [α.naturality]

/-- Paste four commuting squares in any category. -/
private lemma comp_paste4 {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ : C}
    {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄}
    {a₁ : A₀ ⟶ A₁} {a₂ : A₁ ⟶ A₂} {a₃ : A₂ ⟶ A₃} {a₄ : A₃ ⟶ A₄}
    {b₁ : B₀ ⟶ B₁} {b₂ : B₁ ⟶ B₂} {b₃ : B₂ ⟶ B₃} {b₄ : B₃ ⟶ B₄}
    (h₁ : f₀ ≫ b₁ = a₁ ≫ f₁) (h₂ : f₁ ≫ b₂ = a₂ ≫ f₂)
    (h₃ : f₂ ≫ b₃ = a₃ ≫ f₃) (h₄ : f₃ ≫ b₄ = a₄ ≫ f₄) :
    f₀ ≫ (b₁ ≫ (b₂ ≫ (b₃ ≫ b₄))) = (a₁ ≫ (a₂ ≫ (a₃ ≫ a₄))) ≫ f₄ := by
  rw [← Category.assoc, h₁, Category.assoc, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

/-- Cohomology injectivity for `φ₀ : M₀ ⟶ N₀` is equivalent to cohomology injectivity for
`(uliftSchemeMod X₀).map φ₀` on any quasi-compact scheme `X₀ : Scheme.{0}` with affine diagonal. -/
private lemma injective_cohomologyMap_uliftMod_iff {X₀ : Scheme.{0}}
    [CompactSpace X₀] [IsAffineHom (pullback.diagonal (terminal.from X₀))]
    {M₀ N₀ : _root_.SheafOfModules X₀.ringCatSheaf} [M₀.IsQuasicoherent] [N₀.IsQuasicoherent]
    [((uliftSchemeMod.{u} X₀).obj M₀).IsQuasicoherent]
    [((uliftSchemeMod.{u} X₀).obj N₀).IsQuasicoherent]
    (φ₀ : M₀ ⟶ N₀) (q : ℕ) :
    Function.Injective ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
        ((uliftSchemeMod.{u} X₀).map φ₀)) ↔
      Function.Injective ((cohomologyFunctor X₀ q).map φ₀) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover_image
    (c := fun U : X₀.affineOpens ↦ (U.1 : Set X₀)) (fun U _ ↦ U.1.isOpen)
    (fun x _ ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
        X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_biUnion (Set.mem_univ ⟨U, hU⟩) hxU)
  have _ : Finite s := hs.2.1.to_subtype
  have _ : Finite (ULift.{u} s) := Equiv.ulift.finite_iff.mpr inferInstance
  let U₀ : s → X₀.Opens := fun i ↦ i.1.1
  have hU₀ : ∀ t : Finset s, t.Nonempty → IsAffineOpen (t.inf U₀) := fun t ht ↦
    IsAffineOpen.finset_inf t ht fun i _ ↦ i.1.2
  have hcover₀ : (⨆ i : s, U₀ i) = ⊤ := top_unique fun x _ ↦ by
    obtain ⟨V, hVs, hxV⟩ := Set.mem_iUnion₂.mp (hs.2.2 (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨V, hVs⟩, hxV⟩
  let U : ULift.{u} s → (uliftScheme.{u, 0} X₀).Opens := fun i ↦ uliftOpens.{u, 0} X₀ (U₀ i.down)
  have hU : ∀ t : Finset (ULift.{u} s), t.Nonempty → IsAffineOpen (t.inf U) := fun t ht ↦ by
    classical
    let t₀ : Finset s := t.image ULift.down
    have hinf : t.inf U = uliftOpens.{u, 0} X₀ (t₀.inf U₀) := by
      have hAux : ∀ r : Finset (ULift.{u} s),
          r.inf U = uliftOpens.{u, 0} X₀ ((r.image ULift.down).inf U₀) := by
        intro r
        induction r using Finset.induction_on with
        | empty => ext ⟨x₀⟩; rfl
        | insert a r _ ih =>
          rw [Finset.inf_insert, Finset.image_insert, Finset.inf_insert, ih]
          ext ⟨x₀⟩; rfl
      exact hAux t
    rw [hinf]
    exact (isAffineOpen_uliftOpens_iff.{u, 0}).mpr (hU₀ t₀ (ht.image _))
  have hcover : (⨆ i : ULift.{u} s, U i) = ⊤ := top_unique fun ⟨x₀⟩ _ ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover₀.symm ▸ Opens.mem_top x₀)
    exact Opens.mem_iSup.mpr ⟨ULift.up i, hi⟩
  let G := uliftOpensInvFunctor.{u, 0} X₀.carrier
  have hG : ∀ (n : ℕ) (a : Fin (n + 1) → ULift.{u} s),
      IsIso (piComparison G fun j ↦ U (a j)) := fun n a ↦ by
    have hle : uliftOpens.{u, 0} X₀ (∏ᶜ fun j ↦ G.obj (U (a j))) ≤ ∏ᶜ fun j ↦ U (a j) :=
      (Pi.lift fun j ↦ homOfLE ((uliftOpens.{u, 0} X₀).monotone
        (Pi.π (fun k ↦ G.obj (U (a k))) j).le)).le
    exact ⟨⟨homOfLE ((uliftOpens.{u, 0} X₀).symm.monotone hle),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  let F := AddCommGrpCat.uliftFunctor.{u, 0}
  have _ : F.PreservesHomology := inferInstance
  let P₀ (K₀ : _root_.SheafOfModules X₀.ringCatSheaf) :=
    ((SheafOfModules.toSheaf X₀.ringCatSheaf).obj K₀).obj
  let eC (K₀ : _root_.SheafOfModules X₀.ringCatSheaf) :
      (cechComplexFunctor U).obj
          ((SheafOfModules.toSheaf (uliftScheme.{u, 0} X₀).ringCatSheaf).obj
            ((uliftSchemeMod.{u} X₀).obj K₀)).obj ≅
        (F.mapHomologicalComplex _).obj ((cechComplexFunctor U₀).obj (P₀ K₀)) :=
    (cechComplexFunctor U).mapIso (uliftModPresheafIso.{u} X₀ K₀) ≪≫
      (TauCeti.CategoryTheory.cechComplexCompIso G U (P₀ K₀ ⋙ F) hG).symm ≪≫
      cechComplexReindexIso Equiv.ulift U₀ (P₀ K₀ ⋙ F) ≪≫
      ((TauCeti.CategoryTheory.cechComplexFunctorMapIso U₀ F).app (P₀ K₀)).symm
  let cechIso (K₀ : _root_.SheafOfModules X₀.ringCatSheaf) [K₀.IsQuasicoherent]
      [((uliftSchemeMod.{u} X₀).obj K₀).IsQuasicoherent] :
      AddCommGrpCat.of (Cohomology ((uliftSchemeMod.{u} X₀).obj K₀) q) ≅
        F.obj (AddCommGrpCat.of (Cohomology K₀ q)) :=
    (homologyCechComplexIsoCohomology U hU hcover
        ((uliftSchemeMod.{u} X₀).obj K₀) q).symm ≪≫
      HomologicalComplex.homologyMapIso (eC K₀) q ≪≫
      (((cechComplexFunctor U₀).obj (P₀ K₀)).sc q).mapHomologyIso F ≪≫
      F.mapIso (homologyCechComplexIsoCohomology U₀ hU₀ hcover₀ K₀ q)
  have hnat : (cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
        ((uliftSchemeMod.{u} X₀).map φ₀) ≫
      (cechIso N₀).hom = (cechIso M₀).hom ≫ F.map ((cohomologyFunctor X₀ q).map φ₀) := by
    let α₀ : P₀ M₀ ⟶ P₀ N₀ := ((SheafOfModules.toSheaf X₀.ringCatSheaf).map φ₀).hom
    let α := ((SheafOfModules.toSheaf (uliftScheme.{u, 0} X₀).ringCatSheaf).map
      ((uliftSchemeMod.{u} X₀).map φ₀)).hom
    have hα : α ≫ (uliftModPresheafIso.{u} X₀ N₀).hom =
        (uliftModPresheafIso.{u} X₀ M₀).hom ≫
          Functor.whiskerLeft G.op (Functor.whiskerRight α₀ F) := by ext _ ⟨_⟩; rfl
    have heC : (cechComplexFunctor U).map α ≫ (eC N₀).hom =
        (eC M₀).hom ≫ (F.mapHomologicalComplex _).map ((cechComplexFunctor U₀).map α₀) := by
      let c1M := (cechComplexFunctor U).map (uliftModPresheafIso.{u} X₀ M₀).hom
      let c1N := (cechComplexFunctor U).map (uliftModPresheafIso.{u} X₀ N₀).hom
      let i2M := TauCeti.CategoryTheory.cechComplexCompIso G U (P₀ M₀ ⋙ F) hG
      let i2N := TauCeti.CategoryTheory.cechComplexCompIso G U (P₀ N₀ ⋙ F) hG
      have hC1 : (cechComplexFunctor U).map α ≫ c1N =
          c1M ≫ (cechComplexFunctor U).map (Functor.whiskerLeft G.op (Functor.whiskerRight α₀ F)) :=
        ((cechComplexFunctor U).map_comp _ _).symm.trans
          ((congrArg (cechComplexFunctor U).map hα).trans ((cechComplexFunctor U).map_comp _ _))
      have hC2 := TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom
        G U (P₀ M₀ ⋙ F) hG (Functor.whiskerRight α₀ F)
      have hC2' : (cechComplexFunctor U).map
          (Functor.whiskerLeft G.op (Functor.whiskerRight α₀ F)) ≫ i2N.inv =
          i2M.inv ≫ (cechComplexFunctor (fun i ↦ G.obj (U i))).map (Functor.whiskerRight α₀ F) :=
        (Iso.comp_inv_eq i2N).mpr
          ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq i2M).mpr hC2)).symm
      have hC3 := cechComplexReindexIso_naturality Equiv.ulift U₀ (Functor.whiskerRight α₀ F)
      have hC4 := (TauCeti.CategoryTheory.cechComplexFunctorMapIso U₀ F).inv.naturality α₀
      exact comp_paste4 hC1 hC2' hC3 hC4
    have hTop := homologyMap_comp_homologyCechComplexIsoCohomology_hom U hU hcover
      ((uliftSchemeMod.{u} X₀).map φ₀) q
    have hBot := congrArg F.map
      (homologyMap_comp_homologyCechComplexIsoCohomology_hom U₀ hU₀ hcover₀ φ₀ q)
    simp only [Functor.map_comp] at hBot
    have hHomCmp := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ q).map ((cechComplexFunctor U₀).map α₀)) F
    have hHeC : HomologicalComplex.homologyMap ((cechComplexFunctor U).map α) q ≫
          HomologicalComplex.homologyMap (eC N₀).hom q =
        HomologicalComplex.homologyMap (eC M₀).hom q ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex _).map ((cechComplexFunctor U₀).map α₀)) q := by
      rw [← HomologicalComplex.homologyMap_comp, heC, HomologicalComplex.homologyMap_comp]
    let iM := homologyCechComplexIsoCohomology U hU hcover
      ((uliftSchemeMod.{u} X₀).obj M₀) q
    let iN := homologyCechComplexIsoCohomology U hU hcover
      ((uliftSchemeMod.{u} X₀).obj N₀) q
    have hTop' : (cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
          ((uliftSchemeMod.{u} X₀).map φ₀) ≫ iN.inv =
        iM.inv ≫ HomologicalComplex.homologyMap ((cechComplexFunctor U).map α) q :=
      (Iso.comp_inv_eq iN).mpr ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq iM).mpr hTop)).symm
    exact comp_paste4 hTop' hHeC hHomCmp hBot
  have hF_inj : Function.Injective (F.map ((cohomologyFunctor X₀ q).map φ₀)) ↔
      Function.Injective ((cohomologyFunctor X₀ q).map φ₀) :=
    ⟨fun h a b hab ↦ congrArg ULift.down (h (ULift.ext hab)),
     fun h ⟨a⟩ ⟨b⟩ hab ↦ ULift.ext (h (congrArg ULift.down hab))⟩
  rw [← hF_inj]
  have hIsoM := ConcreteCategory.bijective_of_isIso (cechIso M₀).hom
  have hIsoN := ConcreteCategory.bijective_of_isIso (cechIso N₀).hom
  constructor
  · intro h x y hxy
    have h1 : (cechIso N₀).hom ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
          ((uliftSchemeMod.{u} X₀).map φ₀) ((cechIso M₀).inv x)) =
        F.map ((cohomologyFunctor X₀ q).map φ₀) ((cechIso M₀).hom ((cechIso M₀).inv x)) :=
      ConcreteCategory.congr_hom hnat ((cechIso M₀).inv x)
    have h2 : (cechIso N₀).hom ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
          ((uliftSchemeMod.{u} X₀).map φ₀) ((cechIso M₀).inv y)) =
        F.map ((cohomologyFunctor X₀ q).map φ₀) ((cechIso M₀).hom ((cechIso M₀).inv y)) :=
      ConcreteCategory.congr_hom hnat ((cechIso M₀).inv y)
    have hx := Iso.inv_hom_id_apply (cechIso M₀) x
    have hy := Iso.inv_hom_id_apply (cechIso M₀) y
    have h1' := h1.trans (congrArg (F.map ((cohomologyFunctor X₀ q).map φ₀)) hx)
    have h2' := h2.trans (congrArg (F.map ((cohomologyFunctor X₀ q).map φ₀)) hy)
    have hInv := h (hIsoN.1 (h1'.trans (hxy.trans h2'.symm)))
    exact hx.symm.trans ((congrArg (cechIso M₀).hom hInv).trans hy)
  · intro h x y hxy
    have h1 : (cechIso N₀).hom ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
          ((uliftSchemeMod.{u} X₀).map φ₀) x) =
        F.map ((cohomologyFunctor X₀ q).map φ₀) ((cechIso M₀).hom x) :=
      ConcreteCategory.congr_hom hnat x
    have h2 : (cechIso N₀).hom ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
          ((uliftSchemeMod.{u} X₀).map φ₀) y) =
        F.map ((cohomologyFunctor X₀ q).map φ₀) ((cechIso M₀).hom y) :=
      ConcreteCategory.congr_hom hnat y
    exact hIsoM.1 (h (h1.symm.trans ((congrArg (cechIso N₀).hom hxy).trans h2)))

end CechTransfer

/-! ### Section 3: Main Universe-Transfer and Universe-Polymorphic Theorems -/

section MainTheorems

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `Proj H.quotientGrading` is projective over `K` for every homogeneous ideal `H` in
`K[X₀, …, Xₙ]`. -/
private lemma isProjectiveOver_projQuotient {K : Type*} [Field K] {n : ℕ}
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    (Proj H.quotientGrading).IsProjectiveOver K := by
  let b := Pi.basisFun K (Fin (n + 1))
  let eSym := _root_.SymmetricAlgebra.equivMvPolynomial b
  have hGr : ∀ d : ℕ, Submodule.map eSym.toLinearMap
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) d) =
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d :=
    fun d ↦ TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial K _ b d
  let φ : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) →+*ᵍ
      H.quotientGrading :=
    { toRingHom := (Ideal.Quotient.mk H.toIdeal).comp eSym.toRingHom
      map_mem := fun {d x} hx ↦ by
        have hmem : eSym x ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d :=
          hGr d ▸ Submodule.mem_map_of_mem hx
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ H.toIdeal hmem }
  have hφ_surj : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp eSym.surjective
  have hf : HomogeneousIdeal.irrelevant H.quotientGrading ≤
      (HomogeneousIdeal.irrelevant _).map φ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let ι := Proj.map φ hf
  have _ : IsClosedImmersion ι := Proj.isClosedImmersion_map φ hf hφ_surj
  have _ : ι.IsOver (Spec (.of K)) := ⟨by
    rw [H.over_proj_quotientGrading]
    change ι ≫ TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K) = _
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (by
      change Ideal.Quotient.mk H.toIdeal (eSym (algebraMap K _ r)) = algebraMap K _ r
      rw [AlgEquiv.commutes]; rfl)⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion K ι

/-- Transfer Kollár injectivity from `ℂ : Type 0` to `uliftScheme X₀` for a projective
`K₀`-scheme `X₀ : Scheme.{0}` (where `K₀ ≃+* K` is a subfield of `ℂ`). -/
private lemma kollar_injectivity_uliftScheme_of_complex {d : ℕ}
    {K₀ : Type 0} [Field K₀] [CharZero K₀] {K : Type u} [Field K] (eK : K₀ ≃+* K)
    (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of K₀))] [X₀.IsProjectiveOver K₀]
    (hsmLift :
      let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of K)) := uliftSchemeOver eK X₀
      SmoothOfRelativeDimension d (uliftScheme.{u, 0} X₀ ↘ Spec (.of K)))
    (M' : InvertibleSheaf (uliftScheme.{u, 0} X₀))
    (hM' : ∃ r : ℕ, 0 < r ∧ (M'.npow r).IsGloballyGenerated)
    (D' : (uliftScheme.{u, 0} X₀).IdealSheafData) (hD' : D'.IsEffectiveCartier)
    (m : ℕ) (hm : 0 < m)
    (hM'D' : LineBundleClass.mk hD'.toInvertibleSheaf = (LineBundleClass.mk M')⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
      (M₀ : InvertibleSheaf X), (∃ r : ℕ, 0 < r ∧ (M₀.npow r).IsGloballyGenerated) →
      ∀ (D₀ : X.IdealSheafData) (hD₀ : D₀.IsEffectiveCartier) (m₀ : ℕ), 0 < m₀ →
      LineBundleClass.mk hD₀.toInvertibleSheaf = (LineBundleClass.mk M₀)⁻¹ ^ m₀ →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
      Function.Injective ((cohomologyFunctor X q).map
        (D₀.effectiveCartierTensorComplex
          ((canonicalSheaf ℂ X).obj ⊗ (M₀.tensorProduct hD₀.toInvertibleSheaf.dual).obj)).f)) :
    let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of K)) := uliftSchemeOver eK X₀
    let +zeta _ := SmoothOfRelativeDimension.smooth d (uliftScheme.{u, 0} X₀ ↘ Spec (.of K))
    Function.Injective ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
      (D'.effectiveCartierTensorComplex
        ((canonicalSheaf K (uliftScheme.{u, 0} X₀)).obj ⊗
          (M'.tensorProduct hD'.toInvertibleSheaf.dual).obj)).f) := by
  let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of K)) := uliftSchemeOver eK X₀
  have _ : SmoothOfRelativeDimension d (uliftScheme.{u, 0} X₀ ↘ Spec (.of K)) := hsmLift
  let _ := SmoothOfRelativeDimension.smooth d (uliftScheme.{u, 0} X₀ ↘ Spec (.of K))
  have hsm₀ : SmoothOfRelativeDimension d (X₀ ↘ Spec (.of K₀)) :=
    smoothOfRelativeDimension_of_uliftScheme eK X₀ hsmLift
  let _ := SmoothOfRelativeDimension.smooth d (X₀ ↘ Spec (.of K₀))
  have _ : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace (X₀ ↘ Spec (.of K₀))
  have _ : IsSeparated (terminal.from X₀) := by
    rw [← terminal.comp_from (X₀ ↘ Spec (.of K₀))]; infer_instance
  have _ : IsAffineHom (pullback.diagonal (terminal.from X₀)) := inferInstance
  let M₀ : InvertibleSheaf X₀ := shrinkInvertibleSheaf M'
  let D₀ : X₀.IdealSheafData := downIdealSheaf D'
  have hD₀ : D₀.IsEffectiveCartier := isEffectiveCartier_downIdealSheaf hD'
  have eD'Obj : (uliftInvertibleSheaf.{u} hD₀.toInvertibleSheaf).obj ≅ hD'.toInvertibleSheaf.obj :=
    (uliftSchemeMod.{u} X₀).mapIso (eqToIso hD₀.toInvertibleSheaf_obj) ≪≫
      uliftModIdealIso.{u} D' ≪≫ (eqToIso hD'.toInvertibleSheaf_obj).symm
  have hM'Eq : LineBundleClass.mk (uliftInvertibleSheaf.{u} M₀) = LineBundleClass.mk M' :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨uliftShrinkInvertibleSheafIso.{u} M'⟩
  have hM₀ : ∃ r : ℕ, 0 < r ∧ (M₀.npow r).IsGloballyGenerated := by
    obtain ⟨r, hr, hgen'⟩ := hM'
    refine ⟨r, hr, (isGloballyGenerated_uliftInvertibleSheaf_iff.{u} (M₀.npow r)).mp ?_⟩
    have hMk : LineBundleClass.mk ((uliftInvertibleSheaf.{u} M₀).npow r) =
        LineBundleClass.mk (M'.npow r) := by
      rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, hM'Eq]
    obtain ⟨hIso⟩ := LineBundleClass.mk_eq_mk_iff.mp hMk
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso
      (uliftInvertibleSheafNpowIso.{u} M₀ r ≪≫ hIso)).mpr hgen'
  have hM₀D₀ : LineBundleClass.mk hD₀.toInvertibleSheaf = (LineBundleClass.mk M₀)⁻¹ ^ m := by
    have hD'Iso : LineBundleClass.mk (uliftInvertibleSheaf.{u} hD₀.toInvertibleSheaf) =
        LineBundleClass.mk hD'.toInvertibleSheaf :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨eD'Obj⟩
    have hRHS : LineBundleClass.mk (uliftInvertibleSheaf.{u} (M₀.dual.npow m)) =
        (LineBundleClass.mk (uliftInvertibleSheaf.{u} M₀))⁻¹ ^ m := by
      rw [lineBundleClass_uliftInvertibleSheaf_npow, lineBundleClass_uliftInvertibleSheaf_dual]
    have hLHS : LineBundleClass.mk (M₀.dual.npow m) = (LineBundleClass.mk M₀)⁻¹ ^ m := by
      rw [InvertibleSheaf.mk_npow, ← LineBundleClass.inv_mk]
    rw [← hLHS]
    exact lineBundleClass_eq_of_uliftInvertibleSheaf.{u} (hD'Iso.trans (hM'D'.trans
      ((congrArg (fun x ↦ x⁻¹ ^ m) hM'Eq.symm).trans hRHS.symm)))
  have hDom₀ : ∃ (m₀ : ℕ) (J₀ : X₀.IdealSheafData) (hJ₀ : J₀.IsEffectiveCartier),
      0 < m₀ ∧
        LineBundleClass.mk hD₀.toInvertibleSheaf * LineBundleClass.mk hJ₀.toInvertibleSheaf =
          (LineBundleClass.mk M₀)⁻¹ ^ m₀ :=
    ⟨m, ⊤, Scheme.IdealSheafData.isEffectiveCartier_top X₀, hm, by
      rw [hM₀D₀, LineBundleClass.mk_toInvertibleSheaf_top, mul_one]⟩
  have hInj₀ := kollar_injectivity_of_complex K₀ M₀ hM₀ D₀ hD₀ hDom₀ q hC
  let F₀ : X₀.Modules :=
    (canonicalSheaf K₀ X₀).obj ⊗ (M₀.tensorProduct hD₀.toInvertibleSheaf.dual).obj
  let F : (uliftScheme.{u, 0} X₀).Modules :=
    (canonicalSheaf K (uliftScheme.{u, 0} X₀)).obj ⊗
      (M'.tensorProduct hD'.toInvertibleSheaf.dual).obj
  have hMkMD : LineBundleClass.mk (uliftInvertibleSheaf.{u}
      (M₀.tensorProduct hD₀.toInvertibleSheaf.dual)) =
      LineBundleClass.mk (M'.tensorProduct hD'.toInvertibleSheaf.dual) := by
    rw [LineBundleClass.mk_eq_mk_iff.mpr ⟨uliftInvertibleSheafTensorIso.{u} _ _⟩,
      LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      lineBundleClass_uliftInvertibleSheaf_dual, ← LineBundleClass.inv_mk]
    congr 1
    exact congrArg Inv.inv (LineBundleClass.mk_eq_mk_iff.mpr ⟨eD'Obj⟩)
  let eF : ((uliftSchemeMod.{u} X₀).obj F₀ : (uliftScheme.{u, 0} X₀).Modules) ≅ F :=
    uliftModTensorIso.{u, 0} X₀.sheaf _ _ ≪≫
      (uliftModCanonicalSheafIso.{u} eK X₀ hsmLift ⊗ᵢ (LineBundleClass.mk_eq_mk_iff.mp hMkMD).some)
  have _ : ((uliftSchemeMod.{u} X₀).obj
      (D₀.effectiveCartierTensorComplex F₀).X₁).IsQuasicoherent := by
    obtain ⟨e₁, _, _⟩ := uliftMod_effectiveCartierTensorComplex_sq.{u} D' F₀
    have _ : ((uliftSchemeMod.{u} X₀).obj F₀).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (uliftScheme.{u, 0} X₀).ringCatSheaf).prop_of_iso eF.symm
        inferInstance
    have _ : ((D'.effectiveCartierTensorComplex
        ((uliftSchemeMod.{u} X₀).obj F₀)).X₁).IsQuasicoherent :=
      (D'.effectiveCartierTensorComplex_X₁ _).symm ▸ inferInstance
    exact (SheafOfModules.isQuasicoherent (uliftScheme.{u, 0} X₀).ringCatSheaf).prop_of_iso e₁.symm
      inferInstance
  have _ : ((uliftSchemeMod.{u} X₀).obj
      (D₀.effectiveCartierTensorComplex F₀).X₂).IsQuasicoherent := by
    obtain ⟨_, e₂, _⟩ := uliftMod_effectiveCartierTensorComplex_sq.{u} D' F₀
    have _ : ((uliftSchemeMod.{u} X₀).obj F₀).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (uliftScheme.{u, 0} X₀).ringCatSheaf).prop_of_iso eF.symm
        inferInstance
    have _ : ((D'.effectiveCartierTensorComplex
        ((uliftSchemeMod.{u} X₀).obj F₀)).X₂).IsQuasicoherent :=
      (D'.effectiveCartierTensorComplex_X₂ _).symm ▸ inferInstance
    exact (SheafOfModules.isQuasicoherent (uliftScheme.{u, 0} X₀).ringCatSheaf).prop_of_iso e₂.symm
      inferInstance
  have _ : (D₀.effectiveCartierTensorComplex F₀).X₁.IsQuasicoherent :=
    (D₀.effectiveCartierTensorComplex_X₁ F₀).symm ▸ inferInstance
  have _ : (D₀.effectiveCartierTensorComplex F₀).X₂.IsQuasicoherent :=
    (D₀.effectiveCartierTensorComplex_X₂ F₀).symm ▸ inferInstance
  have hInjLift₀ : Function.Injective ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
      ((uliftSchemeMod.{u} X₀).map (D₀.effectiveCartierTensorComplex F₀).f)) :=
    (injective_cohomologyMap_uliftMod_iff.{u} (D₀.effectiveCartierTensorComplex F₀).f q).mpr hInj₀
  obtain ⟨e₁, e₂, hsq⟩ := uliftMod_effectiveCartierTensorComplex_sq.{u} D' F₀
  have hInjLiftF₀ : Function.Injective ((cohomologyFunctor (uliftScheme.{u, 0} X₀) q).map
      (D'.effectiveCartierTensorComplex
        ((uliftSchemeMod.{u} X₀).obj F₀)).f) := by
    let Hq := cohomologyFunctor (uliftScheme.{u, 0} X₀) q
    have hL : Function.Injective (Hq.map
        (e₁.hom ≫ (D'.effectiveCartierTensorComplex
          ((uliftSchemeMod.{u} X₀).obj F₀)).f)) := by
      rw [← hsq, Functor.map_comp]
      intro a b hab
      exact hInjLift₀ ((ConcreteCategory.bijective_of_isIso (Hq.map e₂.hom)).1 hab)
    intro a b hab
    have hEq : Hq.map (e₁.hom ≫ (D'.effectiveCartierTensorComplex
            ((uliftSchemeMod.{u} X₀).obj F₀)).f) (Hq.map e₁.inv a) =
        Hq.map (e₁.hom ≫ (D'.effectiveCartierTensorComplex
            ((uliftSchemeMod.{u} X₀).obj F₀)).f) (Hq.map e₁.inv b) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.inv_hom_id_assoc,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.inv_hom_id_assoc]
      exact hab
    exact (ConcreteCategory.bijective_of_isIso (Hq.map e₁.inv)).1 (hL hEq)
  exact injective_cohomologyMap_effectiveCartierTensorComplex_of_iso D' eF.symm q hInjLiftF₀

/-- Pulling back a globally generated `r`-th power `L^r` gives a globally generated `r`-th power
`(f^* L)^r`. -/
private lemma isGloballyGenerated_npow_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {L : InvertibleSheaf Y} {r : ℕ} (h : (L.npow r).IsGloballyGenerated) :
    (((InvertibleSheaf.pullback f).obj L).npow r).IsGloballyGenerated := by
  have hPull : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (L.npow r)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback f).obj L).npow r) := by
    rw [InvertibleSheaf.mk_npow, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply, map_pow]
  obtain ⟨ePull⟩ := LineBundleClass.mk_eq_mk_iff.mp hPull
  exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso ePull).mp
    (isGloballyGenerated_pullback f h)

/-- Pulling back a relation `[D] = [M]⁻¹ ^ m` along a flat morphism preserves it. -/
private lemma pullback_mk_toInvertibleSheaf_eq_inv_pow {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    {M : InvertibleSheaf Y} {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier) (m : ℕ)
    (hMD : LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m) :
    LineBundleClass.mk (hD.comap f).toInvertibleSheaf =
      (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj M))⁻¹ ^ m := by
  rw [← hD.pullback_mk_toInvertibleSheaf (hD.comap f), hMD, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.pullbackHom_apply, map_pow, map_inv, LineBundleClass.pullbackHom_apply]

/-- Transfer Kollár injectivity from `ℂ : Type 0` to any smooth projective `K`-scheme `Z`
isomorphic over `K` to `uliftScheme X₀` for a projective `K₀`-scheme `X₀ : Scheme.{0}`. -/
private lemma kollar_injectivity_of_uliftSchemeIso {d : ℕ}
    {K₀ : Type 0} [Field K₀] [CharZero K₀] {K : Type u} [Field K] (eK : K₀ ≃+* K)
    (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of K₀))] [X₀.IsProjectiveOver K₀]
    (Z : Scheme.{u}) [Scheme.Over Z (Spec (.of K))]
    [SmoothOfRelativeDimension d (Z ↘ Spec (.of K))] [Z.IsProjectiveOver K]
    (φIso : uliftScheme.{u, 0} X₀ ≅ Z)
    (hφOver :
      let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of K)) := uliftSchemeOver eK X₀
      φIso.hom ≫ (Z ↘ Spec (.of K)) = (uliftScheme.{u, 0} X₀ ↘ Spec (.of K)))
    (M_K : InvertibleSheaf Z) (hM_K : ∃ r : ℕ, 0 < r ∧ (M_K.npow r).IsGloballyGenerated)
    (D_K : Z.IdealSheafData) (hD_K : D_K.IsEffectiveCartier) (m : ℕ) (hm : 0 < m)
    (hMD_K : LineBundleClass.mk hD_K.toInvertibleSheaf = (LineBundleClass.mk M_K)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
      (M₀ : InvertibleSheaf X), (∃ r : ℕ, 0 < r ∧ (M₀.npow r).IsGloballyGenerated) →
      ∀ (D₀ : X.IdealSheafData) (hD₀ : D₀.IsEffectiveCartier) (m₀ : ℕ), 0 < m₀ →
      LineBundleClass.mk hD₀.toInvertibleSheaf = (LineBundleClass.mk M₀)⁻¹ ^ m₀ →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
      Function.Injective ((cohomologyFunctor X q).map
        (D₀.effectiveCartierTensorComplex
          ((canonicalSheaf ℂ X).obj ⊗ (M₀.tensorProduct hD₀.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (Z ↘ Spec (.of K))
    Function.Injective ((cohomologyFunctor Z q).map
      (D_K.effectiveCartierTensorComplex
        ((canonicalSheaf K Z).obj ⊗ (M_K.tensorProduct hD_K.toInvertibleSheaf.dual).obj)).f) := by
  let _ := SmoothOfRelativeDimension.smooth d (Z ↘ Spec (.of K))
  let _ : Scheme.Over (uliftScheme.{u, 0} X₀) (Spec (.of K)) := uliftSchemeOver eK X₀
  let _ : Algebra K K := Algebra.id K
  have hSpecId : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) :=
    Spec.map_id (.of K)
  have _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [hSpecId]; infer_instance
  have hpbIso : IsPullback φIso.hom (uliftScheme.{u, 0} X₀ ↘ Spec (.of K)) (Z ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [hSpecId, Category.comp_id]
    exact hφOver
  have hsmLift : SmoothOfRelativeDimension d (uliftScheme.{u, 0} X₀ ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hpbIso inferInstance
  let _ := SmoothOfRelativeDimension.smooth d (uliftScheme.{u, 0} X₀ ↘ Spec (.of K))
  let M' : InvertibleSheaf (uliftScheme.{u, 0} X₀) := (InvertibleSheaf.pullback φIso.hom).obj M_K
  let D' : (uliftScheme.{u, 0} X₀).IdealSheafData := D_K.comap φIso.hom
  have hD' : D'.IsEffectiveCartier := hD_K.comap φIso.hom
  have hM' : ∃ r : ℕ, 0 < r ∧ (M'.npow r).IsGloballyGenerated :=
    let ⟨r, hr, hgen⟩ := hM_K
    ⟨r, hr, isGloballyGenerated_npow_pullback φIso.hom hgen⟩
  have hM'D' : LineBundleClass.mk hD'.toInvertibleSheaf = (LineBundleClass.mk M')⁻¹ ^ m :=
    pullback_mk_toInvertibleSheaf_eq_inv_pow φIso.hom hD_K m hMD_K
  have hInjLift := kollar_injectivity_uliftScheme_of_complex (d := d) eK X₀ hsmLift M' hM' D' hD'
    m hm hM'D' q hC
  exact (kollar_injectivity_of_fieldEmbedding (d := d) hpbIso M_K D_K hD_K q).mpr hInjLift

/-- Kollár injectivity for `Proj H_K.quotientGrading` over a field `K ≃+* K₀` with `K₀ : Type 0`
of characteristic zero, transferred from `ℂ : Type 0`. -/
private lemma kollar_injectivity_projQuotient_of_ringEquiv {d : ℕ}
    {K₀ : Type 0} [Field K₀] [CharZero K₀] {K : Type u} [Field K] (eK : K₀ ≃+* K) {n : ℕ}
    (H_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    [SmoothOfRelativeDimension d (Proj H_K.quotientGrading ↘ Spec (.of K))]
    (M_K : InvertibleSheaf (Proj H_K.quotientGrading))
    (hM_K : ∃ r : ℕ, 0 < r ∧ (M_K.npow r).IsGloballyGenerated)
    (D_K : (Proj H_K.quotientGrading).IdealSheafData) (hD_K : D_K.IsEffectiveCartier)
    (m : ℕ) (hm : 0 < m)
    (hMD_K : LineBundleClass.mk hD_K.toInvertibleSheaf = (LineBundleClass.mk M_K)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (X₀ ↘ Spec (.of ℂ))] [X₀.IsProjectiveOver ℂ]
      (M₀ : InvertibleSheaf X₀), (∃ r : ℕ, 0 < r ∧ (M₀.npow r).IsGloballyGenerated) →
      ∀ (D₀ : X₀.IdealSheafData) (hD₀ : D₀.IsEffectiveCartier) (m₀ : ℕ), 0 < m₀ →
      LineBundleClass.mk hD₀.toInvertibleSheaf = (LineBundleClass.mk M₀)⁻¹ ^ m₀ →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X₀ ↘ Spec (.of ℂ))
      Function.Injective ((cohomologyFunctor X₀ q).map
        (D₀.effectiveCartierTensorComplex
          ((canonicalSheaf ℂ X₀).obj ⊗ (M₀.tensorProduct hD₀.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (Proj H_K.quotientGrading ↘ Spec (.of K))
    Function.Injective ((cohomologyFunctor (Proj H_K.quotientGrading) q).map
      (D_K.effectiveCartierTensorComplex
        ((canonicalSheaf K (Proj H_K.quotientGrading)).obj ⊗
          (M_K.tensorProduct hD_K.toInvertibleSheaf.dual).obj)).f) := by
  have _ : (Proj H_K.quotientGrading).IsProjectiveOver K := isProjectiveOver_projQuotient H_K
  let H₀ := comapHomIdeal eK H_K
  have _ : (Proj H₀.quotientGrading).IsProjectiveOver K₀ := isProjectiveOver_projQuotient H₀
  obtain ⟨φIso, hφOver⟩ := uliftProjQuotientIso eK H_K
  exact kollar_injectivity_of_uliftSchemeIso (d := d) eK (Proj H₀.quotientGrading)
    (Proj H_K.quotientGrading) φIso hφOver M_K hM_K D_K hD_K m hm hMD_K q hC

/-- **Universe transfer of Kollár's injectivity theorem from `ℂ : Type 0` to `ULift.{u} ℂ`**:
assuming Kollár injectivity for smooth projective `ℂ`-schemes in `Type 0` and divisors
`D ∈ |m M|`, the same statement holds for smooth projective `ULift.{u} ℂ`-schemes in `Type u`. -/
theorem kollar_injectivity_uliftComplex_of_complex {d : ℕ}
    (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of (ULift.{u} ℂ)))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of (ULift.{u} ℂ)))]
    [Y.IsProjectiveOver (ULift.{u} ℂ)]
    (M : InvertibleSheaf Y) (hM : ∃ r : ℕ, 0 < r ∧ (M.npow r).IsGloballyGenerated)
    (D : Y.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ) (hm : 0 < m)
    (hMD : LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (X₀ : Scheme.{0}) [Scheme.Over X₀ (Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (X₀ ↘ Spec (.of ℂ))] [X₀.IsProjectiveOver ℂ]
      (M₀ : InvertibleSheaf X₀), (∃ r : ℕ, 0 < r ∧ (M₀.npow r).IsGloballyGenerated) →
      ∀ (D₀ : X₀.IdealSheafData) (hD₀ : D₀.IsEffectiveCartier) (m₀ : ℕ), 0 < m₀ →
      LineBundleClass.mk hD₀.toInvertibleSheaf = (LineBundleClass.mk M₀)⁻¹ ^ m₀ →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X₀ ↘ Spec (.of ℂ))
      Function.Injective ((cohomologyFunctor X₀ q).map
        (D₀.effectiveCartierTensorComplex
          ((canonicalSheaf ℂ X₀).obj ⊗ (M₀.tensorProduct hD₀.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of (ULift.{u} ℂ)))
    Function.Injective ((cohomologyFunctor Y q).map
      (D.effectiveCartierTensorComplex
        ((canonicalSheaf (ULift.{u} ℂ) Y).obj ⊗
          (M.tensorProduct hD.toInvertibleSheaf.dual).obj)).f) := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of (ULift.{u} ℂ)))
  have _ : CharZero (ULift.{u} ℂ) :=
    ⟨fun a b h ↦ Nat.cast_injective (R := ℂ) (congrArg ULift.down h)⟩
  obtain ⟨K, _, n, H_K, g, M_K, D_K, hD_K, hpb, hSm_K, hM_K, ⟨eM_K⟩, hD_comap, hMD_K⟩ :=
    exists_countable_descent_of_isProjectiveOver (d := d) (ULift.{u} ℂ) M hM D hD m hMD
  have _ : SmoothOfRelativeDimension d (Proj H_K.quotientGrading ↘ Spec (.of K)) := hSm_K
  let _ := SmoothOfRelativeDimension.smooth d (Proj H_K.quotientGrading ↘ Spec (.of K))
  have _ : (Proj H_K.quotientGrading).IsProjectiveOver K := isProjectiveOver_projQuotient H_K
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K (ULift.{u} ℂ)))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Flat g := MorphismProperty.of_isPullback hpb.flip inferInstance
  let K₀ : Subfield ℂ := K.comap ULift.ringEquiv.symm.toRingHom
  let eK : K₀ ≃+* K :=
    { toFun := fun x ↦ ⟨ULift.up x.1, x.2⟩
      invFun := fun y ↦ ⟨y.1.down, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hInjZ := kollar_injectivity_projQuotient_of_ringEquiv (d := d) eK H_K M_K hM_K D_K hD_K
    m hm hMD_K q hC
  have hInjY' := (kollar_injectivity_of_fieldEmbedding (d := d) hpb M_K D_K hD_K q).mp hInjZ
  subst hD_comap
  have eF : ((canonicalSheaf (ULift.{u} ℂ) Y).obj ⊗
        (((InvertibleSheaf.pullback g).obj M_K).tensorProduct
          (hD_K.comap g).toInvertibleSheaf.dual).obj) ≅
      ((canonicalSheaf (ULift.{u} ℂ) Y).obj ⊗
        (M.tensorProduct (hD_K.comap g).toInvertibleSheaf.dual).obj) :=
    whiskerLeftIso _ ((SheafOfModules.isInvertible Y).ι.mapIso
      (InvertibleSheaf.tensorProductCongrLeft eM_K))
  exact injective_cohomologyMap_effectiveCartierTensorComplex_of_iso (D_K.comap g) eF.symm q hInjY'

/-- **Universe-polymorphic Lefschetz principle for Kollár's injectivity theorem**: Kollár
injectivity over `ℂ : Type 0` for smooth projective `ℂ`-schemes and divisors `D ∈ |m M|` implies
Kollár injectivity over every characteristic-zero field `k : Type u` (in any universe `u`) for all
dominated effective Cartier divisors `[I] * [J] = [L]⁻¹ ^ m`. -/
theorem kollar_injectivity_of_complex_univ (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (Y : Scheme.{0}) [Scheme.Over Y (Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (Y ↘ Spec (.of ℂ))] [Y.IsProjectiveOver ℂ]
      (M : InvertibleSheaf Y), (∃ r : ℕ, 0 < r ∧ (M.npow r).IsGloballyGenerated) →
      ∀ (D : Y.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ), 0 < m →
      LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of ℂ))
      Function.Injective ((cohomologyFunctor Y q).map
        (D.effectiveCartierTensorComplex
          ((canonicalSheaf ℂ Y).obj ⊗ (M.tensorProduct hD.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) :=
  kollar_injectivity_of_uliftComplex k L hL I hI hDom q
    (fun Y instOver instSm instProj M hM D hD m hm hMD ↦
      @kollar_injectivity_uliftComplex_of_complex d Y instOver instSm instProj M hM D hD m hm hMD
        q hC)

end MainTheorems

end AlgebraicGeometry.Kollar
