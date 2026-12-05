/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Topology.Category.TopCat.ULift
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

import Mathlib.Algebra.Module.ULift
import Mathlib.Topology.Category.TopCat.OpenNhds
import Mathlib.Topology.Sheaves.Sheafify
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Universe Lifting of Sheaves of Modules

This module constructs the universe-lifting functor
`uliftMod.{u, v} S₀ : SheafOfModules.{v} S₀ ⥤ SheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀)`
for any `X₀ : TopCat.{v}` and `S₀ : TopCat.Sheaf RingCat.{v} X₀` (together with the commutative-ring
specialization `uliftCommMod`), proves that `uliftMod` is fully faithful, provides the shrinking
descent `shrinkMod` for sheaves with `Small.{v}` sections, and establishes compatibility with
sheafification, tensor products, right unitors, and exterior powers.

## Main declarations

* `PaperLib.AlgebraicGeometry.Modules.uliftMod`: lifting functor on sheaves of modules.
* `PaperLib.AlgebraicGeometry.Modules.uliftCommMod`: specialization to sheaves of commutative rings.
* `PaperLib.AlgebraicGeometry.Modules.uliftModFullyFaithful`: full faithfulness of `uliftMod`.
* `PaperLib.AlgebraicGeometry.Modules.shrinkMod`: descent of sheaves with `Small.{v}` sections.
* `PaperLib.AlgebraicGeometry.Modules.uliftModSheafificationIso`: compatibility with sheafification.
* `PaperLib.AlgebraicGeometry.Modules.uliftModTensorIso`: compatibility with tensor products.
* `PaperLib.AlgebraicGeometry.Modules.uliftModExteriorPowerIso`: compatibility with `exteriorPower`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.Modules

section ModuleIsoHelpers

/-- Build an isomorphism of presheaves of modules from componentwise isomorphisms and
naturality of the forward maps. -/
@[expose] public def pshModIsoOfComponents.{w, u₁, u₂, u₃} {C : Type u₁} [Category.{u₂, u₁} C]
    {R : Cᵒᵖ ⥤ RingCat.{u₃}} {P Q : PresheafOfModules.{w} R}
    (e : ∀ U : Cᵒᵖ, P.obj U ≅ Q.obj U)
    (hnat : ∀ {U V : Cᵒᵖ} (i : U ⟶ V),
      P.map i ≫ (ModuleCat.restrictScalars (R.map i).hom).map (e V).hom =
        (e U).hom ≫ Q.map i) : P ≅ Q where
  hom := { app := fun U ↦ (e U).hom, naturality := fun i ↦ hnat i }
  inv := { app := fun U ↦ (e U).inv
           naturality := fun {U V} i ↦ by
             rw [← Category.id_comp (Q.map i ≫ _), ← (e U).inv_hom_id, Category.assoc,
               ← Category.assoc (e U).hom, ← hnat i, Category.assoc,
               ← (ModuleCat.restrictScalars (R.map i).hom).map_comp, (e V).hom_inv_id,
               (ModuleCat.restrictScalars (R.map i).hom).map_id, Category.comp_id] }
  hom_inv_id := PresheafOfModules.hom_ext fun U ↦ (e U).hom_inv_id
  inv_hom_id := PresheafOfModules.hom_ext fun U ↦ (e U).inv_hom_id

/-- Forward component of `pshModIsoOfComponents`. -/
@[simp] public theorem pshModIsoOfComponents_hom_app.{w, u₁, u₂, u₃} {C : Type u₁}
    [Category.{u₂, u₁} C] {R : Cᵒᵖ ⥤ RingCat.{u₃}} {P Q : PresheafOfModules.{w} R}
    (e : ∀ U : Cᵒᵖ, P.obj U ≅ Q.obj U)
    (hnat : ∀ {U V : Cᵒᵖ} (i : U ⟶ V),
      P.map i ≫ (ModuleCat.restrictScalars (R.map i).hom).map (e V).hom =
        (e U).hom ≫ Q.map i) (U : Cᵒᵖ) :
    (pshModIsoOfComponents e hnat).hom.app U = (e U).hom := rfl

/-- Build an isomorphism of sheaves of modules from componentwise isomorphisms and naturality of
the forward maps. -/
@[expose] public def sheafModIsoOfComponents.{w, u₁, u₂, u₃} {C : Type u₁} [Category.{u₂, u₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u₃}} {M N : SheafOfModules.{w} R}
    (e : ∀ U : Cᵒᵖ, M.val.obj U ≅ N.val.obj U)
    (hnat : ∀ {U V : Cᵒᵖ} (i : U ⟶ V),
      M.val.map i ≫ (ModuleCat.restrictScalars (R.obj.map i).hom).map (e V).hom =
        (e U).hom ≫ N.val.map i) : M ≅ N :=
  let iso := pshModIsoOfComponents e hnat
  { hom := ⟨iso.hom⟩
    inv := ⟨iso.inv⟩
    hom_inv_id := SheafOfModules.hom_ext iso.hom_inv_id
    inv_hom_id := SheafOfModules.hom_ext iso.inv_hom_id }

/-- Forward component of `sheafModIsoOfComponents`. -/
@[simp] public theorem sheafModIsoOfComponents_hom_val_app.{w, u₁, u₂, u₃} {C : Type u₁}
    [Category.{u₂, u₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u₃}}
    {M N : SheafOfModules.{w} R} (e : ∀ U : Cᵒᵖ, M.val.obj U ≅ N.val.obj U)
    (hnat : ∀ {U V : Cᵒᵖ} (i : U ⟶ V),
      M.val.map i ≫ (ModuleCat.restrictScalars (R.obj.map i).hom).map (e V).hom =
        (e U).hom ≫ N.val.map i) (U : Cᵒᵖ) :
    (sheafModIsoOfComponents e hnat).hom.val.app U = (e U).hom := rfl

private def modVal.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    (M : SheafOfModules.{w} S) : PresheafOfModules.{w} S.obj := M.val

private def modValMap.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    {M N : SheafOfModules.{w} S} (f : M ⟶ N) : modVal M ⟶ modVal N := f.val

private def modSh.{w} {X : TopCat.{w}} (S : TopCat.Sheaf RingCat.{w} X) :
    PresheafOfModules.{w} S.obj ⥤ SheafOfModules.{w} S :=
  PresheafOfModules.sheafification (R := S) (𝟙 S.obj)

private def modTensorUnderlyingIso.{w} {X : TopCat.{w}} {S : TopCat.Sheaf CommRingCat.{w} X}
    (M N : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)) :
    M ⊗ N ≅ (modSh (TauCeti.SheafOfModules.ringCatSheaf S)).obj (modVal M ⊗ modVal N) :=
  M.tensorUnderlyingIso N

private def modSheafificationIso.{w} {X : TopCat.{w}} (S : TopCat.Sheaf RingCat.{w} X)
    (M : SheafOfModules.{w} S) : (modSh S).obj (modVal M) ≅ M :=
  TauCeti.SheafOfModules.sheafificationIso S M

private def modTensorUnitUnderlyingIso.{w} {X : TopCat.{w}} {S : TopCat.Sheaf CommRingCat.{w} X}
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)) :
    M ⊗ 𝟙_ (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)) ≅
      (modSh (TauCeti.SheafOfModules.ringCatSheaf S)).obj
        (modVal M ⊗ 𝟙_ (PresheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S).obj)) :=
  M.tensorUnderlyingIso (𝟙_ (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)))

private lemma modSheafificationIso_right_triangle.{w} {X : TopCat.{w}}
    (S : TopCat.Sheaf RingCat.{w} X) (M : SheafOfModules.{w} S) :
    (PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.app (modVal M) ≫
      modValMap (modSheafificationIso S M).hom = 𝟙 (modVal M) := by
  have h := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
    (R := S) (M := M) (𝟙 M.val)
  rw [(PresheafOfModules.sheafification (R := S) (𝟙 S.obj)).map_id, Category.id_comp] at h
  exact h

private lemma isIso_of_isIso_app.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    {M N : SheafOfModules.{w} S} (f : M ⟶ N)
    (hf : ∀ U : (Opens X)ᵒᵖ, IsIso ((modValMap f).app U)) : IsIso f := by
  let eVal : modVal M ≅ modVal N :=
    pshModIsoOfComponents (fun U ↦ @asIso _ _ _ _ ((modValMap f).app U) (hf U))
      (fun i ↦ (modValMap f).naturality i)
  have h1 : modValMap f ≫ eVal.inv = 𝟙 _ := PresheafOfModules.hom_ext fun U ↦ by
    change (modValMap f).app U ≫ (@asIso _ _ _ _ ((modValMap f).app U) (hf U)).inv = 𝟙 _
    exact @IsIso.hom_inv_id _ _ _ _ ((modValMap f).app U) (hf U)
  have h2 : eVal.inv ≫ modValMap f = 𝟙 _ := PresheafOfModules.hom_ext fun U ↦ by
    change (@asIso _ _ _ _ ((modValMap f).app U) (hf U)).inv ≫ (modValMap f).app U = 𝟙 _
    exact @IsIso.inv_hom_id _ _ _ _ ((modValMap f).app U) (hf U)
  exact ⟨⟨⟨eVal.inv⟩, SheafOfModules.hom_ext h1, SheafOfModules.hom_ext h2⟩⟩

private def resMod.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    (M : SheafOfModules.{w} S) {U V : Opens X} (i : V ⟶ U) (x : (modVal M).obj (op U)) :
    (modVal M).obj (op V) := (modVal M).map i.op x

private lemma resMod_add.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    (M : SheafOfModules.{w} S) {U V : Opens X} (i : V ⟶ U) (x y : (modVal M).obj (op U)) :
    resMod M i (x + y) = resMod M i x + resMod M i y :=
  map_add ((modVal M).map i.op).hom x y

private lemma resMod_smul.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    (M : SheafOfModules.{w} S) {U V : Opens X} (i : V ⟶ U) (r : S.obj.obj (op U))
    (x : (modVal M).obj (op U)) : resMod M i (r • x) = S.obj.map i.op r • resMod M i x :=
  (modVal M).map_smul i.op r x

private lemma resMod_comp.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    (M : SheafOfModules.{w} S) {U V W : Opens X} (i : V ⟶ U) (j : W ⟶ V)
    (x : (modVal M).obj (op U)) : resMod M j (resMod M i x) = resMod M (j ≫ i) x :=
  (PresheafOfModules.map_comp_apply (modVal M) i.op j.op x).symm

private lemma resMod_id.{w} {X : TopCat.{w}} {S : TopCat.Sheaf RingCat.{w} X}
    (M : SheafOfModules.{w} S) {U : Opens X} (x : (modVal M).obj (op U)) :
    resMod M (𝟙 U) x = x :=
  ConcreteCategory.congr_hom ((modVal M).map_id (op U)) x

end ModuleIsoHelpers

section ULiftTopAndSheaf

/-- Order isomorphism `Opens X₀ ≃o Opens (TopCat.uliftFunctor.{u, v}.obj X₀)`. -/
@[expose] public def uliftOpensEquiv.{u, v} (X₀ : TopCat.{v}) :
    Opens X₀ ≃o Opens (TopCat.uliftFunctor.{u, v}.obj X₀) where
  toFun U₀ := ⟨ULift.down ⁻¹' U₀.1, U₀.2.preimage continuous_uliftDown⟩
  invFun U := ⟨ULift.up ⁻¹' U.1, U.2.preimage continuous_uliftUp⟩
  left_inv _ := rfl
  right_inv _ := by ext ⟨x⟩; rfl
  map_rel_iff' := ⟨fun h x hx ↦ h (show ULift.up x ∈ _ from hx), fun h x hx ↦ h hx⟩

/-- Functor `Opens (TopCat.uliftFunctor.{u, v}.obj X₀) ⥤ Opens X₀` sending `U` to
`ULift.up ⁻¹' U`. -/
public abbrev uliftOpensInvFunctor.{u, v} (X₀ : TopCat.{v}) :
    Opens (TopCat.uliftFunctor.{u, v}.obj X₀) ⥤ Opens X₀ where
  obj U := (uliftOpensEquiv.{u, v} X₀).symm U
  map i := homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone i.le)

/-- The universe-lift functor `RingCat.{v} ⥤ RingCat.{max v u}` sending `R` to `ULift.{u, v} R`. -/
@[expose] public def ringCatULift.{u, v} : RingCat.{v} ⥤ RingCat.{max v u} where
  obj R := RingCat.of (ULift.{u, v} R)
  map f := RingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := by ext ⟨x⟩; rfl
  map_comp _ _ := by ext ⟨x⟩; rfl

/-- The universe-lift functor `CommRingCat.{v} ⥤ CommRingCat.{max v u}` sending `R` to
`ULift.{u, v} R`. -/
@[expose] public def commRingCatULift.{u, v} : CommRingCat.{v} ⥤ CommRingCat.{max v u} where
  obj R := CommRingCat.of (ULift.{u, v} R)
  map f := CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := by ext ⟨x⟩; rfl
  map_comp _ _ := by ext ⟨x⟩; rfl

/-- Pushing a `Type v`-valued sheaf on `X₀ : TopCat.{v}` forward to `ULift.{u, v} X₀` and
lifting its values to `Type (max v u)` yields a sheaf on `ULift.{u, v} X₀`. -/
public theorem isSheaf_uliftTypePresheaf.{u, v} {X₀ : TopCat.{v}} (F : (Opens X₀)ᵒᵖ ⥤ Type v)
    (hF : TopCat.Presheaf.IsSheaf F) :
    TopCat.Presheaf.IsSheaf
      ((uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ CategoryTheory.uliftFunctor.{u, v}) := by
  change Presheaf.IsSheaf _ _ at hF ⊢; rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  let e := uliftOpensEquiv.{u, v} X₀
  intro U S hS
  let S₀ : Sieve (e.symm U) :=
    { arrows := fun {V₀} f₀ ↦ S.arrows (homOfLE (e.le_symm_apply.mp f₀.le))
      downward_closed := fun hf₀ g₀ ↦ S.downward_closed hf₀ (homOfLE (e.monotone g₀.le)) }
  have hmem0 : ∀ (W : Opens _) (hW : W = e (e.symm W)) (g : W ⟶ U),
      S.arrows g → S₀.arrows (homOfLE (e.symm.monotone g.le)) := by
    intro W hW g hg; change S.arrows (homOfLE (e.le_symm_apply.mp (e.symm.monotone g.le)))
    have haux : ∀ (W' : Opens _) (_ : W' = W) (g' : W' ⟶ U), S.arrows g' := by
      rintro _ rfl g'; exact Subsingleton.elim g' g ▸ hg
    exact haux (e (e.symm W)) hW.symm _
  have hS₀ : S₀ ∈ Opens.grothendieckTopology X₀ (e.symm U) := fun x₀ hx₀ ↦ by
    obtain ⟨V, f, hf, hxV⟩ := hS (ULift.up x₀) hx₀
    exact ⟨e.symm V, homOfLE (e.symm.monotone f.le), hmem0 V (e.apply_symm_apply V).symm f hf, hxV⟩
  intro x hx
  let x₀ : Presieve.FamilyOfElements F S₀.arrows :=
    fun {_} f₀ hf₀ ↦ (x (homOfLE (e.le_symm_apply.mp f₀.le)) hf₀).down
  have hx₀ : x₀.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ _ ↦ congrArg ULift.down
    (hx (homOfLE (e.monotone g₁.le)) (homOfLE (e.monotone g₂.le)) hf₁ hf₂ (Subsingleton.elim _ _))
  obtain ⟨t₀, ht₀, huniq⟩ := hF S₀ hS₀ x₀ hx₀
  refine ⟨ULift.up t₀, fun {V} f hf ↦ ?_, fun y hy ↦ ULift.ext (huniq y.down fun {_} f₀ hf₀ ↦
    congrArg ULift.down (hy (homOfLE (e.le_symm_apply.mp f₀.le)) hf₀))⟩
  have hmem := hmem0 V (e.apply_symm_apply V).symm f hf
  have h1 := ht₀ (homOfLE (e.symm.monotone f.le)) hmem
  have haux : ∀ (W : Opens _) (hW : e.symm W = e.symm V) (g : W ⟶ U) (hg : S.arrows g),
      F.map (eqToHom hW.symm).op (x g hg).down = (x f hf).down := by
    intro W hW g hg; obtain rfl := e.symm.injective hW; cases Subsingleton.elim g f
    change F.map (𝟙 _) (x g hg).down = (x g hg).down; rw [F.map_id]; rfl
  have h2 := haux (e (e.symm V)) rfl (homOfLE (e.le_symm_apply.mp (e.symm.monotone f.le))) hmem
  change F.map (𝟙 _) (x _ hmem).down = (x f hf).down at h2; rw [F.map_id] at h2
  exact ULift.ext (h1.trans h2)

/-- Pushing a sheaf of rings on `X₀ : TopCat.{v}` forward to `ULift.{u, v} X₀` and lifting its
values to `RingCat.{max v u}` yields a sheaf on `ULift.{u, v} X₀`. -/
public theorem isSheaf_uliftRingPresheaf.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) :
    TopCat.Presheaf.IsSheaf
      ((uliftOpensInvFunctor.{u, v} X₀).op ⋙ S₀.obj ⋙ ringCatULift.{u, v}) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget RingCat.{max v u})]
  exact isSheaf_uliftTypePresheaf.{u, v} (S₀.obj ⋙ forget RingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget RingCat.{v}) _).mp S₀.property)

/-- Pushing a sheaf of commutative rings on `X₀ : TopCat.{v}` forward to `ULift.{u, v} X₀` and
lifting its values to `CommRingCat.{max v u}` yields a sheaf on `ULift.{u, v} X₀`. -/
public theorem isSheaf_uliftCommRingPresheaf.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀) :
    TopCat.Presheaf.IsSheaf
      ((uliftOpensInvFunctor.{u, v} X₀).op ⋙ S₀.obj ⋙ commRingCatULift.{u, v}) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{max v u})]
  exact isSheaf_uliftTypePresheaf.{u, v} (S₀.obj ⋙ forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{v}) _).mp S₀.property)

/-- Universe lift of a sheaf of rings on `X₀ : TopCat.{v}` to `TopCat.uliftFunctor.obj X₀`. -/
@[expose] public def uliftRingSheaf.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) :
    TopCat.Sheaf RingCat.{max v u} (TopCat.uliftFunctor.{u, v}.obj X₀) :=
  ⟨(uliftOpensInvFunctor.{u, v} X₀).op ⋙ S₀.obj ⋙ ringCatULift.{u, v},
    isSheaf_uliftRingPresheaf.{u, v} S₀⟩

/-- Universe lift of a sheaf of commutative rings on `X₀ : TopCat.{v}` to
`TopCat.uliftFunctor.obj X₀`. -/
@[expose] public def uliftCommRingSheaf.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀) :
    TopCat.Sheaf CommRingCat.{max v u} (TopCat.uliftFunctor.{u, v}.obj X₀) :=
  ⟨(uliftOpensInvFunctor.{u, v} X₀).op ⋙ S₀.obj ⋙ commRingCatULift.{u, v},
    isSheaf_uliftCommRingPresheaf.{u, v} S₀⟩

end ULiftTopAndSheaf

section ULiftModCore

/-- Universe-lifted module object at an open `U` of `TopCat.uliftFunctor.{u, v}.obj X₀`. -/
@[expose] public def uliftModObjAt.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀)
    (P₀ : PresheafOfModules.{v} S₀.obj) (U : (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ) :
    ModuleCat.{max v u} ((uliftRingSheaf.{u, v} S₀).obj.obj U) :=
  @ModuleCat.of ((uliftRingSheaf.{u, v} S₀).obj.obj U) _
    (ULift.{u, v} (P₀.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop)))) ULift.addCommGroup
    (inferInstanceAs (Module
      (ULift.{u, v} (S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))))
      (ULift.{u, v} (P₀.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))))))

/-- Lift a presheaf of `S₀`-modules on `X₀ : TopCat.{v}` to `TopCat.uliftFunctor.{u, v}.obj X₀`. -/
@[expose] public def uliftPshModObj.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀)
    (P₀ : PresheafOfModules.{v} S₀.obj) :
    PresheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀).obj where
  obj U := uliftModObjAt.{u, v} S₀ P₀ U
  map {U V} f :=
    let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U.unop) ⟶
        op ((uliftOpensEquiv.{u, v} X₀).symm V.unop) :=
      (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone f.unop.le)).op
    let M₁ := uliftModObjAt.{u, v} S₀ P₀ U
    let M₂ := uliftModObjAt.{u, v} S₀ P₀ V
    ModuleCat.ofHom (X := M₁)
      (Y := (ModuleCat.restrictScalars ((uliftRingSheaf.{u, v} S₀).obj.map f).hom).obj M₂)
      { toFun := fun m ↦ ULift.up (P₀.map f₀ m.down)
        map_add' := fun x y ↦ ULift.ext (map_add (P₀.map f₀).hom x.down y.down)
        map_smul' := fun r x ↦ ULift.ext (P₀.map_smul f₀ r.down x.down) }
  map_id U := by
    apply ModuleCat.hom_ext; ext ⟨m₀⟩
    exact ULift.ext (ConcreteCategory.congr_hom
      (P₀.map_id (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))) m₀)
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext; ext ⟨m₀⟩
    let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U.unop) ⟶
        op ((uliftOpensEquiv.{u, v} X₀).symm V.unop) :=
      (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone f.unop.le)).op
    let g₀ : op ((uliftOpensEquiv.{u, v} X₀).symm V.unop) ⟶
        op ((uliftOpensEquiv.{u, v} X₀).symm W.unop) :=
      (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone g.unop.le)).op
    exact ULift.ext (ConcreteCategory.congr_hom (P₀.map_comp f₀ g₀) m₀)

/-- Functor lifting presheaves of `S₀`-modules from `X₀ : TopCat.{v}` to
`TopCat.uliftFunctor.{u, v}.obj X₀`. -/
@[expose] public def uliftPshMod.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀) :
    PresheafOfModules.{v} S₀.obj ⥤
      PresheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀).obj where
  obj := uliftPshModObj.{u, v} S₀
  map {P₀ Q₀} φ :=
    { app U := ModuleCat.ofHom
        (X := (uliftPshModObj.{u, v} S₀ P₀).obj U)
        (Y := (uliftPshModObj.{u, v} S₀ Q₀).obj U)
        { toFun := fun m ↦
            ULift.up (φ.app (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop)) m.down)
          map_add' := fun x y ↦ ULift.ext (map_add (φ.app _).hom x.down y.down)
          map_smul' := fun r x ↦ by
            let U₀ := op ((uliftOpensEquiv.{u, v} X₀).symm U.unop)
            let r₀ : S₀.obj.obj U₀ := r.down
            exact ULift.ext (map_smul (φ.app U₀).hom r₀ x.down) }
      naturality {U V} f := by
        apply ModuleCat.hom_ext; ext ⟨m₀⟩
        let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U.unop) ⟶
            op ((uliftOpensEquiv.{u, v} X₀).symm V.unop) :=
          (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone f.unop.le)).op
        exact ULift.ext (ConcreteCategory.congr_hom (φ.naturality f₀) m₀) }
  map_id _ := by ext _ ⟨_⟩; rfl
  map_comp _ _ := by ext _ ⟨_⟩; rfl

/-- The underlying `AddCommGrpCat` presheaf of `(uliftPshMod S₀).obj P₀` agrees with the
universe-lifted abelian presheaf. -/
@[expose] public def uliftPshModToPresheafIso.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) (P₀ : PresheafOfModules.{v} S₀.obj) :
    ((uliftPshMod.{u, v} S₀).obj P₀).presheaf ≅
      (uliftOpensInvFunctor.{u, v} X₀).op ⋙ P₀.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u, v} :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := AddCommGrpCat.ofHom { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        inv := AddCommGrpCat.ofHom { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)

/-- If `M₀` is a sheaf of `S₀`-modules on `X₀`, then `(uliftPshMod S₀).obj M₀.val` is a sheaf on
`TopCat.uliftFunctor.obj X₀`. -/
public theorem isSheaf_uliftPshMod.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀)
    (M₀ : SheafOfModules.{v} S₀) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.uliftFunctor.{u, v}.obj X₀))
      ((uliftPshMod.{u, v} S₀).obj M₀.val).presheaf := by
  refine (Presheaf.isSheaf_of_iso_iff (uliftPshModToPresheafIso.{u, v} S₀ M₀.val)).mpr ?_
  change TopCat.Presheaf.IsSheaf _
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{max v u})]
  exact isSheaf_uliftTypePresheaf.{u, v} (M₀.val.presheaf ⋙ forget AddCommGrpCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{v}) _).mp M₀.isSheaf)

/-- Functor lifting sheaves of `S₀`-modules from `X₀ : TopCat.{v}` to
`TopCat.uliftFunctor.{u, v}.obj X₀`. -/
@[expose] public def uliftMod.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀) :
    SheafOfModules.{v} S₀ ⥤ SheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀) where
  obj M₀ := ⟨(uliftPshMod.{u, v} S₀).obj M₀.val, isSheaf_uliftPshMod.{u, v} S₀ M₀⟩
  map φ := ⟨(uliftPshMod.{u, v} S₀).map φ.val⟩
  map_id _ := SheafOfModules.hom_ext ((uliftPshMod.{u, v} S₀).map_id _)
  map_comp _ _ := SheafOfModules.hom_ext ((uliftPshMod.{u, v} S₀).map_comp _ _)

/-- Specialization of `uliftMod` to a sheaf of commutative rings `S₀`, landing directly in
`SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf S₀))` so monoidal
instances synthesize natively. -/
@[expose] public def uliftCommMod.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀) :
    SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀) ⥤
      SheafOfModules.{max v u}
        (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)) where
  obj M₀ := (uliftMod.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀)).obj M₀
  map φ := (uliftMod.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀)).map φ
  map_id _ := (uliftMod.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀)).map_id _
  map_comp _ _ := (uliftMod.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀)).map_comp _ _

/-- Sections of `(uliftMod S₀).obj M₀` over `U` are `ULift` of sections of `M₀` over the
corresponding open of `X₀`. -/
@[simp] public theorem uliftMod_obj_val_obj.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) (M₀ : SheafOfModules.{v} S₀)
    (U : (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ) :
    ((uliftMod.{u, v} S₀).obj M₀).val.obj U = uliftModObjAt.{u, v} S₀ M₀.val U := rfl

private lemma uliftMod_map_eqToHom_symm.{u, v} {X₀ : TopCat.{v}}
    {S₀ : TopCat.Sheaf RingCat.{v} X₀} (M₀ : SheafOfModules.{v} S₀)
    (U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀))
    (y : (modVal M₀).obj (op ((uliftOpensEquiv.{u, v} X₀).symm U))) :
    (modVal ((uliftMod.{u, v} S₀).obj M₀)).map
      (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U).symm).op (ULift.up y) =
      ULift.up y := by
  apply ULift.ext
  let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U) ⟶
      op ((uliftOpensEquiv.{u, v} X₀).symm U) :=
    (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone
      (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U).symm).le)).op
  change (modVal M₀).map f₀ y = y; rw [Subsingleton.elim f₀ (𝟙 _), (modVal M₀).map_id]; rfl

private lemma uliftRingSheaf_map_eqToHom_symm.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) (U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀))
    (r₀ : S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U))) :
    (uliftRingSheaf.{u, v} S₀).obj.map
        (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U).symm).op (ULift.up r₀) =
      ULift.up r₀ := by
  apply ULift.ext
  let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U) ⟶
      op ((uliftOpensEquiv.{u, v} X₀).symm U) :=
    (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone
      (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U).symm).le)).op
  change S₀.obj.map f₀ r₀ = r₀; rw [Subsingleton.elim f₀ (𝟙 _), S₀.obj.map_id]; rfl

private lemma uliftRingSheaf_map_eqToHom.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) (U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀))
    (r : (uliftRingSheaf.{u, v} S₀).obj.obj (op U)) :
    (uliftRingSheaf.{u, v} S₀).obj.map
        (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U)).op r =
      ULift.up r.down := by
  apply ULift.ext
  let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U) ⟶
      op ((uliftOpensEquiv.{u, v} X₀).symm U) :=
    (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone
      (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U)).le)).op
  change S₀.obj.map f₀ r.down = r.down
  rw [Subsingleton.elim f₀ (𝟙 _), S₀.obj.map_id]; rfl

/-- `uliftMod S₀` is fully faithful. -/
@[expose] public def uliftModFullyFaithful.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) : (uliftMod.{u, v} S₀).FullyFaithful where
  preimage {M₀ N₀} φ :=
    ⟨{ app U₀ := ModuleCat.ofHom
         { toFun := fun m₀ ↦
             (φ.val.app (op (uliftOpensEquiv.{u, v} X₀ U₀.unop)) (ULift.up m₀)).down
           map_add' := fun x y ↦ congrArg ULift.down
             (map_add (φ.val.app (op (uliftOpensEquiv.{u, v} X₀ U₀.unop))).hom
               (ULift.up x) (ULift.up y))
           map_smul' := fun r x ↦ by
             let rL : (uliftRingSheaf.{u, v} S₀).obj.obj
                 (op (uliftOpensEquiv.{u, v} X₀ U₀.unop)) := ULift.up.{u, v} r
             let xL : ((uliftMod.{u, v} S₀).obj M₀).val.obj
                 (op (uliftOpensEquiv.{u, v} X₀ U₀.unop)) := ULift.up x
             exact congrArg ULift.down
               (map_smul (φ.val.app (op (uliftOpensEquiv.{u, v} X₀ U₀.unop))).hom rL xL) }
       naturality {U₀ V₀} f₀ := by
         ext m₀
         let f : op (uliftOpensEquiv.{u, v} X₀ U₀.unop) ⟶
             op (uliftOpensEquiv.{u, v} X₀ V₀.unop) :=
           (homOfLE ((uliftOpensEquiv.{u, v} X₀).monotone f₀.unop.le)).op
         exact congrArg ULift.down
           (ConcreteCategory.congr_hom (φ.val.naturality f) (ULift.up m₀)) }⟩
  map_preimage {M₀ N₀} φ := by
    apply SheafOfModules.hom_ext; ext U : 1; apply ModuleCat.hom_ext; ext ⟨m₀⟩
    let φP := modValMap φ
    let eqM : op (uliftOpensEquiv.{u, v} X₀ ((uliftOpensEquiv.{u, v} X₀).symm U.unop)) ⟶ U :=
      (eqToHom ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U.unop).symm).op
    have hnat := ConcreteCategory.congr_hom (φP.naturality eqM) (ULift.up m₀)
    change ULift.up ((φP.app
        (op (uliftOpensEquiv.{u, v} X₀ ((uliftOpensEquiv.{u, v} X₀).symm U.unop)))
        (ULift.up m₀)).down) = φP.app U (ULift.up m₀)
    exact (uliftMod_map_eqToHom_symm N₀ U.unop _).symm.trans
      (hnat.symm.trans (congrArg (φP.app U) (uliftMod_map_eqToHom_symm M₀ U.unop m₀)))
  preimage_map _ := by apply SheafOfModules.hom_ext; ext _ _; rfl

/-- Component action of the preimage under `uliftModFullyFaithful`. -/
@[simp] public theorem uliftModFullyFaithful_preimage_val_app_apply.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) {M₀ N₀ : SheafOfModules.{v} S₀}
    (φ : (uliftMod.{u, v} S₀).obj M₀ ⟶ (uliftMod.{u, v} S₀).obj N₀)
    (U₀ : (Opens X₀)ᵒᵖ) (m₀ : M₀.val.obj U₀) :
    ((uliftModFullyFaithful.{u, v} S₀).preimage φ).val.app U₀ m₀ =
      (φ.val.app (op (uliftOpensEquiv.{u, v} X₀ U₀.unop)) (ULift.up m₀)).down := rfl

/-- Stalk comparison isomorphism for a universe-lifted abelian presheaf. -/
public def uliftAddStalkIso.{u, v} {X₀ : TopCat.{v}}
    (F : (Opens X₀)ᵒᵖ ⥤ AddCommGrpCat.{v}) (x₀ : X₀) :
    TopCat.Presheaf.stalk
        ((uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ AddCommGrpCat.uliftFunctor.{u, v})
        (ULift.up x₀) ≅
      AddCommGrpCat.uliftFunctor.{u, v}.obj (TopCat.Presheaf.stalk F x₀) := by
  let x : TopCat.uliftFunctor.{u, v}.obj X₀ := ULift.up x₀
  let FL : TopCat.Presheaf AddCommGrpCat.{max v u} (TopCat.uliftFunctor.{u, v}.obj X₀) :=
    (uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ AddCommGrpCat.uliftFunctor.{u, v}
  let D₀ := ((Functor.whiskeringLeft (OpenNhds x₀)ᵒᵖ (Opens X₀)ᵒᵖ AddCommGrpCat.{v}).obj
    (OpenNhds.inclusion x₀).op).obj F
  let D := ((Functor.whiskeringLeft (OpenNhds x)ᵒᵖ
    (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ AddCommGrpCat.{max v u}).obj
    (OpenNhds.inclusion x).op).obj FL
  let hcU : IsColimit (AddCommGrpCat.uliftFunctor.{u, v}.mapCocone (colimit.cocone D₀)) :=
    isColimitOfPreserves AddCommGrpCat.uliftFunctor.{u, v} (colimit.isColimit D₀)
  let cTo : Cocone D :=
    { pt := AddCommGrpCat.uliftFunctor.{u, v}.obj (TopCat.Presheaf.stalk F x₀)
      ι :=
        { app U := AddCommGrpCat.uliftFunctor.{u, v}.map
            (TopCat.Presheaf.germ F ((uliftOpensEquiv.{u, v} X₀).symm U.unop.1) x₀ U.unop.2)
          naturality {U V} i := by
            simp only [Functor.const_obj_obj, Functor.const_obj_map]
            change AddCommGrpCat.uliftFunctor.{u, v}.map
                (F.map ((uliftOpensInvFunctor.{u, v} X₀).map i.unop).op) ≫
              AddCommGrpCat.uliftFunctor.{u, v}.map (TopCat.Presheaf.germ F _ x₀ V.unop.2) =
              AddCommGrpCat.uliftFunctor.{u, v}.map (TopCat.Presheaf.germ F _ x₀ U.unop.2)
            rw [← AddCommGrpCat.uliftFunctor.{u, v}.map_comp]
            exact congrArg AddCommGrpCat.uliftFunctor.{u, v}.map
              (TopCat.Presheaf.germ_res F _ x₀ V.unop.2) } }
  let cFrom : Cocone (D₀ ⋙ AddCommGrpCat.uliftFunctor.{u, v}) :=
    { pt := TopCat.Presheaf.stalk FL x
      ι :=
        { app U₀ := TopCat.Presheaf.germ FL (uliftOpensEquiv.{u, v} X₀ U₀.unop.1) x U₀.unop.2
          naturality {U₀ V₀} i := by
            simp only [Functor.const_obj_obj, Functor.const_obj_map]
            exact TopCat.Presheaf.germ_res FL
              (homOfLE ((uliftOpensEquiv.{u, v} X₀).monotone i.unop.le)) x V₀.unop.2 } }
  refine
    { hom := colimit.desc D cTo, inv := hcU.desc cFrom
      hom_inv_id := TopCat.Presheaf.stalk_hom_ext FL fun U hx ↦ by
        rw [Category.comp_id]; let U' : OpenNhds x := ⟨U, hx⟩
        change colimit.ι D (op U') ≫ colimit.desc D cTo ≫ hcU.desc cFrom = colimit.ι D (op U')
        erw [← Category.assoc, colimit.ι_desc]
        refine (hcU.fac cFrom (op (⟨(uliftOpensEquiv.{u, v} X₀).symm U, hx⟩ :
          OpenNhds x₀))).trans ?_
        dsimp [cFrom, TopCat.Presheaf.germ]
        have heqN : (⟨uliftOpensEquiv.{u, v} X₀ ((uliftOpensEquiv.{u, v} X₀).symm U), hx⟩ :
            OpenNhds x) = U' := Subtype.ext ((uliftOpensEquiv.{u, v} X₀).apply_symm_apply U)
        cases heqN; rfl
      inv_hom_id := hcU.hom_ext fun U₀ ↦ (hcU.fac_assoc cFrom U₀ _).trans <|
        (colimit.ι_desc cTo
          (op (⟨uliftOpensEquiv.{u, v} X₀ U₀.unop.1, U₀.unop.2⟩ : OpenNhds x))).trans
          (Category.comp_id _).symm }

/-- Action of `uliftAddStalkIso` on germs. -/
public theorem germ_comp_uliftAddStalkIso_hom.{u, v} {X₀ : TopCat.{v}}
    (F : (Opens X₀)ᵒᵖ ⥤ AddCommGrpCat.{v}) (x₀ : X₀)
    (U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀)) (hx : ULift.up x₀ ∈ U)
    (s₀ : F.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U))) :
    (uliftAddStalkIso.{u, v} F x₀).hom
        (TopCat.Presheaf.germ
          ((uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ AddCommGrpCat.uliftFunctor.{u, v})
          U (ULift.up x₀) hx (ULift.up s₀)) =
      ULift.up (TopCat.Presheaf.germ F ((uliftOpensEquiv.{u, v} X₀).symm U) x₀ hx s₀) := by
  let x : TopCat.uliftFunctor.{u, v}.obj X₀ := ULift.up x₀
  let FL : TopCat.Presheaf AddCommGrpCat.{max v u} (TopCat.uliftFunctor.{u, v}.obj X₀) :=
    (uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ AddCommGrpCat.uliftFunctor.{u, v}
  have h : TopCat.Presheaf.germ FL U x hx ≫ (uliftAddStalkIso.{u, v} F x₀).hom =
      AddCommGrpCat.uliftFunctor.{u, v}.map
        (TopCat.Presheaf.germ F ((uliftOpensEquiv.{u, v} X₀).symm U) x₀ hx) := by
    dsimp only [uliftAddStalkIso, TopCat.Presheaf.germ]
    erw [colimit.ι_desc]; rfl
  exact ConcreteCategory.congr_hom h (ULift.up s₀)

/-- Naturality of `uliftAddStalkIso` on morphisms of abelian presheaves. -/
public theorem uliftAddStalkIso_naturality.{u, v} {X₀ : TopCat.{v}}
    {F G : (Opens X₀)ᵒᵖ ⥤ AddCommGrpCat.{v}} (α : F ⟶ G) (x₀ : X₀) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{max v u} (ULift.up x₀)).map
        (Functor.whiskerLeft (uliftOpensInvFunctor.{u, v} X₀).op
          (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u, v})) ≫
        (uliftAddStalkIso.{u, v} G x₀).hom =
      (uliftAddStalkIso.{u, v} F x₀).hom ≫
        AddCommGrpCat.uliftFunctor.{u, v}.map
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{v} x₀).map α) := by
  let x : TopCat.uliftFunctor.{u, v}.obj X₀ := ULift.up x₀
  let F_L : TopCat.Presheaf AddCommGrpCat.{max v u} (TopCat.uliftFunctor.{u, v}.obj X₀) :=
    (uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ AddCommGrpCat.uliftFunctor.{u, v}
  let αL := Functor.whiskerLeft (uliftOpensInvFunctor.{u, v} X₀).op
    (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u, v})
  refine TopCat.Presheaf.stalk_hom_ext F_L fun U hx ↦ ?_; ext ⟨s₀⟩
  change (uliftAddStalkIso.{u, v} G x₀).hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{max v u} x).map αL
        (TopCat.Presheaf.germ F_L U x hx (ULift.up s₀))) =
    (AddCommGrpCat.uliftFunctor.{u, v}.map
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{v} x₀).map α))
      ((uliftAddStalkIso.{u, v} F x₀).hom (TopCat.Presheaf.germ F_L U x hx (ULift.up s₀)))
  refine (congrArg (uliftAddStalkIso.{u, v} G x₀).hom
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx αL (ULift.up s₀))).trans ?_
  refine (germ_comp_uliftAddStalkIso_hom.{u, v} G x₀ U hx _).trans ?_
  refine Eq.trans ?_ (congrArg (AddCommGrpCat.uliftFunctor.{u, v}.map
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{v} x₀).map α))
    (germ_comp_uliftAddStalkIso_hom.{u, v} F x₀ U hx s₀)).symm
  exact ULift.ext
    (TopCat.Presheaf.stalkFunctor_map_germ_apply ((uliftOpensEquiv.{u, v} X₀).symm U)
      x₀ hx α s₀).symm

/-- `uliftMod` commutes with sheafification of presheaves of modules. -/
public def uliftModSheafificationIso.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) (P₀ : PresheafOfModules.{v} S₀.obj) :
    (PresheafOfModules.sheafification (R := uliftRingSheaf.{u, v} S₀) (𝟙 _)).obj
        ((uliftPshMod.{u, v} S₀).obj P₀) ≅
      (uliftMod.{u, v} S₀).obj
        ((PresheafOfModules.sheafification (R := S₀) (𝟙 _)).obj P₀) := by
  let S := uliftRingSheaf.{u, v} S₀
  let adj₀ := PresheafOfModules.sheafificationAdjunction (R := S₀) (𝟙 S₀.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)
  let sP₀ : SheafOfModules.{v} S₀ :=
    (PresheafOfModules.sheafification (R := S₀) (𝟙 S₀.obj)).obj P₀
  let u₀ : P₀ ⟶ sP₀.val := adj₀.unit.app P₀
  let src : SheafOfModules.{max v u} S :=
    (PresheafOfModules.sheafification (R := S) (𝟙 S.obj)).obj ((uliftPshMod.{u, v} S₀).obj P₀)
  let tgt : SheafOfModules.{max v u} S := (uliftMod.{u, v} S₀).obj sP₀
  let φ : src ⟶ tgt :=
    (adj.homEquiv ((uliftPshMod.{u, v} S₀).obj P₀) tgt).symm ((uliftPshMod.{u, v} S₀).map u₀)
  have hIso : IsIso φ := by
    let φSh := (SheafOfModules.toSheaf S).map φ
    have hShIso : IsIso φSh := by
      have hAt : ∀ x₀ : X₀,
          IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{max v u}
            (ULift.up x₀ : TopCat.uliftFunctor.{u, v}.obj X₀)).map φSh.hom) := by
        intro x₀
        let x : TopCat.uliftFunctor.{u, v}.obj X₀ := ULift.up x₀
        let u : (uliftPshMod.{u, v} S₀).obj P₀ ⟶ src.val :=
          adj.unit.app ((uliftPshMod.{u, v} S₀).obj P₀)
        have hfac : u ≫ φ.val = (uliftPshMod.{u, v} S₀).map u₀ :=
          (adj.homEquiv ((uliftPshMod.{u, v} S₀).obj P₀) tgt).apply_symm_apply
            ((uliftPshMod.{u, v} S₀).map u₀)
        have hfacP : (PresheafOfModules.toPresheaf S.obj).map u ≫ φSh.hom =
            (PresheafOfModules.toPresheaf S.obj).map ((uliftPshMod.{u, v} S₀).map u₀) :=
          ((PresheafOfModules.toPresheaf S.obj).map_comp u φ.val).symm.trans
            (congrArg (PresheafOfModules.toPresheaf S.obj).map hfac)
        have huIso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{max v u} x).map
            ((PresheafOfModules.toPresheaf S.obj).map u)) := by
          erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (R := S) (𝟙 _) _]
          exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x
            AddCommGrpCat.{max v u} ((uliftPshMod.{u, v} S₀).obj P₀).presheaf
        let α₀ := (PresheafOfModules.toPresheaf S₀.obj).map u₀
        have hα₀Iso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{v} x₀).map α₀) := by
          dsimp only [α₀, u₀, adj₀]
          erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (R := S₀) _ P₀]
          exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x₀ _ P₀.presheaf
        let Fst := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{max v u} x
        have hliftIso : IsIso (Fst.map
            ((PresheafOfModules.toPresheaf S.obj).map ((uliftPshMod.{u, v} S₀).map u₀))) := by
          let αL := Functor.whiskerLeft (uliftOpensInvFunctor.{u, v} X₀).op
            (Functor.whiskerRight α₀ AddCommGrpCat.uliftFunctor.{u, v})
          have hsq : (uliftPshModToPresheafIso.{u, v} S₀ P₀).hom ≫ αL =
              (PresheafOfModules.toPresheaf S.obj).map ((uliftPshMod.{u, v} S₀).map u₀) ≫
                (uliftPshModToPresheafIso.{u, v} S₀ sP₀.val).hom := by ext _ ⟨_⟩; rfl
          have hnat : Fst.map αL ≫
              (uliftAddStalkIso.{u, v}
                ((PresheafOfModules.toPresheaf S₀.obj).obj sP₀.val) x₀).hom =
              (uliftAddStalkIso.{u, v} ((PresheafOfModules.toPresheaf S₀.obj).obj P₀) x₀).hom ≫
                AddCommGrpCat.uliftFunctor.{u, v}.map
                  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{v} x₀).map α₀) :=
            uliftAddStalkIso_naturality.{u, v} α₀ x₀
          have hMapα₀ : IsIso (AddCommGrpCat.uliftFunctor.{u, v}.map
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{v} x₀).map α₀)) :=
            AddCommGrpCat.uliftFunctor.{u, v}.map_isIso _
          have hC : IsIso (Fst.map αL ≫
              (uliftAddStalkIso.{u, v}
                ((PresheafOfModules.toPresheaf S₀.obj).obj sP₀.val) x₀).hom) :=
            hnat.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _
              (uliftAddStalkIso.{u, v} _ x₀).isIso_hom hMapα₀
          have hαLIso : IsIso (Fst.map αL) :=
            @IsIso.of_isIso_comp_right _ _ _ _ _ _
              (uliftAddStalkIso.{u, v}
                ((PresheafOfModules.toPresheaf S₀.obj).obj sP₀.val) x₀).hom
              (uliftAddStalkIso.{u, v} _ x₀).isIso_hom hC
          have hMapEq : Fst.map (uliftPshModToPresheafIso.{u, v} S₀ P₀).hom ≫ Fst.map αL =
              Fst.map ((PresheafOfModules.toPresheaf S.obj).map
                ((uliftPshMod.{u, v} S₀).map u₀)) ≫
              Fst.map (uliftPshModToPresheafIso.{u, v} S₀ sP₀.val).hom :=
            ((Fst.map_comp _ _).symm.trans (congrArg Fst.map hsq)).trans (Fst.map_comp _ _)
          have hCompIso : IsIso (Fst.map ((PresheafOfModules.toPresheaf S.obj).map
              ((uliftPshMod.{u, v} S₀).map u₀)) ≫
              Fst.map (uliftPshModToPresheafIso.{u, v} S₀ sP₀.val).hom) :=
            hMapEq ▸ @IsIso.comp_isIso _ _ _ _ _ _ _
              (Fst.map_isIso (uliftPshModToPresheafIso.{u, v} S₀ P₀).hom) hαLIso
          exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
            (Fst.map (uliftPshModToPresheafIso.{u, v} S₀ sP₀.val).hom)
            (Fst.map_isIso (uliftPshModToPresheafIso.{u, v} S₀ sP₀.val).hom) hCompIso
        have hEq2 : Fst.map ((PresheafOfModules.toPresheaf S.obj).map u) ≫ Fst.map φSh.hom =
            Fst.map ((PresheafOfModules.toPresheaf S.obj).map ((uliftPshMod.{u, v} S₀).map u₀)) :=
          (Fst.map_comp _ _).symm.trans (congrArg Fst.map hfacP)
        exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ huIso (hEq2.symm ▸ hliftIso)
      have _ : ∀ x : TopCat.uliftFunctor.{u, v}.obj X₀,
          IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{max v u} x).map φSh.hom) :=
        fun x ↦ hAt x.down
      exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
        (F := (SheafOfModules.toSheaf S).obj src) (G := (SheafOfModules.toSheaf S).obj tgt) φSh
    exact isIso_of_isIso_app (X := TopCat.uliftFunctor.{u, v}.obj X₀) (S := S)
      (M := src) (N := tgt) φ fun U ↦ by
      have hA := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj U).map_isIso φSh
      exact (ConcreteCategory.isIso_iff_bijective (φ.val.app U)).mpr
        ((ConcreteCategory.isIso_iff_bijective (φSh.hom.app U)).mp hA)
  exact asIso φ

/-- Compatibility of `uliftModSheafificationIso` with the sheafification adjunction unit. -/
private lemma uliftModSheafificationIso_unit_comp.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) (P₀ : PresheafOfModules.{v} S₀.obj) :
    (PresheafOfModules.sheafificationAdjunction (R := uliftRingSheaf.{u, v} S₀) (𝟙 _)).unit.app
        ((uliftPshMod.{u, v} S₀).obj P₀) ≫ (uliftModSheafificationIso.{u, v} S₀ P₀).hom.val =
      (uliftPshMod.{u, v} S₀).map
        ((PresheafOfModules.sheafificationAdjunction (R := S₀) (𝟙 _)).unit.app P₀) :=
  let S := uliftRingSheaf.{u, v} S₀
  let adj := PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)
  let adj₀ := PresheafOfModules.sheafificationAdjunction (R := S₀) (𝟙 S₀.obj)
  let sP₀ : SheafOfModules.{v} S₀ :=
    (PresheafOfModules.sheafification (R := S₀) (𝟙 S₀.obj)).obj P₀
  let tgt : SheafOfModules.{max v u} S := (uliftMod.{u, v} S₀).obj sP₀
  (adj.homEquiv ((uliftPshMod.{u, v} S₀).obj P₀) tgt).apply_symm_apply
    ((uliftPshMod.{u, v} S₀).map (adj₀.unit.app P₀))

/-- Naturality of `uliftModSheafificationIso` in `P₀`. -/
public theorem uliftModSheafificationIso_naturality.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀) {P₀ Q₀ : PresheafOfModules.{v} S₀.obj} (f₀ : P₀ ⟶ Q₀) :
    (PresheafOfModules.sheafification (R := uliftRingSheaf.{u, v} S₀) (𝟙 _)).map
        ((uliftPshMod.{u, v} S₀).map f₀) ≫ (uliftModSheafificationIso.{u, v} S₀ Q₀).hom =
      (uliftModSheafificationIso.{u, v} S₀ P₀).hom ≫
        (uliftMod.{u, v} S₀).map
          ((PresheafOfModules.sheafification (R := S₀) (𝟙 _)).map f₀) := by
  let S := uliftRingSheaf.{u, v} S₀
  let adj := PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)
  let adj₀ := PresheafOfModules.sheafificationAdjunction (R := S₀) (𝟙 S₀.obj)
  let sQ : SheafOfModules.{v} S₀ :=
    (PresheafOfModules.sheafification (R := S₀) (𝟙 S₀.obj)).obj Q₀
  let tgt : SheafOfModules.{max v u} S := (uliftMod.{u, v} S₀).obj sQ
  apply (adj.homEquiv ((uliftPshMod.{u, v} S₀).obj P₀) tgt).injective
  simp only [Adjunction.homEquiv_unit]
  have hQ := uliftModSheafificationIso_unit_comp.{u, v} S₀ Q₀
  have hP := uliftModSheafificationIso_unit_comp.{u, v} S₀ P₀
  have hnat := adj.unit.naturality ((uliftPshMod.{u, v} S₀).map f₀)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (uliftModSheafificationIso.{u, v} S₀ Q₀).hom.val) hnat.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((uliftPshMod.{u, v} S₀).map f₀ ≫ ·) hQ).trans ?_
  refine ((uliftPshMod.{u, v} S₀).map_comp _ _).symm.trans ?_
  refine (congrArg (uliftPshMod.{u, v} S₀).map (adj₀.unit.naturality f₀)).trans ?_
  refine ((uliftPshMod.{u, v} S₀).map_comp _ _).trans ?_
  exact (congrArg (· ≫ _) hP.symm).trans (Category.assoc _ _ _)

/-- Canonical isomorphism `(uliftMod S₀).obj (SheafOfModules.unit S₀) ≅
SheafOfModules.unit (uliftRingSheaf S₀)`. -/
@[expose] public def uliftModUnitIso.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀) :
    (uliftMod.{u, v} S₀).obj (SheafOfModules.unit S₀) ≅
      SheafOfModules.unit (uliftRingSheaf.{u, v} S₀) :=
  sheafModIsoOfComponents
    (fun U ↦
      { hom := ModuleCat.ofHom
          (X := ((uliftMod.{u, v} S₀).obj (SheafOfModules.unit S₀)).val.obj U)
          (Y := (SheafOfModules.unit (uliftRingSheaf.{u, v} S₀)).val.obj U)
          { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom
          (X := (SheafOfModules.unit (uliftRingSheaf.{u, v} S₀)).val.obj U)
          (Y := ((uliftMod.{u, v} S₀).obj (SheafOfModules.unit S₀)).val.obj U)
          { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ ↦ rfl)

/-- Forward component action of `uliftModUnitIso`. -/
public theorem uliftModUnitIso_hom_val_app_apply.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf RingCat.{v} X₀)
    (U : (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ)
    (x : ULift.{u, v} (S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop)))) :
    (uliftModUnitIso.{u, v} S₀).hom.val.app U x = x := rfl

/-- Shrink a sheaf of modules `M` on `uliftRingSheaf S₀` with `Small.{v}` sections to
`SheafOfModules.{v} S₀`. -/
public def shrinkMod.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀)
    (M : SheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀))
    (hSmall : ∀ U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀), Small.{v} (M.val.obj (op U))) :
    SheafOfModules.{v} S₀ := by
  let eo := uliftOpensEquiv.{u, v} X₀
  let MP : PresheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀).obj := modVal M
  let S0 (U₀ : Opens X₀) : Type v := @Shrink.{v} ((modVal M).obj (op (eo U₀))) (hSmall (eo U₀))
  let eU (U₀ : Opens X₀) : (modVal M).obj (op (eo U₀)) ≃ S0 U₀ :=
    @equivShrink ((modVal M).obj (op (eo U₀))) (hSmall (eo U₀))
  let addG (U₀ : Opens X₀) : AddCommGroup (S0 U₀) := (eU U₀).symm.addCommGroup
  let liftR (U₀ : Opens X₀) (r : S₀.obj.obj (op U₀)) :
      (uliftRingSheaf.{u, v} S₀).obj.obj (op (eo U₀)) := ULift.up.{u, v} r
  let modR (U₀ : Opens X₀) :
      @Module (S₀.obj.obj (op U₀)) (S0 U₀) _ (addG U₀).toAddCommMonoid :=
    { smul := fun r m ↦ eU U₀ (liftR U₀ r • (eU U₀).symm m)
      one_smul := fun m ↦ by change eU U₀ ((1 : (uliftRingSheaf.{u, v} S₀).obj.obj _) • _) = m; simp
      mul_smul := fun r s m ↦ by
        change eU U₀ ((liftR U₀ r * liftR U₀ s) • _) =
          eU U₀ (liftR U₀ r • (eU U₀).symm (eU U₀ _))
        rw [(eU U₀).symm_apply_apply, mul_smul]
      smul_zero := fun r ↦ by
        change eU U₀ (liftR U₀ r • (eU U₀).symm (eU U₀ 0)) = eU U₀ 0
        rw [(eU U₀).symm_apply_apply, smul_zero]
      smul_add := fun r x y ↦ by
        change eU U₀ (liftR U₀ r • (eU U₀).symm (eU U₀ ((eU U₀).symm x + (eU U₀).symm y))) =
          eU U₀ ((eU U₀).symm (eU U₀ _) + (eU U₀).symm (eU U₀ _)); simp [smul_add]
      add_smul := fun r s x ↦ by
        change eU U₀ ((liftR U₀ r + liftR U₀ s) • (eU U₀).symm x) =
          eU U₀ ((eU U₀).symm (eU U₀ _) + (eU U₀).symm (eU U₀ _)); simp [add_smul]
      zero_smul := fun x ↦ by
        change eU U₀ ((0 : (uliftRingSheaf.{u, v} S₀).obj.obj _) • _) = eU U₀ 0; simp }
  let obj₀ (U₀ : (Opens X₀)ᵒᵖ) : ModuleCat.{v} (S₀.obj.obj U₀) :=
    @ModuleCat.of (S₀.obj.obj U₀) _ (S0 U₀.unop) (addG U₀.unop) (modR U₀.unop)
  let P₀ : PresheafOfModules.{v} S₀.obj :=
    { obj := obj₀
      map {U₀ V₀} f₀ :=
        let i : eo V₀.unop ⟶ eo U₀.unop := homOfLE (eo.monotone f₀.unop.le)
        ModuleCat.ofHom (X := obj₀ U₀)
          (Y := (ModuleCat.restrictScalars (S₀.obj.map f₀).hom).obj (obj₀ V₀))
          { toFun := fun m ↦ eU V₀.unop (resMod M i ((eU U₀.unop).symm m))
            map_add' := fun x y ↦ by
              change eU V₀.unop (resMod M i ((eU U₀.unop).symm (eU U₀.unop
                  ((eU U₀.unop).symm x + (eU U₀.unop).symm y)))) =
                eU V₀.unop ((eU V₀.unop).symm (eU V₀.unop _) + (eU V₀.unop).symm (eU V₀.unop _))
              rw [(eU U₀.unop).symm_apply_apply, (eU V₀.unop).symm_apply_apply,
                (eU V₀.unop).symm_apply_apply, resMod_add]
            map_smul' := fun r x ↦ by
              change eU V₀.unop (resMod M i ((eU U₀.unop).symm (eU U₀.unop
                  (liftR U₀.unop r • (eU U₀.unop).symm x)))) =
                eU V₀.unop (liftR V₀.unop (S₀.obj.map f₀ r) •
                  (eU V₀.unop).symm (eU V₀.unop _))
              rw [(eU U₀.unop).symm_apply_apply, (eU V₀.unop).symm_apply_apply, resMod_smul]; rfl }
      map_id U₀ := by
        apply ModuleCat.hom_ext; ext m
        change eU U₀.unop (resMod M (𝟙 (eo U₀.unop)) ((eU U₀.unop).symm m)) = m
        rw [resMod_id, (eU U₀.unop).apply_symm_apply]
      map_comp {U₀ V₀ W₀} f₀ g₀ := by
        apply ModuleCat.hom_ext; ext m
        let i : eo V₀.unop ⟶ eo U₀.unop := homOfLE (eo.monotone f₀.unop.le)
        let j : eo W₀.unop ⟶ eo V₀.unop := homOfLE (eo.monotone g₀.unop.le)
        change eU W₀.unop (resMod M (j ≫ i) ((eU U₀.unop).symm m)) =
          eU W₀.unop (resMod M j ((eU V₀.unop).symm (eU V₀.unop _)))
        rw [(eU V₀.unop).symm_apply_apply, resMod_comp] }
  refine ⟨P₀, ?_⟩
  change TopCat.Presheaf.IsSheaf _
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{v})]
  change Presheaf.IsSheaf _ _; rw [isSheaf_iff_isSheaf_of_type]
  have hM := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{max v u}) _).mp M.isSheaf)
  intro U₀ Cov₀ hCov₀
  let Cov : Sieve (eo U₀) :=
    { arrows := fun {V} f ↦ Cov₀.arrows (homOfLE (eo.symm.monotone f.le))
      downward_closed := fun hf g ↦ Cov₀.downward_closed hf (homOfLE (eo.symm.monotone g.le)) }
  have hCov : Cov ∈ Opens.grothendieckTopology (TopCat.uliftFunctor.{u, v}.obj X₀) (eo U₀) :=
    fun ⟨x₀⟩ hx₀ ↦
      let ⟨V₀, f₀, hf₀, hxV₀⟩ := hCov₀ x₀ hx₀
      ⟨eo V₀, homOfLE (eo.monotone f₀.le), hf₀, hxV₀⟩
  intro x hx
  let xM : Presieve.FamilyOfElements (MP.presheaf ⋙ forget AddCommGrpCat.{max v u}) Cov.arrows :=
    fun {V} f hf ↦ resMod M (eqToHom (eo.apply_symm_apply V).symm)
      ((eU (eo.symm V)).symm (x (homOfLE (eo.symm.monotone f.le)) hf))
  have hxM_res : ∀ {Y Z} (g : Z ⟶ Y) (f : Y ⟶ eo U₀) (hf : Cov.arrows f),
      resMod M g (xM f hf) = resMod M (eqToHom (eo.apply_symm_apply Z).symm)
        ((eU (eo.symm Z)).symm (P₀.map (homOfLE (eo.symm.monotone g.le)).op
          (x (homOfLE (eo.symm.monotone f.le)) hf))) := fun {Y Z} g f hf ↦
    (resMod_comp M _ g _).trans ((congrArg (fun k ↦ resMod M k _) (Subsingleton.elim _ _)).trans
      ((resMod_comp M _ _ _).symm.trans
        (congrArg (resMod M _) ((eU (eo.symm Z)).symm_apply_apply _).symm)))
  have hxM : xM.Compatible := fun {Y₁ Y₂ Z} g₁ g₂ f₁ f₂ hf₁ hf₂ _ ↦
    (hxM_res g₁ f₁ hf₁).trans ((congrArg _ (congrArg (eU (eo.symm Z)).symm
      (hx (homOfLE (eo.symm.monotone g₁.le)) (homOfLE (eo.symm.monotone g₂.le))
        hf₁ hf₂ (Subsingleton.elim _ _)))).trans (hxM_res g₂ f₂ hf₂).symm)
  obtain ⟨t, ht, huniq⟩ := hM Cov hCov xM hxM
  let tM : (modVal M).obj (op (eo U₀)) := t
  refine ⟨eU U₀ tM, fun {V₀} f₀ hf₀ ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : resMod M (homOfLE (eo.monotone f₀.le)) tM =
        xM (homOfLE (eo.monotone f₀.le)) hf₀ :=
      ht (homOfLE (eo.monotone f₀.le)) hf₀
    change eU V₀ (resMod M (homOfLE (eo.monotone f₀.le)) ((eU U₀).symm (eU U₀ tM))) = x f₀ hf₀
    rw [(eU U₀).symm_apply_apply]
    refine (congrArg (eU V₀) h1).trans ?_
    change eU V₀ (resMod M (eqToHom (eo.apply_symm_apply (eo V₀)).symm)
        ((eU V₀).symm (x f₀ hf₀))) = x f₀ hf₀
    exact (congrArg (eU V₀) ((congrArg (fun k ↦ resMod M k ((eU V₀).symm (x f₀ hf₀)))
      (Subsingleton.elim _ (𝟙 (eo V₀)))).trans (resMod_id M _))).trans
        ((eU V₀).apply_symm_apply _)
  · let yS : S0 U₀ := y
    have hy' : (eU U₀).symm yS = tM := huniq ((eU U₀).symm yS) fun {V} f hf ↦ by
      have h1 := hy (homOfLE (eo.symm.monotone f.le)) hf
      have h2 : resMod M f ((eU U₀).symm yS) =
          resMod M (eqToHom (eo.apply_symm_apply V).symm)
            ((eU (eo.symm V)).symm (eU (eo.symm V)
              (resMod M (homOfLE (eo.monotone (eo.symm.monotone f.le))) ((eU U₀).symm yS)))) :=
        (congrArg (fun k ↦ resMod M k ((eU U₀).symm yS)) (Subsingleton.elim f _)).trans
          ((resMod_comp M _ _ _).symm.trans
            (congrArg (resMod M _) ((eU (eo.symm V)).symm_apply_apply _).symm))
      exact h2.trans (congrArg _ (congrArg (eU (eo.symm V)).symm h1))
    exact ((eU U₀).apply_symm_apply yS).symm.trans (congrArg (eU U₀) hy')

/-- Canonical isomorphism `(uliftMod S₀).obj (shrinkMod S₀ M hSmall) ≅ M`. -/
public def uliftModShrinkModIso.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf RingCat.{v} X₀)
    (M : SheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀))
    (hSmall : ∀ U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀), Small.{v} (M.val.obj (op U))) :
    (uliftMod.{u, v} S₀).obj (shrinkMod.{u, v} S₀ M hSmall) ≅ M := by
  let eo := uliftOpensEquiv.{u, v} X₀
  let MP : PresheafOfModules.{max v u} (uliftRingSheaf.{u, v} S₀).obj := modVal M
  let S0 (U₀ : Opens X₀) : Type v := @Shrink.{v} ((modVal M).obj (op (eo U₀))) (hSmall (eo U₀))
  let eS (U₀ : Opens X₀) : (modVal M).obj (op (eo U₀)) ≃ S0 U₀ :=
    @equivShrink ((modVal M).obj (op (eo U₀))) (hSmall (eo U₀))
  let liftR (U₀ : Opens X₀) (r : S₀.obj.obj (op U₀)) :
      (uliftRingSheaf.{u, v} S₀).obj.obj (op (eo U₀)) := ULift.up.{u, v} r
  let eU (U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀)) :
      (modVal ((uliftMod.{u, v} S₀).obj (shrinkMod.{u, v} S₀ M hSmall))).obj (op U) ≅
        MP.obj (op U) :=
    let hU : eo (eo.symm U) = U := eo.apply_symm_apply U
    { hom := ModuleCat.ofHom
        (X := (modVal ((uliftMod.{u, v} S₀).obj (shrinkMod.{u, v} S₀ M hSmall))).obj (op U))
        (Y := MP.obj (op U))
        { toFun := fun m ↦ resMod M (eqToHom hU.symm) ((eS (eo.symm U)).symm m.down)
          map_add' := fun x y ↦ by
            change resMod M (eqToHom hU.symm)
                ((eS (eo.symm U)).symm (eS (eo.symm U)
                  ((eS (eo.symm U)).symm x.down + (eS (eo.symm U)).symm y.down))) = _
            rw [(eS (eo.symm U)).symm_apply_apply, resMod_add]
          map_smul' := fun r x ↦ by
            change resMod M (eqToHom hU.symm)
                ((eS (eo.symm U)).symm (eS (eo.symm U)
                  (liftR (eo.symm U) r.down • (eS (eo.symm U)).symm x.down))) = _
            rw [(eS (eo.symm U)).symm_apply_apply, resMod_smul]
            congr 1; exact uliftRingSheaf_map_eqToHom_symm S₀ U r.down }
      inv := ModuleCat.ofHom
        (X := MP.obj (op U))
        (Y := (modVal ((uliftMod.{u, v} S₀).obj (shrinkMod.{u, v} S₀ M hSmall))).obj (op U))
        { toFun := fun s ↦ ULift.up (eS (eo.symm U) (resMod M (eqToHom hU) s))
          map_add' := fun x y ↦ ULift.ext (by
            change eS (eo.symm U) (resMod M (eqToHom hU) (x + y)) = eS (eo.symm U)
              ((eS (eo.symm U)).symm (eS (eo.symm U) (resMod M (eqToHom hU) x)) +
                (eS (eo.symm U)).symm (eS (eo.symm U) (resMod M (eqToHom hU) y)))
            rw [resMod_add, (eS (eo.symm U)).symm_apply_apply, (eS (eo.symm U)).symm_apply_apply])
          map_smul' := fun r x ↦ ULift.ext (by
            change eS (eo.symm U) (resMod M (eqToHom hU) (r • x)) =
              eS (eo.symm U) (liftR (eo.symm U) r.down •
                (eS (eo.symm U)).symm (eS (eo.symm U) (resMod M (eqToHom hU) x)))
            rw [(eS (eo.symm U)).symm_apply_apply, resMod_smul]
            congr 2; exact uliftRingSheaf_map_eqToHom S₀ U r) }
      hom_inv_id := by
        apply ModuleCat.hom_ext; ext ⟨m⟩; apply ULift.ext; let mS : S0 (eo.symm U) := m
        change eS (eo.symm U) (resMod M (eqToHom hU)
            (resMod M (eqToHom hU.symm) ((eS (eo.symm U)).symm mS))) = mS
        rw [resMod_comp, Subsingleton.elim (eqToHom hU ≫ eqToHom hU.symm) (𝟙 _),
          resMod_id, (eS (eo.symm U)).apply_symm_apply]
      inv_hom_id := by
        apply ModuleCat.hom_ext; ext s
        change resMod M (eqToHom hU.symm)
            ((eS (eo.symm U)).symm (eS (eo.symm U) (resMod M (eqToHom hU) s))) = s
        rw [(eS (eo.symm U)).symm_apply_apply, resMod_comp,
          Subsingleton.elim (eqToHom hU.symm ≫ eqToHom hU) (𝟙 _), resMod_id] }
  refine sheafModIsoOfComponents (fun U ↦ eU U.unop) fun {U V} i ↦ ?_
  apply ModuleCat.hom_ext; ext ⟨m⟩; let mS : S0 (eo.symm U.unop) := m
  change resMod M (eqToHom (eo.apply_symm_apply V.unop).symm)
      ((eS (eo.symm V.unop)).symm (eS (eo.symm V.unop)
        (resMod M (homOfLE (eo.monotone (eo.symm.monotone i.unop.le)))
          ((eS (eo.symm U.unop)).symm mS)))) =
    resMod M i.unop (resMod M (eqToHom (eo.apply_symm_apply U.unop).symm)
      ((eS (eo.symm U.unop)).symm mS))
  rw [(eS (eo.symm V.unop)).symm_apply_apply, resMod_comp, resMod_comp]
  exact congrArg (fun k ↦ resMod M k _) (Subsingleton.elim _ _)

end ULiftModCore

section TensorAndExteriorPower

private def uliftBaseChangeEquiv.{u, v} (R₀ : Type v) [CommRing R₀] (M : Type v)
    [AddCommGroup M] [Module R₀ M] :
    let _ : Algebra R₀ (ULift.{u, v} R₀) := ULift.ringEquiv.symm.toRingHom.toAlgebra
    ULift.{u, v} R₀ ⊗[R₀] M ≃ₗ[ULift.{u, v} R₀] ULift.{u, v} M := by
  let _ : Algebra R₀ (ULift.{u, v} R₀) := ULift.ringEquiv.symm.toRingHom.toAlgebra
  let toF0 : ULift.{u, v} R₀ ⊗[R₀] M →ₗ[R₀] ULift.{u, v} M :=
    TensorProduct.lift
      { toFun := fun r ↦
          { toFun := fun m ↦ ULift.up (r.down • m)
            map_add' := fun _ _ ↦ ULift.ext (smul_add _ _ _)
            map_smul' := fun s m ↦ ULift.ext (by
              change r.down • (s • m) = s • (r.down • m); rw [smul_comm]) }
        map_add' := fun _ _ ↦ by ext m; exact add_smul _ _ _
        map_smul' := fun s r ↦ by
          ext m; change (s * r.down) • m = s • (r.down • m); rw [mul_smul] }
  let toF : ULift.{u, v} R₀ ⊗[R₀] M →ₗ[ULift.{u, v} R₀] ULift.{u, v} M :=
    { toFun := toF0, map_add' := toF0.map_add
      map_smul' := fun s t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r m => exact ULift.ext (mul_smul s.down r.down m)
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }
  refine
    { toFun := toF, invFun := fun m ↦ (1 : ULift.{u, v} R₀) ⊗ₜ[R₀] m.down
      map_add' := toF.map_add, map_smul' := toF.map_smul
      left_inv := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          change (1 : ULift.{u, v} R₀) ⊗ₜ[R₀] (r.down • m) = r ⊗ₜ[R₀] m
          rw [← TensorProduct.smul_tmul]; congr 1; exact ULift.ext (mul_one r.down)
        | add x y hx hy =>
          dsimp only at hx hy; change (1 : ULift.{u, v} R₀) ⊗ₜ[R₀] (toF (x + y)).down = x + y
          rw [map_add]; change (1 : ULift.{u, v} R₀) ⊗ₜ[R₀] ((toF x).down + (toF y).down) = x + y
          rw [TensorProduct.tmul_add, hx, hy]
      right_inv := fun ⟨m⟩ ↦ ULift.ext (one_smul R₀ m) }

private def uliftExteriorPowerEquiv.{u, v} (R₀ : Type v) [CommRing R₀] (n : ℕ) (A : Type v)
    [AddCommGroup A] [Module R₀ A] :
    ULift.{u, v} (⋀[R₀]^n A) ≃ₗ[ULift.{u, v} R₀] ⋀[ULift.{u, v} R₀]^n (ULift.{u, v} A) :=
  let _ : Algebra R₀ (ULift.{u, v} R₀) := ULift.ringEquiv.symm.toRingHom.toAlgebra
  (uliftBaseChangeEquiv.{u, v} R₀ (⋀[R₀]^n A)).symm.trans
    ((TauCeti.exteriorPower.equivBaseChange (ULift.{u, v} R₀) n).symm.trans
      (LinearEquiv.exteriorPower (uliftBaseChangeEquiv.{u, v} R₀ A) n))

private lemma uliftExteriorPowerEquiv_ιMulti.{u, v} (R₀ : Type v) [CommRing R₀] (n : ℕ)
    (A : Type v) [AddCommGroup A] [Module R₀ A] (v_vec : Fin n → A) :
    uliftExteriorPowerEquiv.{u, v} R₀ n A (ULift.up (_root_.exteriorPower.ιMulti R₀ n v_vec)) =
      _root_.exteriorPower.ιMulti (ULift.{u, v} R₀) n (fun j ↦ ULift.up (v_vec j)) := by
  let _ : Algebra R₀ (ULift.{u, v} R₀) := ULift.ringEquiv.symm.toRingHom.toAlgebra
  have h1 := TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti (R := R₀) (ULift.{u, v} R₀)
    (1 : ULift.{u, v} R₀) v_vec
  rw [one_smul] at h1
  exact (congrArg (LinearEquiv.exteriorPower (uliftBaseChangeEquiv.{u, v} R₀ A) n) h1).trans
    ((LinearEquiv.exteriorPower_apply_ιMulti (uliftBaseChangeEquiv.{u, v} R₀ A) n _).trans
      (congrArg (_root_.exteriorPower.ιMulti (ULift.{u, v} R₀) n)
        (funext fun j ↦ ULift.ext (one_smul R₀ (v_vec j)))))

private def uliftCommPshMod.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf CommRingCat.{v} X₀) :
    PresheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀).obj ⥤
      PresheafOfModules.{max v u}
        (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)).obj :=
  uliftPshMod.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀)

private def uliftPshModTensorIso.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (P₀ Q₀ : PresheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀).obj) :
    (uliftCommPshMod.{u, v} S₀).obj (P₀ ⊗ Q₀) ≅
      (uliftCommPshMod.{u, v} S₀).obj P₀ ⊗ (uliftCommPshMod.{u, v} S₀).obj Q₀ := by
  let P₀C : PresheafOfModulesOfCommRing.{v} S₀.obj := P₀
  let Q₀C : PresheafOfModulesOfCommRing.{v} S₀.obj := Q₀
  let Q₁ := (uliftCommPshMod.{u, v} S₀).obj (P₀ ⊗ Q₀)
  let Q₂ := (uliftCommPshMod.{u, v} S₀).obj P₀ ⊗ (uliftCommPshMod.{u, v} S₀).obj Q₀
  let eU (U : (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ) : Q₁.obj U ≅ Q₂.obj U := by
    let R₀ := S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
    let A := P₀C.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
    let B := Q₀C.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
    let toF0 : A ⊗[R₀] B →ₗ[R₀] ULift.{u, v} A ⊗[ULift.{u, v} R₀] ULift.{u, v} B :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun b ↦ ULift.up a ⊗ₜ[ULift.{u, v} R₀] ULift.up b
              map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
              map_smul' := fun r b ↦
                TensorProduct.tmul_smul (ULift.up r) (ULift.up a) (ULift.up b) }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦
            TensorProduct.add_tmul (ULift.up a₁) (ULift.up a₂) (ULift.up b)
          map_smul' := fun r a ↦ LinearMap.ext fun b ↦
            (TensorProduct.smul_tmul' (ULift.up r) (ULift.up a) (ULift.up b)).symm }
    let invF : ULift.{u, v} A ⊗[ULift.{u, v} R₀] ULift.{u, v} B →ₗ[ULift.{u, v} R₀]
        ULift.{u, v} (A ⊗[R₀] B) :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun b ↦ ULift.up (a.down ⊗ₜ[R₀] b.down)
              map_add' := fun _ _ ↦ ULift.ext (TensorProduct.tmul_add _ _ _)
              map_smul' := fun (r : ULift.{u, v} R₀) b ↦
                ULift.ext (TensorProduct.tmul_smul r.down a.down b.down) }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦
            ULift.ext (TensorProduct.add_tmul a₁.down a₂.down b.down)
          map_smul' := fun (r : ULift.{u, v} R₀) a ↦ LinearMap.ext fun b ↦
            ULift.ext (TensorProduct.smul_tmul' r.down a.down b.down).symm }
    let eLin : ULift.{u, v} (A ⊗[R₀] B) ≃ₗ[ULift.{u, v} R₀]
        ULift.{u, v} A ⊗[ULift.{u, v} R₀] ULift.{u, v} B :=
      { toFun := fun t ↦ toF0 t.down, invFun := invF
        map_add' := fun x y ↦ map_add toF0 x.down y.down
        map_smul' := fun r x ↦ map_smul toF0 r.down x.down
        left_inv := fun t ↦ by
          rcases t with ⟨t⟩
          induction t using TensorProduct.inductionOn with
          | tmul a b => rfl
          | add x y hx hy =>
            change invF (toF0 (x + y)) = ULift.up (x + y)
            rw [map_add toF0, map_add invF]; exact congrArg₂ (· + ·) hx hy
        right_inv := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul a b => rfl
          | add x y hx hy =>
            dsimp only at hx hy; rw [map_add invF]
            change toF0 ((invF x).down + (invF y).down) = x + y; rw [map_add toF0, hx, hy] }
    exact eLin.toModuleIso
  refine pshModIsoOfComponents eU fun {U V} i ↦ ?_
  apply ModuleCat.hom_ext; ext ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy =>
    exact (congrArg (eU V).hom (map_add (Q₁.map i).hom (ULift.up x) (ULift.up y))).trans
      ((map_add (eU V).hom.hom _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        ((map_add (Q₂.map i).hom _ _).symm.trans
          (congrArg (Q₂.map i) (map_add (eU U).hom.hom (ULift.up x) (ULift.up y)).symm))))

private lemma modTensorUnderlyingIso_naturality.{w} {X : TopCat.{w}}
    {S : TopCat.Sheaf CommRingCat.{w} X}
    {M M' N N' : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ (modTensorUnderlyingIso M' N').hom =
      (modTensorUnderlyingIso M N).hom ≫
        (modSh (TauCeti.SheafOfModules.ringCatSheaf S)).map (modValMap f ⊗ₘ modValMap g) :=
  SheafOfModules.tensorUnderlyingIso_naturality f g

private def uliftModTensorUnderlyingIso.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (M₀ N₀ : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)) :
    (uliftCommMod.{u, v} S₀).obj M₀ ⊗ (uliftCommMod.{u, v} S₀).obj N₀ ≅
      (modSh (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))).obj
        ((uliftCommPshMod.{u, v} S₀).obj (modVal M₀) ⊗
          (uliftCommPshMod.{u, v} S₀).obj (modVal N₀)) :=
  modTensorUnderlyingIso ((uliftCommMod.{u, v} S₀).obj M₀) ((uliftCommMod.{u, v} S₀).obj N₀)

private lemma uliftModTensorUnderlyingIso_naturality.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    {M₀ M₀' N₀ N₀' : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)}
    (f₀ : M₀ ⟶ M₀') (g₀ : N₀ ⟶ N₀') :
    ((uliftCommMod.{u, v} S₀).map f₀ ⊗ₘ (uliftCommMod.{u, v} S₀).map g₀) ≫
        (uliftModTensorUnderlyingIso.{u, v} S₀ M₀' N₀').hom =
      (uliftModTensorUnderlyingIso.{u, v} S₀ M₀ N₀).hom ≫
        (modSh (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))).map
          ((uliftCommPshMod.{u, v} S₀).map (modValMap f₀) ⊗ₘ
            (uliftCommPshMod.{u, v} S₀).map (modValMap g₀)) :=
  modTensorUnderlyingIso_naturality ((uliftCommMod.{u, v} S₀).map f₀)
    ((uliftCommMod.{u, v} S₀).map g₀)

private def uliftModTensorUnitUnderlyingIso.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (M₀ : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)) :
    (uliftCommMod.{u, v} S₀).obj M₀ ⊗
        𝟙_ (SheafOfModules.{max v u}
          (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))) ≅
      (modSh (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))).obj
        ((uliftCommPshMod.{u, v} S₀).obj (modVal M₀) ⊗ 𝟙_ (PresheafOfModules.{max v u}
          (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)).obj)) :=
  modTensorUnitUnderlyingIso ((uliftCommMod.{u, v} S₀).obj M₀)

/-- Commutative-ring specialization of `uliftModUnitIso`. -/
@[expose] public def uliftCommUnitIso.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀) :
    (uliftCommMod.{u, v} S₀).obj
        (𝟙_ (SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀))) ≅
      𝟙_ (SheafOfModules.{max v u}
        (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))) :=
  uliftModUnitIso.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀)

private def uliftModUnitPshHom.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀) :
    (uliftCommPshMod.{u, v} S₀).obj
        (modVal (𝟙_ (SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)))) ⟶
      𝟙_ (PresheafOfModules.{max v u}
        (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)).obj) :=
  modValMap (uliftCommUnitIso.{u, v} S₀).hom

private lemma modRightUnitor_hom_eq.{w} {X : TopCat.{w}} {S : TopCat.Sheaf CommRingCat.{w} X}
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)) :
    (ρ_ M).hom = (modTensorUnitUnderlyingIso M).hom ≫
      (modSh (TauCeti.SheafOfModules.ringCatSheaf S)).map (ρ_ (modVal M)).hom ≫
      (modSheafificationIso (TauCeti.SheafOfModules.ringCatSheaf S) M).hom := by
  have hU : TauCeti.SheafOfModules.sheafificationUnitIso S =
      TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf S) (𝟙_ _) :=
    Iso.ext ((TauCeti.SheafOfModules.sheafificationUnitIso_hom S).trans
      (TauCeti.SheafOfModules.sheafificationIso_hom _ _).symm)
  have h1 := SheafOfModules.rightUnitor_hom_eq M
  rw [hU] at h1
  exact h1.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (SheafOfModules.tensorUnderlyingIso_hom M (𝟙_ _)).symm))

private def uliftModShIso.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (P₀ : PresheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀).obj) :
    (modSh (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))).obj
        ((uliftCommPshMod.{u, v} S₀).obj P₀) ≅
      (uliftCommMod.{u, v} S₀).obj ((modSh (TauCeti.SheafOfModules.ringCatSheaf S₀)).obj P₀) :=
  uliftModSheafificationIso.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀) P₀

private lemma uliftModShIso_naturality.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    {P₀ Q₀ : PresheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀).obj}
    (f₀ : P₀ ⟶ Q₀) :
    (modSh (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))).map
        ((uliftCommPshMod.{u, v} S₀).map f₀) ≫ (uliftModShIso.{u, v} S₀ Q₀).hom =
      (uliftModShIso.{u, v} S₀ P₀).hom ≫
        (uliftCommMod.{u, v} S₀).map
          ((modSh (TauCeti.SheafOfModules.ringCatSheaf S₀)).map f₀) :=
  uliftModSheafificationIso_naturality.{u, v} (TauCeti.SheafOfModules.ringCatSheaf S₀) f₀

/-- Sheaf-level tensor product isomorphism
`(uliftCommMod S₀).obj (M₀ ⊗ N₀) ≅ (uliftCommMod S₀).obj M₀ ⊗ (uliftCommMod S₀).obj N₀`. -/
public def uliftModTensorIso.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (M₀ N₀ : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)) :
    (uliftCommMod.{u, v} S₀).obj (M₀ ⊗ N₀) ≅
      (uliftCommMod.{u, v} S₀).obj M₀ ⊗ (uliftCommMod.{u, v} S₀).obj N₀ :=
  (uliftCommMod.{u, v} S₀).mapIso (modTensorUnderlyingIso M₀ N₀) ≪≫
    (uliftModShIso.{u, v} S₀ (modVal M₀ ⊗ modVal N₀)).symm ≪≫
    (modSh (TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀))).mapIso
      (uliftPshModTensorIso.{u, v} S₀ (modVal M₀) (modVal N₀)) ≪≫
    (uliftModTensorUnderlyingIso.{u, v} S₀ M₀ N₀).symm

/-- Naturality of `uliftModTensorIso` in both factors. -/
public theorem uliftModTensorIso_naturality.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    {M₀ M₀' N₀ N₀' : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)}
    (f₀ : M₀ ⟶ M₀') (g₀ : N₀ ⟶ N₀') :
    (uliftCommMod.{u, v} S₀).map (f₀ ⊗ₘ g₀) ≫ (uliftModTensorIso.{u, v} S₀ M₀' N₀').hom =
      (uliftModTensorIso.{u, v} S₀ M₀ N₀).hom ≫
        ((uliftCommMod.{u, v} S₀).map f₀ ⊗ₘ (uliftCommMod.{u, v} S₀).map g₀) := by
  let Ru := TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)
  let R := TauCeti.SheafOfModules.ringCatSheaf S₀
  have hPsh : (uliftCommPshMod.{u, v} S₀).map (modValMap f₀ ⊗ₘ modValMap g₀) ≫
      (uliftPshModTensorIso.{u, v} S₀ (modVal M₀') (modVal N₀')).hom =
      (uliftPshModTensorIso.{u, v} S₀ (modVal M₀) (modVal N₀)).hom ≫
        ((uliftCommPshMod.{u, v} S₀).map (modValMap f₀) ⊗ₘ
          (uliftCommPshMod.{u, v} S₀).map (modValMap g₀)) := by
    ext U : 1; apply ModuleCat.hom_ext; ext ⟨t⟩
    induction t using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy =>
      let F1 := (uliftCommPshMod.{u, v} S₀).map (modValMap f₀ ⊗ₘ modValMap g₀)
      let F2 := (uliftPshModTensorIso.{u, v} S₀ (modVal M₀') (modVal N₀')).hom
      let G1 := (uliftPshModTensorIso.{u, v} S₀ (modVal M₀) (modVal N₀)).hom
      let G2 := (uliftCommPshMod.{u, v} S₀).map (modValMap f₀) ⊗ₘ
        (uliftCommPshMod.{u, v} S₀).map (modValMap g₀)
      exact (congrArg (F2.app U) (map_add (F1.app U).hom (ULift.up x) (ULift.up y))).trans
        ((map_add (F2.app U).hom _ _).trans ((congrArg₂ (· + ·) hx hy).trans
          ((map_add (G2.app U).hom _ _).symm.trans
            (congrArg (G2.app U) (map_add (G1.app U).hom (ULift.up x) (ULift.up y)).symm))))
  have hSh : (uliftCommMod.{u, v} S₀).map ((modSh R).map (modValMap f₀ ⊗ₘ modValMap g₀)) ≫
      (uliftModShIso.{u, v} S₀ (modVal M₀' ⊗ modVal N₀')).inv =
      (uliftModShIso.{u, v} S₀ (modVal M₀ ⊗ modVal N₀)).inv ≫
        (modSh Ru).map ((uliftCommPshMod.{u, v} S₀).map (modValMap f₀ ⊗ₘ modValMap g₀)) := by
    rw [Iso.comp_inv_eq, Category.assoc, uliftModShIso_naturality, Iso.inv_hom_id_assoc]
  have hT : (modSh Ru).map ((uliftCommPshMod.{u, v} S₀).map (modValMap f₀) ⊗ₘ
        (uliftCommPshMod.{u, v} S₀).map (modValMap g₀)) ≫
      (uliftModTensorUnderlyingIso.{u, v} S₀ M₀' N₀').inv =
      (uliftModTensorUnderlyingIso.{u, v} S₀ M₀ N₀).inv ≫
        ((uliftCommMod.{u, v} S₀).map f₀ ⊗ₘ (uliftCommMod.{u, v} S₀).map g₀) := by
    rw [Iso.comp_inv_eq, Category.assoc, uliftModTensorUnderlyingIso_naturality,
      Iso.inv_hom_id_assoc]
  simp only [uliftModTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← (uliftCommMod.{u, v} S₀).map_comp_assoc, modTensorUnderlyingIso_naturality f₀ g₀,
    (uliftCommMod.{u, v} S₀).map_comp_assoc, reassoc_of% hSh, ← Functor.map_comp_assoc, hPsh,
    Functor.map_comp_assoc, hT]

/-- Compatibility of `uliftModTensorIso` with the right unitor `ρ_`. -/
public theorem uliftModTensorIso_rightUnitor.{u, v} {X₀ : TopCat.{v}}
    (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (M₀ : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)) :
    (uliftModTensorIso.{u, v} S₀ M₀ (𝟙_ _)).hom ≫
        ((uliftCommMod.{u, v} S₀).obj M₀ ◁ (uliftCommUnitIso.{u, v} S₀).hom) ≫
        (ρ_ ((uliftCommMod.{u, v} S₀).obj M₀)).hom =
      (uliftCommMod.{u, v} S₀).map (ρ_ M₀).hom := by
  let R := TauCeti.SheafOfModules.ringCatSheaf S₀
  let Ru := TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)
  let M := (uliftCommMod.{u, v} S₀).obj M₀
  let MP := (uliftCommPshMod.{u, v} S₀).obj (modVal M₀)
  have hPsh :
      (uliftPshModTensorIso.{u, v} S₀ (modVal M₀) (modVal (𝟙_ (SheafOfModules.{v} R)))).hom ≫
      (MP ◁ uliftModUnitPshHom.{u, v} S₀) ≫ (ρ_ MP).hom =
      (uliftCommPshMod.{u, v} S₀).map (ρ_ (modVal M₀)).hom := by
    ext U : 1; apply ModuleCat.hom_ext; ext ⟨t⟩
    induction t using TensorProduct.inductionOn with
    | tmul m r => rfl
    | add x y hx hy =>
      let F1 := (uliftPshModTensorIso.{u, v} S₀ (modVal M₀)
        (modVal (𝟙_ (SheafOfModules.{v} R)))).hom
      let F2 := MP ◁ uliftModUnitPshHom.{u, v} S₀
      let F3 := (ρ_ MP).hom
      let G := (uliftCommPshMod.{u, v} S₀).map (ρ_ (modVal M₀)).hom
      exact (congrArg (F3.app U) (congrArg (F2.app U)
        (map_add (F1.app U).hom (ULift.up x) (ULift.up y)))).trans
        ((congrArg (F3.app U) (map_add (F2.app U).hom _ _)).trans
          ((map_add (F3.app U).hom _ _).trans ((congrArg₂ (· + ·) hx hy).trans
            (map_add (G.app U).hom (ULift.up x) (ULift.up y)).symm)))
  have hShId : (uliftModShIso.{u, v} S₀ (modVal M₀)).hom ≫
      (uliftCommMod.{u, v} S₀).map (modSheafificationIso R M₀).hom =
      (modSheafificationIso Ru M).hom := by
    let adj := PresheafOfModules.sheafificationAdjunction (R := Ru) (𝟙 Ru.obj)
    apply (adj.homEquiv MP M).injective
    change adj.unit.app MP ≫ (uliftModShIso.{u, v} S₀ (modVal M₀)).hom.val ≫
        ((uliftCommMod.{u, v} S₀).map (modSheafificationIso R M₀).hom).val =
      adj.unit.app MP ≫ modValMap (modSheafificationIso Ru M).hom
    have hL := uliftModSheafificationIso_unit_comp.{u, v} R (modVal M₀)
    have hR0 := modSheafificationIso_right_triangle R M₀
    have hR1 := modSheafificationIso_right_triangle Ru M
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (uliftCommPshMod.{u, v} S₀).map
      (modValMap (modSheafificationIso R M₀).hom)) hL).trans ?_
    refine ((uliftCommPshMod.{u, v} S₀).map_comp _ _).symm.trans ?_
    exact ((congrArg (uliftCommPshMod.{u, v} S₀).map hR0).trans
      ((uliftCommPshMod.{u, v} S₀).map_id (modVal M₀))).trans hR1.symm
  have h1 : (uliftModTensorUnderlyingIso.{u, v} S₀ M₀ (𝟙_ (SheafOfModules.{v} R))).inv ≫
      (M ◁ (uliftCommUnitIso.{u, v} S₀).hom) ≫
      (uliftModTensorUnitUnderlyingIso.{u, v} S₀ M₀).hom =
      (modSh Ru).map (MP ◁ uliftModUnitPshHom.{u, v} S₀) := by
    rw [Iso.inv_comp_eq, ← id_tensorHom]
    exact modTensorUnderlyingIso_naturality (𝟙 M) (uliftCommUnitIso.{u, v} S₀).hom
  have hρL : (ρ_ M).hom = (uliftModTensorUnitUnderlyingIso.{u, v} S₀ M₀).hom ≫
      (modSh Ru).map (ρ_ MP).hom ≫ (modSheafificationIso Ru M).hom :=
    modRightUnitor_hom_eq M
  have hρR : (ρ_ M₀).hom = (modTensorUnderlyingIso M₀ (𝟙_ (SheafOfModules.{v} R))).hom ≫
      (modSh R).map (ρ_ (modVal M₀)).hom ≫ (modSheafificationIso R M₀).hom :=
    modRightUnitor_hom_eq M₀
  rw [hρL, hρR, (uliftCommMod.{u, v} S₀).map_comp, (uliftCommMod.{u, v} S₀).map_comp]
  simp only [uliftModTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  congr 1; rw [reassoc_of% h1, ← Functor.map_comp_assoc]
  have hPsh' : ((uliftPshModTensorIso.{u, v} S₀ (modVal M₀)
      (modVal (𝟙_ (SheafOfModules.{v} R)))).hom ≫ (MP ◁ uliftModUnitPshHom.{u, v} S₀)) ≫
      (ρ_ MP).hom = (uliftCommPshMod.{u, v} S₀).map (ρ_ (modVal M₀)).hom :=
    (Category.assoc _ _ _).trans hPsh
  have hM : (modSh Ru).map
        ((uliftPshModTensorIso.{u, v} S₀ (modVal M₀) (modVal (𝟙_ (SheafOfModules.{v} R)))).hom ≫
          (MP ◁ uliftModUnitPshHom.{u, v} S₀)) ≫
      (modSh Ru).map (ρ_ MP).hom =
      (modSh Ru).map ((uliftCommPshMod.{u, v} S₀).map (ρ_ (modVal M₀)).hom) :=
    ((modSh Ru).map_comp _ _).symm.trans (congrArg _ hPsh')
  have hN := uliftModShIso_naturality.{u, v} S₀ (ρ_ (modVal M₀)).hom
  refine (congrArg ((uliftModShIso.{u, v} S₀ _).inv ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hM))).trans ?_
  refine (congrArg ((uliftModShIso.{u, v} S₀ _).inv ≫ ·)
    (congrArg (_ ≫ ·) hShId.symm)).trans ?_
  refine (congrArg ((uliftModShIso.{u, v} S₀ _).inv ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hN))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (uliftCommMod.{u, v} S₀).map (modSheafificationIso R M₀).hom)
      ((uliftModShIso.{u, v} S₀ (modVal M₀ ⊗ modVal (𝟙_ (SheafOfModules.{v} R)))).inv_hom_id_assoc
        _))

/-- `uliftCommMod` commutes with `SheafOfModules.exteriorPower`. -/
public def uliftModExteriorPowerIso.{u, v} {X₀ : TopCat.{v}} (S₀ : TopCat.Sheaf CommRingCat.{v} X₀)
    (n : ℕ) (M₀ : SheafOfModules.{v} (TauCeti.SheafOfModules.ringCatSheaf S₀)) :
    (uliftCommMod.{u, v} S₀).obj ((SheafOfModules.exteriorPower S₀ n).obj M₀) ≅
      (SheafOfModules.exteriorPower (uliftCommRingSheaf.{u, v} S₀) n).obj
        ((uliftCommMod.{u, v} S₀).obj M₀) := by
  let Ru := TauCeti.SheafOfModules.ringCatSheaf (uliftCommRingSheaf.{u, v} S₀)
  let P₀ : PresheafOfModulesOfCommRing.{v} S₀.obj := modVal M₀
  let P : PresheafOfModulesOfCommRing.{max v u} (uliftCommRingSheaf.{u, v} S₀).obj :=
    modVal ((uliftCommMod.{u, v} S₀).obj M₀)
  let Q₁ : PresheafOfModules.{max v u} Ru.obj :=
    (uliftCommPshMod.{u, v} S₀).obj ((PresheafOfModulesOfCommRing.exteriorPower n).obj P₀)
  let Q₂ : PresheafOfModules.{max v u} Ru.obj :=
    (PresheafOfModulesOfCommRing.exteriorPower n).obj P
  let eLin (U : (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ) :
      let R₀ := S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
      let A := P₀.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
      ULift.{u, v} (⋀[R₀]^n A) ≃ₗ[ULift.{u, v} R₀] ⋀[ULift.{u, v} R₀]^n (ULift.{u, v} A) :=
    uliftExteriorPowerEquiv.{u, v}
      (S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))) n
      (P₀.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop)))
  let eU (U : (Opens (TopCat.uliftFunctor.{u, v}.obj X₀))ᵒᵖ) : Q₁.obj U ≅ Q₂.obj U :=
    (eLin U).toModuleIso
  let ePsh : Q₁ ≅ Q₂ := by
    refine pshModIsoOfComponents eU fun {U V} i ↦ ?_
    let R₀ := S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
    let A := P₀.obj (op ((uliftOpensEquiv.{u, v} X₀).symm U.unop))
    apply ModuleCat.hom_ext; ext ⟨x⟩
    obtain ⟨t, rfl⟩ :=
      _root_.exteriorPower.fromTensorPower_surjective (R := R₀) (M := A) n x
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r v_vec =>
      rw [map_smul, _root_.exteriorPower.fromTensorPower_tprod]
      let f₀ : op ((uliftOpensEquiv.{u, v} X₀).symm U.unop) ⟶
          op ((uliftOpensEquiv.{u, v} X₀).symm V.unop) :=
        (homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone i.unop.le)).op
      let rU : Ru.obj.obj U := ULift.up.{u, v} r
      let wU : Q₁.obj U := ULift.up (_root_.exteriorPower.ιMulti R₀ n v_vec)
      have hL : (eU V).hom (Q₁.map i (rU • wU)) =
          Ru.obj.map i rU • (eU V).hom (Q₁.map i wU) :=
        (congrArg (eU V).hom (Q₁.map_smul i rU wU)).trans (map_smul (eU V).hom.hom _ _)
      have hR : Q₂.map i ((eU U).hom (rU • wU)) =
          Ru.obj.map i rU • Q₂.map i ((eU U).hom wU) :=
        (congrArg (Q₂.map i) (map_smul (eU U).hom.hom rU wU)).trans (Q₂.map_smul i rU _)
      refine hL.trans (Eq.trans ?_ hR.symm); congr 1
      have h1 := PresheafOfModulesOfCommRing.exteriorPowerObjMap_mk P₀ n f₀ v_vec
      let R₁ := S₀.obj.obj (op ((uliftOpensEquiv.{u, v} X₀).symm V.unop))
      let A₁ := P₀.obj (op ((uliftOpensEquiv.{u, v} X₀).symm V.unop))
      have h2 := uliftExteriorPowerEquiv_ιMulti.{u, v} R₁ n A₁
        (fun j ↦ (P₀.map f₀ (v_vec j) : A₁))
      have h3 := uliftExteriorPowerEquiv_ιMulti.{u, v} R₀ n A v_vec
      have h4 := PresheafOfModulesOfCommRing.exteriorPowerObjMap_mk P n i
        (fun j ↦ ULift.up (v_vec j))
      exact (congrArg (fun z ↦ eLin V (ULift.up z)) h1).trans (h2.trans
        (h4.symm.trans (congrArg (PresheafOfModulesOfCommRing.exteriorPowerObjMap P n i) h3.symm)))
    | add a b ha hb =>
      rw [map_add]
      exact (congrArg (eU V).hom (map_add (Q₁.map i).hom _ _)).trans
        ((map_add (eU V).hom.hom _ _).trans ((congrArg₂ (· + ·) ha hb).trans
          ((map_add (Q₂.map i).hom _ _).symm.trans
            (congrArg (Q₂.map i) (map_add (eU U).hom.hom _ _).symm))))
  exact (uliftCommMod.{u, v} S₀).mapIso (SheafOfModules.exteriorPowerIso n M₀) ≪≫
    (uliftModShIso.{u, v} S₀ _).symm ≪≫
    (modSh Ru).mapIso ePsh ≪≫
    (SheafOfModules.exteriorPowerIso n ((uliftCommMod.{u, v} S₀).obj M₀)).symm

end TensorAndExteriorPower

end PaperLib.AlgebraicGeometry.Modules
