module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Stalks

/-!
# Exactness of Flat Locally Ringed Space Pullbacks

This module proves that pulling back quasi-coherent `𝒪_X`-modules along a morphism of locally
ringed spaces `ι : Z ⟶ X.toLocallyRingedSpace` whose stalk maps are all flat preserves
monomorphisms and short exact sequences.

## Main declarations

* `AlgebraicGeometry.Kollar.mono_modulePullback_of_flat_stalks`: `modulePullback ι` preserves
  monomorphisms between quasi-coherent `𝒪_X`-modules when every stalk map of `ι` is flat.
* `AlgebraicGeometry.Kollar.shortExact_map_modulePullback_of_flat_stalks`: `modulePullback ι`
  preserves short exact sequences whose first two terms are quasi-coherent when every stalk map of
  `ι` is flat.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite
open scoped ChangeOfRings

namespace AlgebraicGeometry.Kollar

universe u

private lemma toRingCatSheafHom_app {Z W : LocallyRingedSpace.{u}} (f : Z ⟶ W)
    (U : (Opens W.toSheafedSpace)ᵒᵖ) :
    (f.toRingCatSheafHom.hom.app U).hom = (f.c.app U).hom := by
  rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def]
  rfl

private def unres {A B : Type u} [Ring A] [Ring B] {f : A →+* B} {M : ModuleCat.{u} B}
    (x : (ModuleCat.restrictScalars f).obj M) : M := x

private def res {A B : Type u} [Ring A] [Ring B] {f : A →+* B} {M : ModuleCat.{u} B}
    (x : M) : (ModuleCat.restrictScalars f).obj M := x

private lemma extendScalars_homEquiv_unit_apply {A B : CommRingCat.{u}} (f : A →+* B)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (φ : (ModuleCat.extendScalars f).obj M ⟶ N) (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N φ) m =
      res (φ (unres ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m))) := by
  rw [Adjunction.homEquiv_unit]
  rfl

private lemma extendScalars_homEquiv_symm_unit {A B : CommRingCat.{u}} (f : A →+* B)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (g : M ⟶ (ModuleCat.restrictScalars f).obj N) (m : M) :
    ((((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm g)
      (unres ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m))) = unres (f := f) (g m) := by
  have h := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (unres (f := f)) (ConcreteCategory.congr_hom h m)

private lemma extendScalars_hom_ext {A B : CommRingCat.{u}} (f : A →+* B)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {α β : (ModuleCat.extendScalars f).obj M ⟶ N}
    (h : ∀ m : M, α (unres ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m)) =
      β (unres ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m))) : α = β := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).injective
  ext m
  rw [extendScalars_homEquiv_unit_apply, extendScalars_homEquiv_unit_apply]
  exact congrArg (res (f := f)) (h m)

private lemma extendScalars_map_unit {A B : CommRingCat.{u}} (f : A →+* B)
    {M N : ModuleCat.{u} A} (g : M ⟶ N) (m : M) :
    ((ModuleCat.extendScalars f).map g)
      (unres ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m)) =
      unres ((ModuleCat.extendRestrictScalarsAdj f).unit.app N (g m)) :=
  congrArg (unres (f := f))
    (ConcreteCategory.congr_hom ((ModuleCat.extendRestrictScalarsAdj f).unit.naturality g) m).symm

section AffineCase

private noncomputable def ringCatSheafIso (Z : LocallyRingedSpace.{u}) :
    (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u}) ≅ Z.toSheafedSpace.ringCatSheaf.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext a; rfl)

variable {R : CommRingCat.{u}} (Z : LocallyRingedSpace.{u})
  (θ : R ⟶ Z.presheaf.obj (op ⊤))

private noncomputable def ringMapToOpen (U : (Opens Z.toSheafedSpace)ᵒᵖ) :
    R →+* Z.presheaf.obj U :=
  (θ ≫ Z.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op).hom

private lemma ringMapToOpen_top : ringMapToOpen Z θ (op ⊤) = θ.hom := by
  ext r
  change Z.presheaf.map (𝟙 (op (⊤ : Opens Z.toSheafedSpace))) (θ r) = θ r
  rw [Z.presheaf.map_id]
  rfl

private lemma ringMapToOpen_comp {U V : (Opens Z.toSheafedSpace)ᵒᵖ} (i : U ⟶ V) :
    (Z.presheaf.map i).hom.comp (ringMapToOpen Z θ U) = ringMapToOpen Z θ V := by
  ext r
  change Z.presheaf.map i (Z.presheaf.map (homOfLE le_top).op (θ r)) =
    Z.presheaf.map (homOfLE le_top).op (θ r)
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private noncomputable def constTensorMap (M₀ : ModuleCat.{u} R)
    {U V : (Opens Z.toSheafedSpace)ᵒᵖ} (i : U ⟶ V) :
    (ModuleCat.extendScalars (ringMapToOpen Z θ U)).obj M₀ ⟶
      (ModuleCat.restrictScalars (Z.presheaf.map i).hom).obj
        ((ModuleCat.extendScalars (ringMapToOpen Z θ V)).obj M₀) :=
  ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).homEquiv _ _).symm <|
    (ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ V)).unit.app M₀ ≫
      (ModuleCat.restrictScalarsComp' (ringMapToOpen Z θ U) (Z.presheaf.map i).hom
        (ringMapToOpen Z θ V) (ringMapToOpen_comp Z θ i).symm).hom.app _

private lemma constTensorMap_unit (M₀ : ModuleCat.{u} R)
    {U V : (Opens Z.toSheafedSpace)ᵒᵖ} (i : U ⟶ V) (m : M₀) :
    unres (constTensorMap Z θ M₀ i
      (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).unit.app M₀ m))) =
    unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ V)).unit.app M₀ m) :=
  congrArg (unres (f := (Z.presheaf.map i).hom))
    (extendScalars_homEquiv_symm_unit (ringMapToOpen Z θ U) _ m)

private noncomputable def constTensorPresheafObj (M₀ : ModuleCat.{u} R) :
    PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u}) where
  obj U := (ModuleCat.extendScalars (ringMapToOpen Z θ U)).obj M₀
  map {U V} i := constTensorMap Z θ M₀ i
  map_id U := by
    apply extendScalars_hom_ext
    intro m
    exact congrArg (res (f := (Z.presheaf.map (𝟙 U)).hom)) (constTensorMap_unit Z θ M₀ (𝟙 U) m)
  map_comp {U V W} i j := by
    apply extendScalars_hom_ext
    intro m
    have h1 := constTensorMap_unit Z θ M₀ (i ≫ j) m
    have h2 := constTensorMap_unit Z θ M₀ i m
    have h3 := constTensorMap_unit Z θ M₀ j m
    have h4 : unres (constTensorMap Z θ M₀ j (unres (constTensorMap Z θ M₀ i
        (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).unit.app M₀ m))))) =
      unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ W)).unit.app M₀ m) :=
      (congrArg (fun t ↦ unres (constTensorMap Z θ M₀ j t)) h2).trans h3
    exact congrArg (res (f := (Z.presheaf.map (i ≫ j)).hom)) (h1.trans h4.symm)

private noncomputable def constTensorPresheaf :
    ModuleCat.{u} R ⥤ PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u}) where
  obj := constTensorPresheafObj Z θ
  map {M₀ N₀} f :=
    { app := fun U ↦ (ModuleCat.extendScalars (ringMapToOpen Z θ U)).map f
      naturality := fun {U V} i ↦ by
        apply extendScalars_hom_ext
        intro m
        have hL : unres (((constTensorPresheafObj Z θ M₀).map i ≫
            (ModuleCat.restrictScalars (Z.presheaf.map i).hom).map
              ((ModuleCat.extendScalars (ringMapToOpen Z θ V)).map f))
            (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).unit.app M₀ m))) =
          unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ V)).unit.app N₀ (f m)) :=
          (congrArg ((ModuleCat.extendScalars (ringMapToOpen Z θ V)).map f)
            (constTensorMap_unit Z θ M₀ i m)).trans
            (extendScalars_map_unit (ringMapToOpen Z θ V) f m)
        have hR : unres ((((ModuleCat.extendScalars (ringMapToOpen Z θ U)).map f ≫
            (constTensorPresheafObj Z θ N₀).map i))
            (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).unit.app M₀ m))) =
          unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ V)).unit.app N₀ (f m)) :=
          (congrArg (fun t ↦ unres (constTensorMap Z θ N₀ i t))
            (extendScalars_map_unit (ringMapToOpen Z θ U) f m)).trans
            (constTensorMap_unit Z θ N₀ i (f m))
        exact congrArg (res (f := (Z.presheaf.map i).hom)) (hL.trans hR.symm) }
  map_id M₀ := by
    ext U : 1
    exact (ModuleCat.extendScalars (ringMapToOpen Z θ U)).map_id M₀
  map_comp f g := by
    ext U : 1
    exact (ModuleCat.extendScalars (ringMapToOpen Z θ U)).map_comp f g

private noncomputable def presheafGlobalSectionsRestrict :
    PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u}) ⥤ ModuleCat.{u} R where
  obj P := (ModuleCat.restrictScalars θ.hom).obj (P.obj (op ⊤))
  map f := (ModuleCat.restrictScalars θ.hom).map (f.app (op ⊤))

private noncomputable def constTensorAdjInvApp {M₀ : ModuleCat.{u} R}
    {P : PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u})}
    (β : M₀ ⟶ (presheafGlobalSectionsRestrict Z θ).obj P)
    (U : (Opens Z.toSheafedSpace)ᵒᵖ) :
    ((constTensorPresheaf Z θ).obj M₀).obj U ⟶ P.obj U :=
  ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).homEquiv _ _).symm <|
    β ≫ (ModuleCat.restrictScalars θ.hom).map (P.map (homOfLE le_top).op) ≫
      (ModuleCat.restrictScalarsComp' θ.hom
        (Z.presheaf.map (homOfLE le_top).op).hom
        (ringMapToOpen Z θ U) rfl).inv.app _

private lemma constTensorAdjInvApp_unit {M₀ : ModuleCat.{u} R}
    {P : PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u})}
    (β : M₀ ⟶ (presheafGlobalSectionsRestrict Z θ).obj P)
    (U : (Opens Z.toSheafedSpace)ᵒᵖ) (m : M₀) :
    constTensorAdjInvApp Z θ β U
      (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).unit.app M₀ m)) =
    unres (P.map (homOfLE le_top).op (unres (β m))) :=
  extendScalars_homEquiv_symm_unit (ringMapToOpen Z θ U) _ m

private noncomputable def constTensorPresheafAdj :
    constTensorPresheaf Z θ ⊣ presheafGlobalSectionsRestrict Z θ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M₀ P ↦
        { toFun := fun α ↦
            ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op ⊤))).homEquiv M₀
              (P.obj (op ⊤)) (α.app (op ⊤))) ≫
              (ModuleCat.restrictScalarsCongr (ringMapToOpen_top Z θ)).hom.app (P.obj (op ⊤))
          invFun := fun β ↦
            { app := constTensorAdjInvApp Z θ β
              naturality := fun {U V} i ↦ by
                apply extendScalars_hom_ext
                intro m
                have hL : unres ((((constTensorPresheaf Z θ).obj M₀).map i ≫
                    (ModuleCat.restrictScalars (Z.presheaf.map i).hom).map
                      (constTensorAdjInvApp Z θ β V))
                    (unres ((ModuleCat.extendRestrictScalarsAdj
                      (ringMapToOpen Z θ U)).unit.app M₀ m))) =
                  unres (P.map (homOfLE le_top).op (unres (β m))) :=
                  (congrArg (constTensorAdjInvApp Z θ β V) (constTensorMap_unit Z θ M₀ i m)).trans
                    (constTensorAdjInvApp_unit Z θ β V m)
                have hR : unres ((constTensorAdjInvApp Z θ β U ≫ P.map i)
                    (unres ((ModuleCat.extendRestrictScalarsAdj
                      (ringMapToOpen Z θ U)).unit.app M₀ m))) =
                  unres (P.map i (unres (P.map (homOfLE le_top).op (unres (β m))))) :=
                  congrArg (fun t ↦ unres (P.map i t)) (constTensorAdjInvApp_unit Z θ β U m)
                have hcomp := PresheafOfModules.map_comp_apply P (homOfLE le_top).op i
                  (unres (β m))
                have heq : (homOfLE le_top : U.unop ⟶ ⊤).op ≫ i =
                    (homOfLE le_top : V.unop ⟶ ⊤).op := by
                  apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
                rw [heq] at hcomp
                exact congrArg (res (f := (Z.presheaf.map i).hom))
                  (hL.trans ((congrArg unres hcomp).trans hR.symm)) }
          left_inv := fun α ↦ by
            ext U : 1
            apply extendScalars_hom_ext
            intro m
            have h1 := constTensorAdjInvApp_unit Z θ
              (((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op ⊤))).homEquiv M₀
                (P.obj (op ⊤)) (α.app (op ⊤))) ≫
                (ModuleCat.restrictScalarsCongr (ringMapToOpen_top Z θ)).hom.app (P.obj (op ⊤)))
              U m
            have htop : unres ((((ModuleCat.extendRestrictScalarsAdj
                (ringMapToOpen Z θ (op ⊤))).homEquiv M₀ (P.obj (op ⊤)) (α.app (op ⊤))) ≫
                (ModuleCat.restrictScalarsCongr (ringMapToOpen_top Z θ)).hom.app
                  (P.obj (op ⊤))) m) =
              α.app (op ⊤) (unres ((ModuleCat.extendRestrictScalarsAdj
                (ringMapToOpen Z θ (op ⊤))).unit.app M₀ m)) :=
              congrArg (unres (f := ringMapToOpen Z θ (op ⊤)))
                (extendScalars_homEquiv_unit_apply (ringMapToOpen Z θ (op ⊤)) (α.app (op ⊤)) m)
            let iU : (op ⊤ : (Opens Z.toSheafedSpace)ᵒᵖ) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
            have hnat := congrArg (unres (f := (Z.presheaf.map iU).hom))
              (PresheafOfModules.naturality_apply α iU
                (unres ((ModuleCat.extendRestrictScalarsAdj
                  (ringMapToOpen Z θ (op ⊤))).unit.app M₀ m)))
            have hmap := constTensorMap_unit Z θ M₀ iU m
            exact h1.trans ((congrArg (fun t ↦ unres (P.map iU t)) htop).trans
              (hnat.symm.trans (congrArg (α.app U) hmap)))
          right_inv := fun β ↦ by
            ext m
            have h1 : unres ((((ModuleCat.extendRestrictScalarsAdj
                (ringMapToOpen Z θ (op ⊤))).homEquiv M₀ (P.obj (op ⊤))
                (constTensorAdjInvApp Z θ β (op ⊤))) ≫
                (ModuleCat.restrictScalarsCongr (ringMapToOpen_top Z θ)).hom.app
                  (P.obj (op ⊤))) m) =
              unres (P.map (homOfLE (le_refl (⊤ : Opens Z.toSheafedSpace))).op (unres (β m))) :=
              (congrArg (unres (f := ringMapToOpen Z θ (op ⊤)))
                (extendScalars_homEquiv_unit_apply (ringMapToOpen Z θ (op ⊤))
                  (constTensorAdjInvApp Z θ β (op ⊤)) m)).trans
                (constTensorAdjInvApp_unit Z θ β (op ⊤) m)
            have hid : (homOfLE (le_refl (⊤ : Opens Z.toSheafedSpace))).op = 𝟙 (op ⊤) := rfl
            have h2 : unres (P.map (homOfLE (le_refl (⊤ : Opens Z.toSheafedSpace))).op
                (unres (β m))) = unres (β m) := by
              rw [hid, P.map_id]
              rfl
            exact congrArg (res (f := θ.hom)) (h1.trans h2) }
      homEquiv_naturality_left_symm := fun {M₀ N₀ P} f g ↦ by
        ext U : 1
        apply extendScalars_hom_ext
        intro m
        have hL : (((constTensorPresheaf Z θ).map f).app U ≫ constTensorAdjInvApp Z θ g U)
            (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ U)).unit.app M₀ m)) =
          unres (P.map (homOfLE le_top).op (unres (g (f m)))) :=
          (congrArg (constTensorAdjInvApp Z θ g U)
            (extendScalars_map_unit (ringMapToOpen Z θ U) f m)).trans
            (constTensorAdjInvApp_unit Z θ g U (f m))
        exact hL.trans (constTensorAdjInvApp_unit Z θ (f ≫ g) U m).symm
      homEquiv_naturality_right := fun f g ↦ by
        ext m
        rfl }

private noncomputable def constTensorSheaf :
    ModuleCat.{u} R ⥤ SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf :=
  constTensorPresheaf Z θ ⋙
    PresheafOfModules.sheafification (R := Z.toSheafedSpace.ringCatSheaf)
      (ringCatSheafIso Z).hom

private noncomputable def constTensorPresheafStalkEquiv (z : Z.carrier) (M₀ : ModuleCat.{u} R) :
    let htop : z ∈ (⊤ : Opens Z.toSheafedSpace) := Opens.mem_top z
    let θz : R →+* Z.presheaf.stalk z := (θ ≫ Z.presheaf.germ ⊤ z htop).hom
    ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := Z.carrier)
        ((constTensorPresheaf Z θ).obj M₀).presheaf z) ≃ₗ[Z.presheaf.stalk z]
      (ModuleCat.extendScalars θz).obj M₀ := by
  intro htop θz
  let P : PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u}) :=
    (constTensorPresheaf Z θ).obj M₀
  let u (U : Opens Z.toSheafedSpace) (m₀ : M₀) : P.obj (op U) :=
    unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op U))).unit.app M₀ m₀)
  let uz (m₀ : M₀) : (ModuleCat.extendScalars θz).obj M₀ :=
    unres ((ModuleCat.extendRestrictScalarsAdj θz).unit.app M₀ m₀)
  let mapU (U : Opens Z.toSheafedSpace) (hx : z ∈ U) :
      P.obj (op U) ⟶ (ModuleCat.restrictScalars (Z.presheaf.germ U z hx).hom).obj
        ((ModuleCat.extendScalars θz).obj M₀) :=
    ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op U))).homEquiv _ _).symm <|
      (ModuleCat.extendRestrictScalarsAdj θz).unit.app M₀ ≫
        (ModuleCat.restrictScalarsComp' (ringMapToOpen Z θ (op U)) (Z.presheaf.germ U z hx).hom
          θz (by
            ext r
            exact (Z.presheaf.germ_res_apply (homOfLE le_top) z hx (θ r)).symm)).hom.app _
  let mapUAdd (U : Opens Z.toSheafedSpace) (hx : z ∈ U) :
      P.obj (op U) →+ (ModuleCat.extendScalars θz).obj M₀ :=
    { toFun := fun t ↦ unres (mapU U hx t)
      map_zero' := congrArg (unres (f := (Z.presheaf.germ U z hx).hom)) (mapU U hx).hom.map_zero
      map_add' := fun a b ↦
        congrArg (unres (f := (Z.presheaf.germ U z hx).hom)) ((mapU U hx).hom.map_add a b) }
  have hmapU_unit (U : Opens Z.toSheafedSpace) (hx : z ∈ U) (m₀ : M₀) :
      unres (mapU U hx (u U m₀)) = uz m₀ :=
    congrArg (unres (f := (Z.presheaf.germ U z hx).hom))
      (extendScalars_homEquiv_symm_unit (ringMapToOpen Z θ (op U)) _ m₀)
  let fwd : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := Z.carrier) P.presheaf z) →ₗ[
      Z.presheaf.stalk z] (ModuleCat.extendScalars θz).obj M₀ :=
    PresheafOfModules.stalkLiftCommRing (S := Z.presheaf) (N := P) z mapUAdd
      (fun {U V} i hx m ↦ by
        let hlin : P.obj (op V) ⟶
            (ModuleCat.restrictScalars (Z.presheaf.germ V z (i.le hx)).hom).obj
              ((ModuleCat.extendScalars θz).obj M₀) :=
          P.map i.op ≫ (ModuleCat.restrictScalars (Z.presheaf.map i.op).hom).map (mapU U hx) ≫
            (ModuleCat.restrictScalarsComp' (Z.presheaf.map i.op).hom (Z.presheaf.germ U z hx).hom
              (Z.presheaf.germ V z (i.le hx)).hom (by
                ext r; exact (Z.presheaf.germ_res_apply i z hx r).symm)).inv.app _
        have heq : hlin = mapU V (i.le hx) := by
          apply extendScalars_hom_ext
          intro m₀
          have hL : unres (hlin (u V m₀)) = uz m₀ :=
            (congrArg (fun t ↦ unres (mapU U hx t)) (constTensorMap_unit Z θ M₀ i.op m₀)).trans
              (hmapU_unit U hx m₀)
          exact congrArg (res (f := (Z.presheaf.germ V z (i.le hx)).hom))
            (hL.trans (hmapU_unit V (i.le hx) m₀).symm)
        exact congrArg (unres (f := (Z.presheaf.germ V z (i.le hx)).hom))
          (ConcreteCategory.congr_hom heq m))
      (fun U hx r m ↦
        congrArg (unres (f := (Z.presheaf.germ U z hx).hom)) ((mapU U hx).hom.map_smul r m))
  let SMod : ModuleCat.{u} (Z.presheaf.stalk z) :=
    ModuleCat.of (Z.presheaf.stalk z)
      ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := Z.carrier) P.presheaf z)
  let germTop : P.obj (op ⊤) →+ SMod :=
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) P.presheaf ⊤ z htop).hom
  let bwdHom : (ModuleCat.extendScalars θz).obj M₀ ⟶ SMod :=
    ((ModuleCat.extendRestrictScalarsAdj θz).homEquiv _ _).symm <|
      ModuleCat.ofHom
        (X := M₀)
        (Y := (ModuleCat.restrictScalars θz).obj SMod)
        { toFun := fun m₀ ↦ res (f := θz) (M := SMod) (germTop (u ⊤ m₀))
          map_add' := fun m₁ m₂ ↦ by
            have hadd : u ⊤ (m₁ + m₂) = u ⊤ m₁ + u ⊤ m₂ :=
              congrArg (unres (f := ringMapToOpen Z θ (op ⊤)))
                (((ModuleCat.extendRestrictScalarsAdj
                  (ringMapToOpen Z θ (op ⊤))).unit.app M₀).hom.map_add m₁ m₂)
            exact congrArg (res (f := θz) (M := SMod))
              ((congrArg germTop hadd).trans (germTop.map_add (u ⊤ m₁) (u ⊤ m₂)))
          map_smul' := fun r m₀ ↦ by
            have hsmul : u ⊤ (r • m₀) = ringMapToOpen Z θ (op ⊤) r • u ⊤ m₀ :=
              congrArg (unres (f := ringMapToOpen Z θ (op ⊤)))
                (((ModuleCat.extendRestrictScalarsAdj
                  (ringMapToOpen Z θ (op ⊤))).unit.app M₀).hom.map_smul r m₀)
            have h2 := P.germ_smul (R := Z.presheaf) z ⊤ htop (ringMapToOpen Z θ (op ⊤) r) (u ⊤ m₀)
            have h3 : (Z.presheaf.germ ⊤ z htop) (ringMapToOpen Z θ (op ⊤) r) = θz r :=
              Z.presheaf.germ_res_apply (homOfLE le_top) z htop (θ r)
            exact congrArg (res (f := θz) (M := SMod))
              ((congrArg germTop hsmul).trans (h2.trans (congrArg (· • germTop (u ⊤ m₀)) h3))) }
  have hbwd_unit (m₀ : M₀) :
      bwdHom (uz m₀) = germTop (u ⊤ m₀) :=
    extendScalars_homEquiv_symm_unit θz _ m₀
  refine LinearEquiv.ofLinearMap fwd bwdHom.hom ?_ ?_
  · have hlin : bwdHom ≫ ModuleCat.ofHom fwd = 𝟙 _ := by
      apply extendScalars_hom_ext
      intro m₀
      have h1 : (bwdHom ≫ ModuleCat.ofHom fwd) (uz m₀) = fwd (germTop (u ⊤ m₀)) :=
        congrArg fwd (hbwd_unit m₀)
      have h2 : fwd (germTop (u ⊤ m₀)) = mapUAdd ⊤ htop (u ⊤ m₀) :=
        PresheafOfModules.stalkLiftCommRing_germ (S := Z.presheaf) (N := P) z mapUAdd _ _ ⊤ htop
          (u ⊤ m₀)
      exact h1.trans (h2.trans (hmapU_unit ⊤ htop m₀))
    exact congrArg ModuleCat.Hom.hom hlin
  · ext y
    obtain ⟨U, hxU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) P.presheaf y
    have hstep : fwd (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) P.presheaf U z hxU m) =
        mapUAdd U hxU m :=
      PresheafOfModules.stalkLiftCommRing_germ (S := Z.presheaf) (N := P) z mapUAdd _ _ U hxU m
    let lhs : P.obj (op U) ⟶
        (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj SMod :=
      mapU U hxU ≫ (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).map bwdHom
    let germU : P.obj (op U) →+ SMod :=
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) P.presheaf U z hxU).hom
    let rhs : P.obj (op U) ⟶
        (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj SMod :=
      ModuleCat.ofHom
        (X := P.obj (op U))
        (Y := (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj SMod)
        { toFun := fun t ↦ res (f := (Z.presheaf.germ U z hxU).hom) (M := SMod) (germU t)
          map_add' := fun a b ↦
            congrArg (res (f := (Z.presheaf.germ U z hxU).hom) (M := SMod)) (germU.map_add a b)
          map_smul' := fun r t ↦
            congrArg (res (f := (Z.presheaf.germ U z hxU).hom) (M := SMod))
              (P.germ_smul (R := Z.presheaf) z U hxU r t) }
    have heq : lhs = rhs := by
      apply extendScalars_hom_ext
      intro m₀
      have h1 : unres (lhs (u U m₀)) = germTop (u ⊤ m₀) :=
        (congrArg bwdHom (hmapU_unit U hxU m₀)).trans (hbwd_unit m₀)
      have hres := TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) P.presheaf
        (homOfLE le_top) z hxU (u ⊤ m₀)
      have hmap := constTensorMap_unit Z θ M₀ (homOfLE le_top : U ⟶ ⊤).op m₀
      have h2 : germTop (u ⊤ m₀) = germU (u U m₀) :=
        hres.symm.trans (congrArg germU hmap)
      exact congrArg (res (f := (Z.presheaf.germ U z hxU).hom) (M := SMod)) (h1.trans h2)
    let m' : P.obj (op U) := m
    exact (congrArg bwdHom hstep).trans
      (congrArg (unres (f := (Z.presheaf.germ U z hxU).hom)) (ConcreteCategory.congr_hom heq m'))

private lemma constTensorPresheafStalkEquiv_symm_unit (z : Z.carrier) (M₀ : ModuleCat.{u} R)
    (m₀ : M₀) :
    let htop : z ∈ (⊤ : Opens Z.toSheafedSpace) := Opens.mem_top z
    let θz : R →+* Z.presheaf.stalk z := (θ ≫ Z.presheaf.germ ⊤ z htop).hom
    (constTensorPresheafStalkEquiv Z θ z M₀).symm
        (unres ((ModuleCat.extendRestrictScalarsAdj θz).unit.app M₀ m₀)) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((constTensorPresheaf Z θ).obj M₀).presheaf
        ⊤ z htop
        (unres ((ModuleCat.extendRestrictScalarsAdj
          (ringMapToOpen Z θ (op ⊤))).unit.app M₀ m₀)) := by
  intro htop θz
  dsimp only [constTensorPresheafStalkEquiv, LinearEquiv.ofLinearMap, LinearEquiv.symm,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact extendScalars_homEquiv_symm_unit θz _ m₀

private lemma constTensorPresheafStalkEquiv_germ_unit (z : Z.carrier) (M₀ : ModuleCat.{u} R)
    (U : Opens Z.toSheafedSpace) (hxU : z ∈ U) (m₀ : M₀) :
    let htop : z ∈ (⊤ : Opens Z.toSheafedSpace) := Opens.mem_top z
    let θz : R →+* Z.presheaf.stalk z := (θ ≫ Z.presheaf.germ ⊤ z htop).hom
    constTensorPresheafStalkEquiv Z θ z M₀
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((constTensorPresheaf Z θ).obj M₀).presheaf
          U z hxU
          (unres ((ModuleCat.extendRestrictScalarsAdj
            (ringMapToOpen Z θ (op U))).unit.app M₀ m₀))) =
      unres ((ModuleCat.extendRestrictScalarsAdj θz).unit.app M₀ m₀) := by
  intro htop θz
  apply (constTensorPresheafStalkEquiv Z θ z M₀).symm.injective
  rw [LinearEquiv.symm_apply_apply, constTensorPresheafStalkEquiv_symm_unit]
  have hres := TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u})
    ((constTensorPresheaf Z θ).obj M₀).presheaf (homOfLE le_top) z hxU
    (unres ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op ⊤))).unit.app M₀ m₀))
  have hmap := constTensorMap_unit Z θ M₀ (homOfLE le_top : U ⟶ ⊤).op m₀
  exact (congrArg (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
    ((constTensorPresheaf Z θ).obj M₀).presheaf U z hxU) hmap).symm.trans hres

private lemma constTensorPresheafStalkEquiv_naturality (z : Z.carrier)
    {M₀ N₀ : ModuleCat.{u} R} (f : M₀ ⟶ N₀)
    (y : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := Z.carrier)
      ((constTensorPresheaf Z θ).obj M₀).presheaf z) :
    let htop : z ∈ (⊤ : Opens Z.toSheafedSpace) := Opens.mem_top z
    constTensorPresheafStalkEquiv Z θ z N₀
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
          ((PresheafOfModules.toPresheaf _).map ((constTensorPresheaf Z θ).map f)) y) =
      (ModuleCat.extendScalars (θ ≫ Z.presheaf.germ ⊤ z htop).hom).map f
        (constTensorPresheafStalkEquiv Z θ z M₀ y) := by
  intro htop
  obtain ⟨U, hxU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u})
    ((constTensorPresheaf Z θ).obj M₀).presheaf y
  have hst := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U z hxU
    ((PresheafOfModules.toPresheaf _).map ((constTensorPresheaf Z θ).map f)) m
  let θz := (θ ≫ Z.presheaf.germ ⊤ z htop).hom
  let germM : ((constTensorPresheaf Z θ).obj M₀).obj (op U) →+
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := Z.carrier)
        ((constTensorPresheaf Z θ).obj M₀).presheaf z :=
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
      ((constTensorPresheaf Z θ).obj M₀).presheaf U z hxU).hom
  let germN : ((constTensorPresheaf Z θ).obj N₀).obj (op U) →+
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := Z.carrier)
        ((constTensorPresheaf Z θ).obj N₀).presheaf z :=
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
      ((constTensorPresheaf Z θ).obj N₀).presheaf U z hxU).hom
  let lhs : ((constTensorPresheaf Z θ).obj M₀).obj (op U) ⟶
      (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj
        ((ModuleCat.extendScalars θz).obj N₀) :=
    ModuleCat.ofHom
      (X := ((constTensorPresheaf Z θ).obj M₀).obj (op U))
      (Y := (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj
        ((ModuleCat.extendScalars θz).obj N₀))
      { toFun := fun t ↦ res (f := (Z.presheaf.germ U z hxU).hom)
          ((constTensorPresheafStalkEquiv Z θ z N₀)
            (germN (((constTensorPresheaf Z θ).map f).app (op U) t)))
        map_add' := fun a b ↦ by
          have h1 := (((constTensorPresheaf Z θ).map f).app (op U)).hom.map_add a b
          have h2 := germN.map_add (((constTensorPresheaf Z θ).map f).app (op U) a)
            (((constTensorPresheaf Z θ).map f).app (op U) b)
          have h3 := (constTensorPresheafStalkEquiv Z θ z N₀).map_add
            (germN (((constTensorPresheaf Z θ).map f).app (op U) a))
            (germN (((constTensorPresheaf Z θ).map f).app (op U) b))
          exact congrArg (res (f := (Z.presheaf.germ U z hxU).hom))
            ((congrArg (fun s ↦ constTensorPresheafStalkEquiv Z θ z N₀ (germN s)) h1).trans
              ((congrArg (constTensorPresheafStalkEquiv Z θ z N₀) h2).trans h3))
        map_smul' := fun r t ↦ by
          have h1 := (((constTensorPresheaf Z θ).map f).app (op U)).hom.map_smul r t
          have h2 := ((constTensorPresheaf Z θ).obj N₀).germ_smul (R := Z.presheaf) z U hxU r
            (((constTensorPresheaf Z θ).map f).app (op U) t)
          have h3 := (constTensorPresheafStalkEquiv Z θ z N₀).map_smul
            (Z.presheaf.germ U z hxU r)
            (germN (((constTensorPresheaf Z θ).map f).app (op U) t))
          exact congrArg (res (f := (Z.presheaf.germ U z hxU).hom))
            ((congrArg (fun s ↦ constTensorPresheafStalkEquiv Z θ z N₀ (germN s)) h1).trans
              ((congrArg (constTensorPresheafStalkEquiv Z θ z N₀) h2).trans h3)) }
  let rhs : ((constTensorPresheaf Z θ).obj M₀).obj (op U) ⟶
      (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj
        ((ModuleCat.extendScalars θz).obj N₀) :=
    ModuleCat.ofHom
      (X := ((constTensorPresheaf Z θ).obj M₀).obj (op U))
      (Y := (ModuleCat.restrictScalars (Z.presheaf.germ U z hxU).hom).obj
        ((ModuleCat.extendScalars θz).obj N₀))
      { toFun := fun t ↦ res (f := (Z.presheaf.germ U z hxU).hom)
          ((ModuleCat.extendScalars θz).map f ((constTensorPresheafStalkEquiv Z θ z M₀) (germM t)))
        map_add' := fun a b ↦ by
          have h1 := germM.map_add a b
          have h2 := (constTensorPresheafStalkEquiv Z θ z M₀).map_add (germM a) (germM b)
          have h3 := ((ModuleCat.extendScalars θz).map f).hom.map_add
            ((constTensorPresheafStalkEquiv Z θ z M₀) (germM a))
            ((constTensorPresheafStalkEquiv Z θ z M₀) (germM b))
          exact congrArg (res (f := (Z.presheaf.germ U z hxU).hom))
            ((congrArg (fun s ↦ (ModuleCat.extendScalars θz).map f
              ((constTensorPresheafStalkEquiv Z θ z M₀) s)) h1).trans
              ((congrArg ((ModuleCat.extendScalars θz).map f) h2).trans h3))
        map_smul' := fun r t ↦ by
          have h1 := ((constTensorPresheaf Z θ).obj M₀).germ_smul (R := Z.presheaf) z U hxU r t
          have h2 := (constTensorPresheafStalkEquiv Z θ z M₀).map_smul
            (Z.presheaf.germ U z hxU r) (germM t)
          have h3 := ((ModuleCat.extendScalars θz).map f).hom.map_smul
            (Z.presheaf.germ U z hxU r) ((constTensorPresheafStalkEquiv Z θ z M₀) (germM t))
          exact congrArg (res (f := (Z.presheaf.germ U z hxU).hom))
            ((congrArg (fun s ↦ (ModuleCat.extendScalars θz).map f
              ((constTensorPresheafStalkEquiv Z θ z M₀) s)) h1).trans
              ((congrArg ((ModuleCat.extendScalars θz).map f) h2).trans h3)) }
  have heq : lhs = rhs := by
    apply extendScalars_hom_ext
    intro m₀
    have hL1 : unres (lhs (unres ((ModuleCat.extendRestrictScalarsAdj
        (ringMapToOpen Z θ (op U))).unit.app M₀ m₀))) =
      constTensorPresheafStalkEquiv Z θ z N₀ (germN (unres
        ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op U))).unit.app N₀ (f m₀)))) :=
      congrArg (fun t ↦ constTensorPresheafStalkEquiv Z θ z N₀ (germN t))
        (extendScalars_map_unit (ringMapToOpen Z θ (op U)) f m₀)
    have hL2 : constTensorPresheafStalkEquiv Z θ z N₀ (germN (unres
        ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op U))).unit.app N₀ (f m₀)))) =
      unres ((ModuleCat.extendRestrictScalarsAdj θz).unit.app N₀ (f m₀)) :=
      constTensorPresheafStalkEquiv_germ_unit Z θ z N₀ U hxU (f m₀)
    have hR1 : constTensorPresheafStalkEquiv Z θ z M₀ (germM (unres
        ((ModuleCat.extendRestrictScalarsAdj (ringMapToOpen Z θ (op U))).unit.app M₀ m₀))) =
      unres ((ModuleCat.extendRestrictScalarsAdj θz).unit.app M₀ m₀) :=
      constTensorPresheafStalkEquiv_germ_unit Z θ z M₀ U hxU m₀
    have hR2 : unres (rhs (unres ((ModuleCat.extendRestrictScalarsAdj
        (ringMapToOpen Z θ (op U))).unit.app M₀ m₀))) =
      unres ((ModuleCat.extendRestrictScalarsAdj θz).unit.app N₀ (f m₀)) :=
      (congrArg ((ModuleCat.extendScalars θz).map f) hR1).trans
        (extendScalars_map_unit θz f m₀)
    exact congrArg (res (f := (Z.presheaf.germ U z hxU).hom)) ((hL1.trans hL2).trans hR2.symm)
  let m' : ((constTensorPresheaf Z θ).obj M₀).obj (op U) := m
  exact (congrArg (constTensorPresheafStalkEquiv Z θ z N₀) hst).trans
    (congrArg (unres (f := (Z.presheaf.germ U z hxU).hom)) (ConcreteCategory.congr_hom heq m'))

private lemma mono_modulePullback_spec_of_flat_stalks
    (ι : Z ⟶ (Spec R).toLocallyRingedSpace)
    (hflat : ∀ z : Z.carrier, (ι.stalkMap z).hom.Flat)
    {M N : (Spec R).Modules} (g : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] [Mono g] :
    Mono ((modulePullback ι).map g) := by
  let θ : R ⟶ Z.presheaf.obj (op ⊤) := (Scheme.ΓSpecIso R).inv ≫ ι.c.app (op ⊤)
  let adj1 : constTensorSheaf Z θ ⊣
      SheafOfModules.forget Z.toSheafedSpace.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (ringCatSheafIso Z).hom ⋙
        presheafGlobalSectionsRestrict Z θ :=
    (constTensorPresheafAdj Z θ).comp
      (PresheafOfModules.sheafificationAdjunction (ringCatSheafIso Z).hom)
  have hθComp : θ.hom =
      (ι.toRingCatSheafHom.hom.app (op ⊤)).hom.comp (Scheme.ΓSpecIso R).inv.hom := by
    rw [toRingCatSheafHom_app]
    rfl
  let rIso :
      modulePushforward ι ⋙ moduleSpecΓFunctor (R := R) ≅
        SheafOfModules.forget Z.toSheafedSpace.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (ringCatSheafIso Z).hom ⋙
          presheafGlobalSectionsRestrict Z θ :=
    NatIso.ofComponents
      (fun F ↦
        ((ModuleCat.restrictScalarsComp' (Scheme.ΓSpecIso R).inv.hom
          (ι.toRingCatSheafHom.hom.app (op ⊤)).hom θ.hom hθComp).symm.app (F.val.obj (op ⊤))) ≪≫
        (ModuleCat.restrictScalars θ.hom).mapIso
          ((ModuleCat.restrictScalarsId'
            ((ringCatSheafIso Z).hom.app (op ⊤)).hom rfl).symm.app (F.val.obj (op ⊤))))
      (fun _ ↦ by ext x; rfl)
  let adj2 : tilde.functor R ⋙ modulePullback ι ⊣
      SheafOfModules.forget Z.toSheafedSpace.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (ringCatSheafIso Z).hom ⋙
        presheafGlobalSectionsRestrict Z θ :=
    ((tilde.adjunction (R := R)).comp (modulePullbackPushforwardAdjunction ι)).ofNatIsoRight rIso
  let ePull : tilde.functor R ⋙ modulePullback ι ≅ constTensorSheaf Z θ :=
    Adjunction.leftAdjointUniq adj2 adj1
  let G := moduleSpecΓFunctor (R := R)
  have : G.IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint
  let f : G.obj M ⟶ G.obj N := G.map g
  have hf_mono : Mono f := inferInstance
  have hConstMono : Mono ((constTensorSheaf Z θ).map f) := by
    apply (SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).mono_of_mono_map
    have : ∀ z : Z.carrier, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
        (((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).map
          ((constTensorSheaf Z θ).map f)).hom)) := fun z ↦ by
      have htop : z ∈ (⊤ : Opens Z.toSheafedSpace) := Opens.mem_top z
      let p : PrimeSpectrum R := ι.base z
      let θz : R →+* Z.presheaf.stalk z := (θ ≫ Z.presheaf.germ ⊤ z htop).hom
      have hθz : θz = (ι.stalkMap z).hom.comp (StructureSheaf.toStalk R p).hom := by
        ext r
        change Z.presheaf.germ ⊤ z htop (ι.c.app (op ⊤) ((Scheme.ΓSpecIso R).inv r)) =
          ι.stalkMap z ((Spec R).presheaf.germ ⊤ p (Opens.mem_top p) ((Scheme.ΓSpecIso R).inv r))
        exact (LocallyRingedSpace.stalkMap_germ_apply ι ⊤ z htop _).symm
      let _ : Algebra R ((Spec R).presheaf.stalk p) := (StructureSheaf.toStalk R p).hom.toAlgebra
      have : p.asIdeal.IsPrime := p.isPrime
      have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk R p
      have hlocFlat : (StructureSheaf.toStalk R p).hom.Flat :=
        IsLocalization.flat ((Spec R).presheaf.stalk p) p.asIdeal.primeCompl
      have hθzFlat : θz.Flat := hθz ▸ RingHom.Flat.comp hlocFlat (hflat z)
      have : PreservesFiniteLimits (ModuleCat.extendScalars θz) :=
        ModuleCat.preservesFiniteLimits_extendScalars_of_flat hθzFlat
      have hExtMono : Function.Injective ((ModuleCat.extendScalars θz).map f) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      let ePreM := constTensorPresheafStalkEquiv Z θ z (G.obj M)
      let ePreN := constTensorPresheafStalkEquiv Z θ z (G.obj N)
      have hPreMono : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
          ((PresheafOfModules.toPresheaf _).map ((constTensorPresheaf Z θ).map f))) := by
        refine (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mpr fun a b hab ↦ ?_
        have h1 := congrArg ePreN hab
        rw [constTensorPresheafStalkEquiv_naturality Z θ z f a,
          constTensorPresheafStalkEquiv_naturality Z θ z f b] at h1
        exact ePreM.injective (hExtMono h1)
      let adjSh := PresheafOfModules.sheafificationAdjunction
        (R := Z.toSheafedSpace.ringCatSheaf) (ringCatSheafIso Z).hom
      let eSh (M₀ : ModuleCat.{u} R) :
          (PresheafOfModules.toPresheaf (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{u})).obj
            ((PresheafOfModules.sheafification (ringCatSheafIso Z).hom ⋙
              SheafOfModules.forget Z.toSheafedSpace.ringCatSheaf ⋙
              PresheafOfModules.restrictScalars (ringCatSheafIso Z).hom).obj
                ((constTensorPresheaf Z θ).obj M₀)) ≅
            ((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).obj
              ((constTensorSheaf Z θ).obj M₀)).obj :=
        NatIso.ofComponents
          (fun U ↦
            { hom := AddCommGrpCat.ofHom
                { toFun := unres (f := ((ringCatSheafIso Z).hom.app U).hom)
                  map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
              inv := AddCommGrpCat.ofHom
                { toFun := res (f := ((ringCatSheafIso Z).hom.app U).hom)
                  map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
              hom_inv_id := by ext x; rfl
              inv_hom_id := by ext x; rfl })
          (fun _ ↦ by ext x; rfl)
      let uM0 := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
        ((PresheafOfModules.toPresheaf _).map
          (adjSh.unit.app ((constTensorPresheaf Z θ).obj (G.obj M))))
      let uN0 := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
        ((PresheafOfModules.toPresheaf _).map
          (adjSh.unit.app ((constTensorPresheaf Z θ).obj (G.obj N))))
      have huM_eq : (PresheafOfModules.toPresheaf _).map
          (adjSh.unit.app ((constTensorPresheaf Z θ).obj (G.obj M))) =
          CategoryTheory.toSheafify (Opens.grothendieckTopology Z.toSheafedSpace)
            ((constTensorPresheaf Z θ).obj (G.obj M)).presheaf :=
        PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
          (R := Z.toSheafedSpace.ringCatSheaf) (ringCatSheafIso Z).hom _
      have huN_eq : (PresheafOfModules.toPresheaf _).map
          (adjSh.unit.app ((constTensorPresheaf Z θ).obj (G.obj N))) =
          CategoryTheory.toSheafify (Opens.grothendieckTopology Z.toSheafedSpace)
            ((constTensorPresheaf Z θ).obj (G.obj N)).presheaf :=
        PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
          (R := Z.toSheafedSpace.ringCatSheaf) (ringCatSheafIso Z).hom _
      have : IsIso uM0 := by
        dsimp only [uM0]
        rw [huM_eq]
        exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z AddCommGrpCat.{u} _
      have : IsIso uN0 := by
        dsimp only [uN0]
        rw [huN_eq]
        exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z AddCommGrpCat.{u} _
      let uM := uM0 ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map (eSh (G.obj M)).hom
      let uN := uN0 ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map (eSh (G.obj N)).hom
      have : IsIso uM := IsIso.comp_isIso
      have : IsIso uN := IsIso.comp_isIso
      have hsq : uM ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
            (((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).map
              ((constTensorSheaf Z θ).map f)).hom) =
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
            ((PresheafOfModules.toPresheaf _).map ((constTensorPresheaf Z θ).map f)) ≫ uN := by
        dsimp only [uM, uN, uM0, uN0]
        rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
          ← Functor.map_comp]
        congr 1
        have hnat := congrArg (PresheafOfModules.toPresheaf _).map
          (adjSh.unit.naturality ((constTensorPresheaf Z θ).map f))
        simp only [Functor.map_comp] at hnat
        have heNat : (eSh (G.obj M)).hom ≫
              ((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).map
                ((constTensorSheaf Z θ).map f)).hom =
            (PresheafOfModules.toPresheaf _).map
              ((PresheafOfModules.sheafification (ringCatSheafIso Z).hom ⋙
                SheafOfModules.forget Z.toSheafedSpace.ringCatSheaf ⋙
                PresheafOfModules.restrictScalars (ringCatSheafIso Z).hom).map
                  ((constTensorPresheaf Z θ).map f)) ≫
              (eSh (G.obj N)).hom := by
          ext U x; rfl
        rw [heNat, ← Category.assoc, ← hnat, Category.assoc]
        rfl
      have : Mono (uM ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
          (((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).map
            ((constTensorSheaf Z θ).map f)).hom)) := by
        rw [hsq]
        exact mono_comp' hPreMono (IsIso.mono_of_iso _)
      exact (mono_comp_iff_of_isIso uM _).mp inferInstance
    exact TopCat.Presheaf.mono_of_stalk_mono _
  let F := modulePullback ι
  have hm : Mono ((tilde.functor R ⋙ F).map f) :=
    mono_of_mono_fac (ePull.hom.naturality f)
  let c := Scheme.Modules.fromTildeΓNatTrans (R := R)
  have : IsIso (c.app M) := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  have : IsIso (c.app N) := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have : IsIso (F.map (c.app N)) := inferInstance
  have hn : (tilde.functor R).map f ≫ c.app N = c.app M ≫ g := c.naturality g
  have : Mono (F.map (c.app M) ≫ F.map g) := by
    rw [← F.map_comp, ← hn, F.map_comp]
    exact mono_comp' hm (IsIso.mono_of_iso _)
  exact (mono_comp_iff_of_isIso (F.map (c.app M)) (F.map g)).mp inferInstance

end AffineCase

section OpenRestriction

variable (Z : LocallyRingedSpace.{u}) (V : Opens Z.toSheafedSpace)

private noncomputable def lrsRestrictModules :
    SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf ⥤
      SheafOfModules.{u} (Z.restrict V.isOpenEmbedding).toSheafedSpace.ringCatSheaf :=
  have : V.isOpenEmbedding.functor.IsContinuous
      (Opens.grothendieckTopology (Z.restrict V.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology Z.carrier) :=
    V.isOpenEmbedding.functor_isContinuous
  SheafOfModules.pushforward.{u} (F := V.isOpenEmbedding.functor)
    (⟨𝟙 _⟩ : (Z.restrict V.isOpenEmbedding).toSheafedSpace.ringCatSheaf ⟶
      (V.isOpenEmbedding.functor.sheafPushforwardContinuous RingCat.{u} _ _).obj
        Z.toSheafedSpace.ringCatSheaf)

private noncomputable def lrsRestrictToFun
    {M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf}
    {N : SheafOfModules.{u} (Z.restrict V.isOpenEmbedding).toSheafedSpace.ringCatSheaf}
    (α : (lrsRestrictModules Z V).obj M ⟶ N) :
    M ⟶ (SheafOfModules.pushforward.{u} (F := Opens.map (Z.ofRestrict V.isOpenEmbedding).base)
      (Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom).obj N :=
  ⟨{ app := fun U ↦
       let U' : Opens (Z.restrict V.isOpenEmbedding).toSheafedSpace :=
         (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj U.unop
       let hle : V.isOpenEmbedding.functor.obj U' ≤ U.unop :=
         fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hy
       ModuleCat.ofHom
         (X := M.val.obj U)
         (Y := (ModuleCat.restrictScalars
           ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U).hom).obj
           (N.val.obj (op U')))
         { toFun := fun m ↦
             res (f := ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U).hom)
               (α.val.app (op U') (res (unres (M.val.map (homOfLE hle).op m))))
           map_add' := fun m₁ m₂ ↦ by
             have h1 := (M.val.map (homOfLE hle).op).hom.map_add m₁ m₂
             have h2 := (α.val.app (op U')).hom.map_add
               (res (unres (M.val.map (homOfLE hle).op m₁)))
               (res (unres (M.val.map (homOfLE hle).op m₂)))
             exact congrArg
               (res (f := ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U).hom))
               ((congrArg (fun t ↦ α.val.app (op U') (res (unres t))) h1).trans h2)
           map_smul' := fun r m ↦ by
             let φ : Z.ringCatSheaf.obj.obj U →+*
                 (Z.restrict V.isOpenEmbedding).ringCatSheaf.obj.obj (op U') :=
               ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U).hom
             have hring : φ r = Z.presheaf.map (homOfLE hle).op r := by
               change ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U).hom r = _
               rw [toRingCatSheafHom_app]
               rfl
             have hm := (M.val.map (homOfLE hle).op).hom.map_smul r m
             have hα := (α.val.app (op U')).hom.map_smul
               (Z.presheaf.map (homOfLE hle).op r)
               (res (unres (M.val.map (homOfLE hle).op m)))
             have hstep : α.val.app (op U') (res (unres (M.val.map (homOfLE hle).op
                 (r • m)))) =
               φ r • α.val.app (op U') (res (unres (M.val.map (homOfLE hle).op m))) :=
               (congrArg (fun t ↦ α.val.app (op U') (res (unres t))) hm).trans
                 (hα.trans (congrArg (· • α.val.app (op U') _) hring.symm))
             exact congrArg (res (f := φ)) hstep }
     naturality := fun {U₁ U₂} i ↦ by
       ext m
       let U₁' : Opens (Z.restrict V.isOpenEmbedding).toSheafedSpace :=
         (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj U₁.unop
       let U₂' : Opens (Z.restrict V.isOpenEmbedding).toSheafedSpace :=
         (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj U₂.unop
       let hle₁ : V.isOpenEmbedding.functor.obj U₁' ≤ U₁.unop :=
         fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hy
       let hle₂ : V.isOpenEmbedding.functor.obj U₂' ≤ U₂.unop :=
         fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hy
       have hnat := PresheafOfModules.naturality_apply α.val
         ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop).op
         (res (unres (M.val.map (homOfLE hle₁).op m)))
       have hcomp :
           unres (M.val.map (V.isOpenEmbedding.functor.map
             ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop)).op
             (unres (M.val.map (homOfLE hle₁).op m))) =
           unres (M.val.map (homOfLE hle₂).op (unres (M.val.map i m))) := by
         have h1 := PresheafOfModules.map_comp_apply M.val (homOfLE hle₁).op
           (V.isOpenEmbedding.functor.map
             ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop)).op m
         have h2 := PresheafOfModules.map_comp_apply M.val i (homOfLE hle₂).op m
         have heq : (homOfLE hle₁).op ≫
             (V.isOpenEmbedding.functor.map
               ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop)).op =
             i ≫ (homOfLE hle₂).op := by
           apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
         have h3 : unres (M.val.map ((homOfLE hle₁).op ≫
             (V.isOpenEmbedding.functor.map
               ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop)).op) m) =
             unres (M.val.map (i ≫ (homOfLE hle₂).op) m) := by
           rw [heq]
         exact (congrArg unres h1).symm.trans (h3.trans (congrArg unres h2))
       have hcore : α.val.app (op U₂') (res (unres (M.val.map (homOfLE hle₂).op
           (unres (M.val.map i m))))) =
         unres (N.val.map ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop).op
           (α.val.app (op U₁') (res (unres (M.val.map (homOfLE hle₁).op m))))) :=
         (congrArg (fun t ↦ α.val.app (op U₂') (res t)) hcomp.symm).trans
           (congrArg (unres (f := ((Z.restrict V.isOpenEmbedding).presheaf.map
             ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map i.unop).op).hom)) hnat)
       exact congrArg (res (f := (Z.presheaf.map i).hom))
         (congrArg (res (f := ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U₂).hom))
           hcore) }⟩

private noncomputable def lrsRestrictInvFun
    {M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf}
    {N : SheafOfModules.{u} (Z.restrict V.isOpenEmbedding).toSheafedSpace.ringCatSheaf}
    (β : M ⟶ (SheafOfModules.pushforward.{u} (F := Opens.map (Z.ofRestrict V.isOpenEmbedding).base)
      (Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom).obj N) :
    (lrsRestrictModules Z V).obj M ⟶ N :=
  ⟨{ app := fun U ↦
       have hOpenEq : (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
           (V.isOpenEmbedding.functor.obj U.unop) = U.unop := by
         ext x; exact ⟨fun ⟨y, hy, hyEq⟩ ↦ Subtype.val_injective hyEq ▸ hy,
           fun hx ↦ ⟨x, hx, rfl⟩⟩
       ModuleCat.ofHom
         (X := ((lrsRestrictModules Z V).obj M).val.obj U)
         (Y := N.val.obj U)
         { toFun := fun m ↦ unres (N.val.map (eqToHom hOpenEq.symm).op
             (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U.unop)) (unres m))))
           map_add' := fun m₁ m₂ ↦ by
             have hβ := (β.val.app
               (op (V.isOpenEmbedding.functor.obj U.unop))).hom.map_add
               (unres m₁) (unres m₂)
             have hN := (N.val.map (eqToHom hOpenEq.symm).op).hom.map_add
               (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U.unop)) (unres m₁)))
               (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U.unop)) (unres m₂)))
             exact (congrArg (fun t ↦ unres (N.val.map (eqToHom hOpenEq.symm).op
               (unres t))) hβ).trans (congrArg unres hN)
           map_smul' := fun r m ↦ by
             let rZ : Z.ringCatSheaf.obj.obj
                 (op (V.isOpenEmbedding.functor.obj U.unop)) := r
             let rN : (Z.restrict V.isOpenEmbedding).ringCatSheaf.obj.obj
                 (op ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
                   (V.isOpenEmbedding.functor.obj U.unop))) :=
               ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app
                 (op (V.isOpenEmbedding.functor.obj U.unop))).hom rZ
             have hβ := (β.val.app
               (op (V.isOpenEmbedding.functor.obj U.unop))).hom.map_smul rZ (unres m)
             have hring : rN =
                 (Z.restrict V.isOpenEmbedding).presheaf.map (eqToHom hOpenEq).op r := by
               change ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app _).hom
                 rZ = _
               rw [toRingCatSheafHom_app]
               rfl
             have hN := (N.val.map (eqToHom hOpenEq.symm).op).hom.map_smul rN
               (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U.unop)) (unres m)))
             have hcancel : (Z.restrict V.isOpenEmbedding).presheaf.map
                 (eqToHom hOpenEq.symm).op rN = r := by
               have hcomp := (Z.restrict V.isOpenEmbedding).presheaf.map_comp
                 (eqToHom hOpenEq).op (eqToHom hOpenEq.symm).op
               have hid : (eqToHom hOpenEq).op ≫ (eqToHom hOpenEq.symm).op = 𝟙 U := by
                 apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
               rw [hid, (Z.restrict V.isOpenEmbedding).presheaf.map_id] at hcomp
               exact (congrArg ((Z.restrict V.isOpenEmbedding).presheaf.map
                 (eqToHom hOpenEq.symm).op) hring).trans (ConcreteCategory.congr_hom hcomp.symm r)
             let v : N.val.obj U := unres (N.val.map (eqToHom hOpenEq.symm).op
               (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U.unop)) (unres m))))
             exact (congrArg (fun t ↦ unres (N.val.map (eqToHom hOpenEq.symm).op
               (unres t))) hβ).trans
               ((congrArg unres hN).trans
                 (congrArg (fun s : (Z.restrict V.isOpenEmbedding).ringCatSheaf.obj.obj U ↦ s • v)
                   hcancel)) }
     naturality := fun {U₁ U₂} i ↦ by
       ext m
       have hOpenEq₁ : (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
           (V.isOpenEmbedding.functor.obj U₁.unop) = U₁.unop := by
         ext x; exact ⟨fun ⟨y, hy, hyEq⟩ ↦ Subtype.val_injective hyEq ▸ hy,
           fun hx ↦ ⟨x, hx, rfl⟩⟩
       have hOpenEq₂ : (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
           (V.isOpenEmbedding.functor.obj U₂.unop) = U₂.unop := by
         ext x; exact ⟨fun ⟨y, hy, hyEq⟩ ↦ Subtype.val_injective hyEq ▸ hy,
           fun hx ↦ ⟨x, hx, rfl⟩⟩
       have hβ := PresheafOfModules.naturality_apply β.val
         (V.isOpenEmbedding.functor.map i.unop).op (unres m)
       have hβ' : unres (N.val.map ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map
             (V.isOpenEmbedding.functor.map i.unop)).op
             (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U₁.unop)) (unres m)))) =
           unres (β.val.app (op (V.isOpenEmbedding.functor.obj U₂.unop))
             (unres (M.val.map (V.isOpenEmbedding.functor.map i.unop).op (unres m)))) :=
         congrArg unres hβ.symm
       have h1 := PresheafOfModules.map_comp_apply N.val (eqToHom hOpenEq₁.symm).op i
         (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U₁.unop)) (unres m)))
       have h2 := PresheafOfModules.map_comp_apply N.val
         ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map
           (V.isOpenEmbedding.functor.map i.unop)).op
         (eqToHom hOpenEq₂.symm).op
         (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U₁.unop)) (unres m)))
       have heq : (eqToHom hOpenEq₁.symm).op ≫ i =
           ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map
             (V.isOpenEmbedding.functor.map i.unop)).op ≫ (eqToHom hOpenEq₂.symm).op := by
         apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
       have h3 : unres (N.val.map i (unres (N.val.map (eqToHom hOpenEq₁.symm).op
           (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U₁.unop)) (unres m)))))) =
         unres (N.val.map (eqToHom hOpenEq₂.symm).op
           (unres (N.val.map ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map
             (V.isOpenEmbedding.functor.map i.unop)).op
             (unres (β.val.app (op (V.isOpenEmbedding.functor.obj U₁.unop))
               (unres m)))))) := by
         refine (congrArg unres h1).symm.trans ?_
         rw [heq]
         exact congrArg unres h2
       exact congrArg (res (f := ((Z.restrict V.isOpenEmbedding).presheaf.map i).hom))
         (h3.trans (congrArg (fun t ↦ unres
           (N.val.map (eqToHom hOpenEq₂.symm).op t)) hβ')).symm }⟩

private noncomputable def lrsRestrictModulesAdj :
    lrsRestrictModules Z V ⊣
      SheafOfModules.pushforward.{u} (F := Opens.map (Z.ofRestrict V.isOpenEmbedding).base)
        (Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        { toFun := lrsRestrictToFun Z V
          invFun := lrsRestrictInvFun Z V
          left_inv := fun α ↦ by
            ext U : 2
            ext m
            have hOpenEq : (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
                (V.isOpenEmbedding.functor.obj U.unop) = U.unop := by
              ext x; exact ⟨fun ⟨y, hy, hyEq⟩ ↦ Subtype.val_injective hyEq ▸ hy,
                fun hx ↦ ⟨x, hx, rfl⟩⟩
            let U' := (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
              (V.isOpenEmbedding.functor.obj U.unop)
            let hle : V.isOpenEmbedding.functor.obj U' ≤ V.isOpenEmbedding.functor.obj U.unop :=
              fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hy
            have hnat := PresheafOfModules.naturality_apply α.val (eqToHom hOpenEq.symm).op
              (res (unres (M.val.map (homOfLE hle).op (unres m))))
            have h1 := PresheafOfModules.map_comp_apply M.val (homOfLE hle).op
              (V.isOpenEmbedding.functor.map (eqToHom hOpenEq.symm)).op (unres m)
            have hid : (homOfLE hle).op ≫
                (V.isOpenEmbedding.functor.map (eqToHom hOpenEq.symm)).op =
                𝟙 (op (V.isOpenEmbedding.functor.obj U.unop)) := by
              apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
            have hm_eq : res (unres (M.val.map
                (V.isOpenEmbedding.functor.map (eqToHom hOpenEq.symm)).op
                (unres (M.val.map (homOfLE hle).op (unres m))))) = m := by
              have h2 := (congrArg unres h1).symm
              rw [hid, M.val.map_id] at h2
              exact congrArg res h2
            exact (congrArg unres hnat.symm).trans (congrArg (α.val.app U) hm_eq)
          right_inv := fun β ↦ by
            ext U : 2
            ext m
            let U' : Opens (Z.restrict V.isOpenEmbedding).toSheafedSpace :=
              (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj U.unop
            have hle : V.isOpenEmbedding.functor.obj U' ≤ U.unop :=
              fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hy
            have hOpenEq : (Opens.map (Z.ofRestrict V.isOpenEmbedding).base).obj
                (V.isOpenEmbedding.functor.obj U') = U' := by
              ext x; exact ⟨fun ⟨y, hy, hyEq⟩ ↦ Subtype.val_injective hyEq ▸ hy,
                fun hx ↦ ⟨x, hx, rfl⟩⟩
            have hnat := PresheafOfModules.naturality_apply β.val (homOfLE hle).op m
            have hnat' : unres (N.val.map ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map
                  (homOfLE hle)).op (unres (β.val.app U m))) =
                unres (β.val.app (op (V.isOpenEmbedding.functor.obj U'))
                  (unres (M.val.map (homOfLE hle).op m))) :=
              congrArg unres hnat.symm
            have h1 := PresheafOfModules.map_comp_apply N.val
              ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map (homOfLE hle)).op
              (eqToHom hOpenEq.symm).op (unres (β.val.app U m))
            have hid : ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map (homOfLE hle)).op ≫
                (eqToHom hOpenEq.symm).op = 𝟙 (op U') := by
              apply Quiver.Hom.unop_inj; exact Subsingleton.elim _ _
            have h2 : unres (N.val.map (eqToHom hOpenEq.symm).op
                (unres (N.val.map ((Opens.map (Z.ofRestrict V.isOpenEmbedding).base).map
                  (homOfLE hle)).op (unres (β.val.app U m))))) =
                unres (β.val.app U m) := by
              have h3 := (congrArg unres h1).symm
              rw [hid, N.val.map_id] at h3
              exact h3
            exact congrArg
              (res (f := ((Z.ofRestrict V.isOpenEmbedding).toRingCatSheafHom.hom.app U).hom))
              ((congrArg (fun t ↦ unres (N.val.map (eqToHom hOpenEq.symm).op t)) hnat'.symm).trans
                h2) }
      homEquiv_naturality_left_symm := fun f g ↦ by
        ext U : 2; ext m; rfl
      homEquiv_naturality_right := fun f g ↦ by
        ext U : 2; ext m; rfl }

private noncomputable def lrsPullbackCompIso {X : Scheme.{u}} {Z₁ Z₂ : LocallyRingedSpace.{u}}
    (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ X.toLocallyRingedSpace) :
    modulePullback g ⋙ SheafOfModules.pullback.{u} (F := Opens.map f.base) f.toRingCatSheafHom ≅
      modulePullback (f ≫ g) := by
  let rIso : SheafOfModules.pushforward.{u} (F := Opens.map f.base) f.toRingCatSheafHom ⋙
        modulePushforward g ≅ modulePushforward (f ≫ g) :=
    NatIso.ofComponents
      (fun F ↦
        let hEq (U : (Opens X.toSheafedSpace)ᵒᵖ) :
            ((f ≫ g).toRingCatSheafHom.hom.app U).hom =
              (f.toRingCatSheafHom.hom.app ((Opens.map g.base).op.obj U)).hom.comp
                (g.toRingCatSheafHom.hom.app U).hom := by
          rw [toRingCatSheafHom_app, toRingCatSheafHom_app, toRingCatSheafHom_app]
          rfl
        { hom := ⟨{ app := fun U ↦
                      (ModuleCat.restrictScalarsComp' (g.toRingCatSheafHom.hom.app U).hom
                        (f.toRingCatSheafHom.hom.app ((Opens.map g.base).op.obj U)).hom
                        ((f ≫ g).toRingCatSheafHom.hom.app U).hom (hEq U)).inv.app _
                    naturality := fun _ ↦ by ext x; rfl }⟩
          inv := ⟨{ app := fun U ↦
                      (ModuleCat.restrictScalarsComp' (g.toRingCatSheafHom.hom.app U).hom
                        (f.toRingCatSheafHom.hom.app ((Opens.map g.base).op.obj U)).hom
                        ((f ≫ g).toRingCatSheafHom.hom.app U).hom (hEq U)).hom.app _
                    naturality := fun _ ↦ by ext x; rfl }⟩
          hom_inv_id := by ext U : 2; ext x; rfl
          inv_hom_id := by ext U : 2; ext x; rfl })
      (fun _ ↦ by ext U : 2; ext x; rfl)
  exact Adjunction.leftAdjointUniq
    (((modulePullbackPushforwardAdjunction g).comp
      (SheafOfModules.pullbackPushforwardAdjunction.{u} f.toRingCatSheafHom)).ofNatIsoRight rIso)
    (modulePullbackPushforwardAdjunction (f ≫ g))

private noncomputable def schemePullbackCompModulePullbackIso {X Y : Scheme.{u}}
    {Z : LocallyRingedSpace.{u}} (f : Y ⟶ X) (ι : Z ⟶ Y.toLocallyRingedSpace) :
    Scheme.Modules.pullback f ⋙ modulePullback ι ≅ modulePullback (ι ≫ f.toLRSHom) := by
  let rIso : modulePushforward ι ⋙ Scheme.Modules.pushforward f ≅
      modulePushforward (ι ≫ f.toLRSHom) :=
    NatIso.ofComponents
      (fun F ↦
        let hEq (U : (Opens X.toSheafedSpace)ᵒᵖ) :
            ((ι ≫ f.toLRSHom).toRingCatSheafHom.hom.app U).hom =
              (ι.toRingCatSheafHom.hom.app ((Opens.map f.toLRSHom.base).op.obj U)).hom.comp
                (f.toRingCatSheafHom.hom.app U).hom := by
          rw [toRingCatSheafHom_app, toRingCatSheafHom_app]
          rfl
        { hom := ⟨{ app := fun U ↦
                      (ModuleCat.restrictScalarsComp' (f.toRingCatSheafHom.hom.app U).hom
                        (ι.toRingCatSheafHom.hom.app ((Opens.map f.toLRSHom.base).op.obj U)).hom
                        ((ι ≫ f.toLRSHom).toRingCatSheafHom.hom.app U).hom (hEq U)).inv.app _
                    naturality := fun _ ↦ by ext x; rfl }⟩
          inv := ⟨{ app := fun U ↦
                      (ModuleCat.restrictScalarsComp' (f.toRingCatSheafHom.hom.app U).hom
                        (ι.toRingCatSheafHom.hom.app ((Opens.map f.toLRSHom.base).op.obj U)).hom
                        ((ι ≫ f.toLRSHom).toRingCatSheafHom.hom.app U).hom (hEq U)).hom.app _
                    naturality := fun _ ↦ by ext x; rfl }⟩
          hom_inv_id := by ext U : 2; ext x; rfl
          inv_hom_id := by ext U : 2; ext x; rfl })
      (fun _ ↦ by ext U : 2; ext x; rfl)
  exact Adjunction.leftAdjointUniq
    (((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (modulePullbackPushforwardAdjunction ι)).ofNatIsoRight rIso)
    (modulePullbackPushforwardAdjunction (ι ≫ f.toLRSHom))

end OpenRestriction

/-- Pullback of quasi-coherent sheaves along any morphism `ι : Z ⟶ X.toLocallyRingedSpace`
whose stalk maps are all flat preserves monomorphisms. -/
theorem mono_modulePullback_of_flat_stalks {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ X.toLocallyRingedSpace) (hflat : ∀ z : Z.carrier, (ι.stalkMap z).hom.Flat)
    {M N : X.Modules} (g : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] [Mono g] :
    Mono ((modulePullback ι).map g) := by
  apply (SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).mono_of_mono_map
  have hstalk : ∀ z : Z.carrier,
      Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
        (((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).map
          ((modulePullback ι).map g)).hom)) := fun z ↦ by
    obtain ⟨W, hzW⟩ : ∃ W : X.affineOpens, ι.base z ∈ W.1 := by
      obtain ⟨U, ⟨W, hW, rfl⟩, hzU, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (ι.base z)) isOpen_univ
      exact ⟨⟨W, hW⟩, hzU⟩
    let V : Opens Z.toSheafedSpace := (Opens.map ι.base).obj W.1
    have hzV : z ∈ V := hzW
    let jV : Z.restrict V.isOpenEmbedding ⟶ Z := Z.ofRestrict V.isOpenEmbedding
    have hrange : Set.range (jV ≫ ι).base ⊆ Set.range W.1.ι.toLRSHom.base := by
      rintro _ ⟨y, rfl⟩
      rw [W.1.range_ι]
      exact y.2
    have : LocallyRingedSpace.IsOpenImmersion W.1.ι.toLRSHom :=
      inferInstanceAs (LocallyRingedSpace.IsOpenImmersion W.1.ι.toLRSHom)
    let ιV : Z.restrict V.isOpenEmbedding ⟶ W.1.toScheme.toLocallyRingedSpace :=
      LocallyRingedSpace.IsOpenImmersion.lift W.1.ι.toLRSHom (jV ≫ ι) hrange
    have hfac : ιV ≫ W.1.ι.toLRSHom = jV ≫ ι :=
      LocallyRingedSpace.IsOpenImmersion.lift_fac W.1.ι.toLRSHom (jV ≫ ι) hrange
    have : IsAffine W.1.toScheme := W.2
    let ιSpec : Z.restrict V.isOpenEmbedding ⟶
        (Spec Γ(W.1.toScheme, ⊤)).toLocallyRingedSpace :=
      ιV ≫ W.1.toScheme.isoSpec.hom.toLRSHom
    have hflatSpec : ∀ y : (Z.restrict V.isOpenEmbedding).carrier, (ιSpec.stalkMap y).hom.Flat := by
      intro y
      have hst := LocallyRingedSpace.stalkMap_congr_hom _ _ hfac y
      rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp] at hst
      have : IsIso (jV.stalkMap y) := LocallyRingedSpace.ofRestrict_stalkMap_isIso _ _ y
      have : IsIso (W.1.ι.toLRSHom.stalkMap (ιV.base y)) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion W.1.ι)).2 _
      have hptEq : W.1.ι.toLRSHom.base (ιV.base y) = ι.base (jV.base y) :=
        congrArg (fun φ : Z.restrict V.isOpenEmbedding ⟶ X.toLocallyRingedSpace ↦ φ.base y) hfac
      have hspecIso : IsIso (X.presheaf.stalkSpecializes (specializes_of_eq hptEq.symm)) :=
        ⟨X.presheaf.stalkSpecializes (specializes_of_eq hptEq),
          by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl],
          by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]⟩
      have hflatV : (ιV.stalkMap y).hom.Flat := by
        have hEq : (ιV.stalkMap y).hom =
            (jV.stalkMap y).hom.comp ((ι.stalkMap (jV.base y)).hom.comp
              ((X.presheaf.stalkSpecializes (specializes_of_eq hptEq.symm)).hom.comp
                (inv (W.1.ι.toLRSHom.stalkMap (ιV.base y))).hom)) := by
          rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
          symm
          apply congrArg CommRingCat.Hom.hom
          rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]
          exact hst.symm
        rw [hEq]
        refine RingHom.Flat.comp (RingHom.Flat.comp (RingHom.Flat.comp ?_ ?_)
          (hflat (jV.base y))) ?_
        · exact RingHom.Flat.of_bijective
            ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
        · exact RingHom.Flat.of_bijective
            ((ConcreteCategory.isIso_iff_bijective _).mp hspecIso)
        · exact RingHom.Flat.of_bijective
            ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
      have hcompSpec : (ιSpec.stalkMap y).hom =
          (ιV.stalkMap y).hom.comp
            (W.1.toScheme.isoSpec.hom.toLRSHom.stalkMap (ιV.base y)).hom := by
        change ((ιV ≫ W.1.toScheme.isoSpec.hom.toLRSHom).stalkMap y).hom = _
        rw [LocallyRingedSpace.stalkMap_comp]
        rfl
      rw [hcompSpec]
      have : IsIso (W.1.toScheme.isoSpec.hom.toLRSHom.stalkMap (ιV.base y)) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp
          (inferInstance : IsOpenImmersion W.1.toScheme.isoSpec.hom)).2 _
      exact RingHom.Flat.comp
        (RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance))
        hflatV
    let gW := (Scheme.Modules.pullback W.1.ι).map g
    have : ((Scheme.Modules.pullback W.1.ι).obj M).IsQuasicoherent := inferInstance
    have : ((Scheme.Modules.pullback W.1.ι).obj N).IsQuasicoherent := inferInstance
    have : Mono gW := Functor.map_mono (Scheme.Modules.pullback W.1.ι) g
    let gSpec := (Scheme.Modules.pullback W.1.toScheme.isoSpec.inv).map gW
    have : ((Scheme.Modules.pullback W.1.toScheme.isoSpec.inv).obj
        ((Scheme.Modules.pullback W.1.ι).obj M)).IsQuasicoherent := inferInstance
    have : ((Scheme.Modules.pullback W.1.toScheme.isoSpec.inv).obj
        ((Scheme.Modules.pullback W.1.ι).obj N)).IsQuasicoherent := inferInstance
    have : Mono gSpec := Functor.map_mono _ gW
    have hMonoSpec : Mono ((modulePullback ιSpec).map gSpec) :=
      mono_modulePullback_spec_of_flat_stalks (Z.restrict V.isOpenEmbedding) ιSpec hflatSpec gSpec
    let eRestrict :
        SheafOfModules.pullback.{u} (F := Opens.map jV.base) jV.toRingCatSheafHom ≅
          lrsRestrictModules Z V :=
      Adjunction.leftAdjointUniq
        (SheafOfModules.pullbackPushforwardAdjunction.{u} jV.toRingCatSheafHom)
        (lrsRestrictModulesAdj Z V)
    let eComp :
        modulePullback ι ⋙ lrsRestrictModules Z V ≅
          Scheme.Modules.pullback W.1.ι ⋙
            Scheme.Modules.pullback W.1.toScheme.isoSpec.inv ⋙
            modulePullback ιSpec := by
      let e1 : modulePullback ι ⋙ lrsRestrictModules Z V ≅
          modulePullback ι ⋙ SheafOfModules.pullback.{u} (F := Opens.map jV.base)
            jV.toRingCatSheafHom :=
        Functor.isoWhiskerLeft (modulePullback ι) eRestrict.symm
      let e2 : modulePullback ι ⋙ SheafOfModules.pullback.{u} (F := Opens.map jV.base)
            jV.toRingCatSheafHom ≅ modulePullback (jV ≫ ι) :=
        lrsPullbackCompIso jV ι
      let e3 : modulePullback (jV ≫ ι) ≅ modulePullback (ιV ≫ W.1.ι.toLRSHom) :=
        eqToIso (by rw [hfac])
      let e4 : modulePullback (ιV ≫ W.1.ι.toLRSHom) ≅
          Scheme.Modules.pullback W.1.ι ⋙ modulePullback ιV :=
        (schemePullbackCompModulePullbackIso W.1.ι ιV).symm
      let e5 : modulePullback ιV ≅
          Scheme.Modules.pullback W.1.toScheme.isoSpec.inv ⋙ modulePullback ιSpec := by
        have hEq : ιSpec ≫ W.1.toScheme.isoSpec.inv.toLRSHom = ιV := by
          dsimp only [ιSpec]
          rw [Category.assoc]
          have hinv : W.1.toScheme.isoSpec.hom.toLRSHom ≫ W.1.toScheme.isoSpec.inv.toLRSHom =
              𝟙 _ := by
            change (W.1.toScheme.isoSpec.hom ≫ W.1.toScheme.isoSpec.inv).toLRSHom = _
            rw [Iso.hom_inv_id]
            rfl
          rw [hinv, Category.comp_id]
        exact eqToIso (by rw [← hEq]) ≪≫
          (schemePullbackCompModulePullbackIso W.1.toScheme.isoSpec.inv ιSpec).symm
      exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ Functor.isoWhiskerLeft _ e5
    have hMonoRHS :
        Mono (eComp.hom.app M ≫
          (Scheme.Modules.pullback W.1.ι ⋙
            Scheme.Modules.pullback W.1.toScheme.isoSpec.inv ⋙
            modulePullback ιSpec).map g) :=
      mono_comp' (IsIso.mono_of_iso _) hMonoSpec
    have hMonoRes : Mono ((lrsRestrictModules Z V).map ((modulePullback ι).map g)) :=
      mono_of_mono_fac (eComp.hom.naturality g)
    let zV : (Z.restrict V.isOpenEmbedding).carrier := ⟨z, hzV⟩
    have hMonoStalkRes :
        Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} zV).map
          (((SheafOfModules.toSheaf _).map
            ((lrsRestrictModules Z V).map ((modulePullback ι).map g))).hom)) :=
      TopCat.Presheaf.stalk_mono_of_mono
        ((SheafOfModules.toSheaf _).map
          ((lrsRestrictModules Z V).map ((modulePullback ι).map g))) zV
    let FM : TopCat.Presheaf AddCommGrpCat.{u} Z.carrier :=
      ((SheafOfModules.toSheaf _).obj ((modulePullback ι).obj M)).obj
    let FN : TopCat.Presheaf AddCommGrpCat.{u} Z.carrier :=
      ((SheafOfModules.toSheaf _).obj ((modulePullback ι).obj N)).obj
    let α := ((SheafOfModules.toSheaf _).map ((modulePullback ι).map g)).hom
    let FMV : TopCat.Presheaf AddCommGrpCat.{u} (Z.restrict V.isOpenEmbedding).carrier :=
      ((SheafOfModules.toSheaf _).obj ((lrsRestrictModules Z V).obj
        ((modulePullback ι).obj M))).obj
    let FNV : TopCat.Presheaf AddCommGrpCat.{u} (Z.restrict V.isOpenEmbedding).carrier :=
      ((SheafOfModules.toSheaf _).obj ((lrsRestrictModules Z V).obj
        ((modulePullback ι).obj N))).obj
    let αV := ((SheafOfModules.toSheaf _).map
      ((lrsRestrictModules Z V).map ((modulePullback ι).map g))).hom
    have hInjRes : Function.Injective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} zV).map αV) :=
      (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp hMonoStalkRes
    refine (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mpr ?_
    intro y₁ y₂ hy
    obtain ⟨U₁, hU₁V, hzU₁, s₁, rfl⟩ := FM.exists_le_germ_eq y₁ hzV
    obtain ⟨U₂, hU₂V, hzU₂, s₂, rfl⟩ := FM.exists_le_germ_eq y₂ hzV
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hy
    obtain ⟨W₀, hzW₀, i₁, i₂, heq⟩ := FN.germ_eq z hzU₁ hzU₂ _ _ hy
    let W' : Opens (Z.restrict V.isOpenEmbedding).carrier :=
      ⟨Subtype.val ⁻¹' (W₀ : Set Z.carrier), W₀.isOpen.preimage continuous_subtype_val⟩
    have hzW' : zV ∈ W' := hzW₀
    let W : Opens Z.carrier := V.isOpenEmbedding.functor.obj W'
    have hWW₀ : W ≤ W₀ := fun _ ⟨_, hy', hyEq⟩ ↦ hyEq ▸ hy'
    let iWW₀ : W ⟶ W₀ := homOfLE hWW₀
    let iW₁ : W ⟶ U₁ := iWW₀ ≫ i₁
    let iW₂ : W ⟶ U₂ := iWW₀ ≫ i₂
    let s₁' : FMV.obj (op W') := res (f := RingHom.id _) (FM.map iW₁.op s₁)
    let s₂' : FMV.obj (op W') := res (f := RingHom.id _) (FM.map iW₂.op s₂)
    have hAppEq : αV.app (op W') s₁' = αV.app (op W') s₂' := by
      have hnat₁ : α.app (op W) (FM.map iW₁.op s₁) = FN.map iW₁.op (α.app (op U₁) s₁) := by
        simpa only [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom (α.naturality iW₁.op) s₁
      have hnat₂ : α.app (op W) (FM.map iW₂.op s₂) = FN.map iW₂.op (α.app (op U₂) s₂) := by
        simpa only [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom (α.naturality iW₂.op) s₂
      have hEqW : α.app (op W) (FM.map iW₁.op s₁) = α.app (op W) (FM.map iW₂.op s₂) := by
        rw [hnat₁, hnat₂]
        change FN.map (i₁.op ≫ iWW₀.op) _ = FN.map (i₂.op ≫ iWW₀.op) _
        rw [FN.map_comp, FN.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, heq]
      exact congrArg (res (f := RingHom.id _)) hEqW
    have hGermEqV : FMV.germ W' zV hzW' s₁' = FMV.germ W' zV hzW' s₂' := by
      apply hInjRes
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply, hAppEq]
    obtain ⟨W'', hzW'', j₁, j₂, hEqV⟩ := FMV.germ_eq zV hzW' hzW' s₁' s₂' hGermEqV
    let W₃ : Opens Z.carrier := V.isOpenEmbedding.functor.obj W''
    have hzW₃ : z ∈ W₃ := ⟨zV, hzW'', rfl⟩
    let k₁ : W₃ ⟶ U₁ := V.isOpenEmbedding.functor.map j₁ ≫ iW₁
    let k₂ : W₃ ⟶ U₂ := V.isOpenEmbedding.functor.map j₂ ≫ iW₂
    have hEqZ : FM.map k₁.op s₁ = FM.map k₂.op s₂ := by
      have hUn : FM.map (V.isOpenEmbedding.functor.map j₁).op (FM.map iW₁.op s₁) =
          FM.map (V.isOpenEmbedding.functor.map j₂).op (FM.map iW₂.op s₂) :=
        congrArg (unres (f := RingHom.id _)) hEqV
      change FM.map (iW₁.op ≫ (V.isOpenEmbedding.functor.map j₁).op) s₁ =
        FM.map (iW₂.op ≫ (V.isOpenEmbedding.functor.map j₂).op) s₂
      rw [FM.map_comp, FM.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact hUn
    exact FM.germ_ext W₃ hzW₃ k₁ k₂ hEqZ
  exact TopCat.Presheaf.mono_of_stalk_mono _

/-- Pullback along any morphism `ι : Z ⟶ X.toLocallyRingedSpace` with flat stalk maps carries a
short exact sequence of `𝒪_X`-modules with quasi-coherent first and second terms to a short exact
sequence on `Z`. -/
theorem shortExact_map_modulePullback_of_flat_stalks {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ X.toLocallyRingedSpace) (hflat : ∀ z : Z.carrier, (ι.stalkMap z).hom.Flat)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] :
    (S.map (modulePullback ι)).ShortExact := by
  have := hS.mono_f
  have h := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (modulePullback ι)).mp
    inferInstance S hS
  exact ShortComplex.ShortExact.mk' h.1 (mono_modulePullback_of_flat_stalks ι hflat S.f) h.2

end AlgebraicGeometry.Kollar
