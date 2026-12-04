module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CokernelCaseB

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectiveCoherence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Integral-Closure Sandwich Bound for Localized Cokernel Components

Provides stalk-level `npow` action helpers, annihilator-surjection bounds, and the integral-closure
monic polynomial relation + sandwich bound `valSnapperSheaf_locComp_cokernel_sandwich_le` used by
`CokernelCaseA`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentExact
open AlgebraicGeometry.ValComponentBound
open AlgebraicGeometry.CokernelSnapper AlgebraicGeometry.ValEvaluation
open AlgebraicGeometry.CokernelEval AlgebraicGeometry.CokernelBound
open AlgebraicGeometry.CokernelCaseB
open scoped BigOperators Cardinal TensorProduct ZeroObject

namespace AlgebraicGeometry.CokernelCaseA

section StalkNpowAction

lemma stalkMapLinear_id_ca {Y : Scheme.{u}} (x : Y) (M : Y.Modules) :
    stalkMapLinear x (𝟙 M) = LinearMap.id := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact stalkMapLinear_germ x (𝟙 M) U hxU s

lemma stalkMapLinear_add_ca {Y : Scheme.{u}} (x : Y) {M N : Y.Modules} (f g : M ⟶ N) :
    stalkMapLinear x (f + g) = stalkMapLinear x f + stalkMapLinear x g := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [LinearMap.add_apply, stalkMapLinear_germ, stalkMapLinear_germ, stalkMapLinear_germ]
  change (N.presheaf.germ U x hxU).hom (f.val.app (Opposite.op U) s +
      g.val.app (Opposite.op U) s) =
    (N.presheaf.germ U x hxU).hom (f.val.app (Opposite.op U) s) +
      (N.presheaf.germ U x hxU).hom (g.val.app (Opposite.op U) s)
  exact AddMonoidHom.map_add _ _ _

/-- Stalk `LinearEquiv` induced by a sheaf-of-modules isomorphism. -/
noncomputable def stalkLinearEquivOfIsoCa {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (e : M ≅ N) : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMapLinear x e.hom) (stalkMapLinear x e.inv)
    (by rw [stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id_ca])
    (by rw [stalkMapLinear_comp, e.hom_inv_id, stalkMapLinear_id_ca])

@[simp] lemma stalkLinearEquivOfIsoCa_apply {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (e : M ≅ N) (m : M.presheaf.stalk x) :
    stalkLinearEquivOfIsoCa x e m = stalkMapLinear x e.hom m := rfl

private noncomputable def tensorStalkLinearEquivCa {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := stalkLinearEquivOfIsoCa x iso
  let e₂ := TauCeti.SheafOfModules.tensorStalkEquiv Y.sheaf M N x
  { toFun := fun z ↦ e₂ (e₁ z)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    map_add' := fun a b ↦
      (congrArg e₂ (e₁.map_add a b)).trans (e₂.map_add (e₁ a) (e₁ b))
    map_smul' := fun r a ↦ (congrArg e₂ (e₁.map_smul r a)).trans (e₂.map_smul r (e₁ a))
    left_inv := fun z ↦
      (congrArg e₁.symm (e₂.symm_apply_apply (e₁ z))).trans (e₁.symm_apply_apply z)
    right_inv := fun z ↦
      (congrArg e₂ (e₁.apply_symm_apply (e₂.symm z))).trans (e₂.apply_symm_apply z) }

private lemma stalkMapLinear_eq_stalkMapCommRing_ca {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) :
    (stalkMapLinear x f : M.presheaf.stalk x → N.presheaf.stalk x) =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val := by
  funext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMapLinear_germ]
  erw [PresheafOfModules.stalkMapCommRing_germ]
  rfl

private lemma tensorStalkLinearEquivCa_naturality_aux {Y : Scheme.{u}}
    {M M' N N' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (m : ↑(TopCat.Presheaf.stalk (M ⊗ N).val.presheaf x)) :
    (TauCeti.SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
          (M'.tensorUnderlyingIso N' ≪≫
            (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M' N').symm).hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m)) =
      TensorProduct.map
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk M'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val)
        (show ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk N'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val)
        ((TauCeti.SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
            (M.tensorUnderlyingIso N ≪≫
              (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M N).symm).hom.val
            m)) := by
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (M ⊗ N).val.presheaf m
  let iso : M ⊗ N ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  let φ : TauCeti.SheafOfModules.tensorProduct Y.sheaf M N ⟶
      TauCeti.SheafOfModules.tensorProduct Y.sheaf M' N' :=
    (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
        (f.val ⊗ₘ g.val) ≫
      (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M' N').inv
  have hnat_u := SheafOfModules.tensorUnderlyingIso_naturality f g
  have hcomp : (f ⊗ₘ g) ≫ iso'.hom = iso.hom ≫ φ := by
    dsimp only [iso, iso', φ, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, hnat_u]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hsec :
      iso'.hom.val.app (Opposite.op U) ((f ⊗ₘ g).val.app (Opposite.op U) s) =
        φ.val.app (Opposite.op U) (iso.hom.val.app (Opposite.op U) s) :=
    congrArg (fun k ↦ k.val.app (Opposite.op U) s) hcomp
  have hg1 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x (f ⊗ₘ g).val U hxU s
  have hg2 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso'.hom.val U hxU
    ((f ⊗ₘ g).val.app (Opposite.op U) s)
  have hg3 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso.hom.val U hxU s
  have hg4 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x φ.val U hxU
    (iso.hom.val.app (Opposite.op U) s)
  have h1 :
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) =
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) := by
    refine (congrArg
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val) hg1).trans ?_
    refine hg2.trans ?_
    refine (congrArg
      (TopCat.Presheaf.germ
        (TauCeti.SheafOfModules.tensorProduct Y.sheaf M' N').val.presheaf U x hxU)
      hsec).trans ?_
    refine hg4.symm.trans ?_
    exact congrArg (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val) hg3.symm
  refine (congrArg (TauCeti.SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x) h1).trans ?_
  exact LinearMap.congr_fun
    (TauCeti.SheafOfModules.tensorStalkEquiv_naturality Y.sheaf M N x f g)
    (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s))

private lemma tensorStalkLinearEquivCa_naturality {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y) :
    (tensorStalkLinearEquivCa M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) =
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkLinearEquivCa M N x).toLinearMap := by
  ext m
  let iso : M ⊗ N ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (TauCeti.SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  have hL : (tensorStalkLinearEquivCa M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) m =
      (TauCeti.SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (stalkMapLinear x iso'.hom (stalkMapLinear x (f ⊗ₘ g) m)) := rfl
  have hR : ((TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkLinearEquivCa M N x).toLinearMap) m =
      TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
        ((TauCeti.SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (stalkMapLinear x iso.hom m)) := rfl
  rw [hL, hR]
  have hnat := tensorStalkLinearEquivCa_naturality_aux f g x m
  have hf :
      (show (M.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val) =
      stalkMapLinear x f := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing_ca x f) z).symm
  have hg :
      (show (N.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val) =
      stalkMapLinear x g := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing_ca x g) z).symm
  have h1 : stalkMapLinear x (f ⊗ₘ g) m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing_ca x (f ⊗ₘ g)) m
  have h2 : ∀ z, stalkMapLinear x iso'.hom z =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val z :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing_ca x iso'.hom)
  have h3 : stalkMapLinear x iso.hom m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing_ca x iso.hom) m
  erw [h1, h2, h3, ← hf, ← hg]
  exact hnat

lemma stalkMapLinear_tensor_coord {Y : Scheme.{u}} (x : Y)
    {M₁ M₂ N₁ N₂ : Y.Modules} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    (eM : M₁.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eM' : M₂.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eN : N₁.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eN' : N₂.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eMN : (M₁ ⊗ N₁).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eMN' : (M₂ ⊗ N₂).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x) :
    ∃ u : (Y.presheaf.stalk x)ˣ,
      eMN' (stalkMapLinear x (f ⊗ₘ g) (eMN.symm 1)) =
        (u : Y.presheaf.stalk x) *
          (eM' (stalkMapLinear x f (eM.symm 1)) * eN' (stalkMapLinear x g (eN.symm 1))) := by
  let B := Y.presheaf.stalk x
  let e_src : (M₁ ⊗ N₁).presheaf.stalk x ≃ₗ[B] B :=
    (tensorStalkLinearEquivCa M₁ N₁ x).trans
      ((TensorProduct.congr eM eN).trans (TensorProduct.lid B B))
  let e_dst : (M₂ ⊗ N₂).presheaf.stalk x ≃ₗ[B] B :=
    (tensorStalkLinearEquivCa M₂ N₂ x).trans
      ((TensorProduct.congr eM' eN').trans (TensorProduct.lid B B))
  obtain ⟨u₁, hu₁⟩ := stalk_iso_compat x eMN e_src (Iso.refl _)
  obtain ⟨u₂, hu₂⟩ := stalk_iso_compat x e_dst eMN' (Iso.refl _)
  have hid₁ : (Iso.refl (M₁ ⊗ N₁)).hom = 𝟙 _ := rfl
  have hid₂ : (Iso.refl (M₂ ⊗ N₂)).hom = 𝟙 _ := rfl
  have h1 : e_src (eMN.symm 1) = (u₁ : B) := by
    have h0 := hu₁ (eMN.symm 1)
    rw [hid₁, stalkMapLinear_id_ca, LinearMap.id_apply, eMN.apply_symm_apply, mul_one] at h0
    exact h0
  have hcomp : e_dst (stalkMapLinear x (f ⊗ₘ g) (eMN.symm 1)) =
      (u₁ : B) * (eM' (stalkMapLinear x f (eM.symm 1)) *
        eN' (stalkMapLinear x g (eN.symm 1))) := by
    have hinv : (tensorStalkLinearEquivCa M₁ N₁ x) (eMN.symm 1) =
        (u₁ : B) • (eM.symm 1 ⊗ₜ[B] eN.symm 1) := by
      apply ((TensorProduct.congr eM eN).trans (TensorProduct.lid B B)).injective
      have hL : ((TensorProduct.congr eM eN).trans (TensorProduct.lid B B))
          ((tensorStalkLinearEquivCa M₁ N₁ x) (eMN.symm 1)) = (u₁ : B) := h1
      rw [hL, map_smul, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        eM.apply_symm_apply, eN.apply_symm_apply, TensorProduct.lid_tmul]
      simp only [smul_eq_mul, mul_one]
    have hnat := LinearMap.congr_fun (tensorStalkLinearEquivCa_naturality f g x) (eMN.symm 1)
    dsimp only [e_dst, LinearEquiv.trans_apply]
    change ((TensorProduct.congr eM' eN').trans (TensorProduct.lid B B))
      ((tensorStalkLinearEquivCa M₂ N₂ x).toLinearMap.comp
        (stalkMapLinear x (f ⊗ₘ g)) (eMN.symm 1)) = _
    rw [hnat, LinearMap.comp_apply]
    change ((TensorProduct.congr eM' eN').trans (TensorProduct.lid B B))
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
        ((tensorStalkLinearEquivCa M₁ N₁ x) (eMN.symm 1))) = _
    rw [hinv, map_smul, TensorProduct.map_tmul, map_smul,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, smul_eq_mul]
  refine ⟨u₂ * u₁, ?_⟩
  have h0 := hu₂ (stalkMapLinear x (f ⊗ₘ g) (eMN.symm 1))
  rw [hid₂, stalkMapLinear_id_ca, LinearMap.id_apply, hcomp] at h0
  rw [h0, Units.val_mul]
  ring

lemma stalkMapLinear_invertibleNpowHom_eq {𝒳 : Scheme.{u}} (x : 𝒳)
    {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳} (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj)
    (e₁ : 𝒜₁.obj.presheaf.stalk x ≃ₗ[𝒳.presheaf.stalk x] 𝒳.presheaf.stalk x)
    (e₂ : 𝒜₂.obj.presheaf.stalk x ≃ₗ[𝒳.presheaf.stalk x] 𝒳.presheaf.stalk x) :
    ∀ (m : ℕ)
      (e₁m : (𝒜₁.npow m).obj.presheaf.stalk x ≃ₗ[𝒳.presheaf.stalk x]
        𝒳.presheaf.stalk x)
      (e₂m : (𝒜₂.npow m).obj.presheaf.stalk x ≃ₗ[𝒳.presheaf.stalk x]
        𝒳.presheaf.stalk x),
      ∃ u : (𝒳.presheaf.stalk x)ˣ,
        e₂m (stalkMapLinear x (invertibleNpowHom Φ m) (e₁m.symm 1)) =
          (u : 𝒳.presheaf.stalk x) * (e₂ (stalkMapLinear x Φ (e₁.symm 1))) ^ m
  | 0, e₁0, e₂0 => by
    let eiso : (𝒜₁.npow 0).obj ≅ (𝒜₂.npow 0).obj :=
      eqToIso (by rw [𝒜₁.npow_zero, 𝒜₂.npow_zero])
    obtain ⟨u, hu⟩ := stalk_iso_compat x e₁0 e₂0 eiso
    refine ⟨u, ?_⟩
    have h0 := hu (e₁0.symm 1)
    rw [e₁0.apply_symm_apply, mul_one] at h0
    have heq : invertibleNpowHom Φ 0 = eiso.hom := rfl
    rw [heq, h0, pow_zero, mul_one]
  | k + 1, e₁s, e₂s => by
    let B := 𝒳.presheaf.stalk x
    obtain ⟨e₁k⟩ := stalk_invertible_coord_equiv (𝒜₁.npow k) x
    obtain ⟨e₂k⟩ := stalk_invertible_coord_equiv (𝒜₂.npow k) x
    obtain ⟨uk, huk⟩ := stalkMapLinear_invertibleNpowHom_eq x Φ e₁ e₂ k e₁k e₂k
    obtain ⟨e₁t⟩ := stalk_invertible_coord_equiv ((𝒜₁.npow k).tensorProduct 𝒜₁) x
    obtain ⟨e₂t⟩ := stalk_invertible_coord_equiv ((𝒜₂.npow k).tensorProduct 𝒜₂) x
    let iso₁ : (𝒜₁.npow (k + 1)).obj ≅ ((𝒜₁.npow k).obj ⊗ 𝒜₁.obj) :=
      npowSuccObjIso 𝒜₁ k
    let iso₂ : (𝒜₂.npow (k + 1)).obj ≅ ((𝒜₂.npow k).obj ⊗ 𝒜₂.obj) :=
      npowSuccObjIso 𝒜₂ k
    let e₁t' : ((𝒜₁.npow k).obj ⊗ 𝒜₁.obj).presheaf.stalk x ≃ₗ[B] B :=
      (stalkLinearEquivOfIsoCa x
        (InvertibleSheaf.tensorProductObjIso (𝒜₁.npow k) 𝒜₁).symm).trans e₁t
    let e₂t' : ((𝒜₂.npow k).obj ⊗ 𝒜₂.obj).presheaf.stalk x ≃ₗ[B] B :=
      (stalkLinearEquivOfIsoCa x
        (InvertibleSheaf.tensorProductObjIso (𝒜₂.npow k) 𝒜₂).symm).trans e₂t
    obtain ⟨uA, huA⟩ := stalk_iso_compat x e₁s e₁t' iso₁
    obtain ⟨uB, huB⟩ := stalk_iso_compat x e₂t' e₂s iso₂.symm
    obtain ⟨uT, huT⟩ := stalkMapLinear_tensor_coord x (invertibleNpowHom Φ k) Φ
      e₁k e₂k e₁ e₂ e₁t' e₂t'
    have h1 : e₁t' (stalkMapLinear x iso₁.hom (e₁s.symm 1)) = (uA : B) := by
      have h0 := huA (e₁s.symm 1)
      rwa [e₁s.apply_symm_apply, mul_one] at h0
    have h2 : stalkMapLinear x iso₁.hom (e₁s.symm 1) = (uA : B) • e₁t'.symm 1 := by
      apply e₁t'.injective
      rw [h1, e₁t'.map_smul, e₁t'.apply_symm_apply, smul_eq_mul, mul_one]
    have h3 : stalkMapLinear x (invertibleNpowHom Φ (k + 1)) (e₁s.symm 1) =
        (uA : B) • stalkMapLinear x iso₂.inv
          (stalkMapLinear x (invertibleNpowHom Φ k ⊗ₘ Φ) (e₁t'.symm 1)) := by
      change stalkMapLinear x (iso₁.hom ≫ (invertibleNpowHom Φ k ⊗ₘ Φ) ≫ iso₂.inv)
        (e₁s.symm 1) = _
      rw [← stalkMapLinear_comp, ← stalkMapLinear_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, h2, map_smul, map_smul]
    refine ⟨uA * (uB * (uT * uk)), ?_⟩
    rw [h3, e₂s.map_smul, smul_eq_mul]
    have h4 := huB (stalkMapLinear x (invertibleNpowHom Φ k ⊗ₘ Φ) (e₁t'.symm 1))
    change e₂s (stalkMapLinear x iso₂.inv _) = _ at h4
    rw [h4, huT, huk, pow_succ, Units.val_mul, Units.val_mul, Units.val_mul]
    ring

lemma stalkGerm_baseRingToGlobalSections {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (x : 𝒳) (r : R) :
    (𝒳.presheaf.germ ⊤ x trivial).hom (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) =
      algebraMap R (𝒳.presheaf.stalk x) r := by
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk R 𝒳 x, Scheme.baseRingToStalk_apply]

lemma stalkMapLinear_globalSectionsSmul {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (x : 𝒳) (M : 𝒳.Modules) (r : R) :
    stalkMapLinear x (M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)) =
      (algebraMap R (𝒳.presheaf.stalk x) r) • LinearMap.id := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMapLinear_germ, Scheme.Modules.globalSectionsSmul_app]
  change M.presheaf.germ U x hxU
      (𝒳.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) • s) =
    (algebraMap R (𝒳.presheaf.stalk x) r) • M.presheaf.germ U x hxU s
  rw [M.germ_smul x U hxU, 𝒳.presheaf.germ_res_apply]
  change (𝒳.presheaf.germ ⊤ x trivial).hom
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) • M.presheaf.germ U x hxU s = _
  rw [stalkGerm_baseRingToGlobalSections]

lemma algebraMap_stalkSpecializesCa {R : Type u} [CommRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] {y ξ : 𝒳} (hsp : y ⤳ ξ) (c : R) :
    𝒳.presheaf.stalkSpecializes hsp (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap R (𝒳.presheaf.stalk y) c := by
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ)) ≫
          𝒳.presheaf.stalkSpecializes hsp) =
        Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk y))) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over R 𝒳 ξ, ← Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_comp_over]
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

end StalkNpowAction

section AnnihilatorSurjection

lemma mono_whiskerRight_invertible_ca {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {M N : 𝒳.Modules} (f : M ⟶ N) [Mono f] :
    Mono (f ▷ L.obj) := by
  have _ : Mono (L.obj ◁ f) := mono_tensorLeft_invertible L f
  have hcomm : f ▷ L.obj = (β_ M L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ N L.obj).symm.hom := by
    rw [Iso.symm_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcomm]
  exact inferInstance

private lemma stalkMapLinear_tensor_unit_zero_of_smul_zero {Y : Scheme.{u}} (x : Y)
    {ℬ 𝒟 : InvertibleSheaf Y} (v : ℬ.obj ⟶ 𝒟.obj)
    (eℬ : ℬ.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (e𝒟 : 𝒟.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (K : Y.Modules)
    (hkill : ∀ z : K.presheaf.stalk x,
      (e𝒟 (stalkMapLinear x v (eℬ.symm 1))) • z = 0) :
    stalkMapLinear x (v ▷ K) = 0 := by
  let B := Y.presheaf.stalk x
  let c_v : B := e𝒟 (stalkMapLinear x v (eℬ.symm 1))
  let e_BK := tensorStalkLinearEquivCa ℬ.obj K x
  let e_DK := tensorStalkLinearEquivCa 𝒟.obj K x
  ext w
  rw [LinearMap.zero_apply]
  apply e_DK.injective
  rw [map_zero]
  have hnat := LinearMap.congr_fun (tensorStalkLinearEquivCa_naturality v (𝟙 K) x) w
  change e_DK (stalkMapLinear x (v ⊗ₘ 𝟙 K) w) =
    TensorProduct.map (stalkMapLinear x v) (stalkMapLinear x (𝟙 K)) (e_BK w) at hnat
  have hvK : (v ▷ K) = v ⊗ₘ 𝟙 K := (MonoidalCategory.tensorHom_id v K).symm
  rw [hvK, hnat]
  suffices hz : ∀ t : ℬ.obj.presheaf.stalk x ⊗[B] K.presheaf.stalk x,
      TensorProduct.map (stalkMapLinear x v) (stalkMapLinear x (𝟙 K)) t = 0 from hz (e_BK w)
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul b z =>
    have hb : b = (eℬ b) • eℬ.symm 1 := by
      apply eℬ.injective
      rw [eℬ.map_smul, eℬ.apply_symm_apply, smul_eq_mul, mul_one]
    have hv : stalkMapLinear x v b = (eℬ b * c_v) • e𝒟.symm 1 := by
      apply e𝒟.injective
      conv_lhs => rw [hb]
      rw [map_smul, e𝒟.map_smul, e𝒟.map_smul, e𝒟.apply_symm_apply, smul_eq_mul,
        smul_eq_mul, mul_one]
    rw [TensorProduct.map_tmul, stalkMapLinear_id_ca, LinearMap.id_apply, hv,
      TensorProduct.smul_tmul, mul_smul, hkill z, smul_zero, TensorProduct.tmul_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

private lemma valSnapperSheaf_locComp_cokernel_whiskerRight_le_of_stalk_dvd
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [𝒴.IsProjectiveOver (NormedField.valuationSubring K)]
    {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    [Flat (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {𝒜 𝒞 ℬ 𝒟 : InvertibleSheaf 𝒴}
    (u : 𝒜.obj ⟶ 𝒞.obj) (v : ℬ.obj ⟶ 𝒟.obj) [Mono u] [Mono v]
    (ht_u : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel u))
    (ht_v : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel v))
    (E : 𝒴.Modules) [E.IsCoherent] [Mono (v ▷ E)]
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (e𝒜 : 𝒜.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (e𝒞 : 𝒞.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (eℬ : ℬ.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (e𝒟 : 𝒟.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (hdvd : ∀ x : E.presheaf.stalk ξ.1, ∃ y : E.presheaf.stalk ξ.1,
      (e𝒟 (stalkMapLinear ξ.1 v (eℬ.symm 1))) • x =
        (e𝒞 (stalkMapLinear ξ.1 u (e𝒜.symm 1))) • y)
    (M_u M_v : InvertibleSheaf 𝒴) (F_u : Γ(M_u.obj, ⊤)) (F_v : Γ(M_v.obj, ⊤))
    (hξ_u : ξ.1 ∈ M_u.obj.nonvanishingLocus F_u)
    (hξ_v : ξ.1 ∈ M_v.obj.nonvanishingLocus F_v)
    (hη_u : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_u F_u (cokernel (u ▷ E))) = 0)
    (hη_v : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_v F_v (cokernel (v ▷ E))) = 0)
    (H : InvertibleSheaf 𝒴) (hH : H.IsGloballyGenerated) :
    let R := NormedField.valuationSubring K
    let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜.obj)
    let _ : 𝒞.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒞.obj)
    let _ : ℬ.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℬ.obj)
    let _ : 𝒟.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒟.obj)
    let _ : (𝒜.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒜 E
    let _ : (𝒞.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒞 E
    let _ : (ℬ.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) ℬ E
    let _ : (𝒟.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒟 E
    let _ : (cokernel (u ▷ E)).IsCoherent := inferInstance
    let _ : (cokernel (v ▷ E)).IsCoherent := inferInstance
    let _ : (locComp M_u F_u (cokernel (u ▷ E))).IsCoherent :=
      isCoherent_locComp M_u F_u (cokernel (u ▷ E))
    let _ : (locComp M_v F_v (cokernel (v ▷ E))).IsCoherent :=
      isCoherent_locComp M_v F_v (cokernel (v ▷ E))
    let htQ := isBaseTorsion_cokernel_whiskerRight u ht_u E
    let htP := isBaseTorsion_cokernel_whiskerRight v ht_v E
    valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_u F_u (cokernel (u ▷ E)))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htQ) (fun _ ↦ H) ≤
      valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_v F_v (cokernel (v ▷ E)))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htP) (fun _ ↦ H) := by
  intro R _ _ _ _ _ _ _ _ _ _ _ _ _ htQ htP
  let _ : HasFiniteBiproducts 𝒴.Modules := .of_hasFiniteProducts
  let B := 𝒴.presheaf.stalk ξ.1
  let c_u : B := e𝒞 (stalkMapLinear ξ.1 u (e𝒜.symm 1))
  let c_v : B := e𝒟 (stalkMapLinear ξ.1 v (eℬ.symm 1))
  let K_Q := cokernel (u ▷ E)
  let K_P := cokernel (v ▷ E)
  have hkill_KQ : ∀ z : K_Q.presheaf.stalk ξ.1, c_v • z = 0 := by
    intro z
    have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π (u ▷ E)) ξ.1
    obtain ⟨w, rfl⟩ := hsurj z
    rw [← (stalkMapLinear ξ.1 (cokernel.π (u ▷ E))).map_smul]
    let e_AE := tensorStalkLinearEquivCa 𝒜.obj E ξ.1
    let e_CE := tensorStalkLinearEquivCa 𝒞.obj E ξ.1
    suffices hin : ∃ w₀ : (𝒜.obj ⊗ E).presheaf.stalk ξ.1,
        stalkMapLinear ξ.1 (u ▷ E) w₀ = c_v • w by
      obtain ⟨w₀, hw₀⟩ := hin
      rw [← hw₀]
      change (stalkMapLinear ξ.1 (cokernel.π (u ▷ E)) ∘ₗ
        stalkMapLinear ξ.1 (u ▷ E)) w₀ = 0
      rw [stalkMapLinear_comp, cokernel.condition, stalkMapLinear_zero, LinearMap.zero_apply]
    suffices hinT : ∀ t : 𝒞.obj.presheaf.stalk ξ.1 ⊗[B] E.presheaf.stalk ξ.1,
        ∃ s : 𝒜.obj.presheaf.stalk ξ.1 ⊗[B] E.presheaf.stalk ξ.1,
          TensorProduct.map (stalkMapLinear ξ.1 u) (stalkMapLinear ξ.1 (𝟙 E)) s = c_v • t by
      obtain ⟨s, hs⟩ := hinT (e_CE w)
      refine ⟨e_AE.symm s, ?_⟩
      apply e_CE.injective
      have hnat := LinearMap.congr_fun
        (tensorStalkLinearEquivCa_naturality u (𝟙 E) ξ.1) (e_AE.symm s)
      change e_CE (stalkMapLinear ξ.1 (u ⊗ₘ 𝟙 E) (e_AE.symm s)) =
        TensorProduct.map (stalkMapLinear ξ.1 u) (stalkMapLinear ξ.1 (𝟙 E))
          (e_AE (e_AE.symm s)) at hnat
      have huE : (u ▷ E) = u ⊗ₘ 𝟙 E := (MonoidalCategory.tensorHom_id u E).symm
      change e_CE (stalkMapLinear ξ.1 (u ▷ E) (e_AE.symm s)) = e_CE (c_v • w)
      rw [huE, hnat, e_AE.apply_symm_apply, hs, e_CE.map_smul]
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      obtain ⟨y, hy⟩ := hdvd x
      have hc_eq : c = (e𝒞 c) • e𝒞.symm 1 := by
        apply e𝒞.injective
        rw [e𝒞.map_smul, e𝒞.apply_symm_apply, smul_eq_mul, mul_one]
      have hu_eq : stalkMapLinear ξ.1 u (e𝒜.symm 1) = c_u • e𝒞.symm 1 := by
        apply e𝒞.injective
        rw [e𝒞.map_smul, e𝒞.apply_symm_apply, smul_eq_mul, mul_one]
      refine ⟨((e𝒞 c) • e𝒜.symm 1) ⊗ₜ[B] y, ?_⟩
      rw [TensorProduct.map_tmul, map_smul, stalkMapLinear_id_ca, LinearMap.id_apply, hu_eq]
      calc ((e𝒞 c • c_u • e𝒞.symm 1) ⊗ₜ[B] y)
          = (c_u • (e𝒞 c • e𝒞.symm 1)) ⊗ₜ[B] y := by
              congr 1; rw [smul_comm]
        _ = (c_u • c) ⊗ₜ[B] y := by rw [← hc_eq]
        _ = c ⊗ₜ[B] (c_u • y) := by rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        _ = c ⊗ₜ[B] (c_v • x) := by rw [← hy]
        _ = c_v • (c ⊗ₜ[B] x) := by rw [TensorProduct.tmul_smul]
    | add a b ha hb =>
      obtain ⟨s₁, hs₁⟩ := ha
      obtain ⟨s₂, hs₂⟩ := hb
      exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂, smul_add]⟩
  have hstalk_vK : stalkMapLinear ξ.1 (v ▷ K_Q) = 0 :=
    stalkMapLinear_tensor_unit_zero_of_smul_zero ξ.1 v eℬ e𝒟 K_Q hkill_KQ
  let 𝒦_ann := Abelian.image (v ▷ K_Q)
  have _ : (𝒟.obj ⊗ K_Q).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒟 K_Q
  have _ : 𝒦_ann.IsCoherent := isCoherent_image_eval (v ▷ K_Q)
  have hsub_ann : Subsingleton (𝒦_ann.presheaf.stalk ξ.1) := by
    have hinj := stalkMapLinear_injective_of_mono ξ.1 (Abelian.image.ι (v ▷ K_Q))
    have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine
      (Abelian.factorThruImage (v ▷ K_Q)) ξ.1
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : 𝒦_ann.presheaf.stalk ξ.1, z = 0 from (h0 a).trans (h0 b).symm
    intro z
    obtain ⟨w, rfl⟩ := hsurj z
    apply hinj
    rw [map_zero]
    change (stalkMapLinear ξ.1 (Abelian.image.ι (v ▷ K_Q)) ∘ₗ
      stalkMapLinear ξ.1 (Abelian.factorThruImage (v ▷ K_Q))) w = 0
    rw [stalkMapLinear_comp, Abelian.image.fac, hstalk_vK, LinearMap.zero_apply]
  have _ : IsProper (𝒴 ↘ Spec (.of R)) := h𝒴.isProper_model
  obtain ⟨ℋ, hℋ⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒴)
  obtain ⟨M₀, g₀, hξ_g₀, hkill_g₀⟩ :=
    exists_global_annihilator_of_stalk_subsingleton hℋ 𝒦_ann hsub_ann
  let _ : M₀.dual.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M₀.dual.obj)
  let _ : (M₀.dual.obj ⊗ (𝒟.obj ⊗ K_Q)).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) M₀.dual (𝒟.obj ⊗ K_Q)
  let loc_DK := locComp M₀ g₀ (𝒟.obj ⊗ K_Q)
  have _ : loc_DK.IsCoherent := isCoherent_locComp M₀ g₀ (𝒟.obj ⊗ K_Q)
  let m₀ : M₀.dual.obj ⊗ (𝒟.obj ⊗ K_Q) ⟶ loc_DK :=
    Abelian.factorThruImage (multSectionMor M₀ g₀ (𝒟.obj ⊗ K_Q))
  have hm₀_zero : (M₀.dual.obj ◁ (v ▷ K_Q)) ≫ m₀ = 0 := by
    rw [← cancel_mono (Abelian.image.ι (multSectionMor M₀ g₀ (𝒟.obj ⊗ K_Q))),
      Category.assoc, Abelian.image.fac, Limits.zero_comp, multSectionMor_naturality]
    have hfac : v ▷ K_Q = Abelian.factorThruImage (v ▷ K_Q) ≫ Abelian.image.ι (v ▷ K_Q) :=
      (Abelian.image.fac (v ▷ K_Q)).symm
    rw [hfac, ← Category.assoc, ← multSectionMor_naturality, Category.assoc, hkill_g₀,
      Limits.zero_comp, Limits.comp_zero]
  let L₀ := M₀.dual.tensorProduct 𝒞
  let _ : L₀.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := L₀.obj)
  let σ_DCE : 𝒟.obj ⊗ (𝒞.obj ⊗ E) ≅ 𝒞.obj ⊗ (𝒟.obj ⊗ E) :=
    (α_ 𝒟.obj 𝒞.obj E).symm ≪≫
      MonoidalCategory.whiskerRightIso (β_ 𝒟.obj 𝒞.obj) E ≪≫ (α_ 𝒞.obj 𝒟.obj E)
  let σ_BCE : ℬ.obj ⊗ (𝒞.obj ⊗ E) ≅ 𝒞.obj ⊗ (ℬ.obj ⊗ E) :=
    (α_ ℬ.obj 𝒞.obj E).symm ≪≫
      MonoidalCategory.whiskerRightIso (β_ ℬ.obj 𝒞.obj) E ≪≫ (α_ 𝒞.obj ℬ.obj E)
  have hσ_nat : (v ▷ (𝒞.obj ⊗ E)) ≫ σ_DCE.hom =
      σ_BCE.hom ≫ (𝒞.obj ◁ (v ▷ E)) := by
    simp only [σ_DCE, σ_BCE, Iso.trans_hom, Iso.symm_hom,
      MonoidalCategory.whiskerRightIso_hom, Category.assoc]
    rw [← Category.assoc _ (α_ 𝒟.obj 𝒞.obj E).inv,
      MonoidalCategory.associator_inv_naturality_left, Category.assoc]
    congr 1
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      BraidedCategory.braiding_naturality_left, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    congr 1
    exact MonoidalCategory.associator_naturality_middle 𝒞.obj v E
  let e_D : L₀.obj ⊗ (𝒟.obj ⊗ E) ≅ M₀.dual.obj ⊗ (𝒟.obj ⊗ (𝒞.obj ⊗ E)) :=
    (MonoidalCategory.whiskerRightIso (InvertibleSheaf.tensorProductObjIso M₀.dual 𝒞)
      (𝒟.obj ⊗ E)) ≪≫
      (α_ M₀.dual.obj 𝒞.obj (𝒟.obj ⊗ E)) ≪≫
      (MonoidalCategory.whiskerLeftIso M₀.dual.obj σ_DCE.symm)
  let e_B : L₀.obj ⊗ (ℬ.obj ⊗ E) ≅ M₀.dual.obj ⊗ (ℬ.obj ⊗ (𝒞.obj ⊗ E)) :=
    (MonoidalCategory.whiskerRightIso (InvertibleSheaf.tensorProductObjIso M₀.dual 𝒞)
      (ℬ.obj ⊗ E)) ≪≫
      (α_ M₀.dual.obj 𝒞.obj (ℬ.obj ⊗ E)) ≪≫
      (MonoidalCategory.whiskerLeftIso M₀.dual.obj σ_BCE.symm)
  have he_comm : (L₀.obj ◁ (v ▷ E)) ≫ e_D.hom =
      e_B.hom ≫ (M₀.dual.obj ◁ (v ▷ (𝒞.obj ⊗ E))) := by
    simp only [e_D, e_B, Iso.trans_hom, MonoidalCategory.whiskerRightIso_hom,
      MonoidalCategory.whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc _
        ((InvertibleSheaf.tensorProductObjIso M₀.dual 𝒞).hom ▷ (𝒟.obj ⊗ E)),
      MonoidalCategory.whisker_exchange, Category.assoc]
    congr 1
    rw [← Category.assoc _ (α_ M₀.dual.obj 𝒞.obj (𝒟.obj ⊗ E)).hom,
      MonoidalCategory.associator_naturality_right, Category.assoc]
    congr 1
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    congr 1
    rw [← cancel_mono σ_DCE.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hσ_nat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let π_u : 𝒞.obj ⊗ E ⟶ K_Q := cokernel.π (u ▷ E)
  let q_big : L₀.obj ⊗ (𝒟.obj ⊗ E) ⟶ loc_DK :=
    e_D.hom ≫ (M₀.dual.obj ◁ (𝒟.obj ◁ π_u)) ≫ m₀
  have hq_zero : (L₀.obj ◁ (v ▷ E)) ≫ q_big = 0 := by
    dsimp only [q_big]
    rw [← Category.assoc, he_comm, Category.assoc, ← Category.assoc (M₀.dual.obj ◁ _),
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whisker_exchange,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hm₀_zero, Limits.comp_zero,
      Limits.comp_zero]
  have _ : Epi (𝒟.obj ◁ π_u) := epi_tensorLeft_invertible 𝒟 π_u
  have _ : Epi (M₀.dual.obj ◁ (𝒟.obj ◁ π_u)) :=
    epi_tensorLeft_invertible M₀.dual (𝒟.obj ◁ π_u)
  have _ : Epi m₀ := inferInstance
  have _ : Epi q_big := by
    dsimp only [q_big]
    have _ : Epi ((M₀.dual.obj ◁ (𝒟.obj ◁ π_u)) ≫ m₀) := epi_comp _ _
    exact epi_comp _ _
  let φ_surj : L₀.obj ⊗ K_P ⟶ loc_DK :=
    (cokernelWhiskerLeftIsoEval L₀ (v ▷ E)).inv ≫
      cokernel.desc (L₀.obj ◁ (v ▷ E)) q_big hq_zero
  have _ : Epi φ_surj := epi_comp _ _
  have ht_DK : IsBaseTorsion R 𝒴 (𝒟.obj ⊗ K_Q) := isBaseTorsion_tensor_invertible 𝒟 htQ
  have ht_locDK : IsBaseTorsion R 𝒴 loc_DK :=
    isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_DK
  have ht_LP : IsBaseTorsion R 𝒴 (L₀.obj ⊗ K_P) := isBaseTorsion_tensor_invertible L₀ htP
  have _ : (L₀.obj ⊗ K_P).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L₀ K_P
  let 𝒬_all := K_Q ⊞ ((𝒟.obj ⊗ K_Q) ⊞ (loc_DK ⊞ ((L₀.obj ⊗ K_P) ⊞ K_P)))
  have _ : 𝒬_all.IsCoherent := inferInstance
  have ht_all : IsBaseTorsion R 𝒴 𝒬_all :=
    isBaseTorsion_biprod_eval htQ
      (isBaseTorsion_biprod_eval ht_DK
        (isBaseTorsion_biprod_eval ht_locDK
          (isBaseTorsion_biprod_eval ht_LP htP)))
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  obtain ⟨N, _, hN_kill⟩ := isBaseTorsion_implies_kill_pow ht_all hπ0 hπ1
  obtain ⟨D, _, F_big, hξ_big, hη_big⟩ :=
    exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒴 hℋ hπ0 hπ1 N 𝒬_all hN_kill ξ.2
  let M_big := ℋ.npow D
  have hη_KQ := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big biprod.inl
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_DK := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr) (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_locDK := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr ≫ biprod.inr) (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_LP := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr)
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_KP := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inr ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr)
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have _ : (locComp M_big F_big K_Q).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (𝒟.obj ⊗ K_Q)).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big loc_DK).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (L₀.obj ⊗ K_P)).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big K_P).IsCoherent := isCoherent_locComp _ _ _
  have h1 := valSnapperSheaf_locComp_indep_mf h𝒴 M_u M_big F_u F_big ξ hξ_u hξ_big K_Q
    htQ hη_u hη_KQ (fun _ ↦ H)
  have h2 := valSnapperSheaf_locComp_tensor_invertible_eq h𝒴 M_big F_big 𝒟 K_Q htQ
    (fun _ ↦ H)
  have h3 := valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒴 M_big F_big ξ hξ_big
    ht_locDK ht_DK hη_locDK hη_DK (Abelian.image.ι (multSectionMor M₀ g₀ (𝒟.obj ⊗ K_Q)))
    (stalkMapLinear_locComp_iota_bijective ξ.1 M₀ g₀ (𝒟.obj ⊗ K_Q) hξ_g₀) (fun _ ↦ H)
  have h4 := valSnapperSheaf_locComp_le_of_stalk_surjective h𝒴 M_big F_big ξ hξ_big
    ht_LP ht_locDK hη_LP hη_locDK φ_surj
    (stalkMapLinear_surjective_of_epi_of_isAffine φ_surj ξ.1) H hH
  have h5 := valSnapperSheaf_locComp_tensor_invertible_eq h𝒴 M_big F_big L₀ K_P htP
    (fun _ ↦ H)
  have h6 := valSnapperSheaf_locComp_indep_mf h𝒴 M_v M_big F_v F_big ξ hξ_v hξ_big K_P
    htP hη_v hη_KP (fun _ ↦ H)
  linarith

end AnnihilatorSurjection

section IntegralClosurePoly

/-- Canonical isomorphism `L^{\otimes a} ⊗ L^{\otimes b} ≅ L^{\otimes (a + b)}`. -/
noncomputable def npowAddObjIso {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳) (a : ℕ) :
    ∀ b : ℕ, (L.npow a).obj ⊗ (L.npow b).obj ≅ (L.npow (a + b)).obj
  | 0 =>
    MonoidalCategory.whiskerLeftIso (L.npow a).obj
        (eqToIso (congrArg (fun M : InvertibleSheaf 𝒳 ↦ M.obj) L.npow_zero) ≪≫
          InvertibleSheaf.trivialObjIsoUnit 𝒳) ≪≫
      (ρ_ (L.npow a).obj)
  | b + 1 =>
    MonoidalCategory.whiskerLeftIso (L.npow a).obj (npowSuccObjIso L b) ≪≫
      (α_ (L.npow a).obj (L.npow b).obj L.obj).symm ≪≫
      MonoidalCategory.whiskerRightIso (npowAddObjIso L a b) L.obj ≪≫
      (npowSuccObjIso L (a + b)).symm

@[simp] lemma npowAddObjIso_zero {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳) (a : ℕ) :
    npowAddObjIso L a 0 =
      MonoidalCategory.whiskerLeftIso (L.npow a).obj
          (eqToIso (congrArg (fun M : InvertibleSheaf 𝒳 ↦ M.obj) L.npow_zero) ≪≫
            InvertibleSheaf.trivialObjIsoUnit 𝒳) ≪≫
        (ρ_ (L.npow a).obj) := rfl

private noncomputable def cokernelWhiskerRightIsoCa {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f] :
    cokernel (f ▷ L.obj) ≅ L.obj ⊗ cokernel f :=
  let hcomm : f ▷ L.obj = (β_ A L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ B L.obj).symm.hom := by
    rw [Iso.symm_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let e₁ : cokernel (f ▷ L.obj) ≅ cokernel ((β_ A L.obj).hom ≫ (L.obj ◁ f) ≫
      (β_ B L.obj).symm.hom) :=
    eqToIso (congrArg (fun g : A ⊗ L.obj ⟶ B ⊗ L.obj ↦ cokernel g) hcomm)
  let e₂ : cokernel ((β_ A L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ B L.obj).symm.hom) ≅
      cokernel (L.obj ◁ f) :=
    HasColimit.isoOfNatIso
      (parallelPair.ext (β_ A L.obj) (β_ B L.obj) (by simp) (by simp))
  e₁ ≪≫ e₂ ≪≫ cokernelWhiskerLeftIsoEval L f

lemma mono_whiskerLeft_of_mono_sub {𝒳 : Scheme.{u}}
    (𝒜 𝒞 𝒦_inv : InvertibleSheaf 𝒳) (u : 𝒜.obj ⟶ 𝒞.obj) [Mono u]
    {E : 𝒳.Modules} (ι : E ⟶ 𝒦_inv.obj) [Mono ι] :
    Mono (u ▷ E) := by
  have _ : Mono (𝒜.obj ◁ ι) := mono_tensorLeft_invertible 𝒜 ι
  have _ : Mono (u ▷ 𝒦_inv.obj) := mono_whiskerRight_invertible_ca 𝒦_inv u
  have hfac : (u ▷ E) ≫ (𝒞.obj ◁ ι) = (𝒜.obj ◁ ι) ≫ (u ▷ 𝒦_inv.obj) :=
    (MonoidalCategory.whisker_exchange u ι).symm
  have _ : Mono ((u ▷ E) ≫ (𝒞.obj ◁ ι)) := by rw [hfac]; exact mono_comp _ _
  exact mono_of_mono (u ▷ E) (𝒞.obj ◁ ι)

lemma isBaseTorsion_cokernel_of_fac_pow {R : Type u} [CommRing R] [IsDomain R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] {E 𝒦 : 𝒳.Modules}
    (f₀ : 𝒦 ⟶ E) (ι : E ⟶ 𝒦) [Mono ι] {π : R} (hπ0 : π ≠ 0) (N : ℕ)
    (hfac : f₀ ≫ ι =
      𝒦.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ N))) :
    IsBaseTorsion R 𝒳 (cokernel f₀) ∧ IsBaseTorsion R 𝒳 (cokernel ι) := by
  have hπN : π ^ N ≠ 0 := pow_ne_zero N hπ0
  have hE : E.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ N)) =
      ι ≫ f₀ := by
    rw [← cancel_mono ι, Category.assoc, hfac, ← Scheme.Modules.globalSectionsSmul_naturality]
  refine ⟨⟨π ^ N, hπN, ?_⟩, ⟨π ^ N, hπN, ?_⟩⟩
  · rw [← cancel_epi (cokernel.π f₀), ← Scheme.Modules.globalSectionsSmul_naturality, hE,
      Category.assoc, cokernel.condition, Limits.comp_zero, Limits.comp_zero]
  · rw [← cancel_epi (cokernel.π ι), ← Scheme.Modules.globalSectionsSmul_naturality,
      ← hfac, Category.assoc, cokernel.condition, Limits.comp_zero, Limits.comp_zero]

lemma valSnapperSheaf_locComp_cokernel_sandwich_le
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [𝒴.IsProjectiveOver (NormedField.valuationSubring K)]
    {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    [Flat (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {𝒜 𝒞 ℬ 𝒟 𝒦_inv : InvertibleSheaf 𝒴}
    (u : 𝒜.obj ⟶ 𝒞.obj) (v : ℬ.obj ⟶ 𝒟.obj) [Mono u] [Mono v]
    (ht_u : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel u))
    (ht_v : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel v))
    {S_E : 𝒴.Modules} [S_E.IsCoherent] (θ : S_E ⟶ 𝒦_inv.obj)
    (f₀ : 𝒦_inv.obj ⟶ Abelian.image θ)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (N_kill : ℕ)
    (hfac : f₀ ≫ Abelian.image.ι θ =
      𝒦_inv.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections
        (NormedField.valuationSubring K) 𝒴 (π ^ N_kill)))
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (e𝒜 : 𝒜.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (e𝒞 : 𝒞.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (eℬ : ℬ.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (e𝒟 : 𝒟.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (hdvd : ∀ x : (Abelian.image θ).presheaf.stalk ξ.1,
      ∃ y : (Abelian.image θ).presheaf.stalk ξ.1,
        (e𝒟 (stalkMapLinear ξ.1 v (eℬ.symm 1))) • x =
          (e𝒞 (stalkMapLinear ξ.1 u (e𝒜.symm 1))) • y)
    (M_u M_v : InvertibleSheaf 𝒴) (F_u : Γ(M_u.obj, ⊤)) (F_v : Γ(M_v.obj, ⊤))
    (hξ_u : ξ.1 ∈ M_u.obj.nonvanishingLocus F_u)
    (hξ_v : ξ.1 ∈ M_v.obj.nonvanishingLocus F_v)
    (hη_u : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_u F_u (cokernel u)) = 0)
    (hη_v : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_v F_v (cokernel v)) = 0)
    (H : InvertibleSheaf 𝒴) (hH : H.IsGloballyGenerated) :
    let R := NormedField.valuationSubring K
    let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜.obj)
    let _ : 𝒞.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒞.obj)
    let _ : ℬ.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℬ.obj)
    let _ : 𝒟.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒟.obj)
    let _ : (cokernel u).IsCoherent := inferInstance
    let _ : (cokernel v).IsCoherent := inferInstance
    let _ : (locComp M_u F_u (cokernel u)).IsCoherent := isCoherent_locComp M_u F_u (cokernel u)
    let _ : (locComp M_v F_v (cokernel v)).IsCoherent := isCoherent_locComp M_v F_v (cokernel v)
    valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_u F_u (cokernel u))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_u) (fun _ ↦ H) ≤
      valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_v F_v (cokernel v))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_v) (fun _ ↦ H) := by
  intro R _ _ _ _ _ _ _ _ _
  let _ : HasFiniteBiproducts 𝒴.Modules := .of_hasFiniteProducts
  have _ : 𝒦_inv.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒦_inv.obj)
  have _ : 𝒦_inv.obj.IsCoherent := inferInstance
  let E := Abelian.image θ
  let ι_E : E ⟶ 𝒦_inv.obj := Abelian.image.ι θ
  have _ : E.IsCoherent := isCoherent_image_eval θ
  have hπR0 : π ≠ 0 := fun h ↦ hπ0 (congrArg Subtype.val h)
  have hfac_mono : Mono (f₀ ≫ ι_E) := by
    rw [hfac]
    have hpow0 : π ^ N_kill ≠ 0 := pow_ne_zero N_kill hπR0
    exact mono_globalSectionsSmul_of_invertible 𝒦_inv hpow0
  have _ : Mono f₀ := mono_of_mono f₀ ι_E
  obtain ⟨ht_f0, ht_iE⟩ := isBaseTorsion_cokernel_of_fac_pow f₀ ι_E hπR0 N_kill hfac
  have _ : (cokernel f₀).IsCoherent := inferInstance
  have _ : (cokernel ι_E).IsCoherent := inferInstance
  let S₀ : ShortComplex 𝒴.Modules :=
    ShortComplex.mk f₀ (cokernel.π f₀) (cokernel.condition f₀)
  have hS₀ : S₀.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f₀)
      mono_f := inferInstance
      epi_g := inferInstance }
  let S₁ : ShortComplex 𝒴.Modules :=
    ShortComplex.mk ι_E (cokernel.π ι_E) (cokernel.condition ι_E)
  have hS₁ : S₁.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι_E)
      mono_f := inferInstance
      epi_g := inferInstance }
  have _ : Mono (u ▷ E) := mono_whiskerLeft_of_mono_sub 𝒜 𝒞 𝒦_inv u ι_E
  have _ : Mono (v ▷ E) := mono_whiskerLeft_of_mono_sub ℬ 𝒟 𝒦_inv v ι_E
  have _ : Mono (u ▷ 𝒦_inv.obj) := mono_whiskerRight_invertible_ca 𝒦_inv u
  have _ : Mono (v ▷ 𝒦_inv.obj) := mono_whiskerRight_invertible_ca 𝒦_inv v
  have _ : (𝒜.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒜 E
  have _ : (𝒞.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒞 E
  have _ : (ℬ.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) ℬ E
  have _ : (𝒟.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒟 E
  have _ : (𝒜.obj ⊗ 𝒦_inv.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜 𝒦_inv.obj
  have _ : (𝒞.obj ⊗ 𝒦_inv.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒞 𝒦_inv.obj
  have _ : (ℬ.obj ⊗ 𝒦_inv.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) ℬ 𝒦_inv.obj
  have _ : (𝒟.obj ⊗ 𝒦_inv.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒟 𝒦_inv.obj
  have _ : (cokernel (u ▷ E)).IsCoherent := inferInstance
  have _ : (cokernel (v ▷ E)).IsCoherent := inferInstance
  have _ : (cokernel (u ▷ 𝒦_inv.obj)).IsCoherent := inferInstance
  have _ : (cokernel (v ▷ 𝒦_inv.obj)).IsCoherent := inferInstance
  have ht_uE := isBaseTorsion_cokernel_whiskerRight u ht_u E
  have ht_vE := isBaseTorsion_cokernel_whiskerRight v ht_v E
  have ht_uK := isBaseTorsion_cokernel_whiskerRight u ht_u 𝒦_inv.obj
  have ht_vK := isBaseTorsion_cokernel_whiskerRight v ht_v 𝒦_inv.obj
  have _ : (𝒦_inv.obj ⊗ cokernel u).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒦_inv (cokernel u)
  have _ : (𝒦_inv.obj ⊗ cokernel v).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒦_inv (cokernel v)
  have ht_Ku : IsBaseTorsion R 𝒴 (𝒦_inv.obj ⊗ cokernel u) :=
    isBaseTorsion_tensor_invertible 𝒦_inv ht_u
  have ht_Kv : IsBaseTorsion R 𝒴 (𝒦_inv.obj ⊗ cokernel v) :=
    isBaseTorsion_tensor_invertible 𝒦_inv ht_v
  let 𝒬_all := cokernel u ⊞ (cokernel (u ▷ 𝒦_inv.obj) ⊞ (cokernel (u ▷ E) ⊞
    (cokernel (v ▷ E) ⊞ (cokernel (v ▷ 𝒦_inv.obj) ⊞ cokernel v))))
  have _ : 𝒬_all.IsCoherent := inferInstance
  have ht_all : IsBaseTorsion R 𝒴 𝒬_all :=
    isBaseTorsion_biprod_eval ht_u (isBaseTorsion_biprod_eval ht_uK
      (isBaseTorsion_biprod_eval ht_uE (isBaseTorsion_biprod_eval ht_vE
        (isBaseTorsion_biprod_eval ht_vK ht_v))))
  have _ : IsProper (𝒴 ↘ Spec (.of R)) := h𝒴.isProper_model
  obtain ⟨ℋ, hℋ⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒴)
  obtain ⟨N, _, hN_kill⟩ := isBaseTorsion_implies_kill_pow ht_all hπ0 hπ1
  obtain ⟨D, _, F_big, hξ_big, hη_big⟩ :=
    exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒴 hℋ hπ0 hπ1 N 𝒬_all hN_kill ξ.2
  let M_big := ℋ.npow D
  have hη_u_b := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big biprod.inl
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_uK := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr) (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_uE := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr ≫ biprod.inr) (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_vE := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr)
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_vK := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr)
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_v_b := fun (η : topSpecialFiberPoints K Y 𝒴 h𝒴) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inr ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr ≫ biprod.inr)
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have _ : (locComp M_big F_big (cokernel u)).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel (u ▷ 𝒦_inv.obj))).IsCoherent :=
    isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel (u ▷ E))).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel (v ▷ E))).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel (v ▷ 𝒦_inv.obj))).IsCoherent :=
    isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel v)).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (𝒦_inv.obj ⊗ cokernel u)).IsCoherent :=
    isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (𝒦_inv.obj ⊗ cokernel v)).IsCoherent :=
    isCoherent_locComp _ _ _
  let e_uK := cokernelWhiskerRightIsoCa 𝒦_inv u
  let e_vK := cokernelWhiskerRightIsoCa 𝒦_inv v
  have hη_Ku : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_big F_big (𝒦_inv.obj ⊗ cokernel u)) = 0 :=
    fun η hne ↦ by
      have _ : Epi (M_big.dual.obj ◁ e_uK.hom) := epi_tensorLeft_invertible M_big.dual e_uK.hom
      have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine (M_big.dual.obj ◁ e_uK.hom) η.1
      ext z
      obtain ⟨w, rfl⟩ := hsurj z
      change (stalkMapLinear η.1 (multSectionMor M_big F_big (𝒦_inv.obj ⊗ cokernel u)) ∘ₗ
        stalkMapLinear η.1 (M_big.dual.obj ◁ e_uK.hom)) w = 0
      rw [stalkMapLinear_comp, multSectionMor_naturality, ← stalkMapLinear_comp, hη_uK η hne]
      simp
  have hη_Kv : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_big F_big (𝒦_inv.obj ⊗ cokernel v)) = 0 :=
    fun η hne ↦ by
      have _ : Epi (M_big.dual.obj ◁ e_vK.hom) := epi_tensorLeft_invertible M_big.dual e_vK.hom
      have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine (M_big.dual.obj ◁ e_vK.hom) η.1
      ext z
      obtain ⟨w, rfl⟩ := hsurj z
      change (stalkMapLinear η.1 (multSectionMor M_big F_big (𝒦_inv.obj ⊗ cokernel v)) ∘ₗ
        stalkMapLinear η.1 (M_big.dual.obj ◁ e_vK.hom)) w = 0
      rw [stalkMapLinear_comp, multSectionMor_naturality, ← stalkMapLinear_comp, hη_vK η hne]
      simp
  have h_ind_u := valSnapperSheaf_locComp_indep_mf h𝒴 M_u M_big F_u F_big ξ hξ_u hξ_big
    (cokernel u) ht_u hη_u hη_u_b (fun _ ↦ H)
  have h_ten_u := valSnapperSheaf_locComp_tensor_invertible_eq h𝒴 M_big F_big 𝒦_inv
    (cokernel u) ht_u (fun _ ↦ H)
  have h_iso_u := valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒴 M_big F_big ξ hξ_big
    ht_uK ht_Ku hη_uK hη_Ku e_uK.hom
    (stalkLinearEquivOfIsoCa ξ.1 e_uK).bijective (fun _ ↦ H)
  have h_sub_u := valSnapperSheaf_locComp_cokernel_sub_eq h𝒴 f₀ (cokernel.π f₀)
    (cokernel.condition f₀) hS₀ ht_f0 𝒜 𝒞 u ht_u M_big M_big F_big F_big ξ hξ_big
    hξ_big hη_uK hη_uE (fun _ ↦ H)
  have h_mid := valSnapperSheaf_locComp_cokernel_whiskerRight_le_of_stalk_dvd h𝒴 u v ht_u ht_v E
    ξ e𝒜 e𝒞 eℬ e𝒟 hdvd M_big M_big F_big F_big hξ_big hξ_big hη_uE hη_vE H hH
  have h_sub_v := valSnapperSheaf_locComp_cokernel_sub_eq h𝒴 ι_E (cokernel.π ι_E)
    (cokernel.condition ι_E) hS₁ ht_iE ℬ 𝒟 v ht_v M_big M_big F_big F_big ξ hξ_big hξ_big
    hη_vE hη_vK (fun _ ↦ H)
  have h_iso_v := valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒴 M_big F_big ξ hξ_big
    ht_vK ht_Kv hη_vK hη_Kv e_vK.hom
    (stalkLinearEquivOfIsoCa ξ.1 e_vK).bijective (fun _ ↦ H)
  have h_ten_v := valSnapperSheaf_locComp_tensor_invertible_eq h𝒴 M_big F_big 𝒦_inv
    (cokernel v) ht_v (fun _ ↦ H)
  have h_ind_v := valSnapperSheaf_locComp_indep_mf h𝒴 M_v M_big F_v F_big ξ hξ_v hξ_big
    (cokernel v) ht_v hη_v hη_v_b (fun _ ↦ H)
  linarith

lemma exists_monic_poly_rel_of_seminorm_div_le_one
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (hξ₀ : π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    {a_el b_el : 𝒴.presheaf.stalk ξ.1} (hb0 : b_el ≠ 0)
    (hle :
      let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
      let iB : 𝒴.presheaf.stalk ξ.1 →+* Y.functionField :=
        jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField)
      let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
      let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
      let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
      let hq_gen : q_ξ.point = genericPoint Y :=
        (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1
      let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
        (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
      q_ξ.seminorm (toRes (iB a_el)) ≤ q_ξ.seminorm (toRes (iB b_el))) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (c : Fin r → 𝒴.presheaf.stalk ξ.1),
      a_el ^ r = ∑ m : Fin r, c m * a_el ^ (r - 1 - m.val) * b_el ^ (m.val + 1) := by
  let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
  let B := 𝒴.presheaf.stalk ξ.1
  let iB : B →+* Y.functionField :=
    jY.functionFieldMap.hom.comp (algebraMap B 𝒴.functionField)
  have _ : IsIntegral 𝒳₀ := isIntegral_of_isProperFlatModelOver K h𝒳₀
  have _ : IsIntegral 𝒳₁ := isIntegral_of_isProperFlatModelOver K h𝒳₁
  have _ : IsIntegral 𝒴 := isIntegral_of_isProperFlatModelOver K h𝒴
  have hiB_inj : Function.Injective iB := by
    have hinj1 : Function.Injective (algebraMap B 𝒴.functionField) :=
      IsFractionRing.injective B 𝒴.functionField
    have hinj2 : Function.Injective jY.functionFieldMap.hom := by
      have _ : IsDominant jY := inferInstance
      have _ : IsIso (jY.stalkMap (genericPoint Y)) := inferInstance
      have _ : IsIso (𝒴.presheaf.stalkSpecializes
          (specializes_of_eq jY.genericPoint_eq_of_isDominant)) :=
        ⟨𝒴.presheaf.stalkSpecializes (specializes_of_eq jY.genericPoint_eq_of_isDominant.symm),
          by simp, by simp⟩
      have hdef : 𝒴.presheaf.stalkSpecializes
            (specializes_of_eq jY.genericPoint_eq_of_isDominant) ≫
            jY.stalkMap (genericPoint Y) = jY.functionFieldMap := by
        rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
          Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
      have _ : IsIso jY.functionFieldMap := by rw [← hdef]; infer_instance
      exact (RingEquiv.ofBijective jY.functionFieldMap.hom
        ((ConcreteCategory.isIso_iff_bijective jY.functionFieldMap).mp inferInstance)).injective
    exact hinj2.comp hinj1
  have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
  have hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
  let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
  have hq_gen : q_ξ.point = genericPoint Y :=
    (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1
  let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
    (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
  have hib0 : iB b_el ≠ 0 := fun h ↦ hb0 (hiB_inj (h.trans (map_zero iB).symm))
  have hresb0 : toRes (iB b_el) ≠ 0 := by
    intro h
    exact hib0 ((injective_iff_map_eq_zero toRes).mp toRes.injective _ h)
  have hsb_pos : 0 < q_ξ.seminorm (toRes (iB b_el)) := q_ξ.seminorm_pos_iff.mpr hresb0
  let z : Y.functionField := iB a_el / iB b_el
  have hz_le : q_ξ.seminorm (toRes z) ≤ 1 := by
    change q_ξ.seminorm (toRes (iB a_el / iB b_el)) ≤ 1
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ hle hsb_pos.le
  have hint :
      let _ := iB.toAlgebra
      _root_.IsIntegral B z :=
    (integralClosure_stalk_eq_valuationSubring h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over
      hj₁₀ hInj φ ψ hψ_over hjψ ξ hξ₀ z).mpr hz_le
  let _ := iB.toAlgebra
  obtain ⟨P, hP_monic, hPz⟩ := hint
  have hr_pos : 1 ≤ P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hdeg0
    rw [hP1, Polynomial.eval₂_one] at hPz
    exact one_ne_zero hPz
  let r := P.natDegree
  refine ⟨r, hr_pos, fun m ↦ - P.coeff (r - 1 - m.val), ?_⟩
  have hsum_z : z ^ r + ∑ j ∈ Finset.range r, iB (P.coeff j) * z ^ j = 0 := by
    have h1 := hPz
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
      map_one, one_mul, add_comm] at h1
    exact h1
  have hmul : (a_el ^ r + ∑ j ∈ Finset.range r, P.coeff j * a_el ^ j * b_el ^ (r - j)) = 0 := by
    apply hiB_inj
    rw [map_zero]
    have heq :
        iB (a_el ^ r + ∑ j ∈ Finset.range r, P.coeff j * a_el ^ j * b_el ^ (r - j)) =
          (iB b_el) ^ r * (z ^ r + ∑ j ∈ Finset.range r, iB (P.coeff j) * z ^ j) := by
      simp only [map_add, map_sum, map_mul, map_pow, z, div_pow]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · field_simp [hib0]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ r := (Finset.mem_range.mp hj).le
        have hsub : r - j + j = r := Nat.sub_add_cancel hj_le
        have hterm : (iB b_el) ^ r * (iB (P.coeff j) * (iB a_el ^ j / iB b_el ^ j)) =
            iB (P.coeff j) * iB a_el ^ j * (iB b_el) ^ (r - j) := by
          calc (iB b_el) ^ r * (iB (P.coeff j) * (iB a_el ^ j / iB b_el ^ j))
              = iB (P.coeff j) * iB a_el ^ j * ((iB b_el) ^ r / (iB b_el) ^ j) := by ring
            _ = iB (P.coeff j) * iB a_el ^ j * (iB b_el) ^ (r - j) := by
                congr 1
                exact (div_eq_iff (pow_ne_zero j hib0)).mpr (by rw [← pow_add, hsub])
        exact hterm.symm
    rw [heq, hsum_z, mul_zero]
  have hsub : a_el ^ r = ∑ j ∈ Finset.range r, (- P.coeff j) * a_el ^ j * b_el ^ (r - j) := by
    have hneg := add_eq_zero_iff_eq_neg.mp hmul
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub, ← Fin.sum_univ_eq_sum_range (fun j ↦ (- P.coeff j) * a_el ^ j * b_el ^ (r - j))]
  refine Equiv.sum_comp (Equiv.ofBijective
      (fun m : Fin r ↦ (⟨r - 1 - m.val, by omega⟩ : Fin r))
      ⟨fun a b h ↦ Fin.ext (by
        have hval := congrArg Fin.val h
        dsimp at hval
        omega), fun j ↦ ⟨⟨r - 1 - j.val, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩)
    (fun j : Fin r ↦ (- P.coeff j.val) * a_el ^ j.val * b_el ^ (r - j.val)) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : r - (r - 1 - m.val) = m.val + 1 := by omega
  change -P.coeff (r - 1 - m.val) * a_el ^ (r - 1 - m.val) * b_el ^ (r - (r - 1 - m.val)) = _
  rw [hm]

end IntegralClosurePoly

end AlgebraicGeometry.CokernelCaseA
