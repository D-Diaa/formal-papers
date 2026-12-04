module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValComponentDiff

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.AmplePositivity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperMultilinear
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Length
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Exact Component Evaluation of `valSnapperSheaf` on Top Special-Fiber Points

Proves `valSnapperSheaf_component_lower_bound` and `valSnapperSheaf_component_eval`: exact formula
`valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ ℒs =`
`(-Real.log ‖π‖) * mult(ξ) * specialFiberPtSnapper`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentBound
open AlgebraicGeometry.ValComponentLift AlgebraicGeometry.ValComponentDiff
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.ValComponentExact

section ComponentLowerBound

private lemma bijective_stalkMapLinear_dualEvaluationHom {Y : Scheme.{u}} (M : InvertibleSheaf Y)
    (s : Γ(M.obj, ⊤)) {x : Y} (hx : x ∈ M.obj.nonvanishingLocus s) :
    Function.Bijective (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s)) := by
  obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let c : Γ(Y, U) := Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE hUV)
    (M.obj.presheaf.map U.leTop.op s)
  have hx_basic : x ∈ Y.basicOpen c := by
    have hmap := Scheme.Modules.nonvanishingLocus_map (M := M.obj) U.leTop s
    have hbasic := Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (homOfLE hUV)
      (M.obj.presheaf.map U.leTop.op s)
    have heq : U ⊓ M.obj.nonvanishingLocus s = Y.basicOpen c := hmap.symm.trans hbasic
    exact (SetLike.ext_iff.mp heq x).mp ⟨hxU, hx⟩
  have hunit_c : IsUnit (Y.presheaf.germ U x hxU c) :=
    (Scheme.mem_basicOpen Y c x hxU).mp hx_basic
  have hc_mem : c ∈ (InvertibleSheaf.dualEvaluationHom M s).imageIdeal U := by
    rw [InvertibleSheaf.imageIdeal_dualEvaluationHom_eq_span M tr (homOfLE hUV) s]
    exact Ideal.subset_span (Set.mem_singleton c)
  rw [Scheme.Modules.Hom.mem_imageIdeal] at hc_mem
  obtain ⟨α, hα⟩ := hc_mem
  obtain ⟨eD⟩ := stalk_invertible_coord_equiv (InvertibleSheaf.dual M) x
  obtain ⟨e1⟩ := stalk_invertible_coord_equiv ⟨𝟙_ Y.Modules, inferInstance⟩ x
  have h1_nv : x ∈ (⟨𝟙_ Y.Modules, inferInstance⟩ :
      InvertibleSheaf Y).obj.nonvanishingLocus (1 : Γ(Y, ⊤)) := by
    change x ∈ Scheme.Modules.nonvanishingLocus
      (SheafOfModules.unit Y.ringCatSheaf) (1 : Γ(Y, ⊤))
    rw [Scheme.Modules.nonvanishingLocus_unit]
    exact (Scheme.mem_basicOpen Y 1 x trivial).mpr (by rw [map_one]; exact isUnit_one)
  have hu1 := isUnit_stalk_coord_of_mem_nonvanishingLocus
    ⟨𝟙_ Y.Modules, inferInstance⟩ x e1 trivial (1 : Γ(Y, ⊤)) h1_nv
  let f : Y.presheaf.stalk x →ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x :=
    e1.toLinearMap.comp
      ((stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s)).comp eD.symm.toLinearMap)
  have hc_unit : IsUnit (f (eD ((InvertibleSheaf.dual M).obj.presheaf.germ U x hxU α))) := by
    dsimp only [f]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      stalkMapLinear_germ, hα]
    have hc_eq : (c : Γ(𝟙_ Y.Modules, U)) =
        c • ((𝟙_ Y.Modules).presheaf.map U.leTop.op
          (show Γ(𝟙_ Y.Modules, ⊤) from (1 : Γ(Y, ⊤)))) := by
      change (c : Γ(Y, U)) = c * Y.presheaf.map U.leTop.op (1 : Γ(Y, ⊤))
      rw [map_one, mul_one]
    have he1_c : e1 ((𝟙_ Y.Modules).presheaf.germ U x hxU c) =
        Y.presheaf.germ U x hxU c *
          e1 ((𝟙_ Y.Modules).presheaf.germ ⊤ x trivial (1 : Γ(Y, ⊤))) := by
      conv_lhs => rw [hc_eq]
      rw [(𝟙_ Y.Modules).germ_smul x U hxU c
        ((𝟙_ Y.Modules).presheaf.map U.leTop.op
          (show Γ(𝟙_ Y.Modules, ⊤) from (1 : Γ(Y, ⊤)))),
        TopCat.Presheaf.germ_res_apply (𝟙_ Y.Modules).presheaf U.leTop x hxU
          (show Γ(𝟙_ Y.Modules, ⊤) from (1 : Γ(Y, ⊤))),
        e1.map_smul, smul_eq_mul]
    rw [he1_c]
    exact hunit_c.mul hu1
  have hf1_unit : IsUnit (f 1) := by
    have hsm : f (eD ((InvertibleSheaf.dual M).obj.presheaf.germ U x hxU α) •
          (1 : Y.presheaf.stalk x)) =
        eD ((InvertibleSheaf.dual M).obj.presheaf.germ U x hxU α) • f 1 := f.map_smul _ _
    rw [smul_eq_mul, mul_one, smul_eq_mul] at hsm
    rw [hsm] at hc_unit
    exact isUnit_of_mul_isUnit_right hc_unit
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro y hy
      have hsm : f (y • (1 : Y.presheaf.stalk x)) = y • f 1 := f.map_smul _ _
      rw [smul_eq_mul, mul_one, hy, smul_eq_mul] at hsm
      exact hf1_unit.mul_left_eq_zero.mp hsm.symm
    · intro y
      obtain ⟨u, hu⟩ := hf1_unit
      refine ⟨(↑u⁻¹ : Y.presheaf.stalk x) * y, ?_⟩
      have hsm : f (((↑u⁻¹ : Y.presheaf.stalk x) * y) • (1 : Y.presheaf.stalk x)) =
          ((↑u⁻¹ : Y.presheaf.stalk x) * y) • f 1 := f.map_smul _ _
      rw [smul_eq_mul, mul_one, smul_eq_mul, ← hu, mul_right_comm, Units.inv_mul,
        one_mul] at hsm
      exact hsm
  have hcomp : e1.toLinearMap.comp (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s)) =
      f.comp eD.toLinearMap := by
    ext w
    exact congrArg (fun z ↦ e1 (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s) z))
      (eD.symm_apply_apply w).symm
  have hcb : Function.Bijective
      (e1.toLinearMap.comp (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s))) := by
    rw [hcomp]
    exact hf_bij.comp eD.bijective
  exact (Function.Bijective.of_comp_iff' e1.bijective _).mp hcb

private lemma bijective_stalkMapLinear_of_iso {Y : Scheme.{u}} (ξ : Y) {A B : Y.Modules}
    (e : A ≅ B) : Function.Bijective (stalkMapLinear ξ e.hom) := by
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨stalkMapLinear ξ e.inv y, ?_⟩⟩
  · have h := congrArg (stalkMapLinear ξ e.inv) hab
    simpa only [← LinearMap.comp_apply, stalkMapLinear_comp, e.hom_inv_id,
      stalkMapLinear_id, LinearMap.id_apply] using h
  · rw [← LinearMap.comp_apply, stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id]
    rfl

private noncomputable def tensorStalkEquivExact {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := LinearEquiv.ofLinearMap (stalkMapLinear x iso.hom) (stalkMapLinear x iso.inv)
    (by erw [ValLocalizationEval.stalkMapLinear_comp, iso.inv_hom_id,
      ValLocalizationEval.stalkMapLinear_id])
    (by erw [ValLocalizationEval.stalkMapLinear_comp, iso.hom_inv_id,
      ValLocalizationEval.stalkMapLinear_id])
  let e₂ := SheafOfModules.tensorStalkEquiv Y.sheaf M N x
  { toFun := fun z ↦ e₂ (e₁ z)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    map_add' := fun a b ↦
      (congrArg e₂ (e₁.map_add a b)).trans (e₂.map_add (e₁ a) (e₁ b))
    map_smul' := fun r a ↦ (congrArg e₂ (e₁.map_smul r a)).trans (e₂.map_smul r (e₁ a))
    left_inv := fun z ↦
      (congrArg e₁.symm (e₂.symm_apply_apply (e₁ z))).trans (e₁.symm_apply_apply z)
    right_inv := fun z ↦
      (congrArg e₂ (e₁.apply_symm_apply (e₂.symm z))).trans (e₂.apply_symm_apply z) }

private lemma tensorStalkEquivExact_naturality_aux {Y : Scheme.{u}}
    {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (m : (M ⊗ N).presheaf.stalk x) :
    (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
          (M'.tensorUnderlyingIso N' ≪≫
            (SheafOfModules.tensorProductIso Y.sheaf M' N').symm).hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m)) =
      TensorProduct.map
        (show M.presheaf.stalk x →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val)
        (show N.presheaf.stalk x →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val)
        ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
            (M.tensorUnderlyingIso N ≪≫
              (SheafOfModules.tensorProductIso Y.sheaf M N).symm).hom.val
            m)) := by
  obtain ⟨U, hxU, s, rfl⟩ := (M ⊗ N).presheaf.exists_germ_eq m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  let φ : SheafOfModules.tensorProduct Y.sheaf M N ⟶
      SheafOfModules.tensorProduct Y.sheaf M' N' :=
    (SheafOfModules.tensorProductIso Y.sheaf M N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
        (f.val ⊗ₘ g.val) ≫
      (SheafOfModules.tensorProductIso Y.sheaf M' N').inv
  have hnat_u : (f ⊗ₘ g) ≫ (M'.tensorUnderlyingIso N').hom =
      (M.tensorUnderlyingIso N).hom ≫
        (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
          (f.val ⊗ₘ g.val) :=
    SheafOfModules.tensorUnderlyingIso_naturality (R := Y.sheaf) f g
  have hcomp : (f ⊗ₘ g) ≫ iso'.hom = iso.hom ≫ φ := by
    change (f ⊗ₘ g) ≫ (M'.tensorUnderlyingIso N').hom ≫
        (SheafOfModules.tensorProductIso Y.sheaf M' N').inv =
      ((M.tensorUnderlyingIso N).hom ≫
        (SheafOfModules.tensorProductIso Y.sheaf M N).inv) ≫ φ
    erw [← Category.assoc, hnat_u]
    dsimp only [φ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [Category.assoc]
  have hsec : iso'.hom.val.app (op U) ((f ⊗ₘ g).val.app (op U) s) =
      φ.val.app (op U) (iso.hom.val.app (op U) s) :=
    congrArg (fun k ↦ k.val.app (op U) s) hcomp
  have hg1 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x (f ⊗ₘ g).val U hxU s
  have hg2 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso'.hom.val U hxU
    ((f ⊗ₘ g).val.app (op U) s)
  have hg3 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso.hom.val U hxU s
  have hg4 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x φ.val U hxU
    (iso.hom.val.app (op U) s)
  let TP : Y.Modules := SheafOfModules.tensorProduct Y.sheaf M' N'
  have h1 :
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val
            ((M ⊗ N).presheaf.germ U x hxU s)) =
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
            ((M ⊗ N).presheaf.germ U x hxU s)) := by
    refine (congrArg
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val) hg1).trans ?_
    refine hg2.trans ?_
    refine (congrArg (TP.presheaf.germ U x hxU) hsec).trans ?_
    refine hg4.symm.trans ?_
    exact congrArg (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val) hg3.symm
  refine (congrArg (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x) h1).trans ?_
  exact LinearMap.congr_fun (SheafOfModules.tensorStalkEquiv_naturality Y.sheaf M N x f g)
    (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
      ((M ⊗ N).presheaf.germ U x hxU s))

private lemma tensorStalkEquivExact_naturality {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y) :
    (tensorStalkEquivExact M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) =
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkEquivExact M N x).toLinearMap := by
  ext m
  have hconv : ∀ {P Q : Y.Modules} (φ : P ⟶ Q) (z : P.presheaf.stalk x),
      stalkMapLinear x φ z = PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val z :=
    fun {P _} φ z ↦ by
      obtain ⟨U, hxU, s, rfl⟩ := P.presheaf.exists_germ_eq z
      rw [stalkMapLinear_germ]
      erw [PresheafOfModules.stalkMapCommRing_germ]
      rfl
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  change (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
      (stalkMapLinear x iso'.hom (stalkMapLinear x (f ⊗ₘ g) m)) =
    TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
      ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x) (stalkMapLinear x iso.hom m))
  have hnat := tensorStalkEquivExact_naturality_aux f g x m
  have hf :
      (show M.presheaf.stalk x →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val) =
      stalkMapLinear x f := by
    ext z; exact (hconv f z).symm
  have hg :
      (show N.presheaf.stalk x →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val) =
      stalkMapLinear x g := by
    ext z; exact (hconv g z).symm
  erw [hconv (f ⊗ₘ g) m, hconv iso'.hom _, hconv iso.hom m]
  exact hnat.trans (by rw [hf, hg]; rfl)

private lemma injective_stalkMapLinear_tensor_left_of_bijective {Y : Scheme.{u}}
    {A B N : Y.Modules} (x : Y) (f : A ⟶ B) (hf : Function.Bijective (stalkMapLinear x f)) :
    Function.Injective (stalkMapLinear x (f ⊗ₘ 𝟙 N)) := by
  have hnat_stalk := tensorStalkEquivExact_naturality f (𝟙 N) x
  let ef := LinearEquiv.ofBijective (stalkMapLinear x f) hf
  let eg : N.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x :=
    { toLinearMap := stalkMapLinear x (𝟙 N)
      invFun := id
      left_inv := fun z ↦ by rw [stalkMapLinear_id]; rfl
      right_inv := fun z ↦ by rw [stalkMapLinear_id]; rfl }
  have hmap_bij : Function.Bijective
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x (𝟙 N))) :=
    (TensorProduct.congr ef eg).bijective
  have hcomp_bij : Function.Bijective
      ((tensorStalkEquivExact B N x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ 𝟙 N))) := by
    rw [hnat_stalk]
    exact hmap_bij.comp (tensorStalkEquivExact A N x).bijective
  exact ((Function.Bijective.of_comp_iff' (tensorStalkEquivExact B N x).bijective _).mp
    hcomp_bij).injective

private lemma exists_nonvanishing_hom_npow {𝒳 : Scheme.{u}} [CompactSpace 𝒳]
    [QuasiSeparatedSpace 𝒳] (M H : InvertibleSheaf 𝒳) (hH : H.IsAmple) (ξ : 𝒳) :
    ∃ (D_M : ℕ) (ψ_M : M.obj ⟶ (H.npow D_M).obj),
      Function.Bijective (stalkMapLinear ξ ψ_M) := by
  obtain ⟨W, tr, hξW⟩ := Scheme.Modules.exists_mem_trivialization M.dual.obj ξ
  let g_M : Γ(M.dual.obj, W) := Scheme.Modules.trivializationGenerator M.dual.obj tr
  obtain ⟨D₀, _, L₀, hL₀_mk, s₀_L, hξs₀, hs₀W, -⟩ :=
    (InvertibleSheaf.isAmple_iff.mp hH).exists_mem_nonvanishingLocus_le hξW
  let V₀ : 𝒳.Opens := L₀.obj.nonvanishingLocus s₀_L
  let g_M' : Γ(M.dual.obj, V₀) := M.dual.obj.presheaf.map (homOfLE hs₀W).op g_M
  obtain ⟨p_M, _, u_M, _, hnv_M⟩ :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq L₀ M.dual s₀_L g_M'
  let L_M : InvertibleSheaf 𝒳 := InvertibleSheaf.tensorPowLeft L₀ M.dual p_M
  have hξ_uM : ξ ∈ L_M.obj.nonvanishingLocus u_M := by
    rw [hnv_M, Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨hξs₀, hξW⟩
  let D_M : ℕ := D₀ * p_M
  have hmk : LineBundleClass.mk M =
      LineBundleClass.mk (L_M.dual.tensorProduct (H.npow D_M)) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk]
    dsimp only [L_M, D_M]
    rw [InvertibleSheaf.mk_tensorPowLeft, hL₀_mk, InvertibleSheaf.mk_npow,
      ← pow_mul, mul_inv_rev, ← LineBundleClass.inv_mk (L := M), inv_inv,
      mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨eM_L⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let ψ_M : M.obj ⟶ (H.npow D_M).obj :=
    eM_L.hom ≫ (InvertibleSheaf.tensorProductObjIso L_M.dual (H.npow D_M)).hom ≫
      (InvertibleSheaf.dualEvaluationHom L_M u_M ⊗ₘ 𝟙 (H.npow D_M).obj) ≫
      (λ_ (H.npow D_M).obj).hom
  refine ⟨D_M, ψ_M, ?_⟩
  have h1 : Function.Bijective (stalkMapLinear ξ eM_L.hom) :=
    bijective_stalkMapLinear_of_iso ξ eM_L
  have h2 : Function.Bijective (stalkMapLinear ξ
      (InvertibleSheaf.tensorProductObjIso L_M.dual (H.npow D_M)).hom) :=
    bijective_stalkMapLinear_of_iso ξ (InvertibleSheaf.tensorProductObjIso L_M.dual (H.npow D_M))
  have h3_inj : Function.Injective
      (stalkMapLinear ξ
        (InvertibleSheaf.dualEvaluationHom L_M u_M ⊗ₘ 𝟙 (H.npow D_M).obj)) :=
    injective_stalkMapLinear_tensor_left_of_bijective ξ _
      (bijective_stalkMapLinear_dualEvaluationHom L_M u_M hξ_uM)
  have h3_surj : Function.Surjective
      (stalkMapLinear ξ
        (InvertibleSheaf.dualEvaluationHom L_M u_M ⊗ₘ 𝟙 (H.npow D_M).obj)) :=
    stalkMapLinear_tensor_surjective _ _ ξ
      (bijective_stalkMapLinear_dualEvaluationHom L_M u_M hξ_uM).2
      (fun w ↦ ⟨w, by rw [stalkMapLinear_id]; rfl⟩)
  have h3 : Function.Bijective
      (stalkMapLinear ξ
        (InvertibleSheaf.dualEvaluationHom L_M u_M ⊗ₘ 𝟙 (H.npow D_M).obj)) :=
    ⟨h3_inj, h3_surj⟩
  have h4 : Function.Bijective (stalkMapLinear ξ (λ_ (H.npow D_M).obj).hom) :=
    bijective_stalkMapLinear_of_iso ξ (λ_ (H.npow D_M).obj)
  dsimp only [ψ_M]
  rw [← stalkMapLinear_comp, ← stalkMapLinear_comp, ← stalkMapLinear_comp]
  exact h4.comp (h3.comp (h2.comp h1))

private lemma sections_smul_pi_eq_zero {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {M : InvertibleSheaf 𝒳} {F : Γ(M.obj, ⊤)}
    (π : R) (H : InvertibleSheaf 𝒳) (K_pow : ℕ) :
    let fπ := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 π)
    let 𝒬 := cokernel fπ
    let 𝒬_ξ := Abelian.image (multSectionMor M F 𝒬)
    ∀ q₀ : Γ((H.npow K_pow).obj ⊗ 𝒬_ξ, ⊤), π • q₀ = 0 := by
  intro fπ 𝒬 𝒬_ξ q₀
  let π_glob : Γ(𝒳, ⊤) := Scheme.Modules.baseRingToGlobalSections R 𝒳 π
  have h𝒬0 : 𝒬.globalSectionsSmul π_glob = 0 := by
    rw [← cancel_epi (cokernel.π fπ), ← Scheme.Modules.globalSectionsSmul_naturality,
      cokernel.condition, Limits.comp_zero]
  have h𝒬ξ0 : 𝒬_ξ.globalSectionsSmul π_glob = 0 := by
    rw [← cancel_mono (Abelian.image.ι (multSectionMor M F 𝒬)),
      Scheme.Modules.globalSectionsSmul_naturality, h𝒬0, Limits.comp_zero, Limits.zero_comp]
  have hN0 : ((H.npow K_pow).obj ⊗ 𝒬_ξ).globalSectionsSmul π_glob = 0 := by
    rw [globalSectionsSmul_tensor_eq_whiskerLeft]
    change (tensorLeft (H.npow K_pow).obj).map (𝒬_ξ.globalSectionsSmul π_glob) = 0
    rw [h𝒬ξ0, Functor.map_zero]
  have hsm : π • q₀ =
      (((H.npow K_pow).obj ⊗ 𝒬_ξ).globalSectionsSmul π_glob).app ⊤ q₀ := by
    simp only [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply]
    have htop : (Opens.leTop (⊤ : 𝒳.Opens)).op = 𝟙 (Opposite.op (⊤ : 𝒳.Opens)) := rfl
    rw [htop, 𝒳.presheaf.map_id, ConcreteCategory.id_apply]; rfl
  rw [hsm, hN0]; rfl

private lemma tensorStalkEquivExact_whiskerLeft {Y : Scheme.{u}} (A : Y.Modules) {B C : Y.Modules}
    (x : Y) (g : B ⟶ C) (m : (A ⊗ B).presheaf.stalk x) :
    tensorStalkEquivExact A C x (stalkMapLinear x (A ◁ g) m) =
      TensorProduct.map LinearMap.id (stalkMapLinear x g) (tensorStalkEquivExact A B x m) := by
  have hnat := LinearMap.congr_fun (tensorStalkEquivExact_naturality (𝟙 A) g x) m
  have hid : stalkMapLinear x (𝟙 A) = LinearMap.id := by
    ext z; rw [stalkMapLinear_id]
  rw [hid, MonoidalCategory.id_tensorHom] at hnat
  exact hnat

private lemma stalk_pullback_compat_eq {Y Z : Scheme.{u}} (φ : Y ⟶ Z) (L : InvertibleSheaf Z)
    (y : Y) {z : Z} (hz : φ y = z)
    (eZ : L.obj.presheaf.stalk z ≃ₗ[Z.presheaf.stalk z] Z.presheaf.stalk z)
    (eY : ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.stalk y ≃ₗ[Y.presheaf.stalk y]
      Y.presheaf.stalk y) :
    ∃ u : (Y.presheaf.stalk y)ˣ, ∀ (s : Γ(L.obj, ⊤)),
      eY (((InvertibleSheaf.pullback φ).obj L).obj.presheaf.germ ⊤ y trivial
          (φ.pullbackSections L.obj ⊤ s)) =
        (φ.stalkMap y ((Z.presheaf.stalkCongr (.of_eq hz.symm)).hom
          (eZ (L.obj.presheaf.germ ⊤ z trivial s)))) *
          (u : Y.presheaf.stalk y) := by
  subst hz
  obtain ⟨u, hu⟩ := stalk_pullback_compat φ L y eZ eY
  refine ⟨u, fun s ↦ ?_⟩
  have h1 := hu (U := ⊤) trivial s
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    ConcreteCategory.id_apply]
  exact h1

private lemma specialFiber_stalkMap_algebraMap {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))]
    (z : specialFiber R 𝒳) {ξ : 𝒳} (hξ : specialFiberFst R 𝒳 z = ξ) (r : R) :
    let κ := IsLocalRing.ResidueField R
    let _ : (specialFiber R 𝒳).Over (Spec (.of κ)) := ⟨specialFiberSnd R 𝒳⟩
    (specialFiberFst R 𝒳).stalkMap z
        ((𝒳.presheaf.stalkCongr (.of_eq hξ.symm)).hom
          (algebraMap R (𝒳.presheaf.stalk ξ) r)) =
      algebraMap κ ((specialFiber R 𝒳).presheaf.stalk z) (IsLocalRing.residue R r) := by
  subst hξ
  intro κ _
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    ConcreteCategory.id_apply]
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply,
    Scheme.Modules.baseRingToGlobalSections_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]
  have hsm := ConcreteCategory.congr_hom
    (Scheme.Hom.germ_stalkMap (specialFiberFst R 𝒳) ⊤ z trivial)
    ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hsm
  refine hsm.trans ?_
  have hpb_s : IsPullback (specialFiberFst R 𝒳) (specialFiberSnd R 𝒳)
      (𝒳 ↘ Spec (.of R)) iκ :=
    IsPullback.of_hasPullback _ _
  have happ : (specialFiberFst R 𝒳).app ⊤
        ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      (specialFiberSnd R 𝒳).appTop
        ((Scheme.ΓSpecIso (.of κ)).inv (IsLocalRing.residue R r)) := by
    change ((specialFiberFst R 𝒳 ≫ (𝒳 ↘ Spec (.of R))).appTop
        ((Scheme.ΓSpecIso (.of R)).inv r)) = _
    rw [hpb_s.w, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    change (specialFiberSnd R 𝒳).appTop (iκ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = _
    congr 1
    rw [← ConcreteCategory.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (IsLocalRing.residue R))]
    rfl
  change (specialFiber R 𝒳).presheaf.germ ⊤ z trivial
      ((specialFiberFst R 𝒳).app ⊤ _) = _
  rw [happ]; rfl

private lemma specialFiber_isScalarTower {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] (z : specialFiber R 𝒳) :
    let κ := IsLocalRing.ResidueField R
    let _ : (specialFiber R 𝒳).Over (Spec (.of κ)) := ⟨specialFiberSnd R 𝒳⟩
    IsScalarTower R κ ((specialFiber R 𝒳).presheaf.stalk z) := by
  intro κ _
  refine ⟨fun r c x ↦ ?_⟩
  have hrc : (r • c : κ) = algebraMap R κ r * c := Algebra.smul_def r c
  rw [hrc, Algebra.smul_def (algebraMap R κ r * c) x, map_mul, mul_assoc,
    Algebra.smul_def r (c • x), Algebra.smul_def c x]
  congr 1
  change algebraMap κ _ (IsLocalRing.residue R r) = algebraMap R _ r
  rw [← specialFiber_stalkMap_algebraMap 𝒳 z rfl r, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl, ConcreteCategory.id_apply,
    Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply,
    Scheme.Modules.baseRingToGlobalSections_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]
  have hsm := ConcreteCategory.congr_hom
    (Scheme.Hom.germ_stalkMap (specialFiberFst R 𝒳) ⊤ z trivial)
    ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hsm
  refine hsm.trans ?_
  have hpb_s : IsPullback (specialFiberFst R 𝒳) (specialFiberSnd R 𝒳) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := IsPullback.of_hasPullback _ _
  have happ : (specialFiberFst R 𝒳).app ⊤
        ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      (specialFiber R 𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
    change (specialFiberFst R 𝒳 ≫ (𝒳 ↘ Spec (.of R))).appTop
        ((Scheme.ΓSpecIso (.of R)).inv r) = _
    rw [hpb_s.w]; rfl
  change (specialFiber R 𝒳).presheaf.germ ⊤ z trivial
      ((specialFiberFst R 𝒳).app ⊤ _) = _
  rw [happ]

lemma isCoherent_image_exact {Y : Scheme.{u}} {A B : Y.Modules}
    (φ : A ⟶ B) [(cokernel (kernel.ι φ)).IsCoherent] : (Abelian.image φ).IsCoherent :=
  Scheme.Modules.IsCoherent.of_iso (asIso (Abelian.coimageImageComparison φ))

private noncomputable def stalkLinearEquivOfIso' {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (e : M ≅ N) : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x where
  toLinearMap := stalkMapLinear x e.hom
  invFun := stalkMapLinear x e.inv
  left_inv z := by
    change (stalkMapLinear x e.inv ∘ₗ stalkMapLinear x e.hom) z = z
    rw [stalkMapLinear_comp, e.hom_inv_id, stalkMapLinear_id]; rfl
  right_inv z := by
    change (stalkMapLinear x e.hom ∘ₗ stalkMapLinear x e.inv) z = z
    rw [stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id]; rfl

private lemma valLength_quotPi_le_of_inj (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (k : ℕ)
    {Q : Type*} [AddCommGroup Q] [Module (NormedField.valuationSubring K) Q]
    (hfpQ : Module.FinitePresentation (NormedField.valuationSubring K) Q)
    (htQ : ValLength.IsTorsion (NormedField.valuationSubring K) Q)
    (f : ((Fin k → NormedField.valuationSubring K) ⧸
      LinearMap.range (π • (LinearMap.id :
        (Fin k → NormedField.valuationSubring K) →ₗ[NormedField.valuationSubring K]
        (Fin k → NormedField.valuationSubring K)))) →ₗ[NormedField.valuationSubring K] Q)
    (hf : Function.Injective f) :
    (-Real.log ‖(π : K)‖) * (k : ℝ) ≤ valLength K Q hfpQ htQ := by
  let R := NormedField.valuationSubring K
  have hπ_R0 : π ≠ 0 := fun h ↦ hπ0 (congrArg Subtype.val h)
  let Ksub : Submodule R (Fin k → R) := LinearMap.range (π • LinearMap.id)
  have hfp_sub : Module.FinitePresentation R ((Fin k → R) ⧸ Ksub) := by
    refine Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective Ksub) ?_
    dsimp only [Ksub]
    rw [Submodule.ker_mkQ, ← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  have ht_sub : ValLength.IsTorsion R ((Fin k → R) ⧸ Ksub) := by
    rw [ValLength.isTorsion_iff]
    refine ⟨π, hπ_R0, fun u ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Ksub u
    change Ksub.mkQ (π • x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  have h1 : valLength K ((Fin k → R) ⧸ Ksub) hfp_sub ht_sub =
      (-Real.log ‖(π : K)‖) * (k : ℝ) :=
    valLength_quotPi K hπ_R0 k
  exact h1.symm.le.trans (valLength_le_of_inj K f hf hfp_sub hfpQ ht_sub htQ)

private lemma trdeg_closedSubschemePt_specialFiber (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ξ : topSpecialFiberPoints K X 𝒳 h𝒳}
    (V : Scheme.{u})
    [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral V]
    [LocallyOfFiniteType
      (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    (ιV : V ⟶ 𝒳) [IsClosedImmersion ιV]
    (hfacV : ιV ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))
    (hgenV : ιV (genericPoint V) = ξ.1) :
    let R := NormedField.valuationSubring K
    let κ := IsLocalRing.ResidueField R
    let _ := (specialFiberResidueFieldHom K 𝒳
      (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2)).toAlgebra
    (V.varietyDim κ : Cardinal) = Algebra.trdeg κ (𝒳.residueField ξ.1) := by
  intro R κ _
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  rw [Scheme.cast_varietyDim_eq_trdeg_functionField κ]
  have _ : IsIso (ιV.residueFieldMap (genericPoint V)) := inferInstance
  have _ : IsIso (V.residue (genericPoint V)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩
  let eRes : V.functionField ≅ V.residueField (genericPoint V) :=
    asIso (V.residue (genericPoint V))
  let eIso : 𝒳.residueField ξ.1 ≅ V.functionField :=
    𝒳.residueFieldCongr hgenV.symm ≪≫
      asIso (ιV.residueFieldMap (genericPoint V)) ≪≫ eRes.symm
  let eAlg : 𝒳.residueField ξ.1 ≃ₐ[κ] V.functionField :=
    AlgEquiv.ofRingEquiv (f := eIso.commRingCatIsoToRingEquiv) fun a ↦ by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      apply (ConcreteCategory.bijective_of_isIso eRes.hom).injective
      change (eIso.hom ≫ eRes.hom) (specialFiberResidueFieldHom K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2) (IsLocalRing.residue R c)) =
        eRes.hom (algebraMap κ V.functionField (IsLocalRing.residue R c))
      rw [specialFiberResidueFieldHom_residue]
      have hstep1 : (eIso.hom ≫ eRes.hom) (algebraMap R (𝒳.residueField ξ.1) c) =
          ιV.residueFieldMap (genericPoint V)
            ((𝒳.residueFieldCongr hgenV.symm).hom
              (algebraMap R (𝒳.residueField ξ.1) c)) := by
        simp [eIso]
      rw [hstep1]
      have hstep2 : eRes.hom (algebraMap κ V.functionField (IsLocalRing.residue R c)) =
          algebraMap κ (V.residueField (genericPoint V)) (IsLocalRing.residue R c) := by
        change (V.residue (genericPoint V))
          (algebraMap κ V.functionField (IsLocalRing.residue R c)) = _
        rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_apply,
          Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
          RingHom.comp_apply, Scheme.residue_baseRingToStalk]; rfl
      rw [hstep2]
      have hcongr_R :
          (𝒳.residueFieldCongr hgenV.symm).hom (algebraMap R (𝒳.residueField ξ.1) c) =
          algebraMap R (𝒳.residueField (ιV (genericPoint V))) c := by
        have hgen : ∀ {x y : 𝒳} (h : x = y),
            (𝒳.residueFieldCongr h).hom (algebraMap R (𝒳.residueField x) c) =
              algebraMap R (𝒳.residueField y) c := by rintro x _ rfl; simp
        exact hgen hgenV.symm
      rw [hcongr_R]
      have hnat_ι : ιV.residueFieldMap (genericPoint V)
          (algebraMap R (𝒳.residueField (ιV (genericPoint V))) c) =
          V.Γevaluation (genericPoint V)
            ((ιV ≫ p𝒳).appTop ((Scheme.ΓSpecIso (.of R)).inv c)) := by
        rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
          Scheme.residue_baseRingToStalk, Scheme.Modules.baseRingToGlobalSections_apply,
          ← ConcreteCategory.comp_apply, Scheme.Γevaluation_naturality,
          Scheme.Hom.comp_appTop]; rfl
      rw [hnat_ι, Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
        RingHom.comp_apply, Scheme.residue_baseRingToStalk,
        Scheme.Modules.baseRingToGlobalSections_apply]
      change V.Γevaluation (genericPoint V)
          (((Scheme.ΓSpecIso (.of R)).inv ≫ (ιV ≫ p𝒳).appTop) c) =
        V.Γevaluation (genericPoint V)
          (((Scheme.ΓSpecIso (.of κ)).inv ≫ (V ↘ Spec (.of κ)).appTop)
            (IsLocalRing.residue R c))
      congr 1
      rw [hfacV, Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (IsLocalRing.residue R))]
      rfl
  exact eAlg.trdeg_eq.symm

/-- Componentwise lower bound on very-ample diagonals:
`(-Real.log ‖π‖) * mult(ξ) * specialFiberPtSnapper K 𝒳 hξ d (fun _ ↦ H) ≤`
`valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ (fun _ ↦ H)`. -/
theorem valSnapperSheaf_component_lower_bound (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    {M : InvertibleSheaf 𝒳} {F : Γ(M.obj, ⊤)}
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳)
    (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    (H : InvertibleSheaf 𝒳) (hH : H.IsVeryAmple (NormedField.valuationSubring K)) :
    let R := NormedField.valuationSubring K
    let fπ := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 π)
    let 𝒬 := cokernel fπ
    let 𝒬_ξ := Abelian.image (multSectionMor M F 𝒬)
    let _ : Flat (𝒳 ↘ Spec (.of R)) := h𝒳.flat_model
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (InvertibleSheaf.trivial 𝒳).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.trivial 𝒳).obj)
    let _ : M.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
    let _ : (InvertibleSheaf.dual M).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.dual M).obj)
    let _ : 𝒬.IsCoherent := inferInstance
    let _ : ((InvertibleSheaf.dual M).obj ⊗ 𝒬).IsCoherent := inferInstance
    let _ : 𝒬_ξ.IsCoherent := isCoherent_image_exact (multSectionMor M F 𝒬)
    let ht𝒬 : IsBaseTorsion R 𝒳 𝒬 := ⟨π, fun h ↦ hπ0 (congrArg Subtype.val h), by
      rw [← cancel_epi (cokernel.π fπ), ← Scheme.Modules.globalSectionsSmul_naturality,
        cokernel.condition, Limits.comp_zero]⟩
    let ht_ξ : IsBaseTorsion R 𝒳 𝒬_ξ :=
      isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    (-Real.log ‖(π : K)‖) * (((𝒳 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2) (X.varietyDim K)
          (fun _ ↦ H) : ℝ) ≤
      valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬_ξ ht_ξ (fun _ ↦ H) := by
  classical
  intro R fπ 𝒬 𝒬_ξ _ _ _ _ _ _ _ _ ht𝒬 ht_ξ _
  let κ := IsLocalRing.ResidueField R
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let d : ℕ := X.varietyDim K
  have hπ_R0 : π ≠ 0 := fun h ↦ hπ0 (congrArg Subtype.val h)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace p𝒳
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated (terminal.from 𝒳)
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  have hdim_sf : topologicalKrullDim (specialFiber R 𝒳) ≤ (d : WithBot ℕ∞) :=
    topologicalKrullDim_specialFiber_le K h𝒳 (specialFiberFst R 𝒳)
      (IsPullback.of_hasPullback p𝒳 _)
  have hdim_sf_lt : topologicalKrullDim (specialFiber R 𝒳) < ((d + 1 : ℕ) : WithBot ℕ∞) :=
    lt_of_le_of_lt hdim_sf (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self d)))
  let mult_ξ : ℕ := p𝒳.fiberMultiplicity ξ.1
  rcases Nat.eq_zero_or_pos mult_ξ with hmult0 | hmult_pos
  · change (-Real.log ‖(π : K)‖) * (mult_ξ : ℝ) * _ ≤ _
    rw [hmult0, Nat.cast_zero, mul_zero, zero_mul]
    exact valSnapperSheaf_nonneg_of_isVeryAmple K 𝒳 d hdim_sf_lt 𝒬_ξ ht_ξ H hH
  · obtain ⟨z, hz_fst, hz_max⟩ :=
      exists_specialFiber_lift_of_mem_topSpecialFiberPoints h𝒳 ξ.2
    let 𝒳s := specialFiber R 𝒳
    let fst : 𝒳s ⟶ 𝒳 := specialFiberFst R 𝒳
    let snd : 𝒳s ⟶ Spec (.of κ) := specialFiberSnd R 𝒳
    let _ : 𝒳s.Over (Spec (.of κ)) := ⟨snd⟩
    let A_s := 𝒳s.presheaf.stalk z
    have hmax_z : Maximal (fun w : 𝒳 ↦ p𝒳 w = IsLocalRing.closedPoint R) (fst z) :=
      hz_fst.symm ▸ maximal_of_mem_topSpecialFiberPoints h𝒳 ξ.2
    have hlen_toNat : (Module.length A_s A_s).toNat = mult_ξ :=
      (length_stalk_specialFiber_eq_fiberMultiplicity 𝒳 hmax_z).trans
        (congrArg p𝒳.fiberMultiplicity hz_fst)
    have hlen_ne_top : Module.length A_s A_s ≠ ⊤ := fun htop ↦ by
      rw [htop, ENat.toNat_top] at hlen_toNat
      exact hmult_pos.ne' hlen_toNat.symm
    have hfl : IsFiniteLength A_s A_s := Module.length_ne_top_iff.mp hlen_ne_top
    obtain ⟨s, hs_bot, hs_top⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
    have hs_len : s.length = mult_ξ := by
      rw [← hlen_toNat, ← Module.length_compositionSeries s hs_bot hs_top]; simp
    have hg_ex : ∀ k : Fin s.length, ∃ g : A_s, g ∈ s k.succ ∧ g ∉ s k.castSucc :=
      fun k ↦ by
        have hlt : s k.castSucc < s k.succ := (s.step k).lt
        rw [IsConcreteLE.lt_iff_le_and_exists] at hlt
        exact hlt.2
    choose g_s hg_in hg_out using hg_ex
    obtain ⟨Dτ, τ, e_s, u_τ, hτ_lift⟩ :=
      exists_global_lifts_of_specialFiber_stalks K 𝒳 H hH z g_s
    obtain ⟨D_M, ψ_M, hψ_bij⟩ := exists_nonvanishing_hom_npow M H hH.isAmple ξ.1
    obtain ⟨η_ξ, hη_ker⟩ :=
      exists_quotient_isolation_stalk_hom K h𝒳 hπ0 hπ1 ξ.2 hξ_nv
    let η_H : 𝟙_ 𝒳.Modules ⟶ (H.npow D_M).obj ⊗ 𝒬_ξ :=
      η_ξ ≫ (ψ_M ⊗ₘ 𝟙 𝒬_ξ)
    have hηH_ker : ∀ a : (𝟙_ 𝒳.Modules).presheaf.stalk ξ.1,
        stalkMapLinear ξ.1 η_H a = 0 →
          ∃ b : (𝟙_ 𝒳.Modules).presheaf.stalk ξ.1,
            a = algebraMap R (𝒳.presheaf.stalk ξ.1) π • b := by
      intro a ha
      dsimp only [η_H] at ha
      rw [← stalkMapLinear_comp] at ha
      have hinj_ψ : Function.Injective (stalkMapLinear ξ.1 (ψ_M ⊗ₘ 𝟙 𝒬_ξ)) :=
        injective_stalkMapLinear_tensor_left_of_bijective ξ.1 ψ_M hψ_bij
      exact hη_ker a (hinj_ψ (ha.trans (map_zero _).symm))
    let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    have hpb_s : IsPullback fst snd p𝒳 iκ := IsPullback.of_hasPullback p𝒳 iκ
    have _ : IsClosedImmersion iκ :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have _ : IsClosedImmersion fst :=
      MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
    have _ : IsProper (𝒳s ↘ Spec (.of κ)) :=
      MorphismProperty.of_isPullback hpb_s ‹IsProper p𝒳›
    have _ : IsNoetherian 𝒳s :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝒳s ↘ Spec (.of κ))
    have _ : 𝒳s.IsOkaCoherent := inferInstance
    let V := closedSubschemePt 𝒳s z
    let ι : V ⟶ 𝒳s := closedSubschemePtι 𝒳s z
    let _ : V.Over (Spec (.of κ)) := ⟨ι ≫ snd⟩
    have _ : IsIntegral V := isIntegral_closedSubschemePt 𝒳s z
    have _ : IsClosedImmersion ι := isClosedImmersion_closedSubschemePtι 𝒳s z
    have _ : IsProper (V ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ ι (𝒳s ↘ Spec (.of κ)) inferInstance inferInstance
    have _ : IsNoetherian V :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of κ))
    have _ : V.IsOkaCoherent := inferInstance
    let ιV : V ⟶ 𝒳 := ι ≫ fst
    have _ : IsClosedImmersion ιV := inferInstance
    have hfacV : ιV ≫ p𝒳 = (V ↘ Spec (.of κ)) ≫ iκ := by
      dsimp only [ιV]
      rw [Category.assoc, hpb_s.w]
      rfl
    have hgenV : ιV (genericPoint V) = ξ.1 := by
      change fst (ι (genericPoint V)) = ξ.1
      rw [closedSubschemePtι_genericPoint 𝒳s z, hz_fst]
    let ℋ_s : InvertibleSheaf 𝒳s := (InvertibleSheaf.pullback fst).obj H
    let ℋ_V : InvertibleSheaf V := (InvertibleSheaf.pullback ι).obj ℋ_s
    let A_V : InvertibleSheaf V := (InvertibleSheaf.pullback ιV).obj H
    have hA_V_ample : A_V.IsAmple := InvertibleSheaf.isAmple_iff.mpr (by
      dsimp only [A_V]
      rw [← LineBundleClass.pullback_mk]
      exact (InvertibleSheaf.isAmple_iff.mp hH.isAmple).pullback_of_isClosedImmersion ιV)
    have hAV_eq : LineBundleClass.mk ℋ_V = LineBundleClass.mk A_V := by
      dsimp only [ℋ_V, ℋ_s, A_V, ιV]
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp]
    have htrV : let _ := (specialFiberResidueFieldHom K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2)).toAlgebra
        (V.varietyDim κ : Cardinal) =
          Algebra.trdeg κ (𝒳.residueField ξ.1) :=
      trdeg_closedSubschemePt_specialFiber K h𝒳 V ιV hfacV hgenV
    have hV_dim : V.varietyDim κ = d := by
      let _ := (specialFiberResidueFieldHom K 𝒳
        (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2)).toAlgebra
      exact Nat.cast_injective (htrV.trans (trdeg_of_mem_topSpecialFiberPoints h𝒳 ξ.2))
    have hdim_V : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hV_dim]
    have hsnap_V : specialFiberPtSnapper K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2) d (fun _ ↦ H) =
        snapperIntersection κ d (fun _ ↦ A_V) :=
      specialFiberPtSnapper_eq h𝒳
        (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2) ιV inferInstance hfacV hgenV le_rfl
        (fun _ ↦ H)
    let K_off : ℕ := D_M + Dτ
    have hcoh_pow : ∀ n : ℕ, ((H.npow n).obj ⊗ 𝒬_ξ).IsCoherent := fun n ↦
      isCoherent_tensor_invertible_proj (R := R) (H.npow n) 𝒬_ξ
    let f : ℕ → ℝ := fun m ↦
      let _ := hcoh_pow (m + K_off)
      valChi K 𝒳 ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ)
        (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat _ q)
        (isBaseTorsion_tensor_invertible (H.npow (m + K_off)) ht_ξ)
    let g : ℕ → ℝ := fun m ↦
      (-Real.log ‖(π : K)‖) * (mult_ξ : ℝ) *
        ((LineBundleClass.eulerCharThrough κ d (LineBundleClass.mk A_V ^ m) : ℤ) : ℝ)
    have hf_diff : ∀ m : ℕ, fwdDiff f d m =
        valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ (fun _ ↦ H) := fun m ↦ by
      have h1 := fwdDiff_valChi_eq_valSnapperSheaf K 𝒳 hdim_sf H 𝒬_ξ ht_ξ (m + K_off)
      have h2 := fwdDiff_shift (fun n ↦
        let _ := hcoh_pow n
        valChi K 𝒳 ((H.npow n).obj ⊗ 𝒬_ξ)
          (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat _ q)
          (isBaseTorsion_tensor_invertible (H.npow n) ht_ξ)) K_off d m
      exact h2.trans h1
    have hg_diff : ∀ m : ℕ, fwdDiff g d m =
        (-Real.log ‖(π : K)‖) * (mult_ξ : ℝ) *
          (snapperIntersection κ d (fun _ ↦ A_V) : ℝ) :=
      fun m ↦ by
        dsimp only [g]
        rw [fwdDiff_smul, fwdDiff_eulerCharThrough_eq_snapperIntersection κ hdim_V A_V m]
    obtain ⟨N_li, hN_li⟩ := exists_linearIndependent_sections_specialFiber K h𝒳 H hH z hz_max
    obtain ⟨N_𝒳, hN_𝒳⟩ := ValSerre.serre_vanishing_of_isVeryAmple_valuation R 𝒬_ξ H hH
    obtain ⟨N_V, hN_V⟩ := serre_vanishing_projective κ hA_V_ample (𝟙_ V.Modules)
    have h_ev : ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → g m ≤ f m := by
      refine ⟨max N_li (max N_𝒳 N_V), fun m hm ↦ ?_⟩
      have hm_li : N_li ≤ m := le_trans (le_max_left _ _) hm
      have hm_𝒳 : N_𝒳 ≤ m + K_off :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
          (Nat.le_add_right m K_off)
      have hm_V : N_V ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hvan_𝒳 : ∀ q : ℕ, 0 < q →
          Subsingleton (Scheme.Modules.Cohomology ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ) q) :=
        fun q hq ↦ by
          have e_sw : 𝒬_ξ ⊗ (H.npow (m + K_off)).obj ≅
              (H.npow (m + K_off)).obj ⊗ 𝒬_ξ := β_ _ _
          exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso e_sw q).mp
            (hN_𝒳 (m + K_off) hm_𝒳 q hq)
      have hvan_V : ∀ q : ℕ, 0 < q →
          Subsingleton (Scheme.Modules.Cohomology (A_V.npow m).obj q) := fun q hq ↦ by
        have e_id : 𝟙_ V.Modules ⊗ (A_V.npow m).obj ≅ (A_V.npow m).obj := λ_ _
        exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso e_id q).mp (hN_V m hm_V q hq)
      have _ := hcoh_pow (m + K_off)
      let e0_𝒳 := Scheme.Modules.cohomologyZeroBaseLinearEquiv R 𝒳
        ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ)
      have hcoh_m := fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat (R := R)
        ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ) q
      have ht_m := isBaseTorsion_tensor_invertible (H.npow (m + K_off)) ht_ξ
      have hfp_m : Module.FinitePresentation R Γ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ, ⊤) :=
        Module.finitePresentation_of_surjective e0_𝒳.toLinearMap e0_𝒳.surjective
          (by rw [LinearMap.ker_eq_bot.mpr e0_𝒳.injective]; exact Submodule.fg_bot)
      have ht_sec_m : ValLength.IsTorsion R Γ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ, ⊤) :=
        ValLength.isTorsion_of_linearEquiv e0_𝒳 (ValEuler.isBaseTorsion_cohomology ht_m 0)
      have hf_eq : f m = valLength K Γ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ, ⊤) hfp_m ht_sec_m :=
        valChi_eq_valLength_sections_of_higher_vanishing K 𝒳
          ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ) hcoh_m ht_m hvan_𝒳
      have hmk_AV : LineBundleClass.mk (ℋ_V.npow m) = LineBundleClass.mk (A_V.npow m) := by
        rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, hAV_eq]
      obtain ⟨e_AV⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_AV
      let e_Γ_V : Γ((ℋ_V.npow m).obj, ⊤) ≃ₗ[κ] Γ((A_V.npow m).obj, ⊤) :=
        { toFun := fun s ↦ e_AV.hom.app ⊤ s
          invFun := fun s ↦ e_AV.inv.app ⊤ s
          left_inv := fun s ↦ by
            change (e_AV.hom ≫ e_AV.inv).app ⊤ s = s; rw [e_AV.hom_inv_id]; rfl
          right_inv := fun s ↦ by
            change (e_AV.inv ≫ e_AV.hom).app ⊤ s = s; rw [e_AV.inv_hom_id]; rfl
          map_add' := fun a b ↦ map_add _ a b
          map_smul' := fun c s ↦ Scheme.Modules.Hom.app_smul e_AV.hom _ s }
      let r_m : ℕ := Module.finrank κ Γ((ℋ_V.npow m).obj, ⊤)
      have hg_eq : g m = (-Real.log ‖(π : K)‖) * ((mult_ξ * r_m : ℕ) : ℝ) := by
        dsimp only [g]
        rw [eulerCharThrough_eq_finrank_sections_of_higher_vanishing κ d A_V m hvan_V,
          ← e_Γ_V.finrank_eq]
        push_cast; ring
      obtain ⟨σ_raw, hσ_li_raw⟩ := hN_li m hm_li
      have hr_m_eq : @Module.finrank κ
          Γ((((InvertibleSheaf.pullback (closedSubschemePtι (specialFiber R 𝒳) z)).obj
            ((InvertibleSheaf.pullback (specialFiberFst R 𝒳)).obj H)).npow m).obj, ⊤)
          _ _ (Scheme.Modules.sectionsBaseModule κ _ ⊤) = r_m := by
        let M_obj := (((InvertibleSheaf.pullback (closedSubschemePtι (specialFiber R 𝒳) z)).obj
          ((InvertibleSheaf.pullback (specialFiberFst R 𝒳)).obj H)).npow m).obj
        let e_lm : @LinearMap κ κ _ _ (RingHom.id κ) Γ(M_obj, ⊤) Γ((ℋ_V.npow m).obj, ⊤)
            inferInstance inferInstance (Scheme.Modules.sectionsBaseModule κ M_obj ⊤)
            (Scheme.Modules.globalSectionsBaseModule κ V (ℋ_V.npow m).obj) :=
          @LinearMap.mk κ κ _ _ (RingHom.id κ) Γ(M_obj, ⊤) Γ((ℋ_V.npow m).obj, ⊤)
            inferInstance inferInstance (Scheme.Modules.sectionsBaseModule κ M_obj ⊤)
            (Scheme.Modules.globalSectionsBaseModule κ V (ℋ_V.npow m).obj)
            ⟨id, fun _ _ ↦ rfl⟩ fun c x ↦ by
              change ((Scheme.baseRingToStructurePresheaf κ V).app (op ⊤) c) • x =
                Scheme.Modules.baseRingToGlobalSections κ V c • x
              rw [Scheme.baseRingToStructurePresheaf_app, ConcreteCategory.comp_apply]
              have htop : (Opens.leTop (⊤ : V.Opens)).op = 𝟙 (op (⊤ : V.Opens)) := rfl
              rw [htop, V.presheaf.map_id]; rfl
        let e_sec := @LinearEquiv.mk κ κ _ _ (RingHom.id κ) (RingHom.id κ) _ _
          Γ(M_obj, ⊤) Γ((ℋ_V.npow m).obj, ⊤) inferInstance inferInstance
          (Scheme.Modules.sectionsBaseModule κ M_obj ⊤)
          (Scheme.Modules.globalSectionsBaseModule κ V (ℋ_V.npow m).obj)
          e_lm id (fun _ ↦ rfl) (fun _ ↦ rfl)
        exact @LinearEquiv.finrank_eq κ Γ(M_obj, ⊤) Γ((ℋ_V.npow m).obj, ⊤) _ _
          (Scheme.Modules.sectionsBaseModule κ M_obj ⊤) _
          (Scheme.Modules.globalSectionsBaseModule κ V (ℋ_V.npow m).obj) e_sec
      let σ : Fin r_m → Γ((H.npow m).obj, ⊤) := fun j ↦ σ_raw (Fin.cast hr_m_eq.symm j)
      have hσ_li : ∀ (e_n : ((InvertibleSheaf.pullback fst).obj
            (H.npow m)).obj.presheaf.stalk z ≃ₗ[A_s] A_s),
          LinearIndependent κ (fun idx : Fin r_m ↦
            IsLocalRing.residue A_s
              (e_n (((InvertibleSheaf.pullback fst).obj
                (H.npow m)).obj.presheaf.germ ⊤ z trivial
                (fst.pullbackSections (H.npow m).obj ⊤ (σ idx))))) :=
        fun e_n ↦ (hσ_li_raw e_n).comp _ (Fin.cast_injective _)
      have _ : IsScalarTower R κ A_s := specialFiber_isScalarTower 𝒳 z
      let hmk_mD : LineBundleClass.mk ((H.npow m).tensorProduct (H.npow Dτ)) =
          LineBundleClass.mk (H.npow (m + Dτ)) := by
        rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
          InvertibleSheaf.mk_npow, pow_add]
      obtain ⟨e_mD⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_mD
      let hmk_all : LineBundleClass.mk ((H.npow (m + Dτ)).tensorProduct (H.npow D_M)) =
          LineBundleClass.mk (H.npow (m + K_off)) := by
        rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
          InvertibleSheaf.mk_npow, ← pow_add, show m + Dτ + D_M = m + K_off by
            dsimp [K_off]; omega]
      obtain ⟨e_all⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_all
      let e_all_obj : (H.npow (m + Dτ)).obj ⊗ (H.npow D_M).obj ≅ (H.npow (m + K_off)).obj :=
        (InvertibleSheaf.tensorProductObjIso (H.npow (m + Dτ)) (H.npow D_M)).symm ≪≫ e_all
      let φ_glob : (H.npow (m + Dτ)).obj ⟶ (H.npow (m + K_off)).obj ⊗ 𝒬_ξ :=
        (ρ_ (H.npow (m + Dτ)).obj).inv ≫
          ((H.npow (m + Dτ)).obj ◁ η_H) ≫
          (α_ (H.npow (m + Dτ)).obj (H.npow D_M).obj 𝒬_ξ).inv ≫
          (e_all_obj.hom ▷ 𝒬_ξ)
      let P := Γ((H.npow (m + Dτ)).obj, ⊤)
      let Q := Γ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ, ⊤)
      let α : P →ₗ[R] Q :=
        { toFun := fun p ↦ φ_glob.app ⊤ p
          map_add' := fun a b ↦ map_add _ a b
          map_smul' := fun r p ↦ by
            change φ_glob.app ⊤ (Scheme.Modules.baseRingToGlobalSections R 𝒳 r • p) =
              Scheme.Modules.baseRingToGlobalSections R 𝒳 r • φ_glob.app ⊤ p
            exact Scheme.Modules.Hom.app_smul φ_glob _ p }
      let A_ξ := 𝒳.presheaf.stalk ξ.1
      obtain ⟨e_mD_X⟩ := stalk_invertible_coord_equiv (H.npow (m + Dτ)) ξ.1
      let ι_ξ : P →ₗ[R] A_ξ :=
        { toFun := fun p ↦ e_mD_X ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p)
          map_add' := fun a b ↦ by rw [map_add, map_add]
          map_smul' := fun r p ↦ by
            have hr_app : (𝒳.baseRingToStructurePresheaf R).app (op ⊤) r =
                Scheme.Modules.baseRingToGlobalSections R 𝒳 r := by
              rw [Scheme.baseRingToStructurePresheaf_app, ConcreteCategory.comp_apply]
              have htop : (Opens.leTop (⊤ : 𝒳.Opens)).op = 𝟙 (op (⊤ : 𝒳.Opens)) := rfl
              rw [htop, 𝒳.presheaf.map_id]; rfl
            change e_mD_X ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial
                (Scheme.Modules.baseRingToGlobalSections R 𝒳 r • p)) =
              r • e_mD_X ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p)
            rw [← hr_app, (H.npow (m + Dτ)).obj.germ_smul ξ.1 ⊤ trivial _ p, hr_app,
              e_mD_X.map_smul]
            change (𝒳.presheaf.germ ⊤ ξ.1 trivial
                (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)) • _ = _
            rw [← Scheme.baseRingToStalk_apply, ← Scheme.algebraMap_stalk_eq_baseRingToStalk,
              Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply] }
      let c_ξ : A_ξ ≅ 𝒳.presheaf.stalk (fst z) :=
        𝒳.presheaf.stalkCongr (.of_eq hz_fst.symm)
      let redRing : A_ξ →+* A_s := (c_ξ.hom ≫ fst.stalkMap z).hom
      let red : A_ξ →ₗ[R] A_s :=
        { toFun := redRing
          map_add' := redRing.map_add
          map_smul' := fun r x ↦ by
            rw [Algebra.smul_def, map_mul]
            change (fst.stalkMap z (c_ξ.hom (algebraMap R A_ξ r))) * redRing x = _
            rw [specialFiber_stalkMap_algebraMap 𝒳 z hz_fst r]
            change algebraMap κ A_s (IsLocalRing.residue R r) * redRing x = r • redRing x
            rw [← Algebra.smul_def]
            exact algebraMap_smul κ r (redRing x) }
      have hmod : ∀ p : P, α p = 0 → ∃ t : A_ξ, ι_ξ p = π • t := by
        intro p hp
        have hgerm0 : stalkMapLinear ξ.1 φ_glob
            ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p) = 0 := by
          erw [stalkMapLinear_germ]
          change ((H.npow (m + K_off)).obj ⊗ 𝒬_ξ).presheaf.germ ⊤ ξ.1 trivial (α p) = 0
          rw [hp, map_zero]
        have hinj_eall : Function.Injective (stalkMapLinear ξ.1 (e_all_obj.hom ▷ 𝒬_ξ)) :=
          (bijective_stalkMapLinear_of_iso ξ.1 (whiskerRightIso e_all_obj 𝒬_ξ)).1
        have hinj_ass : Function.Injective
            (stalkMapLinear ξ.1 (α_ (H.npow (m + Dτ)).obj (H.npow D_M).obj 𝒬_ξ).inv) :=
          (bijective_stalkMapLinear_of_iso ξ.1 (α_ _ _ _).symm).1
        have hstep1 : stalkMapLinear ξ.1
            ((ρ_ (H.npow (m + Dτ)).obj).inv ≫ ((H.npow (m + Dτ)).obj ◁ η_H))
            ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p) = 0 := by
          have h1 : stalkMapLinear ξ.1 (e_all_obj.hom ▷ 𝒬_ξ)
              (stalkMapLinear ξ.1 (α_ (H.npow (m + Dτ)).obj (H.npow D_M).obj 𝒬_ξ).inv
                (stalkMapLinear ξ.1
                  ((ρ_ (H.npow (m + Dτ)).obj).inv ≫ ((H.npow (m + Dτ)).obj ◁ η_H))
                  ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p))) = 0 := by
            rw [← LinearMap.comp_apply, stalkMapLinear_comp, ← LinearMap.comp_apply,
              stalkMapLinear_comp]
            simpa [φ_glob, Category.assoc] using hgerm0
          exact hinj_ass ((hinj_eall (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
        let w_ρ : ((H.npow (m + Dτ)).obj ⊗ 𝟙_ 𝒳.Modules).presheaf.stalk ξ.1 :=
          stalkMapLinear ξ.1 (ρ_ (H.npow (m + Dτ)).obj).inv
            ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p)
        have hten0 : tensorStalkEquivExact (H.npow (m + Dτ)).obj
            ((H.npow D_M).obj ⊗ 𝒬_ξ) ξ.1
            (stalkMapLinear ξ.1 ((H.npow (m + Dτ)).obj ◁ η_H) w_ρ) = 0 := by
          have h1 := congrArg (tensorStalkEquivExact _ _ ξ.1) hstep1
          rw [map_zero, ← stalkMapLinear_comp, LinearMap.comp_apply] at h1
          exact h1
        rw [tensorStalkEquivExact_whiskerLeft] at hten0
        let Φ_lin : (H.npow (m + Dτ)).obj.presheaf.stalk ξ.1 ≃ₗ[A_ξ]
            (𝟙_ 𝒳.Modules).presheaf.stalk ξ.1 :=
          (stalkLinearEquivOfIso' ξ.1 (ρ_ (H.npow (m + Dτ)).obj).symm).trans
            ((tensorStalkEquivExact (H.npow (m + Dτ)).obj (𝟙_ 𝒳.Modules) ξ.1).trans
              ((TensorProduct.congr e_mD_X (LinearEquiv.refl A_ξ _)).trans
                (TensorProduct.lid A_ξ _)))
        have hη_zero : stalkMapLinear ξ.1 η_H
            (Φ_lin ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p)) = 0 := by
          let L_com :
              (A_ξ ⊗[A_ξ] ((H.npow D_M).obj ⊗ 𝒬_ξ).presheaf.stalk ξ.1) →ₗ[A_ξ]
              ((H.npow D_M).obj ⊗ 𝒬_ξ).presheaf.stalk ξ.1 :=
            (TensorProduct.lid A_ξ _).toLinearMap
          have hcomm : L_com.comp ((TensorProduct.congr e_mD_X
                (LinearEquiv.refl A_ξ
                  (((H.npow D_M).obj ⊗ 𝒬_ξ).presheaf.stalk ξ.1))).toLinearMap.comp
                  (TensorProduct.map
                    (LinearMap.id : (H.npow (m + Dτ)).obj.presheaf.stalk ξ.1 →ₗ[A_ξ] _)
                    (stalkMapLinear ξ.1 η_H))) =
              (stalkMapLinear ξ.1 η_H).comp
                ((TensorProduct.lid A_ξ _).toLinearMap.comp
                  (TensorProduct.congr e_mD_X (LinearEquiv.refl A_ξ _)).toLinearMap) := by
            apply TensorProduct.ext'; intro x y
            simp only [L_com, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
              TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.refl_apply]
            erw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, LinearMap.map_smul]; rfl
          have hten1 := congrArg
            (fun z ↦ (TensorProduct.lid A_ξ _)
              (TensorProduct.congr e_mD_X (LinearEquiv.refl A_ξ _) z)) hten0
          rw [map_zero] at hten1
          have hten2 := LinearMap.congr_fun hcomm (tensorStalkEquivExact _ _ ξ.1 w_ρ)
          have hw_eq : stalkLinearEquivOfIso' ξ.1 (ρ_ (H.npow (m + Dτ)).obj).symm
              ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p) = w_ρ := rfl
          dsimp only [Φ_lin, LinearEquiv.trans_apply]; rw [hw_eq]
          change ((stalkMapLinear ξ.1 η_H).comp ((TensorProduct.lid A_ξ _).toLinearMap.comp
            (TensorProduct.congr e_mD_X (LinearEquiv.refl A_ξ _)).toLinearMap))
            (tensorStalkEquivExact _ _ ξ.1 w_ρ) = 0
          rw [← hten2]; exact hten1
        obtain ⟨b, hb⟩ := hηH_ker _ hη_zero
        obtain ⟨e_1⟩ :=
          stalk_invertible_coord_equiv ⟨𝟙_ 𝒳.Modules, inferInstance⟩ ξ.1
        let ψ_u : A_ξ ≃ₗ[A_ξ] A_ξ := e_mD_X.symm.trans (Φ_lin.trans e_1)
        have h1_u : ψ_u 1 * ψ_u.symm 1 = 1 := by
          have hsm : ψ_u (ψ_u.symm 1 • (1 : A_ξ)) = ψ_u.symm 1 • ψ_u 1 := ψ_u.map_smul _ _
          rw [smul_eq_mul, mul_one, ψ_u.apply_symm_apply, smul_eq_mul, mul_comm] at hsm
          exact hsm.symm
        let u_Φ : A_ξˣ := ⟨ψ_u 1, ψ_u.symm 1, h1_u, (mul_comm _ _).trans h1_u⟩
        have he1_Φ : ∀ z, e_1 (Φ_lin z) = (u_Φ : A_ξ) * e_mD_X z := fun z ↦ by
          have hm : ψ_u (e_mD_X z) = e_1 (Φ_lin z) := by
            change e_1 (Φ_lin (e_mD_X.symm (e_mD_X z))) = _
            rw [e_mD_X.symm_apply_apply]
          rw [← hm]
          have hsm : ψ_u (e_mD_X z • (1 : A_ξ)) = e_mD_X z • ψ_u 1 := ψ_u.map_smul _ _
          rw [smul_eq_mul, mul_one, smul_eq_mul] at hsm
          exact hsm.trans (mul_comm _ _)
        have hmul_eq : (u_Φ : A_ξ) * ι_ξ p = algebraMap R A_ξ π * e_1 b := by
          calc (u_Φ : A_ξ) * ι_ξ p =
                e_1 (Φ_lin ((H.npow (m + Dτ)).obj.presheaf.germ ⊤ ξ.1 trivial p)) :=
              (he1_Φ _).symm
            _ = e_1 (algebraMap R A_ξ π • b) := congrArg e_1 hb
            _ = algebraMap R A_ξ π * e_1 b := by rw [e_1.map_smul, smul_eq_mul]
        refine ⟨(u_Φ⁻¹ : A_ξˣ) * e_1 b, ?_⟩
        calc ι_ξ p = (u_Φ⁻¹ : A_ξˣ) * ((u_Φ : A_ξ) * ι_ξ p) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u_Φ⁻¹ : A_ξˣ) * (algebraMap R A_ξ π * e_1 b) := by rw [hmul_eq]
          _ = algebraMap R A_ξ π * ((u_Φ⁻¹ : A_ξˣ) * e_1 b) := by ring
          _ = π • ((u_Φ⁻¹ : A_ξˣ) * e_1 b) := (Algebra.smul_def _ _).symm
      have hkill : ∀ (r : R) (t : A_ξ), r ∈ IsLocalRing.maximalIdeal R → red (r • t) = 0 :=
        fun r t hr ↦ by
          change redRing (algebraMap R A_ξ r * t) = 0
          rw [map_mul]
          change (fst.stalkMap z (c_ξ.hom (algebraMap R A_ξ r))) * redRing t = 0
          have hres0 : IsLocalRing.residue R r = 0 := (IsLocalRing.residue_eq_zero_iff r).mpr hr
          rw [specialFiber_stalkMap_algebraMap 𝒳 z hz_fst r, hres0, map_zero, zero_mul]
      let e_fin : (Σ _ : Fin s.length, Fin r_m) ≃ Fin (mult_ξ * r_m) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hs_len])
      let s_prod : (Σ _ : Fin s.length, Fin r_m) → P := fun idx ↦
        e_mD.hom.app ⊤ (InvertibleSheaf.tmulSection (H.npow m) (H.npow Dτ) ⊤
          (σ idx.2) (τ idx.1))
      let ys : Fin (mult_ξ * r_m) → P := fun i ↦ s_prod (e_fin.symm i)
      obtain ⟨e_mD_tens⟩ :=
        stalk_invertible_coord_equiv ((H.npow m).tensorProduct (H.npow Dτ)) ξ.1
      obtain ⟨e_m_X⟩ := stalk_invertible_coord_equiv (H.npow m) ξ.1
      obtain ⟨e_Dτ_X⟩ := stalk_invertible_coord_equiv (H.npow Dτ) ξ.1
      obtain ⟨e_m_s⟩ :=
        stalk_invertible_coord_equiv ((InvertibleSheaf.pullback fst).obj (H.npow m)) z
      obtain ⟨u_iso, hu_iso⟩ := stalk_iso_compat ξ.1 e_mD_tens e_mD_X e_mD
      obtain ⟨u_mult, hu_mult⟩ := stalk_mult_compat (H.npow m) (H.npow Dτ) ξ.1
        e_m_X e_Dτ_X e_mD_tens
      obtain ⟨u_pb_m, hu_pb_m⟩ := stalk_pullback_compat_eq fst (H.npow m) z hz_fst e_m_X e_m_s
      obtain ⟨u_pb_Dτ, hu_pb_Dτ⟩ :=
        stalk_pullback_compat_eq fst (H.npow Dτ) z hz_fst e_Dτ_X e_s
      let u_comb : Fin s.length → A_sˣ := fun k ↦
        (Units.map redRing u_iso) * u_pb_m⁻¹ * u_τ k * u_pb_Dτ⁻¹ *
          (Units.map redRing u_mult)
      let b_m : Fin s.length → Fin r_m → A_s := fun _ j ↦
        e_m_s (((InvertibleSheaf.pullback fst).obj (H.npow m)).obj.presheaf.germ ⊤ z trivial
          (fst.pullbackSections (H.npow m).obj ⊤ (σ j)))
      have hcomp_li : LinearIndependent κ
          (fun p : Σ _ : Fin s.length, Fin r_m ↦ b_m p.1 p.2 * (u_comb p.1 : A_s) * g_s p.1) :=
        compositionSeries_linearIndependent s g_s hg_in hg_out u_comb b_m
          (fun _ ↦ hσ_li e_m_s)
      have hred_eq : ∀ p : Σ _ : Fin s.length, Fin r_m,
          red (ι_ξ (s_prod p)) = b_m p.1 p.2 * (u_comb p.1 : A_s) * g_s p.1 := by
        rintro ⟨k, j⟩
        have h1 : ι_ξ (s_prod ⟨k, j⟩) =
            (u_iso : A_ξ) * (e_m_X ((H.npow m).obj.presheaf.germ ⊤ ξ.1 trivial (σ j)) *
              e_Dτ_X ((H.npow Dτ).obj.presheaf.germ ⊤ ξ.1 trivial (τ k)) *
              (u_mult : A_ξ)) := by
          have hg := stalkMapLinear_germ ξ.1 e_mD.hom ⊤ trivial
            (InvertibleSheaf.tmulSection (H.npow m) (H.npow Dτ) ⊤ (σ j) (τ k))
          dsimp only [ι_ξ, s_prod, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← hg, hu_iso, hu_mult trivial (σ j) (τ k)]
        have hm_eq : redRing (e_m_X ((H.npow m).obj.presheaf.germ ⊤ ξ.1 trivial (σ j))) =
            b_m k j * (u_pb_m⁻¹ : A_sˣ) := by
          have hpb := hu_pb_m (σ j)
          change e_m_s (((InvertibleSheaf.pullback fst).obj (H.npow m)).obj.presheaf.germ ⊤ z
              trivial (fst.pullbackSections (H.npow m).obj ⊤ (σ j))) =
            redRing (e_m_X ((H.npow m).obj.presheaf.germ ⊤ ξ.1 trivial (σ j))) *
              (u_pb_m : A_s) at hpb
          calc redRing (e_m_X ((H.npow m).obj.presheaf.germ ⊤ ξ.1 trivial (σ j)))
              = (redRing (e_m_X ((H.npow m).obj.presheaf.germ ⊤ ξ.1 trivial (σ j))) *
                  (u_pb_m : A_s)) * (u_pb_m⁻¹ : A_sˣ) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
            _ = b_m k j * (u_pb_m⁻¹ : A_sˣ) := by rw [← hpb]
        have hDτ_eq : redRing (e_Dτ_X ((H.npow Dτ).obj.presheaf.germ ⊤ ξ.1 trivial (τ k))) =
            (u_τ k : A_s) * g_s k * (u_pb_Dτ⁻¹ : A_sˣ) := by
          have hpb := hu_pb_Dτ (τ k)
          change e_s (((InvertibleSheaf.pullback fst).obj (H.npow Dτ)).obj.presheaf.germ ⊤ z
              trivial (fst.pullbackSections (H.npow Dτ).obj ⊤ (τ k))) =
            redRing (e_Dτ_X ((H.npow Dτ).obj.presheaf.germ ⊤ ξ.1 trivial (τ k))) *
              (u_pb_Dτ : A_s) at hpb
          rw [hτ_lift k] at hpb
          calc redRing (e_Dτ_X ((H.npow Dτ).obj.presheaf.germ ⊤ ξ.1 trivial (τ k)))
              = (redRing (e_Dτ_X ((H.npow Dτ).obj.presheaf.germ ⊤ ξ.1 trivial (τ k))) *
                  (u_pb_Dτ : A_s)) * (u_pb_Dτ⁻¹ : A_sˣ) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
            _ = (u_τ k : A_s) * g_s k * (u_pb_Dτ⁻¹ : A_sˣ) := by rw [← hpb]
        change redRing (ι_ξ (s_prod ⟨k, j⟩)) = _
        rw [h1, map_mul, map_mul, map_mul, hm_eq, hDτ_eq]
        dsimp only [u_comb]
        simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]; ring
      have hli : LinearIndependent κ (fun i ↦ red (ι_ξ (ys i))) := by
        have hli' : LinearIndependent κ (fun p : Σ _ : Fin s.length, Fin r_m ↦
            red (ι_ξ (s_prod p))) := by
          have hfn : (fun p : Σ _ : Fin s.length, Fin r_m ↦ red (ι_ξ (s_prod p))) =
              (fun p ↦ b_m p.1 p.2 * (u_comb p.1 : A_s) * g_s p.1) := funext hred_eq
          rw [hfn]; exact hcomp_li
        exact hli'.comp _ e_fin.symm.injective
      have hπQ : ∀ q₀ : Q, π • q₀ = 0 :=
        fun q₀ ↦ sections_smul_pi_eq_zero π H (m + K_off) q₀
      obtain ⟨inj_f, hinj_f⟩ := injective_quotPi_of_stalk_linearIndependent K hπ0 hπQ
        (injective_stalk_algebraMap_model h𝒳 ξ.1) α ι_ξ red hmod hkill ys hli
      have hle_len := valLength_quotPi_le_of_inj K hπ0 (mult_ξ * r_m)
        hfp_m ht_sec_m inj_f hinj_f
      rw [hf_eq, hg_eq]; exact hle_len
    rw [hsnap_V]
    exact le_of_fwdDiff_const_of_eventually_le d f g
      (valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ (fun _ ↦ H))
      ((-Real.log ‖(π : K)‖) * (mult_ξ : ℝ) *
        (snapperIntersection κ d (fun _ ↦ A_V) : ℝ))
      hf_diff hg_diff h_ev

end ComponentLowerBound

section ComponentEval

/-- Exact component evaluation on top special-fiber points: for any projective integral proper
flat model `(𝒳, j)` of `X`, nonzero nonunit `π ∈ K°`, top special-fiber point `ξ`, and
isolating global section `(M₀, F₀)` (`ξ ∈ nonvanishingLocus F₀` and killing
`multSectionMor M₀ F₀ 𝒬` on stalks of all other `η`),
`valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ ℒs` equals
`(-Real.log ‖π‖) * mult(ξ) * specialFiberPtSnapper K 𝒳 hξ d ℒs` for every
`ℒs : Fin d → InvertibleSheaf 𝒳`. -/
theorem valSnapperSheaf_component_eval (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    {M₀ : InvertibleSheaf 𝒳} {F₀ : Γ(M₀.obj, ⊤)}
    (ξ₀ : topSpecialFiberPoints K X 𝒳 h𝒳)
    (hξ_nv : ξ₀.1 ∈ M₀.obj.nonvanishingLocus F₀)
    (hη_zero : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ₀ →
      stalkMapLinear η.1 (multSectionMor M₀ F₀
        (cokernel ((InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections
            (NormedField.valuationSubring K) 𝒳 π)))) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let fπ := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 π)
    let 𝒬 := cokernel fπ
    let 𝒬_ξ := Abelian.image (multSectionMor M₀ F₀ 𝒬)
    let _ : Flat (𝒳 ↘ Spec (.of R)) := h𝒳.flat_model
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (InvertibleSheaf.trivial 𝒳).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.trivial 𝒳).obj)
    let _ : M₀.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M₀.obj)
    let _ : (InvertibleSheaf.dual M₀).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.dual M₀).obj)
    let _ : 𝒬.IsCoherent := inferInstance
    let _ : ((InvertibleSheaf.dual M₀).obj ⊗ 𝒬).IsCoherent := inferInstance
    let _ : 𝒬_ξ.IsCoherent := isCoherent_image_exact (multSectionMor M₀ F₀ 𝒬)
    let ht𝒬 : IsBaseTorsion R 𝒳 𝒬 := ⟨π, fun h ↦ hπ0 (congrArg Subtype.val h), by
      rw [← cancel_epi (cokernel.π fπ), ← Scheme.Modules.globalSectionsSmul_naturality,
        cokernel.condition, Limits.comp_zero]⟩
    let ht_ξ : IsBaseTorsion R 𝒳 𝒬_ξ :=
      isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬_ξ ht_ξ ℒs =
      (-Real.log ‖(π : K)‖) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity ξ₀.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ₀.2) (X.varietyDim K)
          ℒs : ℝ) := by
  classical
  intro R fπ 𝒬 𝒬_ξ _ _ _ _ _ _ _ _ ht𝒬 ht_ξ _
  let κ := IsLocalRing.ResidueField R
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let d : ℕ := X.varietyDim K
  have hπ_R0 : π ≠ 0 := fun h ↦ hπ0 (congrArg Subtype.val h)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace p𝒳
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated (terminal.from 𝒳)
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  have _ : (𝟙_ 𝒳.Modules).IsCoherent := inferInstance
  let B₁ : (Fin d → InvertibleSheaf 𝒳) → ℝ :=
    fun ℳs ↦ valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ ℳs
  let B₂ : (Fin d → InvertibleSheaf 𝒳) → ℝ := fun ℳs ↦
    (-Real.log ‖(π : K)‖) * ((p𝒳.fiberMultiplicity ξ₀.1 : ℕ) : ℝ) *
      (specialFiberPtSnapper K 𝒳
        (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ₀.2) d ℳs : ℝ)
  have hdiag : ∀ H : InvertibleSheaf 𝒳, H.IsVeryAmple R →
      B₁ (fun _ ↦ H) = B₂ (fun _ ↦ H) := fun H hH ↦ by
    obtain ⟨ℋ, hℋ⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒳)
    have h_iso : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        ∃ (D : ℕ) (F : Γ((ℋ.npow D).obj, ⊤)),
          ξ.1 ∈ (ℋ.npow D).obj.nonvanishingLocus F ∧
          ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
            stalkMapLinear η.1 (multSectionMor (ℋ.npow D) F 𝒬) = 0 := fun ξ ↦ by
      obtain ⟨D, _, F, hF1, hF2⟩ :=
        exists_isolating_section_of_isVeryAmple h𝒳 hℋ hπ0 hπ1 ξ.2
      exact ⟨D, F, hF1, fun η hne ↦ hF2 η.1 η.2 (fun heq ↦ hne (Subtype.ext heq))⟩
    choose D_iso F_iso hF_nv hF_zero using h_iso
    let MF : topSpecialFiberPoints K X 𝒳 h𝒳 → Σ M : InvertibleSheaf 𝒳, Γ(M.obj, ⊤) :=
      fun ξ ↦ if ξ = ξ₀ then ⟨M₀, F₀⟩ else ⟨ℋ.npow (D_iso ξ), F_iso ξ⟩
    let M : topSpecialFiberPoints K X 𝒳 h𝒳 → InvertibleSheaf 𝒳 := fun ξ ↦ (MF ξ).1
    let F (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) : Γ((M ξ).obj, ⊤) := (MF ξ).2
    have hM_nv : ∀ ξ, ξ.1 ∈ (M ξ).obj.nonvanishingLocus (F ξ) := fun ξ ↦ by
      by_cases h : ξ = ξ₀
      · have hMF0 : MF ξ = ⟨M₀, F₀⟩ := by simp only [MF, h, ↓reduceIte]
        change ξ.1 ∈ (MF ξ).1.obj.nonvanishingLocus (MF ξ).2; rw [hMF0]; exact h ▸ hξ_nv
      · have hMF : MF ξ = ⟨ℋ.npow (D_iso ξ), F_iso ξ⟩ := by
          simp only [MF, h, ↓reduceIte]
        change ξ.1 ∈ (MF ξ).1.obj.nonvanishingLocus (MF ξ).2; rw [hMF]; exact hF_nv ξ
    have hM_zero : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η.1 (multSectionMor (M ξ) (F ξ) 𝒬) = 0 := fun ξ η hne ↦ by
      by_cases h : ξ = ξ₀
      · have hMF0 : MF ξ = ⟨M₀, F₀⟩ := by simp only [MF, h, ↓reduceIte]
        change stalkMapLinear η.1 (multSectionMor (MF ξ).1 (MF ξ).2 𝒬) = 0
        rw [hMF0]; exact hη_zero η (by rwa [← h])
      · have hMF : MF ξ = ⟨ℋ.npow (D_iso ξ), F_iso ξ⟩ := by
          simp only [MF, h, ↓reduceIte]
        change stalkMapLinear η.1 (multSectionMor (MF ξ).1 (MF ξ).2 𝒬) = 0
        rw [hMF]; exact hF_zero ξ η hne
    have hsplit := valSnapperSheaf_quotient_eq_sum_topSpecialFiberPoints K X 𝒳 h𝒳 hπ_R0
      M F hM_nv hM_zero (fun _ ↦ H)
    have h_isPull : IsPullback j (X ↘ Spec (.of K)) p𝒳
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) := h𝒳.isPullback
    have _ : IsProper (X ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback h_isPull h𝒳.isProper_model
    have _ : IsNoetherian X :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
    have _ : NoetherianSpace X := inferInstance
    have hdimX : topologicalKrullDim X ≤ d := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim K]
    have hq_smul := valSnapperSheaf_quotient_smul K 𝒳 j h_isPull hdimX d
      (InvertibleSheaf.trivial 𝒳) hπ_R0 (fun _ ↦ H)
    have hsnap_eq : snapperSheaf K d d
          ((Scheme.Modules.pullback j).obj (InvertibleSheaf.trivial 𝒳).obj)
          (fun _ ↦ (InvertibleSheaf.pullback j).obj H) =
        snapperIntersection K d (fun _ ↦ (InvertibleSheaf.pullback j).obj H) := by
      have hmk_triv : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj
          (InvertibleSheaf.trivial 𝒳)) = LineBundleClass.mk (InvertibleSheaf.trivial X) := by
        rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
          LineBundleClass.mk_trivial, map_one, LineBundleClass.mk_trivial]
      obtain ⟨e_triv⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_triv
      erw [snapperSheaf_congr_iso K d d (e_triv ≪≫ InvertibleSheaf.trivialObjIsoUnit X)]
      exact snapperSheaf_unit_eq_snapperIntersection K d _
    have hcomp_coh : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        (Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)).IsCoherent := fun ξ ↦ by
      have _ : (M ξ).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M ξ).obj)
      have _ : (InvertibleSheaf.dual (M ξ)).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
          (M := (InvertibleSheaf.dual (M ξ)).obj)
      have _ : ((InvertibleSheaf.dual (M ξ)).obj ⊗ 𝒬).IsCoherent := inferInstance
      exact isCoherent_image_exact _
    change valSnapperSheaf K 𝒳 d 𝒬 _ (fun _ ↦ H) =
        ∑ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
          @valSnapperSheaf K _ _ 𝒳 _ _ _ d
            (Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)) (hcomp_coh ξ)
            (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) (fun _ ↦ H) at hsplit
    rw [hq_smul, hsnap_eq,
      snapperIntersection_eq_sum_specialFiber_projective K h𝒳 (fun _ ↦ H)] at hsplit
    let Mmax := (finite_maximal_specialFiber K 𝒳).toFinset
    let f_sf : 𝒳 → ℝ := fun ξ ↦
      (-Real.log ‖(π : K)‖) *
        (if hξ : p𝒳 ξ = IsLocalRing.closedPoint R then
          ((p𝒳.fiberMultiplicity ξ : ℕ) : ℝ) *
            (specialFiberPtSnapper K 𝒳 hξ d (fun _ ↦ H) : ℝ)
        else 0)
    have hsum_sf : (-Real.log ‖(π : K)‖) *
        ((∑ ξ : Mmax, ((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℤ) *
          specialFiberPtSnapper K 𝒳
            ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1 d
            (fun _ ↦ H) : ℤ) : ℝ) =
        ∑ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
          (-Real.log ‖(π : K)‖) * ((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℝ) *
            (specialFiberPtSnapper K 𝒳
              (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2) d (fun _ ↦ H) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      have h1 : (∑ ξ : Mmax, (-Real.log ‖(π : K)‖) *
          (((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℝ) *
            (specialFiberPtSnapper K 𝒳
              ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1 d
              (fun _ ↦ H) : ℝ))) =
          ∑ ξ ∈ Mmax, f_sf ξ := by
        rw [← Finset.sum_coe_sort Mmax f_sf]
        refine Fintype.sum_congr _ _ fun ξ ↦ ?_
        dsimp only [f_sf]
        rw [dite_eq_left_of_eq_true
          (eq_true ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1)]
      have hsub : topSpecialFiberPoints K X 𝒳 h𝒳 ⊆ Mmax := by
        intro ξ hξ
        have hmem := (mem_topSpecialFiberPoints_iff h𝒳).mp hξ
        exact (finite_maximal_specialFiber K 𝒳).mem_toFinset.mpr ⟨hmem.1, hmem.2.1⟩
      have h2 :
          ∑ ξ ∈ Mmax, f_sf ξ =
            ∑ ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳, f_sf ξ := by
        symm
        refine Finset.sum_subset hsub fun ξ hξ hnot ↦ ?_
        have hξM := (finite_maximal_specialFiber K 𝒳).mem_toFinset.mp hξ
        have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξM.1).toAlgebra
            Algebra.trdeg κ (𝒳.residueField ξ) < (d : Cardinal) :=
          lt_of_le_of_ne
            (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξM.1)
            fun heq ↦ hnot ((mem_topSpecialFiberPoints_iff h𝒳).mpr ⟨hξM.1, hξM.2, heq⟩)
        dsimp only [f_sf]
        rw [dite_eq_left_of_eq_true (eq_true hξM.1),
          specialFiberPtSnapper_eq_zero_of_trdeg_lt h𝒳 hξM.1 le_rfl htr_lt,
          Int.cast_zero, mul_zero, mul_zero]
      rw [h1, h2, ← Finset.sum_coe_sort (topSpecialFiberPoints K X 𝒳 h𝒳) f_sf]
      refine Fintype.sum_congr _ _ fun ξ ↦ ?_
      dsimp only [f_sf]
      rw [dite_eq_left_of_eq_true
        (eq_true (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2))]
      ring
    rw [hsum_sf] at hsplit
    have hle_all : ∀ ξ ∈ (Finset.univ : Finset (topSpecialFiberPoints K X 𝒳 h𝒳)),
        (-Real.log ‖(π : K)‖) * ((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒳
            (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2) d (fun _ ↦ H) : ℝ) ≤
        @valSnapperSheaf K _ _ 𝒳 _ _ _ d
          (Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)) (hcomp_coh ξ)
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) (fun _ ↦ H) :=
      fun ξ _ ↦ by
        have _ : (M ξ).obj.IsFinitePresentation :=
          TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M ξ).obj)
        have _ : (InvertibleSheaf.dual (M ξ)).obj.IsFinitePresentation :=
          TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
            (M := (InvertibleSheaf.dual (M ξ)).obj)
        have _ : ((InvertibleSheaf.dual (M ξ)).obj ⊗ 𝒬).IsCoherent := inferInstance
        exact valSnapperSheaf_component_lower_bound K h𝒳 hπ0 hπ1 ξ (hM_nv ξ) H hH
    have heq_all := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsplit
    have hξ₀_eq := (heq_all ξ₀ (Finset.mem_univ ξ₀)).symm
    have h_eq_sheaf :
        ∀ {A B : InvertibleSheaf 𝒳} (hAB : A = B) {sA : Γ(A.obj, ⊤)} {sB : Γ(B.obj, ⊤)}
          (hs : HEq sA sB),
          Abelian.image (multSectionMor A sA 𝒬) = Abelian.image (multSectionMor B sB 𝒬) := by
      rintro A _ rfl sA sB hs
      cases hs
      rfl
    have hMF0 : MF ξ₀ = ⟨M₀, F₀⟩ := by simp only [MF, ↓reduceIte]
    have heq_M0 : M ξ₀ = M₀ := congrArg Sigma.fst hMF0
    have heq_F0 : HEq (F ξ₀) F₀ := by
      change HEq (MF ξ₀).2 F₀
      rw [hMF0]
    let e_ξ₀ : Abelian.image (multSectionMor (M ξ₀) (F ξ₀) 𝒬) ≅ 𝒬_ξ :=
      eqToIso (h_eq_sheaf heq_M0 heq_F0)
    have hcongr_ξ₀ :
        @valSnapperSheaf K _ _ 𝒳 _ _ _ d
          (Abelian.image (multSectionMor (M ξ₀) (F ξ₀) 𝒬)) (hcomp_coh ξ₀)
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) (fun _ ↦ H) =
        B₁ (fun _ ↦ H) := by
      let _ := hcomp_coh ξ₀
      exact valSnapperSheaf_congr_iso K 𝒳 d e_ξ₀ _ ht_ξ (fun _ ↦ H)
    rw [← hcongr_ξ₀]
    exact hξ₀_eq
  obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳
      (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ₀.2)
  have hV_dim : V.varietyDim κ = d := by
    let _ := (specialFiberResidueFieldHom K 𝒳
      (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ₀.2)).toAlgebra
    exact Nat.cast_injective (htrV.trans (trdeg_of_mem_topSpecialFiberPoints h𝒳 ξ₀.2))
  have hdim_V : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hV_dim]
  have hdim_sf : topologicalKrullDim (specialFiber R 𝒳) ≤ (d : WithBot ℕ∞) :=
    topologicalKrullDim_specialFiber_le K h𝒳 (specialFiberFst R 𝒳)
      (IsPullback.of_hasPullback p𝒳 _)
  have hdim_ξ : topologicalKrullDim
      (specialFiberSupport R 𝒬_ξ : Set (specialFiber R 𝒳)) ≤ (d : WithBot ℕ∞) := by
    let emb := (specialFiberSupport R 𝒬_ξ).isClosed.isClosedEmbedding_subtypeVal
    refine le_trans (Order.krullDim_le_of_strictMono
      (fun C : IrreducibleCloseds (specialFiberSupport R 𝒬_ξ : Set (specialFiber R 𝒳)) ↦
        (⟨Subtype.val '' C.carrier,
          C.isIrreducible'.image Subtype.val continuous_subtype_val.continuousOn,
          emb.isClosed_iff_image_isClosed.mp C.isClosed'⟩ :
          IrreducibleCloseds (specialFiber R 𝒳)))
      (fun C₁ C₂ hlt ↦ Subtype.val_injective.image_strictMono hlt)) hdim_sf
  have hB₂_eq : ∀ ℳs : Fin d → InvertibleSheaf 𝒳,
      B₂ ℳs = (-Real.log ‖(π : K)‖) * ((p𝒳.fiberMultiplicity ξ₀.1 : ℕ) : ℝ) *
        (snapperIntersection κ d (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℳs i)) : ℝ) :=
    fun ℳs ↦ by
      dsimp only [B₂]
      rw [specialFiberPtSnapper_eq h𝒳
        (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ₀.2) ιV hpropV hfacV hgenV le_rfl ℳs]
  have hcongr₁ : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) →
        B₁ ℒs = B₁ ℳs :=
    fun _ _ h ↦ valSnapperSheaf_congr_mk K 𝒳 d 𝒬_ξ ht_ξ (fun i ↦ (h i).symm)
  have hperm₁ : ∀ (σ : Equiv.Perm (Fin d)) (ℒs : Fin d → InvertibleSheaf 𝒳),
      B₁ (ℒs ∘ ⇑σ) = B₁ ℒs :=
    fun σ ℒs ↦ valSnapperSheaf_perm K 𝒳 𝒬_ξ ht_ξ σ ℒs
  have hadd₁ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d)
      (L M : InvertibleSheaf 𝒳),
      B₁ (Function.update ℒs i (L.tensorProduct M)) =
        B₁ (Function.update ℒs i L) + B₁ (Function.update ℒs i M) :=
    fun ℒs i L M ↦
      valSnapperSheaf_update_tensorProduct K 𝒳 𝒬_ξ ht_ξ hdim_ξ ℒs i L M
  have htriv₁ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B₁ (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0 :=
    fun ℒs i ↦ valSnapperSheaf_update_trivial K 𝒳 d 𝒬_ξ ht_ξ ℒs i
  have hcongr₂ : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) →
        B₂ ℒs = B₂ ℳs :=
    fun ℒs ℳs h ↦ by
      rw [hB₂_eq, hB₂_eq]
      congr 1
      refine congrArg Int.cast (snapperIntersection_congr_iso κ fun i ↦ ?_)
      have hmk_i : LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj (ℒs i)) =
          LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj (ℳs i)) := by
        rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, h i]
      exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V)
        (Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk_i.symm))
  have hperm₂ : ∀ (σ : Equiv.Perm (Fin d)) (ℒs : Fin d → InvertibleSheaf 𝒳),
      B₂ (ℒs ∘ ⇑σ) = B₂ ℒs := fun σ ℒs ↦ by
    rw [hB₂_eq, hB₂_eq]; congr 1
    exact congrArg Int.cast
      (snapperIntersection_perm κ σ (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs i)))
  have hupd_eq : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d)
      (A : InvertibleSheaf 𝒳) (B : InvertibleSheaf V),
      LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj A) = LineBundleClass.mk B →
      snapperIntersection κ d
          (fun j ↦ (InvertibleSheaf.pullback ιV).obj (Function.update ℒs i A j)) =
        snapperIntersection κ d
          (Function.update (fun j ↦ (InvertibleSheaf.pullback ιV).obj (ℒs j)) i B) :=
    fun ℒs i A B hAB ↦ snapperIntersection_congr_iso κ fun j ↦ by
      have hmk_j : LineBundleClass.mk
            ((InvertibleSheaf.pullback ιV).obj (Function.update ℒs i A j)) =
          LineBundleClass.mk (Function.update
            (fun k ↦ (InvertibleSheaf.pullback ιV).obj (ℒs k)) i B j) := by
        by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using hAB
        · simp only [Function.update_of_ne hj]
      exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V)
        (Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk_j.symm))
  have hadd₂ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d)
      (L M : InvertibleSheaf 𝒳),
      B₂ (Function.update ℒs i (L.tensorProduct M)) =
        B₂ (Function.update ℒs i L) + B₂ (Function.update ℒs i M) := fun ℒs i L M ↦ by
    rw [hB₂_eq, hB₂_eq, hB₂_eq]
    have htp := hupd_eq ℒs i (L.tensorProduct M)
      (((InvertibleSheaf.pullback ιV).obj L).tensorProduct
        ((InvertibleSheaf.pullback ιV).obj M))
      (by simp only [← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
        LineBundleClass.mk_tensorProduct, map_mul])
    rw [htp, hupd_eq ℒs i L _ rfl, hupd_eq ℒs i M _ rfl,
      snapperIntersection_update_tensorProduct κ hdim_V, Int.cast_add, mul_add]
  have htriv₂ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B₂ (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0 := fun ℒs i ↦ by
    rw [hB₂_eq]
    have htr := hupd_eq ℒs i (InvertibleSheaf.trivial 𝒳) (InvertibleSheaf.trivial V)
      (by simp only [← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
        LineBundleClass.mk_trivial, map_one])
    rw [htr, snapperIntersection_update_trivial κ d, Int.cast_zero, mul_zero]
  exact symmetric_multilinear_eq_of_eq_on_veryAmple_diag B₁ B₂
    hcongr₁ hperm₁ hadd₁ htriv₁ hcongr₂ hperm₂ hadd₂ htriv₂ hdiag ℒs

end ComponentEval

end AlgebraicGeometry.ValComponentExact
