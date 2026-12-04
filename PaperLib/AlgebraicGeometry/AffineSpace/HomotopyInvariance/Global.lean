module

public import PaperLib.AlgebraicGeometry.AffineSpace.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative

import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.CechPullback
import PaperLib.AlgebraicGeometry.AffineSpace.PolynomialPicard.Picard
import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Basic
import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Unibranch
import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Witnesses

/-!
# Global $\mathbb{A}^I$-Homotopy Invariance of Picard Groups and $\mathbb{Z}[\sqrt{-5}]$ Witnesses

Using connected-component decompositions of affine opens together with reduced unit rigidity
(`preimageUnitsMulEquiv`), Čech `1`-cocycle pullback (`pullback_coverUnitCechH1ToPic`), and
algebraic Dedekind–Mertens polynomial Picard invariance (`bijective_pullbackHom_over_spec`), we
prove global $\mathbb{A}^I$-homotopy invariance of Picard groups (`bijective_pullbackHom_over`,
`picardMulEquiv`) over any locally Noetherian normal scheme `S` and arbitrary (finite or infinite)
index type `n`, deduce relative and rigidified Picard vanishing on locally Noetherian normal
`S`-schemes, and verify scheme-level non-vacuity over connected and disconnected
$\mathbb{Z}[\sqrt{-5}]$ bases.

## Main declarations

* `AlgebraicGeometry.AffineSpace.bijective_pullbackHom_over`,
  `AlgebraicGeometry.AffineSpace.picardMulEquiv`,
  `AlgebraicGeometry.AffineSpace.pullbackHom_coordSection_eq_symm`,
  `AlgebraicGeometry.AffineSpace.pullback_coordSection_apply`
* `AlgebraicGeometry.AffineSpace.surjective_pullbackHom_pullback_fst`,
  `AlgebraicGeometry.AffineSpace.subsingleton_relativePicardQuotient`,
  `AlgebraicGeometry.AffineSpace.subsingleton_relativePicardPresheaf_obj`,
  `AlgebraicGeometry.AffineSpace.subsingleton_rigidifiedLineBundleClass_baseChangeSection`,
  `AlgebraicGeometry.AffineSpace.subsingleton_rigidifiedLineBundleClass_zeroSection`,
  `AlgebraicGeometry.AffineSpace.subsingleton_rigidifiedPicardFunctor_obj`
* `AlgebraicGeometry.AffineSpace.instIsNoetherianSpecQuadNegFive`,
  `AlgebraicGeometry.AffineSpace.instIsNormalSchemeSpecQuadNegFive`,
  `AlgebraicGeometry.AffineSpace.instIsNoetherianSpecQuadNegFiveProd`,
  `AlgebraicGeometry.AffineSpace.instIsNormalSchemeSpecQuadNegFiveProd`,
  `AlgebraicGeometry.AffineSpace.not_connectedSpace_Spec_quadraticAlgebra_neg_five_prod`,
  `AlgebraicGeometry.AffineSpace.instNontrivialPicSpecQuadNegFiveProd`,
  `AlgebraicGeometry.AffineSpace.instNontrivialPicAffineSpaceQuadNegFiveProd`
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry.AffineSpace

namespace AlgebraicGeometry.AffineSpace
universe u

private lemma bijective_pullbackHom_over_of_isAffine_of_isIntegral (n : Type u) (X : Scheme.{u})
    [IsAffine X] [IsIntegral X] [IsNormalScheme X] :
    Function.Bijective (LineBundleClass.pullbackHom (𝔸(n; X) ↘ X)) := by
  have : IsDomain Γ(X, ⊤) :=
    (affine_isIntegral_iff Γ(X, ⊤)).mp (isIntegral_of_isOpenImmersion X.isoSpec.inv)
  have : IsIntegrallyClosed Γ(X, ⊤) := X.isIntegrallyClosed_sections_top_of_isNormalScheme
  let eR : Spec (.of ↑Γ(X, ⊤)) ≅ X := Iso.refl (Spec Γ(X, ⊤)) ≪≫ X.isoSpec.symm
  let eBase : LineBundleClass (Spec (.of ↑Γ(X, ⊤))) ≃* LineBundleClass X :=
    { toFun := LineBundleClass.pullbackHom eR.inv, invFun := LineBundleClass.pullbackHom eR.hom
      left_inv a := by simp [LineBundleClass.pullback_comp]
      right_inv b := by simp [LineBundleClass.pullback_comp]
      map_mul' := map_mul _ }
  let eTot : LineBundleClass 𝔸(n; X) ≃* LineBundleClass 𝔸(n; Spec (.of ↑Γ(X, ⊤))) :=
    { toFun := LineBundleClass.pullbackHom (map n eR.hom)
      invFun := LineBundleClass.pullbackHom (map n eR.inv)
      left_inv a := by simp [LineBundleClass.pullback_comp, ← map_comp]
      right_inv b := by simp [LineBundleClass.pullback_comp, ← map_comp]
      map_mul' := map_mul _ }
  have hcomp : eTot ∘ LineBundleClass.pullbackHom (𝔸(n; X) ↘ X) ∘ eBase =
      LineBundleClass.pullbackHom (𝔸(n; Spec (.of ↑Γ(X, ⊤))) ↘ Spec (.of ↑Γ(X, ⊤))) :=
    funext fun a ↦ by
      dsimp only [Function.comp_apply, eBase, eTot, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
        LineBundleClass.pullback_comp, map_over, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        LineBundleClass.pullbackHom_apply]
  exact (eTot.bijective.of_comp_iff' _).mp ((Function.Bijective.of_comp_iff _ eBase.bijective).mp
    (hcomp ▸ bijective_pullbackHom_over_spec n ↑Γ(X, ⊤)))

private abbrev NormalComponentIdx (S : Scheme.{u}) : Type u :=
  Σ W : S.affineOpens, ConnectedComponents (W.1 : Scheme.{u})

private noncomputable def normalComponentOpen (S : Scheme.{u}) [IsLocallyNoetherian S]
    (i : NormalComponentIdx S) : S.Opens :=
  i.1.1.ι ''ᵁ (i.1.1 : Scheme.{u}).connectedComponentsOpen i.2

private lemma isOpenCover_normalComponentOpen (S : Scheme.{u}) [IsLocallyNoetherian S] :
    IsOpenCover (normalComponentOpen S) :=
  IsOpenCover.mk <| eq_top_iff.mpr fun x _ ↦
    let ⟨W, hxW⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top S).ge (Opens.mem_top x))
    Opens.mem_iSup.mpr ⟨⟨W, ConnectedComponents.mk ⟨x, hxW⟩⟩, ⟨x, hxW⟩, rfl, rfl⟩

private lemma isAffine_and_isIntegral_normalComponentOpen (S : Scheme.{u}) [IsLocallyNoetherian S]
    [IsNormalScheme S] (i : NormalComponentIdx S) :
    IsAffine (normalComponentOpen S i : Scheme.{u}) ∧
      IsIntegral (normalComponentOpen S i : Scheme.{u}) := by
  let Y : Scheme.{u} := i.1.1; let _ : IsAffine Y := i.1.2; let C := Y.connectedComponentsOpen i.2
  have : IsAffine (C : Scheme.{u}) := isAffine_of_isAffineHom C.ι
  have : IsIntegral (C : Scheme.{u}) :=
    (Y.isIntegral_and_isNormalScheme_connectedComponentsOpen i.2).1
  let e : (C : Scheme.{u}) ≅ (normalComponentOpen S i : Scheme.{u}) := Scheme.Hom.isoImage i.1.1.ι C
  obtain ⟨x₀⟩ : Nonempty (C : Scheme.{u}) := inferInstance
  have : Nonempty (normalComponentOpen S i : Scheme.{u}) := ⟨e.hom x₀⟩
  exact ⟨isAffine_of_isAffineHom e.inv, isIntegral_of_isOpenImmersion e.inv⟩

private lemma bijective_unitOneCocycle_preimageHom_over (n : Type u) (S : Scheme.{u}) [IsReduced S]
    {ι : Type u} (U : ι → S.Opens) :
    Function.Bijective (UnitOneCocycle.preimageHom (𝔸(n; S) ↘ S) U) := by
  let f := 𝔸(n; S) ↘ S
  have appLE_inj : ∀ {V : S.Opens} {W : 𝔸(n; S).Opens} (hW : W ≤ f ⁻¹ᵁ V) (hWV : W = f ⁻¹ᵁ V),
      Function.Injective (Units.map (f.appLE V W hW).hom.toMonoidHom) := by
    rintro V _ hW rfl u₁ u₂ hu
    have heq (u : Γ(S, V)ˣ) :
        Units.map (f.appLE V (f ⁻¹ᵁ V) hW).hom.toMonoidHom u = preimageUnitsMulEquiv n V u := by
      rw [preimageUnitsMulEquiv_apply]
      exact Units.ext (ConcreteCategory.congr_hom (f.appLE_eq_app (U := V)) u.val)
    exact (preimageUnitsMulEquiv n V).injective (((heq u₁).symm.trans hu).trans (heq u₂))
  refine ⟨fun g₁ g₂ hg ↦ Subtype.ext <| funext₂ fun i j ↦
    (preimageUnitsMulEquiv n (U i ⊓ U j)).injective <| by
      rw [preimageUnitsMulEquiv_apply, preimageUnitsMulEquiv_apply]
      have h1 := congrArg (fun c : UnitOneCocycle _ ↦ c.1 i j) hg
      rwa [UnitOneCocycle.preimageHom_apply, UnitOneCocycle.preimageHom_apply] at h1, fun g ↦ ?_⟩
  let h_raw (i j : ι) : Γ(S, U i ⊓ U j)ˣ := (preimageUnitsMulEquiv n (U i ⊓ U j)).symm (g.1 i j)
  have hh_apply (i j : ι) : Units.map (f.app (U i ⊓ U j)).hom.toMonoidHom (h_raw i j) = g.1 i j :=
    (preimageUnitsMulEquiv_apply _ _ _).symm.trans
      ((preimageUnitsMulEquiv n (U i ⊓ U j)).apply_symm_apply (g.1 i j))
  refine ⟨⟨h_raw, (mem_unitOneCocycleSubgroup_iff U).mpr fun i j k ↦ ?_⟩, Subtype.ext <|
    funext₂ fun i j ↦ (UnitOneCocycle.preimageHom_apply f U _ i j).trans (hh_apply i j)⟩
  have h123 : (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k ≤ f ⁻¹ᵁ ((U i ⊓ U j) ⊓ U k) := le_rfl
  apply appLE_inj h123 rfl
  have nat_res : ∀ {V₂ : S.Opens} (hV : (U i ⊓ U j) ⊓ U k ≤ V₂)
      {W₂ : 𝔸(n; S).Opens} (hW : (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k ≤ W₂)
      (h₂ : W₂ ≤ f ⁻¹ᵁ V₂) (hWV₂ : W₂ = f ⁻¹ᵁ V₂) (u : Γ(S, V₂)ˣ),
      Units.map (f.appLE _ _ h123).hom.toMonoidHom (Scheme.resUnits hV u) =
        Scheme.resUnits hW (hWV₂ ▸ Units.map (f.app V₂).hom.toMonoidHom u) := by
    rintro V₂ hV _ hW _ rfl u; apply Units.ext; rw [Scheme.resUnits_coe]
    change f.appLE ((U i ⊓ U j) ⊓ U k) _ h123 (Scheme.resUnits hV u : Γ(S, _)) =
      𝔸(n; S).presheaf.map (homOfLE hW).op (f.app V₂ u)
    rw [Scheme.resUnits_coe, f.app_eq_appLE, ← ConcreteCategory.comp_apply, f.map_appLE,
      ← ConcreteCategory.comp_apply, f.appLE_map]
  rw [map_mul, nat_res (inf_le_inf_right (U k) inf_le_left)
      (inf_le_inf_right (f ⁻¹ᵁ U k) inf_le_left) le_rfl rfl (h_raw i k),
    nat_res inf_le_left inf_le_left le_rfl rfl (h_raw i j),
    nat_res (inf_le_inf_right (U k) inf_le_right) (inf_le_inf_right (f ⁻¹ᵁ U k) inf_le_right)
      le_rfl rfl (h_raw j k), hh_apply i k, hh_apply i j, hh_apply j k]
  exact (mem_unitOneCocycleSubgroup_iff _).mp g.2 i j k

section GlobalHomotopy
variable (n : Type u) (S : Scheme.{u}) [IsLocallyNoetherian S] [IsNormalScheme S]

/-- Global $\mathbb{A}^I$-homotopy invariance of Picard groups: over any locally Noetherian normal
scheme `S` and arbitrary (finite or infinite) index type `n`, line-bundle pullback along
`𝔸(n; S) ↘ S` is bijective. -/
theorem bijective_pullbackHom_over :
    Function.Bijective (LineBundleClass.pullbackHom (𝔸(n; S) ↘ S)) := by
  have hleft : Function.LeftInverse (LineBundleClass.pullbackHom (zeroSection n S))
      (LineBundleClass.pullbackHom (𝔸(n; S) ↘ S)) := fun a ↦ by simp [LineBundleClass.pullback_comp]
  refine ⟨hleft.injective, fun b ↦ ?_⟩
  let m : LineBundleClass 𝔸(n; S) :=
    b * (LineBundleClass.pullback (𝔸(n; S) ↘ S) (LineBundleClass.pullback (zeroSection n S) b))⁻¹
  have hm_zero : LineBundleClass.pullback (zeroSection n S) m = 1 := by
    dsimp only [m]
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, LineBundleClass.pullback_comp,
      zeroSection_over, LineBundleClass.pullback_id, mul_inv_cancel]
  let U := normalComponentOpen S; let hU := isOpenCover_normalComponentOpen S
  let V : NormalComponentIdx S → 𝔸(n; S).Opens := fun i ↦ (𝔸(n; S) ↘ S) ⁻¹ᵁ U i
  let hV : IsOpenCover V := hU.preimage (𝔸(n; S) ↘ S)
  have hm_triv : ∀ i : NormalComponentIdx S, LineBundleClass.pullback (V i).ι m = 1 := fun i ↦ by
    obtain ⟨_, _⟩ := isAffine_and_isIntegral_normalComponentOpen S i
    have hbij_i := bijective_pullbackHom_over_of_isAffine_of_isIntegral n (U i : Scheme.{u})
    have hleft_i : Function.LeftInverse
        (LineBundleClass.pullbackHom (zeroSection n (U i : Scheme.{u})))
        (LineBundleClass.pullbackHom (𝔸(n; (U i : Scheme.{u})) ↘ (U i : Scheme.{u}))) := fun a ↦ by
      simp [LineBundleClass.pullback_comp]
    have hinj_zero_i := (hleft_i.rightInverse_of_surjective hbij_i.2).injective
    have hzero_fn : ((U i).ι.appTop ∘ (0 : n → Γ(S, ⊤))) = (0 : n → Γ((U i : Scheme.{u}), ⊤)) :=
      funext fun _ ↦ map_zero (U i).ι.appTop.hom
    have hzero_map : zeroSection n (U i : Scheme.{u}) ≫ map n (U i).ι =
        (U i).ι ≫ zeroSection n S := by rw [zeroSection_def, zeroSection_def, ← coordSection_map,
          hzero_fn]
    have hmap_one : LineBundleClass.pullback (map n (U i).ι) m = 1 := hinj_zero_i <| by
      rw [LineBundleClass.pullbackHom_apply, map_one, LineBundleClass.pullback_comp, hzero_map,
        ← LineBundleClass.pullback_comp, hm_zero, LineBundleClass.pullback_one]
    rw [← preimageIso_hom_map_ι n (U i), ← LineBundleClass.pullback_comp, hmap_one,
      LineBundleClass.pullback_one]
  obtain ⟨c, hc⟩ := (mem_range_coverUnitCechH1ToPic_iff V hV).mpr hm_triv
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨h, hh⟩ := (bijective_unitOneCocycle_preimageHom_over n S U).2 g
  let a₀ : LineBundleClass S := coverUnitCechH1ToPic U hU (QuotientGroup.mk h)
  have ha₀_pb : LineBundleClass.pullback (𝔸(n; S) ↘ S) a₀ = m := by
    rw [pullback_coverUnitCechH1ToPic (𝔸(n; S) ↘ S) U hU hV, CoverUnitCechH1.preimageHom_apply,
      hh, hc]
  have ha₀_one : a₀ = 1 := by
    have h1 := congrArg (LineBundleClass.pullback (zeroSection n S)) ha₀_pb
    rwa [LineBundleClass.pullback_comp, zeroSection_over, LineBundleClass.pullback_id, hm_zero]
      at h1
  have hm_one : m = 1 := by rw [← ha₀_pb, ha₀_one, LineBundleClass.pullback_one]
  exact ⟨LineBundleClass.pullback (zeroSection n S) b,
    (LineBundleClass.pullbackHom_apply _ _).trans (mul_inv_eq_one.mp hm_one).symm⟩

/-- Canonical multiplicative group isomorphism `LineBundleClass S ≃* LineBundleClass 𝔸(n; S)` over
any locally Noetherian normal scheme `S` and arbitrary index type `n`. -/
noncomputable def picardMulEquiv : LineBundleClass S ≃* LineBundleClass 𝔸(n; S) where
  toFun := LineBundleClass.pullbackHom (𝔸(n; S) ↘ S)
  invFun := LineBundleClass.pullbackHom (zeroSection n S)
  left_inv a := by simp [LineBundleClass.pullback_comp]
  right_inv := Function.LeftInverse.rightInverse_of_surjective
    (fun a ↦ by simp [LineBundleClass.pullback_comp]) (bijective_pullbackHom_over n S).2
  map_mul' := map_mul _

/-- Explicit definition of `AlgebraicGeometry.AffineSpace.picardMulEquiv`. -/
theorem picardMulEquiv_def :
    (picardMulEquiv n S).toMonoidHom = LineBundleClass.pullbackHom (𝔸(n; S) ↘ S) := by rfl

/-- `picardMulEquiv n S` acts by pullback along `𝔸(n; S) ↘ S`. -/
@[simp, grind =] theorem picardMulEquiv_apply (a : LineBundleClass S) :
    picardMulEquiv n S a = LineBundleClass.pullback (𝔸(n; S) ↘ S) a :=
  LineBundleClass.pullbackHom_apply (𝔸(n; S) ↘ S) a

/-- `(picardMulEquiv n S).symm` acts by pullback along `zeroSection n S`. -/
@[simp, grind =] theorem picardMulEquiv_symm_apply (b : LineBundleClass 𝔸(n; S)) :
    (picardMulEquiv n S).symm b = LineBundleClass.pullback (zeroSection n S) b :=
  LineBundleClass.pullbackHom_apply (zeroSection n S) b

variable {n S} in
/-- Pulling back line-bundle classes along any `coordSection v` equals `(picardMulEquiv n S).symm`.
-/
theorem pullbackHom_coordSection_eq_symm (v : n → Γ(S, ⊤)) :
    LineBundleClass.pullbackHom (coordSection v) = (picardMulEquiv n S).symm.toMonoidHom := by
  ext b : 1; obtain ⟨a, rfl⟩ := (picardMulEquiv n S).surjective b
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, picardMulEquiv_apply,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, coordSection_over,
    LineBundleClass.pullback_id]

variable {n S} in
/-- On a locally Noetherian normal base `S`, line-bundle pullback along `coordSection v` is
independent of `v : n → Γ(S, ⊤)` and equals pullback along `zeroSection n S`. -/
@[simp] theorem pullback_coordSection_apply (v : n → Γ(S, ⊤)) (b : LineBundleClass 𝔸(n; S)) :
    LineBundleClass.pullback (coordSection v) b = LineBundleClass.pullback (zeroSection n S) b := by
  rw [← LineBundleClass.pullbackHom_apply, ← picardMulEquiv_symm_apply]
  exact DFunLike.congr_fun (pullbackHom_coordSection_eq_symm v) b

end GlobalHomotopy

section RelativeAndRigidified
variable {S : Scheme.{u}} (n : Type u) (T : Over S) [IsLocallyNoetherian T.left]
  [IsNormalScheme T.left]

/-- For any locally Noetherian normal `S`-scheme `T : Over S`, line-bundle pullback along
`pullback.fst T.hom (𝔸(n; S) ↘ S)` is surjective. -/
theorem surjective_pullbackHom_pullback_fst :
    Function.Surjective (LineBundleClass.pullbackHom (pullback.fst T.hom (𝔸(n; S) ↘ S))) := by
  intro b
  let e := (isPullback_map (n := n) T.hom).flip.isoPullback
  have he : e.hom ≫ pullback.fst T.hom (𝔸(n; S) ↘ S) = 𝔸(n; T.left) ↘ T.left :=
    (isPullback_map (n := n) T.hom).flip.isoPullback_hom_fst
  obtain ⟨a, ha⟩ := (bijective_pullbackHom_over n T.left).2 (LineBundleClass.pullback e.hom b)
  refine ⟨a, ?_⟩; rw [LineBundleClass.pullbackHom_apply]
  have h1 := congrArg (LineBundleClass.pullback e.inv) ha
  rwa [LineBundleClass.pullbackHom_apply, ← he, ← LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp e.inv, Iso.inv_hom_id, LineBundleClass.pullback_id,
    LineBundleClass.pullback_comp e.inv, Iso.inv_hom_id, LineBundleClass.pullback_id] at h1

/-- Vanishing of `Pic(T ×_S 𝔸(n; S)) / pr₁^* Pic(T)` on locally Noetherian normal `T : Over S`. -/
instance subsingleton_relativePicardQuotient :
    Subsingleton (LineBundleClass (pullback T.hom (𝔸(n; S) ↘ S)) ⧸
      (LineBundleClass.pullbackHom (pullback.fst T.hom (𝔸(n; S) ↘ S))).range) :=
  (MonoidHom.range_eq_top.mpr (surjective_pullbackHom_pullback_fst n T)) ▸
    QuotientGroup.subsingleton_quotient_top

/-- Vanishing of `(relativePicardPresheaf (𝔸(n; S) ↘ S)).obj (op T)` on normal Noetherian `T`. -/
instance subsingleton_relativePicardPresheaf_obj :
    Subsingleton ((relativePicardPresheaf (𝔸(n; S) ↘ S)).obj (Opposite.op T)) :=
  inferInstanceAs (Subsingleton (LineBundleClass (pullback T.hom (𝔸(n; S) ↘ S)) ⧸
    (LineBundleClass.pullbackHom (pullback.fst T.hom (𝔸(n; S) ↘ S))).range))

variable {n} in
/-- Triviality of line-bundle classes on `T ×_S 𝔸(n; S)` rigidified along `coordSection v`. -/
instance subsingleton_rigidifiedLineBundleClass_baseChangeSection (v : n → Γ(S, ⊤)) :
    Subsingleton (RigidifiedLineBundleClass
      (baseChangeSection (𝔸(n; S) ↘ S) (coordSection v) (coordSection_over v) T)) :=
  (ConcreteCategory.bijective_of_isIso ((rigidifiedPicardFunctorIso (𝔸(n; S) ↘ S) (coordSection v)
    (coordSection_over v)).app (Opposite.op T)).hom).1.subsingleton

/-- Triviality of line-bundle classes on `T ×_S 𝔸(n; S)` rigidified along `zeroSection n S`. -/
instance subsingleton_rigidifiedLineBundleClass_zeroSection :
    Subsingleton (RigidifiedLineBundleClass
      (baseChangeSection (𝔸(n; S) ↘ S) (zeroSection n S) (zeroSection_over n S) T)) :=
  (ConcreteCategory.bijective_of_isIso ((rigidifiedPicardFunctorIso (𝔸(n; S) ↘ S) (zeroSection n S)
    (zeroSection_over n S)).app (Opposite.op T)).hom).1.subsingleton

/-- Vanishing of `(rigidifiedPicardFunctor (𝔸(n; S) ↘ S) (zeroSection n S) _).obj (op T)`. -/
instance subsingleton_rigidifiedPicardFunctor_obj :
    Subsingleton ((rigidifiedPicardFunctor (𝔸(n; S) ↘ S) (zeroSection n S)
      (zeroSection_over n S)).obj (Opposite.op T)) :=
  inferInstanceAs (Subsingleton (RigidifiedLineBundleClass
    (baseChangeSection (𝔸(n; S) ↘ S) (zeroSection n S) (zeroSection_over n S) T)))

end RelativeAndRigidified

/-! ### Scheme-Level Non-Vacuity over $\mathbb{Z}[\sqrt{-5}]$ -/

section SqrtNegFiveSchemeWitnesses

private instance instIsNoetherianRingQuadraticAlgebraNegFive :
    IsNoetherianRing (QuadraticAlgebra ℤ (-5) 0) :=
  Algebra.FiniteType.isNoetherianRing ℤ (QuadraticAlgebra ℤ (-5) 0)

/-- `Spec (.of (QuadraticAlgebra ℤ (-5) 0))` is a Noetherian scheme. -/
instance instIsNoetherianSpecQuadNegFive :
    AlgebraicGeometry.IsNoetherian (Spec (.of (QuadraticAlgebra ℤ (-5) 0))) := inferInstance

/-- `Spec (.of (QuadraticAlgebra ℤ (-5) 0))` is a normal scheme. -/
instance instIsNormalSchemeSpecQuadNegFive :
    IsNormalScheme (Spec (.of (QuadraticAlgebra ℤ (-5) 0))) := inferInstance

/-- `Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))` is Noetherian. -/
instance instIsNoetherianSpecQuadNegFiveProd :
    AlgebraicGeometry.IsNoetherian
      (Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))) := inferInstance

/-- `Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))` is a normal scheme. -/
instance instIsNormalSchemeSpecQuadNegFiveProd :
    IsNormalScheme (Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))) := by
  let R := QuadraticAlgebra ℤ (-5) 0
  have : IsNormalScheme (Spec (.of R) ⨿ Spec (.of R)) :=
    IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦ by
      rcases (coprodOpenCover.{0, 0} (Spec (.of R)) (Spec (.of R))).exists_eq x with
        ⟨⟨⟩ | ⟨⟩, y, rfl⟩
      · exact ⟨Spec (.of R), Limits.coprod.inl, inferInstance, inferInstance, y, rfl⟩
      · exact ⟨Spec (.of R), Limits.coprod.inr, inferInstance, inferInstance, y, rfl⟩
  exact IsNormalScheme.of_isOpenImmersion (inv (coprodSpec R R))

/-- `Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))` is disconnected. -/
theorem not_connectedSpace_Spec_quadraticAlgebra_neg_five_prod :
    ¬ ConnectedSpace (Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))) := by
  intro hconn; let R := QuadraticAlgebra ℤ (-5) 0
  have : PreconnectedSpace (PrimeSpectrum (R × R)) := hconn.toPreconnectedSpace
  let h := PrimeSpectrum.primeSpectrumProdHomeo (R := R) (S := R)
  rcases isClopen_iff.mp ⟨h.symm.isClosed_image.mpr isClosed_range_inl,
    h.symm.isOpen_image.mpr isOpen_range_inl⟩ with h0 | huniv
  · exact Set.notMem_empty (h.symm (Sum.inl ⊥)) (h0 ▸ ⟨Sum.inl ⊥, ⟨⊥, rfl⟩, rfl⟩)
  · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := huniv.symm ▸ Set.mem_univ (h.symm (Sum.inr ⊥))
    exact Sum.inl_ne_inr (h.symm.injective hp)

/-- `Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0))` has nontrivial Picard
group. -/
noncomputable instance instNontrivialPicSpecQuadNegFiveProd : Nontrivial (LineBundleClass
    (Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0)))) := by
  let R := QuadraticAlgebra ℤ (-5) 0
  have : Nontrivial (LineBundleClass (Spec (.of R))) :=
    (specPicMulEquiv (.of R)).symm.toEquiv.nontrivial
  let i₁ : Spec (.of R) ⟶ Spec (.of (R × R)) := Spec.map (CommRingCat.ofHom (RingHom.fst R R))
  let π₁ : Spec (.of (R × R)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id R) (RingHom.id R)))
  have hret : i₁ ≫ π₁ = 𝟙 _ := by rw [← Spec.map_comp, ← Spec.map_id]; rfl
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (LineBundleClass (Spec (.of R)))
  refine ⟨⟨LineBundleClass.pullback π₁ x, LineBundleClass.pullback π₁ y, fun h ↦ hxy ?_⟩⟩
  have h' := congrArg (LineBundleClass.pullback i₁) h
  rwa [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hret,
    LineBundleClass.pullback_id, LineBundleClass.pullback_id] at h'

/-- `picardMulEquiv` transports nontriviality to `LineBundleClass 𝔸(n; Spec (ℤ[√-5] × ℤ[√-5]))`. -/
noncomputable instance instNontrivialPicAffineSpaceQuadNegFiveProd (n : Type) :
    Nontrivial (LineBundleClass
      𝔸(n; Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0)))) :=
  (picardMulEquiv n
    (Spec (.of (QuadraticAlgebra ℤ (-5) 0 × QuadraticAlgebra ℤ (-5) 0)))).symm.toEquiv.nontrivial

end SqrtNegFiveSchemeWitnesses
end AlgebraicGeometry.AffineSpace

end
