module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveCohomology

import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Theorem of the Cube for Products with a Smooth Proper Curve

This module proves the theorem of the cube for `C ×_K Y ×_K Z`, where `C` is a smooth proper
geometrically integral curve over an algebraically closed field `K`, `Y` is a proper geometrically
integral variety over `K`, and `Z` is a smooth proper geometrically integral variety over `K`.

## Main results

1. `exists_global_section_nonvanishing_along_section_curve_prod`: normalized Grauert local basis
   gluing on `C ×_K S` producing a global section nonvanishing along a constant section `i₁`.
2. `theoremOfTheCube_curve`: a line bundle `ℒ` on `C ×_K (Y ×_K Z)` trivial along the three slices
   `{x₀} × Y × Z`, `C × {y₀} × Z`, and `C × Y × {z₀}` is trivial.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Order
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TauCeti.AlgebraicGeometry.AbelianVariety

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

section CurveProdGrauert

/-- **Normalized Grauert section gluing on `C ×_K S`**: if `N` is an invertible sheaf on `C ×_K S`
trivialized along a constant section `i₁ : S ⟶ C ×_K S` with `h⁰(N_s) = 1` for all `s : S`, and
around every `s : S` there is a local section of `N` nonvanishing at `i₁ s`, then `N` admits a
global section nonvanishing along all of `i₁(S)`. -/
private lemma exists_global_section_nonvanishing_along_section_curve_prod {K : Type u} [Field K]
    {C S : Scheme.{u}} [Scheme.Over C (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    [IsIntegral S] [AlgebraicGeometry.IsNoetherian S]
    {x₁ : Spec (.of K) ⟶ C} (hx₁ : x₁ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (N : InvertibleSheaf (pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K))))
    (e₁ : (Scheme.Modules.pullback (pullback.lift ((S ↘ Spec (.of K)) ≫ x₁) (𝟙 S) (by
        rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp]))).obj N.obj ≅
      𝟙_ S.Modules)
    (hh0 : ∀ s : S,
      fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) N.obj 0 s = 1)
    (hloc : ∀ s : S, ∃ (V : S.Opens) (_ : s ∈ V)
      (τ : Γ(N.obj, (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) ⁻¹ᵁ V)),
      pullback.lift ((S ↘ Spec (.of K)) ≫ x₁) (𝟙 S) (by
        rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp]) s ∈
        N.obj.nonvanishingLocus τ) :
    ∃ t : Γ(N.obj, ⊤), ∀ s : S,
      pullback.lift ((S ↘ Spec (.of K)) ≫ x₁) (𝟙 S) (by
        rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp]) s ∈
        N.obj.nonvanishingLocus t := by
  let pS := pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))
  let i₁ : S ⟶ pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K)) :=
    pullback.lift ((S ↘ Spec (.of K)) ≫ x₁) (𝟙 S) (by
      rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp])
  have hi₁_pS : i₁ ≫ pS = 𝟙 S := pullback.lift_snd _ _ _
  have hle_i₁ (W : S.Opens) : W ≤ i₁ ⁻¹ᵁ (pS ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, hi₁_pS, Scheme.Hom.id_preimage]
  let eval₁ (W : S.Opens) (τ : Γ(N.obj, pS ⁻¹ᵁ W)) : Γ(S, W) :=
    e₁.hom.app W (i₁.pullbackSectionsLE N.obj (pS ⁻¹ᵁ W) W (hle_i₁ W) τ)
  have heval₁_smul (W : S.Opens) (r : Γ(S, W)) (τ : Γ(N.obj, pS ⁻¹ᵁ W)) :
      eval₁ W ((pS.app W r) • τ) = r * eval₁ W τ := by
    dsimp only [eval₁]
    rw [LinearMap.map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    change (i₁.appLE (pS ⁻¹ᵁ W) W (hle_i₁ W)).hom (pS.app W r) * _ = _
    congr 1
    have hcomp' : pS.app W ≫ i₁.appLE (pS ⁻¹ᵁ W) W (hle_i₁ W) = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appLE i₁ pS W W (by rw [Scheme.Hom.comp_preimage]; exact hle_i₁ W)]
      have h : ∀ (f : S ⟶ S) (_ : f = 𝟙 S) (he : W ≤ f ⁻¹ᵁ W), f.appLE W W he = 𝟙 _ := by
        rintro _ rfl he
        change 𝟙 _ ≫ S.presheaf.map (𝟙 (op W)) = 𝟙 _
        rw [Category.id_comp, S.presheaf.map_id]
      exact h (i₁ ≫ pS) hi₁_pS _
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom hcomp' r
  have heval₁_res {W' W : S.Opens} (h : W' ≤ W) (τ : Γ(N.obj, pS ⁻¹ᵁ W)) :
      eval₁ W' (N.obj.presheaf.map (homOfLE (pS.preimage_mono h)).op τ) =
        S.presheaf.map (homOfLE h).op (eval₁ W τ) := by
    dsimp only [eval₁]
    have h1 := i₁.pullbackSectionsLE_map N.obj (pS ⁻¹ᵁ W) W' (h.trans (hle_i₁ W))
      (homOfLE (pS.preimage_mono h)) (hle_i₁ W') τ
    have h2 : i₁.pullbackSectionsLE N.obj (pS ⁻¹ᵁ W) W' (h.trans (hle_i₁ W)) τ =
        ((Scheme.Modules.pullback i₁).obj N.obj).presheaf.map (homOfLE h).op
          (i₁.pullbackSectionsLE N.obj (pS ⁻¹ᵁ W) W (hle_i₁ W) τ) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    rw [h1, h2]
    exact e₁.hom.mapPresheaf.naturality_apply (homOfLE h).op _
  have heval₁_basic (W : S.Opens) (τ : Γ(N.obj, pS ⁻¹ᵁ W)) :
      S.basicOpen (eval₁ W τ) = W ⊓ i₁ ⁻¹ᵁ N.obj.nonvanishingLocus τ := by
    have h1 := Scheme.Modules.nonvanishingLocus_unit (X := S) (U := W) (eval₁ W τ)
    have h2 := Scheme.Modules.nonvanishingLocus_hom_app e₁
      (i₁.pullbackSectionsLE N.obj (pS ⁻¹ᵁ W) W (hle_i₁ W) τ)
    rw [← h1]
    exact h2.trans (Scheme.Modules.nonvanishingLocus_pullbackSectionsLE _ _ _ _ _ _)
  have hlocal (s : S) : ∃ (W : S.Opens) (_ : s ∈ W) (tW : Γ(N.obj, pS ⁻¹ᵁ W)),
      eval₁ W tW = 1 ∧
      ∀ (U : S.Opens) (_ : IsAffineOpen U) (hU : U ≤ W),
        Function.Bijective (fun r : Γ(S, U) ↦
          (pS.app U r) • N.obj.presheaf.map (homOfLE (pS.preimage_mono hU)).op tW) := by
    obtain ⟨V, hsV, -, f, hsf, sec, hbij_aff, -⟩ :=
      exists_grauert_local_basis_curve_prod N ⊤ (fun q _ ↦ hh0 q) (Opens.mem_top s)
    let W : S.Opens := S.basicOpen f
    let secW : Γ(N.obj, pS ⁻¹ᵁ W) :=
      N.obj.presheaf.map (homOfLE (pS.preimage_mono (S.basicOpen_le f))).op sec
    have hbasic_eq : S.basicOpen (eval₁ W secW) = W := by
      rw [heval₁_basic]
      refine le_antisymm inf_le_left (le_inf le_rfl fun q hqW ↦ ?_)
      obtain ⟨Vq, hqVq, τ, hτ_nv⟩ := hloc q
      obtain ⟨_, ⟨U, hUaff, rfl⟩, hqU, hUsub⟩ :=
        S.isBasis_affineOpens.exists_subset_of_mem_open (⟨hqVq, hqW⟩ : q ∈ (Vq ⊓ W : S.Opens))
          (Vq ⊓ W).isOpen
      have hUW : U ≤ W := fun x hx ↦ (hUsub hx).2
      have hUVq : U ≤ Vq := fun x hx ↦ (hUsub hx).1
      let τU : Γ(N.obj, pS ⁻¹ᵁ U) :=
        N.obj.presheaf.map (homOfLE (pS.preimage_mono hUVq)).op τ
      obtain ⟨r, hr⟩ := (hbij_aff U hUaff hUW).2 τU
      have hnv_τU : i₁ q ∈ N.obj.nonvanishingLocus τU := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact ⟨by
          change pS (i₁ q) ∈ U
          rw [TauCeti.AlgebraicGeometry.section_apply hi₁_pS]; exact hqU, hτ_nv⟩
      rw [← hr, Scheme.Modules.nonvanishingLocus_smul, Scheme.Modules.nonvanishingLocus_map]
        at hnv_τU
      change i₁ q ∈ N.obj.nonvanishingLocus secW
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact ⟨by
        change pS (i₁ q) ∈ W
        rw [TauCeti.AlgebraicGeometry.section_apply hi₁_pS]; exact hqW, hnv_τU.2.2⟩
    have hu : IsUnit (eval₁ W secW) := by
      have hu_res := S.toRingedSpace.isUnit_res_basicOpen (eval₁ W secW)
      have hres := hu_res.map (S.presheaf.map (homOfLE hbasic_eq.ge).op).hom
      have hid : (homOfLE (S.basicOpen_le (eval₁ W secW))).op ≫
          (homOfLE hbasic_eq.ge).op = 𝟙 (op W) := Subsingleton.elim _ _
      have hcomp : S.presheaf.map (homOfLE hbasic_eq.ge).op
          (S.presheaf.map (homOfLE (S.basicOpen_le (eval₁ W secW))).op (eval₁ W secW)) =
          eval₁ W secW := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hid,
          CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      exact hcomp ▸ hres
    let uInv : Γ(S, W) := (hu.unit⁻¹ : Γ(S, W)ˣ)
    let tW : Γ(N.obj, pS ⁻¹ᵁ W) := (pS.app W uInv) • secW
    have htW_eval : eval₁ W tW = 1 := by
      dsimp only [tW]
      rw [heval₁_smul]
      exact Units.inv_mul hu.unit
    refine ⟨W, hsf, tW, htW_eval, fun U hUaff hUW ↦ ?_⟩
    let uInvU : Γ(S, U) := S.presheaf.map (homOfLE hUW).op uInv
    have huInvU : IsUnit uInvU := (Units.isUnit hu.unit⁻¹).map (S.presheaf.map (homOfLE hUW).op).hom
    have hmul_bij : Function.Bijective (fun r : Γ(S, U) ↦ r * uInvU) :=
      ⟨fun a b hab ↦ huInvU.mul_right_cancel hab,
        fun b ↦ ⟨b * (huInvU.unit⁻¹ : Γ(S, U)ˣ), by
          dsimp only
          rw [mul_assoc]
          trans b * ((huInvU.unit⁻¹ : Γ(S, U)ˣ) * (huInvU.unit : Γ(S, U)ˣ))
          · rw [huInvU.unit_spec]
          · rw [Units.inv_mul, mul_one]⟩⟩
    have hfun_eq : (fun r : Γ(S, U) ↦
        (pS.app U r) • N.obj.presheaf.map (homOfLE (pS.preimage_mono hUW)).op tW) =
        (fun r : Γ(S, U) ↦ (pS.app U r) • N.obj.presheaf.map
          (homOfLE (pS.preimage_mono (hUW.trans (S.basicOpen_le f)))).op sec) ∘
        (fun r : Γ(S, U) ↦ r * uInvU) := by
      funext r
      dsimp only [Function.comp_apply, tW, secW]
      rw [Scheme.Modules.map_smul, map_mul, mul_smul]
      congr 1
      have hnat : (pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K))).presheaf.map
            (homOfLE (pS.preimage_mono hUW)).op (pS.app W uInv) = pS.app U uInvU := by
        have h := (ConcreteCategory.congr_hom (pS.naturality (homOfLE hUW).op) uInv).symm
        simp only [ConcreteCategory.comp_apply] at h
        rwa [Subsingleton.elim ((Opens.map pS.base).map (homOfLE hUW).op.unop).op
          (homOfLE (pS.preimage_mono hUW)).op] at h
      rw [hnat]
      congr 1
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      rfl
    rw [hfun_eq]
    exact (hbij_aff U hUaff hUW).comp hmul_bij
  choose W hsW tW htW_eval htW_bij using hlocal
  let X_CS : Scheme.{u} := pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K))
  let F : TopCat.Sheaf AddCommGrpCat X_CS := ⟨N.obj.presheaf, N.obj.isSheaf⟩
  have hcompat : TopCat.Presheaf.IsCompatible N.obj.presheaf (fun s ↦ pS ⁻¹ᵁ W s) tW := by
    intro s₁ s₂
    refine TopCat.Presheaf.section_ext F _ _ _ fun x hx ↦ ?_
    have hpx : pS x ∈ W s₁ ⊓ W s₂ := hx
    obtain ⟨_, ⟨U, hUaff, rfl⟩, hpxU, hUsub⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (hpx : pS x ∈ (W s₁ ⊓ W s₂ : S.Opens))
        (W s₁ ⊓ W s₂).isOpen
    have hU1 : U ≤ W s₁ := fun y hy ↦ (hUsub hy).1
    have hU2 : U ≤ W s₂ := fun y hy ↦ (hUsub hy).2
    obtain ⟨r, hr⟩ := (htW_bij s₁ U hUaff hU1).2
      (N.obj.presheaf.map (homOfLE (pS.preimage_mono hU2)).op (tW s₂))
    have hr1 : r = 1 := by
      have h1 := congrArg (eval₁ U) hr
      dsimp only at h1
      rw [heval₁_smul, heval₁_res hU1, heval₁_res hU2, htW_eval s₁, htW_eval s₂] at h1
      simpa only [map_one, mul_one] using h1
    dsimp only at hr
    rw [hr1, map_one, one_smul] at hr
    have h1 := N.obj.presheaf.germ_res_apply (homOfLE (pS.preimage_mono hU1)) x hpxU (tW s₁)
    have h2 := N.obj.presheaf.germ_res_apply (homOfLE (pS.preimage_mono hU2)) x hpxU (tW s₂)
    have h3 := N.obj.presheaf.germ_res_apply
      (Opens.infLELeft (pS ⁻¹ᵁ W s₁) (pS ⁻¹ᵁ W s₂)) x hx (tW s₁)
    have h4 := N.obj.presheaf.germ_res_apply
      (Opens.infLERight (pS ⁻¹ᵁ W s₁) (pS ⁻¹ᵁ W s₂)) x hx (tW s₂)
    change N.obj.presheaf.germ _ x hx _ = N.obj.presheaf.germ _ x hx _
    rw [h3, h4, ← h1, ← h2]
    exact congrArg (N.obj.presheaf.germ (pS ⁻¹ᵁ U) x hpxU) hr
  obtain ⟨t0, ht_res, -⟩ := F.existsUnique_gluing' (fun s ↦ pS ⁻¹ᵁ W s) (pS ⁻¹ᵁ ⊤)
    (fun s ↦ homOfLE (pS.preimage_mono le_top))
    (fun x _ ↦ Opens.mem_iSup.mpr ⟨pS x, hsW (pS x)⟩) tW hcompat
  let t0' : Γ(N.obj, pS ⁻¹ᵁ ⊤) := t0
  let t : Γ(N.obj, ⊤) :=
    N.obj.presheaf.map (homOfLE (by simp : (⊤ : X_CS.Opens) ≤ pS ⁻¹ᵁ ⊤)).op t0'
  refine ⟨t, fun s ↦ ?_⟩
  have h1 : eval₁ ⊤ t0' = 1 := by
    refine TopCat.Presheaf.section_ext S.sheaf ⊤ _ _ fun q _ ↦ ?_
    have hq : S.presheaf.map (homOfLE (le_top : W q ≤ ⊤)).op (eval₁ ⊤ t0') =
        S.presheaf.map (homOfLE (le_top : W q ≤ ⊤)).op 1 := by
      rw [← heval₁_res le_top t0', map_one]
      have htop : N.obj.presheaf.map (homOfLE (pS.preimage_mono (le_top : W q ≤ ⊤))).op t0' =
          tW q := ht_res q
      rw [htop, htW_eval q]
    change S.presheaf.germ ⊤ q (Opens.mem_top q) _ = S.presheaf.germ ⊤ q (Opens.mem_top q) _
    rw [← S.presheaf.germ_res_apply (homOfLE (le_top : W q ≤ ⊤)) q (hsW q),
      ← S.presheaf.germ_res_apply (homOfLE (le_top : W q ≤ ⊤)) q (hsW q)]
    exact congrArg (S.presheaf.germ (W q) q (hsW q)) hq
  have htop_nv : S.basicOpen (eval₁ ⊤ t0') = ⊤ := by
    rw [h1, S.basicOpen_one]
  rw [heval₁_basic, top_inf_eq] at htop_nv
  have hs0 : i₁ s ∈ N.obj.nonvanishingLocus t0' :=
    (htop_nv.symm ▸ Opens.mem_top s : s ∈ i₁ ⁻¹ᵁ N.obj.nonvanishingLocus t0')
  dsimp only [t]
  rw [Scheme.Modules.nonvanishingLocus_map]
  exact ⟨Opens.mem_top _, hs0⟩

end CurveProdGrauert

/-! ### 4. Theorem of the Cube for `C ×_K Y ×_K Z` -/

section TheoremOfTheCubeCurve

/-- **Theorem of the cube for products with a smooth proper curve**: let `C` be a smooth proper
geometrically integral curve over an algebraically closed field `K` with a `K`-rational point `x₀`,
`Y` a proper geometrically integral `K`-scheme with a `K`-rational point `y₀`, and `Z` a smooth
proper geometrically integral `K`-scheme with a `K`-rational point `z₀`. Any line bundle on
`C ×_K (Y ×_K Z)` whose pullbacks to `{x₀} × Y × Z`, `C × {y₀} × Z`, and `C × Y × {z₀}` are
trivial is itself trivial. -/
theorem theoremOfTheCube_curve {K : Type u} [Field K] [IsAlgClosed K]
    {C Y Z : Scheme.{u}}
    [Scheme.Over C (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [GeometricallyIntegral (Y ↘ Spec (.of K))]
    [IsProper (Z ↘ Spec (.of K))] [Smooth (Z ↘ Spec (.of K))]
    [GeometricallyIntegral (Z ↘ Spec (.of K))]
    {x₀ : Spec (.of K) ⟶ C} (hx₀ : x₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    {y₀ : Spec (.of K) ⟶ Y} (hy₀ : y₀ ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    {z₀ : Spec (.of K) ⟶ Z} (hz₀ : z₀ ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (ℒ : LineBundleClass (pullback (C ↘ Spec (.of K))
      (pullback.fst (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) ≫ (Y ↘ Spec (.of K)))))
    (hℒx₀ : LineBundleClass.pullback
      (pullback.lift
        ((pullback.fst (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) ≫ (Y ↘ Spec (.of K))) ≫ x₀)
        (𝟙 (pullback (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K))))
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ℒ = 1)
    (hℒy₀ : LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
        (C ↘ Spec (.of K))
        (pullback.fst (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) ≫ (Y ↘ Spec (.of K)))
        (𝟙 C)
        (pullback.lift ((Z ↘ Spec (.of K)) ≫ y₀) (𝟙 Z)
          (by rw [Category.assoc, hy₀, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp)
        (by rw [Category.comp_id, ← Category.assoc, pullback.lift_fst, Category.assoc, hy₀,
          Category.comp_id])) ℒ = 1)
    (hℒz₀ : LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) (Y ↘ Spec (.of K))
        (C ↘ Spec (.of K))
        (pullback.fst (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K)) ≫ (Y ↘ Spec (.of K)))
        (𝟙 C)
        (pullback.lift (𝟙 Y) ((Y ↘ Spec (.of K)) ≫ z₀)
          (by rw [Category.assoc, hz₀, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp)
        (by rw [Category.comp_id, ← Category.assoc, pullback.lift_fst, Category.id_comp])) ℒ = 1) :
    ℒ = 1 := by
  let T := pullback (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K))
  let pY : T ⟶ Y := pullback.fst (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K))
  let pZ_T : T ⟶ Z := pullback.snd (Y ↘ Spec (.of K)) (Z ↘ Spec (.of K))
  let _ : T.Over (Spec (.of K)) := ⟨pY ≫ (Y ↘ Spec (.of K))⟩
  have hT_eq : (T ↘ Spec (.of K)) = pY ≫ (Y ↘ Spec (.of K)) := rfl
  let P := pullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
  let pC : P ⟶ C := pullback.fst (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
  let pT : P ⟶ T := pullback.snd (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of K))
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton (Z ↘ Spec (.of K))
  have : AlgebraicGeometry.IsNoetherian Y := by
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
    have : CompactSpace Y := (quasiCompact_iff_compactSpace (Y ↘ Spec (.of K))).mp inferInstance
    exact {}
  have : AlgebraicGeometry.IsNoetherian Z := by
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of K))
    have : CompactSpace Z := (quasiCompact_iff_compactSpace (Z ↘ Spec (.of K))).mp inferInstance
    exact {}
  have : IsIntegral T := inferInstance
  have : AlgebraicGeometry.IsNoetherian T := by
    have : IsProper pY := inferInstance
    have : IsProper (T ↘ Spec (.of K)) := by rw [hT_eq]; infer_instance
    have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of K))
    have : CompactSpace T := (quasiCompact_iff_compactSpace (T ↘ Spec (.of K))).mp inferInstance
    exact {}
  have : AlgebraicGeometry.IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have : IsRegular C := by
    rw [← Scheme.regularLocus_eq_univ_iff]
    exact Set.eq_univ_of_forall fun x ↦ Scheme.mem_regularLocus.mpr inferInstance
  -- Step 1: Nonspecial degree-`g` line bundle `M₀` on `C` and point `x₁` outside `V(s₀)`.
  obtain ⟨M₀, s₀, x₁, hx₁, hx₁_nv, hM₀_0, hM₀_1, hM₀_fin0, hM₀_fin1⟩ :=
    exists_nonspecial_lineBundle_and_point (K := K) C
  let ℒP : LineBundleClass P := ℒ
  have hℒx₀P : LineBundleClass.pullback
      (pullback.lift ((T ↘ Spec (.of K)) ≫ x₀) (𝟙 T)
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ℒP = 1 := hℒx₀
  have hℒy₀P : LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
        (𝟙 C)
        (pullback.lift ((Z ↘ Spec (.of K)) ≫ y₀) (𝟙 Z)
          (by rw [Category.assoc, hy₀, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp)
        (by
          conv_lhs => rw [Category.comp_id]
          change _ = pullback.lift _ _ _ ≫ pY ≫ (Y ↘ Spec (.of K))
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, hy₀, Category.comp_id]))
      ℒP = 1 := hℒy₀
  have hℒz₀P : LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) (Y ↘ Spec (.of K)) (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
        (𝟙 C)
        (pullback.lift (𝟙 Y) ((Y ↘ Spec (.of K)) ≫ z₀)
          (by rw [Category.assoc, hz₀, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp)
        (by
          conv_lhs => rw [Category.comp_id]
          change _ = pullback.lift _ _ _ ≫ pY ≫ (Y ↘ Spec (.of K))
          rw [← Category.assoc, pullback.lift_fst, Category.id_comp]))
      ℒP = 1 := hℒz₀
  obtain ⟨M_tot, hM_tot⟩ := LineBundleClass.mk_surjective
    (ℒP * LineBundleClass.pullback pC (LineBundleClass.mk M₀))
  -- Step 2: Open loci `W_T = {h¹ = 0}` and `W'_T ⊆ W_T` on `T`.
  have ⟨hχ_const, hW_T_open⟩ := isConst_chi_and_isOpen_h1_zero_curve_prod (C := C) (S := T) M_tot
  let W_T : T.Opens := ⟨{t : T | fiberHDim pT M_tot.obj 1 t = 0}, hW_T_open⟩
  let σ₁ : T ⟶ P := pullback.lift ((T ↘ Spec (.of K)) ≫ x₁) (𝟙 T) (by
    rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp])
  have hσ₁_pT : σ₁ ≫ pT = 𝟙 T := pullback.lift_snd _ _ _
  have hσ₁_pC : σ₁ ≫ pC = (T ↘ Spec (.of K)) ≫ x₁ := pullback.lift_fst _ _ _
  let j_y (y : Spec (.of K) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) : Z ⟶ T :=
    pullback.lift ((Z ↘ Spec (.of K)) ≫ y) (𝟙 Z) (by
      rw [Category.assoc, hy, Category.comp_id, Category.id_comp])
  let ι_y (y : Spec (.of K) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
      pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) ⟶ P :=
    pullback.map (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
      (𝟙 C) (j_y y hy) (𝟙 (Spec (.of K))) (by simp)
      (by
        rw [Category.comp_id, hT_eq, ← Category.assoc]
        dsimp only [j_y]
        rw [pullback.lift_fst, Category.assoc, hy, Category.comp_id])
  have hι_y_pC (y : Spec (.of K) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
      ι_y y hy ≫ pC = pullback.fst (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) := by
    simp [ι_y, pC]
  have hι_y_pT (y : Spec (.of K) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
      ι_y y hy ≫ pT = pullback.snd (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) ≫ j_y y hy := by
    simp [ι_y, pT]
  -- Fibre of `M_tot` at any `t` in the slice `{y₀} × Z` is isomorphic to `M₀ ⊗_K κ(t)`.
  have hfib_y₀ (t : T) (ht : pY t = y₀ (IsLocalRing.closedPoint K)) :
      fiberHDim pT M_tot.obj 0 t = 1 ∧
      fiberHDim pT M_tot.obj 1 t = 0 ∧
      ∃ (τ : Γ((Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj, ⊤))
        (w : pT.fiber t), pT.fiberι t w = σ₁ t ∧
        w ∈ ((Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj).nonvanishingLocus τ := by
    obtain ⟨z, hz⟩ := exists_slice_apply_eq_of_fst_eq (Y := Z) hy₀ ht
    have hpb_C : IsPullback (pT.fiberι t ≫ pC) (pT.fiberToSpecResidueField t)
        (C ↘ Spec (.of K)) (T.fromSpecResidueField t ≫ (T ↘ Spec (.of K))) :=
      (IsPullback.of_hasPullback pT (T.fromSpecResidueField t)).paste_horiz
        (IsPullback.of_hasPullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)))
    have htriv_L : LineBundleClass.pullback (pT.fiberι t) ℒP = 1 := by
      have he_pb : IsPullback (ι_y y₀ hy₀) (pullback.snd (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)))
          pT (j_y y₀ hy₀) := by
        refine IsPullback.of_right (h₁₂ := pC) ?_ (hι_y_pT y₀ hy₀)
          (IsPullback.of_hasPullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        have hcomp : j_y y₀ hy₀ ≫ (T ↘ Spec (.of K)) = (Z ↘ Spec (.of K)) := by
          rw [hT_eq, ← Category.assoc]
          dsimp only [j_y]
          rw [pullback.lift_fst, Category.assoc, hy₀, Category.comp_id]
        simpa only [hι_y_pC y₀ hy₀, hcomp] using
          IsPullback.of_hasPullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
      have hj_pZ : j_y y₀ hy₀ ≫ pZ_T = 𝟙 Z := pullback.lift_snd _ _ _
      have hj_iso : IsIso ((j_y y₀ hy₀).residueFieldMap z) :=
        TauCeti.AlgebraicGeometry.isIso_residueFieldMap_section hj_pZ z
      let e_res : T.residueField t ≅ Z.residueField z :=
        (T.residueFieldCongr hz.symm).trans (asIso ((j_y y₀ hy₀).residueFieldMap z))
      let g_z : Spec (T.residueField t) ⟶ Z :=
        Spec.map e_res.inv ≫ Z.fromSpecResidueField z
      have hg_z : g_z ≫ j_y y₀ hy₀ = T.fromSpecResidueField t := by
        dsimp only [g_z]
        rw [Category.assoc,
          ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (j_y y₀ hy₀) z,
          ← Spec.map_comp_assoc]
        have h1 : (j_y y₀ hy₀).residueFieldMap z ≫ e_res.inv =
            (T.residueFieldCongr hz.symm).inv := by
          dsimp only [e_res]
          rw [Iso.trans_inv, ← Category.assoc]
          change (asIso ((j_y y₀ hy₀).residueFieldMap z)).hom ≫
            (asIso ((j_y y₀ hy₀).residueFieldMap z)).inv ≫ _ = _
          rw [Iso.hom_inv_id_assoc]
        rw [h1, Scheme.residueFieldCongr_inv]
        exact Scheme.residueFieldCongr_fromSpecResidueField hz
      let lift_z : pT.fiber t ⟶ pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) :=
        he_pb.lift (pT.fiberι t) (pT.fiberToSpecResidueField t ≫ g_z)
          (by rw [Category.assoc, hg_z]; exact pullback.condition)
      have hlift_comp : lift_z ≫ ι_y y₀ hy₀ = pT.fiberι t := he_pb.lift_fst _ _ _
      rw [← hlift_comp, ← LineBundleClass.pullback_comp, hℒy₀P, LineBundleClass.pullback_one]
    have hM_iso_eq : LineBundleClass.pullback (pT.fiberι t) (LineBundleClass.mk M_tot) =
        LineBundleClass.pullback (pT.fiberι t ≫ pC) (LineBundleClass.mk M₀) := by
      rw [hM_tot, LineBundleClass.pullback_mul, htriv_L, one_mul, LineBundleClass.pullback_comp]
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff] at hM_iso_eq
    obtain ⟨eM⟩ := hM_iso_eq
    let _ : Algebra K (T.residueField t) :=
      ((T.fromSpecResidueField t ≫ (T ↘ Spec (.of K))).appTop ≫
        (Scheme.ΓSpecIso (T.residueField t)).hom).hom.comp
        ((Scheme.ΓSpecIso (.of K)).inv.hom) |>.toAlgebra
    have hspec_K : T.fromSpecResidueField t ≫ (T ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (T.residueField t))) := by
      let g := T.fromSpecResidueField t ≫ (T ↘ Spec (.of K))
      have hg : Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫
          (Scheme.ΓSpecIso (T.residueField t)).hom) = g := by
        rw [Spec.map_comp, Spec.map_comp, Category.assoc]
        have hto : Spec.map (Scheme.ΓSpecIso (T.residueField t)).hom =
            Scheme.toSpecΓ (Spec (T.residueField t)) := by
          rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (T.residueField t)).inv),
            ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, toSpecΓ_SpecMap_ΓSpecIso_inv]
        rw [hto, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
      change g = _
      rw [← hg]
      rfl
    have hpb_K : IsPullback (pT.fiberι t ≫ pC) (pT.fiberToSpecResidueField t)
        (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K (T.residueField t)))) :=
      hspec_K ▸ hpb_C
    let _ : (pT.fiber t).Over (Spec (T.residueField t)) := ⟨pT.fiberToSpecResidueField t⟩
    have : CompactSpace C := (quasiCompact_iff_compactSpace (C ↘ Spec (.of K))).mp inferInstance
    have : Scheme.IsSeparated C := ⟨by
      have : IsSeparated ((C ↘ Spec (.of K)) ≫ terminal.from _) := inferInstance
      rwa [terminal.comp_from] at this⟩
    let eM' : (Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj ≅
        (Scheme.Modules.pullback (pT.fiberι t ≫ pC)).obj M₀.obj := eM
    have hdim0 : fiberHDim pT M_tot.obj 0 t = 1 := by
      rw [fiberHDim_eq, Scheme.Modules.finrank_cohomology_congr (T.residueField t) eM' 0,
        finrank_cohomology_pullback_eq_of_isPullback hpb_K M₀.obj 0, hM₀_0]
    have hdim1 : fiberHDim pT M_tot.obj 1 t = 0 := by
      rw [fiberHDim_eq, Scheme.Modules.finrank_cohomology_congr (T.residueField t) eM' 1,
        finrank_cohomology_pullback_eq_of_isPullback hpb_K M₀.obj 1, hM₀_1]
    let τ : Γ((Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj, ⊤) :=
      eM'.symm.hom.app ⊤
        ((pT.fiberι t ≫ pC).pullbackSectionsLE M₀.obj ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) s₀)
    have hmem_range : σ₁ t ∈ Set.range (pT.fiberι t) := by
      rw [pT.range_fiberι t]
      exact TauCeti.AlgebraicGeometry.section_apply hσ₁_pT t
    obtain ⟨w, hw⟩ := hmem_range
    have hτ_nv :
        w ∈ ((Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj).nonvanishingLocus τ := by
      dsimp only [τ]
      rw [Scheme.Modules.nonvanishingLocus_hom_app eM'.symm,
        Scheme.Modules.nonvanishingLocus_pullbackSectionsLE]
      refine ⟨Opens.mem_top _, ?_⟩
      change (pT.fiberι t ≫ pC) w ∈ M₀.obj.nonvanishingLocus s₀
      change pC (pT.fiberι t w) ∈ M₀.obj.nonvanishingLocus s₀
      rw [hw]
      change (σ₁ ≫ pC) t ∈ M₀.obj.nonvanishingLocus s₀
      rw [hσ₁_pC]
      change x₁ ((T ↘ Spec (.of K)) t) ∈ M₀.obj.nonvanishingLocus s₀
      have hpt : (T ↘ Spec (.of K)) t = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rwa [hpt]
    exact ⟨hdim0, hdim1, τ, w, hw, hτ_nv⟩
  -- Every point of `W_T` has `h⁰ = 1`.
  let t₀ : T := j_y y₀ hy₀ (z₀ (IsLocalRing.closedPoint K))
  have ht₀_pY : pY t₀ = y₀ (IsLocalRing.closedPoint K) := by
    change (j_y y₀ hy₀ ≫ pY) (z₀ (IsLocalRing.closedPoint K)) = _
    dsimp only [j_y, pY]
    rw [pullback.lift_fst]
    change y₀ ((Z ↘ Spec (.of K)) (z₀ (IsLocalRing.closedPoint K))) = _
    congr 1
    exact Subsingleton.elim _ _
  have hχ_one (t : T) :
      ((fiberHDim pT M_tot.obj 0 t : ℤ) - fiberHDim pT M_tot.obj 1 t) = 1 := by
    rw [hχ_const t t₀]
    obtain ⟨h0_t₀, h1_t₀, -⟩ := hfib_y₀ t₀ ht₀_pY
    rw [h0_t₀, h1_t₀]
    rfl
  have hW_T_h0 (t : T) (ht : t ∈ W_T) : fiberHDim pT M_tot.obj 0 t = 1 := by
    have h1 := hχ_one t
    have h0 : fiberHDim pT M_tot.obj 1 t = 0 := ht
    omega
  -- Define `W'_T ⊆ W_T` directly by existence of a local section nonvanishing at `σ₁ t`.
  let W'_T_set : Set T :=
    {t : T | t ∈ W_T ∧ ∃ (V : T.Opens) (_ : t ∈ V) (τ : Γ(M_tot.obj, pT ⁻¹ᵁ V)),
      σ₁ t ∈ M_tot.obj.nonvanishingLocus τ}
  have hW'_T_open : IsOpen W'_T_set := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨htW, V, htV, τ, hτ_nv⟩
    let U : Set T := (W_T : Set T) ∩ (V : Set T) ∩ σ₁ ⁻¹' (M_tot.obj.nonvanishingLocus τ : Set P)
    have hU_open : IsOpen U :=
      (W_T.isOpen.inter V.isOpen).inter
        (σ₁.continuous.isOpen_preimage _ (M_tot.obj.nonvanishingLocus τ).isOpen)
    refine Filter.mem_of_superset (hU_open.mem_nhds ⟨⟨htW, htV⟩, hτ_nv⟩) ?_
    rintro u ⟨⟨huW, huV⟩, hu_nv⟩
    exact ⟨huW, V, huV, τ, hu_nv⟩
  -- Show `{y₀} × Z ⊆ W'_T`.
  have hy₀_sub_W' (t : T) (ht : pY t = y₀ (IsLocalRing.closedPoint K)) : t ∈ W'_T_set := by
    obtain ⟨-, hdim1, τ_fib, w, hw, hτ_fib⟩ := hfib_y₀ t ht
    have htW : t ∈ W_T := hdim1
    obtain ⟨V, htV, -, f, htf, sec, -, hbij_fib⟩ :=
      exists_grauert_local_basis_curve_prod M_tot W_T hW_T_h0 htW
    obtain ⟨r, hr⟩ := (hbij_fib t htf).2 τ_fib
    dsimp only at hr
    have hsec_nv : σ₁ t ∈ M_tot.obj.nonvanishingLocus sec := by
      have hle_fib : (⊤ : (pT.fiber t).Opens) ≤ pT.fiberι t ⁻¹ᵁ (pT ⁻¹ᵁ V.1) := by
        intro u _
        have hu : pT (pT.fiberι t u) = t :=
          (Set.ext_iff.mp (pT.range_fiberι t) _).mp (Set.mem_range_self u)
        change pT (pT.fiberι t u) ∈ V.1
        rw [hu]
        exact htV
      let sec_fib : Γ(((Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj), ⊤) :=
        (pT.fiberι t).pullbackSectionsLE M_tot.obj (pT ⁻¹ᵁ V.1) ⊤ hle_fib sec
      have hr' :
          (((pT.fiber t).baseRingToStructurePresheaf (T.residueField t)).app (op ⊤) r) •
            sec_fib = τ_fib := hr
      have h1 : w ∈ ((Scheme.Modules.pullback (pT.fiberι t)).obj M_tot.obj).nonvanishingLocus
          ((((pT.fiber t).baseRingToStructurePresheaf (T.residueField t)).app (op ⊤) r) •
            sec_fib) := by
        rwa [hr']
      rw [Scheme.Modules.nonvanishingLocus_smul] at h1
      have h2 := h1.2
      dsimp only [sec_fib] at h2
      rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE] at h2
      have h3 := h2.2
      change pT.fiberι t w ∈ M_tot.obj.nonvanishingLocus sec at h3
      rwa [hw] at h3
    exact ⟨htW, V.1, htV, sec, hsec_nv⟩
  -- Step 3: Project `(W'_T)ᶜ` to `Y` along proper `pY : T ⟶ Y` to get nonempty open `U'_Y ⊆ Y`.
  have hpY_closed : IsClosedMap pY := by
    have : IsProper pY := inferInstance
    exact pY.isClosedMap
  let U'_Y : Y.Opens := ⟨(pY '' W'_T_setᶜ)ᶜ, (hpY_closed _ hW'_T_open.isClosed_compl).isOpen_compl⟩
  have hy₀_mem_U' : y₀ (IsLocalRing.closedPoint K) ∈ U'_Y := by
    rintro ⟨t, ht_not, ht_eq⟩
    exact ht_not (hy₀_sub_W' t ht_eq)
  -- Step 4: For every `K`-rational point `y ∈ U'_Y`, prove `ℒ_y = 1` on `C ×_K Z`.
  have hslice_triv (y : Spec (.of K) ⟶ Y) (hy : y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
      (hyU : y (IsLocalRing.closedPoint K) ∈ U'_Y) :
      LineBundleClass.pullback (ι_y y hy) ℒP = 1 := by
    let pC' := pullback.fst (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
    let pZ' := pullback.snd (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
    let i₁' : Z ⟶ pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) :=
      pullback.lift ((Z ↘ Spec (.of K)) ≫ x₁) (𝟙 Z) (by
        rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp])
    have hi₁'_pZ : i₁' ≫ pZ' = 𝟙 Z := pullback.lift_snd _ _ _
    let M_y : InvertibleSheaf (pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))) :=
      (InvertibleSheaf.pullback (ι_y y hy)).obj M_tot
    let B_y : InvertibleSheaf Z := (InvertibleSheaf.pullback i₁').obj M_y
    let N_y : InvertibleSheaf (pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))) :=
      M_y.tensorProduct ((InvertibleSheaf.pullback pZ').obj (InvertibleSheaf.dual B_y))
    have hBy_pb_dual :
        LineBundleClass.mk ((InvertibleSheaf.pullback pZ').obj (InvertibleSheaf.dual B_y)) =
          LineBundleClass.pullback pZ' (LineBundleClass.mk B_y)⁻¹ := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk]
    have hNy_class : LineBundleClass.mk N_y =
        LineBundleClass.pullback (ι_y y hy) ℒP *
          LineBundleClass.pullback pC' (LineBundleClass.mk M₀) *
          LineBundleClass.pullback pZ' (LineBundleClass.mk B_y)⁻¹ := by
      dsimp only [N_y]
      rw [LineBundleClass.mk_tensorProduct, hBy_pb_dual]
      dsimp only [M_y]
      rw [← LineBundleClass.pullback_mk, hM_tot, LineBundleClass.pullback_mul,
        LineBundleClass.pullback_comp, hι_y_pC y hy]
    have hNy_i₁_triv : LineBundleClass.pullback i₁' (LineBundleClass.mk N_y) = 1 := by
      dsimp only [N_y]
      rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, hBy_pb_dual,
        LineBundleClass.pullback_comp, hi₁'_pZ, LineBundleClass.pullback_id]
      dsimp only [B_y]
      rw [← LineBundleClass.pullback_mk i₁' M_y]
      exact mul_inv_cancel _
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff] at hNy_i₁_triv
    obtain ⟨e₁⟩ := hNy_i₁_triv
    -- Show `j_y z ∈ W'_T` for every `z : Z`.
    have hj_mem (z : Z) : j_y y hy z ∈ W'_T_set := by
      by_contra hnot
      refine hyU ⟨j_y y hy z, hnot, ?_⟩
      change (j_y y hy ≫ pY) z = y (IsLocalRing.closedPoint K)
      dsimp only [j_y, pY]
      rw [pullback.lift_fst]
      change y ((Z ↘ Spec (.of K)) z) = y (IsLocalRing.closedPoint K)
      congr 1
      exact Subsingleton.elim _ _
    -- Fibre cohomology `h⁰((N_y)_z) = 1` for every `z : Z`.
    have hNy_h0 (z : Z) : fiberHDim pZ' N_y.obj 0 z = 1 := by
      rw [fiberHDim_eq]
      have hNy_fib : LineBundleClass.pullback (pZ'.fiberι z) (LineBundleClass.mk N_y) =
          LineBundleClass.pullback (pZ'.fiberι z) (LineBundleClass.mk M_y) := by
        dsimp only [N_y]
        rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, hBy_pb_dual,
          LineBundleClass.pullback_comp, Scheme.Hom.fiber_fac, ← LineBundleClass.pullback_comp,
          Subsingleton.elim (LineBundleClass.pullback (Z.fromSpecResidueField z) _) (1 : _),
          LineBundleClass.pullback_one, mul_one]
      rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
        LineBundleClass.mk_eq_mk_iff] at hNy_fib
      obtain ⟨eN⟩ := hNy_fib
      let eN' : (Scheme.Modules.pullback (pZ'.fiberι z)).obj N_y.obj ≅
          (Scheme.Modules.pullback (pZ'.fiberι z)).obj M_y.obj := eN
      rw [Scheme.Modules.finrank_cohomology_congr (Z.residueField z) eN' 0]
      have hj_pZ : j_y y hy ≫ pZ_T = 𝟙 Z := pullback.lift_snd _ _ _
      have : IsIso ((j_y y hy).residueFieldMap z) :=
        TauCeti.AlgebraicGeometry.isIso_residueFieldMap_section hj_pZ z
      let e_res : T.residueField (j_y y hy z) ≅ Z.residueField z :=
        asIso ((j_y y hy).residueFieldMap z)
      let _ : Algebra (T.residueField (j_y y hy z)) (Z.residueField z) :=
        e_res.hom.hom.toAlgebra
      have he_pb : IsPullback (ι_y y hy) pZ' pT (j_y y hy) := by
        refine IsPullback.of_right (h₁₂ := pC) ?_ (hι_y_pT y hy)
          (IsPullback.of_hasPullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        have hcomp : j_y y hy ≫ (T ↘ Spec (.of K)) = (Z ↘ Spec (.of K)) := by
          rw [hT_eq, ← Category.assoc]
          dsimp only [j_y]
          rw [pullback.lift_fst, Category.assoc, hy, Category.comp_id]
        simpa only [hι_y_pC y hy, hcomp] using
          IsPullback.of_hasPullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
      have hpaste := (IsPullback.of_hasPullback pZ' (Z.fromSpecResidueField z)).paste_horiz he_pb
      have hfac_res : Spec.map e_res.hom ≫ T.fromSpecResidueField (j_y y hy z) =
          Z.fromSpecResidueField z ≫ j_y y hy := by
        simp only [e_res, asIso_hom]
        exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (j_y y hy) z
      let e_spec : Spec (Z.residueField z) ≅ Spec (T.residueField (j_y y hy z)) :=
        Scheme.Spec.mapIso e_res.op
      have hpaste' : IsPullback (pZ'.fiberι z ≫ ι_y y hy)
          (pZ'.fiberToSpecResidueField z ≫ e_spec.hom)
          pT (T.fromSpecResidueField (j_y y hy z)) := by
        refine hpaste.of_iso (Iso.refl _) (Iso.refl _) e_spec (Iso.refl _)
          (by exact (Category.id_comp _).symm)
          (by exact (Category.id_comp _).symm)
          (by simp) ?_
        rw [Iso.refl_hom, Category.comp_id]
        exact hfac_res.symm
      let e_fib : pZ'.fiber z ≅ pT.fiber (j_y y hy z) := hpaste'.isoPullback
      let _ : (pT.fiber (j_y y hy z)).Over (Spec (.of (T.residueField (j_y y hy z)))) :=
        ⟨pT.fiberToSpecResidueField (j_y y hy z)⟩
      let _ : (pZ'.fiber z).Over (Spec (.of (Z.residueField z))) :=
        ⟨pZ'.fiberToSpecResidueField z⟩
      have hspec_eq : Spec.map (CommRingCat.ofHom (algebraMap (T.residueField (j_y y hy z))
          (Z.residueField z))) = e_spec.hom := rfl
      have hpb_e : IsPullback e_fib.hom
          ((pZ'.fiber z) ↘ Spec (.of (Z.residueField z)))
          ((pT.fiber (j_y y hy z)) ↘ Spec (.of (T.residueField (j_y y hy z))))
          (Spec.map (CommRingCat.ofHom (algebraMap (T.residueField (j_y y hy z))
            (Z.residueField z)))) := by
        rw [hspec_eq]
        exact IsPullback.of_horiz_isIso ⟨IsPullback.isoPullback_hom_snd hpaste'⟩
      have : IsProper (pT.fiberToSpecResidueField (j_y y hy z)) := by
        change IsProper (pullback.snd pT (T.fromSpecResidueField (j_y y hy z)))
        infer_instance
      have : CompactSpace (pT.fiber (j_y y hy z)) :=
        (quasiCompact_iff_compactSpace (pT.fiberToSpecResidueField (j_y y hy z))).mp inferInstance
      have : Scheme.IsSeparated (pT.fiber (j_y y hy z)) := ⟨by
        have : IsSeparated ((pT.fiberToSpecResidueField (j_y y hy z)) ≫ terminal.from _) :=
          inferInstance
        rwa [terminal.comp_from] at this⟩
      have hcomp_fib : e_fib.hom ≫ pT.fiberι (j_y y hy z) = pZ'.fiberι z ≫ ι_y y hy :=
        IsPullback.isoPullback_hom_fst hpaste'
      have hiso_M : (Scheme.Modules.pullback e_fib.hom).obj
          ((Scheme.Modules.pullback (pT.fiberι (j_y y hy z))).obj M_tot.obj) ≅
          (Scheme.Modules.pullback (pZ'.fiberι z)).obj M_y.obj :=
        (Scheme.Modules.pullbackComp e_fib.hom (pT.fiberι (j_y y hy z))).app M_tot.obj ≪≫
          (Scheme.Modules.pullbackCongr hcomp_fib).app M_tot.obj ≪≫
          ((Scheme.Modules.pullbackComp (pZ'.fiberι z) (ι_y y hy)).app M_tot.obj).symm
      rw [← Scheme.Modules.finrank_cohomology_congr (Z.residueField z) hiso_M 0,
        finrank_cohomology_pullback_eq_of_isPullback
          (k := T.residueField (j_y y hy z)) (K := Z.residueField z) hpb_e _ 0, ← fiberHDim_eq]
      exact hW_T_h0 (j_y y hy z) (hj_mem z).1
    -- Local nonvanishing sections for `N_y` along `i₁'`.
    have hNy_loc (z : Z) : ∃ (V : Z.Opens) (_ : z ∈ V) (τ : Γ(N_y.obj, pZ' ⁻¹ᵁ V)),
        i₁' z ∈ N_y.obj.nonvanishingLocus τ := by
      obtain ⟨-, VT, hVT_mem, τT, hτT_nv⟩ := hj_mem z
      obtain ⟨Vz, eBz, hzVz⟩ := Scheme.Modules.exists_mem_trivialization
        (InvertibleSheaf.dual B_y).obj z
      let V : Z.Opens := (j_y y hy ⁻¹ᵁ VT) ⊓ Vz
      have hzV : z ∈ V := ⟨hVT_mem, hzVz⟩
      let gen : Γ((InvertibleSheaf.dual B_y).obj, Vz) :=
        Scheme.Modules.trivializationGenerator (InvertibleSheaf.dual B_y).obj eBz
      have hgen_nv : (InvertibleSheaf.dual B_y).obj.nonvanishingLocus gen = Vz :=
        Scheme.Modules.nonvanishingLocus_trivializationGenerator eBz
      have hle_M : pZ' ⁻¹ᵁ V ≤ ι_y y hy ⁻¹ᵁ (pT ⁻¹ᵁ VT) := by
        rw [← Scheme.Hom.comp_preimage, hι_y_pT y hy, Scheme.Hom.comp_preimage]
        exact pZ'.preimage_mono inf_le_left
      let τ1 : Γ(M_y.obj, pZ' ⁻¹ᵁ V) :=
        (ι_y y hy).pullbackSectionsLE M_tot.obj (pT ⁻¹ᵁ VT) (pZ' ⁻¹ᵁ V) hle_M τT
      let τ2 : Γ(((InvertibleSheaf.pullback pZ').obj (InvertibleSheaf.dual B_y)).obj, pZ' ⁻¹ᵁ V) :=
        pZ'.pullbackSectionsLE (InvertibleSheaf.dual B_y).obj Vz (pZ' ⁻¹ᵁ V)
          (pZ'.preimage_mono inf_le_right) gen
      let τ : Γ(N_y.obj, pZ' ⁻¹ᵁ V) :=
        InvertibleSheaf.tmulSection M_y
          ((InvertibleSheaf.pullback pZ').obj (InvertibleSheaf.dual B_y)) (pZ' ⁻¹ᵁ V) τ1 τ2
      have hι_i₁ : i₁' ≫ ι_y y hy = j_y y hy ≫ σ₁ := by
        apply pullback.hom_ext
        · rw [Category.assoc, hι_y_pC y hy, Category.assoc, hσ₁_pC]
          dsimp only [i₁']
          rw [pullback.lift_fst, ← Category.assoc]
          congr 1
          rw [hT_eq, ← Category.assoc]
          dsimp only [j_y]
          rw [pullback.lift_fst, Category.assoc, hy, Category.comp_id]
        · rw [Category.assoc, hι_y_pT y hy, Category.assoc, hσ₁_pT, Category.comp_id,
            ← Category.assoc, hi₁'_pZ, Category.id_comp]
      refine ⟨V, hzV, τ, ?_⟩
      change i₁' z ∈
        (InvertibleSheaf.tensorProduct M_y
          ((InvertibleSheaf.pullback pZ').obj (InvertibleSheaf.dual B_y))).obj.nonvanishingLocus
            (InvertibleSheaf.tmulSection M_y _ _ τ1 τ2)
      rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
      refine ⟨?_, ?_⟩
      · dsimp only [τ1]
        change i₁' z ∈ ((Scheme.Modules.pullback (ι_y y hy)).obj M_tot.obj).nonvanishingLocus _
        rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE]
        refine ⟨by
          change pZ' (i₁' z) ∈ V
          rw [TauCeti.AlgebraicGeometry.section_apply hi₁'_pZ]; exact hzV, ?_⟩
        change (i₁' ≫ ι_y y hy) z ∈ M_tot.obj.nonvanishingLocus τT
        rw [hι_i₁]
        exact hτT_nv
      · dsimp only [τ2]
        change i₁' z ∈ ((Scheme.Modules.pullback pZ').obj
          (InvertibleSheaf.dual B_y).obj).nonvanishingLocus _
        rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, hgen_nv]
        refine ⟨by
          change pZ' (i₁' z) ∈ V
          rw [TauCeti.AlgebraicGeometry.section_apply hi₁'_pZ]; exact hzV, ?_⟩
        change pZ' (i₁' z) ∈ Vz
        rw [TauCeti.AlgebraicGeometry.section_apply hi₁'_pZ]; exact hzVz
    -- Glue to a global section `t ∈ Γ(N_y, ⊤)` nonvanishing along `i₁'(Z)`.
    obtain ⟨t, ht_nv⟩ := exists_global_section_nonvanishing_along_section_curve_prod
      hx₁ N_y e₁ hNy_h0 hNy_loc
    -- Project `(nonvanishingLocus t)ᶜ` along proper `pC' : C ×_K Z ⟶ C`.
    have hpC'_closed : IsClosedMap pC' := by
      have : IsProper pC' := inferInstance
      exact pC'.isClosedMap
    let X_CZ : Scheme.{u} := pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
    let E : Set X_CZ := (N_y.obj.nonvanishingLocus t : Set X_CZ)ᶜ
    let U_C : C.Opens :=
      ⟨(pC' '' E)ᶜ,
        (hpC'_closed E (N_y.obj.nonvanishingLocus t).isOpen.isClosed_compl).isOpen_compl⟩ ⊓
        M₀.obj.nonvanishingLocus s₀
    have hx₁_mem_UC : x₁ (IsLocalRing.closedPoint K) ∈ U_C := by
      refine ⟨?_, hx₁_nv⟩
      rintro ⟨w, hwE, hw_eq⟩
      obtain ⟨z, rfl⟩ := exists_slice_apply_eq_of_fst_eq (Y := Z) hx₁ hw_eq
      exact hwE (ht_nv z)
    have : Nonempty U_C := ⟨⟨x₁ (IsLocalRing.closedPoint K), hx₁_mem_UC⟩⟩
    -- On `pC' ⁻¹ᵁ U_C`, both `N_y` and `pC'^* M₀` are trivial, so `ℒ_y * pZ'^* B_y⁻¹` is trivial.
    let ℒ' := LineBundleClass.pullback (ι_y y hy) ℒP *
      LineBundleClass.pullback pZ' (LineBundleClass.mk B_y)⁻¹
    have hNy_triv_UC : LineBundleClass.pullback (pC' ⁻¹ᵁ U_C).ι (LineBundleClass.mk N_y) = 1 := by
      rw [LineBundleClass.pullback_mk]
      have hle : pC' ⁻¹ᵁ U_C ≤ N_y.obj.nonvanishingLocus t := fun w hw ↦ by
        by_contra hnot
        exact hw.1 ⟨w, hnot, rfl⟩
      let t_res := (pC' ⁻¹ᵁ U_C).ι.pullbackSections N_y.obj ⊤ t
      have htop : ((InvertibleSheaf.pullback (pC' ⁻¹ᵁ U_C).ι).obj N_y).obj.nonvanishingLocus
          t_res = ⊤ := by
        change ((Scheme.Modules.pullback (pC' ⁻¹ᵁ U_C).ι).obj N_y.obj).nonvanishingLocus t_res = ⊤
        rw [Scheme.Modules.nonvanishingLocus_pullbackSections_top]
        exact eq_top_iff.mpr fun w _ ↦ hle w.2
      exact mk_eq_one_of_nonvanishingLocus_eq_top _ htop
    have hM₀_triv_UC : LineBundleClass.pullback U_C.ι (LineBundleClass.mk M₀) = 1 := by
      rw [LineBundleClass.pullback_mk]
      let s_res := U_C.ι.pullbackSections M₀.obj ⊤ s₀
      have htop : ((InvertibleSheaf.pullback U_C.ι).obj M₀).obj.nonvanishingLocus s_res = ⊤ := by
        change ((Scheme.Modules.pullback U_C.ι).obj M₀.obj).nonvanishingLocus s_res = ⊤
        rw [Scheme.Modules.nonvanishingLocus_pullbackSections_top]
        exact eq_top_iff.mpr fun w _ ↦ w.2.2
      exact mk_eq_one_of_nonvanishingLocus_eq_top _ htop
    have hℒ'_UC : LineBundleClass.pullback (pC' ⁻¹ᵁ U_C).ι ℒ' = 1 := by
      have h1 : LineBundleClass.pullback (pC' ⁻¹ᵁ U_C).ι (LineBundleClass.mk N_y) =
          LineBundleClass.pullback (pC' ⁻¹ᵁ U_C).ι ℒ' *
            LineBundleClass.pullback (pC' ⁻¹ᵁ U_C).ι
              (LineBundleClass.pullback pC' (LineBundleClass.mk M₀)) := by
        rw [hNy_class]
        dsimp only [ℒ']
        rw [mul_right_comm, LineBundleClass.pullback_mul]
      have h2 : LineBundleClass.pullback (pC' ⁻¹ᵁ U_C).ι
          (LineBundleClass.pullback pC' (LineBundleClass.mk M₀)) = 1 := by
        rw [LineBundleClass.pullback_comp, ← morphismRestrict_ι pC' U_C,
          ← LineBundleClass.pullback_comp, hM₀_triv_UC, LineBundleClass.pullback_one]
      rw [hNy_triv_UC, h2, mul_one] at h1
      exact h1.symm
    -- Apply `lineBundleClass_eq_one_of_trivial_on_open_and_section_prod` with `s(c) = (c, z₀)`.
    let s_z₀ : C ⟶ pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) :=
      pullback.lift (𝟙 C) ((C ↘ Spec (.of K)) ≫ z₀) (by
        rw [Category.assoc, hz₀, Category.comp_id, Category.id_comp])
    have hs_z₀_pC : s_z₀ ≫ pC' = 𝟙 C := pullback.lift_fst _ _ _
    have hs_z₀_ℒ' : LineBundleClass.pullback s_z₀ ℒ' = 1 := by
      dsimp only [ℒ']
      rw [LineBundleClass.pullback_mul]
      have hA : LineBundleClass.pullback s_z₀ (LineBundleClass.pullback (ι_y y hy) ℒP) = 1 := by
        let ι_z₀ := pullback.map (C ↘ Spec (.of K)) (Y ↘ Spec (.of K))
          (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
          (𝟙 C)
          (pullback.lift (𝟙 Y) ((Y ↘ Spec (.of K)) ≫ z₀)
            (by rw [Category.assoc, hz₀, Category.comp_id, Category.id_comp]))
          (𝟙 (Spec (.of K))) (by simp)
          (by
            conv_lhs => rw [Category.comp_id]
            rw [hT_eq, ← Category.assoc, pullback.lift_fst, Category.id_comp])
        let s_y : C ⟶ pullback (C ↘ Spec (.of K)) (Y ↘ Spec (.of K)) :=
          pullback.lift (𝟙 C) ((C ↘ Spec (.of K)) ≫ y) (by
            rw [Category.assoc, hy, Category.comp_id, Category.id_comp])
        have hcomp : s_z₀ ≫ ι_y y hy = s_y ≫ ι_z₀ := by
          apply pullback.hom_ext
          · simp [s_z₀, ι_y, s_y, ι_z₀]
          · apply pullback.hom_ext
            · dsimp only [s_z₀, ι_y, s_y, ι_z₀, j_y, pullback.map]
              simp only [Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst,
                pullback.lift_snd, Category.comp_id]
              rw [← Category.assoc z₀, hz₀, Category.id_comp]
            · dsimp only [s_z₀, ι_y, s_y, ι_z₀, j_y, pullback.map]
              simp only [Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd,
                Category.comp_id]
              rw [← Category.assoc y, hy, Category.id_comp]
        rw [LineBundleClass.pullback_comp, hcomp, ← LineBundleClass.pullback_comp, hℒz₀P,
          LineBundleClass.pullback_one]
      have hB : LineBundleClass.pullback s_z₀
          (LineBundleClass.pullback pZ' (LineBundleClass.mk B_y)⁻¹) = 1 := by
        rw [LineBundleClass.pullback_comp]
        have hs_pZ : s_z₀ ≫ pZ' = (C ↘ Spec (.of K)) ≫ z₀ := pullback.lift_snd _ _ _
        rw [hs_pZ, ← LineBundleClass.pullback_comp,
          Subsingleton.elim (LineBundleClass.pullback z₀ _) (1 : _), LineBundleClass.pullback_one]
      rw [hA, hB, mul_one]
    have hℒ'_one : ℒ' = 1 :=
      lineBundleClass_eq_one_of_trivial_on_open_and_section_prod (K := K) (X := C) (Y := Z)
        U_C hs_z₀_pC ℒ' hℒ'_UC hs_z₀_ℒ'
    have hℒ_y_eq : LineBundleClass.pullback (ι_y y hy) ℒP =
        LineBundleClass.pullback pZ' (LineBundleClass.mk B_y) :=
      eq_of_mul_inv_eq_one (by simpa only [ℒ', LineBundleClass.pullback_inv] using hℒ'_one)
    -- Restrict along `i₀(z) = (x₀, z)` to show `[B_y] = 1`.
    let i₀' : Z ⟶ pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) :=
      pullback.lift ((Z ↘ Spec (.of K)) ≫ x₀) (𝟙 Z) (by
        rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])
    have hi₀'_pZ : i₀' ≫ pZ' = 𝟙 Z := pullback.lift_snd _ _ _
    have hBy_one : LineBundleClass.mk B_y = 1 := by
      have h1 := congrArg (LineBundleClass.pullback i₀') hℒ_y_eq
      rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hi₀'_pZ,
        LineBundleClass.pullback_id] at h1
      rw [← h1]
      let σ₀ : T ⟶ P := pullback.lift ((T ↘ Spec (.of K)) ≫ x₀) (𝟙 T) (by
        rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])
      have hcomp : i₀' ≫ ι_y y hy = j_y y hy ≫ σ₀ := by
        apply pullback.hom_ext
        · dsimp only [i₀', ι_y, j_y, σ₀, pullback.map]
          simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
          rw [hT_eq, ← Category.assoc, ← Category.assoc, pullback.lift_fst,
            Category.assoc (Z ↘ Spec (.of K)) y (Y ↘ Spec (.of K)), hy, Category.comp_id]
        · dsimp only [i₀', ι_y, j_y, σ₀, pullback.map]
          simp only [Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp,
            Category.comp_id]
      rw [hcomp, ← LineBundleClass.pullback_comp, hℒx₀P, LineBundleClass.pullback_one]
    rw [hℒ_y_eq, hBy_one, LineBundleClass.pullback_one]
  -- Step 5: Finish via `seesaw_curve_prod` using density of closed points in `pY ⁻¹' U'_Y`.
  let D : Set T := (pY ⁻¹' (U'_Y : Set Y)) ∩ closedPoints T
  have hD_dense : Dense D := by
    have : LocallyOfFiniteType (T ↘ Spec (.of K)) := by rw [hT_eq]; infer_instance
    have : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace (T ↘ Spec (.of K))
    have hopen : IsOpen (pY ⁻¹' (U'_Y : Set Y)) := U'_Y.isOpen.preimage pY.continuous
    have hne : (pY ⁻¹' (U'_Y : Set Y)).Nonempty :=
      ⟨t₀, by change pY t₀ ∈ U'_Y; rw [ht₀_pY]; exact hy₀_mem_U'⟩
    have hdense_open : Dense (pY ⁻¹' (U'_Y : Set Y)) := hopen.dense hne
    rw [dense_iff_closure_eq,
      JacobsonSpace.closure_inter_closedPoints_eq_closure hopen.isLocallyClosed]
    exact hdense_open.closure_eq
  have hD_triv (t : T) (ht : t ∈ D) : LineBundleClass.pullback (pT.fiberι t) ℒP = 1 := by
    have ht_closed : IsClosed {t} := mem_closedPoints_iff.mp ht.2
    have hpt_closed : IsClosed {pY t} := by
      simpa only [Set.image_singleton] using hpY_closed {t} ht_closed
    let y : Spec (.of K) ⟶ Y := pointOfClosedPoint (Y ↘ Spec (.of K)) (pY t) hpt_closed
    have hy : y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) :=
      pointOfClosedPoint_comp (Y ↘ Spec (.of K)) (pY t) hpt_closed
    have hy_app : y (IsLocalRing.closedPoint K) = pY t :=
      pointOfClosedPoint_apply (Y ↘ Spec (.of K)) (pY t) hpt_closed (IsLocalRing.closedPoint K)
    have hLy : LineBundleClass.pullback (ι_y y hy) ℒP = 1 :=
      hslice_triv y hy (hy_app.symm ▸ ht.1)
    obtain ⟨z, hz⟩ := exists_slice_apply_eq_of_fst_eq (Y := Z) hy hy_app.symm
    have he_pb : IsPullback (ι_y y hy) (pullback.snd (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)))
        pT (j_y y hy) := by
      refine IsPullback.of_right (h₁₂ := pC) ?_ (hι_y_pT y hy)
        (IsPullback.of_hasPullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)))
      have hcomp : j_y y hy ≫ (T ↘ Spec (.of K)) = (Z ↘ Spec (.of K)) := by
        rw [hT_eq, ← Category.assoc]
        dsimp only [j_y]
        rw [pullback.lift_fst, Category.assoc, hy, Category.comp_id]
      simpa only [hι_y_pC y hy, hcomp] using
        IsPullback.of_hasPullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K))
    have hj_pZ : j_y y hy ≫ pZ_T = 𝟙 Z := pullback.lift_snd _ _ _
    have : IsIso ((j_y y hy).residueFieldMap z) :=
      TauCeti.AlgebraicGeometry.isIso_residueFieldMap_section hj_pZ z
    let e_res : T.residueField t ≅ Z.residueField z :=
      (T.residueFieldCongr hz.symm).trans (asIso ((j_y y hy).residueFieldMap z))
    let g_z : Spec (T.residueField t) ⟶ Z := Spec.map e_res.inv ≫ Z.fromSpecResidueField z
    have hg_z : g_z ≫ j_y y hy = T.fromSpecResidueField t := by
      dsimp only [g_z]
      rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (j_y y hy) z,
        ← Spec.map_comp_assoc]
      have h1 : (j_y y hy).residueFieldMap z ≫ e_res.inv = (T.residueFieldCongr hz.symm).inv := by
        dsimp only [e_res]
        rw [Iso.trans_inv, ← Category.assoc]
        change (asIso ((j_y y hy).residueFieldMap z)).hom ≫
          (asIso ((j_y y hy).residueFieldMap z)).inv ≫ _ = _
        rw [Iso.hom_inv_id_assoc]
      rw [h1, Scheme.residueFieldCongr_inv]
      exact Scheme.residueFieldCongr_fromSpecResidueField hz
    let lift_z : pT.fiber t ⟶ pullback (C ↘ Spec (.of K)) (Z ↘ Spec (.of K)) :=
      he_pb.lift (pT.fiberι t) (pT.fiberToSpecResidueField t ≫ g_z)
        (by rw [Category.assoc, hg_z]; exact pullback.condition)
    have hlift_comp : lift_z ≫ ι_y y hy = pT.fiberι t := he_pb.lift_fst _ _ _
    rw [← hlift_comp, ← LineBundleClass.pullback_comp, hLy, LineBundleClass.pullback_one]
  exact seesaw_curve_prod (K := K) (C := C) (T := T) hx₀ ℒP hD_dense hD_triv hℒx₀P

end TheoremOfTheCubeCurve

end

end TauCeti.AlgebraicGeometry.AbelianVariety
