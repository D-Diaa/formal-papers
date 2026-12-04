module

public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjBaseChange

import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

/-!
# Segre Quadrics, Factorization, and Base-Change Compatibility

This module develops the Segre-embedding side of projective spreading-out:

1. `segreQuadric`, `isHomogeneous_segreQuadric`, and `map_segreQuadric`: the homogeneous degree-`2`
   `2 × 2` minors cutting out the Segre image.
2. `segreEmbedding_ker_le_of_mem_segreQuadric` and `segreFactorization`: any homogeneous ideal `I`
   containing all `2 × 2` Segre quadrics yields a closed immersion
   `Proj I.quotientGrading ⟶ ℙ^{N₁}_R ×_{Spec R} ℙ^{N₂}_R` lifting `projClosedImmersion I`.
3. `segreEmbedding_comp_projectiveSpaceBaseChangeMap`: compatibility of `segreEmbedding` with
   arbitrary coefficient base change `R → S`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomogeneousLocalization
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section SegreBaseChange

variable (R : Type u) [CommRing R] (N₁ N₂ : ℕ)

/-- The homogeneous degree-`2` Segre quadric `Z_{a,b} Z_{c,d} - Z_{a,d} Z_{c,b}` in
`R[Z₀, …, Z_{N₁ N₂ + N₁ + N₂}]`. -/
def segreQuadric (a c : Fin (N₁ + 1)) (b d : Fin (N₂ + 1)) :
    MvPolynomial (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R :=
  MvPolynomial.X (segreIndexEquiv N₁ N₂ (a, b)) * MvPolynomial.X (segreIndexEquiv N₁ N₂ (c, d)) -
    MvPolynomial.X (segreIndexEquiv N₁ N₂ (a, d)) * MvPolynomial.X (segreIndexEquiv N₁ N₂ (c, b))

theorem segreQuadric_def (a c : Fin (N₁ + 1)) (b d : Fin (N₂ + 1)) :
    segreQuadric R N₁ N₂ a c b d =
      MvPolynomial.X (segreIndexEquiv N₁ N₂ (a, b)) *
          MvPolynomial.X (segreIndexEquiv N₁ N₂ (c, d)) -
        MvPolynomial.X (segreIndexEquiv N₁ N₂ (a, d)) *
          MvPolynomial.X (segreIndexEquiv N₁ N₂ (c, b)) := by
  rfl

theorem isHomogeneous_segreQuadric (a c : Fin (N₁ + 1)) (b d : Fin (N₂ + 1)) :
    (segreQuadric R N₁ N₂ a c b d).IsHomogeneous 2 := by
  have h1 := (MvPolynomial.isHomogeneous_X R (segreIndexEquiv N₁ N₂ (a, b))).mul
    (MvPolynomial.isHomogeneous_X R (segreIndexEquiv N₁ N₂ (c, d)))
  have h2 := (MvPolynomial.isHomogeneous_X R (segreIndexEquiv N₁ N₂ (a, d))).mul
    (MvPolynomial.isHomogeneous_X R (segreIndexEquiv N₁ N₂ (c, b)))
  exact h1.sub h2

@[simp]
theorem map_segreQuadric {S : Type u} [CommRing S] (f : R →+* S)
    (a c : Fin (N₁ + 1)) (b d : Fin (N₂ + 1)) :
    MvPolynomial.map f (segreQuadric R N₁ N₂ a c b d) = segreQuadric S N₁ N₂ a c b d := by
  simp [segreQuadric]

private lemma sectionRatio_tmul_pullback {X Y₁ Y₂ : Scheme.{u}}
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) (L₁ : InvertibleSheaf Y₁) (L₂ : InvertibleSheaf Y₂)
    (s₁ t₁ : Γ(L₁.obj, ⊤)) (s₂ t₂ : Γ(L₂.obj, ⊤)) {U : X.Opens}
    (hU₁ : U ≤ f₁ ⁻¹ᵁ L₁.obj.nonvanishingLocus s₁)
    (hU₂ : U ≤ f₂ ⁻¹ᵁ L₂.obj.nonvanishingLocus s₂)
    (hU : U ≤ (((InvertibleSheaf.pullback f₁).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback f₂).obj L₂)).obj.nonvanishingLocus
      (InvertibleSheaf.tmulSection _ _ ⊤
        (InvertibleSheaf.pullbackGlobalSection f₁ L₁ s₁)
        (InvertibleSheaf.pullbackGlobalSection f₂ L₂ s₂))) :
    InvertibleSheaf.sectionRatio
      (((InvertibleSheaf.pullback f₁).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback f₂).obj L₂))
      (InvertibleSheaf.tmulSection _ _ ⊤
        (InvertibleSheaf.pullbackGlobalSection f₁ L₁ s₁)
        (InvertibleSheaf.pullbackGlobalSection f₂ L₂ s₂))
      (InvertibleSheaf.tmulSection _ _ ⊤
        (InvertibleSheaf.pullbackGlobalSection f₁ L₁ t₁)
        (InvertibleSheaf.pullbackGlobalSection f₂ L₂ t₂)) hU =
    f₁.appLE (L₁.obj.nonvanishingLocus s₁) U hU₁ (L₁.sectionRatio s₁ t₁ le_rfl) *
      f₂.appLE (L₂.obj.nonvanishingLocus s₂) U hU₂ (L₂.sectionRatio s₂ t₂ le_rfl) := by
  symm
  refine InvertibleSheaf.eq_sectionRatio_of_smul_eq _ _ _ hU ?_
  rw [InvertibleSheaf.map_tmulSection, InvertibleSheaf.map_tmulSection, mul_smul,
    ← InvertibleSheaf.tmulSection_smul_right, ← InvertibleSheaf.tmulSection_smul_left]
  have hside : ∀ {Y : Scheme.{u}} (f : X ⟶ Y) (L : InvertibleSheaf Y) (s t : Γ(L.obj, ⊤))
      (hUf : U ≤ f ⁻¹ᵁ L.obj.nonvanishingLocus s),
      f.appLE (L.obj.nonvanishingLocus s) U hUf (L.sectionRatio s t le_rfl) •
        ((InvertibleSheaf.pullback f).obj L).obj.presheaf.map U.leTop.op
          (InvertibleSheaf.pullbackGlobalSection f L s) =
      ((InvertibleSheaf.pullback f).obj L).obj.presheaf.map U.leTop.op
        (InvertibleSheaf.pullbackGlobalSection f L t) := by
    intro Y f L s t hUf
    rw [InvertibleSheaf.pullbackGlobalSection_def, InvertibleSheaf.pullbackGlobalSection_def]
    change f.appLE _ U hUf (L.sectionRatio s t le_rfl) •
      ((Scheme.Modules.pullback f).obj L.obj).presheaf.map U.leTop.op
        (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s) =
      ((Scheme.Modules.pullback f).obj L.obj).presheaf.map U.leTop.op
        (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge t)
    have hres (u : Γ(L.obj, ⊤)) :
        ((Scheme.Modules.pullback f).obj L.obj).presheaf.map U.leTop.op
          (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge u) =
        f.pullbackSectionsLE L.obj (L.obj.nonvanishingLocus s) U hUf
          (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op u) := by
      have h1 : ((Scheme.Modules.pullback f).obj L.obj).presheaf.map U.leTop.op
            (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge u) =
          f.pullbackSectionsLE L.obj ⊤ U (le_top.trans f.preimage_top.ge) u := by
        rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      have h2 := Scheme.Hom.pullbackSectionsLE_map f L.obj ⊤ U (le_top.trans f.preimage_top.ge)
        (L.obj.nonvanishingLocus s).leTop hUf u
      exact h1.trans h2.symm
    rw [hres s, hres t,
      ← (f.pullbackSectionsLE L.obj (L.obj.nonvanishingLocus s) U hUf).map_smulₛₗ,
      L.sectionRatio_smul s t le_rfl]
  rw [hside f₂ L₂ s₂ t₂ hU₂, hside f₁ L₁ s₁ t₁ hU₁]

private lemma topIso_inv_comp_resLE_appTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    U.topIso.inv ≫ (f.resLE U V h).appTop = f.appLE U V h ≫ V.topIso.inv := by
  have hcomp_ι : f.resLE U V h ≫ U.ι = V.ι ≫ f := Scheme.Hom.resLE_comp_ι f h
  have hle₁ : ⊤ ≤ (f.resLE U V h ≫ U.ι) ⁻¹ᵁ U := by
    rw [hcomp_ι, Scheme.Hom.comp_preimage]
    exact V.ι_preimage_self.ge.trans (Scheme.Hom.preimage_mono _ h)
  have hle₂ : ⊤ ≤ (V.ι ≫ f) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]
    exact V.ι_preimage_self.ge.trans (Scheme.Hom.preimage_mono _ h)
  have hAppEq : ∀ {g₁ g₂ : V.toScheme ⟶ Y} (_ : g₁ = g₂) (h₁ : ⊤ ≤ g₁ ⁻¹ᵁ U) (h₂ : ⊤ ≤ g₂ ⁻¹ᵁ U),
      g₁.appLE U ⊤ h₁ = g₂.appLE U ⊤ h₂ := by
    rintro _ _ rfl _ _; rfl
  have h1 := Scheme.Hom.appLE_comp_appLE (f.resLE U V h) U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_top
  have h2 := Scheme.Hom.appLE_comp_appLE V.ι f U V ⊤ h V.ι_preimage_self.ge
  have h4 : (f.resLE U V h).appLE ⊤ ⊤ le_top = (f.resLE U V h).appTop :=
    Scheme.Hom.appLE_eq_app (f.resLE U V h)
  have h5 : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have h6 : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  rw [← h5, ← h4, h1, hAppEq hcomp_ι hle₁ hle₂, ← h2, h6]

private lemma app_comp_projectiveSpaceChartRingEquiv_of_resLE {Y : Scheme.{u}} {M : ℕ}
    (f : Y ⟶ projectiveSpace R M) (k : Fin (M + 1)) (UY : Y.Opens)
    (hpre : f ⁻¹ᵁ projectiveSpaceBasicOpen R M k = UY)
    (φ : MvPolynomial (Fin M) R →+* Γ(Y, UY))
    (hres : f.resLE (projectiveSpaceBasicOpen R M k) UY hpre.symm.le ≫
        (projectiveSpaceChartIsoSpec R M k).hom =
      UY.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) :
    (f.appLE (projectiveSpaceBasicOpen R M k) UY hpre.symm.le).hom.comp
        (projectiveSpaceChartRingEquiv R M k).toRingHom = φ := by
  have happ := congrArg Scheme.Hom.appTop hres
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
  have hspec : (Spec.map (CommRingCat.ofHom φ)).appTop =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin M) R))).hom ≫
        CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso Γ(Y, UY)).inv := by
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
    rw [← Iso.eq_comp_inv] at hnat
    exact hnat
  have htoSpec : UY.toSpecΓ.appTop = (Scheme.ΓSpecIso Γ(Y, UY)).hom ≫ UY.topIso.inv :=
    Scheme.Opens.toSpecΓ_appTop UY
  have hres_app := topIso_inv_comp_resLE_appTop f (projectiveSpaceBasicOpen R M k) UY hpre.symm.le
  have hchart : (projectiveSpaceChartIsoSpec R M k).hom.appTop =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin M) R))).hom ≫
        CommRingCat.ofHom (projectiveSpaceChartRingEquiv R M k).toRingHom ≫
        (projectiveSpaceBasicOpen R M k).topIso.inv :=
    projectiveSpaceChartIsoSpec_hom_appTop R M k
  rw [hchart, Category.assoc, Category.assoc, hres_app, hspec,
    Category.assoc, Category.assoc, htoSpec, Iso.inv_hom_id_assoc] at happ
  have hcancel := (cancel_epi (Scheme.ΓSpecIso (.of (MvPolynomial (Fin M) R))).hom).mp happ
  rw [← Category.assoc] at hcancel
  have hcancel2 := (cancel_mono UY.topIso.inv).mp hcancel
  exact congrArg CommRingCat.Hom.hom hcancel2

private lemma projectiveSpaceChartHom_self_eq_chartRingEquiv (d : ℕ) (u : Fin (d + 1)) :
    let U := (projectiveSpaceTwistingOne R d).obj.nonvanishingLocus
      (projectiveSpaceCoordSection R d u)
    have hU : U = projectiveSpaceBasicOpen R d u :=
      nonvanishingLocus_projectiveSpaceCoordSection R d u
    ∀ p : MvPolynomial (Fin d) R,
      (projectiveSpaceTwistingOne R d).projectiveSpaceChartHom R
        (projectiveSpaceCoordSection R d) u p =
      (projectiveSpace R d).presheaf.map (homOfLE hU.le).op
        (projectiveSpaceChartRingEquiv R d u p) := by
  intro U hU p
  let L := projectiveSpaceTwistingOne R d
  let s := projectiveSpaceCoordSection R d
  let hs := isGeneratingSectionFamily_projectiveSpaceCoordSection R d
  have hid : L.toProjectiveSpace R s hs = 𝟙 (projectiveSpace R d) := by
    let Sf := (projectiveSpaceUniversalFamily R d).pullback (𝟙 (projectiveSpace R d))
    have h1 := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := R) (n := d)
      (𝟙 (projectiveSpace R d))
    have hrel : GeneratingSectionFamily.Rel Sf (projectiveSpaceUniversalFamily R d) := by
      refine ⟨(InvertibleSheaf.pullbackId (projectiveSpace R d)).app L, fun k ↦ ?_⟩
      change (((InvertibleSheaf.pullbackId _).hom.app L).hom).app ⊤ (Sf.sections k) = s k
      rw [InvertibleSheaf.pullbackId_hom_app_hom]
      have hpid : ((Scheme.Modules.pullbackId (projectiveSpace R d)).hom.app L.obj).app ⊤
          (Scheme.Hom.pullbackSections (𝟙 _) L.obj ⊤ (s k)) = s k := by
        have hid' : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 _)).unit.app L.obj ≫
            (Scheme.Modules.pushforward (𝟙 _)).map
              ((Scheme.Modules.pullbackId _).hom.app L.obj) =
            (Scheme.Modules.pushforwardId _).inv.app L.obj := by
          have hc := Scheme.Modules.conjugateEquiv_pullbackId_hom (projectiveSpace R d)
          have hu := CategoryTheory.unit_conjugateEquiv
            (Adjunction.id (C := (projectiveSpace R d).Modules))
            (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 _))
            (Scheme.Modules.pullbackId _).hom L.obj
          rw [hc] at hu
          simpa only [Adjunction.id_unit, NatTrans.id_app, Functor.id_obj,
            Category.id_comp] using hu.symm
        have happ := congrArg (fun φ : L.obj ⟶ (Scheme.Modules.pushforward (𝟙 _)).obj L.obj ↦
          φ.app ⊤ (s k)) hid'
        rw [Scheme.Hom.pullbackSections_apply]
        simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
          Scheme.Modules.pushforwardId_inv_app_app] at happ
        exact happ
      have hsec : HEq (Sf.sections k) (Scheme.Hom.pullbackSections (𝟙 _) L.obj ⊤ (s k)) :=
        heq_of_eq ((GeneratingSectionFamily.pullback_sections_apply (𝟙 _)
          (projectiveSpaceUniversalFamily R d) k).trans
          (Scheme.Hom.pullbackSectionsLE_self (𝟙 _) L.obj ⊤ (s k)))
      have heq_app : ∀ {A B C : (projectiveSpace R d).Modules} (e : A = B) (φ : B ⟶ C)
          {a : Γ(A, ⊤)} {b : Γ(B, ⊤)}, HEq a b → (eqToHom e ≫ φ).app ⊤ a = φ.app ⊤ b := by
        rintro _ _ _ rfl φ a b hab
        cases eq_of_heq hab
        rw [eqToHom_refl, Category.id_comp]
      exact (heq_app (InvertibleSheaf.pullback_obj_obj (𝟙 _) L)
        ((Scheme.Modules.pullbackId _).hom.app L.obj) hsec).trans hpid
    obtain ⟨ψ, hψ⟩ := hrel
    exact (InvertibleSheaf.toProjectiveSpace_eq_of_iso Sf.isGeneratingSectionFamily hs ψ
      hψ).symm.trans h1
  have hres := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := R) s hs u
  have hring := app_comp_projectiveSpaceChartRingEquiv_of_resLE R (L.toProjectiveSpace R s hs) u U
    (L.toProjectiveSpace_preimage_basicOpen s hs u) (L.projectiveSpaceChartHom R s u) hres
  have hp := RingHom.congr_fun hring p
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hp
  rw [← hp]
  have happ_id : ∀ {f : projectiveSpace R d ⟶ projectiveSpace R d} (_ : f = 𝟙 _)
      (V W : (projectiveSpace R d).Opens) (hWV : W ≤ V) (hf : W ≤ f ⁻¹ᵁ V),
      f.appLE V W hf = (projectiveSpace R d).presheaf.map (homOfLE hWV).op := by
    rintro _ rfl V W hWV hf
    change 𝟙 _ ≫ (projectiveSpace R d).presheaf.map (homOfLE hWV).op = _
    exact Category.id_comp _
  have happ := happ_id hid (projectiveSpaceBasicOpen R d u) U hU.le
    (L.toProjectiveSpace_preimage_basicOpen s hs u).ge
  exact ConcreteCategory.congr_hom happ (projectiveSpaceChartRingEquiv R d u p)

private lemma chartHom_dehomogenize_X (d : ℕ) (u a : Fin (d + 1)) :
    (projectiveSpaceTwistingOne R d).projectiveSpaceChartHom R (projectiveSpaceCoordSection R d) u
        (TauCeti.dehomogenize u (MvPolynomial.X a)) =
      (projectiveSpaceTwistingOne R d).sectionRatio
        (projectiveSpaceCoordSection R d u) (projectiveSpaceCoordSection R d a) le_rfl := by
  by_cases hau : a = u
  · subst hau
    rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one]
    exact InvertibleSheaf.eq_sectionRatio_of_smul_eq (r := 1) (projectiveSpaceTwistingOne R d)
      (projectiveSpaceCoordSection R d a) (projectiveSpaceCoordSection R d a) le_rfl (one_smul _ _)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hau
    rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
      InvertibleSheaf.projectiveSpaceChartHom_X]

/-- **Segre ideal containment**: if a homogeneous ideal `I` of `R[Z₀, …, Z_{N₁ N₂ + N₁ + N₂}]`
contains all `2 × 2` Segre quadrics `segreQuadric R N₁ N₂ a c b d`, then
`(segreEmbedding R N₁ N₂).ker ≤ (projClosedImmersion I).ker`. -/
theorem segreEmbedding_ker_le_of_mem_segreQuadric
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    (segreEmbedding R N₁ N₂).ker ≤ (projClosedImmersion I).ker := by
  let M := N₁ * N₂ + N₁ + N₂
  let U : Fin (M + 1) → (projectiveSpace R M).affineOpens :=
    fun k ↦ ⟨projectiveSpaceBasicOpen R M k, isAffineOpen_projectiveSpaceBasicOpen R M k⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top U (iSup_projectiveSpaceBasicOpen R M) fun k ↦ ?_
  have hsub : ((segreEmbedding R N₁ N₂).ker.ideal (U k)).comap
      (projectiveSpaceChartRingEquiv R M k).toRingHom ≤
      ((projClosedImmersion I).ker.ideal (U k)).comap
        (projectiveSpaceChartRingEquiv R M k).toRingHom := by
    rw [comap_ker_projClosedImmersion I k]
    let p₁ := projectiveSpace R N₁ ↘ Spec (.of R)
    let p₂ := projectiveSpace R N₂ ↘ Spec (.of R)
    let fst := pullback.fst p₁ p₂
    let snd := pullback.snd p₁ p₂
    let H := IsPullback.of_hasPullback p₁ p₂
    let u := ((segreIndexEquiv N₁ N₂).symm k).1
    let v := ((segreIndexEquiv N₁ N₂).symm k).2
    let UX := projectiveSpaceBasicOpen R N₁ u
    let UT := projectiveSpaceBasicOpen R N₂ v
    let UY := (segreLineBundle R N₁ N₂).obj.nonvanishingLocus (segreCoordSection R N₁ N₂ k)
    have hUY : UY = fst ⁻¹ᵁ UX ⊓ snd ⁻¹ᵁ UT := nonvanishingLocus_segreCoordSection R N₁ N₂ k
    have hUX : IsAffineOpen UX := isAffineOpen_projectiveSpaceBasicOpen R N₁ u
    have hUT : IsAffineOpen UT := isAffineOpen_projectiveSpaceBasicOpen R N₂ v
    have hpre : segreEmbedding R N₁ N₂ ⁻¹ᵁ projectiveSpaceBasicOpen R M k = UY :=
      (segreLineBundle R N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k
    let φ := (segreLineBundle R N₁ N₂).projectiveSpaceChartHom R (segreCoordSection R N₁ N₂) k
    have hφ_eq : ((segreEmbedding R N₁ N₂).appLE (projectiveSpaceBasicOpen R M k) UY
        hpre.symm.le).hom.comp (projectiveSpaceChartRingEquiv R M k).toRingHom = φ :=
      app_comp_projectiveSpaceChartRingEquiv_of_resLE R (segreEmbedding R N₁ N₂) k UY hpre φ
        ((segreLineBundle R N₁ N₂).resLE_toProjectiveSpace_comp_chartIsoSpec
          (segreCoordSection R N₁ N₂) (isGeneratingSectionFamily_segreCoordSection R N₁ N₂) k)
    have hiso_push := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := UT) (UX := UX)
      le_top le_top hUY (isAffineOpen_top _) hUT hUX
    have hpush : IsPushout (p₁.appLE ⊤ UX le_top) (p₂.appLE ⊤ UT le_top)
        (fst.appLE UX UY (by simp [hUY])) (snd.appLE UT UY (by simp [hUY])) :=
      (isIso_pushoutSection_iff (H := H) le_top le_top hUY).mp hiso_push
    let ev₁ : MvPolynomial (Fin N₁) R →+* MvPolynomial (Fin M) R :=
      (MvPolynomial.aeval (R := R) fun j : Fin N₁ ↦
        TauCeti.dehomogenize k
          (MvPolynomial.X (segreIndexEquiv N₁ N₂ (u.succAbove j, v)))).toRingHom
    let ev₂ : MvPolynomial (Fin N₂) R →+* MvPolynomial (Fin M) R :=
      (MvPolynomial.aeval (R := R) fun j : Fin N₂ ↦
        TauCeti.dehomogenize k
          (MvPolynomial.X (segreIndexEquiv N₁ N₂ (u, v.succAbove j)))).toRingHom
    let ρ₁ : Γ(projectiveSpace R N₁, UX) ⟶ CommRingCat.of (MvPolynomial (Fin M) R) :=
      CommRingCat.ofHom (R := Γ(projectiveSpace R N₁, projectiveSpaceBasicOpen R N₁ u))
        (S := MvPolynomial (Fin M) R)
        (ev₁.comp (projectiveSpaceChartRingEquiv R N₁ u).symm.toRingHom)
    let ρ₂ : Γ(projectiveSpace R N₂, UT) ⟶ CommRingCat.of (MvPolynomial (Fin M) R) :=
      CommRingCat.ofHom (R := Γ(projectiveSpace R N₂, projectiveSpaceBasicOpen R N₂ v))
        (S := MvPolynomial (Fin M) R)
        (ev₂.comp (projectiveSpaceChartRingEquiv R N₂ v).symm.toRingHom)
    have hcomm : p₁.appLE ⊤ UX le_top ≫ ρ₁ = p₂.appLE ⊤ UT le_top ≫ ρ₂ := by
      apply CommRingCat.hom_ext
      refine RingHom.ext fun x ↦ ?_
      obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2 x
      have h1 : p₁.appLE ⊤ UX le_top ((Scheme.ΓSpecIso (.of R)).inv r) =
          projectiveSpaceChartRingEquiv R N₁ u (MvPolynomial.C r) := by
        rw [projectiveSpaceChartRingEquiv_C]
        simpa only [CommRingCat.comp_apply] using (ConcreteCategory.congr_hom
          (Scheme.baseRingToStructurePresheaf_app_eq_appLE R (projectiveSpace R N₁) UX) r).symm
      have h2 : p₂.appLE ⊤ UT le_top ((Scheme.ΓSpecIso (.of R)).inv r) =
          projectiveSpaceChartRingEquiv R N₂ v (MvPolynomial.C r) := by
        rw [projectiveSpaceChartRingEquiv_C]
        simpa only [CommRingCat.comp_apply] using (ConcreteCategory.congr_hom
          (Scheme.baseRingToStructurePresheaf_app_eq_appLE R (projectiveSpace R N₂) UT) r).symm
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      change ρ₁ (p₁.appLE ⊤ UX le_top ((Scheme.ΓSpecIso (.of R)).inv r)) =
        ρ₂ (p₂.appLE ⊤ UT le_top ((Scheme.ΓSpecIso (.of R)).inv r))
      rw [h1, h2]
      change ev₁ ((projectiveSpaceChartRingEquiv R N₁ u).symm
          (projectiveSpaceChartRingEquiv R N₁ u (MvPolynomial.C r))) =
        ev₂ ((projectiveSpaceChartRingEquiv R N₂ v).symm
          (projectiveSpaceChartRingEquiv R N₂ v (MvPolynomial.C r)))
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      simp [ev₁, ev₂, MvPolynomial.algebraMap_eq]
    let ρ : Γ(pullback p₁ p₂, UY) →+* MvPolynomial (Fin M) R := (hpush.desc ρ₁ ρ₂ hcomm).hom
    have hρ₁ : ∀ x : Γ(projectiveSpace R N₁, UX), ρ (fst.appLE UX UY (by simp [hUY]) x) = ρ₁ x :=
      fun x ↦ ConcreteCategory.congr_hom (hpush.inl_desc ρ₁ ρ₂ hcomm) x
    have hρ₂ : ∀ x : Γ(projectiveSpace R N₂, UT), ρ (snd.appLE UT UY (by simp [hUY]) x) = ρ₂ x :=
      fun x ↦ ConcreteCategory.congr_hom (hpush.inr_desc ρ₁ ρ₂ hcomm) x
    have hρ_C (r : R) : ρ (φ (MvPolynomial.C r)) = MvPolynomial.C r := by
      rw [InvertibleSheaf.projectiveSpaceChartHom_C]
      have hbase : ((pullback p₁ p₂).baseRingToStructurePresheaf R).app (op UY) r =
          fst.appLE UX UY (by simp [hUY]) (projectiveSpaceChartRingEquiv R N₁ u
            (MvPolynomial.C r)) := by
        rw [projectiveSpaceChartRingEquiv_C]
        let _ : fst.IsOver (Spec (.of R)) := ⟨pullback.condition⟩
        have hnat := Scheme.Modules.app_baseRingToStructurePresheaf R fst UX r
        have hnat2 := ConcreteCategory.congr_hom
          (((pullback p₁ p₂).baseRingToStructurePresheaf R).naturality
            (homOfLE (show UY ≤ fst ⁻¹ᵁ UX by simp [hUY])).op) r
        exact hnat2.trans ((congrArg ((pullback p₁ p₂).presheaf.map _) hnat.symm).trans
          (by rw [Scheme.Hom.appLE, CommRingCat.comp_apply]))
      rw [hbase, hρ₁]
      change ev₁ ((projectiveSpaceChartRingEquiv R N₁ u).symm
        (projectiveSpaceChartRingEquiv R N₁ u (MvPolynomial.C r))) = MvPolynomial.C r
      rw [RingEquiv.symm_apply_apply]
      simp [ev₁, MvPolynomial.algebraMap_eq]
    have hρ_X (j : Fin M) :
        MvPolynomial.X j - ρ (φ (MvPolynomial.X j)) ∈ I.toIdeal.map (TauCeti.dehomogenize k) := by
      let k' := k.succAbove j
      let a := ((segreIndexEquiv N₁ N₂).symm k').1
      let b := ((segreIndexEquiv N₁ N₂).symm k').2
      have hk'_eq : segreIndexEquiv N₁ N₂ (a, b) = k' := Equiv.apply_symm_apply _ _
      have hk_eq : segreIndexEquiv N₁ N₂ (u, v) = k := Equiv.apply_symm_apply _ _
      have hφX : φ (MvPolynomial.X j) =
          fst.appLE UX UY (by simp [hUY])
            (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a))) *
          snd.appLE UT UY (by simp [hUY])
            (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b))) := by
        rw [InvertibleSheaf.projectiveSpaceChartHom_X]
        have hUX_eq : (projectiveSpaceTwistingOne R N₁).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R N₁ u) = UX :=
          nonvanishingLocus_projectiveSpaceCoordSection R N₁ u
        have hUT_eq : (projectiveSpaceTwistingOne R N₂).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R N₂ v) = UT :=
          nonvanishingLocus_projectiveSpaceCoordSection R N₂ v
        have hsr := sectionRatio_tmul_pullback fst snd (projectiveSpaceTwistingOne R N₁)
          (projectiveSpaceTwistingOne R N₂)
          (projectiveSpaceCoordSection R N₁ u) (projectiveSpaceCoordSection R N₁ a)
          (projectiveSpaceCoordSection R N₂ v) (projectiveSpaceCoordSection R N₂ b)
          (by rw [hUX_eq, hUY]; exact inf_le_left)
          (by rw [hUT_eq, hUY]; exact inf_le_right)
          (le_rfl : UY ≤ UY)
        have h1 : fst.appLE _ UY (by rw [hUX_eq, hUY]; exact inf_le_left)
            ((projectiveSpaceTwistingOne R N₁).sectionRatio
              (projectiveSpaceCoordSection R N₁ u) (projectiveSpaceCoordSection R N₁ a) le_rfl) =
            fst.appLE UX UY (by simp [hUY])
              (projectiveSpaceChartRingEquiv R N₁ u
                (TauCeti.dehomogenize u (MvPolynomial.X a))) := by
          rw [← chartHom_dehomogenize_X R N₁ u a,
            projectiveSpaceChartHom_self_eq_chartRingEquiv R N₁ u]
          exact ConcreteCategory.congr_hom
            (fst.map_appLE (by rw [hUX_eq, hUY]; exact inf_le_left) (homOfLE hUX_eq.le).op)
            (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a)))
        have h2 : snd.appLE _ UY (by rw [hUT_eq, hUY]; exact inf_le_right)
            ((projectiveSpaceTwistingOne R N₂).sectionRatio
              (projectiveSpaceCoordSection R N₂ v) (projectiveSpaceCoordSection R N₂ b) le_rfl) =
            snd.appLE UT UY (by simp [hUY])
              (projectiveSpaceChartRingEquiv R N₂ v
                (TauCeti.dehomogenize v (MvPolynomial.X b))) := by
          rw [← chartHom_dehomogenize_X R N₂ v b,
            projectiveSpaceChartHom_self_eq_chartRingEquiv R N₂ v]
          exact ConcreteCategory.congr_hom
            (snd.map_appLE (by rw [hUT_eq, hUY]; exact inf_le_right) (homOfLE hUT_eq.le).op)
            (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b)))
        exact hsr.trans (congrArg₂ (· * ·) h1 h2)
      rw [hφX, map_mul, hρ₁, hρ₂]
      have hev1 : ρ₁ (projectiveSpaceChartRingEquiv R N₁ u
          (TauCeti.dehomogenize u (MvPolynomial.X a))) =
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv N₁ N₂ (a, v))) := by
        change ev₁ ((projectiveSpaceChartRingEquiv R N₁ u).symm
          (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a)))) = _
        rw [RingEquiv.symm_apply_apply]
        by_cases hau : a = u
        · rw [hau, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one, hk_eq,
            TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hau
          rw [← hi, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
          simp [ev₁]
      have hev2 : ρ₂ (projectiveSpaceChartRingEquiv R N₂ v
          (TauCeti.dehomogenize v (MvPolynomial.X b))) =
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv N₁ N₂ (u, b))) := by
        change ev₂ ((projectiveSpaceChartRingEquiv R N₂ v).symm
          (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b)))) = _
        rw [RingEquiv.symm_apply_apply]
        by_cases hbv : b = v
        · rw [hbv, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one, hk_eq,
            TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hbv
          rw [← hi, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
          simp [ev₂]
      rw [hev1, hev2]
      have hquad : MvPolynomial.X j -
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv N₁ N₂ (a, v))) *
          TauCeti.dehomogenize k (MvPolynomial.X (segreIndexEquiv N₁ N₂ (u, b))) =
          TauCeti.dehomogenize k (segreQuadric R N₁ N₂ a u b v) := by
        symm
        rw [segreQuadric, map_sub, map_mul, map_mul, hk'_eq, hk_eq,
          TauCeti.dehomogenize_X, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, mul_one]
      rw [hquad]
      exact Ideal.mem_map_of_mem _ (hI a u b v)
    have hdiff : ∀ P : MvPolynomial (Fin M) R,
        P - ρ (φ P) ∈ I.toIdeal.map (TauCeti.dehomogenize k) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r =>
        rw [hρ_C, sub_self]
        exact Ideal.zero_mem _
      | add p1 p2 hp1 hp2 =>
        have h : p1 + p2 - ρ (φ (p1 + p2)) = (p1 - ρ (φ p1)) + (p2 - ρ (φ p2)) := by
          rw [map_add, map_add]; ring
        rw [h]
        exact Ideal.add_mem _ hp1 hp2
      | mul_X p j hp =>
        have h : p * MvPolynomial.X j - ρ (φ (p * MvPolynomial.X j)) =
            (p - ρ (φ p)) * MvPolynomial.X j +
              ρ (φ p) * (MvPolynomial.X j - ρ (φ (MvPolynomial.X j))) := by
          rw [map_mul, map_mul]; ring
        rw [h]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hρ_X j))
    intro P hP
    rw [Ideal.mem_comap, Scheme.Hom.ker_apply, RingHom.mem_ker, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe] at hP
    have hφP : φ P = 0 := by
      rw [← hφ_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Scheme.Hom.appLE, CommRingCat.comp_apply, hP, map_zero]
    have hmem := hdiff P
    rwa [hφP, map_zero, sub_zero] at hmem
  intro x hx
  obtain ⟨P, rfl⟩ := (projectiveSpaceChartRingEquiv R M k).surjective x
  exact hsub hx

/-- **Segre factorization**: if `I` contains all `2 × 2` Segre quadrics, then
`projClosedImmersion I : Proj I.quotientGrading ⟶ ℙ^{N₁ N₂ + N₁ + N₂}_R` factors through a closed
immersion into `ℙ^{N₁}_R ×_{Spec R} ℙ^{N₂}_R`. -/
def segreFactorization
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    Proj I.quotientGrading ⟶
      pullback (projectiveSpace R N₁ ↘ Spec (.of R)) (projectiveSpace R N₂ ↘ Spec (.of R)) :=
  IsClosedImmersion.lift (segreEmbedding R N₁ N₂) (projClosedImmersion I)
    (segreEmbedding_ker_le_of_mem_segreQuadric R N₁ N₂ I hI)

@[simp]
theorem segreFactorization_comp_segreEmbedding
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    segreFactorization R N₁ N₂ I hI ≫ segreEmbedding R N₁ N₂ = projClosedImmersion I :=
  IsClosedImmersion.lift_fac (segreEmbedding R N₁ N₂) (projClosedImmersion I)
    (segreEmbedding_ker_le_of_mem_segreQuadric R N₁ N₂ I hI)

instance instIsClosedImmersionSegreFactorization
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    IsClosedImmersion (segreFactorization R N₁ N₂ I hI) := by
  have : IsClosedImmersion (segreFactorization R N₁ N₂ I hI ≫ segreEmbedding R N₁ N₂) := by
    rw [segreFactorization_comp_segreEmbedding]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (segreFactorization R N₁ N₂ I hI)
    (segreEmbedding R N₁ N₂)

instance instIsOverSegreFactorization
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    (segreFactorization R N₁ N₂ I hI).IsOver (Spec (.of R)) where
  comp_over := by
    rw [← comp_over (segreEmbedding R N₁ N₂) (Spec (.of R)), ← Category.assoc,
      segreFactorization_comp_segreEmbedding, comp_over (projClosedImmersion I) (Spec (.of R))]

/-- Compatibility of the Segre closed immersion with base change of the coefficient ring `R → S`. -/
theorem segreEmbedding_comp_projectiveSpaceBaseChangeMap {S : Type u} [CommRing S] [Algebra R S] :
    pullback.map (projectiveSpace S N₁ ↘ Spec (.of S)) (projectiveSpace S N₂ ↘ Spec (.of S))
        (projectiveSpace R N₁ ↘ Spec (.of R)) (projectiveSpace R N₂ ↘ Spec (.of R))
        (projectiveSpaceBaseChangeMap R S N₁) (projectiveSpaceBaseChangeMap R S N₂)
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (isPullback_projectiveSpaceBaseChangeMap R S N₁).w.symm
        (isPullback_projectiveSpaceBaseChangeMap R S N₂).w.symm ≫
      segreEmbedding R N₁ N₂ =
    segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S (N₁ * N₂ + N₁ + N₂) := by
  let M := N₁ * N₂ + N₁ + N₂
  let f := pullback.map (projectiveSpace S N₁ ↘ Spec (.of S)) (projectiveSpace S N₂ ↘ Spec (.of S))
    (projectiveSpace R N₁ ↘ Spec (.of R)) (projectiveSpace R N₂ ↘ Spec (.of R))
    (projectiveSpaceBaseChangeMap R S N₁) (projectiveSpaceBaseChangeMap R S N₂)
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (isPullback_projectiveSpaceBaseChangeMap R S N₁).w.symm
    (isPullback_projectiveSpaceBaseChangeMap R S N₂).w.symm
  let US : Fin (M + 1) → (pullback (projectiveSpace S N₁ ↘ Spec (.of S))
      (projectiveSpace S N₂ ↘ Spec (.of S))).Opens :=
    fun k ↦ (segreLineBundle S N₁ N₂).obj.nonvanishingLocus (segreCoordSection S N₁ N₂ k)
  have hcov : ⨆ k : Fin (M + 1), US k = ⊤ :=
    InvertibleSheaf.isGeneratingSectionFamily_iff.mp
      (isGeneratingSectionFamily_segreCoordSection S N₁ N₂)
  let 𝒰 : Scheme.OpenCover (pullback (projectiveSpace S N₁ ↘ Spec (.of S))
      (projectiveSpace S N₂ ↘ Spec (.of S))) :=
    { I₀ := Fin (M + 1)
      X k := (US k).toScheme
      f k := (US k).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
        have hx : x ∈ ⨆ k : Fin (M + 1), US k := hcov.symm ▸ trivial
        obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨k, ⟨x, hk⟩, rfl⟩ }
  refine 𝒰.hom_ext _ _ fun k ↦ ?_
  change (US k).ι ≫ (f ≫ segreEmbedding R N₁ N₂) =
    (US k).ι ≫ (segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S M)
  let u := ((segreIndexEquiv N₁ N₂).symm k).1
  let v := ((segreIndexEquiv N₁ N₂).symm k).2
  let UX_R := projectiveSpaceBasicOpen R N₁ u
  let UT_R := projectiveSpaceBasicOpen R N₂ v
  let UX_S := projectiveSpaceBasicOpen S N₁ u
  let UT_S := projectiveSpaceBasicOpen S N₂ v
  let UR := (segreLineBundle R N₁ N₂).obj.nonvanishingLocus (segreCoordSection R N₁ N₂ k)
  let fstR :=
    pullback.fst (projectiveSpace R N₁ ↘ Spec (.of R)) (projectiveSpace R N₂ ↘ Spec (.of R))
  let sndR :=
    pullback.snd (projectiveSpace R N₁ ↘ Spec (.of R)) (projectiveSpace R N₂ ↘ Spec (.of R))
  let fstS :=
    pullback.fst (projectiveSpace S N₁ ↘ Spec (.of S)) (projectiveSpace S N₂ ↘ Spec (.of S))
  let sndS :=
    pullback.snd (projectiveSpace S N₁ ↘ Spec (.of S)) (projectiveSpace S N₂ ↘ Spec (.of S))
  have hUR : UR = fstR ⁻¹ᵁ UX_R ⊓ sndR ⁻¹ᵁ UT_R := nonvanishingLocus_segreCoordSection R N₁ N₂ k
  have hUS : US k = fstS ⁻¹ᵁ UX_S ⊓ sndS ⁻¹ᵁ UT_S := nonvanishingLocus_segreCoordSection S N₁ N₂ k
  have hf_pre : f ⁻¹ᵁ UR = US k := by
    rw [hUR, hUS, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    have h1 : f ≫ fstR = fstS ≫ projectiveSpaceBaseChangeMap R S N₁ := pullback.lift_fst _ _ _
    have h2 : f ≫ sndR = sndS ≫ projectiveSpaceBaseChangeMap R S N₂ := pullback.lift_snd _ _ _
    rw [h1, h2, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      projectiveSpaceBaseChangeMap_preimage_basicOpen,
      projectiveSpaceBaseChangeMap_preimage_basicOpen]
  have hpreL : (f ≫ segreEmbedding R N₁ N₂) ⁻¹ᵁ projectiveSpaceBasicOpen R M k = US k := by
    have hsegR : segreEmbedding R N₁ N₂ ⁻¹ᵁ projectiveSpaceBasicOpen R M k = UR :=
      (segreLineBundle R N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k
    rw [Scheme.Hom.comp_preimage, hsegR, hf_pre]
  have hpreR : (segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S M) ⁻¹ᵁ
      projectiveSpaceBasicOpen R M k = US k := by
    have hsegS : segreEmbedding S N₁ N₂ ⁻¹ᵁ projectiveSpaceBasicOpen S M k = US k :=
      (segreLineBundle S N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k
    rw [Scheme.Hom.comp_preimage, projectiveSpaceBaseChangeMap_preimage_basicOpen, hsegS]
  let gL := (f ≫ segreEmbedding R N₁ N₂).resLE (projectiveSpaceBasicOpen R M k) (US k) hpreL.symm.le
  let gR := (segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S M).resLE
    (projectiveSpaceBasicOpen R M k) (US k) hpreR.symm.le
  have hfacL : (US k).ι ≫ (f ≫ segreEmbedding R N₁ N₂) = gL ≫ (projectiveSpaceBasicOpen R M k).ι :=
    (Scheme.Hom.resLE_comp_ι _ hpreL.symm.le).symm
  have hfacR : (US k).ι ≫ (segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S M) =
      gR ≫ (projectiveSpaceBasicOpen R M k).ι :=
    (Scheme.Hom.resLE_comp_ι _ hpreR.symm.le).symm
  rw [hfacL, hfacR]
  congr 1
  rw [← cancel_mono (projectiveSpaceChartIsoSpec R M k).hom]
  have hring : ((f ≫ segreEmbedding R N₁ N₂).appLE (projectiveSpaceBasicOpen R M k) (US k)
        hpreL.symm.le).hom.comp (projectiveSpaceChartRingEquiv R M k).toRingHom =
      ((segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S M).appLE
        (projectiveSpaceBasicOpen R M k) (US k) hpreR.symm.le).hom.comp
        (projectiveSpaceChartRingEquiv R M k).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · have hL := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE f (segreEmbedding R N₁ N₂) (projectiveSpaceBasicOpen R M k) UR
          (US k) ((segreLineBundle R N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k).ge
          hf_pre.ge) (projectiveSpaceChartRingEquiv R M k (MvPolynomial.C r))
      have hR := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE (segreEmbedding S N₁ N₂) (projectiveSpaceBaseChangeMap R S M)
          (projectiveSpaceBasicOpen R M k) (projectiveSpaceBasicOpen S M k) (US k)
          (projectiveSpaceBaseChangeMap_preimage_basicOpen R S M k).ge
          ((segreLineBundle S N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k).ge)
        (projectiveSpaceChartRingEquiv R M k (MvPolynomial.C r))
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        CommRingCat.comp_apply] at hL hR ⊢
      rw [← hL, ← hR]
      have hφR := RingHom.congr_fun
        (app_comp_projectiveSpaceChartRingEquiv_of_resLE R (segreEmbedding R N₁ N₂) k UR
          ((segreLineBundle R N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k)
          ((segreLineBundle R N₁ N₂).projectiveSpaceChartHom R (segreCoordSection R N₁ N₂) k)
          ((segreLineBundle R N₁ N₂).resLE_toProjectiveSpace_comp_chartIsoSpec _ _ k))
        (MvPolynomial.C r)
      have hφS := RingHom.congr_fun
        (app_comp_projectiveSpaceChartRingEquiv_of_resLE S (segreEmbedding S N₁ N₂) k (US k)
          ((segreLineBundle S N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k)
          ((segreLineBundle S N₁ N₂).projectiveSpaceChartHom S (segreCoordSection S N₁ N₂) k)
          ((segreLineBundle S N₁ N₂).resLE_toProjectiveSpace_comp_chartIsoSpec _ _ k))
        (MvPolynomial.C (algebraMap R S r))
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hφR hφS
      rw [projectiveSpaceBaseChangeMap_appLE_chartRingEquiv, MvPolynomial.map_C, hφS, hφR,
        InvertibleSheaf.projectiveSpaceChartHom_C, InvertibleSheaf.projectiveSpaceChartHom_C]
      have happ_top : ∀ {T : Type u} [CommRing T] (X : Scheme.{u}) [X.Over (Spec (.of T))]
          (U : X.Opens) (t : T),
          (X.baseRingToStructurePresheaf T).app (op U) t =
            (X ↘ Spec (.of T)).appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of T)).inv t) := by
        intro T _ X _ U t
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
      have hf_over : f ≫ (pullback (projectiveSpace R N₁ ↘ Spec (.of R))
          (projectiveSpace R N₂ ↘ Spec (.of R)) ↘ Spec (.of R)) =
          (pullback (projectiveSpace S N₁ ↘ Spec (.of S))
            (projectiveSpace S N₂ ↘ Spec (.of S)) ↘ Spec (.of S)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
        change f ≫ sndR ≫ (projectiveSpace R N₂ ↘ Spec (.of R)) =
          (sndS ≫ (projectiveSpace S N₂ ↘ Spec (.of S))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R S))
        rw [pullback.lift_snd_assoc, Category.assoc,
          (isPullback_projectiveSpaceBaseChangeMap R S N₂).w, ← Category.assoc]
      have hLHS : f.appLE UR (US k) hf_pre.ge
          (((pullback (projectiveSpace R N₁ ↘ Spec (.of R))
              (projectiveSpace R N₂ ↘ Spec (.of R))).baseRingToStructurePresheaf R).app (op UR) r) =
          (f ≫ (pullback (projectiveSpace R N₁ ↘ Spec (.of R))
              (projectiveSpace R N₂ ↘ Spec (.of R)) ↘ Spec (.of R))).appLE ⊤ (US k) le_top
            ((Scheme.ΓSpecIso (.of R)).inv r) := by
        rw [happ_top _ UR r]
        have hc := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE f
            (pullback (projectiveSpace R N₁ ↘ Spec (.of R))
              (projectiveSpace R N₂ ↘ Spec (.of R)) ↘ Spec (.of R)) ⊤ UR (US k) le_top hf_pre.ge)
          ((Scheme.ΓSpecIso (.of R)).inv r)
        simpa only [CommRingCat.comp_apply] using hc
      have hRHS : ((pullback (projectiveSpace S N₁ ↘ Spec (.of S))
            (projectiveSpace S N₂ ↘ Spec (.of S))).baseRingToStructurePresheaf S).app (op (US k))
            (algebraMap R S r) =
          ((pullback (projectiveSpace S N₁ ↘ Spec (.of S))
              (projectiveSpace S N₂ ↘ Spec (.of S)) ↘ Spec (.of S)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R S))).appLE ⊤ (US k) le_top
            ((Scheme.ΓSpecIso (.of R)).inv r) := by
        rw [happ_top _ (US k) (algebraMap R S r)]
        have hc := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE
            (pullback (projectiveSpace S N₁ ↘ Spec (.of S))
              (projectiveSpace S N₂ ↘ Spec (.of S)) ↘ Spec (.of S))
            (Spec.map (CommRingCat.ofHom (algebraMap R S))) ⊤ ⊤ (US k) le_top le_top)
          ((Scheme.ΓSpecIso (.of R)).inv r)
        simp only [CommRingCat.comp_apply] at hc
        rw [← hc]
        have hnat := ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S))) r
        exact congrArg _ hnat
      have hEq_app : ∀ {g₁ g₂ : pullback (projectiveSpace S N₁ ↘ Spec (.of S))
            (projectiveSpace S N₂ ↘ Spec (.of S)) ⟶ Spec (.of R)} (_ : g₁ = g₂),
          g₁.appLE ⊤ (US k) le_top = g₂.appLE ⊤ (US k) le_top := by
        rintro _ _ rfl; rfl
      rw [hLHS, hRHS, hEq_app hf_over]
    · let k' := k.succAbove j
      let a := ((segreIndexEquiv N₁ N₂).symm k').1
      let b := ((segreIndexEquiv N₁ N₂).symm k').2
      have hL := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE f (segreEmbedding R N₁ N₂) (projectiveSpaceBasicOpen R M k) UR
          (US k) ((segreLineBundle R N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k).ge
          hf_pre.ge) (projectiveSpaceChartRingEquiv R M k (MvPolynomial.X j))
      have hR := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE (segreEmbedding S N₁ N₂) (projectiveSpaceBaseChangeMap R S M)
          (projectiveSpaceBasicOpen R M k) (projectiveSpaceBasicOpen S M k) (US k)
          (projectiveSpaceBaseChangeMap_preimage_basicOpen R S M k).ge
          ((segreLineBundle S N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k).ge)
        (projectiveSpaceChartRingEquiv R M k (MvPolynomial.X j))
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        CommRingCat.comp_apply] at hL hR ⊢
      rw [← hL, ← hR]
      have hφR := RingHom.congr_fun
        (app_comp_projectiveSpaceChartRingEquiv_of_resLE R (segreEmbedding R N₁ N₂) k UR
          ((segreLineBundle R N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k)
          ((segreLineBundle R N₁ N₂).projectiveSpaceChartHom R (segreCoordSection R N₁ N₂) k)
          ((segreLineBundle R N₁ N₂).resLE_toProjectiveSpace_comp_chartIsoSpec _ _ k))
        (MvPolynomial.X j)
      have hφS := RingHom.congr_fun
        (app_comp_projectiveSpaceChartRingEquiv_of_resLE S (segreEmbedding S N₁ N₂) k (US k)
          ((segreLineBundle S N₁ N₂).toProjectiveSpace_preimage_basicOpen _ _ k)
          ((segreLineBundle S N₁ N₂).projectiveSpaceChartHom S (segreCoordSection S N₁ N₂) k)
          ((segreLineBundle S N₁ N₂).resLE_toProjectiveSpace_comp_chartIsoSpec _ _ k))
        (MvPolynomial.X j)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hφR hφS
      rw [projectiveSpaceBaseChangeMap_appLE_chartRingEquiv, MvPolynomial.map_X, hφS, hφR]
      have hX_R : (segreLineBundle R N₁ N₂).projectiveSpaceChartHom R (segreCoordSection R N₁ N₂) k
            (MvPolynomial.X j) =
          fstR.appLE UX_R UR (by simp [hUR])
            (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a))) *
          sndR.appLE UT_R UR (by simp [hUR])
            (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b))) := by
        rw [InvertibleSheaf.projectiveSpaceChartHom_X]
        have hUX_eq : (projectiveSpaceTwistingOne R N₁).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R N₁ u) = UX_R :=
          nonvanishingLocus_projectiveSpaceCoordSection R N₁ u
        have hUT_eq : (projectiveSpaceTwistingOne R N₂).obj.nonvanishingLocus
            (projectiveSpaceCoordSection R N₂ v) = UT_R :=
          nonvanishingLocus_projectiveSpaceCoordSection R N₂ v
        have hsr := sectionRatio_tmul_pullback fstR sndR (projectiveSpaceTwistingOne R N₁)
          (projectiveSpaceTwistingOne R N₂)
          (projectiveSpaceCoordSection R N₁ u) (projectiveSpaceCoordSection R N₁ a)
          (projectiveSpaceCoordSection R N₂ v) (projectiveSpaceCoordSection R N₂ b)
          (by rw [hUX_eq, hUR]; exact inf_le_left)
          (by rw [hUT_eq, hUR]; exact inf_le_right) (le_rfl : UR ≤ UR)
        refine hsr.trans (congrArg₂ (· * ·) ?_ ?_)
        · rw [← chartHom_dehomogenize_X R N₁ u a,
            projectiveSpaceChartHom_self_eq_chartRingEquiv R N₁ u]
          exact ConcreteCategory.congr_hom
            (fstR.map_appLE (by rw [hUX_eq, hUR]; exact inf_le_left) (homOfLE hUX_eq.le).op) _
        · rw [← chartHom_dehomogenize_X R N₂ v b,
            projectiveSpaceChartHom_self_eq_chartRingEquiv R N₂ v]
          exact ConcreteCategory.congr_hom
            (sndR.map_appLE (by rw [hUT_eq, hUR]; exact inf_le_right) (homOfLE hUT_eq.le).op) _
      have hX_S : (segreLineBundle S N₁ N₂).projectiveSpaceChartHom S (segreCoordSection S N₁ N₂) k
            (MvPolynomial.X j) =
          fstS.appLE UX_S (US k) (by simp [hUS])
            (projectiveSpaceChartRingEquiv S N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a))) *
          sndS.appLE UT_S (US k) (by simp [hUS])
            (projectiveSpaceChartRingEquiv S N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b))) := by
        rw [InvertibleSheaf.projectiveSpaceChartHom_X]
        have hUX_eq : (projectiveSpaceTwistingOne S N₁).obj.nonvanishingLocus
            (projectiveSpaceCoordSection S N₁ u) = UX_S :=
          nonvanishingLocus_projectiveSpaceCoordSection S N₁ u
        have hUT_eq : (projectiveSpaceTwistingOne S N₂).obj.nonvanishingLocus
            (projectiveSpaceCoordSection S N₂ v) = UT_S :=
          nonvanishingLocus_projectiveSpaceCoordSection S N₂ v
        have hsr := sectionRatio_tmul_pullback fstS sndS (projectiveSpaceTwistingOne S N₁)
          (projectiveSpaceTwistingOne S N₂)
          (projectiveSpaceCoordSection S N₁ u) (projectiveSpaceCoordSection S N₁ a)
          (projectiveSpaceCoordSection S N₂ v) (projectiveSpaceCoordSection S N₂ b)
          (by rw [hUX_eq, hUS]; exact inf_le_left)
          (by rw [hUT_eq, hUS]; exact inf_le_right) (le_rfl : US k ≤ US k)
        refine hsr.trans (congrArg₂ (· * ·) ?_ ?_)
        · rw [← chartHom_dehomogenize_X S N₁ u a,
            projectiveSpaceChartHom_self_eq_chartRingEquiv S N₁ u]
          exact ConcreteCategory.congr_hom
            (fstS.map_appLE (by rw [hUX_eq, hUS]; exact inf_le_left) (homOfLE hUX_eq.le).op) _
        · rw [← chartHom_dehomogenize_X S N₂ v b,
            projectiveSpaceChartHom_self_eq_chartRingEquiv S N₂ v]
          exact ConcreteCategory.congr_hom
            (sndS.map_appLE (by rw [hUT_eq, hUS]; exact inf_le_right) (homOfLE hUT_eq.le).op) _
      rw [hX_R, hX_S, map_mul]
      have h1 : f.appLE UR (US k) hf_pre.ge
          (fstR.appLE UX_R UR (by simp [hUR])
            (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a)))) =
          fstS.appLE UX_S (US k) (by simp [hUS])
            (projectiveSpaceChartRingEquiv S N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a))) := by
        have hc1 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE f fstR UX_R UR (US k) (by simp [hUR]) hf_pre.ge)
          (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a)))
        have hc2 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE fstS (projectiveSpaceBaseChangeMap R S N₁) UX_R UX_S (US k)
            (projectiveSpaceBaseChangeMap_preimage_basicOpen R S N₁ u).ge (by simp [hUS]))
          (projectiveSpaceChartRingEquiv R N₁ u (TauCeti.dehomogenize u (MvPolynomial.X a)))
        simp only [CommRingCat.comp_apply] at hc1 hc2
        have hpre1 : US k ≤ (f ≫ fstR) ⁻¹ᵁ UX_R := by
          rw [Scheme.Hom.comp_preimage]
          exact hf_pre.ge.trans (Scheme.Hom.preimage_mono _ (by simp [hUR]))
        have hpre2 : US k ≤ (fstS ≫ projectiveSpaceBaseChangeMap R S N₁) ⁻¹ᵁ UX_R := by
          rw [Scheme.Hom.comp_preimage, projectiveSpaceBaseChangeMap_preimage_basicOpen, hUS]
          exact inf_le_left
        have hEq : ∀ {g₁ g₂ : pullback (projectiveSpace S N₁ ↘ Spec (.of S))
              (projectiveSpace S N₂ ↘ Spec (.of S)) ⟶ projectiveSpace R N₁}
            (_ : g₁ = g₂) {U V} (h₁ : V ≤ g₁ ⁻¹ᵁ U) (h₂ : V ≤ g₂ ⁻¹ᵁ U),
            g₁.appLE U V h₁ = g₂.appLE U V h₂ := by
          rintro g₁ _ rfl U V h₁ h₂; rfl
        rw [hc1, ConcreteCategory.congr_hom (hEq (pullback.lift_fst _ _ _) hpre1 hpre2) _, ← hc2,
          projectiveSpaceBaseChangeMap_appLE_chartRingEquiv]
        congr 2
        by_cases hau : a = u
        · rw [hau]
          simp [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hau
          rw [← hi]
          simp [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      have h2 : f.appLE UR (US k) hf_pre.ge
          (sndR.appLE UT_R UR (by simp [hUR])
            (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b)))) =
          sndS.appLE UT_S (US k) (by simp [hUS])
            (projectiveSpaceChartRingEquiv S N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b))) := by
        have hc1 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE f sndR UT_R UR (US k) (by simp [hUR]) hf_pre.ge)
          (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b)))
        have hc2 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE sndS (projectiveSpaceBaseChangeMap R S N₂) UT_R UT_S (US k)
            (projectiveSpaceBaseChangeMap_preimage_basicOpen R S N₂ v).ge (by simp [hUS]))
          (projectiveSpaceChartRingEquiv R N₂ v (TauCeti.dehomogenize v (MvPolynomial.X b)))
        simp only [CommRingCat.comp_apply] at hc1 hc2
        have hpre1 : US k ≤ (f ≫ sndR) ⁻¹ᵁ UT_R := by
          rw [Scheme.Hom.comp_preimage]
          exact hf_pre.ge.trans (Scheme.Hom.preimage_mono _ (by simp [hUR]))
        have hpre2 : US k ≤ (sndS ≫ projectiveSpaceBaseChangeMap R S N₂) ⁻¹ᵁ UT_R := by
          rw [Scheme.Hom.comp_preimage, projectiveSpaceBaseChangeMap_preimage_basicOpen, hUS]
          exact inf_le_right
        have hEq : ∀ {g₁ g₂ : pullback (projectiveSpace S N₁ ↘ Spec (.of S))
              (projectiveSpace S N₂ ↘ Spec (.of S)) ⟶ projectiveSpace R N₂}
            (_ : g₁ = g₂) {U V} (h₁ : V ≤ g₁ ⁻¹ᵁ U) (h₂ : V ≤ g₂ ⁻¹ᵁ U),
            g₁.appLE U V h₁ = g₂.appLE U V h₂ := by
          rintro g₁ _ rfl U V h₁ h₂; rfl
        rw [hc1, ConcreteCategory.congr_hom (hEq (pullback.lift_snd _ _ _) hpre1 hpre2) _, ← hc2,
          projectiveSpaceBaseChangeMap_appLE_chartRingEquiv]
        congr 2
        by_cases hbv : b = v
        · rw [hbv]
          simp [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hbv
          rw [← hi]
          simp [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      rw [h1, h2]
  refine ext_of_isAffine ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  have happ_res (h : pullback (projectiveSpace S N₁ ↘ Spec (.of S))
      (projectiveSpace S N₂ ↘ Spec (.of S)) ⟶ projectiveSpace R M)
      (hpre : h ⁻¹ᵁ projectiveSpaceBasicOpen R M k = US k) :
      (projectiveSpaceChartIsoSpec R M k).hom.appTop ≫
          (h.resLE (projectiveSpaceBasicOpen R M k) (US k) hpre.symm.le).appTop =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin M) R))).hom ≫
          CommRingCat.ofHom ((h.appLE (projectiveSpaceBasicOpen R M k) (US k) hpre.symm.le).hom.comp
            (projectiveSpaceChartRingEquiv R M k).toRingHom) ≫
          (US k).topIso.inv := by
    have hchart : (projectiveSpaceChartIsoSpec R M k).hom.appTop =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin M) R))).hom ≫
          CommRingCat.ofHom (projectiveSpaceChartRingEquiv R M k).toRingHom ≫
          (projectiveSpaceBasicOpen R M k).topIso.inv :=
      projectiveSpaceChartIsoSpec_hom_appTop R M k
    rw [hchart, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc]
    have hcomm_res :=
      topIso_inv_comp_resLE_appTop h (projectiveSpaceBasicOpen R M k) (US k) hpre.symm.le
    rw [Category.assoc, hcomm_res, ← Category.assoc]
    rfl
  change (projectiveSpaceChartIsoSpec R M k).hom.appTop ≫ gL.appTop =
    (projectiveSpaceChartIsoSpec R M k).hom.appTop ≫ gR.appTop
  rw [happ_res (f ≫ segreEmbedding R N₁ N₂) hpreL,
    happ_res (segreEmbedding S N₁ N₂ ≫ projectiveSpaceBaseChangeMap R S M) hpreR, hring]

/-- Base change of a homogeneous ideal containing all Segre quadrics still contains all Segre
quadrics. -/
theorem mem_mapHomogeneousIdeal_segreQuadric {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal)
    (a c : Fin (N₁ + 1)) (b d : Fin (N₂ + 1)) :
    segreQuadric S N₁ N₂ a c b d ∈ (mapHomogeneousIdeal S I).toIdeal := by
  rw [mapHomogeneousIdeal_toIdeal, ← map_segreQuadric R N₁ N₂ (algebraMap R S)]
  exact Ideal.mem_map_of_mem _ (hI a c b d)

/-- Compatibility of `segreFactorization` with coefficient base change `R → S`. -/
theorem segreFactorization_comp_pullbackMap {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    segreFactorization S N₁ N₂ (mapHomogeneousIdeal S I)
        (mem_mapHomogeneousIdeal_segreQuadric R N₁ N₂ I hI) ≫
      pullback.map (projectiveSpace S N₁ ↘ Spec (.of S)) (projectiveSpace S N₂ ↘ Spec (.of S))
        (projectiveSpace R N₁ ↘ Spec (.of R)) (projectiveSpace R N₂ ↘ Spec (.of R))
        (projectiveSpaceBaseChangeMap R S N₁) (projectiveSpaceBaseChangeMap R S N₂)
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (isPullback_projectiveSpaceBaseChangeMap R S N₁).w.symm
        (isPullback_projectiveSpaceBaseChangeMap R S N₂).w.symm =
    projBaseChangeMap S I ≫ segreFactorization R N₁ N₂ I hI := by
  rw [← cancel_mono (segreEmbedding R N₁ N₂), Category.assoc, Category.assoc,
    segreEmbedding_comp_projectiveSpaceBaseChangeMap, ← Category.assoc,
    segreFactorization_comp_segreEmbedding, segreFactorization_comp_segreEmbedding,
    projClosedImmersion_comp_projectiveSpaceBaseChangeMap]

/-- The first Segre projection commutes with coefficient base change `R → S`. -/
theorem segreFactorization_fst_baseChange {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    projBaseChangeMap S I ≫
        (segreFactorization R N₁ N₂ I hI ≫
          pullback.fst (projectiveSpace R N₁ ↘ Spec (.of R))
            (projectiveSpace R N₂ ↘ Spec (.of R))) =
      (segreFactorization S N₁ N₂ (mapHomogeneousIdeal S I)
          (mem_mapHomogeneousIdeal_segreQuadric R N₁ N₂ I hI) ≫
        pullback.fst (projectiveSpace S N₁ ↘ Spec (.of S))
          (projectiveSpace S N₂ ↘ Spec (.of S))) ≫
        projectiveSpaceBaseChangeMap R S N₁ := by
  rw [← Category.assoc, ← segreFactorization_comp_pullbackMap, Category.assoc, Category.assoc,
    pullback.lift_fst]

/-- The second Segre projection commutes with coefficient base change `R → S`. -/
theorem segreFactorization_snd_baseChange {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N₁ * N₂ + N₁ + N₂ + 1)) R))
    (hI : ∀ a c b d, segreQuadric R N₁ N₂ a c b d ∈ I.toIdeal) :
    projBaseChangeMap S I ≫
        (segreFactorization R N₁ N₂ I hI ≫
          pullback.snd (projectiveSpace R N₁ ↘ Spec (.of R))
            (projectiveSpace R N₂ ↘ Spec (.of R))) =
      (segreFactorization S N₁ N₂ (mapHomogeneousIdeal S I)
          (mem_mapHomogeneousIdeal_segreQuadric R N₁ N₂ I hI) ≫
        pullback.snd (projectiveSpace S N₁ ↘ Spec (.of S))
          (projectiveSpace S N₂ ↘ Spec (.of S))) ≫
        projectiveSpaceBaseChangeMap R S N₂ := by
  rw [← Category.assoc, ← segreFactorization_comp_pullbackMap, Category.assoc, Category.assoc,
    pullback.lift_snd]

end SegreBaseChange

end AlgebraicGeometry

end
