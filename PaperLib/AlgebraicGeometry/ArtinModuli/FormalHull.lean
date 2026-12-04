module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HullEffectivize

/-!
# Formal Versal Hulls for Artin Stacks (Stage 1 of Artin's Representability Theorem)

Building on `HullEffectivize` (multi-step transitions, limit ring `H.hullRing = S ⧸ ⨅ n, H.I n`,
Chevalley cofinality, and effectivization `exists_effective_hullObj`), this module proves
stack-level formal versality and packages the Stage 1 headline theorem:

1. **Small-extension lifting** (`exists_smallExtension_ringLift`, `shear_correct_smallExtension`,
   `lift_smallExtension_hullObj`): given a small extension `π : A' ⟶ A` in
   `ArtinLocalAlg.{0, u} ℤ k`, minimal-ideal lifting (`H.minimal`), Rim–Schlessinger gluing
   (`stackRS_glue_right`), shearing (`smallExtensionShearIso`), tangent surjectivity
   (`H.tangent_surj`), and Rim–Schlessinger isomorphism descent (`stackRS_glue_iso_right`) produce
   a coherent lift `(g', β)` matching any given `(g, y', α)` on `Spec A`;
2. **Full formal versality & residue-field transport**: small-extension induction
   (`of_surjective_of_isIso_of_isSmallExtension`) yields formal versality along all surjections in
   `ArtinLocalAlg.{0, u} ℤ k` (`isStackFormallyVersalOver_of_isSmallExtension`), and transport along
   `residueEquivOfSurjKerMax` yields `IsStackFormallyVersalAt 𝒳 xHat ⟨maximalIdeal R, …⟩`;
3. **Stage 1 headline theorem**: `StackFormalVersalHull`, `exists_stackFormalVersalHull`, and
   `exists_formalVersalHull_data`.

## Main declarations

- Small-extension lifting: `ker_sq_eq_bot_of_isSmallExtension`, `exists_smallExtension_ringLift`,
  `shear_correct_smallExtension`, `lift_smallExtension_hullObj`.
- Formal versality and residue-field transport: `IsStackFormallyVersalOver`,
  `isStackFormallyVersalOver_of_isSmallExtension`, `residueEquivOfSurjKerMax`,
  `isStackFormallyVersalAt_of_isStackFormallyVersalOver`.
- Stage 1 formal versal hull: `StackFormalVersalHull`, `StackFormalVersalHull.ring`,
  `StackFormalVersalHull.aug`, `StackFormalVersalHull.isLocalRing`,
  `StackFormalVersalHull.isAdicComplete`, `StackFormalVersalHull.isStackFormallyVersalAt`,
  `exists_stackFormalVersalHull`, `exists_formalVersalHull_data`.
-/

@[expose] public section

open CategoryTheory Limits Opposite IsLocalRing DualNumber

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)
open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg
open PaperLib.AlgebraicGeometry.ArtinModuli

attribute [local instance] uliftCategory

/-! ### 1. Stack-Level Small-Extension Lifting via Minimality, Shearing, and Descent -/

section SmallExtensionLifting

/-- Square-zero property of the kernel of a small extension. -/
lemma ker_sq_eq_bot_of_isSmallExtension {k : Type u} [Field k] {A' A : ArtinLocalAlg.{0, u} ℤ k}
    {π : A' ⟶ A} (hsmall : IsSmallExtension π) :
    RingHom.ker π.hom.left.hom.toRingHom ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two]
  have hker_le : RingHom.ker π.hom.left.hom.toRingHom ≤ IsLocalRing.maximalIdeal A'.obj.left := by
    rw [← ArtinLocalAlg.ker_augmentation A']
    intro x hx
    have hx' : π.hom.left.hom x = 0 := hx
    rw [RingHom.mem_ker, ← ArtinLocalAlg.augmentation_hom_apply π x, hx', map_zero]
  exact (Ideal.mul_mono_left hker_le).trans hsmall.maximalIdeal_mul_ker.le

variable {𝒳 : SchPseudofunctor.{u}} [IsInGroupoids 𝒳] [HasStackRimSchlessinger 𝒳]
  {k : Type u} [Field k] [Finite k]
  {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}

omit [IsInGroupoids 𝒳] in
/-- **Minimal-ideal ring lift**: given `u_n : H.artin n ⟶ A`, a small extension `π : A' ⟶ A`,
and `y' ∈ 𝒳(Spec A')` agreeing with `(Spec u_n)^* (H.obj n)` over `Spec A`, there exists an
initial lift `u'_0 : H.artin (n + 1) ⟶ A'` with `u'_0 ≫ π = H.stepHom n ≫ u_n`. -/
lemma exists_smallExtension_ringLift (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ)
    {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A) (hsmall : IsSmallExtension π)
    (u_n : H.artin n ⟶ A)
    (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of A'.obj.left)))))
    (α_n : (𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.obj (H.obj n) ≅
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y') :
    ∃ u'_0 : H.artin (n + 1) ⟶ A', u'_0 ≫ π = H.stepHom n ≫ u_n := by
  classical
  let S := MvPowerSeries (Fin H.d) H.C.ring
  let 𝔪 : Ideal S := IsLocalRing.maximalIdeal S
  let P := ArtinLocalAlg.pullback u_n π hsmall.surjective
  let p₁ : P ⟶ H.artin n := ArtinLocalAlg.pullbackFst u_n π hsmall.surjective
  let p₂ : P ⟶ A' := ArtinLocalAlg.pullbackSnd u_n π hsmall.surjective
  have hp₁_small : IsSmallExtension p₁ := IsSmallExtension.pullbackFst u_n hsmall
  have hdata := artinPullback_ringData u_n π hsmall.surjective
  have hπ_sq : RingHom.ker π.hom.left.hom.toRingHom ^ 2 = ⊥ :=
    ker_sq_eq_bot_of_isSmallExtension hsmall
  obtain ⟨wP, eP₁_raw, _, _⟩ :=
    stackRS_glue_right 𝒳
      (CommRingCat.ofHom p₁.hom.left.hom.toRingHom)
      (CommRingCat.ofHom p₂.hom.left.hom.toRingHom)
      (CommRingCat.ofHom u_n.hom.left.hom.toRingHom)
      (CommRingCat.ofHom π.hom.left.hom.toRingHom)
      hdata.1 hdata.2.1 hdata.2.2 hsmall.surjective hπ_sq (H.obj n) y' α_n
  let eP₁ : (𝒳.map (artinHomSpec p₁).op.toLoc).toFunctor.obj wP ≅ H.obj n := eP₁_raw
  let βP : (𝒳.map (artinAugSpec P).op.toLoc).toFunctor.obj wP ≅ x₀ :=
    mcIso wP (artinHomSpec p₁) (artinAugSpec (H.artin n)) (artinAugSpec P)
      (artinAugSpec_comp_artinHomSpecZ p₁) ≪≫
      (𝒳.map (artinAugSpec (H.artin n)).op.toLoc).toFunctor.mapIso eP₁ ≪≫ H.framing n
  let ηP : (stackDeformFunctorZ 𝒳 x₀).obj P :=
    _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ P) ⟨wP, βP⟩
  have hηP_map : (stackDeformFunctorZ 𝒳 x₀).map p₁ ηP = H.deformClass n := by
    apply _root_.Quotient.sound
    refine ⟨eP₁, ?_⟩
    dsimp only [βP, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    rw [Iso.inv_hom_id_assoc]
  have hmk_aug : (H.artin n).augmentation.toRingHom.comp (Ideal.Quotient.mk (H.I n)) =
      cohenPowAug H.C.toUnramifiedCohenRing H.d := by
    ext s
    exact quotArtin_augmentation_mk H.C.toUnramifiedCohenRing H.d (H.I n)
      (H.I_le_max n) ⟨n + 2, H.pow_le n⟩ s
  obtain ⟨ψ, hψ_comp, hψ_aug⟩ := lift_cohenPow_along_surjective
    H.C.toUnramifiedCohenRing H.d p₁ hp₁_small.surjective
    (Ideal.Quotient.mk (H.I n)) hmk_aug
  have hp₁ψ_surj : Function.Surjective (p₁.hom.left.hom.toRingHom.comp ψ) := by
    rw [hψ_comp]; exact Ideal.Quotient.mk_surjective
  rcases surjective_or_ker_eq_of_smallExtension H.C.toUnramifiedCohenRing H.d p₁ hp₁_small
      ψ hψ_aug hp₁ψ_surj with
    hψ_surj | hker_eq
  · let K : Ideal S := RingHom.ker ψ
    have hK_le : K ≤ H.I n := fun s hs ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 := RingHom.congr_fun hψ_comp s
      change p₁.hom.left.hom (ψ s) = Ideal.Quotient.mk (H.I n) s at h1
      rw [← h1, RingHom.mem_ker.mp hs, map_zero]
      rfl
    have hK_mul : 𝔪 * H.I n ≤ K := by
      rw [Ideal.mul_le]
      intro a ha b hb
      rw [RingHom.mem_ker, map_mul]
      have haP : ψ a ∈ IsLocalRing.maximalIdeal P.obj.left := by
        rw [← ArtinLocalAlg.ker_augmentation P, RingHom.mem_ker]
        have h1 := RingHom.congr_fun hψ_aug a
        change P.augmentation (ψ a) = cohenPowAug H.C.toUnramifiedCohenRing H.d a at h1
        rw [h1, ← RingHom.mem_ker, ker_cohenPowAug]
        exact ha
      have hbP : ψ b ∈ RingHom.ker p₁.hom.left.hom := by
        rw [RingHom.mem_ker]
        have h1 := RingHom.congr_fun hψ_comp b
        change p₁.hom.left.hom (ψ b) = Ideal.Quotient.mk (H.I n) b at h1
        rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr hb]
        rfl
      rw [← Ideal.mem_bot, ← hp₁_small.maximalIdeal_mul_ker]
      exact Ideal.mul_mem_mul haP hbP
    have hK_max : K ≤ 𝔪 := hK_le.trans (H.I_le_max n)
    have hK_pow : ∃ N, 𝔪 ^ N ≤ K :=
      ⟨n + 3, by rw [pow_succ']; exact (Ideal.mul_mono_right (H.pow_le n)).trans hK_mul⟩
    let AK := quotArtin H.C.toUnramifiedCohenRing H.d K hK_max hK_pow
    let eRing : (S ⧸ K) ≃+* P.obj.left := RingHom.quotientKerEquivOfSurjective hψ_surj
    let eHom : AK ⟶ P := ArtinLocalAlg.homMk' (intAlgHomOfRingHom eRing.toRingHom) <| by
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
      change P.augmentation (ψ s) = AK.augmentation (Ideal.Quotient.mk K s)
      rw [quotArtin_augmentation_mk]
      exact RingHom.congr_fun hψ_aug s
    have heHom_apply : ∀ s : S, eHom.hom.left.hom (Ideal.Quotient.mk K s) = ψ s := fun s ↦ by
      dsimp only [eHom]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
    let qK : AK ⟶ H.artin n := quotArtinHom H.C.toUnramifiedCohenRing H.d hK_le
    have heHom_comp : eHom ≫ p₁ = qK := by
      apply ArtinLocalAlg.hom_ext
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
      change p₁.hom.left.hom (eHom.hom.left.hom (Ideal.Quotient.mk K s)) =
        qK.hom.left.hom (Ideal.Quotient.mk K s)
      rw [heHom_apply, quotArtinHom_apply_mk]
      exact RingHom.congr_fun hψ_comp s
    have heHom_iso : IsIso eHom :=
      (isIso_iff_bijective (f := eHom)).mpr (by
        have heq : (eHom.hom.left.hom : (S ⧸ K) → P.obj.left) = eRing := by
          ext x
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
          exact heHom_apply s
        rw [heq]; exact eRing.bijective)
    let ηK : (stackDeformFunctorZ 𝒳 x₀).obj AK := (stackDeformFunctorZ 𝒳 x₀).map (inv eHom) ηP
    have hηK : (stackDeformFunctorZ 𝒳 x₀).map qK ηK =
        H.deformClass n := by
      have h1 : (stackDeformFunctorZ 𝒳 x₀).map qK ((stackDeformFunctorZ 𝒳 x₀).map (inv eHom) ηP) =
          (stackDeformFunctorZ 𝒳 x₀).map (inv eHom ≫ qK) ηP := by
        rw [CategoryTheory.Functor.map_comp]; rfl
      rw [h1, ← heHom_comp, IsIso.inv_hom_id_assoc]
      exact hηP_map
    have hI_le_K : H.I (n + 1) ≤ K := H.minimal n K hK_mul hK_le ⟨ηK, hηK⟩
    refine ⟨quotArtinHom H.C.toUnramifiedCohenRing H.d hI_le_K ≫ eHom ≫ p₂, ?_⟩
    rw [Category.assoc, Category.assoc, ← ArtinLocalAlg.pullback_condition u_n π hsmall.surjective,
      ← Category.assoc eHom, heHom_comp, ← Category.assoc, quotArtinHom_comp]
  · have hker_I : H.I n ≤ RingHom.ker ψ := fun s hs ↦ by
      rw [hker_eq, hψ_comp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
    let secRing : (H.artin n).obj.left →+* P.obj.left :=
      Ideal.Quotient.lift (H.I n) ψ fun s hs ↦ RingHom.mem_ker.mp (hker_I hs)
    let sec : H.artin n ⟶ P := ArtinLocalAlg.homMk' (intAlgHomOfRingHom secRing) <| by
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := H.I n) x
      change P.augmentation (ψ s) = (H.artin n).augmentation (Ideal.Quotient.mk (H.I n) s)
      rw [quotArtin_augmentation_mk]
      exact RingHom.congr_fun hψ_aug s
    have hsec_comp : sec ≫ p₁ = 𝟙 (H.artin n) := by
      apply ArtinLocalAlg.hom_ext
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := H.I n) x
      change p₁.hom.left.hom (sec.hom.left.hom (Ideal.Quotient.mk (H.I n) s)) =
        Ideal.Quotient.mk (H.I n) s
      have hsec_mk : sec.hom.left.hom (Ideal.Quotient.mk (H.I n) s) = ψ s := by
        dsimp only [sec]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
      rw [hsec_mk]
      exact RingHom.congr_fun hψ_comp s
    refine ⟨H.stepHom n ≫ sec ≫ p₂, ?_⟩
    rw [Category.assoc, Category.assoc, ← ArtinLocalAlg.pullback_condition u_n π hsmall.surjective,
      ← Category.assoc sec, hsec_comp, Category.id_comp]

/-- **Shearing correction with full 2-cell coherence**: given an initial lift
`u'_0 : H.artin (n + 1) ⟶ A'` with `u'_0 ≫ π = H.stepHom n ≫ u_n` and a target isomorphism
`α_tgt : (Spec (H.stepHom n ≫ u_n))^* (H.obj (n + 1)) ≅ (Spec π)^* y'`, shearing by a tangent
vector from `H.tangent_surj` produces `u'_1 : H.artin (n + 1) ⟶ A'` and
`β₁ : (Spec u'_1)^* (H.obj (n + 1)) ≅ y'` satisfying exact coherence on `Spec A`. -/
lemma shear_correct_smallExtension (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ)
    {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A) (hsmall : IsSmallExtension π)
    (u_n : H.artin n ⟶ A) (u'_0 : H.artin (n + 1) ⟶ A')
    (hu'_0 : u'_0 ≫ π = H.stepHom n ≫ u_n)
    (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of A'.obj.left)))))
    (α_tgt : (𝒳.map (artinHomSpec (H.stepHom n ≫ u_n)).op.toLoc).toFunctor.obj (H.obj (n + 1)) ≅
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y') :
    ∃ (u'_1 : H.artin (n + 1) ⟶ A') (hu'_1 : u'_1 ≫ π = H.stepHom n ≫ u_n)
      (β₁ : (𝒳.map (artinHomSpec u'_1).op.toLoc).toFunctor.obj (H.obj (n + 1)) ≅ y'),
      (mcIso (H.obj (n + 1)) (artinHomSpec u'_1) (artinHomSpec π)
        (artinHomSpec (H.stepHom n ≫ u_n))
        (by rw [← artinHomSpec_comp, hu'_1])).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β₁.hom = α_tgt.hom := by
  classical
  have _ : HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH0_stackDeformFunctorZ 𝒳 x₀
  have _ : HasSchlessingerH2 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH2_stackDeformFunctorZ 𝒳 x₀
  let z₁ := (𝒳.map (artinHomSpec u'_0).op.toLoc).toFunctor.obj (H.obj (n + 1))
  let α₁ : (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj z₁ ≅
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y' :=
    (mcIso (H.obj (n + 1)) (artinHomSpec u'_0) (artinHomSpec π)
      (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_0])).symm ≪≫ α_tgt
  let Q := ArtinLocalAlg.pullback π π hsmall.surjective
  let q₁ : Q ⟶ A' := ArtinLocalAlg.pullbackFst π π hsmall.surjective
  let q₂ : Q ⟶ A' := ArtinLocalAlg.pullbackSnd π π hsmall.surjective
  have hQ_comm : q₁ ≫ π = q₂ ≫ π := ArtinLocalAlg.pullback_condition π π hsmall.surjective
  have hQ_data := artinPullback_ringData π π hsmall.surjective
  have hπ_sq : RingHom.ker π.hom.left.hom.toRingHom ^ 2 = ⊥ :=
    ker_sq_eq_bot_of_isSmallExtension hsmall
  obtain ⟨Z, ζ₁_raw, ζ₂_raw, hZ_coh⟩ :=
    stackRS_glue_right 𝒳
      (CommRingCat.ofHom q₁.hom.left.hom.toRingHom)
      (CommRingCat.ofHom q₂.hom.left.hom.toRingHom)
      (CommRingCat.ofHom π.hom.left.hom.toRingHom)
      (CommRingCat.ofHom π.hom.left.hom.toRingHom)
      hQ_data.1 hQ_data.2.1 hQ_data.2.2 hsmall.surjective hπ_sq z₁ y' α₁
  let ζ₁ : (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.obj Z ≅ z₁ := ζ₁_raw
  let ζ₂ : (𝒳.map (artinHomSpec q₂).op.toLoc).toFunctor.obj Z ≅ y' := ζ₂_raw
  obtain ⟨_, t, ht0, htker, htmul⟩ := (isSmallExtension_iff π).mp hsmall
  let D := ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers ℤ k))
    (toResidue_surjective (dualNumbers ℤ k))
  let r₁ : D ⟶ A' := ArtinLocalAlg.pullbackFst _ _ _
  let r₂ : D ⟶ dualNumbers ℤ k := ArtinLocalAlg.pullbackSnd _ _ _
  let σ : D ≅ Q := smallExtensionShearIso π hsmall ht0 htker htmul
  have hσ_fst : σ.hom ≫ q₁ = r₁ := smallExtensionShearIso_hom_comp_fst π hsmall ht0 htker htmul
  have hσ_inv_fst : σ.inv ≫ r₁ = q₁ := smallExtensionShearIso_inv_comp_fst π hsmall ht0 htker htmul
  let Z' : 𝒳.obj (.mk (op (Spec (CommRingCat.of D.obj.left)))) :=
    (𝒳.map (artinHomSpec σ.inv).op.toLoc).toFunctor.obj Z
  have hr₁_σ : artinHomSpec r₁ ≫ artinHomSpec σ.inv = artinHomSpec q₁ := by
    rw [← artinHomSpec_comp, hσ_inv_fst]
  let ζ₁' : (𝒳.map (artinHomSpec r₁).op.toLoc).toFunctor.obj Z' ≅ z₁ :=
    (mcIso Z (artinHomSpec σ.inv) (artinHomSpec r₁) (artinHomSpec q₁) hr₁_σ).symm ≪≫ ζ₁
  let β_z₁ : (𝒳.map (artinAugSpec A').op.toLoc).toFunctor.obj z₁ ≅ x₀ :=
    (mcIso (H.obj (n + 1)) (artinHomSpec u'_0) (artinAugSpec A')
      (artinAugSpec (H.artin (n + 1))) (artinAugSpec_comp_artinHomSpecZ u'_0)).symm ≪≫
      H.framing (n + 1)
  let β_Z' : (𝒳.map (artinAugSpec D).op.toLoc).toFunctor.obj Z' ≅ x₀ :=
    mcIso Z' (artinHomSpec r₁) (artinAugSpec A') (artinAugSpec D)
      (artinAugSpec_comp_artinHomSpecZ r₁) ≪≫
      (𝒳.map (artinAugSpec A').op.toLoc).toFunctor.mapIso ζ₁' ≪≫ β_z₁
  let Z₂ := (𝒳.map (artinHomSpec r₂).op.toLoc).toFunctor.obj Z'
  let β_Z₂ : (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.obj Z₂ ≅ x₀ :=
    (mcIso Z' (artinHomSpec r₂) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec D)
      (artinAugSpec_comp_artinHomSpecZ r₂)).symm ≪≫ β_Z'
  let v : TangentSpace (stackDeformFunctorZ 𝒳 x₀) :=
    ⟨_root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ (dualNumbers ℤ k)) ⟨Z₂, β_Z₂⟩⟩
  obtain ⟨δ, hδ⟩ := H.tangent_surj v
  let δ' : H.artin (n + 1) ⟶ dualNumbers ℤ k := H.quotHom (Nat.zero_le (n + 1)) ≫ δ
  have hδ'_map : (stackDeformFunctorZ 𝒳 x₀).map δ' (H.deformClass (n + 1)) = v.val := by
    have h1 : (stackDeformFunctorZ 𝒳 x₀).map δ' (H.deformClass (n + 1)) =
        (stackDeformFunctorZ 𝒳 x₀).map δ
          ((stackDeformFunctorZ 𝒳 x₀).map (H.quotHom (Nat.zero_le (n + 1)))
            (H.deformClass (n + 1))) := by
      dsimp only [δ']; rw [CategoryTheory.Functor.map_comp]; rfl
    rw [h1, H.quotHom_map_deformClass (Nat.zero_le (n + 1)), hδ]
  let hD : H.artin (n + 1) ⟶ D :=
    (ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers ℤ k))
      (toResidue_surjective (dualNumbers ℤ k))).lift u'_0 δ'
      ((eq_toResidue _).trans (eq_toResidue _).symm)
  have hhD₁ : hD ≫ r₁ = u'_0 := (ArtinLocalAlg.isPullback _ _ _).lift_fst _ _ _
  have hhD₂ : hD ≫ r₂ = δ' := (ArtinLocalAlg.isPullback _ _ _).lift_snd _ _ _
  let W₁ : 𝒳.obj (.mk (op (Spec (CommRingCat.of D.obj.left)))) :=
    (𝒳.map (artinHomSpec hD).op.toLoc).toFunctor.obj (H.obj (n + 1))
  let Φ₁ : (𝒳.map (artinHomSpec r₁).op.toLoc).toFunctor.obj W₁ ≅
      (𝒳.map (artinHomSpec r₁).op.toLoc).toFunctor.obj Z' :=
    (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₁) (artinHomSpec u'_0)
      (by rw [← artinHomSpec_comp, hhD₁])).symm ≪≫ ζ₁'.symm
  obtain ⟨Φ₂_raw, hΦ₂_raw⟩ := _root_.Quotient.exact hδ'_map
  let Φ₂ : (𝒳.map (artinHomSpec r₂).op.toLoc).toFunctor.obj W₁ ≅
      (𝒳.map (artinHomSpec r₂).op.toLoc).toFunctor.obj Z' :=
    (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₂) (artinHomSpec δ')
      (by rw [← artinHomSpec_comp, hhD₂])).symm ≪≫ Φ₂_raw
  have hD_data := artinPullback_ringData (toResidue A') (toResidue (dualNumbers ℤ k))
    (toResidue_surjective (dualNumbers ℤ k))
  have hΦ₁_frame :
      (𝒳.map (artinAugSpec A').op.toLoc).toFunctor.map Φ₁.hom ≫
        (mcIso Z' (artinHomSpec r₁) (artinAugSpec A') (artinAugSpec D)
          (artinAugSpec_comp_artinHomSpecZ r₁)).inv ≫ β_Z'.hom =
      (mcIso W₁ (artinHomSpec r₁) (artinAugSpec A') (artinAugSpec D)
        (artinAugSpec_comp_artinHomSpecZ r₁)).inv ≫
        (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinAugSpec D)
          (artinAugSpec (H.artin (n + 1))) (artinAugSpec_comp_artinHomSpecZ hD)).inv ≫
        (H.framing (n + 1)).hom := by
    dsimp only [Φ₁, β_Z', β_z₁, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((𝒳.map _).toFunctor.map ζ₁'.inv), ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc,
      mcIso_pentagon_inv (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₁)
        (artinAugSpec A') (artinHomSpec u'_0) (artinAugSpec D) (artinAugSpec (H.artin (n + 1)))
        (by rw [← artinHomSpec_comp, hhD₁]) (artinAugSpec_comp_artinHomSpecZ r₁)
        (artinAugSpec_comp_artinHomSpecZ u'_0),
      Category.assoc]
  have hΦ₂_frame :
      (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map Φ₂.hom ≫
        (mcIso Z' (artinHomSpec r₂) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec D)
          (artinAugSpec_comp_artinHomSpecZ r₂)).inv ≫ β_Z'.hom =
      (mcIso W₁ (artinHomSpec r₂) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec D)
        (artinAugSpec_comp_artinHomSpecZ r₂)).inv ≫
        (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinAugSpec D)
          (artinAugSpec (H.artin (n + 1))) (artinAugSpec_comp_artinHomSpecZ hD)).inv ≫
        (H.framing (n + 1)).hom := by
    dsimp only [Φ₂, Iso.trans_hom, Iso.symm_hom]
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    have hraw : (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map Φ₂_raw.hom ≫
        β_Z₂.hom =
        (mcIso (H.obj (n + 1)) (artinHomSpec δ') (artinAugSpec (dualNumbers ℤ k))
          (artinAugSpec (H.artin (n + 1))) (artinAugSpec_comp_artinHomSpecZ δ')).inv ≫
          (H.framing (n + 1)).hom := hΦ₂_raw
    dsimp only [β_Z₂, Iso.trans_hom, Iso.symm_hom] at hraw
    rw [hraw, ← Category.assoc,
      mcIso_pentagon_inv (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₂)
        (artinAugSpec (dualNumbers ℤ k)) (artinHomSpec δ') (artinAugSpec D)
        (artinAugSpec (H.artin (n + 1))) (by rw [← artinHomSpec_comp, hhD₂])
        (artinAugSpec_comp_artinHomSpecZ r₂) (artinAugSpec_comp_artinHomSpecZ δ'),
      Category.assoc]
  have hglue_compat :
      (𝒳.map (Spec.map (CommRingCat.ofHom
          (toResidue A').hom.left.hom.toRingHom)).op.toLoc).toFunctor.map Φ₁.hom ≫
        (mcIso Z' (Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom ≫
            CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso Z' (Spec.map (CommRingCat.ofHom r₂.hom.left.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom (toResidue (dualNumbers ℤ k)).hom.left.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom ≫
            CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom))
          (by rw [← Spec.map_comp, hD_data.1])).hom =
      (mcIso W₁ (Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom))
        (Spec.map (CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom))
        (Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom ≫
          CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom))
        (by rw [← Spec.map_comp])).inv ≫
        (mcIso W₁ (Spec.map (CommRingCat.ofHom r₂.hom.left.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom (toResidue (dualNumbers ℤ k)).hom.left.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom ≫
            CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom))
          (by rw [← Spec.map_comp, hD_data.1])).hom ≫
        (𝒳.map (Spec.map (CommRingCat.ofHom
          (toResidue (dualNumbers ℤ k)).hom.left.hom.toRingHom)).op.toLoc).toFunctor.map
            Φ₂.hom := by
    have haugA : Spec.map (CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom) =
        artinAugSpec A' := by
      rw [artinAugSpec_eq]; congr 1; apply CommRingCat.hom_ext; ext x
      exact DFunLike.congr_fun (toResidue_hom_left_hom A') x
    have haugEps : Spec.map (CommRingCat.ofHom
        (toResidue (dualNumbers ℤ k)).hom.left.hom.toRingHom) = artinAugSpec (dualNumbers ℤ k) := by
      rw [artinAugSpec_eq]; congr 1; apply CommRingCat.hom_ext; ext x
      exact DFunLike.congr_fun (toResidue_hom_left_hom (dualNumbers ℤ k)) x
    have haugD : Spec.map (CommRingCat.ofHom r₁.hom.left.hom.toRingHom ≫
        CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom) = artinAugSpec D := by
      rw [Spec.map_comp, haugA]; exact artinAugSpec_comp_artinHomSpecZ r₁
    suffices ∀ (f₁ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A'.obj.left))
        (f₂ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (dualNumbers ℤ k).obj.left))
        (fD : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of D.obj.left))
        (hf₁ : f₁ = artinAugSpec A') (hf₂ : f₂ = artinAugSpec (dualNumbers ℤ k))
        (hfD : fD = artinAugSpec D)
        (hc₁ : f₁ ≫ artinHomSpec r₁ = fD) (hc₂ : f₂ ≫ artinHomSpec r₂ = fD),
        (𝒳.map f₁.op.toLoc).toFunctor.map Φ₁.hom ≫
          (mcIso Z' (artinHomSpec r₁) f₁ fD hc₁).inv ≫
          (mcIso Z' (artinHomSpec r₂) f₂ fD hc₂).hom =
        (mcIso W₁ (artinHomSpec r₁) f₁ fD hc₁).inv ≫
          (mcIso W₁ (artinHomSpec r₂) f₂ fD hc₂).hom ≫
          (𝒳.map f₂.op.toLoc).toFunctor.map Φ₂.hom by
      exact this _ _ _ haugA haugEps haugD _ _
    rintro _ _ _ rfl rfl rfl hc₁ hc₂
    have heq : (𝒳.map (artinAugSpec A').op.toLoc).toFunctor.map Φ₁.hom ≫
          (mcIso Z' (artinHomSpec r₁) (artinAugSpec A') (artinAugSpec D) hc₁).inv ≫ β_Z'.hom =
        (mcIso W₁ (artinHomSpec r₁) (artinAugSpec A') (artinAugSpec D) hc₁).inv ≫
          (mcIso W₁ (artinHomSpec r₂) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec D) hc₂).hom ≫
          (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map Φ₂.hom ≫
          (mcIso Z' (artinHomSpec r₂) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec D) hc₂).inv ≫
          β_Z'.hom := by
      rw [hΦ₁_frame, hΦ₂_frame, Iso.hom_inv_id_assoc]
    have hcancel := congrArg (· ≫ β_Z'.inv ≫
      (mcIso Z' (artinHomSpec r₂) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec D) hc₂).hom) heq
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id] using hcancel
  obtain ⟨Φ, hΦ₁_eq, _⟩ :=
    stackRS_glue_iso_right 𝒳
      (CommRingCat.ofHom r₁.hom.left.hom.toRingHom)
      (CommRingCat.ofHom r₂.hom.left.hom.toRingHom)
      (CommRingCat.ofHom (toResidue A').hom.left.hom.toRingHom)
      (CommRingCat.ofHom (toResidue (dualNumbers ℤ k)).hom.left.hom.toRingHom)
      hD_data.1 hD_data.2.1 hD_data.2.2
      (toResidue_surjective (dualNumbers ℤ k)) (ker_toResidue_dualNumbers_sq k)
      Φ₁ Φ₂ hglue_compat
  let hQ : H.artin (n + 1) ⟶ Q := hD ≫ σ.hom
  have hσ_spec : artinHomSpec σ.hom ≫ artinHomSpec σ.inv = 𝟙 _ := by
    rw [← artinHomSpec_comp, σ.inv_hom_id, artinHomSpec_id]
  let Ψ : (𝒳.map (artinHomSpec hQ).op.toLoc).toFunctor.obj (H.obj (n + 1)) ≅ Z :=
    mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec σ.hom) (artinHomSpec hQ)
      (by rw [← artinHomSpec_comp]) ≪≫
      (𝒳.map (artinHomSpec σ.hom).op.toLoc).toFunctor.mapIso Φ ≪≫
      (mcIso Z (artinHomSpec σ.inv) (artinHomSpec σ.hom) (𝟙 _) hσ_spec).symm ≪≫
      mapIdIso Z rfl
  let u'_1 : H.artin (n + 1) ⟶ A' := hQ ≫ q₂
  have hu'_1 : u'_1 ≫ π = H.stepHom n ≫ u_n := by
    dsimp only [u'_1, hQ]
    rw [Category.assoc, Category.assoc, ← hQ_comm, ← Category.assoc σ.hom, hσ_fst,
      ← Category.assoc hD, hhD₁, hu'_0]
  have hq₁_comp : hQ ≫ q₁ = u'_0 := by
    dsimp only [hQ]; rw [Category.assoc, hσ_fst, hhD₁]
  let β₁ : (𝒳.map (artinHomSpec u'_1).op.toLoc).toFunctor.obj (H.obj (n + 1)) ≅ y' :=
    mcIso (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₂) (artinHomSpec u'_1)
      (by rw [← artinHomSpec_comp]) ≪≫
      (𝒳.map (artinHomSpec q₂).op.toLoc).toFunctor.mapIso Ψ ≪≫ ζ₂
  refine ⟨u'_1, hu'_1, β₁, ?_⟩
  have hΨ_q₁ :
      (mcIso (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₁) (artinHomSpec u'_0)
        (by rw [← artinHomSpec_comp, hq₁_comp])).hom ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map Ψ.hom ≫ ζ₁.hom = 𝟙 z₁ := by
    dsimp only [Ψ, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hq₁_σ : artinHomSpec q₁ ≫ artinHomSpec σ.hom = artinHomSpec r₁ := by
      rw [← artinHomSpec_comp, hσ_fst]
    have hp1 := mcIso_pentagon (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec σ.hom)
      (artinHomSpec q₁) (artinHomSpec hQ) (artinHomSpec r₁) (artinHomSpec u'_0)
      (by rw [← artinHomSpec_comp]) hq₁_σ (by rw [← artinHomSpec_comp, hq₁_comp])
    have hnatΦ := mcIso_naturality Φ.hom (artinHomSpec σ.hom) (artinHomSpec q₁)
      (artinHomSpec r₁) hq₁_σ
    have hp2 := mcIso_pentagon Z (artinHomSpec σ.inv) (artinHomSpec σ.hom)
      (artinHomSpec q₁) (𝟙 _) (artinHomSpec r₁) (artinHomSpec q₁) hσ_spec hq₁_σ
      (Category.comp_id _)
    have hΦ₁_val : (𝒳.map (artinHomSpec r₁).op.toLoc).toFunctor.map Φ.hom = Φ₁.hom := hΦ₁_eq
    have hZ_mid : (mcIso Z' (artinHomSpec σ.hom) (artinHomSpec q₁) (artinHomSpec r₁) hq₁_σ).hom ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
          (mcIso Z (artinHomSpec σ.inv) (artinHomSpec σ.hom) (𝟙 _) hσ_spec).inv ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map (mapIdIso Z rfl).hom =
        (mcIso Z (artinHomSpec σ.inv) (artinHomSpec r₁) (artinHomSpec q₁) hr₁_σ).inv := by
      rw [← Category.comp_id (mcIso Z (artinHomSpec σ.inv) (artinHomSpec r₁) (artinHomSpec q₁)
          hr₁_σ).inv,
        Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, ← hp2, Category.assoc,
        Category.assoc, ← Category.assoc ((𝒳.map _).toFunctor.map (mcIso _ _ _ _ _).hom),
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, mcIso_mapIdIso_left Z rfl (artinHomSpec q₁)]
    calc
      (mcIso (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₁) (artinHomSpec u'_0)
          (by rw [← artinHomSpec_comp, hq₁_comp])).hom ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
          (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec σ.hom) (artinHomSpec hQ)
            (by rw [← artinHomSpec_comp])).hom ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
          ((𝒳.map (artinHomSpec σ.hom).op.toLoc).toFunctor.map Φ.hom) ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
          (mcIso Z (artinHomSpec σ.inv) (artinHomSpec σ.hom) (𝟙 _) hσ_spec).inv ≫
        (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map (mapIdIso Z rfl).hom ≫
        ζ₁.hom
        = (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₁) (artinHomSpec u'_0)
            (by rw [← artinHomSpec_comp, hhD₁])).hom ≫
          ((mcIso W₁ (artinHomSpec σ.hom) (artinHomSpec q₁) (artinHomSpec r₁) hq₁_σ).hom ≫
            (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
              ((𝒳.map (artinHomSpec σ.hom).op.toLoc).toFunctor.map Φ.hom)) ≫
          (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
            (mcIso Z (artinHomSpec σ.inv) (artinHomSpec σ.hom) (𝟙 _) hσ_spec).inv ≫
          (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map (mapIdIso Z rfl).hom ≫
          ζ₁.hom := by
            rw [← Category.assoc (mcIso (H.obj (n + 1)) (artinHomSpec hQ) _ _ _).hom, hp1]
            simp only [Category.assoc]
            rfl
      _ = (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₁) (artinHomSpec u'_0)
            (by rw [← artinHomSpec_comp, hhD₁])).hom ≫
          (𝒳.map (artinHomSpec r₁).op.toLoc).toFunctor.map Φ.hom ≫
          ((mcIso Z' (artinHomSpec σ.hom) (artinHomSpec q₁) (artinHomSpec r₁) hq₁_σ).hom ≫
            (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map
              (mcIso Z (artinHomSpec σ.inv) (artinHomSpec σ.hom) (𝟙 _) hσ_spec).inv ≫
            (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map (mapIdIso Z rfl).hom) ≫
          ζ₁.hom := by
            rw [← hnatΦ]
            simp only [Category.assoc]
      _ = (mcIso (H.obj (n + 1)) (artinHomSpec hD) (artinHomSpec r₁) (artinHomSpec u'_0)
            (by rw [← artinHomSpec_comp, hhD₁])).hom ≫
          Φ₁.hom ≫
          (mcIso Z (artinHomSpec σ.inv) (artinHomSpec r₁) (artinHomSpec q₁) hr₁_σ).inv ≫
          ζ₁.hom := by
            rw [hΦ₁_val, hZ_mid]
      _ = 𝟙 z₁ := by
            dsimp only [Φ₁, ζ₁', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
            simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
            rfl
  let qπ := artinHomSpec (q₁ ≫ π)
  have hq₁π : artinHomSpec π ≫ artinHomSpec q₁ = qπ := by rw [← artinHomSpec_comp]
  have hq₂π : artinHomSpec π ≫ artinHomSpec q₂ = qπ := by rw [← artinHomSpec_comp, ← hQ_comm]
  have h_all_eq : qπ ≫ artinHomSpec hQ = artinHomSpec (H.stepHom n ≫ u_n) := by
    rw [← artinHomSpec_comp, ← Category.assoc, hq₁_comp, hu'_0]
  have hLHS : (mcIso (H.obj (n + 1)) (artinHomSpec u'_1) (artinHomSpec π)
        (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_1])).hom ≫
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β₁.hom =
      (mcIso (H.obj (n + 1)) (artinHomSpec hQ) qπ (artinHomSpec (H.stepHom n ≫ u_n))
        h_all_eq).hom ≫
      (𝒳.map qπ.op.toLoc).toFunctor.map Ψ.hom ≫
      (mcIso Z (artinHomSpec q₂) (artinHomSpec π) qπ hq₂π).hom ≫
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₂.hom := by
    dsimp only [β₁, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp]
    have hp := mcIso_pentagon (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₂)
      (artinHomSpec π) (artinHomSpec u'_1) qπ (artinHomSpec (H.stepHom n ≫ u_n))
      (by rw [← artinHomSpec_comp]) hq₂π (by rw [← artinHomSpec_comp, hu'_1])
    have hnat := mcIso_naturality Ψ.hom (artinHomSpec q₂) (artinHomSpec π) qπ hq₂π
    calc
      (mcIso (H.obj (n + 1)) (artinHomSpec u'_1) (artinHomSpec π)
          (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_1])).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
          (mcIso (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₂) (artinHomSpec u'_1)
            (by rw [← artinHomSpec_comp])).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
          ((𝒳.map (artinHomSpec q₂).op.toLoc).toFunctor.map Ψ.hom) ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₂.hom
        = (mcIso (H.obj (n + 1)) (artinHomSpec hQ) qπ (artinHomSpec (H.stepHom n ≫ u_n))
            h_all_eq).hom ≫
          ((mcIso ((𝒳.map (artinHomSpec hQ).op.toLoc).toFunctor.obj (H.obj (n + 1)))
            (artinHomSpec q₂) (artinHomSpec π) qπ hq₂π).hom ≫
            (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
              ((𝒳.map (artinHomSpec q₂).op.toLoc).toFunctor.map Ψ.hom)) ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₂.hom := by
            rw [← Category.assoc (mcIso (H.obj (n + 1)) (artinHomSpec u'_1) _ _ _).hom, hp]
            simp only [Category.assoc]
      _ = _ := by
            rw [← hnat]
            simp only [Category.assoc]
  have hZ_coh' :
      (mcIso Z (artinHomSpec q₂) (artinHomSpec π) qπ hq₂π).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₂.hom =
      (mcIso Z (artinHomSpec q₁) (artinHomSpec π) qπ hq₁π).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₁.hom ≫ α₁.hom := hZ_coh.symm
  rw [hLHS, hZ_coh']
  have hRHS :
      (mcIso (H.obj (n + 1)) (artinHomSpec hQ) qπ (artinHomSpec (H.stepHom n ≫ u_n))
        h_all_eq).hom ≫
      (𝒳.map qπ.op.toLoc).toFunctor.map Ψ.hom ≫
      (mcIso Z (artinHomSpec q₁) (artinHomSpec π) qπ hq₁π).hom ≫
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₁.hom =
      (mcIso (H.obj (n + 1)) (artinHomSpec u'_0) (artinHomSpec π)
        (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_0])).hom := by
    have hp := mcIso_pentagon (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₁)
      (artinHomSpec π) (artinHomSpec u'_0) qπ (artinHomSpec (H.stepHom n ≫ u_n))
      (by rw [← artinHomSpec_comp, hq₁_comp]) hq₁π (by rw [← artinHomSpec_comp, hu'_0])
    have hnat := mcIso_naturality Ψ.hom (artinHomSpec q₁) (artinHomSpec π) qπ hq₁π
    calc
      (mcIso (H.obj (n + 1)) (artinHomSpec hQ) qπ (artinHomSpec (H.stepHom n ≫ u_n))
          h_all_eq).hom ≫
        (𝒳.map qπ.op.toLoc).toFunctor.map Ψ.hom ≫
        (mcIso Z (artinHomSpec q₁) (artinHomSpec π) qπ hq₁π).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₁.hom
        = ((mcIso (H.obj (n + 1)) (artinHomSpec hQ) qπ (artinHomSpec (H.stepHom n ≫ u_n))
              h_all_eq).hom ≫
            (mcIso ((𝒳.map (artinHomSpec hQ).op.toLoc).toFunctor.obj (H.obj (n + 1)))
              (artinHomSpec q₁) (artinHomSpec π) qπ hq₁π).hom) ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
            ((𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map Ψ.hom) ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₁.hom := by
            rw [← Category.assoc ((𝒳.map qπ.op.toLoc).toFunctor.map Ψ.hom), hnat]
            simp only [Category.assoc]
      _ = (mcIso (H.obj (n + 1)) (artinHomSpec u'_0) (artinHomSpec π)
            (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_0])).hom ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
            ((mcIso (H.obj (n + 1)) (artinHomSpec hQ) (artinHomSpec q₁) (artinHomSpec u'_0)
              (by rw [← artinHomSpec_comp, hq₁_comp])).hom ≫
              (𝒳.map (artinHomSpec q₁).op.toLoc).toFunctor.map Ψ.hom ≫ ζ₁.hom) := by
            rw [← hp]
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = _ := by rw [hΨ_q₁, CategoryTheory.Functor.map_id, Category.comp_id]
  have hRHS' :
      ((mcIso (H.obj (n + 1)) (artinHomSpec hQ) qπ (artinHomSpec (H.stepHom n ≫ u_n))
          h_all_eq).hom ≫
        (𝒳.map qπ.op.toLoc).toFunctor.map Ψ.hom ≫
        (mcIso Z (artinHomSpec q₁) (artinHomSpec π) qπ hq₁π).hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map ζ₁.hom) ≫ α₁.hom =
      (mcIso (H.obj (n + 1)) (artinHomSpec u'_0) (artinHomSpec π)
        (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_0])).hom ≫ α₁.hom :=
    congrArg (· ≫ α₁.hom) hRHS
  simp only [Category.assoc] at hRHS' ⊢
  rw [hRHS']
  dsimp only [α₁, Iso.trans_hom, Iso.symm_hom]
  rw [Iso.hom_inv_id_assoc]

/-- **Small-extension formal versality of `(H.hullRing, xHat)`**: every small extension `π : A' ⟶ A`
in `ArtinLocalAlg.{0, u} ℤ k` admits a coherent lift `(g', β)` matching any given `(g, y', α)`. -/
theorem lift_smallExtension_hullObj (H : SchlessingerHullSeq 𝒳 x₀)
    (xHat : 𝒳.obj (.mk (op (Spec (CommRingCat.of H.hullRing)))))
    (e : ∀ n : ℕ, (𝒳.map (H.toArtinSpec n).op.toLoc).toFunctor.obj xHat ≅ H.obj n)
    (he_step : ∀ n : ℕ,
      (mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n)) (H.toArtinSpec n)
        (H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n))).hom ≫
        (𝒳.map (artinHomSpec (H.stepHom n)).op.toLoc).toFunctor.map (e (n + 1)).hom ≫
        (H.trans n).hom = (e n).hom)
    {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A) (hsmall : IsSmallExtension π)
    (g : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of H.hullRing))
    (hg : artinAugSpec A ≫ g = H.hullAugSpec)
    (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of A'.obj.left)))))
    (α : (𝒳.map g.op.toLoc).toFunctor.obj xHat ≅
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y') :
    ∃ (g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of H.hullRing))
      (hg' : artinHomSpec π ≫ g' = g)
      (β : (𝒳.map g'.op.toLoc).toFunctor.obj xHat ≅ y'),
      (mcIso xHat g' (artinHomSpec π) g hg').hom ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β.hom = α.hom := by
  classical
  let uHom : CommRingCat.of H.hullRing ⟶ CommRingCat.of A.obj.left := Spec.preimage g
  have hu_spec : Spec.map uHom = g := Spec.map_preimage g
  let u : H.hullRing →+* A.obj.left := uHom.hom
  have hu_aug : A.augmentation.toRingHom.comp u = H.hullAug := by
    have hspec : Spec.map (uHom ≫ CommRingCat.ofHom A.augmentation.toRingHom) =
        Spec.map (CommRingCat.ofHom H.hullAug) := by
      rw [Spec.map_comp, hu_spec]
      exact hg
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  let φ : MvPowerSeries (Fin H.d) H.C.ring →+* A.obj.left :=
    u.comp (Ideal.Quotient.mk H.limitIdeal)
  have hφ_aug : A.augmentation.toRingHom.comp φ = cohenPowAug H.C.toUnramifiedCohenRing H.d := by
    ext s
    change A.augmentation (u (Ideal.Quotient.mk H.limitIdeal s)) =
      cohenPowAug H.C.toUnramifiedCohenRing H.d s
    have h1 := RingHom.congr_fun hu_aug (Ideal.Quotient.mk H.limitIdeal s)
    exact h1.trans (H.hullAug_mk s)
  obtain ⟨M, hM⟩ := exists_maximalIdeal_pow_eq_bot_artin A
  have hker_le : H.limitIdeal ⊔
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring) ^ M ≤ RingHom.ker φ := by
    refine sup_le ?_ ?_
    · intro s hs
      rw [RingHom.mem_ker]
      change u (Ideal.Quotient.mk H.limitIdeal s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
    · have hmax_map : (IsLocalRing.maximalIdeal (MvPowerSeries (Fin H.d) H.C.ring)).map φ ≤
          IsLocalRing.maximalIdeal A.obj.left := by
        rw [Ideal.map_le_iff_le_comap]
        intro s hs
        rw [Ideal.mem_comap, ← ArtinLocalAlg.ker_augmentation A, RingHom.mem_ker]
        have h1 := RingHom.congr_fun hφ_aug s
        change A.augmentation (φ s) = cohenPowAug H.C.toUnramifiedCohenRing H.d s at h1
        rw [h1, ← RingHom.mem_ker, ker_cohenPowAug]
        exact hs
      intro s hs
      rw [RingHom.mem_ker, ← Ideal.mem_bot, ← hM]
      exact Ideal.pow_right_mono hmax_map M (by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hs)
  obtain ⟨n, hn⟩ := H.exists_chevalley_le M
  have hIn_ker : H.I n ≤ RingHom.ker φ := hn.trans hker_le
  let u_nRing : (H.artin n).obj.left →+* A.obj.left :=
    Ideal.Quotient.lift (H.I n) φ fun s hs ↦ RingHom.mem_ker.mp (hIn_ker hs)
  let u_n : H.artin n ⟶ A := ArtinLocalAlg.homMk' (intAlgHomOfRingHom u_nRing) <| by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := H.I n) x
    change A.augmentation (φ s) = (H.artin n).augmentation (Ideal.Quotient.mk (H.I n) s)
    rw [quotArtin_augmentation_mk]
    exact RingHom.congr_fun hφ_aug s
  have hu_n_spec : artinHomSpec u_n ≫ H.toArtinSpec n = g := by
    rw [← hu_spec, artinHomSpec_eq, H.toArtinSpec_eq, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext s
    change u_n.hom.left.hom (Ideal.Quotient.mk (H.I n) s) = φ s
    dsimp only [u_n]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
  let α_n : (𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.obj (H.obj n) ≅
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y' :=
    ((𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.mapIso (e n)).symm ≪≫
      (mcIso xHat (H.toArtinSpec n) (artinHomSpec u_n) g hu_n_spec).symm ≪≫ α
  obtain ⟨u'_0, hu'_0⟩ := exists_smallExtension_ringLift H n π hsmall u_n y' α_n
  let α_tgt : (𝒳.map (artinHomSpec (H.stepHom n ≫ u_n)).op.toLoc).toFunctor.obj (H.obj (n + 1)) ≅
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y' :=
    mcIso (H.obj (n + 1)) (artinHomSpec (H.stepHom n)) (artinHomSpec u_n)
      (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp]) ≪≫
      (𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.mapIso (H.trans n) ≪≫ α_n
  obtain ⟨u'_1, hu'_1, β₁, hβ₁⟩ :=
    shear_correct_smallExtension H n π hsmall u_n u'_0 hu'_0 y' α_tgt
  let g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of H.hullRing) :=
    artinHomSpec u'_1 ≫ H.toArtinSpec (n + 1)
  have hstep_to : artinHomSpec (H.stepHom n) ≫ H.toArtinSpec (n + 1) = H.toArtinSpec n :=
    H.artinHomSpec_quotHom_comp_toArtinSpec (Nat.le_succ n)
  have hg' : artinHomSpec π ≫ g' = g := by
    dsimp only [g']
    rw [← Category.assoc, ← artinHomSpec_comp, hu'_1, artinHomSpec_comp, Category.assoc,
      hstep_to, hu_n_spec]
  let β : (𝒳.map g'.op.toLoc).toFunctor.obj xHat ≅ y' :=
    mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec u'_1) g' rfl ≪≫
      (𝒳.map (artinHomSpec u'_1).op.toLoc).toFunctor.mapIso (e (n + 1)) ≪≫ β₁
  refine ⟨g', hg', β, ?_⟩
  dsimp only [β, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  simp only [CategoryTheory.Functor.map_comp]
  have hp1 := mcIso_pentagon xHat (H.toArtinSpec (n + 1)) (artinHomSpec u'_1) (artinHomSpec π) g'
    (artinHomSpec (H.stepHom n ≫ u_n)) g rfl (by rw [← artinHomSpec_comp, hu'_1]) hg'
  have hnat1 := mcIso_naturality (e (n + 1)).hom (artinHomSpec u'_1) (artinHomSpec π)
    (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_1])
  have hnat2 := mcIso_naturality (e (n + 1)).hom (artinHomSpec (H.stepHom n)) (artinHomSpec u_n)
    (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp])
  have hp2 := mcIso_pentagon xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n))
    (artinHomSpec u_n) (H.toArtinSpec n) (artinHomSpec (H.stepHom n ≫ u_n)) g
    hstep_to (by rw [← artinHomSpec_comp]) hu_n_spec
  calc
    (mcIso xHat g' (artinHomSpec π) g hg').hom ≫
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
        (mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec u'_1) g' rfl).hom ≫
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
        ((𝒳.map (artinHomSpec u'_1).op.toLoc).toFunctor.map (e (n + 1)).hom) ≫
      (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β₁.hom
      = (mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n ≫ u_n)) g
          (by rw [artinHomSpec_comp, Category.assoc, hstep_to, hu_n_spec])).hom ≫
        ((mcIso ((𝒳.map (H.toArtinSpec (n + 1)).op.toLoc).toFunctor.obj xHat)
          (artinHomSpec u'_1) (artinHomSpec π) (artinHomSpec (H.stepHom n ≫ u_n))
          (by rw [← artinHomSpec_comp, hu'_1])).hom ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map
            ((𝒳.map (artinHomSpec u'_1).op.toLoc).toFunctor.map (e (n + 1)).hom)) ≫
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β₁.hom := by
          rw [← Category.assoc (mcIso xHat g' _ _ _).hom, hp1]
          simp only [Category.assoc]
    _ = (mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n ≫ u_n)) g
          (by rw [artinHomSpec_comp, Category.assoc, hstep_to, hu_n_spec])).hom ≫
        (𝒳.map (artinHomSpec (H.stepHom n ≫ u_n)).op.toLoc).toFunctor.map (e (n + 1)).hom ≫
        ((mcIso (H.obj (n + 1)) (artinHomSpec u'_1) (artinHomSpec π)
          (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp, hu'_1])).hom ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β₁.hom) := by
          rw [← hnat1]
          simp only [Category.assoc]
    _ = ((mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n ≫ u_n)) g
            (by rw [artinHomSpec_comp, Category.assoc, hstep_to, hu_n_spec])).hom ≫
          (mcIso ((𝒳.map (H.toArtinSpec (n + 1)).op.toLoc).toFunctor.obj xHat)
            (artinHomSpec (H.stepHom n)) (artinHomSpec u_n)
            (artinHomSpec (H.stepHom n ≫ u_n)) (by rw [← artinHomSpec_comp])).hom) ≫
        (𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.map
          ((𝒳.map (artinHomSpec (H.stepHom n)).op.toLoc).toFunctor.map (e (n + 1)).hom) ≫
        (𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.map (H.trans n).hom ≫ α_n.hom := by
          rw [hβ₁]
          dsimp only [α_tgt, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
          rw [← Category.assoc ((𝒳.map _).toFunctor.map (e (n + 1)).hom), hnat2]
          simp only [Category.assoc]
    _ = (mcIso xHat (H.toArtinSpec n) (artinHomSpec u_n) g hu_n_spec).hom ≫
        (𝒳.map (artinHomSpec u_n).op.toLoc).toFunctor.map
          ((mcIso xHat (H.toArtinSpec (n + 1)) (artinHomSpec (H.stepHom n)) (H.toArtinSpec n)
            hstep_to).hom ≫
            (𝒳.map (artinHomSpec (H.stepHom n)).op.toLoc).toFunctor.map (e (n + 1)).hom ≫
            (H.trans n).hom) ≫ α_n.hom := by
          rw [← hp2]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = α.hom := by
          rw [he_step n]
          dsimp only [α_n, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_inv]
          rw [← Category.assoc ((𝒳.map _).toFunctor.map (e n).hom),
            ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Iso.hom_inv_id_assoc]

end SmallExtensionLifting

/-! ### 2. Full Formal Versality Along Surjections & Residue-Field Transport -/

section FullVersalityAndTransport

/-- Formal versality of `x ∈ 𝒳(Spec B)` over an explicit residue field `k` with closed point
`κ : Spec k ⟶ Spec B` along all surjections in `ArtinLocalAlg.{0, u} ℤ k`. -/
def IsStackFormallyVersalOver (𝒳 : SchPseudofunctor.{u}) {B k : Type u} [CommRing B] [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B)))))
    (κ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B)) : Prop :=
  ∀ {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A),
    Function.Surjective π.hom.left.hom →
    ∀ (g : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of B)),
      artinAugSpec A ≫ g = κ →
    ∀ (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of A'.obj.left)))))
      (α : (𝒳.map g.op.toLoc).toFunctor.obj x ≅
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y'),
      ∃ (g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of B))
        (hg' : artinHomSpec π ≫ g' = g)
        (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
        (mcIso x g' (artinHomSpec π) g hg').hom ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β.hom = α.hom

/-- **Small-extension reduction for stack formal versality**: if `x ∈ 𝒳(Spec B)` lifts along all
small extensions in `ArtinLocalAlg.{0, u} ℤ k`, then it is formally versal along all surjections
in `ArtinLocalAlg.{0, u} ℤ k`. -/
theorem isStackFormallyVersalOver_of_isSmallExtension (𝒳 : SchPseudofunctor.{u})
    {B k : Type u} [CommRing B] [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B)))))
    (κ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B))
    (hSmall : ∀ {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A),
      IsSmallExtension π →
      ∀ (g : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of B)),
        artinAugSpec A ≫ g = κ →
      ∀ (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of A'.obj.left)))))
        (α : (𝒳.map g.op.toLoc).toFunctor.obj x ≅
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y'),
        ∃ (g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of B))
          (hg' : artinHomSpec π ≫ g' = g)
          (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
          (mcIso x g' (artinHomSpec π) g hg').hom ≫
            (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β.hom = α.hom) :
    IsStackFormallyVersalOver 𝒳 x κ := by
  intro A' A π hπ
  refine of_surjective_of_isIso_of_isSmallExtension
    (P := fun {X Y} (q : X ⟶ Y) ↦
      ∀ (g : Spec (CommRingCat.of Y.obj.left) ⟶ Spec (CommRingCat.of B)),
        artinAugSpec Y ≫ g = κ →
      ∀ (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of X.obj.left)))))
        (α : (𝒳.map g.op.toLoc).toFunctor.obj x ≅
          (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.obj y'),
        ∃ (g' : Spec (CommRingCat.of X.obj.left) ⟶ Spec (CommRingCat.of B))
          (hg' : artinHomSpec q ≫ g' = g)
          (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
          (mcIso x g' (artinHomSpec q) g hg').hom ≫
            (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.map β.hom = α.hom)
    ?_ (fun hq ↦ hSmall _ hq) ?_ hπ
  · intro X Y e he g _ y' α
    let g' : Spec (CommRingCat.of X.obj.left) ⟶ Spec (CommRingCat.of B) :=
      artinHomSpec (inv e) ≫ g
    have hg' : artinHomSpec e ≫ g' = g := by
      dsimp only [g']
      rw [← Category.assoc, ← artinHomSpec_comp, IsIso.inv_hom_id, artinHomSpec_id,
        Category.id_comp]
    have he_inv : artinHomSpec (inv e) ≫ artinHomSpec e = 𝟙 _ := by
      rw [← artinHomSpec_comp, IsIso.hom_inv_id, artinHomSpec_id]
    have he_hom : artinHomSpec e ≫ artinHomSpec (inv e) = 𝟙 _ := by
      rw [← artinHomSpec_comp, IsIso.inv_hom_id, artinHomSpec_id]
    let β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y' :=
      mcIso x g (artinHomSpec (inv e)) g' rfl ≪≫
        (𝒳.map (artinHomSpec (inv e)).op.toLoc).toFunctor.mapIso α ≪≫
        (mcIso y' (artinHomSpec e) (artinHomSpec (inv e)) (𝟙 _) he_inv).symm ≪≫
        mapIdIso y' rfl
    refine ⟨g', hg', β, ?_⟩
    dsimp only [β, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp]
    have hp1 := mcIso_pentagon x g (artinHomSpec (inv e)) (artinHomSpec e) g' (𝟙 _) g
      rfl he_hom hg'
    have hnatα := mcIso_naturality α.hom (artinHomSpec (inv e)) (artinHomSpec e) (𝟙 _) he_hom
    have hp2 := mcIso_pentagon y' (artinHomSpec e) (artinHomSpec (inv e)) (artinHomSpec e)
      (𝟙 _) (𝟙 _) (artinHomSpec e) he_inv he_hom (Category.comp_id _)
    have hmid :
        (mcIso ((𝒳.map (artinHomSpec e).op.toLoc).toFunctor.obj y')
          (artinHomSpec (inv e)) (artinHomSpec e) (𝟙 _) he_hom).hom ≫
        (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.map
          (mcIso y' (artinHomSpec e) (artinHomSpec (inv e)) (𝟙 _) he_inv).inv ≫
        (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.map (mapIdIso y' rfl).hom =
        (mapIdIso ((𝒳.map (artinHomSpec e).op.toLoc).toFunctor.obj y') rfl).hom := by
      have h1 : (mcIso y' (artinHomSpec e) (𝟙 _) (artinHomSpec e) (Category.id_comp _)).hom ≫
          (mcIso ((𝒳.map (artinHomSpec e).op.toLoc).toFunctor.obj y')
            (artinHomSpec (inv e)) (artinHomSpec e) (𝟙 _) he_hom).hom =
          (mcIso y' (𝟙 _) (artinHomSpec e) (artinHomSpec e) (Category.comp_id _)).hom ≫
          (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.map
            (mcIso y' (artinHomSpec e) (artinHomSpec (inv e)) (𝟙 _) he_inv).hom := hp2.symm
      have h2 := congrArg ((mcIso y' (artinHomSpec e) (𝟙 _) (artinHomSpec e)
        (Category.id_comp _)).inv ≫ · ≫
        (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.map
          (mcIso y' (artinHomSpec e) (artinHomSpec (inv e)) (𝟙 _) he_inv).inv ≫
        (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.map (mapIdIso y' rfl).hom) h1
      simp only [Iso.inv_hom_id_assoc, Category.assoc] at h2
      rw [h2, ← Category.assoc ((𝒳.map _).toFunctor.map (mcIso _ _ _ _ _).hom),
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, mcIso_mapIdIso_left y' rfl (artinHomSpec e), Category.comp_id]
      have h3 := mcIso_mapIdIso_right y' (artinHomSpec e) rfl (Category.id_comp _)
      rw [← Category.comp_id (mcIso y' (artinHomSpec e) (𝟙 _) (artinHomSpec e) _).inv,
        ← h3, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (mcIso x g' (artinHomSpec e) g hg').hom, hp1, Category.assoc,
      ← Category.assoc (mcIso ((𝒳.map g.op.toLoc).toFunctor.obj x) (artinHomSpec (inv e))
        (artinHomSpec e) (𝟙 _) he_hom).hom,
      ← hnatα, Category.assoc, hmid, mapIdIso_naturality α.hom rfl,
      ← Category.assoc, mcIso_mapIdIso_right x g rfl (Category.id_comp _), Category.id_comp]
  · intro X Y Z f₁ f₂ ih₁ ih₂ g hg y' α
    let y₁ := (𝒳.map (artinHomSpec f₁).op.toLoc).toFunctor.obj y'
    let α₂ : (𝒳.map g.op.toLoc).toFunctor.obj x ≅
        (𝒳.map (artinHomSpec f₂).op.toLoc).toFunctor.obj y₁ :=
      α ≪≫ mcIso y' (artinHomSpec f₁) (artinHomSpec f₂) (artinHomSpec (f₁ ≫ f₂))
        (artinHomSpec_comp f₁ f₂).symm
    obtain ⟨g₁, hg₁, β₂, hβ₂⟩ := ih₂ g hg y₁ α₂
    have hg₁_aug : artinAugSpec Y ≫ g₁ = κ := by
      rw [← artinAugSpec_comp_artinHomSpecZ f₂, Category.assoc, hg₁, hg]
    obtain ⟨g', hg', β₁, hβ₁⟩ := ih₁ g₁ hg₁_aug y' β₂
    have hg'_all : artinHomSpec (f₁ ≫ f₂) ≫ g' = g := by
      rw [artinHomSpec_comp, Category.assoc, hg', hg₁]
    refine ⟨g', hg'_all, β₁, ?_⟩
    have hp := mcIso_pentagon x g' (artinHomSpec f₁) (artinHomSpec f₂) g₁
      (artinHomSpec (f₁ ≫ f₂)) g hg' (artinHomSpec_comp f₁ f₂).symm hg₁
    have hnat := mcIso_naturality β₁.hom (artinHomSpec f₁) (artinHomSpec f₂)
      (artinHomSpec (f₁ ≫ f₂)) (artinHomSpec_comp f₁ f₂).symm
    have hstep :
        ((mcIso x g' (artinHomSpec (f₁ ≫ f₂)) g hg'_all).hom ≫
          (𝒳.map (artinHomSpec (f₁ ≫ f₂)).op.toLoc).toFunctor.map β₁.hom) ≫
          (mcIso y' (artinHomSpec f₁) (artinHomSpec f₂) (artinHomSpec (f₁ ≫ f₂))
            (artinHomSpec_comp f₁ f₂).symm).hom =
        α.hom ≫
          (mcIso y' (artinHomSpec f₁) (artinHomSpec f₂) (artinHomSpec (f₁ ≫ f₂))
            (artinHomSpec_comp f₁ f₂).symm).hom := by
      rw [Category.assoc, hnat, ← Category.assoc, ← hp, Category.assoc,
        ← CategoryTheory.Functor.map_comp, hβ₁]
      exact hβ₂
    exact (cancel_mono (mcIso y' (artinHomSpec f₁) (artinHomSpec f₂)
      (artinHomSpec (f₁ ≫ f₂)) (artinHomSpec_comp f₁ f₂).symm).hom).mp hstep

/-- For a local ring `R` and a surjective ring homomorphism `aug : R →+* k` onto a field `k` with
kernel `maximalIdeal R`, there is a canonical ring isomorphism
`k ≃+* IsLocalRing.ResidueField (Localization.AtPrime (maximalIdeal R))` intertwining `aug` with
`algebraMap R _`. -/
noncomputable def residueEquivOfSurjKerMax {R k : Type u} [CommRing R] [IsLocalRing R] [Field k]
    (aug : R →+* k) (hsurj : Function.Surjective aug)
    (hker : RingHom.ker aug = IsLocalRing.maximalIdeal R) :
    { e : k ≃+* IsLocalRing.ResidueField (Localization.AtPrime (IsLocalRing.maximalIdeal R)) //
      e.toRingHom.comp aug =
        algebraMap R
          (IsLocalRing.ResidueField (Localization.AtPrime (IsLocalRing.maximalIdeal R))) } := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  let Rₘ := Localization.AtPrime 𝔪
  let κ := IsLocalRing.ResidueField Rₘ
  have hloc_surj : Function.Surjective (algebraMap R Rₘ) := fun z ↦ by
    induction z using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, ⟨s, hs⟩⟩
      have hs' : s ∉ IsLocalRing.maximalIdeal R := hs
      have hu : IsUnit s := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hs'
      refine ⟨a * ((hu.unit⁻¹ : Rˣ) : R), ?_⟩
      change algebraMap R Rₘ (a * ((hu.unit⁻¹ : Rˣ) : R)) = Localization.mk a ⟨s, hs⟩
      rw [Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
      rw [← map_mul, mul_assoc]
      have h1 : ((hu.unit⁻¹ : Rˣ) : R) * s = 1 := hu.unit.inv_val
      rw [h1, mul_one]
  have hφ_surj : Function.Surjective (algebraMap R κ) :=
    (IsLocalRing.residue_surjective (R := Rₘ)).comp hloc_surj
  have hφ_ker : RingHom.ker (algebraMap R κ) = 𝔪 := by
    have hproper : RingHom.ker (algebraMap R κ) ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ RingHom.ker (algebraMap R κ) := htop ▸ trivial
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    refine le_antisymm (IsLocalRing.le_maximalIdeal hproper) fun x hx ↦ ?_
    rw [RingHom.mem_ker]
    change IsLocalRing.residue Rₘ (algebraMap R Rₘ x) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 Rₘ) ▸ Ideal.mem_map_of_mem _ hx
  let e₁ : (R ⧸ 𝔪) ≃+* k :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let e₂ : (R ⧸ 𝔪) ≃+* κ :=
    (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  refine ⟨e₁.symm.trans e₂, ?_⟩
  ext r
  have h1 : e₁ (Ideal.Quotient.mk 𝔪 r) = aug r := rfl
  have h2 : e₂ (Ideal.Quotient.mk 𝔪 r) = algebraMap R κ r := rfl
  change e₂ (e₁.symm (aug r)) = algebraMap R κ r
  rw [← h1, e₁.symm_apply_apply, h2]

/-- Transport of `IsStackFormallyVersalOver` along a residue-field isomorphism to
`IsStackFormallyVersalAt 𝒳 x ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩`. -/
theorem isStackFormallyVersalAt_of_isStackFormallyVersalOver (𝒳 : SchPseudofunctor.{u})
    {R k : Type u} [CommRing R] [IsLocalRing R] [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of R)))))
    (aug : R →+* k) (hsurj : Function.Surjective aug)
    (hker : RingHom.ker aug = IsLocalRing.maximalIdeal R)
    (hvers : IsStackFormallyVersalOver 𝒳 x (Spec.map (CommRingCat.ofHom aug))) :
    IsStackFormallyVersalAt 𝒳 x
      ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ := by
  let 𝔭 : PrimeSpectrum R :=
    ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
  let κ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)
  obtain ⟨e, he⟩ := residueEquivOfSurjKerMax aug hsurj hker
  intro A' A π hπ g hg y' α
  let reAug (B : ArtinLocalAlg.{0, u} ℤ κ) : ArtinLocalAlg.{0, u} ℤ k :=
    @ArtinLocalAlg.mk' ℤ _ k _ _ B.obj.left _ _
      (inferInstanceAs (IsArtinianRing B.obj.left))
      (inferInstanceAs (IsLocalRing B.obj.left))
      (intAlgHomOfRingHom (e.symm.toRingHom.comp B.augmentation.toRingHom))
      (fun c ↦ by
        obtain ⟨b, hb⟩ := B.augmentation_surjective (e c)
        exact ⟨b, by change e.symm (B.augmentation b) = c; rw [hb, e.symm_apply_apply]⟩)
  have hreAug_eq : ∀ (B : ArtinLocalAlg.{0, u} ℤ κ) (b : B.obj.left),
      (reAug B).augmentation b = e.symm (B.augmentation b) := fun B b ↦ by
    have h := @ArtinLocalAlg.augmentation_mk' ℤ _ k _ _ B.obj.left _ _
      (inferInstanceAs (IsArtinianRing B.obj.left))
      (inferInstanceAs (IsLocalRing B.obj.left))
      (intAlgHomOfRingHom (e.symm.toRingHom.comp B.augmentation.toRingHom))
      (fun c ↦ by
        obtain ⟨b, hb⟩ := B.augmentation_surjective (e c)
        exact ⟨b, by change e.symm (B.augmentation b) = c; rw [hb, e.symm_apply_apply]⟩)
    exact DFunLike.congr_fun h b
  let πk : reAug A' ⟶ reAug A :=
    ArtinLocalAlg.homMk' (intAlgHomOfRingHom π.hom.left.hom.toRingHom) <| by
      ext a'
      have hL : (reAug A).augmentation (π.hom.left.hom a') =
          e.symm (A.augmentation (π.hom.left.hom a')) := hreAug_eq A (π.hom.left.hom a')
      have hR : (reAug A').augmentation a' = e.symm (A'.augmentation a') := hreAug_eq A' a'
      change (reAug A).augmentation (π.hom.left.hom a') = (reAug A').augmentation a'
      rw [hL, hR, ArtinLocalAlg.augmentation_hom_apply π a']
  have hπk_hom : ∀ a' : A'.obj.left, πk.hom.left.hom a' = π.hom.left.hom a' := fun a' ↦ by
    dsimp only [πk]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
  have hπk_surj : Function.Surjective πk.hom.left.hom := fun a ↦ by
    obtain ⟨a', ha'⟩ := hπ a
    exact ⟨a', (hπk_hom a').trans ha'⟩
  have hπk_spec : artinHomSpec (A := reAug A') (B := reAug A) πk = artinHomSpec π := by
    rw [artinHomSpec_eq, artinHomSpec_eq]
    congr 1; apply CommRingCat.hom_ext; ext a'; exact hπk_hom a'
  let gk : Spec (CommRingCat.of (reAug A).obj.left) ⟶ Spec (CommRingCat.of R) := g
  have hg_k : artinAugSpec (reAug A) ≫ gk = Spec.map (CommRingCat.ofHom aug) := by
    have haug_rel : artinAugSpec (reAug A) =
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ artinAugSpec A := by
      rw [artinAugSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext a
      exact hreAug_eq A a
    have he_aug : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R κ)) = Spec.map (CommRingCat.ofHom aug) := by
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r
      change e.symm (algebraMap R κ r) = aug r
      rw [← he]; exact e.symm_apply_apply (aug r)
    calc
      artinAugSpec (reAug A) ≫ gk
        = (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ artinAugSpec A) ≫ g := by
            rw [haug_rel]; rfl
      _ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (artinAugSpec A ≫ g) :=
            Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by rw [hg]
      _ = Spec.map (CommRingCat.ofHom aug) := he_aug
  let y'k : 𝒳.obj (.mk (op (Spec (CommRingCat.of (reAug A').obj.left)))) := y'
  suffices ∀ (f : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of A'.obj.left))
      (hf : f = artinHomSpec (A := reAug A') (B := reAug A) πk)
      (α' : (𝒳.map g.op.toLoc).toFunctor.obj x ≅ (𝒳.map f.op.toLoc).toFunctor.obj y'),
      ∃ (g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of R))
        (hg' : f ≫ g' = g)
        (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
        (mcIso x g' f g hg').hom ≫ (𝒳.map f.op.toLoc).toFunctor.map β.hom = α'.hom by
    exact this (artinHomSpec π) hπk_spec.symm α
  rintro f rfl α'
  exact hvers πk hπk_surj gk hg_k y'k α'

end FullVersalityAndTransport

/-! ### 3. Stage 1 Headline Structure and Existence Theorem -/

section Stage1MainTheorem

/-- A **formal versal hull** for a groupoid-valued stack `𝒳` at a finite-field object
`x₀ ∈ 𝒳(Spec k)`: a complete Noetherian local quotient `R = MvPowerSeries (Fin d) C.ring ⧸ I`
(with `C` an unramified Cohen ring of `k` and `I ≤ 𝔪`), an effective object `xHat ∈ 𝒳(Spec R)`
with framing `βHat : κ^* xHat ≅ x₀`, formal versality along all surjections in
`ArtinLocalAlg.{0, u} ℤ k`, and `IsStackFormallyVersalAt 𝒳 xHat ⟨maximalIdeal R, …⟩`. -/
structure StackFormalVersalHull (𝒳 : SchPseudofunctor.{u}) {k : Type u} [Field k] [Finite k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) where
  /-- Unramified Cohen ring for `k`. -/
  C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k
  /-- Number of power-series generators `d`. -/
  d : ℕ
  /-- Defining ideal `I ≤ 𝔪` of `MvPowerSeries (Fin d) C.ring`. -/
  I : Ideal (MvPowerSeries (Fin d) C.ring)
  /-- `I` is contained in the maximal ideal of `MvPowerSeries (Fin d) C.ring`. -/
  I_le_max : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)
  /-- Effective formal versal object `xHat ∈ 𝒳(Spec (S ⧸ I))`. -/
  xHat : 𝒳.obj (.mk (op (Spec (CommRingCat.of (MvPowerSeries (Fin d) C.ring ⧸ I)))))
  /-- Framing `κ^* xHat ≅ x₀` over `Spec k`. -/
  framing : (𝒳.map (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.lift I (cohenPowAug C.toUnramifiedCohenRing d) fun x hx ↦ by
      rw [← RingHom.mem_ker, ker_cohenPowAug]; exact I_le_max hx))).op.toLoc).toFunctor.obj
      xHat ≅ x₀
  /-- Formal versality over `k` along all surjections in `ArtinLocalAlg.{0, u} ℤ k`. -/
  versalOver : IsStackFormallyVersalOver 𝒳 xHat
    (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.lift I (cohenPowAug C.toUnramifiedCohenRing d) fun x hx ↦ by
        rw [← RingHom.mem_ker, ker_cohenPowAug]; exact I_le_max hx)))

/-- The complete Noetherian local hull ring `MvPowerSeries (Fin V.d) V.C.ring ⧸ V.I`. -/
abbrev StackFormalVersalHull.ring {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k] [Finite k]
    {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) : Type u :=
  MvPowerSeries (Fin V.d) V.C.ring ⧸ V.I

/-- Canonical augmentation `V.ring →+* k` of a `StackFormalVersalHull`. -/
noncomputable def StackFormalVersalHull.aug {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) : V.ring →+* k :=
  Ideal.Quotient.lift V.I (cohenPowAug V.C.toUnramifiedCohenRing V.d) fun x hx ↦ by
    rw [← RingHom.mem_ker, ker_cohenPowAug]; exact V.I_le_max hx

/-- The augmentation `V.aug` evaluates on a coset `Ideal.Quotient.mk V.I s` as
`cohenPowAug V.C.toUnramifiedCohenRing V.d s`. -/
@[simp, grind =]
lemma StackFormalVersalHull.aug_mk {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k] [Finite k]
    {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) (s : MvPowerSeries (Fin V.d) V.C.ring) :
    V.aug (Ideal.Quotient.mk V.I s) = cohenPowAug V.C.toUnramifiedCohenRing V.d s := rfl

/-- The hull ring `V.ring` of a `StackFormalVersalHull` is a local ring. -/
lemma StackFormalVersalHull.isLocalRing {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) : IsLocalRing V.ring :=
  isLocalRing_quotient_of_le_maximalIdeal V.I_le_max

/-- The hull ring `V.ring` of a `StackFormalVersalHull` is adically complete with respect to its
maximal ideal. -/
lemma StackFormalVersalHull.isAdicComplete {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) :
    let _ : IsLocalRing V.ring := V.isLocalRing
    IsAdicComplete (IsLocalRing.maximalIdeal V.ring) V.ring := by
  let _ : IsLocalRing V.ring := V.isLocalRing
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin V.d) V.C.ring))
      (MvPowerSeries (Fin V.d) V.C.ring) :=
    isAdicComplete_mvPowerSeries_maximalIdeal V.d
  have hne : V.I ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top V.I_le_max
  exact isAdicComplete_quotient_maximalIdeal V.I hne

/-- The canonical augmentation `V.aug : V.ring →+* k` of a `StackFormalVersalHull` is
surjective. -/
lemma StackFormalVersalHull.aug_surjective {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) : Function.Surjective V.aug := fun c ↦ by
  obtain ⟨s, hs⟩ := cohenPowAug_surjective V.C.toUnramifiedCohenRing V.d c
  exact ⟨Ideal.Quotient.mk V.I s, hs⟩

/-- The kernel of `V.aug` equals the maximal ideal of `V.ring`. -/
lemma StackFormalVersalHull.ker_aug {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k] [Finite k]
    {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) :
    let _ : IsLocalRing V.ring := V.isLocalRing
    RingHom.ker V.aug = IsLocalRing.maximalIdeal V.ring := by
  let _ : IsLocalRing V.ring := V.isLocalRing
  dsimp only
  have hmax : IsLocalRing.maximalIdeal V.ring =
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin V.d) V.C.ring)).map (Ideal.Quotient.mk V.I) :=
    (IsLocalRing.eq_maximalIdeal (isMaximal_map_maximalIdeal_quotient V.I_le_max)).symm
  rw [hmax]
  ext x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, V.aug_mk, ← RingHom.mem_ker, ker_cohenPowAug,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hs; exact ⟨s, hs, rfl⟩
  · rintro ⟨t, ht, hts⟩
    have hdiff : s - t ∈ V.I := Ideal.Quotient.eq.mp hts.symm
    have hrew : s = t + (s - t) := (add_sub_cancel t s).symm
    rw [hrew]; exact add_mem ht (V.I_le_max hdiff)

/-- A `StackFormalVersalHull` satisfies `IsStackFormallyVersalAt` at its unique maximal ideal. -/
theorem StackFormalVersalHull.isStackFormallyVersalAt {𝒳 : SchPseudofunctor.{u}} {k : Type u}
    [Field k] [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (V : StackFormalVersalHull 𝒳 x₀) :
    let _ : IsLocalRing V.ring := V.isLocalRing
    IsStackFormallyVersalAt 𝒳 V.xHat
      ⟨IsLocalRing.maximalIdeal V.ring, (IsLocalRing.maximalIdeal.isMaximal V.ring).isPrime⟩ := by
  let _ : IsLocalRing V.ring := V.isLocalRing
  intro A' A
  exact isStackFormallyVersalAt_of_isStackFormallyVersalOver 𝒳 V.xHat V.aug
    V.aug_surjective V.ker_aug V.versalOver

/-- **Stage 1 Headline Theorem (Schlessinger's Formal Versal Hull for Stacks)**:
every finite-field object `x₀ ∈ 𝒳(Spec k)` of a groupoid-valued scheme pseudofunctor `𝒳`
satisfying Rim–Schlessinger homogeneity, finite-dimensionality of tangent spaces, and effectivity
of formal deformations admits a formal versal hull `StackFormalVersalHull 𝒳 x₀`. -/
theorem exists_stackFormalVersalHull (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳] [HasFiniteDimStackTangentSpaces 𝒳]
    [HasEffectiveFormalDeformations 𝒳]
    {k : Type u} [Field k] [Finite k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    Nonempty (StackFormalVersalHull 𝒳 x₀) := by
  obtain ⟨H⟩ := exists_schlessingerHullSeq 𝒳 x₀
  obtain ⟨xHat, e, he_step⟩ := exists_effective_hullObj 𝒳 H
  have hvers : IsStackFormallyVersalOver 𝒳 xHat H.hullAugSpec :=
    isStackFormallyVersalOver_of_isSmallExtension 𝒳 xHat H.hullAugSpec fun π hsmall ↦
      lift_smallExtension_hullObj H xHat e he_step π hsmall
  let βHat : (𝒳.map H.hullAugSpec.op.toLoc).toFunctor.obj xHat ≅ x₀ :=
    mcIso xHat (H.toArtinSpec 0) (artinAugSpec (H.artin 0)) H.hullAugSpec
      (H.artinAugSpec_comp_toArtinSpec 0) ≪≫
      (𝒳.map (artinAugSpec (H.artin 0)).op.toLoc).toFunctor.mapIso (e 0) ≪≫ H.framing 0
  exact ⟨{
    C := H.C
    d := H.d
    I := H.limitIdeal
    I_le_max := H.limitIdeal_le_max
    xHat := xHat
    framing := βHat
    versalOver := hvers }⟩

/-- Existential Stage 1 corollary ready for Stage 3B (`StackAlgebraize`): produces
`(C, d, I, hI, xHat)` with framing to `x₀`, formal versality over `k`, and
`IsStackFormallyVersalAt 𝒳 xHat ⟨maximalIdeal (S ⧸ I), …⟩`. -/
theorem exists_formalVersalHull_data (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳] [HasFiniteDimStackTangentSpaces 𝒳]
    [HasEffectiveFormalDeformations 𝒳]
    {k : Type u} [Field k] [Finite k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    ∃ (C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k) (d : ℕ)
      (I : Ideal (MvPowerSeries (Fin d) C.ring))
      (hI : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring))
      (xHat : 𝒳.obj (.mk (op (Spec (CommRingCat.of (MvPowerSeries (Fin d) C.ring ⧸ I)))))),
      let _ : IsLocalRing (MvPowerSeries (Fin d) C.ring ⧸ I) :=
        isLocalRing_quotient_of_le_maximalIdeal hI
      let aug : (MvPowerSeries (Fin d) C.ring ⧸ I) →+* k :=
        Ideal.Quotient.lift I (cohenPowAug C.toUnramifiedCohenRing d) fun x hx ↦ by
          rw [← RingHom.mem_ker, ker_cohenPowAug]; exact hI hx
      IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring ⧸ I))
        (MvPowerSeries (Fin d) C.ring ⧸ I) ∧
      Nonempty ((𝒳.map (Spec.map (CommRingCat.ofHom aug)).op.toLoc).toFunctor.obj xHat ≅ x₀) ∧
      IsStackFormallyVersalOver 𝒳 xHat (Spec.map (CommRingCat.ofHom aug)) ∧
      IsStackFormallyVersalAt 𝒳 xHat
        ⟨IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring ⧸ I),
          (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ := by
  obtain ⟨V⟩ := exists_stackFormalVersalHull 𝒳 x₀
  exact ⟨V.C, V.d, V.I, V.I_le_max, V.xHat,
    V.isAdicComplete, ⟨V.framing⟩, V.versalOver, V.isStackFormallyVersalAt⟩

end Stage1MainTheorem

end TauCeti.AlgebraicGeometry
