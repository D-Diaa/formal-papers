/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupOpenImmersion
import PaperLib.AlgebraicGeometry.Scheme.Compactification.NagataSeparation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Gluing.Separated

/-!
# Blowup Restriction and Gluing Lemmas for Nagata Compactification

Provides reusable scheme-theoretic lemmas used in the two-open patching step of Nagata's
compactification theorem (Stacks 0F41):

- Propagation of nonemptiness, open immersions, and isomorphisms across blowups away from their
  centers;
- Exact preimage computation for complements of closed images under closed maps that restrict to
  open immersions on a complementary open;
- Identification of extended blowups over open loci where the extended center restricts to the
  pulled-back center;
- Properness and separatedness of a two-open pushout gluing dominated by a proper cover.

## Main declarations

- `AlgebraicGeometry.NonarchimedeanMongeAmpere.nonempty_preimage_of_isIso_restrict`:
  nonemptiness of `f ⁻¹ᵁ V` when `f ∣_ V` is an isomorphism.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isIso_restrict_of_le`: restriction of an
  isomorphism over `V` to any smaller open `W ≤ V`.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.eq_of_comp_eq_of_isIso_restrict`: cancellation on
  the right by a morphism restricting to an isomorphism over an open containing the common image.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isOpenImmersion_preimage_ι_comp_blowupMap`:
  propagation of an open-immersion hypothesis on the induced blowup morphism to the preimage open.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isOpenImmersion_preimage_blowupToBase_restrict`:
  preservation of restricted open immersions after blowing up an ideal sheaf disjoint from the
  overlap.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.preimage_compl_image_compl_eq`: exact preimage of
  the open complement of `r '' Y₁ᶜ`.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isIso_extendedBlowup_restrict`: isomorphism of
  extended blowups over the open gluing locus.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isProper_pushout_desc_of_dominating_cover`:
  properness of a two-open pushout gluing dominated by a proper cover.

## References

* The Stacks Project, Section 38.33, *Nagata compactification*, Tag 0F41.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TauCeti
open PaperLib.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.NonarchimedeanMongeAmpere

/-! ### Restriction and blowup propagation utilities -/

section BlowupPropagation

/-- If `f : X ⟶ Y` restricts to an isomorphism over a nonempty open `V : Y.Opens`, then
`f ⁻¹ᵁ V` is nonempty. -/
theorem nonempty_preimage_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    [IsIso (f ∣_ V)] (hV : (V : Set Y).Nonempty) :
    ((f ⁻¹ᵁ V : X.Opens) : Set X).Nonempty := by
  obtain ⟨y, hy⟩ := hV
  obtain ⟨z, _⟩ := (f ∣_ V).surjective ⟨y, hy⟩
  exact ⟨z.1, z.2⟩

/-- If `f : X ⟶ Y` restricts to an isomorphism over `V : Y.Opens` and `W ≤ V`, then `f` also
restricts to an isomorphism over `W`. -/
theorem isIso_restrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {W V : Y.Opens} (hWV : W ≤ V)
    [IsIso (f ∣_ V)] : IsIso (f ∣_ W) := by
  have hpb : IsPullback (f ∣_ W) (X.homOfLE (f.preimage_mono hWV)) (Y.homOfLE hWV) (f ∣_ V) := by
    refine IsOpenImmersion.isPullback _ _ _ _ (by rw [← cancel_mono V.ι]; simp) ?_
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    ext z
    change (f ∣_ V) z ∈ V.ι ⁻¹ᵁ W ↔ z.1 ∈ f ⁻¹ᵁ W
    have hz : V.ι ((f ∣_ V) z) = f z.1 :=
      congrFun (congrArg (fun g : _ ⟶ Y ↦ (g : _ → _)) (morphismRestrict_ι f V)) z
    change V.ι ((f ∣_ V) z) ∈ W ↔ f z.1 ∈ W
    rw [hz]
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

/-- If `q : Y ⟶ X` restricts to an isomorphism over `U : X.Opens`, and `g₁ g₂ : Z ⟶ Y` satisfy
`g₁ ≫ q = g₂ ≫ q` with `Set.range (g₁ ≫ q) ⊆ U`, then `g₁ = g₂`. -/
theorem eq_of_comp_eq_of_isIso_restrict {Z Y X : Scheme.{u}} (q : Y ⟶ X) (U : X.Opens)
    [IsIso (q ∣_ U)] {g₁ g₂ : Z ⟶ Y} (heq : g₁ ≫ q = g₂ ≫ q)
    (h₁ : Set.range (g₁ ≫ q) ⊆ (U : Set X)) : g₁ = g₂ := by
  have hr₁ : Set.range g₁ ⊆ Set.range (q ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h₁ ⟨z, rfl⟩
  have hr₂ : Set.range g₂ ⊆ Set.range (q ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hz : q (g₂ z) = (g₁ ≫ q) z :=
      (congrFun (congrArg (fun g : Z ⟶ X ↦ (g : _ → _)) heq) z).symm
    change q (g₂ z) ∈ U
    rw [hz]
    exact h₁ ⟨z, rfl⟩
  rw [← IsOpenImmersion.lift_fac (q ⁻¹ᵁ U).ι g₁ hr₁,
    ← IsOpenImmersion.lift_fac (q ⁻¹ᵁ U).ι g₂ hr₂]
  congr 1
  rw [← cancel_mono (q ∣_ U), ← cancel_mono U.ι]
  simp only [Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, heq]

/-- Given `q : Y ⟶ X`, an ideal sheaf `I` on `X`, and an open `U : Y.Opens`, if the induced
blowup morphism `I.blowupMap (U.ι ≫ q)` is an open immersion, then the restriction of
`I.blowupMap q` to `(I.comap q).blowupToBase ⁻¹ᵁ U` is an open immersion. -/
theorem isOpenImmersion_preimage_ι_comp_blowupMap {X Y : Scheme.{u}} (q : Y ⟶ X)
    (I : X.IdealSheafData) (U : Y.Opens)
    [hopen : IsOpenImmersion (I.blowupMap (U.ι ≫ q))] :
    IsOpenImmersion (((I.comap q).blowupToBase ⁻¹ᵁ U).ι ≫ I.blowupMap q) := by
  let b := (I.comap q).blowupToBase
  let r := I.blowupMap q
  let Um : (I.comap q).blowup.Opens := b ⁻¹ᵁ U
  let ιU : (I.comap (U.ι ≫ q)).blowup ⟶ (I.comap q).blowup :=
    (blowupIsoOfEq (I.comap_comp U.ι q)).hom ≫ (I.comap q).blowupMap U.ι
  have hιU_range : ιU.opensRange = Um := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.IdealSheafData.opensRange_blowupMap,
      Scheme.Opens.opensRange_ι]
  have hιU_r : ιU ≫ r = I.blowupMap (U.ι ≫ q) := by
    apply I.eq_blowupMap
    dsimp only [ιU, r, b]
    rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase, Category.assoc,
      Scheme.IdealSheafData.blowupMap_blowupToBase_assoc, blowupIsoOfEq_hom_blowupToBase_assoc]
  let eU : (I.comap (U.ι ≫ q)).blowup ≅ Um.toScheme :=
    IsOpenImmersion.isoOfRangeEq ιU Um.ι
      (by rw [← Scheme.Hom.coe_opensRange, hιU_range, Scheme.Opens.range_ι])
  have heq : Um.ι ≫ r = eU.inv ≫ I.blowupMap (U.ι ≫ q) := by
    rw [← hιU_r, ← IsOpenImmersion.isoOfRangeEq_hom_fac ιU Um.ι
      (by rw [← Scheme.Hom.coe_opensRange, hιU_range, Scheme.Opens.range_ι]),
      Category.assoc, Iso.inv_hom_id_assoc]
  rw [heq]
  exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance hopen

/-- If `J` is an ideal sheaf on `Y` whose support is disjoint from `V ⊓ q ⁻¹ᵁ U`, and
`(V.ι ≫ q) ∣_ U` is an open immersion, then after blowing up `J` via `b := J.blowupToBase`,
the morphism `((b ⁻¹ᵁ V).ι ≫ b ≫ q) ∣_ U` remains an open immersion. -/
theorem isOpenImmersion_preimage_blowupToBase_restrict {X Y : Scheme.{u}} (q : Y ⟶ X)
    (J : Y.IdealSheafData) (V : Y.Opens) (U : X.Opens)
    (hdisj : Disjoint ((V ⊓ q ⁻¹ᵁ U : Y.Opens) : Set Y) (J.support : Set Y))
    (hopen : IsOpenImmersion ((V.ι ≫ q) ∣_ U)) :
    IsOpenImmersion (((J.blowupToBase ⁻¹ᵁ V).ι ≫ J.blowupToBase ≫ q) ∣_ U) := by
  let b := J.blowupToBase
  let Vm : J.blowup.Opens := b ⁻¹ᵁ V
  have hdisj_pre : Disjoint (((V.ι ≫ q) ⁻¹ᵁ U : V.toScheme.Opens) : Set V.toScheme)
      ((J.comap V.ι).support : Set V.toScheme) := by
    rw [Scheme.IdealSheafData.support_comap]
    refine Set.disjoint_left.mpr fun a ha1 ha2 ↦ ?_
    exact Set.disjoint_left.mp hdisj ⟨a.2, ha1⟩ ha2
  have hb_iso : IsIso ((b ∣_ V) ∣_ ((V.ι ≫ q) ⁻¹ᵁ U)) := by
    have h1 : IsIso ((J.comap V.ι).blowupToBase ∣_ ((V.ι ≫ q) ⁻¹ᵁ U)) :=
      (J.comap V.ι).isIso_blowupToBase_restrict_of_disjoint_support hdisj_pre
    let eV : (J.comap V.ι).blowup ≅ Vm.toScheme :=
      IsOpenImmersion.isoOfRangeEq (J.blowupMap V.ι) Vm.ι
        (by
          rw [← Scheme.Hom.coe_opensRange, Scheme.IdealSheafData.opensRange_blowupMap,
            Scheme.Opens.opensRange_ι, Scheme.Opens.range_ι])
    have heV_b : eV.hom ≫ (b ∣_ V) = (J.comap V.ι).blowupToBase := by
      rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι,
        IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Scheme.IdealSheafData.blowupMap_blowupToBase]
    have hpre_eq : ((b ∣_ V) ⁻¹ᵁ ((V.ι ≫ q) ⁻¹ᵁ U)) =
        eV.inv ⁻¹ᵁ ((J.comap V.ι).blowupToBase ⁻¹ᵁ ((V.ι ≫ q) ⁻¹ᵁ U)) := by
      rw [← heV_b, Scheme.Hom.comp_preimage eV.hom (b ∣_ V),
        ← Scheme.Hom.comp_preimage eV.inv eV.hom, Iso.inv_hom_id]
      rfl
    have hres_eq : ((b ∣_ V) ∣_ ((V.ι ≫ q) ⁻¹ᵁ U)) =
        (Vm.toScheme.isoOfEq hpre_eq).hom ≫ (eV.inv ∣_ _) ≫
        ((J.comap V.ι).blowupToBase ∣_ ((V.ι ≫ q) ⁻¹ᵁ U)) := by
      rw [← cancel_mono ((V.ι ≫ q) ⁻¹ᵁ U).ι]
      simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
        Scheme.isoOfEq_hom_ι_assoc]
      rw [← heV_b, Iso.inv_hom_id_assoc]
    have hinv_res :
        IsIso (eV.inv ∣_ ((J.comap V.ι).blowupToBase ⁻¹ᵁ ((V.ι ≫ q) ⁻¹ᵁ U))) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict eV.inv _).flip inferInstance
    rw [hres_eq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hinv_res h1)
  have hcomp_eq : Vm.ι ≫ b ≫ q = (b ∣_ V) ≫ (V.ι ≫ q) := by
    rw [morphismRestrict_ι_assoc]
  rw [hcomp_eq, morphismRestrict_comp]
  exact @IsOpenImmersion.comp _ _ _ _ _ (@IsOpenImmersion.of_isIso _ _ _ hb_iso) hopen

/-- Let `r : Y ⟶ X` be a morphism with closed underlying map (`IsClosedMap r`) and `Y₁ ⊔ Y₂ = ⊤`
an open cover of `Y`. If `Y₂.ι ≫ r` is an open immersion with
`r ⁻¹ᵁ (Y₂.ι ≫ r).opensRange = Y₂`, then the preimage of the open complement of `r '' Y₁ᶜ` equals
`Y₁`. -/
theorem preimage_compl_image_compl_eq {X Y : Scheme.{u}} (r : Y ⟶ X)
    (hr_closed : IsClosedMap r) {Y₁ Y₂ : Y.Opens} (hcov : Y₁ ⊔ Y₂ = ⊤)
    [IsOpenImmersion (Y₂.ι ≫ r)] (hpre : r ⁻¹ᵁ (Y₂.ι ≫ r).opensRange = Y₂) :
    r ⁻¹ᵁ ⟨(r '' ((Y₁ : Set Y)ᶜ))ᶜ, (hr_closed _ Y₁.isOpen.isClosed_compl).isOpen_compl⟩ = Y₁ := by
  ext y
  change r y ∉ r '' ((Y₁ : Set Y)ᶜ) ↔ y ∈ Y₁
  constructor
  · intro h
    by_contra hnot
    exact h ⟨y, hnot, rfl⟩
  · rintro h ⟨z, hznot, hzr⟩
    have hz2 : z ∈ Y₂ := by
      rcases (hcov ▸ Opens.mem_top z : z ∈ Y₁ ⊔ Y₂) with h1 | h2
      · exact (hznot h1).elim
      · exact h2
    have hΩ : r y ∈ (Y₂.ι ≫ r).opensRange := by rw [← hzr]; exact ⟨⟨z, hz2⟩, rfl⟩
    have hy2 : y ∈ Y₂ := hpre ▸ hΩ
    have heq : z = y := by
      have h1 : (Y₂.ι ≫ r) ⟨z, hz2⟩ = (Y₂.ι ≫ r) ⟨y, hy2⟩ := hzr
      exact congrArg (fun a : Y₂.toScheme ↦ Y₂.ι a) ((Y₂.ι ≫ r).isOpenEmbedding.injective h1)
    exact hznot (heq ▸ h)

end BlowupPropagation

/-! ### Extended blowup identification and dominating-cover gluing properness -/

section ExtendedBlowupAndGluing

/-- Given `r₁ : Ymid ⟶ X₁'` restricting to an open immersion on `Y₂m : Ymid.Opens` with
`r₁ ⁻¹ᵁ Ω₁ = Y₂m` (where `Ω₁ := (Y₂m.ι ≫ r₁).opensRange`), an ideal sheaf `L` on `Ymid`, and an
extension `M` on `X₁'` restricting to `L|_{Y₂m}` on `Ω₁`, let `N := M.comap (L.blowupToBase ≫ r₁)`.
Then `N.blowupToBase` is an isomorphism over `Y₂'' := L.blowupToBase ⁻¹ᵁ Y₂m`, the preimage of
`Ω₁'' := M.blowupToBase ⁻¹ᵁ Ω₁` under `s₁ := M.blowupMap (L.blowupToBase ≫ r₁)` equals
`N.blowupToBase ⁻¹ᵁ Y₂''`, and `s₁ ∣_ Ω₁''` is an isomorphism. -/
theorem isIso_extendedBlowup_restrict {Ymid X₁' : Scheme.{u}} (r₁ : Ymid ⟶ X₁')
    (Y₂m : Ymid.Opens) [IsOpenImmersion (Y₂m.ι ≫ r₁)]
    (hr₁_pre : r₁ ⁻¹ᵁ (Y₂m.ι ≫ r₁).opensRange = Y₂m)
    (L : Ymid.IdealSheafData) (M : X₁'.IdealSheafData)
    (hM_comap : M.comap (Y₂m.ι ≫ r₁).opensRange.ι =
      (L.comap Y₂m.ι).comap
        (IsOpenImmersion.isoOfRangeEq (Y₂m.ι ≫ r₁) (Y₂m.ι ≫ r₁).opensRange.ι (by simp)).inv) :
    IsIso ((M.comap (L.blowupToBase ≫ r₁)).blowupToBase ∣_ (L.blowupToBase ⁻¹ᵁ Y₂m)) ∧
    M.blowupMap (L.blowupToBase ≫ r₁) ⁻¹ᵁ (M.blowupToBase ⁻¹ᵁ (Y₂m.ι ≫ r₁).opensRange) =
      (M.comap (L.blowupToBase ≫ r₁)).blowupToBase ⁻¹ᵁ (L.blowupToBase ⁻¹ᵁ Y₂m) ∧
    IsIso (M.blowupMap (L.blowupToBase ≫ r₁) ∣_
      (M.blowupToBase ⁻¹ᵁ (Y₂m.ι ≫ r₁).opensRange)) := by
  let Ω₁ : X₁'.Opens := (Y₂m.ι ≫ r₁).opensRange
  let eΩ₁ : Y₂m.toScheme ≅ Ω₁.toScheme :=
    IsOpenImmersion.isoOfRangeEq (Y₂m.ι ≫ r₁) Ω₁.ι (by simp [Ω₁])
  let b₂ := L.blowupToBase
  let Y₂'' : L.blowup.Opens := b₂ ⁻¹ᵁ Y₂m
  let N : L.blowup.IdealSheafData := M.comap (b₂ ≫ r₁)
  let b₃ := N.blowupToBase
  let s₁ := M.blowupMap (b₂ ≫ r₁)
  let Ω₁'' : M.blowup.Opens := M.blowupToBase ⁻¹ᵁ Ω₁
  have hN_Y₂''_cartier : (N.comap Y₂''.ι).IsEffectiveCartier := by
    have hcomp : Y₂''.ι ≫ b₂ ≫ r₁ = (b₂ ∣_ Y₂m) ≫ eΩ₁.hom ≫ Ω₁.ι := by
      rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      congr 1
      exact (IsOpenImmersion.isoOfRangeEq_hom_fac (Y₂m.ι ≫ r₁) Ω₁.ι (by simp [Ω₁])).symm
    have hNeq : N.comap Y₂''.ι = (L.comap b₂).comap Y₂''.ι := by
      dsimp only [N]
      rw [← Scheme.IdealSheafData.comap_comp, hcomp, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_comp, hM_comap,
        ← Scheme.IdealSheafData.comap_comp (L.comap Y₂m.ι) eΩ₁.hom eΩ₁.inv, Iso.hom_inv_id,
        Scheme.IdealSheafData.comap_id, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι,
        Scheme.IdealSheafData.comap_comp]
    rw [hNeq]
    exact L.isEffectiveCartier_comap_blowupToBase.comap Y₂''.ι
  have hb₃_iso_Y₂'' : IsIso (b₃ ∣_ Y₂'') :=
    isIso_blowupToBase_restrict_of_isEffectiveCartier_comap N Y₂'' hN_Y₂''_cartier
  have hs₁_preΩ₁'' : s₁ ⁻¹ᵁ Ω₁'' = b₃ ⁻¹ᵁ Y₂'' := by
    dsimp only [Ω₁'']
    rw [← Scheme.Hom.comp_preimage, Scheme.IdealSheafData.blowupMap_blowupToBase,
      Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hr₁_pre]
  have hs₁_isoΩ₁'' : IsIso (s₁ ∣_ Ω₁'') := by
    have hM_comap_L : M.comap (Y₂m.ι ≫ r₁) = L.comap Y₂m.ι := by
      have h1 : Y₂m.ι ≫ r₁ = eΩ₁.hom ≫ Ω₁.ι :=
        (IsOpenImmersion.isoOfRangeEq_hom_fac (Y₂m.ι ≫ r₁) Ω₁.ι (by simp [Ω₁])).symm
      rw [h1, Scheme.IdealSheafData.comap_comp, hM_comap,
        ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
    let eM : (L.comap Y₂m.ι).blowup ≅ Ω₁''.toScheme :=
      (blowupIsoOfEq hM_comap_L).symm ≪≫
        IsOpenImmersion.isoOfRangeEq (M.blowupMap (Y₂m.ι ≫ r₁)) Ω₁''.ι (by
          rw [← Scheme.Hom.coe_opensRange, Scheme.IdealSheafData.opensRange_blowupMap,
            Scheme.Opens.range_ι])
    let eL : (L.comap Y₂m.ι).blowup ≅ Y₂''.toScheme :=
      IsOpenImmersion.isoOfRangeEq (L.blowupMap Y₂m.ι) Y₂''.ι (by
        rw [← Scheme.Hom.coe_opensRange, Scheme.IdealSheafData.opensRange_blowupMap,
          Scheme.Opens.opensRange_ι, Scheme.Opens.range_ι])
    have hfac : (N.blowup.isoOfEq hs₁_preΩ₁'').hom ≫ (b₃ ∣_ Y₂'') ≫ eL.inv ≫ eM.hom =
        s₁ ∣_ Ω₁'' := by
      rw [← cancel_mono Ω₁''.ι]
      have hbase_eq :
          (((N.blowup.isoOfEq hs₁_preΩ₁'').hom ≫ (b₃ ∣_ Y₂'') ≫ eL.inv ≫ eM.hom) ≫ Ω₁''.ι) ≫
            M.blowupToBase = ((s₁ ∣_ Ω₁'') ≫ Ω₁''.ι) ≫ M.blowupToBase := by
        have h1 : eM.hom ≫ Ω₁''.ι ≫ M.blowupToBase =
            (L.comap Y₂m.ι).blowupToBase ≫ Y₂m.ι ≫ r₁ := by
          dsimp only [eM, Iso.trans_hom, Iso.symm_hom]
          rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
            Scheme.IdealSheafData.blowupMap_blowupToBase,
            ← blowupIsoOfEq_hom_blowupToBase hM_comap_L, ← Category.assoc, Iso.inv_hom_id_assoc]
        have h2 : eL.inv ≫ (L.comap Y₂m.ι).blowupToBase ≫ Y₂m.ι = Y₂''.ι ≫ b₂ := by
          rw [← Scheme.IdealSheafData.blowupMap_blowupToBase,
            ← IsOpenImmersion.isoOfRangeEq_hom_fac (L.blowupMap Y₂m.ι) Y₂''.ι
              (by rw [← Scheme.Hom.coe_opensRange, Scheme.IdealSheafData.opensRange_blowupMap,
                Scheme.Opens.opensRange_ι, Scheme.Opens.range_ι]),
            Category.assoc, Iso.inv_hom_id_assoc]
        calc (((N.blowup.isoOfEq hs₁_preΩ₁'').hom ≫ (b₃ ∣_ Y₂'') ≫ eL.inv ≫ eM.hom) ≫ Ω₁''.ι) ≫
              M.blowupToBase
            = (N.blowup.isoOfEq hs₁_preΩ₁'').hom ≫ (b₃ ∣_ Y₂'') ≫ eL.inv ≫
                (eM.hom ≫ Ω₁''.ι ≫ M.blowupToBase) := by simp only [Category.assoc]
          _ = (N.blowup.isoOfEq hs₁_preΩ₁'').hom ≫ (b₃ ∣_ Y₂'') ≫
                (eL.inv ≫ (L.comap Y₂m.ι).blowupToBase ≫ Y₂m.ι) ≫ r₁ := by
              rw [h1]; simp only [Category.assoc]
          _ = (N.blowup.isoOfEq hs₁_preΩ₁'').hom ≫ ((b₃ ∣_ Y₂'') ≫ Y₂''.ι) ≫ b₂ ≫ r₁ := by
              rw [h2]; simp only [Category.assoc]
          _ = (s₁ ⁻¹ᵁ Ω₁'').ι ≫ b₃ ≫ b₂ ≫ r₁ := by
              rw [morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι_assoc, Category.assoc]
          _ = ((s₁ ∣_ Ω₁'') ≫ Ω₁''.ι) ≫ M.blowupToBase := by
              rw [morphismRestrict_ι, Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase]
      refine M.blowup_hom_ext hbase_eq ?_
      rw [hbase_eq, morphismRestrict_ι, Category.assoc,
        Scheme.IdealSheafData.blowupMap_blowupToBase, ← Category.assoc]
      have hcomap_eq :
          M.comap (((s₁ ⁻¹ᵁ Ω₁'').ι ≫ N.blowupToBase) ≫ b₂ ≫ r₁) =
            (N.comap N.blowupToBase).comap (s₁ ⁻¹ᵁ Ω₁'').ι :=
        (M.comap_comp ((s₁ ⁻¹ᵁ Ω₁'').ι ≫ N.blowupToBase) (b₂ ≫ r₁)).trans
          (N.comap_comp (s₁ ⁻¹ᵁ Ω₁'').ι N.blowupToBase)
      rw [hcomap_eq]
      exact N.isEffectiveCartier_comap_blowupToBase.comap (s₁ ⁻¹ᵁ Ω₁'').ι
    rw [← hfac]
    infer_instance
  exact ⟨hb₃_iso_Y₂'', hs₁_preΩ₁'', hs₁_isoΩ₁''⟩

/-- **Properness of two-open gluing dominated by a proper cover**: let `p₁ : X₁ ⟶ S` and
`p₂ : X₂ ⟶ S` be proper morphisms with open subschemes `X₁s : X₁.Opens`, `X₂s : X₂.Opens`, glued
along open immersions `i₁ : W.toScheme ⟶ X₁s.toScheme` and `i₂ : W.toScheme ⟶ X₂s.toScheme` from
`W = Y₁ ⊓ Y₂` for an open cover `Y₁ ⊔ Y₂ = ⊤` of `Y`. If `b : Y' ⟶ Y` is an isomorphism over `W`
and `s₁ : Y' ⟶ X₁` is proper and surjective, `s₂ : Y' ⟶ X₂` is surjective, and they agree over `S`,
satisfying `s₁ ⁻¹ᵁ X₁s = b ⁻¹ᵁ Y₁`, `s₂ ⁻¹ᵁ X₂s = b ⁻¹ᵁ Y₂`, and agreeing with `i₁, i₂` over
`b ⁻¹ᵁ W`, then the glued morphism
`pushout.desc (X₁s.ι ≫ p₁) (X₂s.ι ≫ p₂) hi₁₂_p : pushout i₁ i₂ ⟶ S` is proper. -/
theorem isProper_pushout_desc_of_dominating_cover {X₁ X₂ Y Y' S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) [IsProper p₁] [IsProper p₂]
    (X₁s : X₁.Opens) (X₂s : X₂.Opens)
    (Y₁ Y₂ : Y.Opens) (hYcov : Y₁ ⊔ Y₂ = ⊤)
    (b : Y' ⟶ Y) [IsIso (b ∣_ (Y₁ ⊓ Y₂))]
    (s₁ : Y' ⟶ X₁) (s₂ : Y' ⟶ X₂) [IsProper s₁]
    [hs₁_surj : Surjective s₁] [hs₂_surj : Surjective s₂] (hs₁₂_p : s₁ ≫ p₁ = s₂ ≫ p₂)
    (hs₁_pre : s₁ ⁻¹ᵁ X₁s = b ⁻¹ᵁ Y₁) (hs₂_pre : s₂ ⁻¹ᵁ X₂s = b ⁻¹ᵁ Y₂)
    (i₁ : (Y₁ ⊓ Y₂).toScheme ⟶ X₁s.toScheme) (i₂ : (Y₁ ⊓ Y₂).toScheme ⟶ X₂s.toScheme)
    [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (hi₁_compat : (b ∣_ (Y₁ ⊓ Y₂)) ≫ i₁ ≫ X₁s.ι = (b ⁻¹ᵁ (Y₁ ⊓ Y₂)).ι ≫ s₁)
    (hi₂_compat : (b ∣_ (Y₁ ⊓ Y₂)) ≫ i₂ ≫ X₂s.ι = (b ⁻¹ᵁ (Y₁ ⊓ Y₂)).ι ≫ s₂)
    (hi₁₂_p : i₁ ≫ (X₁s.ι ≫ p₁) = i₂ ≫ (X₂s.ι ≫ p₂)) :
    IsProper (pushout.desc (X₁s.ι ≫ p₁) (X₂s.ι ≫ p₂) hi₁₂_p) := by
  let W : Y.Opens := Y₁ ⊓ Y₂
  let Z : Scheme.{u} := pushout i₁ i₂
  let pZ : Z ⟶ S := pushout.desc (X₁s.ι ≫ p₁) (X₂s.ι ≫ p₂) hi₁₂_p
  have hclosed_overlap : IsClosedImmersion (pullback.lift i₁ i₂ hi₁₂_p) := by
    let s : Y' ⟶ pullback p₁ p₂ := pullback.lift s₁ s₂ hs₁₂_p
    have hs_prop : IsProper s := by
      have : IsProper (s ≫ pullback.fst p₁ p₂) := by rw [pullback.lift_fst]; infer_instance
      exact IsProper.of_comp s (pullback.fst p₁ p₂)
    let Q : (pullback p₁ p₂).Opens :=
      pullback.fst p₁ p₂ ⁻¹ᵁ X₁s ⊓ pullback.snd p₁ p₂ ⁻¹ᵁ X₂s
    let eQ : pullback (X₁s.ι ≫ p₁) (X₂s.ι ≫ p₂) ≅ Q.toScheme :=
      pullbackOpensIso p₁ p₂ X₁s X₂s
    have hsQ : s ⁻¹ᵁ Q = b ⁻¹ᵁ W := by
      dsimp only [Q, W]
      rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        pullback.lift_fst, pullback.lift_snd, hs₁_pre, hs₂_pre, Scheme.Hom.preimage_inf]
    have hfac : (b ∣_ W) ≫ pullback.lift i₁ i₂ hi₁₂_p ≫ eQ.hom =
        (Y'.isoOfEq hsQ).inv ≫ (s ∣_ Q) := by
      rw [← cancel_mono Q.ι, Category.assoc, Category.assoc, pullbackOpensIso_hom_ι,
        Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc,
          pullback.lift_fst_assoc, hi₁_compat]
        dsimp only [s]
        rw [pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc,
          pullback.lift_snd_assoc, hi₂_compat]
        dsimp only [s]
        rw [pullback.lift_snd]
    have hprop_lift : IsProper (pullback.lift i₁ i₂ hi₁₂_p) := by
      have h1 : IsProper ((b ∣_ W) ≫ pullback.lift i₁ i₂ hi₁₂_p ≫ eQ.hom) := by
        rw [hfac]; infer_instance
      have h2 : IsProper (pullback.lift i₁ i₂ hi₁₂_p ≫ eQ.hom) :=
        (MorphismProperty.cancel_left_of_respectsIso @IsProper (b ∣_ W) _).mp h1
      exact (MorphismProperty.cancel_right_of_respectsIso @IsProper _ eQ.hom).mp h2
    have himm_lift : IsImmersion (pullback.lift i₁ i₂ hi₁₂_p) := by
      have : IsImmersion (pullback.lift i₁ i₂ hi₁₂_p ≫ pullback.fst _ _) := by
        rw [pullback.lift_fst]; infer_instance
      exact IsImmersion.of_comp _ (pullback.fst _ _)
    exact IsClosedImmersion.of_isPreimmersion _
      (pullback.lift i₁ i₂ hi₁₂_p).isClosedMap.isClosed_range
  have _ : IsSeparated pZ :=
    (IsSeparated.pushout_desc_iff i₁ i₂ (X₁s.ι ≫ p₁) (X₂s.ι ≫ p₂) hi₁₂_p).mpr hclosed_overlap
  have _ : LocallyOfFiniteType pZ :=
    LocallyOfFiniteType.pushout_desc i₁ i₂ (X₁s.ι ≫ p₁) (X₂s.ι ≫ p₂) hi₁₂_p
  let O₁ : Y'.Opens := b ⁻¹ᵁ Y₁
  let O₂ : Y'.Opens := b ⁻¹ᵁ Y₂
  have hO_cov : O₁ ⊔ O₂ = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hYcov, Scheme.Hom.preimage_top]
  let π₁ : O₁.toScheme ⟶ X₁s.toScheme := (Y'.isoOfEq hs₁_pre).inv ≫ (s₁ ∣_ X₁s)
  let π₂ : O₂.toScheme ⟶ X₂s.toScheme := (Y'.isoOfEq hs₂_pre).inv ≫ (s₂ ∣_ X₂s)
  have hπ₁₂ : Y'.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁) ≫ π₁ ≫ pushout.inl i₁ i₂ =
      Y'.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂) ≫ π₂ ≫ pushout.inr i₁ i₂ := by
    have hinf_eq : O₁ ⊓ O₂ = b ⁻¹ᵁ W := (Scheme.Hom.preimage_inf b).symm
    have hL : Y'.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁) ≫ π₁ =
        (Y'.isoOfEq hinf_eq).hom ≫ (b ∣_ W) ≫ i₁ := by
      rw [← cancel_mono X₁s.ι]
      simp only [π₁, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]
      dsimp only [W]
      rw [hi₁_compat, Scheme.homOfLE_ι_assoc, Scheme.isoOfEq_hom_ι_assoc]
    have hR : Y'.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂) ≫ π₂ =
        (Y'.isoOfEq hinf_eq).hom ≫ (b ∣_ W) ≫ i₂ := by
      rw [← cancel_mono X₂s.ι]
      simp only [π₂, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]
      dsimp only [W]
      rw [hi₂_compat, Scheme.homOfLE_ι_assoc, Scheme.isoOfEq_hom_ι_assoc]
    rw [← Category.assoc, hL, ← Category.assoc (Y'.homOfLE _), hR]
    simp only [Category.assoc, pushout.condition]
  have _ : IsIso (Scheme.pushoutOpensDesc O₁ O₂) := Scheme.isIso_pushoutOpensDesc O₁ O₂ hO_cov
  let π : Y' ⟶ Z :=
    inv (Scheme.pushoutOpensDesc O₁ O₂) ≫
      pushout.desc (π₁ ≫ pushout.inl i₁ i₂) (π₂ ≫ pushout.inr i₁ i₂) hπ₁₂
  have hπ_O₁ : O₁.ι ≫ π = π₁ ≫ pushout.inl i₁ i₂ := by
    rw [← Scheme.inl_pushoutOpensDesc O₁ O₂, Category.assoc, IsIso.hom_inv_id_assoc,
      pushout.inl_desc]
  have hπ_O₂ : O₂.ι ≫ π = π₂ ≫ pushout.inr i₁ i₂ := by
    rw [← Scheme.inr_pushoutOpensDesc O₁ O₂, Category.assoc, IsIso.hom_inv_id_assoc,
      pushout.inr_desc]
  have hπ_pZ : π ≫ pZ = s₁ ≫ p₁ := by
    rw [← cancel_epi (Scheme.pushoutOpensDesc O₁ O₂)]
    apply pushout.hom_ext
    · rw [Scheme.inl_pushoutOpensDesc_assoc, ← Category.assoc, hπ_O₁, Category.assoc,
        pushout.inl_desc, Scheme.inl_pushoutOpensDesc_assoc]
      simp only [π₁, Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc]
      rfl
    · rw [Scheme.inr_pushoutOpensDesc_assoc, ← Category.assoc, hπ_O₂, Category.assoc,
        pushout.inr_desc, hs₁₂_p, Scheme.inr_pushoutOpensDesc_assoc]
      simp only [π₂, Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc]
      rfl
  have _ : Surjective π := ⟨fun z ↦ by
    rcases (Set.ext_iff.mp (Scheme.range_pushout_inl_union_range_pushout_inr i₁ i₂) z).mpr trivial
      with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
    · obtain ⟨y, hy⟩ := hs₁_surj.surj x₁.1
      have hyO₁ : y ∈ O₁ := by
        change y ∈ b ⁻¹ᵁ Y₁; rw [← hs₁_pre]; change s₁ y ∈ X₁s; rw [hy]; exact x₁.2
      let y₀ : O₁.toScheme := ⟨y, hyO₁⟩
      refine ⟨y, ?_⟩
      have h1 : π y = pushout.inl i₁ i₂ (π₁ y₀) :=
        congrFun (congrArg (fun g : O₁.toScheme ⟶ Z ↦ (g : _ → _)) hπ_O₁) y₀
      rw [h1]
      congr 1
      apply X₁s.ι.isOpenEmbedding.injective
      have h2 : X₁s.ι (π₁ y₀) = s₁ y := by
        have hcomp : π₁ ≫ X₁s.ι = O₁.ι ≫ s₁ := by
          simp only [π₁, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]; rfl
        exact congrFun (congrArg (fun g : O₁.toScheme ⟶ X₁ ↦ (g : _ → _)) hcomp) y₀
      exact h2.trans hy
    · obtain ⟨y, hy⟩ := hs₂_surj.surj x₂.1
      have hyO₂ : y ∈ O₂ := by
        change y ∈ b ⁻¹ᵁ Y₂; rw [← hs₂_pre]; change s₂ y ∈ X₂s; rw [hy]; exact x₂.2
      let y₀ : O₂.toScheme := ⟨y, hyO₂⟩
      refine ⟨y, ?_⟩
      have h1 : π y = pushout.inr i₁ i₂ (π₂ y₀) :=
        congrFun (congrArg (fun g : O₂.toScheme ⟶ Z ↦ (g : _ → _)) hπ_O₂) y₀
      rw [h1]
      congr 1
      apply X₂s.ι.isOpenEmbedding.injective
      have h2 : X₂s.ι (π₂ y₀) = s₂ y := by
        have hcomp : π₂ ≫ X₂s.ι = O₂.ι ≫ s₂ := by
          simp only [π₂, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]; rfl
        exact congrFun (congrArg (fun g : O₂.toScheme ⟶ X₂ ↦ (g : _ → _)) hcomp) y₀
      exact h2.trans hy⟩
  have _ : IsProper (π ≫ pZ) := by rw [hπ_pZ]; infer_instance
  exact isProper_of_comp_surjective π pZ

end ExtendedBlowupAndGluing

end AlgebraicGeometry.NonarchimedeanMongeAmpere
