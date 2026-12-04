module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Desingularization
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded.StrictTransform
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.RegularNormalCrossings

import PaperLib.AlgebraicGeometry.RegularLocus.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent

/-!
# Characteristic-Free Embedded Resolution of Singularities and Open-Cover Locality

This module defines transversal regularity (`Scheme.IdealSheafData.IsTransversalRegular`) and
characteristic-free embedded resolution of singularities (`AlgebraicGeometry.IsEmbeddedResolution`)
for reduced closed subschemes of arbitrary regular schemes, proves Zariski open-cover locality of
`IsRegular`, `IsModification`, `IsRegularNormalCrossings`, `IsTransversalRegular`, and
`IsEmbeddedResolution`, and provides positive and negative `[Nontrivial]` witnesses on `𝔸²_ℚ`.

## Main declarations

* `AlgebraicGeometry.isRegular_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.isModification_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.isModification_iff_openCover`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isRegularNormalCrossings_iff_openCover`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isRegularNormalCrossings_iff_of_iSup_eq_top`: open-cover
  and open-subscheme locality of `IsRegular`, `IsModification`, and `IsRegularNormalCrossings`.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsTransversalRegular`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isTransversalRegular_top_of_isRegular`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isTransversalRegular_iff_openCover`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isTransversalRegular_iff_of_iSup_eq_top`: simple normal
  crossings divisors with regular irreducible components intersecting a regular subscheme `Y'`
  transversally, and their Zariski locality.
* `AlgebraicGeometry.IsEmbeddedResolution`,
  `AlgebraicGeometry.IsEmbeddedResolution.isDesingularization`,
  `AlgebraicGeometry.isEmbeddedResolution_id_of_isRegular`,
  `AlgebraicGeometry.isEmbeddedResolution_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.isEmbeddedResolution_iff_openCover`: characteristic-free embedded resolution of
  singularities and its Zariski locality.
* `AlgebraicGeometry.isEmbeddedResolution_id_axis_affinePlaneRat`,
  `AlgebraicGeometry.not_isEmbeddedResolution_doubledAxis_affinePlaneRat`,
  `AlgebraicGeometry.exists_nontrivial_isEmbeddedResolution`: positive and negative `[Nontrivial]`
  witnesses on `𝔸²_ℚ`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing MorphismProperty TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section LocalityHelpers

private lemma isLocalHom_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsLocalHom e.toRingHom where
  map_nonunit a ha := by
    simpa using ha.map e.symm.toRingHom

private lemma linearIndependent_toCotangentSpace_ringEquiv {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] (e : R ≃+* S) {ι : Type*}
    (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R) :
    have := isLocalHom_ringEquiv e
    LinearIndependent (ResidueField S)
        (fun i ↦ toCotangentSpace S ⟨e (x i), map_nonunit e.toRingHom (x i) (hx i)⟩) ↔
      LinearIndependent (ResidueField R) (fun i ↦ toCotangentSpace R ⟨x i, hx i⟩) := by
  have := isLocalHom_ringEquiv e
  change LinearIndependent (S ⧸ maximalIdeal S) (fun i ↦ (maximalIdeal S).toCotangent
      ⟨e (x i), map_nonunit e.toRingHom (x i) (hx i)⟩) ↔
    LinearIndependent (R ⧸ maximalIdeal R) (fun i ↦ (maximalIdeal R).toCotangent ⟨x i, hx i⟩)
  rw [linearIndependent_iff', linearIndependent_iff']
  have hmax : (maximalIdeal R).map e.toRingHom = maximalIdeal S :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  have hmax_symm : (maximalIdeal S).map e.symm.toRingHom = maximalIdeal R :=
    IsLocalRing.map_ringEquiv_maximalIdeal e.symm
  have hcot_R (s : Finset ι) (r : ι → R) :
      ∑ i ∈ s, Ideal.Quotient.mk (maximalIdeal R) (r i) •
          (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
        (maximalIdeal R).toCotangent
          ⟨∑ i ∈ s, r i * x i, sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (hx i)⟩ := by
    have hsmul : ∑ i ∈ s, Ideal.Quotient.mk (maximalIdeal R) (r i) •
          (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
        ∑ i ∈ s, (maximalIdeal R).toCotangent
          ⟨r i * x i, Ideal.mul_mem_left _ _ (hx i)⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul]
      rfl
    rw [hsmul, ← map_sum]
    congr 1
    exact Subtype.ext (by simp)
  have hcot_S (s : Finset ι) (r : ι → S) :
      ∑ i ∈ s, Ideal.Quotient.mk (maximalIdeal S) (r i) •
          (maximalIdeal S).toCotangent ⟨e (x i), map_nonunit e.toRingHom (x i) (hx i)⟩ =
        (maximalIdeal S).toCotangent
          ⟨∑ i ∈ s, r i * e (x i), sum_mem fun i _ ↦
            Ideal.mul_mem_left _ _ (map_nonunit e.toRingHom (x i) (hx i))⟩ := by
    have hsmul : ∑ i ∈ s, Ideal.Quotient.mk (maximalIdeal S) (r i) •
          (maximalIdeal S).toCotangent ⟨e (x i), map_nonunit e.toRingHom (x i) (hx i)⟩ =
        ∑ i ∈ s, (maximalIdeal S).toCotangent
          ⟨r i * e (x i), Ideal.mul_mem_left _ _ (map_nonunit e.toRingHom (x i) (hx i))⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul]
      rfl
    rw [hsmul, ← map_sum]
    congr 1
    exact Subtype.ext (by simp)
  constructor
  · intro h s g hg i hi
    choose c hc using fun j ↦ Ideal.Quotient.mk_surjective (g j)
    have hg' : ∑ j ∈ s, Ideal.Quotient.mk (maximalIdeal R) (c j) •
        (maximalIdeal R).toCotangent ⟨x j, hx j⟩ = 0 := by simpa [hc] using hg
    rw [hcot_R, Ideal.toCotangent_eq_zero] at hg'
    have hcS : ∑ j ∈ s, e (c j) * e (x j) ∈ maximalIdeal S ^ 2 := by
      rw [show ∑ j ∈ s, e (c j) * e (x j) = e (∑ j ∈ s, c j * x j) by simp [map_sum],
        ← hmax, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e.toRingHom hg'
    have hzeroS : ∑ j ∈ s, Ideal.Quotient.mk (maximalIdeal S) (e (c j)) •
        (maximalIdeal S).toCotangent ⟨e (x j), map_nonunit e.toRingHom (x j) (hx j)⟩ = 0 := by
      rw [hcot_S, Ideal.toCotangent_eq_zero]
      exact hcS
    have hmemS : e (c i) ∈ maximalIdeal S :=
      Ideal.Quotient.eq_zero_iff_mem.mp (h s _ hzeroS i hi)
    rw [← hc i, Ideal.Quotient.eq_zero_iff_mem, ← hmax_symm]
    simpa using Ideal.mem_map_of_mem e.symm.toRingHom hmemS
  · intro h s g hg i hi
    choose c hc using fun j ↦ Ideal.Quotient.mk_surjective (g j)
    have hg' : ∑ j ∈ s, Ideal.Quotient.mk (maximalIdeal S) (c j) •
        (maximalIdeal S).toCotangent ⟨e (x j), map_nonunit e.toRingHom (x j) (hx j)⟩ = 0 := by
      simpa [hc] using hg
    rw [hcot_S, Ideal.toCotangent_eq_zero] at hg'
    have hcR : ∑ j ∈ s, e.symm (c j) * x j ∈ maximalIdeal R ^ 2 := by
      rw [show ∑ j ∈ s, e.symm (c j) * x j = e.symm (∑ j ∈ s, c j * e (x j)) by simp [map_sum],
        ← hmax_symm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e.symm.toRingHom hg'
    have hzeroR : ∑ j ∈ s, Ideal.Quotient.mk (maximalIdeal R) (e.symm (c j)) •
        (maximalIdeal R).toCotangent ⟨x j, hx j⟩ = 0 := by
      rw [hcot_R, Ideal.toCotangent_eq_zero]
      exact hcR
    have hmemR : e.symm (c i) ∈ maximalIdeal R :=
      Ideal.Quotient.eq_zero_iff_mem.mp (h s _ hzeroR i hi)
    rw [← hc i, Ideal.Quotient.eq_zero_iff_mem, ← hmax]
    simpa using Ideal.mem_map_of_mem e.toRingHom hmemR

private lemma exists_affineOpen_mem_of_scheme (X : Scheme.{u}) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private lemma isIso_stalkMap_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : IsIso (f.stalkMap x) :=
  ((IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance).2 x

private noncomputable def stalkRingEquivOfIsOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
  have := isIso_stalkMap_of_isOpenImmersion f x
  (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

private lemma comap_vanishingIdeal_of_isOpenImmersion {X Y : Scheme.{u}} (Z : Closeds Y)
    (j : X ⟶ Y) [IsOpenImmersion j] :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap j =
      Scheme.IdealSheafData.vanishingIdeal (Z.preimage j.continuous) := by
  let V := Scheme.IdealSheafData.vanishingIdeal Z
  have hred : IsReduced (V.comap j).subscheme := by
    rw [V.comap j |>.isReduced_subscheme_iff_radical_eq, ← comap_radical_of_isOpenImmersion,
      V.isReduced_subscheme_iff_radical_eq.mp inferInstance]
  have hsupp : (V.comap j).support = Z.preimage j.continuous := by
    ext x
    simp [V, Scheme.IdealSheafData.support_comap]
  rw [← hsupp, (V.comap j).vanishingIdeal_support,
    (V.comap j).isReduced_subscheme_iff_radical_eq.mp hred]

private lemma isReduced_subscheme_iff_openCover {X : Scheme.{u}} (D : X.IdealSheafData)
    (𝒰 : X.OpenCover) :
    IsReduced D.subscheme ↔ ∀ i, IsReduced (D.comap (𝒰.f i)).subscheme := by
  constructor
  · intro h i
    rw [D.isReduced_subscheme_iff_radical_eq] at h
    rw [(D.comap (𝒰.f i)).isReduced_subscheme_iff_radical_eq, ← comap_radical_of_isOpenImmersion, h]
  · intro h
    rw [D.isReduced_subscheme_iff_radical_eq]
    refine Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 fun i ↦ ?_
    rw [comap_radical_of_isOpenImmersion, (D.comap (𝒰.f i)).isReduced_subscheme_iff_radical_eq.mp
      (h i)]

/-- **Open-cover locality of `IsRegular` on open subschemes**: a scheme `X` is regular if and only
if every member `(U i).toScheme` of a family of open subschemes with `⨆ i, U i = ⊤` is regular. -/
theorem isRegular_iff_of_iSup_eq_top {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) :
    IsRegular X ↔ ∀ i, IsRegular (U i).toScheme := by
  let 𝒰 : X.OpenCover :=
    X.openCoverOfIsOpenCover (s := Set.range U) Subtype.val (by ext x; simp [← hU])
  rw [isRegular_iff_openCover 𝒰]
  exact ⟨fun h i ↦ h ⟨U i, i, rfl⟩, fun h ⟨_, i, rfl⟩ ↦ h i⟩

private instance instRespectsIsoIsModification : MorphismProperty.RespectsIso @IsModification :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun {f g} e hf ↦ by
    have : IsModification f.hom := hf
    let eL : f.left ≅ g.left := Arrow.leftFunc.mapIso e
    let eR : f.right ≅ g.right := Arrow.rightFunc.mapIso e
    have hw : eL.inv ≫ f.hom ≫ eR.hom = g.hom := by
      have h1 : eL.hom ≫ g.hom = f.hom ≫ eR.hom := e.hom.w
      rw [← h1, Iso.inv_hom_id_assoc]
    rw [← hw]
    infer_instance

private instance instIsZariskiLocalAtTargetIsModification :
    IsZariskiLocalAtTarget @IsModification := by
  refine IsZariskiLocalAtTarget.mk' ?_ ?_
  · intro X Y f U hf
    obtain ⟨V, hdV, hdpre, hIsoV⟩ := hf.exists_isIso_morphismRestrict
    have : IsProper (f ∣_ U) := inferInstance
    refine { toIsProper := inferInstance, exists_isIso_morphismRestrict := ?_ }
    refine ⟨U.ι ⁻¹ᵁ V, hdV.preimage U.isOpenEmbedding.isOpenMap, ?_, ?_⟩
    · have hpre_eq : ((f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ V) : Set (f ⁻¹ᵁ U)) =
          (f ⁻¹ᵁ U).ι ⁻¹' (f ⁻¹ᵁ V : Set X) := by
        ext x
        change U.ι ((f ∣_ U) x) ∈ V ↔ f ((f ⁻¹ᵁ U).ι x) ∈ V
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      rw [hpre_eq]
      exact hdpre.preimage (f ⁻¹ᵁ U).isOpenEmbedding.isOpenMap
    · have himg : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      have hIsoInf : IsIso (f ∣_ (U ⊓ V)) :=
        IsZariskiLocalAtTarget.restrict_of_le (P := isomorphisms Scheme) hIsoV inf_le_right
      exact ((isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))).mpr (himg ▸ hIsoInf)
  · intro X Y f ι U hU h
    have : IsProper f :=
      (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsProper) U hU).mpr
        fun i ↦ (h i).toIsProper
    choose V hdV hdpre hIso using fun i ↦ (h i).exists_isIso_morphismRestrict
    let W : Y.Opens := ⨆ i, (U i).ι ''ᵁ V i
    refine { toIsProper := inferInstance, exists_isIso_morphismRestrict := ⟨W, ?_, ?_, ?_⟩ }
    · rw [dense_iff_inter_open]
      intro O hO ⟨z, hzO⟩
      have hztop : z ∈ ⨆ i, U i := hU.symm ▸ trivial
      obtain ⟨i, hzi⟩ := Opens.mem_iSup.mp hztop
      have hOi : ((U i).ι ⁻¹' O).Nonempty := ⟨⟨z, hzi⟩, hzO⟩
      obtain ⟨y, hyO, hyV⟩ :=
        dense_iff_inter_open.mp (hdV i) ((U i).ι ⁻¹' O) (hO.preimage (U i).ι.continuous) hOi
      exact ⟨(U i).ι y, hyO, Opens.mem_iSup.mpr ⟨i, ⟨y, hyV, rfl⟩⟩⟩
    · rw [dense_iff_inter_open]
      intro O hO ⟨z, hzO⟩
      have hztop : f z ∈ ⨆ i, U i := hU.symm ▸ trivial
      obtain ⟨i, hzi⟩ := Opens.mem_iSup.mp hztop
      have hOi : ((f ⁻¹ᵁ U i).ι ⁻¹' O).Nonempty := ⟨⟨z, hzi⟩, hzO⟩
      obtain ⟨y, hyO, hyV⟩ := dense_iff_inter_open.mp (hdpre i) ((f ⁻¹ᵁ U i).ι ⁻¹' O)
        (hO.preimage (f ⁻¹ᵁ U i).ι.continuous) hOi
      refine ⟨(f ⁻¹ᵁ U i).ι y, hyO, ?_⟩
      change f ((f ⁻¹ᵁ U i).ι y) ∈ W
      have heq : f ((f ⁻¹ᵁ U i).ι y) = (U i).ι ((f ∣_ U i) y) := by
        rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
      rw [heq]
      exact Opens.mem_iSup.mpr ⟨i, ⟨(f ∣_ U i) y, hyV, rfl⟩⟩
    · have himg (i : ι) : W.ι ''ᵁ (W.ι ⁻¹ᵁ ((U i).ι ''ᵁ V i)) = (U i).ι ''ᵁ V i := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
        exact le_iSup (fun j ↦ (U j).ι ''ᵁ V j) i
      have hWcov : ⨆ i, W.ι ⁻¹ᵁ ((U i).ι ''ᵁ V i) = ⊤ := by
        apply W.ι.image_injective
        change W.ι ''ᵁ (⨆ i, W.ι ⁻¹ᵁ ((U i).ι ''ᵁ V i)) = W.ι ''ᵁ ⊤
        rw [Scheme.Hom.image_iSup, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
        refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
        · rw [himg i]
          exact le_iSup (fun j ↦ (U j).ι ''ᵁ V j) i
        · rw [← himg i]
          exact le_iSup (fun j ↦ W.ι ''ᵁ (W.ι ⁻¹ᵁ ((U j).ι ''ᵁ V j))) i
      refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := isomorphisms Scheme)
        (fun i ↦ W.ι ⁻¹ᵁ ((U i).ι ''ᵁ V i)) hWcov).mpr fun i ↦ ?_
      have hIsoImg : IsIso (f ∣_ ((U i).ι ''ᵁ V i)) :=
        ((isomorphisms Scheme).arrow_mk_iso_iff
          (morphismRestrictRestrict f (U i) (V i))).mp (hIso i)
      refine ((isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict f W (W.ι ⁻¹ᵁ ((U i).ι ''ᵁ V i)))).mpr ?_
      change IsIso (f ∣_ (W.ι ''ᵁ (W.ι ⁻¹ᵁ ((U i).ι ''ᵁ V i))))
      rwa [himg i]

/-- **Open-cover locality of `IsModification` on open subschemes**: `π : Z' ⟶ Z` is a modification
if and only if `π ∣_ U i` is a modification for every member of a covering family `⨆ i, U i = ⊤`.
-/
theorem isModification_iff_of_iSup_eq_top {Z' Z : Scheme.{u}} (π : Z' ⟶ Z) {ι : Type*}
    (U : ι → Z.Opens) (hU : ⨆ i, U i = ⊤) :
    IsModification π ↔ ∀ i, IsModification (π ∣_ U i) :=
  IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsModification) U hU

/-- **Open-cover locality of `IsModification`**: `π : Z' ⟶ Z` is a modification if and only if
`𝒰.pullbackHom π i` is a modification for every member of an open cover `𝒰 : Z.OpenCover`. -/
theorem isModification_iff_openCover {Z' Z : Scheme.{u}} (π : Z' ⟶ Z) (𝒰 : Z.OpenCover) :
    IsModification π ↔ ∀ i, IsModification (𝒰.pullbackHom π i) :=
  IsZariskiLocalAtTarget.iff_of_openCover (P := @IsModification) 𝒰

/-- **Open-cover locality of `IsRegularNormalCrossings`**: an ideal sheaf `D` on `X` is a regular
normal crossings divisor if and only if `D.comap (𝒰.f i)` is a regular normal crossings divisor on
`𝒰.X i` for every member of an open cover `𝒰 : X.OpenCover`. -/
theorem Scheme.IdealSheafData.isRegularNormalCrossings_iff_openCover {X : Scheme.{u}}
    (D : X.IdealSheafData) (𝒰 : X.OpenCover) :
    D.IsRegularNormalCrossings ↔ ∀ i, (D.comap (𝒰.f i)).IsRegularNormalCrossings := by
  constructor
  · intro hD i
    have : IsRegular X := hD.isRegular
    refine ⟨.of_isOpenImmersion (𝒰.f i), hD.isEffectiveCartier.comap (𝒰.f i),
      (isReduced_subscheme_iff_openCover D 𝒰).mp hD.isReduced_subscheme i, fun y ↦ ?_⟩
    obtain ⟨r, t, ht, hli, hst⟩ := hD.2.2.2 (𝒰.f i y)
    let e := stalkRingEquivOfIsOpenImmersion (𝒰.f i) y
    have := isLocalHom_ringEquiv e
    refine ⟨r, fun k ↦ e (t k), fun k ↦ map_nonunit e.toRingHom (t k) (ht k),
      (linearIndependent_toCotangentSpace_ringEquiv e t ht).mpr hli, ?_⟩
    rw [D.stalkIdeal_comap (𝒰.f i) y, hst, Ideal.map_span, Set.image_singleton]
    congr 2
    exact map_prod e.toRingHom t Finset.univ
  · intro h
    have hReg : IsRegular X := (isRegular_iff_openCover 𝒰).mpr fun i ↦ (h i).isRegular
    have hCart : D.IsEffectiveCartier := by
      refine D.isEffectiveCartier_of_forall_exists_isOpenImmersion fun x ↦ ?_
      obtain ⟨y, hy⟩ := 𝒰.covers x
      exact ⟨𝒰.X (𝒰.idx x), 𝒰.f (𝒰.idx x), inferInstance, ⟨y, hy⟩, (h (𝒰.idx x)).isEffectiveCartier⟩
    have hRed : IsReduced D.subscheme :=
      (isReduced_subscheme_iff_openCover D 𝒰).mpr fun i ↦ (h i).isReduced_subscheme
    refine ⟨hReg, hCart, hRed, fun x ↦ ?_⟩
    let idx := 𝒰.idx x
    obtain ⟨y', hy'⟩ := 𝒰.covers x
    obtain ⟨r, t, ht, hli, hst⟩ := (h idx).2.2.2 y'
    let e := (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) y').symm
    have := isLocalHom_ringEquiv e
    let eX : (𝒰.X idx).presheaf.stalk y' ≃+* X.presheaf.stalk x :=
      e.trans (X.presheaf.stalkCongr (Inseparable.of_eq hy')).commRingCatIsoToRingEquiv
    have := isLocalHom_ringEquiv eX
    have hli' : LinearIndependent (ResidueField (X.presheaf.stalk x))
        (fun k ↦ toCotangentSpace _ ⟨eX (t k), map_nonunit eX.toRingHom (t k) (ht k)⟩) :=
      (linearIndependent_toCotangentSpace_ringEquiv eX t ht).mpr hli
    have hst' : D.stalkIdeal x = Ideal.span {∏ k, eX (t k)} := by
      have hmap : (D.comap (𝒰.f idx)).stalkIdeal y' =
          (D.stalkIdeal (𝒰.f idx y')).map
            (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) y').toRingHom :=
        D.stalkIdeal_comap (𝒰.f idx) y'
      have h1 := congrArg (Ideal.map e.toRingHom) hmap
      rw [Ideal.map_map, show e.toRingHom.comp
          (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) y').toRingHom = RingHom.id _ by
        ext; exact e.apply_symm_apply _, Ideal.map_id] at h1
      obtain ⟨U, hxU⟩ := exists_affineOpen_mem_of_scheme X (𝒰.f idx y')
      have hxU' : x ∈ U.1 := hy' ▸ hxU
      rw [D.stalkIdeal_eq_map_germ U x hxU']
      have hgerm : X.presheaf.germ U.1 x hxU' =
          X.presheaf.germ U.1 (𝒰.f idx y') hxU ≫
            (X.presheaf.stalkCongr (Inseparable.of_eq hy')).hom :=
        (X.presheaf.germ_stalkSpecializes hxU (Inseparable.of_eq hy').ge).symm
      rw [hgerm, CommRingCat.hom_comp, ← Ideal.map_map,
        ← D.stalkIdeal_eq_map_germ U (𝒰.f idx y') hxU, ← h1, hst, Ideal.map_span,
        Set.image_singleton, Ideal.map_span, Set.image_singleton, map_prod]
      congr 2
      exact map_prod _ _ _
    exact ⟨r, fun k ↦ eX (t k), fun k ↦ map_nonunit eX.toRingHom (t k) (ht k), hli', hst'⟩

/-- **Open-cover locality of `IsRegularNormalCrossings` on open subschemes**: `D` is a regular
normal crossings divisor on `X` if and only if `D.comap (U i).ι` is a regular normal crossings
divisor on `(U i).toScheme` for every member of a covering family `⨆ i, U i = ⊤`. -/
theorem Scheme.IdealSheafData.isRegularNormalCrossings_iff_of_iSup_eq_top {X : Scheme.{u}}
    (D : X.IdealSheafData) {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) :
    D.IsRegularNormalCrossings ↔ ∀ i, (D.comap (U i).ι).IsRegularNormalCrossings := by
  let 𝒰 : X.OpenCover :=
    X.openCoverOfIsOpenCover (s := Set.range U) Subtype.val (by ext x; simp [← hU])
  rw [D.isRegularNormalCrossings_iff_openCover 𝒰]
  exact ⟨fun h i ↦ h ⟨U i, i, rfl⟩, fun h ⟨_, i, rfl⟩ ↦ h i⟩

end LocalityHelpers

namespace Scheme.IdealSheafData

section TransversalRegular

variable {Z' : Scheme.{u}}

/-- A divisor `E : Z'.IdealSheafData` is a **simple normal crossings divisor intersecting `Y'`
transversally** (`IsTransversalRegular E Y'`) if:
1. `E` is a regular normal crossings divisor on `Z'`;
2. `Y'.subscheme` is regular;
3. the pullback `E.comap Y'.subschemeι` is a regular normal crossings divisor on `Y'.subscheme`;
4. every irreducible component of `E.subscheme` (equipped with its reduced induced closed subscheme
   structure `vanishingIdeal`) is regular;
5. at every point `z : Y'.subscheme`, there exists a local regular-normal-crossings parameter tuple
   `(r, t, ht)` for `E` at `Y'.subschemeι z` whose images in `𝒪_{Y', z}` stay linearly independent
   in the cotangent space `𝔪_{Y', z} / 𝔪_{Y', z}²` and whose product generates
   `(E.comap Y'.subschemeι).stalkIdeal z`. -/
def IsTransversalRegular (E Y' : Z'.IdealSheafData) : Prop :=
  E.IsRegularNormalCrossings ∧
    IsRegular Y'.subscheme ∧
    (E.comap Y'.subschemeι).IsRegularNormalCrossings ∧
    (∀ C (hC : C ∈ irreducibleComponents E.subscheme),
      IsRegular (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ :
        Closeds E.subscheme)).subscheme) ∧
    ∀ z : Y'.subscheme, ∃ (r : ℕ) (t : Fin r → Z'.presheaf.stalk (Y'.subschemeι z))
      (ht : ∀ i, t i ∈ maximalIdeal (Z'.presheaf.stalk (Y'.subschemeι z))),
      LinearIndependent (ResidueField (Z'.presheaf.stalk (Y'.subschemeι z)))
        (fun i ↦ toCotangentSpace (Z'.presheaf.stalk (Y'.subschemeι z)) ⟨t i, ht i⟩) ∧
      E.stalkIdeal (Y'.subschemeι z) = Ideal.span {∏ i, t i} ∧
      LinearIndependent (ResidueField (Y'.subscheme.presheaf.stalk z))
        (fun i ↦ toCotangentSpace (Y'.subscheme.presheaf.stalk z)
          ⟨(Y'.subschemeι.stalkMap z).hom (t i),
            map_nonunit (Y'.subschemeι.stalkMap z).hom (t i) (ht i)⟩) ∧
      (E.comap Y'.subschemeι).stalkIdeal z =
        Ideal.span {∏ i, (Y'.subschemeι.stalkMap z).hom (t i)}

/-- Definitional unfolding of `Scheme.IdealSheafData.IsTransversalRegular`. -/
theorem isTransversalRegular_def (E Y' : Z'.IdealSheafData) :
    E.IsTransversalRegular Y' =
      (E.IsRegularNormalCrossings ∧
        IsRegular Y'.subscheme ∧
        (E.comap Y'.subschemeι).IsRegularNormalCrossings ∧
        (∀ C (hC : C ∈ irreducibleComponents E.subscheme),
          IsRegular (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ :
            Closeds E.subscheme)).subscheme) ∧
        ∀ z : Y'.subscheme, ∃ (r : ℕ) (t : Fin r → Z'.presheaf.stalk (Y'.subschemeι z))
          (ht : ∀ i, t i ∈ maximalIdeal (Z'.presheaf.stalk (Y'.subschemeι z))),
          LinearIndependent (ResidueField (Z'.presheaf.stalk (Y'.subschemeι z)))
            (fun i ↦ toCotangentSpace (Z'.presheaf.stalk (Y'.subschemeι z)) ⟨t i, ht i⟩) ∧
          E.stalkIdeal (Y'.subschemeι z) = Ideal.span {∏ i, t i} ∧
          LinearIndependent (ResidueField (Y'.subscheme.presheaf.stalk z))
            (fun i ↦ toCotangentSpace (Y'.subscheme.presheaf.stalk z)
              ⟨(Y'.subschemeι.stalkMap z).hom (t i),
                map_nonunit (Y'.subschemeι.stalkMap z).hom (t i) (ht i)⟩) ∧
          (E.comap Y'.subschemeι).stalkIdeal z =
            Ideal.span {∏ i, (Y'.subschemeι.stalkMap z).hom (t i)}) :=
  rfl

/-- Characterization of `Scheme.IdealSheafData.IsTransversalRegular`. -/
@[grind =]
theorem isTransversalRegular_iff (E Y' : Z'.IdealSheafData) :
    E.IsTransversalRegular Y' ↔
      E.IsRegularNormalCrossings ∧
        IsRegular Y'.subscheme ∧
        (E.comap Y'.subschemeι).IsRegularNormalCrossings ∧
        (∀ C (hC : C ∈ irreducibleComponents E.subscheme),
          IsRegular (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ :
            Closeds E.subscheme)).subscheme) ∧
        ∀ z : Y'.subscheme, ∃ (r : ℕ) (t : Fin r → Z'.presheaf.stalk (Y'.subschemeι z))
          (ht : ∀ i, t i ∈ maximalIdeal (Z'.presheaf.stalk (Y'.subschemeι z))),
          LinearIndependent (ResidueField (Z'.presheaf.stalk (Y'.subschemeι z)))
            (fun i ↦ toCotangentSpace (Z'.presheaf.stalk (Y'.subschemeι z)) ⟨t i, ht i⟩) ∧
          E.stalkIdeal (Y'.subschemeι z) = Ideal.span {∏ i, t i} ∧
          LinearIndependent (ResidueField (Y'.subscheme.presheaf.stalk z))
            (fun i ↦ toCotangentSpace (Y'.subscheme.presheaf.stalk z)
              ⟨(Y'.subschemeι.stalkMap z).hom (t i),
                map_nonunit (Y'.subschemeι.stalkMap z).hom (t i) (ht i)⟩) ∧
          (E.comap Y'.subschemeι).stalkIdeal z =
            Ideal.span {∏ i, (Y'.subschemeι.stalkMap z).hom (t i)} :=
  Iff.rfl

/-- First projection of `IsTransversalRegular`: `E` is a regular normal crossings divisor. -/
theorem IsTransversalRegular.isRegularNormalCrossings {E Y' : Z'.IdealSheafData}
    (h : E.IsTransversalRegular Y') : E.IsRegularNormalCrossings := h.1

/-- Second projection of `IsTransversalRegular`: `Y'.subscheme` is regular. -/
theorem IsTransversalRegular.isRegular_subscheme {E Y' : Z'.IdealSheafData}
    (h : E.IsTransversalRegular Y') : IsRegular Y'.subscheme := h.2.1

/-- Third projection of `IsTransversalRegular`: `E.comap Y'.subschemeι` is a regular normal
crossings divisor on `Y'.subscheme`. -/
theorem IsTransversalRegular.isRegularNormalCrossings_comap {E Y' : Z'.IdealSheafData}
    (h : E.IsTransversalRegular Y') : (E.comap Y'.subschemeι).IsRegularNormalCrossings := h.2.2.1

/-- The empty divisor `⊤` on a regular scheme `Z'` intersects any ideal sheaf `Y'` with regular
subscheme transversally. -/
@[simp]
theorem isTransversalRegular_top_of_isRegular [IsRegular Z'] (Y' : Z'.IdealSheafData)
    [IsRegular Y'.subscheme] : (⊤ : Z'.IdealSheafData).IsTransversalRegular Y' := by
  refine ⟨isRegularNormalCrossings_top_of_isRegular Z', inferInstance, ?_, ?_, fun z ↦ ?_⟩
  · rw [comap_top]
    exact isRegularNormalCrossings_top_of_isRegular Y'.subscheme
  · intro C hC
    have hempty : IsEmpty (⊤ : Z'.IdealSheafData).subscheme :=
      (Hom.ker_eq_top_iff_isEmpty (⊤ : Z'.IdealSheafData).subschemeι).mp
        (⊤ : Z'.IdealSheafData).ker_subschemeι
    exact False.elim (hC.1.1.some |> hempty.false)
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      by simp [Ideal.span_singleton_one], linearIndependent_empty_type, ?_⟩
    rw [comap_top]
    simp [Ideal.span_singleton_one]

private noncomputable def subschemePullbackHom (I : Z'.IdealSheafData) {W : Scheme.{u}}
    (j : W ⟶ Z') :
    (I.comap j).subscheme ⟶ I.subscheme :=
  (I.comapIso j).hom ≫ pullback.snd j I.subschemeι

private instance instIsOpenImmersionSubschemePullbackHom (I : Z'.IdealSheafData) {W : Scheme.{u}}
    (j : W ⟶ Z') [IsOpenImmersion j] :
    IsOpenImmersion (subschemePullbackHom I j) := by
  dsimp only [subschemePullbackHom]
  infer_instance

private lemma subschemePullbackHom_subschemeι (I : Z'.IdealSheafData) {W : Scheme.{u}}
    (j : W ⟶ Z') :
    subschemePullbackHom I j ≫ I.subschemeι = (I.comap j).subschemeι ≫ j := by
  dsimp only [subschemePullbackHom]
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, comapIso_hom_fst]

private noncomputable def subschemePullbackOpenCover (I : Z'.IdealSheafData) (𝒰 : Z'.OpenCover) :
    I.subscheme.OpenCover where
  I₀ := 𝒰.I₀
  X i := (I.comap (𝒰.f i)).subscheme
  f i := subschemePullbackHom I (𝒰.f i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ inferInstance⟩
    obtain ⟨y, hy⟩ := 𝒰.covers (I.subschemeι x)
    obtain ⟨p, _, hp⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨𝒰.idx (I.subschemeι x), (I.comapIso _).inv p, ?_⟩
    dsimp only [subschemePullbackHom]
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, hp]

private lemma preimage_mem_irreducibleComponents_subschemePullbackHom (I : Z'.IdealSheafData)
    {W : Scheme.{u}} (j : W ⟶ Z') [IsOpenImmersion j] {D : Set I.subscheme}
    (hD : D ∈ irreducibleComponents I.subscheme)
    (hne : (subschemePullbackHom I j ⁻¹' D).Nonempty) :
    subschemePullbackHom I j ⁻¹' D ∈ irreducibleComponents (I.comap j).subscheme := by
  let g := subschemePullbackHom I j
  refine preimage_mem_irreducibleComponents_of_isPreirreducible_fiber hD
    g.continuous g.isOpenEmbedding.isOpenMap ?_ ?_
  · intro x
    by_cases hx : x ∈ Set.range g
    · obtain ⟨y, rfl⟩ := hx
      have hsing : g ⁻¹' {g y} = {y} := by
        ext y'
        simp [g.isOpenEmbedding.injective.eq_iff]
      rw [hsing]
      exact isPreirreducible_singleton
    · have hemp : g ⁻¹' {x} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hx ⟨y, h⟩
      rw [hemp]
      exact isPreirreducible_empty
  · obtain ⟨y, hy⟩ := hne
    exact ⟨g y, hy, ⟨y, rfl⟩⟩

private lemma stalkMap_comm_subschemePullbackHom (Y' : Z'.IdealSheafData) {W : Scheme.{u}}
    (j : W ⟶ Z') [IsOpenImmersion j] (z : (Y'.comap j).subscheme)
    (s : Z'.presheaf.stalk (Y'.subschemeι (subschemePullbackHom Y' j z))) :
    have hpt : Y'.subschemeι (subschemePullbackHom Y' j z) =
        j ((Y'.comap j).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, subschemePullbackHom_subschemeι, Scheme.Hom.comp_apply]
    ((Y'.comap j).subschemeι.stalkMap z).hom
        (((Z'.presheaf.stalkCongr (Inseparable.of_eq hpt)).commRingCatIsoToRingEquiv.trans
          (stalkRingEquivOfIsOpenImmersion j ((Y'.comap j).subschemeι z))) s) =
      stalkRingEquivOfIsOpenImmersion (subschemePullbackHom Y' j) z
        ((Y'.subschemeι.stalkMap (subschemePullbackHom Y' j z)).hom s) := by
  intro hpt
  have hc1 := Scheme.Hom.stalkMap_congr_hom (subschemePullbackHom Y' j ≫ Y'.subschemeι)
    ((Y'.comap j).subschemeι ≫ j) (subschemePullbackHom_subschemeι Y' j) z
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hc1
  exact (ConcreteCategory.congr_hom hc1 s).symm

/-- `IsTransversalRegular` pulls back along any open immersion `j : W ⟶ Z'`. -/
theorem IsTransversalRegular.comap {E Y' : Z'.IdealSheafData} (h : E.IsTransversalRegular Y')
    {W : Scheme.{u}} (j : W ⟶ Z') [IsOpenImmersion j] :
    (E.comap j).IsTransversalRegular (Y'.comap j) := by
  let 𝒰 : Z'.OpenCover := Z'.affineCover.add j
  have hENC : (E.comap j).IsRegularNormalCrossings :=
    (E.isRegularNormalCrossings_iff_openCover 𝒰).mp h.1 .none
  have hYreg : IsRegular (Y'.comap j).subscheme := by
    have : IsRegular Y'.subscheme := h.2.1
    exact .of_isOpenImmersion (subschemePullbackHom Y' j)
  have hEY_NC : ((E.comap j).comap (Y'.comap j).subschemeι).IsRegularNormalCrossings := by
    let 𝒱 := subschemePullbackOpenCover Y' 𝒰
    have hcomm : (E.comap j).comap (Y'.comap j).subschemeι =
        (E.comap Y'.subschemeι).comap (subschemePullbackHom Y' j) := by
      rw [← comap_comp, ← comap_comp, subschemePullbackHom_subschemeι]
    rw [hcomm]
    exact ((E.comap Y'.subschemeι).isRegularNormalCrossings_iff_openCover 𝒱).mp h.2.2.1
      (Option.none : 𝒰.I₀)
  have hComp : ∀ C (hC : C ∈ irreducibleComponents (E.comap j).subscheme),
      IsRegular (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ :
        Closeds (E.comap j).subscheme)).subscheme := by
    intro C hC
    let g := subschemePullbackHom E j
    have hcl_irred : IsIrreducible (closure (g '' C)) :=
      (hC.1.image _ g.continuous.continuousOn).closure
    obtain ⟨D, hD_mem, hD_sub⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible _ hcl_irred
    have hC_sub_pre : C ⊆ g ⁻¹' D := fun x hx ↦ hD_sub (subset_closure ⟨x, hx, rfl⟩)
    have hpre_D : g ⁻¹' D ∈ irreducibleComponents (E.comap j).subscheme :=
      preimage_mem_irreducibleComponents_subschemePullbackHom E j hD_mem
        (hC.1.1.mono hC_sub_pre)
    have hCD : C = g ⁻¹' D := le_antisymm hC_sub_pre (hC.2 hpre_D.1 hC_sub_pre)
    let ZD : Closeds E.subscheme := ⟨D, isClosed_of_mem_irreducibleComponents D hD_mem⟩
    let ZC : Closeds (E.comap j).subscheme := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
    have hZC : ZC = ZD.preimage g.continuous := by
      ext x; change x ∈ C ↔ x ∈ g ⁻¹' D; rw [hCD]
    have hvan : vanishingIdeal ZC = (vanishingIdeal ZD).comap g := by
      rw [hZC, AlgebraicGeometry.comap_vanishingIdeal_of_isOpenImmersion]
    rw [hvan]
    have : IsRegular (vanishingIdeal ZD).subscheme := h.2.2.2.1 D hD_mem
    exact .of_isOpenImmersion (subschemePullbackHom (vanishingIdeal ZD) g)
  refine ⟨hENC, hYreg, hEY_NC, hComp, fun z ↦ ?_⟩
  let gY := subschemePullbackHom Y' j
  obtain ⟨r, t, ht, hliZ, hstZ, hliY, hstY⟩ := h.2.2.2.2 (gY z)
  have hpt : Y'.subschemeι (gY z) = j ((Y'.comap j).subschemeι z) := by
    rw [← Scheme.Hom.comp_apply, subschemePullbackHom_subschemeι, Scheme.Hom.comp_apply]
  let x₀ := (Y'.comap j).subschemeι z
  let eZ : Z'.presheaf.stalk (Y'.subschemeι (gY z)) ≃+* W.presheaf.stalk x₀ :=
    (Z'.presheaf.stalkCongr (Inseparable.of_eq hpt)).commRingCatIsoToRingEquiv.trans
      (stalkRingEquivOfIsOpenImmersion j x₀)
  have := isLocalHom_ringEquiv eZ
  let eY : Y'.subscheme.presheaf.stalk (gY z) ≃+* (Y'.comap j).subscheme.presheaf.stalk z :=
    stalkRingEquivOfIsOpenImmersion gY z
  have := isLocalHom_ringEquiv eY
  let t' : Fin r → W.presheaf.stalk x₀ := fun k ↦ eZ (t k)
  have ht' (k : Fin r) : t' k ∈ maximalIdeal (W.presheaf.stalk x₀) :=
    map_nonunit eZ.toRingHom (t k) (ht k)
  have hliZ' : LinearIndependent (ResidueField (W.presheaf.stalk x₀))
      (fun k ↦ toCotangentSpace _ ⟨t' k, ht' k⟩) :=
    (linearIndependent_toCotangentSpace_ringEquiv eZ t ht).mpr hliZ
  have hcomm_stalk (k : Fin r) :
      ((Y'.comap j).subschemeι.stalkMap z).hom (t' k) =
        eY ((Y'.subschemeι.stalkMap (gY z)).hom (t k)) :=
    stalkMap_comm_subschemePullbackHom Y' j z (t k)
  have hstZ' : (E.comap j).stalkIdeal x₀ = Ideal.span {∏ k, t' k} := by
    rw [E.stalkIdeal_comap j x₀]
    obtain ⟨U, hxU⟩ := exists_affineOpen_mem_of_scheme Z' (Y'.subschemeι (gY z))
    have hxU' : j x₀ ∈ U.1 := hpt ▸ hxU
    rw [E.stalkIdeal_eq_map_germ U (j x₀) hxU', Ideal.map_map, ← CommRingCat.hom_comp]
    have hgerm : Z'.presheaf.germ U.1 (j x₀) hxU' =
        Z'.presheaf.germ U.1 (Y'.subschemeι (gY z)) hxU ≫
          (Z'.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom :=
      (Z'.presheaf.germ_stalkSpecializes hxU (Inseparable.of_eq hpt).ge).symm
    rw [hgerm, Category.assoc, CommRingCat.hom_comp, ← Ideal.map_map,
      ← E.stalkIdeal_eq_map_germ U (Y'.subschemeι (gY z)) hxU, hstZ, Ideal.map_span,
      Set.image_singleton]
    congr 2
    exact map_prod eZ.toRingHom t Finset.univ
  have hliY' : LinearIndependent (ResidueField ((Y'.comap j).subscheme.presheaf.stalk z))
      (fun k ↦ toCotangentSpace _ ⟨((Y'.comap j).subschemeι.stalkMap z).hom (t' k),
        map_nonunit _ _ (ht' k)⟩) := by
    have hliY0 := (linearIndependent_toCotangentSpace_ringEquiv eY
      (fun k ↦ (Y'.subschemeι.stalkMap (gY z)).hom (t k))
      (fun k ↦ map_nonunit _ _ (ht k))).mpr hliY
    convert hliY0 using 1
    ext k
    congr 1
    exact Subtype.ext (hcomm_stalk k)
  have hstY' : ((E.comap j).comap (Y'.comap j).subschemeι).stalkIdeal z =
      Ideal.span {∏ k, ((Y'.comap j).subschemeι.stalkMap z).hom (t' k)} := by
    have hcomm : (E.comap j).comap (Y'.comap j).subschemeι = (E.comap Y'.subschemeι).comap gY := by
      rw [← comap_comp, ← comap_comp, subschemePullbackHom_subschemeι]
    rw [hcomm, (E.comap Y'.subschemeι).stalkIdeal_comap gY z, hstY, Ideal.map_span,
      Set.image_singleton]
    congr 2
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (hcomm_stalk k).symm
  exact ⟨r, t', ht', hliZ', hstZ', hliY', hstY'⟩

/-- **Open-cover locality of `IsTransversalRegular`**: `E.IsTransversalRegular Y'` holds on `Z'`
if and only if `(E.comap (𝒰.f i)).IsTransversalRegular (Y'.comap (𝒰.f i))` holds on `𝒰.X i` for
every member of an open cover `𝒰 : Z'.OpenCover`. -/
theorem isTransversalRegular_iff_openCover (E Y' : Z'.IdealSheafData) (𝒰 : Z'.OpenCover) :
    E.IsTransversalRegular Y' ↔
      ∀ i, (E.comap (𝒰.f i)).IsTransversalRegular (Y'.comap (𝒰.f i)) := by
  refine ⟨fun h i ↦ h.comap (𝒰.f i), fun h ↦ ?_⟩
  let 𝒱E := subschemePullbackOpenCover E 𝒰
  let 𝒱Y := subschemePullbackOpenCover Y' 𝒰
  have hENC : E.IsRegularNormalCrossings :=
    (E.isRegularNormalCrossings_iff_openCover 𝒰).mpr fun i ↦ (h i).1
  have hYreg : IsRegular Y'.subscheme :=
    (isRegular_iff_openCover 𝒱Y).mpr fun i ↦ (h (i : 𝒰.I₀)).2.1
  have hEY_NC : (E.comap Y'.subschemeι).IsRegularNormalCrossings := by
    refine ((E.comap Y'.subschemeι).isRegularNormalCrossings_iff_openCover 𝒱Y).mpr fun i ↦ ?_
    let idx : 𝒰.I₀ := i
    have hcomm : (E.comap Y'.subschemeι).comap (subschemePullbackHom Y' (𝒰.f idx)) =
        (E.comap (𝒰.f idx)).comap (Y'.comap (𝒰.f idx)).subschemeι := by
      rw [← comap_comp, ← comap_comp, subschemePullbackHom_subschemeι]
    exact hcomm ▸ (h idx).2.2.1
  have hComp : ∀ C (hC : C ∈ irreducibleComponents E.subscheme),
      IsRegular (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ :
        Closeds E.subscheme)).subscheme := by
    intro C hC
    let ZC : Closeds E.subscheme := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
    let 𝒲 := subschemePullbackOpenCover (vanishingIdeal ZC) 𝒱E
    refine (isRegular_iff_openCover 𝒲).mpr fun i ↦ ?_
    let idx : 𝒰.I₀ := i
    let gE := subschemePullbackHom E (𝒰.f idx)
    change IsRegular ((vanishingIdeal ZC).comap gE).subscheme
    by_cases hne : (gE ⁻¹' C).Nonempty
    · have hpre_irred : gE ⁻¹' C ∈ irreducibleComponents (E.comap (𝒰.f idx)).subscheme :=
        preimage_mem_irreducibleComponents_subschemePullbackHom E (𝒰.f idx) hC hne
      have hvan : (vanishingIdeal ZC).comap gE =
          vanishingIdeal ⟨gE ⁻¹' C, isClosed_of_mem_irreducibleComponents _ hpre_irred⟩ :=
        AlgebraicGeometry.comap_vanishingIdeal_of_isOpenImmersion ZC gE
      rw [hvan]
      exact (h idx).2.2.2.1 _ hpre_irred
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hbot : ZC.preimage gE.continuous = ⊥ := by
        ext y; change y ∈ gE ⁻¹' C ↔ False; simp [hne]
      have htop : (vanishingIdeal ZC).comap gE = ⊤ := by
        rw [AlgebraicGeometry.comap_vanishingIdeal_of_isOpenImmersion, hbot, vanishingIdeal_bot]
      rw [htop]
      let T : (E.comap (𝒰.f idx)).subscheme.IdealSheafData := ⊤
      have hempty : IsEmpty T.subscheme := (Hom.ker_eq_top_iff_isEmpty T.subschemeι).mp
        T.ker_subschemeι
      have : IsLocallyNoetherian (𝒰.X idx) := (h idx).1.isRegular.toIsLocallyNoetherian
      have : IsLocallyNoetherian T.subscheme := inferInstance
      exact ⟨fun pt ↦ hempty.elim pt⟩
  refine ⟨hENC, hYreg, hEY_NC, hComp, fun z ↦ ?_⟩
  have hcov : ∃ (idx : 𝒰.I₀) (w : (Y'.comap (𝒰.f idx)).subscheme),
      subschemePullbackHom Y' (𝒰.f idx) w = z :=
    ⟨𝒱Y.idx z, 𝒱Y.covers z⟩
  rcases hcov with ⟨idx, w, rfl⟩
  let gY := subschemePullbackHom Y' (𝒰.f idx)
  obtain ⟨r, t, ht, hliZ, hstZ, hliY, hstY⟩ := (h idx).2.2.2.2 w
  let x₀ := (Y'.comap (𝒰.f idx)).subschemeι w
  have hpt : 𝒰.f idx x₀ = Y'.subschemeι (gY w) := by
    dsimp only [x₀, gY]
    rw [← Scheme.Hom.comp_apply, ← subschemePullbackHom_subschemeι, Scheme.Hom.comp_apply]
  let eZ₀ : Z'.presheaf.stalk (Y'.subschemeι (gY w)) ≃+* (𝒰.X idx).presheaf.stalk x₀ :=
    (Z'.presheaf.stalkCongr (Inseparable.of_eq hpt.symm)).commRingCatIsoToRingEquiv.trans
      (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) x₀)
  let eZ : (𝒰.X idx).presheaf.stalk x₀ ≃+* Z'.presheaf.stalk (Y'.subschemeι (gY w)) := eZ₀.symm
  have := isLocalHom_ringEquiv eZ
  let eY : (Y'.comap (𝒰.f idx)).subscheme.presheaf.stalk w ≃+*
      Y'.subscheme.presheaf.stalk (gY w) :=
    (stalkRingEquivOfIsOpenImmersion gY w).symm
  have := isLocalHom_ringEquiv eY
  let t' : Fin r → Z'.presheaf.stalk (Y'.subschemeι (gY w)) := fun k ↦ eZ (t k)
  have ht' (k : Fin r) : t' k ∈ maximalIdeal (Z'.presheaf.stalk (Y'.subschemeι (gY w))) :=
    map_nonunit eZ.toRingHom (t k) (ht k)
  have hliZ' : LinearIndependent (ResidueField (Z'.presheaf.stalk (Y'.subschemeι (gY w))))
      (fun k ↦ toCotangentSpace _ ⟨t' k, ht' k⟩) :=
    (linearIndependent_toCotangentSpace_ringEquiv eZ t ht).mpr hliZ
  have hcomm_stalk (k : Fin r) :
      (Y'.subschemeι.stalkMap (gY w)).hom (t' k) =
        eY (((Y'.comap (𝒰.f idx)).subschemeι.stalkMap w).hom (t k)) := by
    apply (stalkRingEquivOfIsOpenImmersion gY w).injective
    rw [RingEquiv.apply_symm_apply]
    have key := stalkMap_comm_subschemePullbackHom Y' (𝒰.f idx) w (t' k)
    have heZ_inv : eZ₀ (t' k) = t k := eZ₀.apply_symm_apply (t k)
    exact (key.symm.trans (congrArg ((Y'.comap (𝒰.f idx)).subschemeι.stalkMap w).hom heZ_inv))
  have hstZ' : E.stalkIdeal (Y'.subschemeι (gY w)) = Ideal.span {∏ k, t' k} := by
    have hmap : (E.comap (𝒰.f idx)).stalkIdeal x₀ =
        (E.stalkIdeal (𝒰.f idx x₀)).map
          (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) x₀).toRingHom :=
      E.stalkIdeal_comap (𝒰.f idx) x₀
    have h1 := congrArg
      (Ideal.map (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) x₀).symm.toRingHom) hmap
    rw [Ideal.map_map, show (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) x₀).symm.toRingHom.comp
        (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) x₀).toRingHom = RingHom.id _ by
      ext; exact (stalkRingEquivOfIsOpenImmersion (𝒰.f idx) x₀).symm_apply_apply _,
      Ideal.map_id] at h1
    obtain ⟨U, hxU⟩ := exists_affineOpen_mem_of_scheme Z' (𝒰.f idx x₀)
    have hxU' : Y'.subschemeι (gY w) ∈ U.1 := hpt ▸ hxU
    rw [E.stalkIdeal_eq_map_germ U (Y'.subschemeι (gY w)) hxU']
    have hgerm : Z'.presheaf.germ U.1 (Y'.subschemeι (gY w)) hxU' =
        Z'.presheaf.germ U.1 (𝒰.f idx x₀) hxU ≫
          (Z'.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom :=
      (Z'.presheaf.germ_stalkSpecializes hxU (Inseparable.of_eq hpt).ge).symm
    rw [hgerm, CommRingCat.hom_comp, ← Ideal.map_map,
      ← E.stalkIdeal_eq_map_germ U (𝒰.f idx x₀) hxU, ← h1, hstZ, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton, map_prod, map_prod]
    congr 2
  have hliY' : LinearIndependent (ResidueField (Y'.subscheme.presheaf.stalk (gY w)))
      (fun k ↦ toCotangentSpace _ ⟨(Y'.subschemeι.stalkMap (gY w)).hom (t' k),
        map_nonunit _ _ (ht' k)⟩) := by
    have hliY0 := (linearIndependent_toCotangentSpace_ringEquiv eY
      (fun k ↦ ((Y'.comap (𝒰.f idx)).subschemeι.stalkMap w).hom (t k))
      (fun k ↦ map_nonunit _ _ (ht k))).mpr hliY
    convert hliY0 using 1
    ext k
    congr 1
    exact Subtype.ext (hcomm_stalk k)
  have hstY' : (E.comap Y'.subschemeι).stalkIdeal (gY w) =
      Ideal.span {∏ k, (Y'.subschemeι.stalkMap (gY w)).hom (t' k)} := by
    have hcomm : (E.comap Y'.subschemeι).comap gY =
        (E.comap (𝒰.f idx)).comap (Y'.comap (𝒰.f idx)).subschemeι := by
      rw [← comap_comp, ← comap_comp, subschemePullbackHom_subschemeι]
    have hmap : ((E.comap Y'.subschemeι).comap gY).stalkIdeal w =
        ((E.comap Y'.subschemeι).stalkIdeal (gY w)).map
          (stalkRingEquivOfIsOpenImmersion gY w).toRingHom :=
      (E.comap Y'.subschemeι).stalkIdeal_comap gY w
    rw [hcomm, hstY] at hmap
    have h1 := congrArg (Ideal.map eY.toRingHom) hmap
    rw [Ideal.map_map, show eY.toRingHom.comp
        (stalkRingEquivOfIsOpenImmersion gY w).toRingHom = RingHom.id _ by
      ext; exact (stalkRingEquivOfIsOpenImmersion gY w).symm_apply_apply _,
      Ideal.map_id] at h1
    rw [← h1, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (hcomm_stalk k).symm
  exact ⟨r, t', ht', hliZ', hstZ', hliY', hstY'⟩

/-- **Open-cover locality of `IsTransversalRegular` on open subschemes**: `E.IsTransversalRegular`
holds for `Y'` on `Z'` if and only if `(E.comap (U i).ι).IsTransversalRegular (Y'.comap (U i).ι)`
holds on `(U i).toScheme` for every member of a covering family `⨆ i, U i = ⊤`. -/
theorem isTransversalRegular_iff_of_iSup_eq_top (E Y' : Z'.IdealSheafData) {ι : Type*}
    (U : ι → Z'.Opens) (hU : ⨆ i, U i = ⊤) :
    E.IsTransversalRegular Y' ↔ ∀ i, (E.comap (U i).ι).IsTransversalRegular (Y'.comap (U i).ι) := by
  let 𝒰 : Z'.OpenCover :=
    Z'.openCoverOfIsOpenCover (s := Set.range U) Subtype.val (by ext x; simp [← hU])
  rw [isTransversalRegular_iff_openCover E Y' 𝒰]
  exact ⟨fun h i ↦ h ⟨U i, i, rfl⟩, fun h ⟨_, i, rfl⟩ ↦ h i⟩

end TransversalRegular

end Scheme.IdealSheafData

section EmbeddedResolution

variable {Z Z' : Scheme.{u}}

/-- **Characteristic-free embedded resolution of singularities**: for a reduced closed subscheme
`Y = I.subscheme ⊆ Z` inside a regular ambient scheme `Z` and a morphism `π : Z' ⟶ Z`, `π` is an
embedded resolution of singularities of `I` (`IsEmbeddedResolution I π`) if `Z` and `Z'` are
regular, `Y` is reduced, `π` is a proper birational modification, the embedded singular locus
`I.subschemeι '' I.subscheme.regularLocusᶜ` is closed in `Z` (with open complement `U_reg`), and:
- `(a)` the strict transform `Y' = I.strictTransformOfOpen π U_reg` has regular closed subscheme;
- `(b)` `π ∣_ U_reg` is an isomorphism outside the singular locus of `Y`;
- `(c)` the reduced preimage `E = vanishingIdeal (π ⁻¹' Sing(Y))` is a simple normal crossings
  divisor on `Z'` intersecting `Y'` transversally (`E.IsTransversalRegular Y'`). -/
def IsEmbeddedResolution (I : Z.IdealSheafData) (π : Z' ⟶ Z) : Prop :=
  IsRegular Z ∧ IsReduced I.subscheme ∧ IsModification π ∧ IsRegular Z' ∧
    ∃ hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ),
      let U_reg : Z.Opens := ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
      let Y' : Z'.IdealSheafData := I.strictTransformOfOpen π U_reg
      let E : Z'.IdealSheafData :=
        Scheme.IdealSheafData.vanishingIdeal
          ⟨π ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ), hSing.preimage π.continuous⟩
      IsRegular Y'.subscheme ∧ IsIso (π ∣_ U_reg) ∧ E.IsTransversalRegular Y'

/-- Definitional unfolding of `AlgebraicGeometry.IsEmbeddedResolution`. -/
theorem isEmbeddedResolution_def (I : Z.IdealSheafData) (π : Z' ⟶ Z) :
    IsEmbeddedResolution I π =
      (IsRegular Z ∧ IsReduced I.subscheme ∧ IsModification π ∧ IsRegular Z' ∧
        ∃ hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ),
          let U_reg : Z.Opens := ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
          let Y' : Z'.IdealSheafData := I.strictTransformOfOpen π U_reg
          let E : Z'.IdealSheafData :=
            Scheme.IdealSheafData.vanishingIdeal
              ⟨π ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ), hSing.preimage π.continuous⟩
          IsRegular Y'.subscheme ∧ IsIso (π ∣_ U_reg) ∧ E.IsTransversalRegular Y') :=
  rfl

/-- Characterization of `AlgebraicGeometry.IsEmbeddedResolution`. -/
@[grind =]
theorem isEmbeddedResolution_iff (I : Z.IdealSheafData) (π : Z' ⟶ Z) :
    IsEmbeddedResolution I π ↔
      IsRegular Z ∧ IsReduced I.subscheme ∧ IsModification π ∧ IsRegular Z' ∧
        ∃ hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ),
          let U_reg : Z.Opens := ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
          let Y' : Z'.IdealSheafData := I.strictTransformOfOpen π U_reg
          let E : Z'.IdealSheafData :=
            Scheme.IdealSheafData.vanishingIdeal
              ⟨π ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ), hSing.preimage π.continuous⟩
          IsRegular Y'.subscheme ∧ IsIso (π ∣_ U_reg) ∧ E.IsTransversalRegular Y' :=
  Iff.rfl

/-- Every embedded resolution `π : Z' ⟶ Z` is a desingularization of the ambient scheme `Z`. -/
theorem IsEmbeddedResolution.isDesingularization {I : Z.IdealSheafData} {π : Z' ⟶ Z}
    (h : IsEmbeddedResolution I π) : IsDesingularization π :=
  have := h.2.2.1
  have := h.2.2.2.1
  { toIsModification := ‹_›, isRegular_source := ‹_› }

/-- If `Z` and `I.subscheme` are already regular, then `𝟙 Z` is an embedded resolution of `I`. -/
theorem isEmbeddedResolution_id_of_isRegular [IsRegular Z] (I : Z.IdealSheafData)
    [IsRegular I.subscheme] : IsEmbeddedResolution I (𝟙 Z) := by
  have hRed : IsReduced I.subscheme :=
    Scheme.isReduced_of_regularLocus_eq_univ (Scheme.regularLocus_eq_univ I.subscheme)
  have hSing_empty : I.subschemeι '' I.subscheme.regularLocusᶜ = ∅ := by
    rw [Scheme.regularLocus_eq_univ, Set.compl_univ, Set.image_empty]
  have hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ) := by
    rw [hSing_empty]; exact isClosed_empty
  refine ⟨inferInstance, hRed, inferInstance, inferInstance, hSing, ?_⟩
  let U_reg : Z.Opens := ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
  have hU_top : U_reg = ⊤ := by ext x; simp [U_reg, hSing_empty]
  have hY' : I.strictTransformOfOpen (𝟙 Z) U_reg = I := by
    rw [hU_top, Scheme.IdealSheafData.strictTransformOfOpen_id_top]
  let ZSing : Closeds Z :=
    ⟨(𝟙 Z : Z ⟶ Z) ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ),
      hSing.preimage (𝟙 Z : Z ⟶ Z).continuous⟩
  have hE : Scheme.IdealSheafData.vanishingIdeal ZSing = ⊤ := by
    have hbot : ZSing = ⊥ := by
      ext x
      change x ∈ (𝟙 Z : Z ⟶ Z) ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ) ↔ False
      simp [hSing_empty]
    rw [hbot, Scheme.IdealSheafData.vanishingIdeal_bot]
  have hTrans : (Scheme.IdealSheafData.vanishingIdeal ZSing).IsTransversalRegular
      (I.strictTransformOfOpen (𝟙 Z) U_reg) := by
    rw [hE, hY']
    exact Scheme.IdealSheafData.isTransversalRegular_top_of_isRegular I
  refine ⟨hTrans.isRegular_subscheme, ?_, hTrans⟩
  change IsIso ((𝟙 Z : Z ⟶ Z) ∣_ U_reg)
  rw [hU_top]
  infer_instance

private lemma preimage_image_compl_regularLocus_of_isOpenImmersion (I : Z.IdealSheafData)
    {W : Scheme.{u}} (j : W ⟶ Z) [IsOpenImmersion j] :
    j ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ) =
      (I.comap j).subschemeι '' (I.comap j).subscheme.regularLocusᶜ := by
  let p : (I.comap j).subscheme ⟶ I.subscheme :=
    (I.comapIso j).hom ≫ pullback.snd j I.subschemeι
  have hp_comm : p ≫ I.subschemeι = (I.comap j).subschemeι ≫ j := by
    dsimp only [p]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      Scheme.IdealSheafData.comapIso_hom_fst]
  ext w
  constructor
  · rintro ⟨y, hy, hyw⟩
    obtain ⟨z, hz_fst, hz_snd⟩ := Scheme.Pullback.exists_preimage_pullback w y hyw.symm
    let z' : (I.comap j).subscheme := (I.comapIso j).inv z
    have hpz' : p z' = y := by
      dsimp only [p, z']
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, hz_snd]
    have hιz' : (I.comap j).subschemeι z' = w := by
      have hfst : (I.comapIso j).inv ≫ (I.comap j).subschemeι = pullback.fst j I.subschemeι := by
        rw [Iso.inv_comp_eq, Scheme.IdealSheafData.comapIso_hom_fst]
      exact (congrArg (fun g ↦ g z) hfst).trans hz_fst
    refine ⟨z', ?_, hιz'⟩
    intro hreg
    apply hy
    rw [Scheme.mem_regularLocus] at hreg ⊢
    rw [← hpz']
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion p z').mpr hreg
  · rintro ⟨z', hz', rfl⟩
    refine ⟨p z', ?_, by rw [← Scheme.Hom.comp_apply, hp_comm, Scheme.Hom.comp_apply]⟩
    intro hreg
    apply hz'
    rw [Scheme.mem_regularLocus] at hreg ⊢
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion p z').mp hreg

private lemma regularLocusOpen_comap_eq (I : Z.IdealSheafData) (V : Z.Opens)
    (hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ))
    (hSingV : IsClosed
      ((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ)) :
    (⟨((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ)ᶜ,
        hSingV.isOpen_compl⟩ : V.toScheme.Opens) =
      V.ι ⁻¹ᵁ ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩ := by
  ext x
  change x ∉ (I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ ↔
    V.ι x ∈ (I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ
  rw [← preimage_image_compl_regularLocus_of_isOpenImmersion I V.ι,
    Set.mem_compl_iff, Set.mem_preimage]

private lemma vanishingIdeal_preimage_sing_comap (I : Z.IdealSheafData) (π : Z' ⟶ Z)
    (V : Z.Opens) (hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ))
    (hSingV : IsClosed
      ((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ)) :
    Scheme.IdealSheafData.vanishingIdeal
        ⟨(π ∣_ V) ⁻¹' ((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ),
          hSingV.preimage (π ∣_ V).continuous⟩ =
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨π ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ),
          hSing.preimage π.continuous⟩).comap (π ⁻¹ᵁ V).ι := by
  have hZSing :
      (⟨(π ∣_ V) ⁻¹' ((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ),
          hSingV.preimage (π ∣_ V).continuous⟩ : Closeds (π ⁻¹ᵁ V).toScheme) =
        (⟨π ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ),
          hSing.preimage π.continuous⟩ : Closeds Z').preimage (π ⁻¹ᵁ V).ι.continuous := by
    ext x
    change (π ∣_ V) x ∈
        (I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ ↔
      π ((π ⁻¹ᵁ V).ι x) ∈ I.subschemeι '' I.subscheme.regularLocusᶜ
    rw [← preimage_image_compl_regularLocus_of_isOpenImmersion I V.ι, Set.mem_preimage,
      ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  rw [hZSing, comap_vanishingIdeal_of_isOpenImmersion]

private lemma isEmbeddedResolution_restrictOpen {I : Z.IdealSheafData} {π : Z' ⟶ Z}
    (h : IsEmbeddedResolution I π) (V : Z.Opens) :
    IsEmbeddedResolution (I.comap V.ι) (π ∣_ V) := by
  rcases h with ⟨hRegZ, hRedI, hMod, hRegZ', hSing, _, hIsoU, hTrans⟩
  have : IsRegular Z := hRegZ
  have : IsRegular Z' := hRegZ'
  have hRegV : IsRegular V.toScheme := .of_isOpenImmersion V.ι
  have hRedV : IsReduced (I.comap V.ι).subscheme := by
    let s : Set Z.Opens := {V, ⊤}
    let 𝒰 : Z.OpenCover :=
      Z.openCoverOfIsOpenCover (s := s) Subtype.val (by ext x; simp [s])
    exact (isReduced_subscheme_iff_openCover I 𝒰).mp hRedI ⟨V, by simp [s]⟩
  have hModV : IsModification (π ∣_ V) := by
    let U : Fin 2 → Z.Opens := ![V, ⊤]
    have hU : ⨆ i, U i = ⊤ := top_le_iff.mp (le_iSup U 1)
    exact (isModification_iff_of_iSup_eq_top π U hU).mp hMod 0
  have hRegZ'V : IsRegular (π ⁻¹ᵁ V).toScheme := .of_isOpenImmersion (π ⁻¹ᵁ V).ι
  have hSingV : IsClosed
      ((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ) := by
    rw [← preimage_image_compl_regularLocus_of_isOpenImmersion I V.ι]
    exact hSing.preimage V.ι.continuous
  refine ⟨hRegV, hRedV, hModV, hRegZ'V, hSingV, ?_⟩
  let U_reg : Z.Opens := ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
  let U_reg_V : V.toScheme.Opens :=
    ⟨((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ)ᶜ, hSingV.isOpen_compl⟩
  have hUreg_eq : U_reg_V = V.ι ⁻¹ᵁ U_reg :=
    regularLocusOpen_comap_eq I V hSing hSingV
  have hY'_eq : (I.comap V.ι).strictTransformOfOpen (π ∣_ V) U_reg_V =
      (I.strictTransformOfOpen π U_reg).comap (π ⁻¹ᵁ V).ι := by
    rw [hUreg_eq, ← Scheme.IdealSheafData.comap_strictTransformOfOpen]
  have hE_eq := vanishingIdeal_preimage_sing_comap I π V hSing hSingV
  have hTrans_V : (Scheme.IdealSheafData.vanishingIdeal
      ⟨(π ∣_ V) ⁻¹' ((I.comap V.ι).subschemeι '' (I.comap V.ι).subscheme.regularLocusᶜ),
        hSingV.preimage (π ∣_ V).continuous⟩).IsTransversalRegular
      ((I.comap V.ι).strictTransformOfOpen (π ∣_ V) U_reg_V) := by
    rw [hE_eq, hY'_eq]
    let W : Fin 2 → Z'.Opens := ![π ⁻¹ᵁ V, ⊤]
    have hW : ⨆ i, W i = ⊤ := top_le_iff.mp (le_iSup W 1)
    exact (Scheme.IdealSheafData.isTransversalRegular_iff_of_iSup_eq_top _ _ W hW).mp hTrans 0
  refine ⟨hTrans_V.isRegular_subscheme, ?_, hTrans_V⟩
  change IsIso ((π ∣_ V) ∣_ U_reg_V)
  rw [hUreg_eq]
  have himg : V.ι ''ᵁ (V.ι ⁻¹ᵁ U_reg) = V ⊓ U_reg := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have hIsoInf : IsIso (π ∣_ (V ⊓ U_reg)) :=
    IsZariskiLocalAtTarget.restrict_of_le (P := isomorphisms Scheme) hIsoU inf_le_right
  exact ((isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict π V (V.ι ⁻¹ᵁ U_reg))).mpr (himg ▸ hIsoInf)

private lemma isEmbeddedResolution_of_openCover {I : Z.IdealSheafData} {π : Z' ⟶ Z}
    {ι : Type*} (U : ι → Z.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, IsEmbeddedResolution (I.comap (U i).ι) (π ∣_ U i)) :
    IsEmbeddedResolution I π := by
  let 𝒰 : Z.OpenCover :=
    Z.openCoverOfIsOpenCover (s := Set.range U) Subtype.val (by ext x; simp [← hU])
  have hRegZ : IsRegular Z := (isRegular_iff_of_iSup_eq_top U hU).mpr fun i ↦ (h i).1
  have hRedI : IsReduced I.subscheme :=
    (isReduced_subscheme_iff_openCover I 𝒰).mpr fun ⟨_, i, rfl⟩ ↦ (h i).2.1
  have hMod : IsModification π :=
    (isModification_iff_of_iSup_eq_top π U hU).mpr fun i ↦ (h i).2.2.1
  have hcov' : ⨆ i, π ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  have hRegZ' : IsRegular Z' :=
    (isRegular_iff_of_iSup_eq_top (fun i ↦ π ⁻¹ᵁ U i) hcov').mpr fun i ↦ (h i).2.2.2.1
  have : IsLocallyNoetherian Z' := hRegZ'.toIsLocallyNoetherian
  have hSing : IsClosed (I.subschemeι '' I.subscheme.regularLocusᶜ) := by
    rw [← isOpen_compl_iff]
    have hcov_set : (⋃ i, ((U i : Set Z))) = Set.univ := by
      simpa [Opens.coe_iSup] using congrArg (fun V : Z.Opens ↦ (V : Set Z)) hU
    rw [isOpen_iff_of_cover (fun i ↦ (U i).isOpen) hcov_set]
    intro i
    obtain ⟨hSingUi, -⟩ := (h i).2.2.2.2
    have hopen : IsOpen (((U i).ι ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ))ᶜ) := by
      rw [preimage_image_compl_regularLocus_of_isOpenImmersion]
      exact hSingUi.isOpen_compl
    have himg_eq : (I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ ∩ (U i : Set Z) =
        (U i).ι '' (((U i).ι ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ))ᶜ) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨hz, hzi⟩ ↦ ⟨⟨z, hzi⟩, hz, rfl⟩,
        by rintro ⟨⟨y, hyi⟩, hy, rfl⟩; exact ⟨hy, hyi⟩⟩
    rw [Set.inter_comm, himg_eq]
    exact (U i).isOpenEmbedding.isOpenMap _ hopen
  refine ⟨hRegZ, hRedI, hMod, hRegZ', hSing, ?_⟩
  let U_reg : Z.Opens := ⟨(I.subschemeι '' I.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
  let Y' : Z'.IdealSheafData := I.strictTransformOfOpen π U_reg
  let ZSing : Closeds Z' :=
    ⟨π ⁻¹' (I.subschemeι '' I.subscheme.regularLocusᶜ), hSing.preimage π.continuous⟩
  let E : Z'.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ZSing
  have hTrans : E.IsTransversalRegular Y' := by
    refine (Scheme.IdealSheafData.isTransversalRegular_iff_of_iSup_eq_top E Y'
      (fun i ↦ π ⁻¹ᵁ U i) hcov').mpr fun i ↦ ?_
    obtain ⟨hSingUi, _, _, hTrans_i⟩ := (h i).2.2.2.2
    let U_reg_i : (U i).toScheme.Opens :=
      ⟨((I.comap (U i).ι).subschemeι '' (I.comap (U i).ι).subscheme.regularLocusᶜ)ᶜ,
        hSingUi.isOpen_compl⟩
    have hUreg_eq : U_reg_i = (U i).ι ⁻¹ᵁ U_reg :=
      regularLocusOpen_comap_eq I (U i) hSing hSingUi
    have hY'_eq : Y'.comap (π ⁻¹ᵁ U i).ι =
        (I.comap (U i).ι).strictTransformOfOpen (π ∣_ U i) U_reg_i := by
      rw [hUreg_eq, Scheme.IdealSheafData.comap_strictTransformOfOpen]
    have hE_eq := (vanishingIdeal_preimage_sing_comap I π (U i) hSing hSingUi).symm
    rw [hE_eq, hY'_eq]
    exact hTrans_i
  refine ⟨hTrans.isRegular_subscheme, ?_, hTrans⟩
  have hUreg_cov : ⨆ i, U_reg.ι ⁻¹ᵁ (U i ⊓ U_reg) = ⊤ := by
    apply U_reg.ι.image_injective
    change U_reg.ι ''ᵁ (⨆ i, U_reg.ι ⁻¹ᵁ (U i ⊓ U_reg)) = U_reg.ι ''ᵁ ⊤
    rw [Scheme.Hom.image_iSup, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
    refine le_antisymm (iSup_le fun i ↦ ?_) fun x hx ↦ ?_
    · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_le_left
    · obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hU.symm ▸ trivial : x ∈ ⨆ i, U i)
      refine Opens.mem_iSup.mpr ⟨i, ?_⟩
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact ⟨hx, hxi, hx⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := isomorphisms Scheme)
    (fun i ↦ U_reg.ι ⁻¹ᵁ (U i ⊓ U_reg)) hUreg_cov).mpr fun i ↦ ?_
  obtain ⟨hSingUi, _, hIso_i, _⟩ := (h i).2.2.2.2
  let U_reg_i : (U i).toScheme.Opens :=
    ⟨((I.comap (U i).ι).subschemeι '' (I.comap (U i).ι).subscheme.regularLocusᶜ)ᶜ,
      hSingUi.isOpen_compl⟩
  have hUreg_eq : U_reg_i = (U i).ι ⁻¹ᵁ U_reg :=
    regularLocusOpen_comap_eq I (U i) hSing hSingUi
  change IsIso ((π ∣_ U i) ∣_ U_reg_i) at hIso_i
  rw [hUreg_eq] at hIso_i
  have himg1 : (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ U_reg) = U i ⊓ U_reg := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have hIsoInf : IsIso (π ∣_ (U i ⊓ U_reg)) :=
    himg1 ▸ ((isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict π (U i) ((U i).ι ⁻¹ᵁ U_reg))).mp hIso_i
  have himg2 : U_reg.ι ''ᵁ (U_reg.ι ⁻¹ᵁ (U i ⊓ U_reg)) = U i ⊓ U_reg := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
    exact inf_le_right
  refine ((isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict π U_reg (U_reg.ι ⁻¹ᵁ (U i ⊓ U_reg)))).mpr ?_
  change IsIso (π ∣_ (U_reg.ι ''ᵁ (U_reg.ι ⁻¹ᵁ (U i ⊓ U_reg))))
  rwa [himg2]

/-- **Open-cover locality of `IsEmbeddedResolution` on open subschemes**: `IsEmbeddedResolution I π`
holds over `Z` if and only if `IsEmbeddedResolution (I.comap (U i).ι) (π ∣_ U i)` holds over every
member of a covering family `⨆ i, U i = ⊤` of open subschemes of `Z`. -/
theorem isEmbeddedResolution_iff_of_iSup_eq_top (I : Z.IdealSheafData) (π : Z' ⟶ Z) {ι : Type*}
    (U : ι → Z.Opens) (hU : ⨆ i, U i = ⊤) :
    IsEmbeddedResolution I π ↔ ∀ i, IsEmbeddedResolution (I.comap (U i).ι) (π ∣_ U i) :=
  ⟨fun h i ↦ isEmbeddedResolution_restrictOpen h (U i),
    fun h ↦ isEmbeddedResolution_of_openCover U hU h⟩

private noncomputable def openSubschemeIsoOfIso {A A' : Scheme.{u}} (iA : A ≅ A')
    {V : A.Opens} {V' : A'.Opens} (hV : V = iA.hom ⁻¹ᵁ V') :
    V.toScheme ≅ V'.toScheme :=
  IsOpenImmersion.isoOfRangeEq (V.ι ≫ iA.hom) V'.ι (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι, hV]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨iA.inv y, by simpa [← Scheme.Hom.comp_apply] using hy,
        by simp [← Scheme.Hom.comp_apply]⟩)

private lemma openSubschemeIsoOfIso_hom_ι {A A' : Scheme.{u}} (iA : A ≅ A')
    {V : A.Opens} {V' : A'.Opens} (hV : V = iA.hom ⁻¹ᵁ V') :
    (openSubschemeIsoOfIso iA hV).hom ≫ V'.ι = V.ι ≫ iA.hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma isEmbeddedResolution_of_arrowIso {A A' B B' : Scheme.{u}} (J : B.IdealSheafData)
    (f : A ⟶ B) (f' : A' ⟶ B') (iA : A ≅ A') (iB : B ≅ B') (hcomm : iA.hom ≫ f' = f ≫ iB.hom)
    (hf' : IsEmbeddedResolution (J.comap iB.inv) f') : IsEmbeddedResolution J f := by
  rcases hf' with ⟨hRegB', hRedJ', hMod', hRegA', hSing', _, hIso', hTrans'⟩
  have : IsRegular B' := hRegB'
  have : IsRegular A' := hRegA'
  have hRegB : IsRegular B := .of_isOpenImmersion iB.hom
  have hRegA : IsRegular A := .of_isOpenImmersion iA.hom
  have hJ'_comap : (J.comap iB.inv).comap iB.hom = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  have hRedJ : IsReduced J.subscheme := by
    rw [J.isReduced_subscheme_iff_radical_eq]
    rw [(J.comap iB.inv).isReduced_subscheme_iff_radical_eq] at hRedJ'
    rw [← hJ'_comap, ← comap_radical_of_isOpenImmersion, hRedJ']
  have hf_eq : f = iA.hom ≫ f' ≫ iB.inv := by
    rw [← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hMod : IsModification f := by
    have : IsModification f' := hMod'
    rw [hf_eq]
    infer_instance
  have hSing_eq : iB.hom ⁻¹'
      ((J.comap iB.inv).subschemeι '' (J.comap iB.inv).subscheme.regularLocusᶜ) =
      J.subschemeι '' J.subscheme.regularLocusᶜ := by
    rw [preimage_image_compl_regularLocus_of_isOpenImmersion, hJ'_comap]
  have hSing : IsClosed (J.subschemeι '' J.subscheme.regularLocusᶜ) := by
    rw [← hSing_eq]; exact hSing'.preimage iB.hom.continuous
  refine ⟨hRegB, hRedJ, hMod, hRegA, hSing, ?_⟩
  let U_reg : B.Opens := ⟨(J.subschemeι '' J.subscheme.regularLocusᶜ)ᶜ, hSing.isOpen_compl⟩
  let U_reg' : B'.Opens :=
    ⟨((J.comap iB.inv).subschemeι '' (J.comap iB.inv).subscheme.regularLocusᶜ)ᶜ,
      hSing'.isOpen_compl⟩
  have hU_eq : U_reg = iB.hom ⁻¹ᵁ U_reg' := by
    ext x
    change x ∉ J.subschemeι '' J.subscheme.regularLocusᶜ ↔
      iB.hom x ∈ ((J.comap iB.inv).subschemeι '' (J.comap iB.inv).subscheme.regularLocusᶜ)ᶜ
    rw [← hSing_eq, Set.mem_compl_iff, Set.mem_preimage]
  have hf'_pre : f ⁻¹ᵁ U_reg = iA.hom ⁻¹ᵁ (f' ⁻¹ᵁ U_reg') := by
    rw [hU_eq, ← Scheme.Hom.comp_preimage, ← hcomm, Scheme.Hom.comp_preimage]
  let eOpen := openSubschemeIsoOfIso iA hf'_pre
  have heOpen_ι := openSubschemeIsoOfIso_hom_ι iA hf'_pre
  have : IsLocallyNoetherian A := hRegA.toIsLocallyNoetherian
  have : IsLocallyNoetherian A' := hRegA'.toIsLocallyNoetherian
  have hY'_eq : J.strictTransformOfOpen f U_reg =
      ((J.comap iB.inv).strictTransformOfOpen f' U_reg').comap iA.hom := by
    have hinv : (J.strictTransformOfOpen f U_reg).comap iA.inv =
        (J.comap iB.inv).strictTransformOfOpen f' U_reg' := by
      rw [Scheme.IdealSheafData.strictTransformOfOpen_eq_map,
        Scheme.IdealSheafData.strictTransformOfOpen_eq_map]
      have hmap_inv : ((J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map (f ⁻¹ᵁ U_reg).ι).comap iA.inv =
          (J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map ((f ⁻¹ᵁ U_reg).ι ≫ iA.hom) := by
        calc
          ((J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map (f ⁻¹ᵁ U_reg).ι).comap iA.inv
            = ((((J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map (f ⁻¹ᵁ U_reg).ι).map iA.hom).comap
                iA.hom).comap iA.inv := by
              rw [Scheme.IdealSheafData.comap_map_of_isClosedImmersion]
          _ = (((J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map (f ⁻¹ᵁ U_reg).ι).map iA.hom).comap
              (iA.inv ≫ iA.hom) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map ((f ⁻¹ᵁ U_reg).ι ≫ iA.hom) := by
              rw [Iso.inv_hom_id, Scheme.IdealSheafData.comap_id, ← Scheme.IdealSheafData.map_comp]
      rw [hmap_inv, ← heOpen_ι, Scheme.IdealSheafData.map_comp]
      congr 1
      have hmap_e : (J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map eOpen.hom =
          (J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).comap eOpen.inv := by
        calc
          (J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map eOpen.hom
            = (((J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).map eOpen.hom).comap eOpen.hom).comap
                eOpen.inv := by
              rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
                Scheme.IdealSheafData.comap_id]
          _ = (J.comap ((f ⁻¹ᵁ U_reg).ι ≫ f)).comap eOpen.inv := by
              rw [Scheme.IdealSheafData.comap_map_of_isClosedImmersion]
      rw [hmap_e, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      have hmor : eOpen.inv ≫ (f ⁻¹ᵁ U_reg).ι ≫ f = (f' ⁻¹ᵁ U_reg').ι ≫ f' ≫ iB.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, heOpen_ι, hf_eq, Category.assoc]
      rw [hmor, Category.assoc]
    calc
      J.strictTransformOfOpen f U_reg
        = ((J.strictTransformOfOpen f U_reg).comap iA.inv).comap iA.hom := by
          rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
      _ = ((J.comap iB.inv).strictTransformOfOpen f' U_reg').comap iA.hom := by
          rw [hinv]
  let ZSing : Closeds A :=
    ⟨f ⁻¹' (J.subschemeι '' J.subscheme.regularLocusᶜ), hSing.preimage f.continuous⟩
  let ZSing' : Closeds A' :=
    ⟨f' ⁻¹' ((J.comap iB.inv).subschemeι '' (J.comap iB.inv).subscheme.regularLocusᶜ),
      hSing'.preimage f'.continuous⟩
  have hZSing_eq : ZSing = ZSing'.preimage iA.hom.continuous := by
    ext x
    change f x ∈ J.subschemeι '' J.subscheme.regularLocusᶜ ↔
      f' (iA.hom x) ∈ (J.comap iB.inv).subschemeι '' (J.comap iB.inv).subscheme.regularLocusᶜ
    rw [← hSing_eq, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]
  have hE_eq : Scheme.IdealSheafData.vanishingIdeal ZSing =
      (Scheme.IdealSheafData.vanishingIdeal ZSing').comap iA.hom := by
    rw [hZSing_eq, comap_vanishingIdeal_of_isOpenImmersion]
  have hTrans : (Scheme.IdealSheafData.vanishingIdeal ZSing).IsTransversalRegular
      (J.strictTransformOfOpen f U_reg) := by
    rw [hE_eq, hY'_eq]
    exact hTrans'.comap iA.hom
  refine ⟨hTrans.isRegular_subscheme, ?_, hTrans⟩
  let eTarget := openSubschemeIsoOfIso iB hU_eq
  have heTarget_ι : eTarget.hom ≫ U_reg'.ι = U_reg.ι ≫ iB.hom :=
    openSubschemeIsoOfIso_hom_ι iB hU_eq
  have hres_eq : (f ∣_ U_reg) = eOpen.hom ≫ (f' ∣_ U_reg') ≫ eTarget.inv := by
    rw [← cancel_mono U_reg.ι, ← cancel_mono iB.hom]
    calc
      (f ∣_ U_reg ≫ U_reg.ι) ≫ iB.hom
        = ((f ⁻¹ᵁ U_reg).ι ≫ f) ≫ iB.hom := by rw [morphismRestrict_ι]
      _ = (f ⁻¹ᵁ U_reg).ι ≫ iA.hom ≫ f' := by rw [Category.assoc, hcomm]
      _ = eOpen.hom ≫ (f' ⁻¹ᵁ U_reg').ι ≫ f' := by
          rw [← Category.assoc, ← heOpen_ι, Category.assoc]
      _ = eOpen.hom ≫ (f' ∣_ U_reg') ≫ U_reg'.ι := by rw [morphismRestrict_ι]
      _ = eOpen.hom ≫ (f' ∣_ U_reg') ≫ eTarget.inv ≫ eTarget.hom ≫ U_reg'.ι := by
          rw [Iso.inv_hom_id_assoc]
      _ = ((eOpen.hom ≫ (f' ∣_ U_reg') ≫ eTarget.inv) ≫ U_reg.ι) ≫ iB.hom := by
          rw [heTarget_ι, Category.assoc, Category.assoc, Category.assoc]
  change IsIso (f ∣_ U_reg)
  rw [hres_eq]
  infer_instance

/-- **Open-cover locality of `IsEmbeddedResolution`**: `IsEmbeddedResolution I π` holds over `Z`
if and only if `IsEmbeddedResolution (I.comap (𝒰.f i)) (𝒰.pullbackHom π i)` holds for every member
of an open cover `𝒰 : Z.OpenCover`. -/
theorem isEmbeddedResolution_iff_openCover (I : Z.IdealSheafData) (π : Z' ⟶ Z)
    (𝒰 : Z.OpenCover) :
    IsEmbeddedResolution I π ↔ ∀ i, IsEmbeddedResolution (I.comap (𝒰.f i)) (𝒰.pullbackHom π i) := by
  rw [isEmbeddedResolution_iff_of_iSup_eq_top I π (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange]
  refine forall_congr' fun i ↦ ?_
  let e := morphismRestrictOpensRange π (𝒰.f i)
  let eL : (π ⁻¹ᵁ (𝒰.f i).opensRange).toScheme ≅ pullback π (𝒰.f i) := Arrow.leftFunc.mapIso e
  let eR : (𝒰.f i).opensRange.toScheme ≅ 𝒰.X i := Arrow.rightFunc.mapIso e
  have hw : eL.hom ≫ 𝒰.pullbackHom π i = (π ∣_ (𝒰.f i).opensRange) ≫ eR.hom := e.hom.w
  have hw_symm : eL.symm.hom ≫ (π ∣_ (𝒰.f i).opensRange) =
      𝒰.pullbackHom π i ≫ eR.symm.hom := e.inv.w
  have heR_inv_ι : eR.inv ≫ (𝒰.f i).opensRange.ι = 𝒰.f i := by
    dsimp only [eR, e, morphismRestrictOpensRange]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac (𝒰.f i) (𝒰.f i).opensRange.ι Subtype.range_coe.symm
  have heR_ι : eR.hom ≫ 𝒰.f i = (𝒰.f i).opensRange.ι :=
    calc
      eR.hom ≫ 𝒰.f i = eR.hom ≫ eR.inv ≫ (𝒰.f i).opensRange.ι := by rw [heR_inv_ι]
      _ = (𝒰.f i).opensRange.ι := Iso.hom_inv_id_assoc eR _
  constructor
  · intro h
    have hJ : (I.comap (𝒰.f i)).comap eR.symm.inv = I.comap (𝒰.f i).opensRange.ι := by
      change (I.comap (𝒰.f i)).comap eR.hom = _
      rw [← Scheme.IdealSheafData.comap_comp, heR_ι]
    exact isEmbeddedResolution_of_arrowIso (I.comap (𝒰.f i)) (𝒰.pullbackHom π i)
      (π ∣_ (𝒰.f i).opensRange) eL.symm eR.symm hw_symm (by rwa [hJ])
  · intro h
    have hJ : (I.comap (𝒰.f i).opensRange.ι).comap eR.inv = I.comap (𝒰.f i) := by
      rw [← Scheme.IdealSheafData.comap_comp, heR_inv_ι]
    exact isEmbeddedResolution_of_arrowIso (I.comap (𝒰.f i).opensRange.ι)
      (π ∣_ (𝒰.f i).opensRange) (𝒰.pullbackHom π i) eL eR hw (by rwa [hJ])

/-! ### Positive and Negative Witnesses on `𝔸²_ℚ` -/

/-- Positive witness on `𝔸²_ℚ`: the coordinate axis `(X₀)` is regular on `𝔸²_ℚ`, so `𝟙 𝔸²_ℚ` is
an embedded resolution of `(X₀)`. -/
theorem isEmbeddedResolution_id_axis_affinePlaneRat :
    IsEmbeddedResolution (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0))
      (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) := by
  let Z := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let I := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)
  have : IsRegular Z :=
    Scheme.IdealSheafData.isRegularNormalCrossings_coordCross_affinePlaneRat.isRegular
  have hIso : Nonempty (I.subscheme ≅ Spec (.of (Polynomial ℚ))) := by
    let φ : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ if i = 0 then 0 else Polynomial.X)
    let ψ : Polynomial ℚ →+* MvPolynomial (Fin 2) ℚ :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
    have hφψ : φ.comp ψ = RingHom.id _ := by
      ext <;> simp [φ, ψ]
    have hsurj : Function.Surjective φ := Function.RightInverse.surjective
      (fun p ↦ RingHom.congr_fun hφψ p)
    have hsub_mem (p : MvPolynomial (Fin 2) ℚ) :
        p - ψ (φ p) ∈ Ideal.span {MvPolynomial.X (0 : Fin 2)} := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [φ, ψ]
      | add f g hf hg =>
        rw [map_add, map_add, add_sub_add_comm]
        exact Ideal.add_mem _ hf hg
      | mul_X f i ih =>
        fin_cases i
        · simpa [φ] using Ideal.mul_mem_left _ f
            (Ideal.mem_span_singleton_self (MvPolynomial.X (0 : Fin 2)))
        · change f * MvPolynomial.X 1 - ψ (φ (f * MvPolynomial.X 1)) ∈ _
          have h1 : φ (f * MvPolynomial.X 1) = φ f * Polynomial.X := by simp [φ]
          have h2 : ψ (φ f * Polynomial.X) = ψ (φ f) * MvPolynomial.X 1 := by simp [ψ]
          rw [h1, h2, ← sub_mul]
          exact Ideal.mul_mem_right _ _ ih
    have hker : RingHom.ker φ = Ideal.span {MvPolynomial.X (0 : Fin 2)} := by
      refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
      · simpa [RingHom.mem_ker.mp hp] using hsub_mem p
      · rintro _ ⟨rfl⟩
        simp [RingHom.mem_ker, φ]
    let f : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
      Spec.map (CommRingCat.ofHom φ)
    have : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hsurj
    have hfker : f.ker = I := by
      dsimp only [I]
      rw [Scheme.ker_of_isAffine, affinePlanePrincipalIdealSheafRat_def]
      congr 1
      have happ : f.appTop = (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).hom ≫
          CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv := by
        rw [← cancel_mono (Scheme.ΓSpecIso (.of (Polynomial ℚ))).hom, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
      rw [happ, CommRingCat.hom_comp, CommRingCat.hom_comp]
      let gHom := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).hom.hom
      let gInv := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom
      have hbij_inv : Function.Bijective gInv := ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv
      have hinv_hom (x : Γ(Spec (.of (MvPolynomial (Fin 2) ℚ)), ⊤)) : gInv (gHom x) = x := by
        change ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).hom ≫
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv).hom x = x
        rw [Iso.hom_inv_id, CommRingCat.hom_id, RingHom.id_apply]
      ext x
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply,
        map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv).1,
        CommRingCat.hom_ofHom, ← RingHom.mem_ker, hker]
      change gHom x ∈ Ideal.span {MvPolynomial.X (0 : Fin 2)} ↔
        x ∈ Ideal.map gInv (Ideal.span {MvPolynomial.X (0 : Fin 2)})
      constructor
      · intro hx
        simpa [hinv_hom x] using Ideal.mem_map_of_mem gInv hx
      · intro hx
        have hmem_comap : gHom x ∈ Ideal.comap gInv
            (Ideal.map gInv (Ideal.span {MvPolynomial.X (0 : Fin 2)})) := by
          rw [Ideal.mem_comap, hinv_hom x]
          exact hx
        rwa [Ideal.comap_map_of_bijective gInv hbij_inv] at hmem_comap
    have hkeq : I.subschemeι.ker = f.ker := I.ker_subschemeι.trans hfker.symm
    let liftMap := IsClosedImmersion.lift I.subschemeι f hkeq.le
    have : IsIso liftMap := IsClosedImmersion.isIso_lift I.subschemeι f hkeq
    exact ⟨(asIso liftMap).symm⟩
  obtain ⟨eSub⟩ := hIso
  have : IsRegular (Spec (.of (Polynomial ℚ))) := inferInstance
  have : IsRegular I.subscheme := .of_isOpenImmersion eSub.hom
  exact isEmbeddedResolution_id_of_isRegular I

/-- Negative witness on `𝔸²_ℚ`: the doubled axis `(X₀²)` admits NO embedded resolution `π` because
its closed subscheme is non-reduced. -/
theorem not_isEmbeddedResolution_doubledAxis_affinePlaneRat {Z' : Scheme.{0}}
    (π : Z' ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ))) :
    ¬ IsEmbeddedResolution (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2)) π :=
  fun h ↦ not_isReduced_subscheme_doubledAxis_affinePlaneRat h.2.1

/-- `[Nontrivial]` positive and negative witness bundle for `IsEmbeddedResolution`. -/
theorem exists_nontrivial_isEmbeddedResolution :
    ∃ (Z Z' : Scheme.{0}) (I J : Z.IdealSheafData) (π : Z' ⟶ Z),
      Nontrivial Z ∧ I ≠ ⊤ ∧ IsEmbeddedResolution I π ∧ ¬ IsEmbeddedResolution J π := by
  refine ⟨Spec (.of (MvPolynomial (Fin 2) ℚ)), Spec (.of (MvPolynomial (Fin 2) ℚ)),
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0),
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2), 𝟙 _, ?_, ?_,
    isEmbeddedResolution_id_axis_affinePlaneRat,
    not_isEmbeddedResolution_doubledAxis_affinePlaneRat _⟩
  · exact ⟨(⊥ : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ))),
      ⟨Ideal.span {MvPolynomial.X (0 : Fin 2)},
        (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.prime_X⟩,
      fun h ↦ MvPolynomial.X_ne_zero (0 : Fin 2) <| Ideal.mem_bot.mp <| by
        have heq : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) = Ideal.span {MvPolynomial.X 0} :=
          congrArg PrimeSpectrum.asIdeal h
        rw [heq]; exact Ideal.mem_span_singleton_self _⟩
  · intro htop
    have h1 := congrArg (fun K : (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData ↦
      K.ideal ⟨⊤, isAffineOpen_top _⟩) htop
    rw [ideal_top_affinePlanePrincipalIdealSheafRat, Scheme.IdealSheafData.ideal_top,
      Pi.top_apply] at h1
    let φ := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom
    have hbij : Function.Bijective φ := ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv
    have hmem_comap : (1 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.comap φ (Ideal.map φ (Ideal.span {MvPolynomial.X (0 : Fin 2)})) := by
      rw [Ideal.mem_comap, h1]
      trivial
    rw [Ideal.comap_map_of_bijective φ hbij] at hmem_comap
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem_comap
    have hc := congrArg MvPolynomial.constantCoeff hq
    simp at hc

end EmbeddedResolution

end AlgebraicGeometry
