/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPointsSubfunctor
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Gluing Representability of `Hilb^n`, Prime Avoidance, and Quasi-Projective Schemes

Gluing representability of `Hilb^n_{X/S}` across open covers capturing every finite subset,
homogeneous prime avoidance on `ℙ^N_R`, and representability of `Hilb^n_{X / Spec R}` for
projective and quasi-projective schemes.

## Main declarations

- Gluing: `isFiniteFlatLengthN_of_openCover`, `hilbPointsRepGlue`, `hilbGlueι`,
  `isOpenImmersion_hilbGlueι`, `hilbGlueι_toBase`.
- Prime avoidance: `exists_homogeneous_avoiding_finset_subset_open`,
  `exists_affineOpen_containing_finset_of_isQuasiProjective`.
- Projective & quasi-projective: `hilbPointsRepProj`, `hilbPointsRepQuasiProj`,
  `exists_immersion_into_hilbProj`, `openImmersion_hilbScheme_of_specOpen`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Gluing `HilbPointsRep` across an open cover with the finite-subset property -/

section GlueRep

private lemma subschemeι_eq_of_eq {Z : Scheme.{u}} {I₁ I₂ : Z.IdealSheafData} (h : I₁ = I₂)
    (w : I₁.subscheme) :
    I₁.subschemeι w =
      I₂.subschemeι (eqToHom (congrArg Scheme.IdealSheafData.subscheme h) w) := by
  subst h; rfl

/-- `IsFiniteFlatLengthN` can be checked on any open cover of the base scheme `T.left`. -/
theorem isFiniteFlatLengthN_of_openCover {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    {T : Over S} (𝒰 : T.left.OpenCover) (I : (pullback T.hom f).IdealSheafData)
    (h : ∀ i : 𝒰.I₀, IsFiniteFlatLengthN f n
      (I.comap ((Over.pullback f).map
        (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T)).left)) :
    IsFiniteFlatLengthN f n I := by
  let p : I.subscheme ⟶ T.left := I.subschemeι ≫ pullback.fst T.hom f
  let u (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T := Over.homMk (𝒰.f i) rfl
  let Ii (i : 𝒰.I₀) := I.comap ((Over.pullback f).map (u i)).left
  let pi (i : 𝒰.I₀) : (Ii i).subscheme ⟶ 𝒰.X i :=
    (Ii i).subschemeι ≫ pullback.fst (𝒰.f i ≫ T.hom) f
  have hpb (i : 𝒰.I₀) : IsPullback
      (subschemeMap (Ii i) I ((Over.pullback f).map (u i)).left (I.le_map_comap _))
      (pi i) p (𝒰.f i) :=
    I.isPullback_subschemeMap_comap (pullback.fst T.hom f) (isPullback_overPullback_hilb f (u i))
  have harrow (i : 𝒰.I₀) : Arrow.mk (pi i) ≅ Arrow.mk (𝒰.pullbackHom p i) :=
    Arrow.isoMk (hpb i).isoPullback (Iso.refl (𝒰.X i)) (by
      change (hpb i).isoPullback.hom ≫ pullback.snd p (𝒰.f i) = pi i ≫ 𝟙 (𝒰.X i)
      rw [(hpb i).isoPullback_hom_snd, Category.comp_id])
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have : IsZariskiLocalAtTarget @IsFinite.{u} := by
    have heq : @IsFinite.{u} =
        (@IsProper.{u} ⊓ @IsAffineHom.{u} : MorphismProperty Scheme.{u}) := by
      ext A B g; exact IsFinite.iff_isProper_and_isAffineHom
    rw [heq]
    exact MorphismProperty.IsLocalAtTarget.inf (K := Scheme.zariskiPrecoverage)
      @IsProper.{u} @IsAffineHom.{u}
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
    (Q := @RingHom.FinitePresentation)
  have hfin : IsFinite p :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite.{u}) 𝒰).mpr fun i ↦
      ((MorphismProperty.arrow_mk_iso_iff _ (harrow i)).mp (h i).1)
  have hflat : Flat p :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat.{u}) 𝒰).mpr fun i ↦
      ((MorphismProperty.arrow_mk_iso_iff _ (harrow i)).mp (h i).2.1)
  have hlfp : LocallyOfFinitePresentation p :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation.{u}) 𝒰).mpr
      fun i ↦ ((MorphismProperty.arrow_mk_iso_iff _ (harrow i)).mp (h i).2.2.1)
  refine ⟨hfin, hflat, hlfp, fun t ↦ ?_⟩
  obtain ⟨i, t', ht'⟩ := 𝒰.exists_eq t
  rw [← ht', ← Scheme.Hom.finrank_of_isPullback _ _ _ _ (hpb i) t']
  exact (h i).2.2.2 t'

section GlueSetup

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] (n : ℕ)
variable {ι : Type u} {U : ι → Scheme.{u}} (j : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (j i)]
variable (R : ∀ i, HilbPointsRep (j i ≫ f) n)

omit [IsSeparated f] in
private lemma isPullback_overPullback_pullbackMap {Y : Scheme.{u}} (g : Y ⟶ X)
    {T' T : Over S} (φ : T' ⟶ T) :
    IsPullback (pullbackMap f g T') ((Over.pullback (g ≫ f)).map φ).left
      ((Over.pullback f).map φ).left (pullbackMap f g T) := by
  have hL := isPullback_pullbackMap f g T'
  have hR := isPullback_pullbackMap f g T
  refine IsPullback.of_bot ?_ (overPullback_map_left_pullbackMap f g φ).symm hR
  have h1 : ((Over.pullback (g ≫ f)).map φ).left ≫ pullback.snd T.hom (g ≫ f) =
      pullback.snd T'.hom (g ≫ f) := pullback.lift_snd _ _ _
  have h2 : ((Over.pullback f).map φ).left ≫ pullback.snd T.hom f = pullback.snd T'.hom f :=
    pullback.lift_snd _ _ _
  simpa only [h1, h2] using hL

/-- Push the length-`n` family classified by `ψ : T ⟶ Over.mk (R i).toBase` forward from
`T ×_S U_i` to `T ×_S X`. -/
private noncomputable def pushIdeal (i : ι) {T : Over S} (ψ : T ⟶ Over.mk (R i).toBase) :
    (pullback T.hom f).IdealSheafData :=
  (((R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left).subschemeι ≫
    pullbackMap f (j i) T).ker

private lemma isClosedImmersion_pushSubschemeι (i : ι) {T : Over S}
    (ψ : T ⟶ Over.mk (R i).toBase) :
    IsClosedImmersion
      (((R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left).subschemeι ≫
        pullbackMap f (j i) T) :=
  isClosedImmersion_subschemeι_comp_pullbackMap (j i) _ ((R i).univ_valid.comap ψ)

private lemma pushIdeal_valid (i : ι) {T : Over S} (ψ : T ⟶ Over.mk (R i).toBase) :
    IsFiniteFlatLengthN f n (pushIdeal f n j R i ψ) := by
  have : IsClosedImmersion
      (((R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left).subschemeι ≫
        pullbackMap f (j i) T) := isClosedImmersion_pushSubschemeι f n j R i ψ
  rw [pushIdeal, isFiniteFlatLengthN_ker_iff]
  have hfst :
      (((R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left).subschemeι ≫
          pullbackMap f (j i) T) ≫ pullback.fst T.hom f =
        ((R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left).subschemeι ≫
          pullback.fst T.hom (j i ≫ f) := by
    rw [Category.assoc, pullbackMap_fst]
  rw [hfst]
  exact (R i).univ_valid.comap ψ

private lemma pushIdeal_comap_pullbackMap (i : ι) {T : Over S} (ψ : T ⟶ Over.mk (R i).toBase) :
    (pushIdeal f n j R i ψ).comap (pullbackMap f (j i) T) =
      (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left := by
  let J := (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left
  have : IsClosedImmersion (J.subschemeι ≫ pullbackMap f (j i) T) :=
    isClosedImmersion_pushSubschemeι f n j R i ψ
  have hsq : IsPullback J.subschemeι (𝟙 J.subscheme) (pullbackMap f (j i) T)
      (J.subschemeι ≫ pullbackMap f (j i) T) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  rw [pushIdeal, ← ker_eq_comap_of_isPullback (J.subschemeι ≫ pullbackMap f (j i) T) hsq,
    ker_subschemeι]

private lemma pushIdeal_injective (i : ι) {T : Over S} {ψ₁ ψ₂ : T ⟶ Over.mk (R i).toBase}
    (h : pushIdeal f n j R i ψ₁ = pushIdeal f n j R i ψ₂) : ψ₁ = ψ₂ := by
  have h1 := congrArg (Scheme.IdealSheafData.comap · (pullbackMap f (j i) T)) h
  rw [pushIdeal_comap_pullbackMap, pushIdeal_comap_pullbackMap] at h1
  exact (R i).hom_ext h1

private lemma pushIdeal_pullback (i : ι) {T' T : Over S} (φ : T' ⟶ T)
    (ψ : T ⟶ Over.mk (R i).toBase) :
    (pushIdeal f n j R i ψ).comap ((Over.pullback f).map φ).left =
      pushIdeal f n j R i (φ ≫ ψ) := by
  let gU := ((Over.pullback (j i ≫ f)).map φ).left
  let gX := ((Over.pullback f).map φ).left
  let J := (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left
  let J' := (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map (φ ≫ ψ)).left
  have hJ' : J' = J.comap gU := by
    change (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map (φ ≫ ψ)).left =
      ((R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left).comap gU
    rw [CategoryTheory.Functor.map_comp]
    exact comap_comp _ _ _
  have : IsClosedImmersion (J.subschemeι ≫ pullbackMap f (j i) T) :=
    isClosedImmersion_pushSubschemeι f n j R i ψ
  have h0 : IsPullback (J.comapIso gU).hom (J.comap gU).subschemeι
      (pullback.fst gU J.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h1 : IsPullback (J.comap gU).subschemeι
      ((J.comapIso gU).hom ≫ pullback.snd gU J.subschemeι) gU J.subschemeι := by
    have h := h0.flip.paste_vert (IsPullback.of_hasPullback gU J.subschemeι)
    simpa only [Category.id_comp] using h
  have h2 : IsPullback (pullbackMap f (j i) T') gU gX (pullbackMap f (j i) T) :=
    isPullback_overPullback_pullbackMap f (j i) φ
  have h3 := h1.paste_horiz h2
  have hker := ker_eq_comap_of_isPullback (J.subschemeι ≫ pullbackMap f (j i) T) h3
  change (J.subschemeι ≫ pullbackMap f (j i) T).ker.comap gX =
    (J'.subschemeι ≫ pullbackMap f (j i) T').ker
  rw [hJ']
  exact hker.symm

private lemma pushIdeal_support (i : ι) {T : Over S} (ψ : T ⟶ Over.mk (R i).toBase)
    (w : (pushIdeal f n j R i ψ).subscheme) :
    pullback.snd T.hom f ((pushIdeal f n j R i ψ).subschemeι w) ∈ Set.range (j i) := by
  let J := (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left
  let kT := J.subschemeι ≫ pullbackMap f (j i) T
  have : IsClosedImmersion kT := isClosedImmersion_pushSubschemeι f n j R i ψ
  let I := kT.ker
  let e : J.subscheme ≅ I.subscheme := asIso kT.toImage
  have he : e.hom ≫ I.subschemeι = kT := kT.toImage_imageι
  let w' : I.subscheme := w
  change pullback.snd T.hom f (I.subschemeι w') ∈ Set.range (j i)
  have hw : I.subschemeι w' = kT (e.inv w') := by
    calc I.subschemeι w'
        = ((e.inv ≫ e.hom) ≫ I.subschemeι) w' := by rw [e.inv_hom_id, Category.id_comp]
      _ = (e.inv ≫ e.hom ≫ I.subschemeι) w' := by rw [Category.assoc]
      _ = (e.hom ≫ I.subschemeι) (e.inv w') := Scheme.Hom.comp_apply _ _ _
      _ = kT (e.inv w') := by rw [he]
  rw [hw, ← Scheme.Hom.comp_apply]
  change (J.subschemeι ≫ pullbackMap f (j i) T ≫ pullback.snd T.hom f) (e.inv w') ∈
    Set.range (j i)
  rw [pullbackMap_snd, ← Category.assoc, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

/-- Representing scheme for the overlap `U_i ∩ U_k` inside `Hilb^n_{U_i}`. -/
private noncomputable abbrev repV (i k : ι) :
    HilbPointsRep (pullback.fst (j i) (j k) ≫ (j i ≫ f)) n :=
  hilbPointsRepOpen (R i) (pullback.fst (j i) (j k))

private noncomputable abbrev fOver (i k : ι) :
    Over.mk (repV f n j R i k).toBase ⟶ Over.mk (R i).toBase :=
  openSubfunctorOver (R i) (pullback.fst (j i) (j k))

private noncomputable def pullbackSymmIso (i k : ι) (T : Over S) :
    pullback T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f) ≅
      pullback T.hom (pullback.fst (j k) (j i) ≫ j k ≫ f) where
  hom := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (pullbackSymmetry (j i) (j k)).hom)
    (by
      simp only [Category.assoc, pullbackSymmetry_hom_comp_fst_assoc]
      rw [← pullback.condition_assoc, pullback.condition])
  inv := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (pullbackSymmetry (j i) (j k)).inv)
    (by
      simp only [Category.assoc, pullbackSymmetry_inv_comp_fst_assoc]
      rw [← pullback.condition_assoc, pullback.condition])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_ <;> simp [Category.assoc]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_ <;> simp [Category.assoc]

omit [IsSeparated f] [∀ i, IsOpenImmersion (j i)] in
private lemma pullbackSymmIso_inv_fst (i k : ι) (T : Over S) :
    (pullbackSymmIso f j i k T).inv ≫
        pullback.fst T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f) =
      pullback.fst T.hom (pullback.fst (j k) (j i) ≫ j k ≫ f) :=
  pullback.lift_fst _ _ _

omit [IsSeparated f] [∀ i, IsOpenImmersion (j i)] in
private lemma pullbackSymmIso_inv_snd (i k : ι) (T : Over S) :
    (pullbackSymmIso f j i k T).inv ≫
        pullback.snd T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f) =
      pullback.snd T.hom (pullback.fst (j k) (j i) ≫ j k ≫ f) ≫
        (pullbackSymmetry (j i) (j k)).inv :=
  pullback.lift_snd _ _ _

omit [IsSeparated f] [∀ i, IsOpenImmersion (j i)] in
private lemma pullbackSymmIso_inv_pullbackMap (i k : ι) (T : Over S) :
    (pullbackSymmIso f j i k T).inv ≫
        pullbackMap (j i ≫ f) (pullback.fst (j i) (j k)) T ≫ pullbackMap f (j i) T =
      pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫ pullbackMap f (j k) T := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullbackMap_fst, pullbackSymmIso_inv_fst]
  · have hcond : pullback.snd (j k) (j i) ≫ j i = pullback.fst (j k) (j i) ≫ j k :=
      pullback.condition.symm
    calc ((pullbackSymmIso f j i k T).inv ≫
            pullbackMap (j i ≫ f) (pullback.fst (j i) (j k)) T ≫ pullbackMap f (j i) T) ≫
            pullback.snd T.hom f
        = (pullbackSymmIso f j i k T).inv ≫
            (pullbackMap (j i ≫ f) (pullback.fst (j i) (j k)) T ≫
              (pullbackMap f (j i) T ≫ pullback.snd T.hom f)) := by
            simp only [Category.assoc]
      _ = (pullbackSymmIso f j i k T).inv ≫
            ((pullbackMap (j i ≫ f) (pullback.fst (j i) (j k)) T ≫
              pullback.snd T.hom (j i ≫ f)) ≫ j i) :=
            congrArg ((pullbackSymmIso f j i k T).inv ≫ ·)
              ((congrArg (_ ≫ ·) (pullbackMap_snd f (j i) T)).trans (Category.assoc _ _ _).symm)
      _ = ((pullbackSymmIso f j i k T).inv ≫
            pullback.snd T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f)) ≫
            pullback.fst (j i) (j k) ≫ j i := by
            rw [pullbackMap_snd]
            exact ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ j i) (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)
      _ = pullback.snd T.hom (pullback.fst (j k) (j i) ≫ j k ≫ f) ≫
            ((pullbackSymmetry (j i) (j k)).inv ≫ pullback.fst (j i) (j k)) ≫ j i := by
            rw [pullbackSymmIso_inv_snd]
            exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
      _ = pullback.snd T.hom (pullback.fst (j k) (j i) ≫ j k ≫ f) ≫
            pullback.fst (j k) (j i) ≫ j k := by
            rw [pullbackSymmetry_inv_comp_fst, hcond]
      _ = (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫
            pullback.snd T.hom (j k ≫ f)) ≫ j k := by
            rw [pullbackMap_snd]; exact (Category.assoc _ _ _).symm
      _ = (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫ pullbackMap f (j k) T) ≫
            pullback.snd T.hom f := by
            rw [Category.assoc, Category.assoc, pullbackMap_snd]

omit [IsSeparated f] [∀ i, IsOpenImmersion (j i)] in
private lemma valid_comap_pullbackSymmIso_inv (i k : ι) {T : Over S}
    (J : (pullback T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f)).IdealSheafData)
    (hJ : IsFiniteFlatLengthN (pullback.fst (j i) (j k) ≫ j i ≫ f) n J) :
    IsFiniteFlatLengthN (pullback.fst (j k) (j i) ≫ j k ≫ f) n
      (J.comap (pullbackSymmIso f j i k T).inv) := by
  let e := pullbackSymmIso f j i k T
  have h0 : IsPullback (J.comapIso e.inv).hom (J.comap e.inv).subschemeι
      (pullback.fst e.inv J.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h1 : IsPullback ((J.comapIso e.inv).hom ≫ pullback.snd e.inv J.subschemeι)
      (J.comap e.inv).subschemeι J.subschemeι e.inv := by
    simpa only [Category.id_comp] using
      h0.paste_horiz (IsPullback.of_hasPullback e.inv J.subschemeι).flip
  have h2 : IsPullback e.inv (pullback.fst T.hom (pullback.fst (j k) (j i) ≫ j k ≫ f))
      (pullback.fst T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f)) (𝟙 T.left) :=
    IsPullback.of_horiz_isIso ⟨by simp [e, pullbackSymmIso_inv_fst]⟩
  have hpb := h1.paste_vert h2
  have : IsFinite (J.subschemeι ≫ pullback.fst T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f)) :=
    hJ.1
  have : Flat (J.subschemeι ≫ pullback.fst T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f)) :=
    hJ.2.1
  have : LocallyOfFinitePresentation
      (J.subschemeι ≫ pullback.fst T.hom (pullback.fst (j i) (j k) ≫ j i ≫ f)) := hJ.2.2.1
  refine ⟨MorphismProperty.of_isPullback hpb inferInstance,
    MorphismProperty.of_isPullback hpb inferInstance,
    MorphismProperty.of_isPullback hpb inferInstance, fun t ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t]
  exact hJ.2.2.2 t

/-- The canonical transition isomorphism `V_{ik} ⟶ V_{ki}` over `S`. -/
private noncomputable def tOver (i k : ι) :
    Over.mk (repV f n j R i k).toBase ⟶ Over.mk (repV f n j R k i).toBase :=
  (repV f n j R k i).classify
    ((repV f n j R i k).univIdeal.comap
      (pullbackSymmIso f j i k (Over.mk (repV f n j R i k).toBase)).inv)
    (valid_comap_pullbackSymmIso_inv f n j i k _ (repV f n j R i k).univ_valid)

private lemma comap_tOver_univIdeal (i k : ι) :
    (repV f n j R k i).univIdeal.comap
        ((Over.pullback (pullback.fst (j k) (j i) ≫ j k ≫ f)).map (tOver f n j R i k)).left =
      (repV f n j R i k).univIdeal.comap
        (pullbackSymmIso f j i k (Over.mk (repV f n j R i k).toBase)).inv :=
  (repV f n j R k i).comap_classify _ _

omit [IsSeparated f] [∀ i, IsOpenImmersion (j i)] in
private lemma ker_subschemeι_comp_pullbackMap_eq {U' : Scheme.{u}} {T : Over S}
    (ju : U' ⟶ X) {M : (pullback T.hom (ju ≫ f)).IdealSheafData} {Z : Scheme.{u}}
    (q : Z ⟶ pullback T.hom (ju ≫ f)) [IsClosedImmersion q] (hq : q.ker = M) :
    (M.subschemeι ≫ pullbackMap f ju T).ker = (q ≫ pullbackMap f ju T).ker := by
  have hq' : M.subschemeι.ker = q.ker := (ker_subschemeι M).trans hq.symm
  have : IsIso (IsClosedImmersion.lift M.subschemeι q hq'.le) :=
    IsClosedImmersion.isIso_lift _ _ hq'
  let iso : Z ≅ M.subscheme := asIso (IsClosedImmersion.lift M.subschemeι q hq'.le)
  have hiso : iso.hom ≫ M.subschemeι = q := IsClosedImmersion.lift_fac _ _ hq'.le
  calc (M.subschemeι ≫ pullbackMap f ju T).ker
      = (iso.hom ≫ (M.subschemeι ≫ pullbackMap f ju T)).ker :=
        (Scheme.Hom.ker_comp_of_isIso iso.hom _).symm
    _ = (q ≫ pullbackMap f ju T).ker := by rw [← Category.assoc, hiso]

private lemma comap_tOver_J_R (i k : ι) :
    ((R k).univIdeal.comap
      ((Over.pullback (j k ≫ f)).map (tOver f n j R i k ≫ fOver f n j R k i)).left).comap
        (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) (Over.mk (repV f n j R i k).toBase)) =
      (repV f n j R i k).univIdeal.comap
        (pullbackSymmIso f j i k (Over.mk (repV f n j R i k).toBase)).inv := by
  let T : Over S := Over.mk (repV f n j R i k).toBase
  have hcomp :
      pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫
        ((Over.pullback (j k ≫ f)).map (tOver f n j R i k ≫ fOver f n j R k i)).left =
      ((Over.pullback (pullback.fst (j k) (j i) ≫ j k ≫ f)).map (tOver f n j R i k)).left ≫
        pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) (Over.mk (repV f n j R k i).toBase) ≫
          ((Over.pullback (j k ≫ f)).map (fOver f n j R k i)).left := by
    have hm : ((Over.pullback (j k ≫ f)).map (tOver f n j R i k ≫ fOver f n j R k i)).left =
        ((Over.pullback (j k ≫ f)).map (tOver f n j R i k)).left ≫
          ((Over.pullback (j k ≫ f)).map (fOver f n j R k i)).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    calc pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫
          ((Over.pullback (j k ≫ f)).map (tOver f n j R i k ≫ fOver f n j R k i)).left
        = (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫
            ((Over.pullback (j k ≫ f)).map (tOver f n j R i k)).left) ≫
            ((Over.pullback (j k ≫ f)).map (fOver f n j R k i)).left := by
            rw [hm]; exact (Category.assoc _ _ _).symm
      _ = (((Over.pullback (pullback.fst (j k) (j i) ≫ j k ≫ f)).map
            (tOver f n j R i k)).left ≫
            pullbackMap (j k ≫ f) (pullback.fst (j k) (j i))
              (Over.mk (repV f n j R k i).toBase)) ≫
            ((Over.pullback (j k ≫ f)).map (fOver f n j R k i)).left := by
            rw [← overPullback_map_left_pullbackMap (j k ≫ f) (pullback.fst (j k) (j i))
              (tOver f n j R i k)]
      _ = _ := Category.assoc _ _ _
  calc ((R k).univIdeal.comap
        ((Over.pullback (j k ≫ f)).map (tOver f n j R i k ≫ fOver f n j R k i)).left).comap
          (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T)
      = (R k).univIdeal.comap
          (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫
            ((Over.pullback (j k ≫ f)).map (tOver f n j R i k ≫ fOver f n j R k i)).left) :=
          (comap_comp _ _ _).symm
    _ = (R k).univIdeal.comap
          (((Over.pullback (pullback.fst (j k) (j i) ≫ j k ≫ f)).map
            (tOver f n j R i k)).left ≫
            pullbackMap (j k ≫ f) (pullback.fst (j k) (j i))
              (Over.mk (repV f n j R k i).toBase) ≫
              ((Over.pullback (j k ≫ f)).map (fOver f n j R k i)).left) := by
          rw [hcomp]
    _ = (((R k).univIdeal.comap ((Over.pullback (j k ≫ f)).map (fOver f n j R k i)).left).comap
          (pullbackMap (j k ≫ f) (pullback.fst (j k) (j i))
            (Over.mk (repV f n j R k i).toBase))).comap
          ((Over.pullback (pullback.fst (j k) (j i) ≫ j k ≫ f)).map
            (tOver f n j R i k)).left := by
          rw [comap_comp, comap_comp]
    _ = (repV f n j R k i).univIdeal.comap
          ((Over.pullback (pullback.fst (j k) (j i) ≫ j k ≫ f)).map
            (tOver f n j R i k)).left := by
          rw [comap_openSubfunctorOver_univIdeal]
    _ = (repV f n j R i k).univIdeal.comap (pullbackSymmIso f j i k T).inv :=
          comap_tOver_univIdeal f n j R i k

private lemma ker_comap_iso_comp_eq {Y₁ Y₂ Z : Scheme.{u}} (e : Y₁ ≅ Y₂)
    (I : Y₂.IdealSheafData) (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z) (hg : e.hom ≫ g₂ = g₁) :
    ((I.comap e.hom).subschemeι ≫ g₁).ker = (I.subschemeι ≫ g₂).ker := by
  have hpb : IsPullback (I.comap e.hom).subschemeι
      ((I.comapIso e.hom).hom ≫ pullback.snd e.hom I.subschemeι) e.hom I.subschemeι := by
    have h0 : IsPullback (I.comapIso e.hom).hom (I.comap e.hom).subschemeι
        (pullback.fst e.hom I.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    simpa only [Category.id_comp] using h0.flip.paste_vert (IsPullback.of_hasPullback e.hom _)
  have : IsIso ((I.comapIso e.hom).hom ≫ pullback.snd e.hom I.subschemeι) :=
    MorphismProperty.of_isPullback hpb inferInstance
  let α := (I.comapIso e.hom).hom ≫ pullback.snd e.hom I.subschemeι
  calc ((I.comap e.hom).subschemeι ≫ g₁).ker
      = ((I.comap e.hom).subschemeι ≫ e.hom ≫ g₂).ker := by rw [← hg]
    _ = (α ≫ I.subschemeι ≫ g₂).ker := by rw [← Category.assoc, hpb.w, Category.assoc]
    _ = (I.subschemeι ≫ g₂).ker := Scheme.Hom.ker_comp_of_isIso α _

omit [∀ i, IsOpenImmersion (j i)] in
private lemma ker_push_eq_of_comap {U₁ U₂ : Scheme.{u}} {T : Over S}
    (ju : U₁ ⟶ X) [IsOpenImmersion ju] (jv : U₂ ⟶ U₁) [IsOpenImmersion jv]
    (M : (pullback T.hom (ju ≫ f)).IdealSheafData) (hM : IsFiniteFlatLengthN (ju ≫ f) n M)
    (hsupp : ∀ z : M.subscheme, pullback.snd T.hom (ju ≫ f) (M.subschemeι z) ∈ Set.range jv)
    (K : (pullback T.hom (jv ≫ ju ≫ f)).IdealSheafData)
    (hK : M.comap (pullbackMap (ju ≫ f) jv T) = K) :
    (M.subschemeι ≫ pullbackMap f ju T).ker =
      (K.subschemeι ≫ pullbackMap (ju ≫ f) jv T ≫ pullbackMap f ju T).ker := by
  subst hK
  have hres := hilbOpen_restrict jv M hM hsupp
  have : IsClosedImmersion ((M.comap (pullbackMap (ju ≫ f) jv T)).subschemeι ≫
      pullbackMap (ju ≫ f) jv T) :=
    isClosedImmersion_subschemeι_comp_pullbackMap jv _ hres.1
  exact (ker_subschemeι_comp_pullbackMap_eq f ju _ hres.2).trans
    (congrArg Scheme.Hom.ker (Category.assoc _ _ _))

/-- Key transition identity: `tOver i k` intertwines the pushed-forward length-`n` families on
`T ×_S X`. -/
private lemma pushIdeal_tOver (i k : ι) :
    pushIdeal f n j R k (tOver f n j R i k ≫ fOver f n j R k i) =
      pushIdeal f n j R i (fOver f n j R i k) := by
  let T : Over S := Over.mk (repV f n j R i k).toBase
  have hL : pushIdeal f n j R i (fOver f n j R i k) =
      ((repV f n j R i k).univIdeal.subschemeι ≫
        pullbackMap (j i ≫ f) (pullback.fst (j i) (j k)) T ≫ pullbackMap f (j i) T).ker := by
    rw [pushIdeal]
    exact ker_push_eq_of_comap f n (j i) (pullback.fst (j i) (j k)) _
      ((R i).univ_valid.comap (fOver f n j R i k))
      ((exists_comp_openSubfunctorOver_iff (R i) (pullback.fst (j i) (j k))
        (fOver f n j R i k)).mp ⟨𝟙 _, Category.id_comp _⟩)
      _ (comap_openSubfunctorOver_univIdeal (R i) (pullback.fst (j i) (j k)))
  have hR : pushIdeal f n j R k (tOver f n j R i k ≫ fOver f n j R k i) =
      (((repV f n j R i k).univIdeal.comap (pullbackSymmIso f j i k T).inv).subschemeι ≫
        pullbackMap (j k ≫ f) (pullback.fst (j k) (j i)) T ≫ pullbackMap f (j k) T).ker := by
    rw [pushIdeal]
    exact ker_push_eq_of_comap f n (j k) (pullback.fst (j k) (j i)) _
      ((R k).univ_valid.comap (tOver f n j R i k ≫ fOver f n j R k i))
      ((exists_comp_openSubfunctorOver_iff (R k) (pullback.fst (j k) (j i))
        (tOver f n j R i k ≫ fOver f n j R k i)).mp ⟨tOver f n j R i k, rfl⟩)
      _ (comap_tOver_J_R f n j R i k)
  exact hR.trans ((ker_comap_iso_comp_eq (pullbackSymmIso f j i k T).symm
    (repV f n j R i k).univIdeal _ _ (pullbackSymmIso_inv_pullbackMap f j i k T)).trans hL.symm)

private lemma exists_lift_to_repV (i k : ι) {T : Over S} (ψ : T ⟶ Over.mk (R i).toBase)
    (hsupp : ∀ w : (pushIdeal f n j R i ψ).subscheme,
      pullback.snd T.hom f ((pushIdeal f n j R i ψ).subschemeι w) ∈ Set.range (j k)) :
    ∃ α : T ⟶ Over.mk (repV f n j R i k).toBase, α ≫ fOver f n j R i k = ψ := by
  rw [exists_comp_openSubfunctorOver_iff]
  intro z
  let J := (R i).univIdeal.comap ((Over.pullback (j i ≫ f)).map ψ).left
  let kT := J.subschemeι ≫ pullbackMap f (j i) T
  have : IsClosedImmersion kT := isClosedImmersion_pushSubschemeι f n j R i ψ
  let I := kT.ker
  let e : J.subscheme ≅ I.subscheme := asIso kT.toImage
  have he : e.hom ≫ I.subschemeι = kT := kT.toImage_imageι
  have hz : pullback.snd T.hom f (I.subschemeι (e.hom z)) ∈ Set.range (j k) := hsupp (e.hom z)
  have hpt : pullback.snd T.hom f (I.subschemeι (e.hom z)) =
      j i (pullback.snd T.hom (j i ≫ f) (J.subschemeι z)) := by
    have h1 : I.subschemeι (e.hom z) = kT z := by rw [← Scheme.Hom.comp_apply, he]
    rw [h1]
    change (J.subschemeι ≫ pullbackMap f (j i) T ≫ pullback.snd T.hom f) z = _
    rw [pullbackMap_snd, ← Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  rw [hpt] at hz
  obtain ⟨u, hu⟩ := hz
  obtain ⟨p, hp1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := j i) (g := j k)
    (pullback.snd T.hom (j i ≫ f) (J.subschemeι z)) u hu.symm
  exact ⟨p, hp1⟩

private lemma hilbGlue_f_id (i : ι) :
    IsIso (openSubfunctorι (R i) (pullback.fst (j i) (j i))) := by
  have hrange : Set.range (openSubfunctorι (R i) (pullback.fst (j i) (j i))) =
      Set.range (𝟙 (R i).scheme) := by
    have hid : Set.range (𝟙 (R i).scheme) = Set.univ :=
      Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩
    rw [range_openSubfunctorι, hid]
    ext h
    simp only [Set.mem_univ, iff_true, mem_openSubfunctorOpen_iff]
    intro z _
    let x := (pullback.snd (R i).toBase (j i ≫ f)) ((R i).univIdeal.subschemeι z)
    refine ⟨pullback.lift (𝟙 (U i)) (𝟙 (U i)) rfl x, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]; rfl
  have hfac :
      (IsOpenImmersion.isoOfRangeEq (openSubfunctorι (R i) (pullback.fst (j i) (j i)))
          (𝟙 (R i).scheme) hrange).hom =
        openSubfunctorι (R i) (pullback.fst (j i) (j i)) := by
    simpa only [Category.comp_id] using
      IsOpenImmersion.isoOfRangeEq_hom_fac (openSubfunctorι (R i) (pullback.fst (j i) (j i)))
        (𝟙 (R i).scheme) hrange
  rw [← hfac]; infer_instance

private lemma hilbGlue_t_id (i : ι) : (tOver f n j R i i).left = 𝟙 _ := by
  have h1 : tOver f n j R i i ≫ fOver f n j R i i = fOver f n j R i i :=
    pushIdeal_injective f n j R i (pushIdeal_tOver f n j R i i)
  have h2 : (tOver f n j R i i).left ≫ (fOver f n j R i i).left =
      𝟙 _ ≫ (fOver f n j R i i).left := by
    rw [Category.id_comp]; exact congrArg CommaMorphism.left h1
  have : Mono (fOver f n j R i i).left :=
    inferInstanceAs (Mono (openSubfunctorι (R i) (pullback.fst (j i) (j i))))
  exact (cancel_mono (fOver f n j R i i).left).mp h2

private noncomputable abbrev glueTripleBase (i k l : ι) :
    pullback (openSubfunctorι (R i) (pullback.fst (j i) (j k)))
      (openSubfunctorι (R i) (pullback.fst (j i) (j l))) ⟶ S :=
  pullback.fst _ _ ≫ (repV f n j R i k).toBase

private lemma exists_hilbGlueT'Aux (i k l : ι) :
    ∃ α : Over.mk (glueTripleBase f n j R i k l) ⟶ Over.mk (repV f n j R k l).toBase,
      α ≫ fOver f n j R k l =
        (Over.homMk (pullback.fst _ _) rfl :
          Over.mk (glueTripleBase f n j R i k l) ⟶ Over.mk (repV f n j R i k).toBase) ≫
          tOver f n j R i k ≫ fOver f n j R k i := by
  let fi_k := openSubfunctorι (R i) (pullback.fst (j i) (j k))
  let fi_l := openSubfunctorι (R i) (pullback.fst (j i) (j l))
  let p1 : Over.mk (glueTripleBase f n j R i k l) ⟶ Over.mk (repV f n j R i k).toBase :=
    Over.homMk (pullback.fst fi_k fi_l) rfl
  let p2 : Over.mk (glueTripleBase f n j R i k l) ⟶ Over.mk (repV f n j R i l).toBase :=
    Over.homMk (pullback.snd fi_k fi_l) (by
      have hcond : pullback.snd fi_k fi_l ≫ fi_l = pullback.fst fi_k fi_l ≫ fi_k :=
        pullback.condition.symm
      change pullback.snd fi_k fi_l ≫ fi_l ≫ (R i).toBase =
        pullback.fst fi_k fi_l ≫ fi_k ≫ (R i).toBase
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (R i).toBase) hcond)).trans
        (Category.assoc _ _ _))
  have hp12 : p1 ≫ fOver f n j R i k = p2 ≫ fOver f n j R i l :=
    Over.OverMorphism.ext pullback.condition
  have hpush_eq : pushIdeal f n j R k (p1 ≫ tOver f n j R i k ≫ fOver f n j R k i) =
      pushIdeal f n j R l (p2 ≫ tOver f n j R i l ≫ fOver f n j R l i) := by
    calc pushIdeal f n j R k (p1 ≫ tOver f n j R i k ≫ fOver f n j R k i)
        = (pushIdeal f n j R k (tOver f n j R i k ≫ fOver f n j R k i)).comap
            ((Over.pullback f).map p1).left := (pushIdeal_pullback f n j R k p1 _).symm
      _ = (pushIdeal f n j R i (fOver f n j R i k)).comap ((Over.pullback f).map p1).left := by
            rw [pushIdeal_tOver]
      _ = pushIdeal f n j R i (p1 ≫ fOver f n j R i k) := pushIdeal_pullback f n j R i p1 _
      _ = pushIdeal f n j R i (p2 ≫ fOver f n j R i l) := by rw [hp12]
      _ = (pushIdeal f n j R i (fOver f n j R i l)).comap ((Over.pullback f).map p2).left :=
            (pushIdeal_pullback f n j R i p2 _).symm
      _ = (pushIdeal f n j R l (tOver f n j R i l ≫ fOver f n j R l i)).comap
            ((Over.pullback f).map p2).left := by rw [← pushIdeal_tOver]
      _ = pushIdeal f n j R l (p2 ≫ tOver f n j R i l ≫ fOver f n j R l i) :=
            pushIdeal_pullback f n j R l p2 _
  refine exists_lift_to_repV f n j R k l
    (p1 ≫ tOver f n j R i k ≫ fOver f n j R k i) fun w ↦ ?_
  rw [subschemeι_eq_of_eq hpush_eq w]; exact pushIdeal_support f n j R l _ _

private noncomputable def hilbGlueT' (i k l : ι) :
    pullback (openSubfunctorι (R i) (pullback.fst (j i) (j k)))
      (openSubfunctorι (R i) (pullback.fst (j i) (j l))) ⟶
    pullback (openSubfunctorι (R k) (pullback.fst (j k) (j l)))
      (openSubfunctorι (R k) (pullback.fst (j k) (j i))) :=
  pullback.lift (exists_hilbGlueT'Aux f n j R i k l).choose.left
    (pullback.fst _ _ ≫ (tOver f n j R i k).left)
    (by
      have h : (exists_hilbGlueT'Aux f n j R i k l).choose.left ≫
            openSubfunctorι (R k) (pullback.fst (j k) (j l)) =
          pullback.fst _ _ ≫ (tOver f n j R i k).left ≫
            openSubfunctorι (R k) (pullback.fst (j k) (j i)) :=
        congrArg CommaMorphism.left (exists_hilbGlueT'Aux f n j R i k l).choose_spec
      exact h.trans (Category.assoc _ _ _).symm)

private lemma hilbGlueT'_fst (i k l : ι) :
    hilbGlueT' f n j R i k l ≫ pullback.fst _ _ =
      (exists_hilbGlueT'Aux f n j R i k l).choose.left :=
  pullback.lift_fst _ _ _

private lemma hilbGlue_t_fac (i k l : ι) :
    hilbGlueT' f n j R i k l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (tOver f n j R i k).left :=
  pullback.lift_snd _ _ _

private lemma hilbGlue_cocycle (i k l : ι) :
    hilbGlueT' f n j R i k l ≫ hilbGlueT' f n j R k l i ≫
      hilbGlueT' f n j R l i k = 𝟙 _ := by
  let q (a b c : ι) : Over.mk (glueTripleBase f n j R a b c) ⟶ Over.mk (R a).toBase :=
    Over.homMk (pullback.fst _ _ ≫ openSubfunctorι (R a) (pullback.fst (j a) (j b))) rfl
  let step (a b c : ι) :
      Over.mk (glueTripleBase f n j R a b c) ⟶ Over.mk (glueTripleBase f n j R b c a) :=
    Over.homMk (hilbGlueT' f n j R a b c) (by
      change hilbGlueT' f n j R a b c ≫ pullback.fst _ _ ≫ (repV f n j R b c).toBase =
        pullback.fst _ _ ≫ (repV f n j R a b).toBase
      calc hilbGlueT' f n j R a b c ≫ pullback.fst _ _ ≫ (repV f n j R b c).toBase
          = (hilbGlueT' f n j R a b c ≫ pullback.fst _ _) ≫ (repV f n j R b c).toBase :=
              (Category.assoc _ _ _).symm
        _ = (exists_hilbGlueT'Aux f n j R a b c).choose.left ≫ (repV f n j R b c).toBase := by
              rw [hilbGlueT'_fst]
        _ = pullback.fst _ _ ≫ (repV f n j R a b).toBase :=
              Over.w (exists_hilbGlueT'Aux f n j R a b c).choose)
  have hstep : ∀ (a b c : ι),
      pushIdeal f n j R b (step a b c ≫ q b c a) = pushIdeal f n j R a (q a b c) := by
    intro a b c
    let p1 : Over.mk (glueTripleBase f n j R a b c) ⟶ Over.mk (repV f n j R a b).toBase :=
      Over.homMk (pullback.fst _ _) rfl
    have hcomp : step a b c ≫ q b c a = p1 ≫ tOver f n j R a b ≫ fOver f n j R b a := by
      refine Over.OverMorphism.ext ?_
      change hilbGlueT' f n j R a b c ≫ pullback.fst _ _ ≫ (fOver f n j R b c).left = _
      calc hilbGlueT' f n j R a b c ≫ pullback.fst _ _ ≫ (fOver f n j R b c).left
          = (hilbGlueT' f n j R a b c ≫ pullback.fst _ _) ≫ (fOver f n j R b c).left :=
              (Category.assoc _ _ _).symm
        _ = (exists_hilbGlueT'Aux f n j R a b c).choose.left ≫ (fOver f n j R b c).left := by
              rw [hilbGlueT'_fst]
        _ = _ := congrArg CommaMorphism.left (exists_hilbGlueT'Aux f n j R a b c).choose_spec
    have hq_fac : q a b c = p1 ≫ fOver f n j R a b := Over.OverMorphism.ext rfl
    calc pushIdeal f n j R b (step a b c ≫ q b c a)
        = pushIdeal f n j R b (p1 ≫ tOver f n j R a b ≫ fOver f n j R b a) := by rw [hcomp]
      _ = (pushIdeal f n j R b (tOver f n j R a b ≫ fOver f n j R b a)).comap
            ((Over.pullback f).map p1).left := (pushIdeal_pullback f n j R b p1 _).symm
      _ = (pushIdeal f n j R a (fOver f n j R a b)).comap ((Over.pullback f).map p1).left := by
            rw [pushIdeal_tOver]
      _ = pushIdeal f n j R a (p1 ≫ fOver f n j R a b) := pushIdeal_pullback f n j R a p1 _
      _ = pushIdeal f n j R a (q a b c) := by rw [← hq_fac]
  have h3 : pushIdeal f n j R i
      ((step i k l ≫ step k l i ≫ step l i k) ≫ q i k l) = pushIdeal f n j R i (q i k l) := by
    have hassoc : (step i k l ≫ step k l i ≫ step l i k) ≫ q i k l =
        (step i k l ≫ step k l i) ≫ (step l i k ≫ q i k l) := by simp only [Category.assoc]
    calc pushIdeal f n j R i ((step i k l ≫ step k l i ≫ step l i k) ≫ q i k l)
        = (pushIdeal f n j R i (step l i k ≫ q i k l)).comap
            ((Over.pullback f).map (step i k l ≫ step k l i)).left := by
            rw [hassoc, ← pushIdeal_pullback f n j R i (step i k l ≫ step k l i)
              (step l i k ≫ q i k l)]
      _ = (pushIdeal f n j R l (q l i k)).comap
            ((Over.pullback f).map (step i k l ≫ step k l i)).left := by rw [hstep l i k]
      _ = (pushIdeal f n j R l (step k l i ≫ q l i k)).comap
            ((Over.pullback f).map (step i k l)).left := by
            rw [pushIdeal_pullback, Category.assoc, ← pushIdeal_pullback]
      _ = (pushIdeal f n j R k (q k l i)).comap
            ((Over.pullback f).map (step i k l)).left := by rw [hstep k l i]
      _ = pushIdeal f n j R k (step i k l ≫ q k l i) := pushIdeal_pullback f n j R k _ _
      _ = pushIdeal f n j R i (q i k l) := hstep i k l
  have h3' := congrArg CommaMorphism.left (pushIdeal_injective f n j R i h3)
  have hmono : Mono (q i k l).left := by
    change Mono (pullback.fst _ _ ≫ openSubfunctorι (R i) (pullback.fst (j i) (j k)))
    have : IsOpenImmersion (pullback.fst
        (openSubfunctorι (R i) (pullback.fst (j i) (j k)))
        (openSubfunctorι (R i) (pullback.fst (j i) (j l)))) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
    infer_instance
  rw [← cancel_mono (q i k l).left, Category.id_comp]
  exact h3'

/-- The `Scheme.GlueData` gluing the schemes `(R i).scheme` along the open overlaps
`Hilb^n_{U_i ∩ U_k}`. -/
private noncomputable def hilbGlueData : Scheme.GlueData.{u} where
  J := ι
  U i := (R i).scheme
  V p := (repV f n j R p.1 p.2).scheme
  f i k := openSubfunctorι (R i) (pullback.fst (j i) (j k))
  f_mono i k := inferInstanceAs (Mono (openSubfunctorι (R i) (pullback.fst (j i) (j k))))
  f_open i k := inferInstance
  f_id := hilbGlue_f_id f n j R
  t i k := (tOver f n j R i k).left
  t_id := hilbGlue_t_id f n j R
  t' := hilbGlueT' f n j R
  t_fac := hilbGlue_t_fac f n j R
  cocycle := hilbGlue_cocycle f n j R

private noncomputable def glueι (i : ι) : (R i).scheme ⟶ (hilbGlueData f n j R).glued :=
  (hilbGlueData f n j R).ι i

private instance isOpenImmersion_glueι (i : ι) : IsOpenImmersion (glueι f n j R i) :=
  (hilbGlueData f n j R).ι_isOpenImmersion i

private lemma glue_condition' (i k : ι) :
    (tOver f n j R i k).left ≫ (fOver f n j R k i).left ≫ glueι f n j R k =
      (fOver f n j R i k).left ≫ glueι f n j R i :=
  (hilbGlueData f n j R).glue_condition i k

private lemma glue_ι_jointly_surjective (x : (hilbGlueData f n j R).glued) :
    ∃ (i : ι) (y : (R i).scheme), glueι f n j R i y = x :=
  (hilbGlueData f n j R).ι_jointly_surjective x

private lemma glue_vPullback (i k : ι) {W : Scheme.{u}} (a : W ⟶ (R i).scheme)
    (b : W ⟶ (R k).scheme) (hab : a ≫ glueι f n j R i = b ≫ glueι f n j R k) :
    ∃ v : W ⟶ (repV f n j R i k).scheme,
      v ≫ (fOver f n j R i k).left = a ∧
      v ≫ (tOver f n j R i k).left ≫ (fOver f n j R k i).left = b :=
  let c := PullbackCone.mk (W := W) (X := (R i).scheme) (Y := (R k).scheme) a b hab
  ⟨((hilbGlueData f n j R).vPullbackConeIsLimit i k).lift c,
    ((hilbGlueData f n j R).vPullbackConeIsLimit i k).fac c .left,
    ((hilbGlueData f n j R).vPullbackConeIsLimit i k).fac c .right⟩

private noncomputable def glueOpenCover : (hilbGlueData f n j R).glued.OpenCover where
  I₀ := ι
  X i := (R i).scheme
  f i := glueι f n j R i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨glue_ι_jointly_surjective f n j R, fun _ ↦ inferInstance⟩

/-- The structure morphism from the glued Hilbert scheme to `S`. -/
private noncomputable def hilbGlueToBase : (hilbGlueData f n j R).glued ⟶ S :=
  Multicoequalizer.desc (hilbGlueData f n j R).diagram S
    (fun i ↦ (R i).toBase) fun ⟨i, k⟩ ↦ by
    change (hilbGlueData f n j R).f i k ≫ (R i).toBase =
      ((hilbGlueData f n j R).t i k ≫ (hilbGlueData f n j R).f k i) ≫ (R k).toBase
    dsimp only [hilbGlueData]
    rw [Category.assoc]
    change (repV f n j R i k).toBase = (tOver f n j R i k).left ≫ (repV f n j R k i).toBase
    exact (Over.w (tOver f n j R i k)).symm

private lemma hilbGlue_ι_toBase (i : ι) :
    glueι f n j R i ≫ hilbGlueToBase f n j R = (R i).toBase :=
  Multicoequalizer.π_desc (hilbGlueData f n j R).diagram S (fun i ↦ (R i).toBase) _ i

private noncomputable def hilbGlueιOver (i : ι) :
    Over.mk (R i).toBase ⟶ Over.mk (hilbGlueToBase f n j R) :=
  Over.homMk (glueι f n j R i) (hilbGlue_ι_toBase f n j R i)

private noncomputable def hilbGluePullbackCover :
    (pullback (hilbGlueToBase f n j R) f).OpenCover where
  I₀ := ι
  X i := pullback (R i).toBase f
  f i := ((Over.pullback f).map (hilbGlueιOver f n j R i)).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, y, hy⟩ :=
        glue_ι_jointly_surjective f n j R (pullback.fst (hilbGlueToBase f n j R) f x)
      have hpb := isPullback_overPullback_hilb f (hilbGlueιOver f n j R i)
      obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := pullback.fst (Over.mk (hilbGlueToBase f n j R)).hom f)
        (g := (hilbGlueιOver f n j R i).left) x y hy.symm
      refine ⟨i, hpb.isoPullback.inv w, ?_⟩
      have hinv : hpb.isoPullback.inv ≫ ((Over.pullback f).map (hilbGlueιOver f n j R i)).left =
          pullback.fst (pullback.fst (Over.mk (hilbGlueToBase f n j R)).hom f)
            (hilbGlueιOver f n j R i).left :=
        hpb.isoPullback.inv_comp_eq.mpr hpb.isoPullback_hom_fst.symm
      let g := ((Over.pullback f).map (hilbGlueιOver f n j R i)).left
      change g (hpb.isoPullback.inv w) = x
      rw [← Scheme.Hom.comp_apply, hinv, hw1]
    · have : IsOpenImmersion (hilbGlueιOver f n j R i).left := isOpenImmersion_glueι f n j R i
      exact MorphismProperty.of_isPullback
        (isPullback_overPullback_hilb f (hilbGlueιOver f n j R i)).flip inferInstance

private lemma hilbGlueUnivIdealCompat (i k : ι) :
    (pushIdeal f n j R i (𝟙 (Over.mk (R i).toBase))).comap
        (pullback.fst ((Over.pullback f).map (hilbGlueιOver f n j R i)).left
          ((Over.pullback f).map (hilbGlueιOver f n j R k)).left) =
      (pushIdeal f n j R k (𝟙 (Over.mk (R k).toBase))).comap
        (pullback.snd ((Over.pullback f).map (hilbGlueιOver f n j R i)).left
          ((Over.pullback f).map (hilbGlueιOver f n j R k)).left) := by
  let fi := ((Over.pullback f).map (hilbGlueιOver f n j R i)).left
  let fk := ((Over.pullback f).map (hilbGlueιOver f n j R k)).left
  let x := pullback.fst fi fk
  let y := pullback.snd fi fk
  let a := x ≫ pullback.fst (R i).toBase f
  let b := y ≫ pullback.fst (R k).toBase f
  have hfi : fi ≫ pullback.fst (hilbGlueToBase f n j R) f =
      pullback.fst (R i).toBase f ≫ glueι f n j R i :=
    overPullback_map_left_fst f (hilbGlueιOver f n j R i)
  have hfk : fk ≫ pullback.fst (hilbGlueToBase f n j R) f =
      pullback.fst (R k).toBase f ≫ glueι f n j R k :=
    overPullback_map_left_fst f (hilbGlueιOver f n j R k)
  have hab : a ≫ glueι f n j R i = b ≫ glueι f n j R k := by
    calc a ≫ glueι f n j R i
        = x ≫ fi ≫ pullback.fst (hilbGlueToBase f n j R) f := by rw [Category.assoc, hfi]
      _ = y ≫ fk ≫ pullback.fst (hilbGlueToBase f n j R) f := by
            rw [← Category.assoc, pullback.condition, Category.assoc]
      _ = b ≫ glueι f n j R k := by rw [hfk, ← Category.assoc]
  obtain ⟨v, hv1, hv2⟩ := glue_vPullback f n j R i k a b hab
  have hxsnd : x ≫ pullback.snd (R i).toBase f = y ≫ pullback.snd (R k).toBase f := by
    have h1 : fi ≫ pullback.snd (hilbGlueToBase f n j R) f = pullback.snd (R i).toBase f :=
      pullback.lift_snd _ _ _
    have h2 : fk ≫ pullback.snd (hilbGlueToBase f n j R) f = pullback.snd (R k).toBase f :=
      pullback.lift_snd _ _ _
    rw [← h1, ← h2, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hq_cond : v ≫ (Over.mk (repV f n j R i k).toBase).hom =
      (x ≫ pullback.snd (R i).toBase f) ≫ f := by
    change v ≫ (fOver f n j R i k).left ≫ (R i).toBase =
      (x ≫ pullback.snd (R i).toBase f) ≫ f
    rw [← Category.assoc, hv1]
    simp only [a, Category.assoc, pullback.condition]
  let q : pullback fi fk ⟶ pullback (Over.mk (repV f n j R i k).toBase).hom f :=
    pullback.lift v (x ≫ pullback.snd (R i).toBase f) hq_cond
  have hqx : q ≫ ((Over.pullback f).map (fOver f n j R i k)).left = x := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, overPullback_map_left_fst, ← Category.assoc, pullback.lift_fst]
      exact hv1
    · have hsnd : ((Over.pullback f).map (fOver f n j R i k)).left ≫
          pullback.snd (Over.mk (R i).toBase).hom f =
          pullback.snd (Over.mk (repV f n j R i k).toBase).hom f := pullback.lift_snd _ _ _
      rw [Category.assoc, hsnd, pullback.lift_snd]; rfl
  have hqy : q ≫ ((Over.pullback f).map (tOver f n j R i k ≫ fOver f n j R k i)).left = y := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, overPullback_map_left_fst, ← Category.assoc, pullback.lift_fst]
      exact hv2
    · have hsnd : ((Over.pullback f).map (tOver f n j R i k ≫ fOver f n j R k i)).left ≫
          pullback.snd (Over.mk (R k).toBase).hom f =
          pullback.snd (Over.mk (repV f n j R i k).toBase).hom f := pullback.lift_snd _ _ _
      rw [Category.assoc, hsnd, pullback.lift_snd, hxsnd]; rfl
  calc (pushIdeal f n j R i (𝟙 (Over.mk (R i).toBase))).comap x
      = ((pushIdeal f n j R i (𝟙 (Over.mk (R i).toBase))).comap
          ((Over.pullback f).map (fOver f n j R i k)).left).comap q := by
          rw [← hqx, comap_comp]
    _ = (pushIdeal f n j R i (fOver f n j R i k)).comap q := by
          rw [pushIdeal_pullback f n j R i (fOver f n j R i k) (𝟙 _), Category.comp_id]
    _ = (pushIdeal f n j R k (tOver f n j R i k ≫ fOver f n j R k i)).comap q := by
          rw [pushIdeal_tOver]
    _ = ((pushIdeal f n j R k (𝟙 (Over.mk (R k).toBase))).comap
          ((Over.pullback f).map (tOver f n j R i k ≫ fOver f n j R k i)).left).comap q := by
          rw [pushIdeal_pullback f n j R k (tOver f n j R i k ≫ fOver f n j R k i) (𝟙 _),
            Category.comp_id]
    _ = (pushIdeal f n j R k (𝟙 (Over.mk (R k).toBase))).comap y := by
          rw [← comap_comp, hqy]

private noncomputable def hilbGlueUnivIdeal :
    (pullback (hilbGlueToBase f n j R) f).IdealSheafData :=
  glueIdealSheaf (hilbGluePullbackCover f n j R)
    (fun i ↦ pushIdeal f n j R i (𝟙 (Over.mk (R i).toBase)))
    (hilbGlueUnivIdealCompat f n j R)

private lemma hilbGlueUnivIdeal_comap_ι (i : ι) :
    (hilbGlueUnivIdeal f n j R).comap
        ((Over.pullback f).map (hilbGlueιOver f n j R i)).left =
      pushIdeal f n j R i (𝟙 (Over.mk (R i).toBase)) :=
  comap_glueIdealSheaf (hilbGluePullbackCover f n j R) _ _ i

private lemma hilbGlueUnivIdeal_valid_chart (i : ι) :
    IsFiniteFlatLengthN f n ((hilbGlueUnivIdeal f n j R).comap
      ((Over.pullback f).map (Over.homMk (glueι f n j R i) rfl :
        Over.mk (glueι f n j R i ≫ hilbGlueToBase f n j R) ⟶
          Over.mk (hilbGlueToBase f n j R))).left) := by
  let e_i : Over.mk (glueι f n j R i ≫ hilbGlueToBase f n j R) ≅ Over.mk (R i).toBase :=
    Over.isoMk (Iso.refl _) (by
      rw [Iso.refl_hom, Category.id_comp]
      exact (hilbGlue_ι_toBase f n j R i).symm)
  have h1 : (Over.homMk (glueι f n j R i) rfl :
      Over.mk (glueι f n j R i ≫ hilbGlueToBase f n j R) ⟶ Over.mk (hilbGlueToBase f n j R)) =
      e_i.hom ≫ hilbGlueιOver f n j R i :=
    Over.OverMorphism.ext (by
      change glueι f n j R i = 𝟙 _ ≫ glueι f n j R i; rw [Category.id_comp])
  have hvalid_i := pushIdeal_valid f n j R i (𝟙 (Over.mk (R i).toBase))
  rw [← hilbGlueUnivIdeal_comap_ι f n j R i] at hvalid_i
  have hcomp := hvalid_i.comap e_i.hom
  rw [← comap_comp] at hcomp
  simpa only [h1, CategoryTheory.Functor.map_comp, Over.comp_left] using hcomp

private lemma hilbGlueUnivIdeal_valid :
    IsFiniteFlatLengthN (T := Over.mk (hilbGlueToBase f n j R)) f n
      (hilbGlueUnivIdeal f n j R) :=
  isFiniteFlatLengthN_of_openCover (glueOpenCover f n j R) _ (hilbGlueUnivIdeal_valid_chart f n j R)

private lemma hilbGlue_existsUnique
    (hcov : ∀ s : Finset X, ∃ i : ι, (s : Set X) ⊆ Set.range (j i))
    (T : Over S) (I : (pullback T.hom f).IdealSheafData) (hI : IsFiniteFlatLengthN f n I) :
    ∃! φ : T ⟶ Over.mk (hilbGlueToBase f n j R),
      (hilbGlueUnivIdeal f n j R).comap ((Over.pullback f).map φ).left = I := by
  let p : I.subscheme ⟶ T.left := I.subschemeι ≫ pullback.fst T.hom f
  have : IsFinite p := hI.1
  let W (i : ι) : T.left.Opens :=
    ⟨(p '' ((I.subschemeι ≫ pullback.snd T.hom f) ⁻¹' (Set.range (j i))ᶜ))ᶜ,
      (p.isClosedMap _ ((j i).isOpenEmbedding.isOpen_range.isClosed_compl.preimage
        (I.subschemeι ≫ pullback.snd T.hom f).continuous)).isOpen_compl⟩
  have hW_mem : ∀ (i : ι) (t : T.left), t ∈ (W i : Set T.left) ↔
      ∀ z : I.subscheme, p z = t →
        (I.subschemeι ≫ pullback.snd T.hom f) z ∈ Set.range (j i) := fun i t ↦ by
    simp only [W, TopologicalSpace.Opens.coe_mk, Set.mem_compl_iff, Set.mem_image,
      Set.mem_preimage, not_exists, not_and]
    exact ⟨fun H z hz ↦ by_contra fun hnj ↦ H z hnj hz, fun H z hnj hz ↦ hnj (H z hz)⟩
  have hW_cover : ∀ t : T.left, ∃ i : ι, t ∈ (W i : Set T.left) := fun t ↦ by
    have hfin : (p ⁻¹' {t}).Finite := p.finite_preimage_singleton t
    let s : Finset X := (hfin.image (I.subschemeι ≫ pullback.snd T.hom f)).toFinset
    obtain ⟨i, hi⟩ := hcov s
    refine ⟨i, (hW_mem i t).mpr fun z hz ↦ hi ?_⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact ⟨z, hz, rfl⟩
  let 𝒯 : T.left.OpenCover :=
    { I₀ := ι, X i := (W i).toScheme, f i := (W i).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun t ↦ ?_, fun _ ↦ inferInstance⟩
        obtain ⟨i, hi⟩ := hW_cover t; exact ⟨i, ⟨t, hi⟩, rfl⟩ }
  let wOver (i : ι) : Over.mk ((W i).ι ≫ T.hom) ⟶ T := Over.homMk (W i).ι rfl
  let Ii (i : ι) := I.comap ((Over.pullback f).map (wOver i)).left
  have hIi_supp : ∀ (i : ι) (z : (Ii i).subscheme),
      pullback.snd ((W i).ι ≫ T.hom) f ((Ii i).subschemeι z) ∈ Set.range (j i) := by
    intro i z
    let g := ((Over.pullback f).map (wOver i)).left
    have hpb := I.isPullback_subschemeMap_comap (pullback.fst T.hom f)
      (isPullback_overPullback_hilb f (wOver i))
    have hsnd : g ≫ pullback.snd T.hom f = pullback.snd ((W i).ι ≫ T.hom) f :=
      pullback.lift_snd _ _ _
    let w := subschemeMap (Ii i) I g (I.le_map_comap g) z
    have hpt : (I.subschemeι ≫ pullback.snd T.hom f) w =
        pullback.snd ((W i).ι ≫ T.hom) f ((Ii i).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, subschemeMap_subschemeι,
        Category.assoc, hsnd, Scheme.Hom.comp_apply]
    rw [← hpt]
    have hmem : (W i).ι (((Ii i).subschemeι ≫ pullback.fst ((W i).ι ≫ T.hom) f) z) ∈
        (W i : Set T.left) := by rw [← Scheme.Opens.range_ι]; exact ⟨_, rfl⟩
    refine (hW_mem i _).mp hmem w ?_
    change p (subschemeMap (Ii i) I g (I.le_map_comap g) z) = _
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]; rfl
  have hIi_res (i : ι) := hilbOpen_restrict (j i) (Ii i) (hI.comap (wOver i)) (hIi_supp i)
  let φi (i : ι) : Over.mk ((W i).ι ≫ T.hom) ⟶ Over.mk (R i).toBase :=
    (R i).classify ((Ii i).comap (pullbackMap f (j i) _)) (hIi_res i).1
  have hpush_φi (i : ι) : pushIdeal f n j R i (φi i) = Ii i := by
    rw [pushIdeal, (R i).comap_classify]; exact (hIi_res i).2
  have hglue_compat : ∀ i k : ι,
      pullback.fst (W i).ι (W k).ι ≫ (φi i).left ≫ glueι f n j R i =
        pullback.snd (W i).ι (W k).ι ≫ (φi k).left ≫ glueι f n j R k := fun i k ↦ by
    let P := pullback (W i).ι (W k).ι
    let πP : P ⟶ S := pullback.fst (W i).ι (W k).ι ≫ (W i).ι ≫ T.hom
    let p1 : Over.mk πP ⟶ Over.mk ((W i).ι ≫ T.hom) :=
      Over.homMk (pullback.fst (W i).ι (W k).ι) rfl
    let p2 : Over.mk πP ⟶ Over.mk ((W k).ι ≫ T.hom) :=
      Over.homMk (pullback.snd (W i).ι (W k).ι) (by
        change pullback.snd (W i).ι (W k).ι ≫ (W k).ι ≫ T.hom =
          pullback.fst (W i).ι (W k).ι ≫ (W i).ι ≫ T.hom
        rw [← Category.assoc, ← Category.assoc, pullback.condition])
    have hp12 : p1 ≫ wOver i = p2 ≫ wOver k := Over.OverMorphism.ext pullback.condition
    have hpeq : pushIdeal f n j R i (p1 ≫ φi i) = pushIdeal f n j R k (p2 ≫ φi k) := by
      rw [← pushIdeal_pullback, ← pushIdeal_pullback, hpush_φi i, hpush_φi k]
      change (I.comap ((Over.pullback f).map (wOver i)).left).comap
          ((Over.pullback f).map p1).left =
        (I.comap ((Over.pullback f).map (wOver k)).left).comap ((Over.pullback f).map p2).left
      rw [← comap_comp, ← comap_comp]
      have h1 : ((Over.pullback f).map p1).left ≫ ((Over.pullback f).map (wOver i)).left =
          ((Over.pullback f).map (p1 ≫ wOver i)).left := by rw [Functor.map_comp]; rfl
      have h2 : ((Over.pullback f).map p2).left ≫ ((Over.pullback f).map (wOver k)).left =
          ((Over.pullback f).map (p2 ≫ wOver k)).left := by rw [Functor.map_comp]; rfl
      rw [h1, h2, hp12]
    obtain ⟨α, hα⟩ := exists_lift_to_repV f n j R i k (p1 ≫ φi i) fun w ↦ by
      rw [subschemeι_eq_of_eq hpeq w]; exact pushIdeal_support f n j R k _ _
    have hβ : α ≫ tOver f n j R i k ≫ fOver f n j R k i = p2 ≫ φi k := by
      refine pushIdeal_injective f n j R k ?_
      rw [← pushIdeal_pullback, pushIdeal_tOver, pushIdeal_pullback, hα, hpeq]
    have hαL : α.left ≫ (fOver f n j R i k).left =
        pullback.fst (W i).ι (W k).ι ≫ (φi i).left := congrArg CommaMorphism.left hα
    have hβL : α.left ≫ (tOver f n j R i k).left ≫ (fOver f n j R k i).left =
        pullback.snd (W i).ι (W k).ι ≫ (φi k).left := congrArg CommaMorphism.left hβ
    calc pullback.fst (W i).ι (W k).ι ≫ (φi i).left ≫ glueι f n j R i
        = (pullback.fst (W i).ι (W k).ι ≫ (φi i).left) ≫ glueι f n j R i :=
            (Category.assoc _ _ _).symm
      _ = α.left ≫ (fOver f n j R i k).left ≫ glueι f n j R i := by
            rw [← hαL, Category.assoc]
      _ = α.left ≫ (tOver f n j R i k).left ≫
            (fOver f n j R k i).left ≫ glueι f n j R k := by
            rw [← glue_condition' f n j R i k]
      _ = (α.left ≫ (tOver f n j R i k).left ≫ (fOver f n j R k i).left) ≫
            glueι f n j R k := by
            simp only [Category.assoc]
      _ = pullback.snd (W i).ι (W k).ι ≫ (φi k).left ≫ glueι f n j R k := by
            rw [hβL, Category.assoc]
  let φ_left : T.left ⟶ (hilbGlueData f n j R).glued :=
    𝒯.glueMorphisms (fun i ↦ (φi i).left ≫ glueι f n j R i) hglue_compat
  have hφ_w : φ_left ≫ hilbGlueToBase f n j R = T.hom :=
    𝒯.hom_ext _ _ fun (i : ι) ↦ by
      have hι : (W i).ι ≫ φ_left = (φi i).left ≫ glueι f n j R i :=
        𝒯.ι_glueMorphisms (fun k ↦ (φi k).left ≫ glueι f n j R k) hglue_compat i
      rw [← Category.assoc, hι, Category.assoc, hilbGlue_ι_toBase]; exact Over.w (φi i)
  let φ : T ⟶ Over.mk (hilbGlueToBase f n j R) := Over.homMk φ_left hφ_w
  have hmap {A B C : Over S} (a : A ⟶ B) (b : B ⟶ C) :
      ((Over.pullback f).map (a ≫ b)).left =
        ((Over.pullback f).map a).left ≫ ((Over.pullback f).map b).left := by
    rw [Functor.map_comp]; rfl
  have hφ_comap : (hilbGlueUnivIdeal f n j R).comap ((Over.pullback f).map φ).left = I := by
    refine ideal_eq_of_openCover_pullback_over f T 𝒯 _ _ fun (i : ι) ↦ ?_
    have hfac : wOver i ≫ φ = φi i ≫ hilbGlueιOver f n j R i :=
      Over.OverMorphism.ext
        (𝒯.ι_glueMorphisms (fun k ↦ (φi k).left ≫ glueι f n j R k) hglue_compat i)
    rw [← comap_comp, ← hmap (wOver i) φ, hfac, hmap, comap_comp,
      hilbGlueUnivIdeal_comap_ι, pushIdeal_pullback, Category.comp_id, hpush_φi i]
  refine ⟨φ, hφ_comap, fun ψ hψ ↦ ?_⟩
  let 𝒬 : T.left.OpenCover :=
    { I₀ := ι, X i := pullback ψ.left (glueι f n j R i)
      f i := pullback.fst ψ.left (glueι f n j R i)
      mem₀ := ((glueOpenCover f n j R).pullback₁ ψ.left).mem₀ }
  have huniq : ∀ i : ι,
      pullback.fst ψ.left (glueι f n j R i) ≫ ψ.left =
        pullback.fst ψ.left (glueι f n j R i) ≫ φ.left := fun i ↦ by
    let qi := pullback.fst ψ.left (glueι f n j R i)
    let qOver : Over.mk (qi ≫ T.hom) ⟶ T := Over.homMk qi rfl
    let qR : Over.mk (qi ≫ T.hom) ⟶ Over.mk (R i).toBase :=
      Over.homMk (pullback.snd ψ.left (glueι f n j R i)) (by
        change pullback.snd ψ.left (glueι f n j R i) ≫ (R i).toBase = qi ≫ T.hom
        rw [← hilbGlue_ι_toBase f n j R i, ← Category.assoc, ← pullback.condition,
          Category.assoc]
        exact congrArg (qi ≫ ·) (Over.w ψ))
    have hqfac : qOver ≫ ψ = qR ≫ hilbGlueιOver f n j R i :=
      Over.OverMorphism.ext (pullback.condition (f := ψ.left) (g := glueι f n j R i))
    have hpush_qR : pushIdeal f n j R i qR = I.comap ((Over.pullback f).map qOver).left := by
      rw [← hψ, ← comap_comp, ← hmap qOver ψ, hqfac, hmap, comap_comp,
        hilbGlueUnivIdeal_comap_ι, pushIdeal_pullback, Category.comp_id]
    have hrange : Set.range qi ⊆ Set.range (W i).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩; rw [hW_mem]; intro z hz
      let g := ((Over.pullback f).map qOver).left
      have hpb := I.isPullback_subschemeMap_comap (pullback.fst T.hom f)
        (isPullback_overPullback_hilb f qOver)
      obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := I.subschemeι ≫ pullback.fst T.hom f) (g := qOver.left) z q hz
      let z' := hpb.isoPullback.inv w
      have hz' : subschemeMap (I.comap g) I g (I.le_map_comap g) z' = z := by
        have hinv : hpb.isoPullback.inv ≫ subschemeMap (I.comap g) I g (I.le_map_comap g) =
            pullback.fst (I.subschemeι ≫ pullback.fst T.hom f) qOver.left :=
          hpb.isoPullback.inv_comp_eq.mpr hpb.isoPullback_hom_fst.symm
        let m := subschemeMap (I.comap g) I g (I.le_map_comap g)
        change m (hpb.isoPullback.inv w) = z
        rw [← Scheme.Hom.comp_apply, hinv, hw1]
      have hsnd : g ≫ pullback.snd T.hom f = pullback.snd (qi ≫ T.hom) f :=
        pullback.lift_snd _ _ _
      have hpt : (I.subschemeι ≫ pullback.snd T.hom f) z =
          pullback.snd (qi ≫ T.hom) f ((I.comap g).subschemeι z') := by
        rw [← hz', ← Scheme.Hom.comp_apply, ← Category.assoc, subschemeMap_subschemeι,
          Category.assoc, hsnd, Scheme.Hom.comp_apply]
      rw [hpt, subschemeι_eq_of_eq hpush_qR.symm z']
      exact pushIdeal_support f n j R i qR _
    let rLeft : pullback ψ.left (glueι f n j R i) ⟶ (W i).toScheme :=
      IsOpenImmersion.lift (W i).ι qi hrange
    have hrFac : rLeft ≫ (W i).ι = qi := IsOpenImmersion.lift_fac (W i).ι qi hrange
    let rOver : Over.mk (qi ≫ T.hom) ⟶ Over.mk ((W i).ι ≫ T.hom) :=
      Over.homMk rLeft (by
        change rLeft ≫ (W i).ι ≫ T.hom = qi ≫ T.hom; rw [← Category.assoc, hrFac])
    have hrw : rOver ≫ wOver i = qOver := Over.OverMorphism.ext hrFac
    have hrφ_eq : rOver ≫ φi i = qR := by
      refine pushIdeal_injective f n j R i ?_
      rw [← pushIdeal_pullback, hpush_φi i, hpush_qR]
      change (I.comap ((Over.pullback f).map (wOver i)).left).comap
        ((Over.pullback f).map rOver).left = I.comap ((Over.pullback f).map qOver).left
      rw [← comap_comp, ← hmap rOver (wOver i), hrw]
    have hqR : rLeft ≫ (φi i).left = qR.left := congrArg CommaMorphism.left hrφ_eq
    have hι : (W i).ι ≫ φ.left = (φi i).left ≫ glueι f n j R i :=
      𝒯.ι_glueMorphisms (fun k ↦ (φi k).left ≫ glueι f n j R k) hglue_compat i
    calc qi ≫ ψ.left
        = qR.left ≫ glueι f n j R i := congrArg CommaMorphism.left hqfac
      _ = rLeft ≫ (φi i).left ≫ glueι f n j R i := by rw [← hqR, Category.assoc]
      _ = rLeft ≫ (W i).ι ≫ φ.left := by rw [hι]
      _ = qi ≫ φ.left := by rw [← Category.assoc, hrFac]
  exact Over.OverMorphism.ext (𝒬.hom_ext ψ.left φ.left huniq)

/-- **Gluing representability of `Hilb^n`**: if `f : X ⟶ S` is separated and `{U_i ⟶ X}` is an
open family covering every finite subset of `X` such that each `Hilb^n_{U_i / S}` is represented
by `R i`, then `Hilb^n_{X / S}` is represented by the glued scheme. -/
noncomputable def hilbPointsRepGlue
    (hcov : ∀ s : Finset X, ∃ i : ι, (s : Set X) ⊆ Set.range (j i)) :
    HilbPointsRep f n where
  scheme := (hilbGlueData f n j R).glued
  toBase := hilbGlueToBase f n j R
  univIdeal := hilbGlueUnivIdeal f n j R
  univ_valid := hilbGlueUnivIdeal_valid f n j R
  existsUnique := hilbGlue_existsUnique f n j R hcov

/-- The canonical open immersion `(R i).scheme ⟶ (hilbPointsRepGlue ...).scheme`. -/
noncomputable def hilbGlueι
    (hcov : ∀ s : Finset X, ∃ i : ι, (s : Set X) ⊆ Set.range (j i)) (i : ι) :
    (R i).scheme ⟶ (hilbPointsRepGlue f n j R hcov).scheme :=
  (hilbGlueData f n j R).ι i

/-- Each chart inclusion `hilbGlueι f n j R hcov i` is an open immersion. -/
instance isOpenImmersion_hilbGlueι
    (hcov : ∀ s : Finset X, ∃ i : ι, (s : Set X) ⊆ Set.range (j i)) (i : ι) :
    IsOpenImmersion (hilbGlueι f n j R hcov i) :=
  (hilbGlueData f n j R).ι_isOpenImmersion i

/-- Each chart inclusion `hilbGlueι f n j R hcov i` commutes with the structure morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem hilbGlueι_toBase
    (hcov : ∀ s : Finset X, ∃ i : ι, (s : Set X) ⊆ Set.range (j i)) (i : ι) :
    hilbGlueι f n j R hcov i ≫ (hilbPointsRepGlue f n j R hcov).toBase = (R i).toBase :=
  hilbGlue_ι_toBase f n j R i

end GlueSetup

end GlueRep

/-! ### 2. Homogeneous Prime Avoidance on `ℙ^N_R` -/

section PrimeAvoidance

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma exists_maximal_ideal_above {R : Type u} [CommRing R] {N : ℕ}
    (s : Finset (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)))
    {x : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)} (hx : x ∈ s) :
    ∃ y ∈ s, x.asHomogeneousIdeal ≤ y.asHomogeneousIdeal ∧
      ∀ z ∈ s, y.asHomogeneousIdeal ≤ z.asHomogeneousIdeal → z = y := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  let t : Finset (HomogeneousIdeal 𝒜) :=
    (s.filter (fun z ↦ x.asHomogeneousIdeal ≤ z.asHomogeneousIdeal)).image
      ProjectiveSpectrum.asHomogeneousIdeal
  have hne : (↑t : Set (HomogeneousIdeal 𝒜)).Nonempty :=
    ⟨x.asHomogeneousIdeal, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, le_rfl⟩))⟩
  obtain ⟨I, hI, hmax⟩ := (Finset.finite_toSet t).exists_maximal hne
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hI) with ⟨y, hy, rfl⟩
  obtain ⟨hys, hxy⟩ := Finset.mem_filter.mp hy
  refine ⟨y, hys, hxy, fun z hz hyz ↦ ?_⟩
  have hz' : z.asHomogeneousIdeal ∈ (↑t : Set (HomogeneousIdeal 𝒜)) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, hxy.trans hyz⟩))
  have heq : z.asHomogeneousIdeal = y.asHomogeneousIdeal := le_antisymm (hmax hz' hyz) hyz
  exact ProjectiveSpectrum.ext heq

/-- **Homogeneous prime avoidance with open-subset containment**: over any ring `R`, for any
open `U ⊆ ℙ^N_R` and finite subset `s ⊆ U`, there exists `E₀ > 0` such that for every degree
`E ≥ E₀` there is a homogeneous polynomial `F` of degree `E` with `s ⊆ D_+(F) ⊆ U`. -/
theorem exists_homogeneous_avoiding_finset_subset_open {R : Type u} [CommRing R] (N : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).Opens)
    (s : Finset (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)))
    (hs : ∀ x ∈ s, x ∈ U) :
    ∃ E₀ : ℕ, 0 < E₀ ∧ ∀ E ≥ E₀,
      ∃ F : MvPolynomial (Fin (N + 1)) R,
        F ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R E ∧
        (∀ x ∈ s,
          x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) F) ∧
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) F ≤ U := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  by_cases hs_empty : s = ∅
  · subst hs_empty
    refine ⟨1, one_pos, fun E _ ↦ ⟨0, (𝒜 E).zero_mem, by simp, by simp⟩⟩
  let m : Finset (Proj 𝒜) :=
    s.filter (fun y ↦ ∀ z ∈ s, y.asHomogeneousIdeal ≤ z.asHomogeneousIdeal → z = y)
  have hm_sub : ∀ y ∈ m, y ∈ s := fun y hy ↦ (Finset.mem_filter.mp hy).1
  have hm_max : ∀ y ∈ m, ∀ z ∈ s, y.asHomogeneousIdeal ≤ z.asHomogeneousIdeal → z = y :=
    fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hcover_X : ⨆ i : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ := by
    refine Proj.iSup_basicOpen_eq_top 𝒜 (fun i ↦ MvPolynomial.X i) fun p hp ↦ ?_
    change p ∈ HomogeneousIdeal.irrelevant 𝒜 at hp
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
    have hcoeff0 : p.coeff 0 = 0 := by
      have hp0 : (DirectSum.decompose 𝒜 p 0 : MvPolynomial (Fin (N + 1)) R) = 0 := hp
      have hc2 := congrArg (fun q : MvPolynomial (Fin (N + 1)) R ↦ q.coeff 0)
        (DirectSum.sum_support_decompose 𝒜 p)
      rw [MvPolynomial.coeff_sum] at hc2
      have hsum : ∑ d ∈ (DirectSum.decompose 𝒜 p).support,
          ((DirectSum.decompose 𝒜 p d : MvPolynomial (Fin (N + 1)) R)).coeff 0 =
          ((DirectSum.decompose 𝒜 p 0 : MvPolynomial (Fin (N + 1)) R)).coeff 0 := by
        rw [Finset.sum_eq_single 0]
        · intro d _ hd0
          exact ((DirectSum.decompose 𝒜 p d).2).coeff_eq_zero (by simpa using hd0.symm)
        · intro h0_not
          have h0 : DirectSum.decompose 𝒜 p 0 = 0 := DFinsupp.notMem_support_iff.mp h0_not
          simp [h0]
      rw [hsum, hp0] at hc2
      simpa using hc2.symm
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := by rintro rfl; exact (MvPolynomial.mem_support_iff.mp hd) hcoeff0
    obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), d i ≠ 0 := by
      by_contra h; push Not at h; exact hd_ne (Finsupp.ext h)
    have hdiv : MvPolynomial.X i ∣ MvPolynomial.monomial d (p.coeff d) := by
      refine ⟨MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e ↦ MvPolynomial.monomial e (p.coeff d)) ?_
      rw [add_comm (Finsupp.single i 1), tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]
    rcases hdiv with ⟨q, hq⟩
    rw [hq]; exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨i, rfl⟩)
  have hex_idx : ∀ y : Proj 𝒜, ∃ i : Fin (N + 1),
      MvPolynomial.X i ∉ y.asHomogeneousIdeal := fun y ↦
    TopologicalSpace.Opens.mem_iSup.mp (by rw [hcover_X]; trivial)
  choose idx hidx using hex_idx
  have hex_g : ∀ y : { y // y ∈ m },
      ∃ dg : ℕ, ∃ g : MvPolynomial (Fin (N + 1)) R,
        g ∈ 𝒜 dg ∧ g ∉ y.1.asHomogeneousIdeal ∧ Proj.basicOpen 𝒜 g ≤ U := by
    intro ⟨y, hy⟩
    obtain ⟨_, ⟨f, rfl⟩, hfy, hfU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜) (hs y (hm_sub y hy))
    rw [Proj.basicOpen_eq_iSup_proj 𝒜 f] at hfy
    obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hfy
    refine ⟨d, GradedRing.proj 𝒜 d f, SetLike.coe_mem _, hd, ?_⟩
    exact (le_iSup (fun k ↦ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 k f)) d).trans
      ((Proj.basicOpen_eq_iSup_proj 𝒜 f).symm.le.trans hfU)
  choose dg g hg_mem hg_not hg_sub using hex_g
  have hex_h : ∀ (y : { y // y ∈ m }) (z : { z // z ∈ m }), z.1 ≠ y.1 →
      ∃ dh : ℕ, ∃ h : MvPolynomial (Fin (N + 1)) R,
        h ∈ 𝒜 dh ∧ h ∈ z.1.asHomogeneousIdeal ∧ h ∉ y.1.asHomogeneousIdeal := by
    intro ⟨y, hy⟩ ⟨z, hz⟩ hzy
    have hnotle : ¬ z.asHomogeneousIdeal ≤ y.asHomogeneousIdeal := fun hle ↦
      hzy (hm_max z hz y (hm_sub y hy) hle).symm
    obtain ⟨a, haz, hay⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hex_d : ∃ d ∈ (DirectSum.decompose 𝒜 a).support,
        (DirectSum.decompose 𝒜 a d : MvPolynomial (Fin (N + 1)) R) ∉ y.asHomogeneousIdeal := by
      by_contra h; push Not at h
      exact hay (by
        rw [← DirectSum.sum_support_decompose 𝒜 a]
        exact y.asHomogeneousIdeal.toIdeal.sum_mem h)
    obtain ⟨d, _, hdy⟩ := hex_d
    exact ⟨d, (DirectSum.decompose 𝒜 a d : MvPolynomial (Fin (N + 1)) R),
      SetLike.coe_mem _, z.asHomogeneousIdeal.2 d haz, hdy⟩
  let hfun (y z : { w // w ∈ m }) : MvPolynomial (Fin (N + 1)) R :=
    if h : z.1 ≠ y.1 then (hex_h y z h).choose_spec.choose else 1
  let dhfun (y z : { w // w ∈ m }) : ℕ :=
    if h : z.1 ≠ y.1 then (hex_h y z h).choose else 0
  have hh_mem : ∀ y z, hfun y z ∈ 𝒜 (dhfun y z) := fun y z ↦ by
    dsimp only [hfun, dhfun]
    split_ifs with h
    · exact (hex_h y z h).choose_spec.choose_spec.1
    · exact MvPolynomial.isHomogeneous_one (Fin (N + 1)) R
  have hh_in : ∀ y z, z.1 ≠ y.1 → hfun y z ∈ z.1.asHomogeneousIdeal := fun y z h ↦ by
    dsimp only [hfun]; split_ifs
    exact (hex_h y z h).choose_spec.choose_spec.2.1
  have hh_not : ∀ y z, hfun y z ∉ y.1.asHomogeneousIdeal := fun y z ↦ by
    dsimp only [hfun]
    split_ifs with h
    · exact (hex_h y z h).choose_spec.choose_spec.2.2
    · exact y.1.isPrime.one_notMem
  let B (y : { w // w ∈ m }) : MvPolynomial (Fin (N + 1)) R :=
    MvPolynomial.X (idx y.1) * g y * ∏ z ∈ m.attach.erase y, hfun y z
  let degB (y : { w // w ∈ m }) : ℕ := 1 + dg y + ∑ z ∈ m.attach.erase y, dhfun y z
  have hprod_hom : ∀ (y : { w // w ∈ m }) (t : Finset { w // w ∈ m }),
      (∏ z ∈ t, hfun y z) ∈ 𝒜 (∑ z ∈ t, dhfun y z) := fun y t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin (N + 1)) R
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (hh_mem y a).mul ih
  have hB_hom : ∀ y, B y ∈ 𝒜 (degB y) := fun y ↦
    ((MvPolynomial.isHomogeneous_X R (idx y.1)).mul (hg_mem y)).mul (hprod_hom y _)
  have hB_not : ∀ y, B y ∉ y.1.asHomogeneousIdeal := fun y ↦ by
    have hp := y.1.isPrime
    refine hp.mul_notMem (hp.mul_notMem (hidx y.1) (hg_not y)) ?_
    have hprod_not : ∀ (t : Finset { w // w ∈ m }),
        (∏ z ∈ t, hfun y z) ∉ y.1.asHomogeneousIdeal := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact hp.one_notMem
      | insert a t ha ih => rw [Finset.prod_insert ha]; exact hp.mul_notMem (hh_not y a) ih
    exact hprod_not _
  have hB_in : ∀ y z, z ≠ y → B y ∈ z.1.asHomogeneousIdeal := fun y z hzy ↦ by
    have hz_mem : z ∈ m.attach.erase y := Finset.mem_erase.mpr ⟨hzy, Finset.mem_attach _ z⟩
    rcases Finset.dvd_prod_of_mem (hfun y) hz_mem with ⟨q, hq⟩
    have hB : B y = (MvPolynomial.X (idx y.1) * g y * q) * hfun y z := by simp only [B, hq]; ring
    rw [hB]; exact Ideal.mul_mem_left _ _ (hh_in y z (Subtype.coe_ne_coe.mpr hzy))
  let E₀ : ℕ := 1 + m.attach.sup degB
  refine ⟨E₀, Nat.add_pos_left one_pos _, fun E hE ↦ ?_⟩
  let T (y : { w // w ∈ m }) : MvPolynomial (Fin (N + 1)) R :=
    MvPolynomial.X (idx y.1) ^ (E - degB y) * B y
  refine ⟨∑ y ∈ m.attach, T y, ?_, ?_, ?_⟩
  · refine (𝒜 E).sum_mem fun y _ ↦ ?_
    have hdeg_le : degB y ≤ E :=
      (Finset.le_sup (f := degB) (Finset.mem_attach _ y)).trans (Nat.le_add_left _ 1 |>.trans hE)
    have hpow : MvPolynomial.X (idx y.1) ^ (E - degB y) ∈ 𝒜 (E - degB y) := by
      have h1 := (MvPolynomial.isHomogeneous_X R (idx y.1)).pow (E - degB y)
      rw [one_mul] at h1
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr h1
    have hmul := hpow.mul (hB_hom y)
    rwa [Nat.sub_add_cancel hdeg_le] at hmul
  · intro x hx
    obtain ⟨y, hy, hxy, hymax⟩ := exists_maximal_ideal_above s hx
    let y' : { w // w ∈ m } := ⟨y, Finset.mem_filter.mpr ⟨hy, hymax⟩⟩
    change (∑ w ∈ m.attach, T w) ∉ x.asHomogeneousIdeal
    intro hmem
    have hmem_y : (∑ w ∈ m.attach, T w) ∈ y.asHomogeneousIdeal := hxy hmem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ y')] at hmem_y
    have hrest : (∑ w ∈ m.attach.erase y', T w) ∈ y.asHomogeneousIdeal :=
      y.asHomogeneousIdeal.toIdeal.sum_mem fun w hw ↦
        Ideal.mul_mem_left _ _ (hB_in w y' (Finset.ne_of_mem_erase hw).symm)
    have hTy : T y' ∈ y.asHomogeneousIdeal := by
      have := y.asHomogeneousIdeal.toIdeal.sub_mem hmem_y hrest
      rwa [add_sub_cancel_right] at this
    exact (y.isPrime.mul_notMem
      (fun hp' ↦ hidx y (y.isPrime.mem_of_pow_mem _ hp')) (hB_not y')) hTy
  · intro x hx
    change (∑ w ∈ m.attach, T w) ∉ x.asHomogeneousIdeal at hx
    have hex_w : ∃ w ∈ m.attach, T w ∉ x.asHomogeneousIdeal := by
      by_contra h; push Not at h; exact hx (x.asHomogeneousIdeal.toIdeal.sum_mem h)
    obtain ⟨w, _, hw⟩ := hex_w
    have hgw : g w ∉ x.asHomogeneousIdeal := by
      intro hgx
      have hTw : T w = (MvPolynomial.X (idx w.1) ^ (E - degB w) * MvPolynomial.X (idx w.1) *
          ∏ z ∈ m.attach.erase w, hfun w z) * g w := by simp only [T, B]; ring
      rw [hTw] at hw; exact hw (Ideal.mul_mem_left _ _ hgx)
    exact hg_sub w hgw

/-- Over any commutative ring `R`, any finite subset `s` of a quasi-projective `Spec R`-scheme `X`
is contained in an affine open subscheme of `X`. -/
theorem exists_affineOpen_containing_finset_of_isQuasiProjective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsQuasiProjective f]
    (s : Finset X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ (s : Set X) ⊆ (W : Set X) := by
  classical
  obtain ⟨Y, j, p, hj, _, _, _, hp, rfl⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective f).mp inferInstance
  obtain ⟨N, i, hi, rfl⟩ := (isProjective_iff_exists_proj_mvPolynomial p).mp hp
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  let Z : Set (Proj 𝒜) := i '' (Set.range j)ᶜ
  have hZ : IsClosed Z := i.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl
  let U : (Proj 𝒜).Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hsub : ∀ z ∈ s.image (j ≫ i), z ∈ U := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    change (j ≫ i) x ∉ i '' (Set.range j)ᶜ
    rintro ⟨y, hy, hyx⟩
    exact hy ⟨x, i.isClosedEmbedding.injective hyx.symm⟩
  obtain ⟨E₀, hE₀, hF⟩ :=
    exists_homogeneous_avoiding_finset_subset_open N U (s.image (j ≫ i)) hsub
  obtain ⟨F, hF_hom, hsF, hFU⟩ := hF E₀ le_rfl
  let V : Y.Opens := i ⁻¹ᵁ Proj.basicOpen 𝒜 F
  let W : X.Opens := j ⁻¹ᵁ V
  have hV_aff : IsAffineOpen V :=
    (Proj.isAffineOpen_basicOpen 𝒜 F hF_hom hE₀).preimage i
  have hV_sub : (V : Set Y) ⊆ Set.range j := fun y hy ↦ by
    have hiy : i y ∈ (U : Set (Proj 𝒜)) := hFU hy
    by_contra hnj; exact hiy ⟨y, hnj, rfl⟩
  have hrange : Set.range (W.ι ≫ j) = Set.range V.ι := by
    have hcomp : ⇑(W.ι ≫ j) = j ∘ W.ι := funext fun x ↦ Scheme.Hom.comp_apply W.ι j x
    rw [hcomp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    change j '' (j ⁻¹' (V : Set Y)) = (V : Set Y)
    rw [Set.image_preimage_eq_iff]; exact hV_sub
  let e : W.toScheme ≅ V.toScheme := IsOpenImmersion.isoOfRangeEq (W.ι ≫ j) V.ι hrange
  have : IsAffine V.toScheme := hV_aff
  have hW_aff : IsAffineOpen W := IsAffine.of_isIso e.hom
  refine ⟨W, hW_aff, fun x hx ↦ ?_⟩
  exact hsF _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))

end PrimeAvoidance

/-! ### 3. Representability for Projective and Quasi-Projective Schemes -/

section ProjectiveAndQuasiProjective

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Index type of positive-degree homogeneous polynomials for the standard affine cover of
`ℙ^N_R`. -/
private abbrev ProjAwayIdx (R : Type u) [CommRing R] (N : ℕ) : Type u :=
  Σ d : { d : ℕ // 0 < d },
    { F : MvPolynomial (Fin (N + 1)) R //
      F ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R d.1 }

/-- **Projective representability**: `Hilb^n_{ℙ^N_R / Spec R}` is representable over `Spec R`. -/
noncomputable def hilbPointsRepProj (R : Type u) [CommRing R] (N n : ℕ) :
    HilbPointsRep (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) n :=
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  hilbPointsRepGlue (Proj.toSpecCoeff 𝒜) n
    (fun idx : ProjAwayIdx R N ↦ Proj.awayι 𝒜 idx.2.1 idx.2.2 idx.1.2)
    (fun idx : ProjAwayIdx R N ↦
      (hilbPointsRepAffine R (HomogeneousLocalization.Away 𝒜 idx.2.1) n).ofIsoOver
        (Iso.refl _) (by
          rw [Iso.refl_hom, Category.id_comp]
          exact Proj.awayι_toSpecCoeff 𝒜 idx.2.2 idx.1.2))
    (fun s ↦ by
      obtain ⟨E₀, hE₀, hF⟩ := exists_homogeneous_avoiding_finset_subset_open
        N (⊤ : (Proj 𝒜).Opens) s (fun _ _ ↦ trivial)
      obtain ⟨F, hF_hom, hsF, _⟩ := hF E₀ le_rfl
      refine ⟨⟨⟨E₀, hE₀⟩, ⟨F, hF_hom⟩⟩, fun x hx ↦ ?_⟩
      change x ∈ Set.range (Proj.awayι 𝒜 F hF_hom hE₀)
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
      exact hsF x (Finset.mem_coe.mp hx))

/-- **Quasi-projective representability**: for any quasi-projective morphism `f : X ⟶ Spec R`,
`Hilb^n_{X / Spec R}` is representable over `Spec R`. -/
noncomputable def hilbPointsRepQuasiProj {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsQuasiProjective f] (n : ℕ) : HilbPointsRep f n :=
  let hqp := (isQuasiProjective_iff_exists_isOpenImmersion_isProjective f).mp inferInstance
  let Y := hqp.choose
  let j := hqp.choose_spec.choose
  let p := hqp.choose_spec.choose_spec.choose
  let hspec := hqp.choose_spec.choose_spec.choose_spec
  let _ : IsOpenImmersion j := hspec.1
  let hp : IsProjective p := hspec.2.2.2.2.1
  let hjp : j ≫ p = f := hspec.2.2.2.2.2
  let hproj := (isProjective_iff_exists_proj_mvPolynomial p).mp hp
  let N := hproj.choose
  let i := hproj.choose_spec.choose
  let _ : IsClosedImmersion i := hproj.choose_spec.choose_spec.1
  let hip : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) = p :=
    hproj.choose_spec.choose_spec.2
  let R_proj := hilbPointsRepProj R N n
  let R_Y := hilbPointsRepClosed R_proj i
  let R_X := hilbPointsRepOpen R_Y j
  R_X.ofIsoOver (Iso.refl X) (by
    rw [Iso.refl_hom, Category.id_comp]
    exact hjp.symm.trans (congrArg (j ≫ ·) hip.symm))

/-- Any representing scheme for `Hilb^n_{X / Spec R}` of a quasi-projective `f : X ⟶ Spec R`
admits a `Spec R`-immersion into `(hilbPointsRepProj R N n).scheme` for some `N : ℕ`. -/
theorem exists_immersion_into_hilbProj {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsQuasiProjective f] (n : ℕ) (R_X : HilbPointsRep f n) :
    ∃ (N : ℕ) (ι : R_X.scheme ⟶ (hilbPointsRepProj R N n).scheme),
      IsImmersion ι ∧ ι ≫ (hilbPointsRepProj R N n).toBase = R_X.toBase := by
  obtain ⟨Y, j, p, hj, _, _, _, hp, rfl⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective f).mp inferInstance
  obtain ⟨N, i, hi, rfl⟩ := (isProjective_iff_exists_proj_mvPolynomial p).mp hp
  let R_proj := hilbPointsRepProj R N n
  let R_Y := hilbPointsRepClosed R_proj i
  let R_X' := hilbPointsRepOpen R_Y j
  let e : Over.mk R_X.toBase ≅ Over.mk R_X'.toBase := R_X.isoOfRep R_X'
  let ι : R_X.scheme ⟶ R_proj.scheme :=
    e.hom.left ≫ openSubfunctorι R_Y j ≫ closedSubfunctorι R_proj i
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  refine ⟨N, ι, inferInstance, ?_⟩
  calc ι ≫ R_proj.toBase
      = e.hom.left ≫ openSubfunctorι R_Y j ≫
          (closedSubfunctorι R_proj i ≫ R_proj.toBase) := by simp only [ι, Category.assoc]
    _ = e.hom.left ≫ (openSubfunctorι R_Y j ≫ R_Y.toBase) := by rw [closedSubfunctorι_toBase]
    _ = e.hom.left ≫ R_X'.toBase := by rw [openSubfunctorι_toBase]
    _ = R_X.toBase := Over.w e.hom

/-- Given an open affine chart `j : Spec S ⟶ X` over `Spec K`, the affine Hilbert scheme
`hilbScheme K S n` embeds as an open subscheme of any representing scheme `R.scheme` for
`Hilb^n_{X / Spec K}`, with range equal to `openSubfunctorOpen R j`. -/
theorem openImmersion_hilbScheme_of_specOpen {K S : Type u} [CommRing K] [CommRing S]
    [Algebra K S] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)} [IsSeparated f] {n : ℕ}
    (R : HilbPointsRep f n) (j : Spec (.of S) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K S))) :
    ∃ u : Module.Grassmannian.hilbScheme K S n ⟶ R.scheme,
      IsOpenImmersion u ∧
      u ≫ R.toBase = Module.Grassmannian.hilbToSpec K S n ∧
      Set.range u = (openSubfunctorOpen R j : Set R.scheme) := by
  let R_aff := hilbPointsRepAffine K S n
  let R_open := hilbPointsRepOpen R j
  let he : (Iso.refl (Spec (.of S))).hom ≫ (j ≫ f) =
      Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
    rw [Iso.refl_hom, Category.id_comp, hj]
  let R_aff' : HilbPointsRep (j ≫ f) n := R_aff.ofIsoOver (Iso.refl (Spec (.of S))) he
  let e : Over.mk (Module.Grassmannian.hilbToSpec K S n) ≅ Over.mk R_open.toBase :=
    (hilbPointsRepAffineIso K S n).symm ≪≫ (R_aff.ofIsoOverIso (Iso.refl _) he).symm ≪≫
      R_aff'.isoOfRep R_open
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  let u : Module.Grassmannian.hilbScheme K S n ⟶ R.scheme :=
    e.hom.left ≫ openSubfunctorι R j
  refine ⟨u, inferInstance, ?_, ?_⟩
  · calc u ≫ R.toBase
        = e.hom.left ≫ (openSubfunctorι R j ≫ R.toBase) := Category.assoc _ _ _
      _ = e.hom.left ≫ R_open.toBase := by rw [openSubfunctorι_toBase]
      _ = Module.Grassmannian.hilbToSpec K S n := Over.w e.hom
  · have hcomp : ⇑u = openSubfunctorι R j ∘ e.hom.left :=
      funext fun x ↦ Scheme.Hom.comp_apply e.hom.left (openSubfunctorι R j) x
    have hsurj : Function.Surjective e.hom.left := fun y ↦ ⟨e.inv.left y, by
      rw [← Scheme.Hom.comp_apply]
      change (e.inv ≫ e.hom).left y = y
      rw [Iso.inv_hom_id]
      rfl⟩
    rw [hcomp, Set.range_comp, hsurj.range_eq, Set.image_univ, range_openSubfunctorι]

end ProjectiveAndQuasiProjective

end TauCeti.AlgebraicGeometry
