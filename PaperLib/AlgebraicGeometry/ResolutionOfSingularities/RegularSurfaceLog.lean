/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceResolution

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveDesingularization
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProjectiveConsequences
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularCurveSnc
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Log Resolution of Divisors on Regular Noetherian Surfaces

This module assembles embedded regular-normal-crossings (RNC) resolution of divisors on regular
Noetherian J-2 surfaces with `HasN1Curves`
(`exists_pointBlowupTower_isRegularNormalCrossings_of_oracles`) from two modular point-blowup
stages:

1. **Curve desingularization** (`hdesing`): eliminates isolated coheight-2 points and desingularizes
   all 1-dimensional irreducible components of `f₁⁻¹'(D.support) ∪ f₁.exceptionalLocus` via
   `δ`-invariant drop using `HasN1Curves` and `IsJ2Scheme`.
2. **Curve transversality and triple-point separation** (`htrans`): resolves pairwise tangencies
   and triple intersections among regular curve components to produce an RNC divisor `E` cutting
   out `f⁻¹'(D.support) ∪ f.exceptionalLocus`.

## Main declarations

* `AlgebraicGeometry.exists_pointBlowupTower_isRegularNormalCrossings_of_oracles`: combines
  `hdesing` and `htrans` into the full regular-surface RNC resolution oracle required by
  `SurfaceResolution.lipman_surface_logResolution_of_oracles`.
-/

public section

universe u

open CategoryTheory IsLocalRing TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

private lemma map_radical_ringEquiv_aux {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.map e.toRingHom I.radical = (Ideal.map e.toRingHom I).radical := by
  ext y
  rw [Ideal.mem_radical_iff, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨x, ⟨n, hxn⟩, rfl⟩
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem e.toRingHom hxn
  · rintro ⟨n, hyn⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, ⟨n, ?_⟩, rfl⟩
    rw [← map_pow] at hyn
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hyn
    exact e.injective hax ▸ ha

/-- Transport `IsRegularNormalCrossings` backward along a scheme isomorphism. -/
private lemma isRegularNormalCrossings_comap_of_isIso {Z Y : Scheme.{u}} (f : Z ⟶ Y) [IsIso f]
    {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings) :
    (D.comap f).IsRegularNormalCrossings := by
  have : IsRegular Y := hD.isRegular
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have hstIso (z : Z) : IsIso (f.stalkMap z) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance).2 z
  have hregZ : IsRegular Z := ⟨fun z ↦ by
    let e : Y.presheaf.stalk (f z) ≃+* Z.presheaf.stalk z :=
      (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv
    have : IsRegularLocalRing (Y.presheaf.stalk (f z)) := ‹IsRegular Y›.isRegularLocalRing_stalk _
    exact IsRegularLocalRing.of_ringEquiv e⟩
  have hstalk : ∀ z : Z, ∃ (r : ℕ) (t : Fin r → Z.presheaf.stalk z)
      (ht : ∀ i, t i ∈ maximalIdeal (Z.presheaf.stalk z)),
      LinearIndependent (ResidueField (Z.presheaf.stalk z))
        (fun i ↦ toCotangentSpace (Z.presheaf.stalk z) ⟨t i, ht i⟩) ∧
      (D.comap f).stalkIdeal z = Ideal.span {∏ i, t i} := fun z ↦ by
    obtain ⟨r, t, ht, hli, hspan⟩ := hD.2.2.2 (f z)
    let e : Y.presheaf.stalk (f z) ≃+* Z.presheaf.stalk z :=
      (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv
    have _ : IsLocalHom e.toRingHom :=
      ⟨fun a ha ↦ by simpa [e.symm_apply_apply] using ha.map e.symm.toRingHom⟩
    have ht' : ∀ i, e (t i) ∈ maximalIdeal (Z.presheaf.stalk z) := fun i ↦ by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (IsLocalRing.mem_maximalIdeal _).mp (ht i)
        (by simpa [e.symm_apply_apply] using hu.map e.symm.toRingHom)
    refine ⟨r, fun i ↦ e (t i), ht', ?_, ?_⟩
    · let eRes : ResidueField (Y.presheaf.stalk (f z)) ≃+* ResidueField (Z.presheaf.stalk z) :=
        IsLocalRing.ResidueField.mapEquiv e
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg i
      have hg' : ∑ j, eRes.symm (g j) • toCotangentSpace (Y.presheaf.stalk (f z)) ⟨t j, ht j⟩ =
          0 := by
        choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (g j)
        have hsum_sq : ∑ j, a j * e (t j) ∈ maximalIdeal (Z.presheaf.stalk z) ^ 2 := by
          have hcot : (maximalIdeal (Z.presheaf.stalk z)).toCotangent
              ⟨∑ j, a j * e (t j),
                Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (ht' j)⟩ = 0 := by
            have hvec : (⟨∑ j, a j * e (t j),
                Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (ht' j)⟩ :
                maximalIdeal (Z.presheaf.stalk z)) = ∑ j, a j • ⟨e (t j), ht' j⟩ := by
              ext; simp [smul_eq_mul]
            rw [hvec, map_sum]
            convert hg using 2 with j
            rw [map_smul, ← ha j]; rfl
          exact (Ideal.toCotangent_eq_zero _ _).mp hcot
        have hmap_max : (maximalIdeal (Z.presheaf.stalk z)).map e.symm.toRingHom =
            maximalIdeal (Y.presheaf.stalk (f z)) := by
          ext x
          rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [IsLocalRing.mem_maximalIdeal] at hw ⊢
            exact fun hu ↦ hw (by simpa using hu.map e.toRingHom)
          · intro hx
            refine ⟨e x, ?_, e.symm_apply_apply x⟩
            rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
            exact fun hu ↦ hx (by simpa using hu.map e.symm.toRingHom)
        have hsum_sq₁ : ∑ j, e.symm (a j) * t j ∈ maximalIdeal (Y.presheaf.stalk (f z)) ^ 2 := by
          have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hsum_sq
          rw [Ideal.map_pow, hmap_max] at hmem
          simpa [map_sum, map_mul] using hmem
        have hcot₁ : (maximalIdeal (Y.presheaf.stalk (f z))).toCotangent
            ⟨∑ j, e.symm (a j) * t j, Ideal.sum_mem _ fun j _ ↦
              Ideal.mul_mem_left _ _ (ht j)⟩ = 0 :=
          (Ideal.toCotangent_eq_zero _ _).mpr hsum_sq₁
        have hvec₁ : (⟨∑ j, e.symm (a j) * t j, Ideal.sum_mem _ fun j _ ↦
            Ideal.mul_mem_left _ _ (ht j)⟩ : maximalIdeal (Y.presheaf.stalk (f z))) =
            ∑ j, e.symm (a j) • ⟨t j, ht j⟩ := by
          ext; simp [smul_eq_mul]
        rw [hvec₁, map_sum] at hcot₁
        rw [← hcot₁]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        change eRes.symm (g j) • toCotangentSpace (Y.presheaf.stalk (f z)) ⟨t j, ht j⟩ =
          residue (Y.presheaf.stalk (f z)) (e.symm (a j)) •
            toCotangentSpace (Y.presheaf.stalk (f z)) ⟨t j, ht j⟩
        congr 1
        apply eRes.injective
        rw [RingEquiv.apply_symm_apply, ← ha j]
        have hres' : eRes (residue (Y.presheaf.stalk (f z)) (e.symm (a j))) =
            residue (Z.presheaf.stalk z) (a j) := by
          simp [eRes, IsLocalRing.ResidueField.mapEquiv]
        exact hres'.symm
      have hi0 : eRes.symm (g i) = 0 := hli _ hg' i
      exact eRes.symm.injective (hi0.trans (map_zero eRes.symm).symm)
    · rw [Scheme.IdealSheafData.stalkIdeal_comap, hspan, Ideal.map_span, Set.image_singleton]
      change Ideal.span {e (∏ i, t i)} = Ideal.span {∏ i, e (t i)}
      rw [map_prod]
  have hrad : (D.comap f).radical = D.comap f := by
    refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
    rw [← (D.comap f).radical.stalkIdeal_eq_map_germ U z hzU,
      ← (D.comap f).stalkIdeal_eq_map_germ U z hzU, stalkIdeal_radical]
    let e : Y.presheaf.stalk (f z) ≃+* Z.presheaf.stalk z :=
      (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv
    have hDrad : D.radical = D := D.isReduced_subscheme_iff_radical_eq.mp hD.isReduced_subscheme
    have hst_rad : (D.stalkIdeal (f z)).radical = D.stalkIdeal (f z) := by
      rw [← stalkIdeal_radical, hDrad]
    rw [Scheme.IdealSheafData.stalkIdeal_comap]
    change (Ideal.map e.toRingHom (D.stalkIdeal (f z))).radical =
      Ideal.map e.toRingHom (D.stalkIdeal (f z))
    rw [← map_radical_ringEquiv_aux e, hst_rad]
  exact ((D.comap f).isRegularNormalCrossings_iff).mpr
    ⟨hregZ, isEffectiveCartier_of_forall_localRNC hstalk,
      (D.comap f).isReduced_subscheme_iff_radical_eq.mpr hrad, hstalk⟩

/-- **Modular assembly of regular-surface RNC resolution**: combines curve desingularization
(`hdesing`) and curve transversality / triple-point separation (`htrans`) into a single
point-blowup tower resolving any divisor `D` with nowhere-dense support on a regular Noetherian
J-2 surface with `HasN1Curves` to a regular normal crossings divisor. -/
theorem exists_pointBlowupTower_isRegularNormalCrossings_of_oracles
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y] [IsJ2Scheme Y]
    (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    (D : Y.IdealSheafData) (hD : Dense (D.support.compl : Set Y))
    (hdesing : ∀ (Y₀ : Scheme.{u}) [IsRegular Y₀] [IsNoetherian Y₀] [IsJ2Scheme Y₀],
      topologicalKrullDim Y₀ ≤ 2 → HasN1Curves Y₀ →
      ∀ (D₀ : Y₀.IdealSheafData), Dense (D₀.support.compl : Set Y₀) →
        ∃ (n : ℕ) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Y₀),
          IsPointBlowupTower n f₁ ∧
          (∀ (z : Z₁), Order.coheight z = 2 →
            ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal
              ⟨f₁ ⁻¹' (D₀.support : Set Y₀) ∪ f₁.exceptionalLocus,
                (D₀.support.isClosed.preimage f₁.continuous).union
                  f₁.isClosed_exceptionalLocus⟩).stalkIdeal z).minimalPrimes,
              ∃ t ∈ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z),
                t ∉ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z) ^ 2 ∧ p = Ideal.span {t}) ∧
          (∀ U : Y₀.Opens, (D₀.comap U.ι).IsRegularNormalCrossings → IsIso (f₁ ∣_ U)))
    (htrans : ∀ (Z₁ : Scheme.{u}) [IsRegular Z₁] [IsNoetherian Z₁],
      topologicalKrullDim Z₁ ≤ 2 →
      ∀ (S : TopologicalSpace.Closeds Z₁), Dense (S.compl : Set Z₁) →
        (∀ (z : Z₁), Order.coheight z = 2 →
          ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal z).minimalPrimes,
            ∃ t ∈ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z),
              t ∉ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z) ^ 2 ∧ p = Ideal.span {t}) →
        ∃ (n : ℕ) (Z : Scheme.{u}) (f₂ : Z ⟶ Z₁),
          IsPointBlowupTower n f₂ ∧
          (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
            (E.support : Set Z) = f₂ ⁻¹' (S : Set Z₁) ∪ f₂.exceptionalLocus) ∧
          (∀ V : Z₁.Opens,
            ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings →
              IsIso (f₂ ∣_ V))) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
        (E.support : Set Z) = f ⁻¹' (D.support : Set Y) ∪ f.exceptionalLocus) ∧
      (∀ U : Y.Opens, (D.comap U.ι).IsRegularNormalCrossings → IsIso (f ∣_ U)) := by
  obtain ⟨n₁, Z₁, f₁, hf₁_tower, hreg₁, hf₁_iso⟩ := hdesing Y hdim hN1 D hD
  have ⟨hregZ₁, hdimZ₁⟩ := hf₁_tower.isRegular_and_dim hdim
  have hf₁_mod : IsModification f₁ := hf₁_tower.isModification
  have hf₁_bir : IsBirational f₁ := inferInstance
  have hf₁_noeth : IsNoetherian Z₁ := isNoetherian_of_finiteType f₁
  let S₁ : TopologicalSpace.Closeds Z₁ :=
    ⟨f₁ ⁻¹' (D.support : Set Y) ∪ f₁.exceptionalLocus,
      (D.support.isClosed.preimage f₁.continuous).union f₁.isClosed_exceptionalLocus⟩
  have hS₁_dense : Dense (S₁.compl : Set Z₁) := by
    have h1 : Dense (f₁ ⁻¹' (D.support.compl : Set Y)) := hf₁_bir.dense_preimage hD
    have h2 : Dense (f₁.exceptionalLocusᶜ : Set Z₁) := by
      have heq : (f₁.exceptionalLocusᶜ : Set Z₁) = f₁ ⁻¹' (f₁.maxIsoOpen : Set Y) := by
        ext z
        simp [f₁.exceptionalLocus_eq_preimage_compl]
      rw [heq]
      exact hf₁_bir.dense_preimage (IsBirational.dense_maxIsoOpen f₁)
    have hcompl : (S₁.compl : Set Z₁) =
        f₁ ⁻¹' (D.support.compl : Set Y) ∩ (f₁.exceptionalLocusᶜ : Set Z₁) := by
      ext z
      simp [S₁]
    rw [hcompl]
    exact h1.inter_of_isOpen_left h2 (D.support.compl.isOpen.preimage f₁.continuous)
  obtain ⟨n₂, Z, f₂, hf₂_tower, ⟨E, hE_rnc, hE_supp⟩, hf₂_iso⟩ :=
    htrans Z₁ hdimZ₁ S₁ hS₁_dense hreg₁
  refine ⟨n₂ + n₁, Z, f₂ ≫ f₁, hf₂_tower.comp hf₁_tower, ⟨E, hE_rnc, ?_⟩, ?_⟩
  · have : IsReduced Z₁ := Scheme.isReduced_of_regularLocus_eq_univ Z₁.regularLocus_eq_univ
    have : Surjective f₂ := ⟨hf₂_tower.surjective⟩
    have : IsSeparated f₁ := hf₁_mod.toIsProper.toIsSeparated
    rw [hE_supp, Scheme.Hom.exceptionalLocus_comp_of_isReduced f₂ f₁]
    simp only [S₁, Closeds.coe_mk, Set.preimage_union, Set.union_assoc]
    rfl
  · intro U hDU
    have hf₁U : IsIso (f₁ ∣_ U) := hf₁_iso U hDU
    let V : Z₁.Opens := f₁ ⁻¹ᵁ U
    have hV_disj : Disjoint (V : Set Z₁) f₁.exceptionalLocus := by
      rw [Set.disjoint_left]
      intro z hzV hzExc
      have hU_le : U ≤ f₁.maxIsoOpen := f₁.le_maxIsoOpen_iff.mpr hf₁U
      exact (f₁.mem_exceptionalLocus_iff.mp hzExc) (hU_le hzV)
    have hsupp_eq : ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).support =
        ((D.comap U.ι).comap (f₁ ∣_ U)).support := by
      ext z
      have hz_nexc : z.1 ∉ f₁.exceptionalLocus := Set.disjoint_left.mp hV_disj z.2
      have hmap : U.ι ((f₁ ∣_ U) z) = f₁ (V.ι z) :=
        congrArg (fun φ : (f₁ ⁻¹ᵁ U).toScheme ⟶ Y ↦ φ z) (morphismRestrict_ι f₁ U)
      have hL : z ∈ ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).support ↔
          V.ι z ∈ (S₁ : Set Z₁) := by
        rw [Scheme.IdealSheafData.support_comap]
        change V.ι z ∈ ((Scheme.IdealSheafData.vanishingIdeal S₁).support : Set Z₁) ↔ _
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      have hR : z ∈ ((D.comap U.ι).comap (f₁ ∣_ U)).support ↔
          U.ι ((f₁ ∣_ U) z) ∈ (D.support : Set Y) := by
        rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
        rfl
      change z ∈ ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).support ↔
        z ∈ ((D.comap U.ι).comap (f₁ ∣_ U)).support
      rw [hL, hR, hmap]
      change (f₁ (V.ι z) ∈ (D.support : Set Y) ∨ z.1 ∈ f₁.exceptionalLocus) ↔
        f₁ (V.ι z) ∈ (D.support : Set Y)
      exact ⟨fun h ↦ h.resolve_right hz_nexc, Or.inl⟩
    have hcomap_eq : (Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι =
        (D.comap U.ι).comap (f₁ ∣_ U) := by
      have hrad_van : (Scheme.IdealSheafData.vanishingIdeal S₁).radical =
          Scheme.IdealSheafData.vanishingIdeal S₁ :=
        (Scheme.IdealSheafData.vanishingIdeal_support).symm.trans
          (congrArg Scheme.IdealSheafData.vanishingIdeal
            (TopologicalSpace.Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal S₁)))
      have hrad1 : ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).radical =
          (Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι := by
        refine Scheme.IdealSheafData.ext <| funext fun W ↦ W.2.ideal_ext_iff.mpr fun z hzW ↦ ?_
        rw [← ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).radical.stalkIdeal_eq_map_germ
            W z hzW,
          ← ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).stalkIdeal_eq_map_germ W z hzW,
          stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
        have hiso : IsIso (V.ι.stalkMap z) :=
          ((IsOpenImmersion.iff_isIso_stalkMap (f := V.ι)).mp inferInstance).2 z
        let e : Z₁.presheaf.stalk (V.ι z) ≃+* V.toScheme.presheaf.stalk z :=
          (asIso (V.ι.stalkMap z)).commRingCatIsoToRingEquiv
        have hst_rad : ((Scheme.IdealSheafData.vanishingIdeal S₁).stalkIdeal (V.ι z)).radical =
            (Scheme.IdealSheafData.vanishingIdeal S₁).stalkIdeal (V.ι z) := by
          rw [← stalkIdeal_radical, hrad_van]
        change (Ideal.map e.toRingHom _).radical = Ideal.map e.toRingHom _
        rw [← map_radical_ringEquiv_aux e, hst_rad]
      have h2 : ((D.comap U.ι).comap (f₁ ∣_ U)).IsRegularNormalCrossings :=
        isRegularNormalCrossings_comap_of_isIso (f₁ ∣_ U) hDU
      have hrad2 : ((D.comap U.ι).comap (f₁ ∣_ U)).radical = (D.comap U.ι).comap (f₁ ∣_ U) :=
        ((D.comap U.ι).comap (f₁ ∣_ U)).isReduced_subscheme_iff_radical_eq.mp h2.isReduced_subscheme
      rw [← hrad1, ← hrad2, ← Scheme.IdealSheafData.vanishingIdeal_support,
        ← Scheme.IdealSheafData.vanishingIdeal_support, hsupp_eq]
    have hV_rnc : ((Scheme.IdealSheafData.vanishingIdeal S₁).comap V.ι).IsRegularNormalCrossings :=
      hcomap_eq ▸ isRegularNormalCrossings_comap_of_isIso (f₁ ∣_ U) hDU
    have hf₂V : IsIso (f₂ ∣_ V) := hf₂_iso V hV_rnc
    change IsIso ((f₂ ≫ f₁) ∣_ U)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hf₂V hf₁U

/-- Instantiates `exists_pointBlowupTower_isRegularNormalCrossings_of_oracles` with the verified
`RegularCurveSnc.exists_pointBlowupTower_isRegularNormalCrossings_of_regularCurves`, leaving only
curve desingularization `hdesing`. -/
theorem exists_pointBlowupTower_isRegularNormalCrossings_of_desing
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y] [IsJ2Scheme Y]
    (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    (D : Y.IdealSheafData) (hD : Dense (D.support.compl : Set Y))
    (hdesing : ∀ (Y₀ : Scheme.{u}) [IsRegular Y₀] [IsNoetherian Y₀] [IsJ2Scheme Y₀],
      topologicalKrullDim Y₀ ≤ 2 → HasN1Curves Y₀ →
      ∀ (D₀ : Y₀.IdealSheafData), Dense (D₀.support.compl : Set Y₀) →
        ∃ (n : ℕ) (Z₁ : Scheme.{u}) (f₁ : Z₁ ⟶ Y₀),
          IsPointBlowupTower n f₁ ∧
          (∀ (z : Z₁), Order.coheight z = 2 →
            ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal
              ⟨f₁ ⁻¹' (D₀.support : Set Y₀) ∪ f₁.exceptionalLocus,
                (D₀.support.isClosed.preimage f₁.continuous).union
                  f₁.isClosed_exceptionalLocus⟩).stalkIdeal z).minimalPrimes,
              ∃ t ∈ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z),
                t ∉ IsLocalRing.maximalIdeal (Z₁.presheaf.stalk z) ^ 2 ∧ p = Ideal.span {t}) ∧
          (∀ U : Y₀.Opens, (D₀.comap U.ι).IsRegularNormalCrossings → IsIso (f₁ ∣_ U))) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
        (E.support : Set Z) = f ⁻¹' (D.support : Set Y) ∪ f.exceptionalLocus) ∧
      (∀ U : Y.Opens, (D.comap U.ι).IsRegularNormalCrossings → IsIso (f ∣_ U)) :=
  exists_pointBlowupTower_isRegularNormalCrossings_of_oracles hdim hN1 D hD hdesing
    (fun _ _ _ hdim₁ S hS hreg ↦
      exists_pointBlowupTower_isRegularNormalCrossings_of_regularCurves hdim₁ S hS hreg)

/-- **Unconditional embedded RNC resolution on regular Noetherian J-2 surfaces**: combines
`CurveDesingularization.exists_pointBlowupTower_hasRegularCurveComponents` with
`RegularCurveSnc.exists_pointBlowupTower_isRegularNormalCrossings_of_regularCurves` to fulfill
the `hrnc` oracle required by `SurfaceResolution.lipman_surface_logResolution_of_oracles`. -/
theorem exists_pointBlowupTower_isRegularNormalCrossings
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y] [IsJ2Scheme Y]
    (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    (D : Y.IdealSheafData) (hD : Dense (D.support.compl : Set Y)) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
        (E.support : Set Z) = f ⁻¹' (D.support : Set Y) ∪ f.exceptionalLocus) ∧
      (∀ U : Y.Opens, (D.comap U.ι).IsRegularNormalCrossings → IsIso (f ∣_ U)) :=
  exists_pointBlowupTower_isRegularNormalCrossings_of_desing hdim hN1 D hD
    (fun Y₀ _ _ _ hdim₀ hN1₀ D₀ hD₀ ↦
      exists_pointBlowupTower_hasRegularCurveComponents Y₀ hdim₀ hN1₀ D₀ hD₀)

end AlgebraicGeometry
