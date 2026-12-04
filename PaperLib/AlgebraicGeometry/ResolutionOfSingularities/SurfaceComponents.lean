/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Desingularization
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiniteProjective
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceGlue
public import TauCeti.AlgebraicGeometry.Blowup.Extension
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
public import TauCeti.RingTheory.AdicCompletion.LocalRing

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Topology.NoetherianSpace
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.Topology.KrullDimension.Basic

/-!
# Blowup Descent, Isolated Singularities, and Reduced-to-Integral Surface Reduction

This module builds the global-to-local reduction pipeline for Lipman's strong resolution of
excellent surfaces:

1. **Faithfully flat blowup descent from completion**
   (`exists_primary_ideal_blowup_regular_of_completion`): if `(A, 𝔪)` is a Noetherian local ring
   and `Khat ⊆ Â` is an `𝔪̂`-primary ideal whose blowup `Bl_{Khat}(Spec Â)` is regular of Krull
   dimension `≤ 2`, then `K = Khat ∩ A` is `𝔪`-primary with `K Â = Khat` and `Bl_K(Spec A)` regular
   of Krull dimension `≤ 2`.
2. **Global single-blowup resolution of integral normal excellent surfaces**
   (`exists_blowup_strongResolution_of_local_completion`): on a normal Noetherian excellent
   surface `X` (`topologicalKrullDim X ≤ 2`), the singular locus `X.regularLocusᶜ` is finite and
   consists of closed points; descending a regularizing primary blowup at each completed local
   ring, extending across an isolating affine open via `I.map U.ι`, and taking the product ideal
   sheaf `K = ∏ x ∈ Sing(X), J_x` yields a single-blowup strong resolution `K.blowupToBase` of
   Krull dimension `≤ 2`.
3. **Reduced-to-integral disjoint-union normalization**
   (`exists_finite_modification_blowup_strongResolution`): for any reduced separated Noetherian
   excellent Nagata surface `X` (`topologicalKrullDim X ≤ 2`), the disjoint union `ν : X̃ ⟶ X` of
   normalizations of the irreducible components is a finite modification restricting to an
   isomorphism over `X.regularLocus`; combining the component blowups yields a single blowup
   `K.blowupToBase : Y₀ ⟶ X̃` supported at finitely many closed points such that
   `K.blowupToBase ≫ ν` is a projective strong resolution of `X` with `topologicalKrullDim ≤ 2`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence

namespace AlgebraicGeometry

/-- The local complete-normal-surface oracle: every two-dimensional complete normal Noetherian
local domain `(A, 𝔪)` (equivalently, `ringKrullDim A ≤ 2`) admits an `𝔪`-primary ideal `K ⊆ A`
whose blowup `Bl_K(Spec A)` is regular of Krull dimension `≤ 2`. -/
@[expose] def LocalCompleteNormalSurfaceBlowupOracle : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A],
    ringKrullDim A ≤ 2 →
    ∃ K : Ideal A, K ≤ maximalIdeal A ∧ (∃ N : ℕ, maximalIdeal A ^ N ≤ K) ∧
      IsRegular (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ∧
      topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≤ 2

/-! ### 1. Faithfully Flat Blowup Descent from Completion -/

section FlatDescent

/-- If `(A, 𝔪)` is a Noetherian local ring and `Khat ⊆ Â` is an `𝔪̂`-primary ideal whose blowup
`Bl_{Khat}(Spec Â)` is regular of Krull dimension `≤ 2`, then `K := Khat.comap (algebraMap A Â)` is
`𝔪`-primary with `K Â = Khat` and `Bl_K(Spec A)` regular of Krull dimension `≤ 2`. -/
theorem exists_primary_ideal_blowup_regular_of_completion
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (Khat : Ideal (AdicCompletion (maximalIdeal A) A))
    (hKhat_le : Khat ≤ maximalIdeal (AdicCompletion (maximalIdeal A) A))
    (hKhat_pow : ∃ N : ℕ, maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ N ≤ Khat)
    (hreg : IsRegular (Scheme.IdealSheafData.ofIdealTop
      (Khat.map (Scheme.ΓSpecIso (.of (AdicCompletion (maximalIdeal A) A))).inv.hom)).blowup)
    (hdim : topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
      (Khat.map (Scheme.ΓSpecIso (.of (AdicCompletion (maximalIdeal A) A))).inv.hom)).blowup ≤ 2) :
    ∃ K : Ideal A, K ≤ maximalIdeal A ∧ (∃ N : ℕ, maximalIdeal A ^ N ≤ K) ∧
      IsRegular (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ∧
      topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≤ 2 := by
  let Ahat := AdicCompletion (maximalIdeal A) A
  let f : A →+* Ahat := algebraMap A Ahat
  let K : Ideal A := Khat.comap f
  rcases hKhat_pow with ⟨N, hN⟩
  have hmax_eq : maximalIdeal Ahat = (maximalIdeal A).map f := AdicCompletion.maximalIdeal_eq_map
  have hpow_le : (maximalIdeal A ^ N).map f ≤ Khat := by
    rw [Ideal.map_pow, ← hmax_eq]
    exact hN
  have hK_pow : maximalIdeal A ^ N ≤ K := Ideal.map_le_iff_le_comap.mp hpow_le
  have hK_le : K ≤ maximalIdeal A := fun a ha ↦ by
    have hfa : f a ∈ maximalIdeal Ahat := hKhat_le ha
    exact (IsLocalRing.mem_maximalIdeal a).mpr
      (mt (RingHom.isUnit_map f) ((IsLocalRing.mem_maximalIdeal (f a)).mp hfa))
  have hK_map : K.map f = Khat := by
    refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
    obtain ⟨y, hy⟩ :=
      AdicCompletion.exists_sub_algebraMap_mem_map_pow (maximalIdeal A).fg_of_isNoetherianRing N x
    have hxy_Khat : x - f y ∈ Khat := hpow_le hy
    have hfy_Khat : f y ∈ Khat := by
      have : f y = x - (x - f y) := by ring
      rw [this]
      exact sub_mem hx hxy_Khat
    have hfy_map : f y ∈ K.map f := Ideal.mem_map_of_mem f hfy_Khat
    have hxy_map : x - f y ∈ K.map f := (Ideal.map_mono hK_pow) hy
    have : x = f y + (x - f y) := by ring
    rw [this]
    exact add_mem hfy_map hxy_map
  let g : Spec (.of Ahat) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f)
  have hg_flat : Flat g := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have hg_surj : Surjective g := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let I_A : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let I_Ahat : (Spec (.of Ahat)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Khat.map (Scheme.ΓSpecIso (.of Ahat)).inv.hom)
  have hcomap : I_A.comap g = I_Ahat := by
    dsimp only [I_A, I_Ahat, g]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom, hK_map]
  have hpb := I_A.isPullback_blowupMap_of_flat g
  have hmap_flat : Flat (I_A.blowupMap g) := MorphismProperty.of_isPullback hpb hg_flat
  have hmap_surj : Surjective (I_A.blowupMap g) := MorphismProperty.of_isPullback hpb hg_surj
  have hreg_src : IsRegular (I_A.comap g).blowup := by
    rw [hcomap]
    exact hreg
  have hdim_src : topologicalKrullDim (I_A.comap g).blowup ≤ 2 := by
    rw [hcomap]
    exact hdim
  have : IsLocallyNoetherian I_A.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian I_A.blowupToBase
  refine ⟨K, hK_le, ⟨N, hK_pow⟩,
    TauCeti.AlgebraicGeometry.IsRegular.of_flat_of_surjective (I_A.blowupMap g), ?_⟩
  exact ((I_A.blowupMap g).topologicalKrullDim_le_of_flat_of_surjective).trans hdim_src

end FlatDescent

/-! ### 2. Global Single-Blowup Resolution of Integral Normal Excellent Surfaces -/

section NormalSurfaceGlobal

attribute [local instance] specializationOrder in
/-- On a locally Noetherian normal scheme `X` of Krull dimension `≤ 2`, every point outside
`X.regularLocus` is a closed point. -/
theorem isClosed_singleton_of_notMem_regularLocus_of_isNormal_dim_le_two
    {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormalScheme X]
    (hdim : topologicalKrullDim X ≤ 2) {x : X} (hx : x ∉ X.regularLocus) :
    IsClosed ({x} : Set X) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
  by_contra hne
  have hyx : y < x := lt_of_le_of_ne (specializes_iff_mem_closure.mpr hy) hne
  have hcoht_y : (coheight y : WithBot ℕ∞) ≤ 2 := (coheight_le_topologicalKrullDim y).trans hdim
  have hcoht_lt : coheight x < coheight y := by
    refine Order.coheight_strictAnti hyx ?_
    have hle : (coheight x : WithBot ℕ∞) ≤ 2 := (coheight_le_topologicalKrullDim x).trans hdim
    exact lt_of_le_of_lt (WithBot.coe_le_coe.mp hle) (ENat.natCast_lt_top 2)
  have hcoht_x : coheight x ≤ 1 := by
    have hlt2 : coheight x < 2 := lt_of_lt_of_le hcoht_lt (WithBot.coe_le_coe.mp hcoht_y)
    rcases eq_or_ne (coheight x) ⊤ with htop | hne_top
    · rw [htop] at hlt2; exact absurd hlt2 (by simp)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hn] at hlt2 ⊢
      have hn2 : n < 2 := by exact_mod_cast hlt2
      exact_mod_cast Nat.le_of_lt_succ hn2
  have hdim_stalk : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hcoht_x
  have hpir : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    by_cases hf : IsField (X.presheaf.stalk x)
    · exact hf.isPrincipalIdealRing
    · exact (IsDiscreteValuationRing.of_krullDimLE_one hf).toIsPrincipalIdealRing
  exact hx (Scheme.mem_regularLocus.mpr inferInstance)

/-- On a Noetherian normal excellent scheme `X` of Krull dimension `≤ 2`, the singular locus
`X.regularLocusᶜ` is finite. -/
theorem finite_compl_regularLocus_of_isNormal_dim_le_two
    (X : Scheme.{u}) [IsNoetherian X] [IsNormalScheme X] [IsExcellentScheme X]
    (hdim : topologicalKrullDim X ≤ 2) :
    (X.regularLocusᶜ : Set X).Finite := by
  have hclosed : IsClosed (X.regularLocusᶜ : Set X) :=
    (IsExcellentScheme.isOpen_regularLocus X).isClosed_compl
  obtain ⟨S, hS_fin, hS_cl, hS_irr, hS_eq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hclosed
  have hS_each : ∀ C ∈ S, C.Finite := fun C hC ↦ by
    have hC_cl : IsClosed C := hS_cl C hC
    have hC_irr : IsIrreducible C := hS_irr C hC
    let z : X := hC_irr.genericPoint
    have hz_cl : closure {z} = C := hC_irr.closure_genericPoint hC_cl
    have hz_mem : z ∈ X.regularLocusᶜ := by
      rw [hS_eq]
      exact Set.mem_sUnion.mpr ⟨C, hC, hz_cl ▸ subset_closure (Set.mem_singleton z)⟩
    have hz_closed : IsClosed ({z} : Set X) :=
      isClosed_singleton_of_notMem_regularLocus_of_isNormal_dim_le_two hdim hz_mem
    rw [← hz_cl, hz_closed.closure_eq]
    exact Set.finite_singleton z
  rw [hS_eq]
  exact hS_fin.sUnion hS_each

/-- Local construction at an isolated singular point `x ∈ X.regularLocusᶜ` of an integral normal
Noetherian excellent surface `X`: given an affine open `U` isolating `x` from all other singular
points and the local complete-normal-surface oracle, construct an ideal sheaf `J` on `X` supported
at `{x}` whose blowup over `U` is regular of Krull dimension `≤ 2`. -/
private theorem exists_idealSheaf_blowup_regular_at_isolated_singular
    {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsExcellentScheme X]
    (hdim : topologicalKrullDim X ≤ 2)
    (hloc : LocalCompleteNormalSurfaceBlowupOracle.{u})
    {x : X} (hx : x ∉ X.regularLocus)
    (U : X.affineOpens) (hxU : x ∈ U.1)
    (hiso : ∀ y : X, y ∈ U.1 → y ≠ x → y ∈ X.regularLocus) :
    ∃ J : X.IdealSheafData, (J.support : Set X) ⊆ {x} ∧
      IsRegular (J.comap U.1.ι).blowup ∧
      topologicalKrullDim (J.comap U.1.ι).blowup ≤ 2 := by
  let R : CommRingCat.{u} := Γ(X, U)
  let eU : Spec R ≅ (U.1 : Scheme.{u}) := U.2.isoSpec.symm
  let fU : Spec R ⟶ X := eU.hom ≫ U.1.ι
  have hNoethR : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let px : PrimeSpectrum R := eU.inv ⟨x, hxU⟩
  have : Nonempty (Spec R) := ⟨px⟩
  have hDomR : IsDomain R :=
    (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion fU)
  have hExcR : IsExcellentRing R := IsExcellentScheme.isExcellentRing_affineOpens U
  have hpx_eq : eU.hom px = ⟨x, hxU⟩ := by
    change (eU.inv ≫ eU.hom) ⟨x, hxU⟩ = ⟨x, hxU⟩
    rw [Iso.inv_hom_id]; rfl
  have hpx_closed : IsClosed ({px} : Set (PrimeSpectrum R)) := by
    have hclX : IsClosed ({x} : Set X) :=
      isClosed_singleton_of_notMem_regularLocus_of_isNormal_dim_le_two hdim hx
    have hsetU : ({(⟨x, hxU⟩ : U.1.toScheme)} : Set U.1.toScheme) = U.1.ι ⁻¹' ({x} : Set X) :=
      Set.ext fun ⟨_, _⟩ ↦ ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
    have hclU : IsClosed ({(⟨x, hxU⟩ : U.1.toScheme)} : Set U.1.toScheme) := by
      rw [hsetU]
      exact hclX.preimage U.1.ι.continuous
    have hclS : IsClosed ((eU.hom : Spec R ⟶ U.1) ⁻¹' {(⟨x, hxU⟩ : U.1.toScheme)}) :=
      hclU.preimage eU.hom.continuous
    have hsetS : ({px} : Set (PrimeSpectrum R)) =
        (eU.hom : Spec R ⟶ U.1) ⁻¹' {(⟨x, hxU⟩ : U.1.toScheme)} := by
      refine Set.ext fun q ↦ ?_
      change q = px ↔ eU.hom q = ⟨x, hxU⟩
      constructor
      · rintro rfl; exact hpx_eq
      · intro hq
        have hinv : (eU.hom ≫ eU.inv) q = px :=
          congrArg (eU.inv : (U.1 : Scheme.{u}) ⟶ Spec R) hq
        rwa [Iso.hom_inv_id] at hinv
    rw [hsetS]
    exact hclS
  let p : Ideal R := px.asIdeal
  have hp_max : p.IsMaximal := PrimeSpectrum.isClosed_singleton_iff_isMaximal px |>.mp hpx_closed
  -- Localize `R` at `p`, complete at `𝔪_A`, and verify `Â` is a 2D complete normal local domain.
  let A := Localization.AtPrime p
  have hNoethA : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have hDomA : IsDomain A := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have hdimU : topologicalKrullDim (Spec R) ≤ 2 := by
    have h1 : topologicalKrullDim (Spec R) = topologicalKrullDim (U.1 : Scheme.{u}) :=
      IsHomeomorph.topologicalKrullDim_eq _ eU.hom.homeomorph.isHomeomorph
    rw [h1]
    exact (U.1.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdim
  have hdimA : ringKrullDim A ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    have hht := Ideal.height_le_ringKrullDim_of_ne_top hp_max.ne_top
    have hdimR : ringKrullDim R = topologicalKrullDim (Spec R) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm
    exact hht.trans (hdimR ▸ hdimU)
  have hNormA : IsIntegrallyClosed A := by
    have hnormSpec : IsNormalScheme (Spec R) :=
      IsNormalScheme.of_isOpenImmersion fU
    exact ((isNormalScheme_Spec_iff_forall_localization R).mp hnormSpec p).2
  have hRegMapA : RegularAlgebraMap A (AdicCompletion (maximalIdeal A) A) :=
    IsGRing.regularAlgebraMap_adicCompletion p
  have hDomNormAhat :=
    isDomain_and_isIntegrallyClosed_adicCompletion_of_regularAlgebraMap (A := A) hdimA
  let Ahat := AdicCompletion (maximalIdeal A) A
  have : IsDomain Ahat := hDomNormAhat.1
  have : IsIntegrallyClosed Ahat := hDomNormAhat.2
  have : IsAdicComplete (maximalIdeal Ahat) Ahat :=
    AdicCompletion.isAdicComplete_of_fg (maximalIdeal A).fg_of_isNoetherianRing
  have hdimAhat : ringKrullDim Ahat ≤ 2 := by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq]
    exact hdimA
  -- Invoke the local oracle on `Â` and descend the primary ideal to `A = R_p`.
  obtain ⟨Khat, hKhat_le, hKhat_pow, hKhat_reg, hKhat_dim⟩ := hloc Ahat hdimAhat
  obtain ⟨K_A, hKA_le, ⟨N, hKA_pow⟩, hKA_reg, hKA_dim⟩ :=
    exists_primary_ideal_blowup_regular_of_completion Khat hKhat_le hKhat_pow hKhat_reg hKhat_dim
  -- Pull back `K_A` to `K_R := K_A ∩ R` on `Spec R` and check `V(K_R) = {px}`.
  let K_R : Ideal R := K_A.comap (algebraMap R A)
  have hKR_map : K_R.map (algebraMap R A) = K_A :=
    IsLocalization.map_under (S := A) p.primeCompl K_A
  have hpN_le : p ^ N ≤ K_R := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := A) p]
    exact hKA_pow
  have hKR_le : K_R ≤ p := fun r hr ↦ by
    by_contra hrp
    exact ((IsLocalRing.mem_maximalIdeal (algebraMap R A r)).mp (hKA_le hr))
      (IsLocalization.map_units A (⟨r, hrp⟩ : p.primeCompl))
  let I_R : (Spec R).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (K_R.map (Scheme.ΓSpecIso R).inv.hom)
  have hIR_supp : (I_R.support : Set (Spec R)) = {px} := by
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
    refine Set.ext fun q ↦ ?_
    simp only [PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro hq
      have hK_le_q : K_R ≤ q.asIdeal := by
        intro r hr
        have := hq (Ideal.mem_map_of_mem _ hr)
        simpa using this
      have hp_le_q : p ≤ q.asIdeal := q.isPrime.le_of_pow_le (hpN_le.trans hK_le_q)
      exact PrimeSpectrum.ext (hp_max.eq_of_le q.isPrime.ne_top hp_le_q).symm
    · rintro rfl r hr
      rcases (Ideal.mem_map_iff_of_surjective _
        (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.surjective).mp hr with ⟨a, ha, ha_eq⟩
      have har : a = r := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.injective ha_eq
      exact har ▸ hKR_le ha
  -- Show `I_R.blowup` is regular of Krull dimension `≤ 2`: over `px` via flat localization
  -- `Spec A → Spec R`, away from `px` because `I_R.blowupToBase` is an iso over `Spec R \ {px}`.
  have hIR_reg_dim : IsRegular I_R.blowup ∧ topologicalKrullDim I_R.blowup ≤ 2 := by
    have : IsLocallyNoetherian I_R.blowup :=
      LocallyOfFiniteType.isLocallyNoetherian I_R.blowupToBase
    have hpt : ∀ z : I_R.blowup,
        IsRegularLocalRing (I_R.blowup.presheaf.stalk z) ∧
          (coheight z : WithBot ℕ∞) ≤ 2 := fun z ↦ by
      by_cases hz : I_R.blowupToBase z = px
      · let loc : Spec (.of A) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R A))
        have hloc_flat : Flat loc := by
          rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
          infer_instance
        have hloc_max : loc ⟨maximalIdeal A, (maximalIdeal.isMaximal A).isPrime⟩ = px := by
          refine PrimeSpectrum.ext ?_
          change (maximalIdeal A).comap (algebraMap R A) = p
          refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
          · by_contra hrp
            exact ((IsLocalRing.mem_maximalIdeal (algebraMap R A r)).mp hr)
              (IsLocalization.map_units A (⟨r, hrp⟩ : p.primeCompl))
          · rw [Ideal.mem_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := A) p]
            exact Ideal.mem_map_of_mem _ hr
        have hcomap_loc : I_R.comap loc =
            Scheme.IdealSheafData.ofIdealTop (K_A.map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
          dsimp only [I_R, loc]
          rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
            hKR_map]
        have hreg_loc : IsRegular (I_R.comap loc).blowup := hcomap_loc ▸ hKA_reg
        have hdim_loc : topologicalKrullDim (I_R.comap loc).blowup ≤ 2 := hcomap_loc ▸ hKA_dim
        have hpb := I_R.isPullback_blowupMap_of_flat loc
        have hbm_flat : Flat (I_R.blowupMap loc) := MorphismProperty.of_isPullback hpb hloc_flat
        obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := loc) (g := I_R.blowupToBase)
          ⟨maximalIdeal A, (maximalIdeal.isMaximal A).isPrime⟩ z (hloc_max.trans hz.symm)
        let ePB : (I_R.comap loc).blowup ≅ pullback loc I_R.blowupToBase :=
          asIso (I_R.blowupBaseChangeHom loc)
        let v : (I_R.comap loc).blowup := ePB.inv w
        have hv_map : I_R.blowupMap loc v = z := by
          have hcomp : ePB.inv ≫ I_R.blowupMap loc = pullback.snd loc I_R.blowupToBase := by
            rw [Iso.inv_comp_eq]
            exact (I_R.blowupBaseChangeHom_snd loc).symm
          change (ePB.inv ≫ I_R.blowupMap loc) w = z
          rw [hcomp]
          exact hw2
        rw [← hv_map]
        refine ⟨(I_R.blowupMap loc).isRegularLocalRing_stalk_of_flat v, ?_⟩
        have hgen : coheight (I_R.blowupMap loc v) ≤ coheight v :=
          (Flat.generalizingMap (I_R.blowupMap loc)).coheight_apply_le_coheight
            (I_R.blowupMap loc).continuous v
        exact (WithBot.coe_le_coe.mpr hgen).trans
          ((coheight_le_topologicalKrullDim v).trans hdim_loc)
      · let Vc : (Spec R).Opens := I_R.support.compl
        have hdisj : Disjoint (Vc : Set (Spec R)) (I_R.support : Set (Spec R)) :=
          disjoint_compl_left
        have hiso_compl : IsIso (I_R.blowupToBase ∣_ Vc) :=
          I_R.isIso_blowupToBase_restrict_of_disjoint_support hdisj
        have hz_mem : I_R.blowupToBase z ∈ Vc := by
          change I_R.blowupToBase z ∉ (I_R.support : Set (Spec R))
          rw [hIR_supp]
          exact hz
        have hy_reg : IsRegularLocalRing ((Spec R).presheaf.stalk (I_R.blowupToBase z)) := by
          have hne_x : (fU (I_R.blowupToBase z) : X) ≠ x := by
            intro heq
            apply hz
            have hU_eq : eU.hom (I_R.blowupToBase z) = ⟨x, hxU⟩ := Subtype.ext heq
            have hinv : (eU.hom ≫ eU.inv) (I_R.blowupToBase z) = px :=
              congrArg (eU.inv : (U.1 : Scheme.{u}) ⟶ Spec R) hU_eq
            rwa [Iso.hom_inv_id] at hinv
          have hmem_U : fU (I_R.blowupToBase z) ∈ U.1 := (eU.hom (I_R.blowupToBase z)).2
          have hx_reg : fU (I_R.blowupToBase z) ∈ X.regularLocus :=
            hiso _ hmem_U hne_x
          exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion fU _).mp hx_reg
        have hz_pre : z ∈ I_R.blowupToBase ⁻¹ᵁ Vc := hz_mem
        let zV : (I_R.blowupToBase ⁻¹ᵁ Vc : Scheme.{u}) := ⟨z, hz_pre⟩
        let φ := I_R.blowupToBase ∣_ Vc
        have : IsIso φ := hiso_compl
        have hφz : Vc.ι (φ zV) = I_R.blowupToBase z := by
          change (φ ≫ Vc.ι) zV = _
          rw [morphismRestrict_ι]
          rfl
        have hres_reg : IsRegularLocalRing
            ((I_R.blowupToBase ⁻¹ᵁ Vc : I_R.blowup.Opens).toScheme.presheaf.stalk zV) := by
          have htarget : IsRegularLocalRing (Vc.toScheme.presheaf.stalk (φ zV)) :=
            (isRegularLocalRing_stalk_iff_of_isOpenImmersion Vc.ι _).mp (hφz.symm ▸ hy_reg)
          exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion φ zV).mp htarget
        refine ⟨(isRegularLocalRing_stalk_iff_of_isOpenImmersion
          (I_R.blowupToBase ⁻¹ᵁ Vc).ι zV).mpr hres_reg, ?_⟩
        have hc1 : coheight z = coheight zV := by
          have h := coheight_eq_of_isOpenImmersion (I_R.blowupToBase ⁻¹ᵁ Vc).ι (x := zV)
          rwa [Scheme.Opens.ι_apply] at h
        have hc2 : coheight (φ zV) = coheight zV := coheight_eq_of_isOpenImmersion φ (x := zV)
        have hc3 : coheight (I_R.blowupToBase z) = coheight (φ zV) :=
          hφz ▸ coheight_eq_of_isOpenImmersion Vc.ι (x := φ zV)
        rw [hc1, ← hc2, ← hc3]
        exact (coheight_le_topologicalKrullDim (I_R.blowupToBase z)).trans hdimU
    refine ⟨⟨fun z ↦ (hpt z).1⟩, ?_⟩
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun z ↦ (hpt z).2
  -- Transport `I_R` from `Spec R` to `U.1` along `eU`, then extend to `X` by schematic closure.
  let I_U : (U.1 : Scheme.{u}).IdealSheafData := I_R.comap eU.inv
  have hIU_supp : (I_U.support : Set U.1) = {⟨x, hxU⟩} := by
    have hcomap_s : (I_U.support : Set U.1) = eU.inv ⁻¹' (I_R.support : Set (Spec R)) :=
      congrArg SetLike.coe (Scheme.IdealSheafData.support_comap I_R eU.inv)
    rw [hcomap_s, hIR_supp]
    refine Set.ext fun y ↦ ?_
    change eU.inv y = px ↔ y = ⟨x, hxU⟩
    constructor
    · intro hy
      have h1 : (eU.inv ≫ eU.hom) y = ⟨x, hxU⟩ :=
        (congrArg (eU.hom : Spec R ⟶ (U.1 : Scheme.{u})) hy).trans hpx_eq
      rwa [Iso.inv_hom_id] at h1
    · rintro rfl; rfl
  have hIU_iso : IsIso (I_R.blowupMap eU.inv) := by
    have hpb := I_R.isPullback_blowupMap_of_flat eU.inv
    exact MorphismProperty.of_isPullback hpb inferInstance
  have hIU_reg : IsRegular I_U.blowup :=
    have : IsRegular I_R.blowup := hIR_reg_dim.1
    IsRegular.of_isOpenImmersion (I_R.blowupMap eU.inv)
  have hIU_dim : topologicalKrullDim I_U.blowup ≤ 2 := by
    have h1 : topologicalKrullDim I_U.blowup = topologicalKrullDim I_R.blowup :=
      IsHomeomorph.topologicalKrullDim_eq _
        (asIso (I_R.blowupMap eU.inv)).hom.homeomorph.isHomeomorph
    exact h1.le.trans hIR_reg_dim.2
  let J : X.IdealSheafData := I_U.map U.1.ι
  have hJ_comap : J.comap U.1.ι = I_U := I_U.comap_map_of_isOpenImmersion U.1.ι
  have hJ_supp : (J.support : Set X) ⊆ {x} := by
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    have hclX : IsClosed ({x} : Set X) :=
      isClosed_singleton_of_notMem_regularLocus_of_isNormal_dim_le_two hdim hx
    refine hclX.closure_subset_iff.mpr (Set.image_subset_iff.mpr fun y hy ↦ ?_)
    rw [hIU_supp] at hy
    exact congrArg Subtype.val hy
  exact ⟨J, hJ_supp, hJ_comap.symm ▸ hIU_reg, hJ_comap.symm ▸ hIU_dim⟩

/-- **Global single-blowup strong resolution of integral normal excellent surfaces**: assuming the
local complete-normal-surface blowup oracle, every integral normal Noetherian excellent scheme `X`
with `topologicalKrullDim X ≤ 2` admits an ideal sheaf `K` with `K.support ⊆ X.regularLocusᶜ`
such that `K.blowupToBase : K.blowup ⟶ X` is a strong resolution of singularities with
`topologicalKrullDim K.blowup ≤ 2`. -/
theorem exists_blowup_strongResolution_of_local_completion
    (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] [IsExcellentScheme X]
    (hdim : topologicalKrullDim X ≤ 2)
    (hloc : LocalCompleteNormalSurfaceBlowupOracle.{u}) :
    ∃ K : X.IdealSheafData,
      (K.support : Set X) ⊆ X.regularLocusᶜ ∧
      IsStrongResolution K.blowupToBase ∧
      topologicalKrullDim K.blowup ≤ 2 := by
  let : DecidableEq X := Classical.decEq _
  have hS_fin : (X.regularLocusᶜ : Set X).Finite :=
    finite_compl_regularLocus_of_isNormal_dim_le_two X hdim
  let S : Finset X := hS_fin.toFinset
  have hmemS : ∀ x : X, x ∈ S ↔ x ∉ X.regularLocus := fun x ↦ by
    simp [S, hS_fin.mem_toFinset]
  -- For each singular point `x ∈ S`, choose an affine open isolating `x` from `S \ {x}`,
  -- and obtain an ideal sheaf `J x` supported in `{x}` whose blowup over `U x` is regular.
  have hpoint : ∀ x : S, ∃ (U : X.affineOpens) (J : X.IdealSheafData),
      x.1 ∈ U.1 ∧ (J.support : Set X) ⊆ {x.1} ∧
      (∀ y : X, y ∈ U.1 → y ≠ x.1 → y ∈ X.regularLocus) ∧
      IsRegular (J.comap U.1.ι).blowup ∧
      topologicalKrullDim (J.comap U.1.ι).blowup ≤ 2 := fun x ↦ by
    have hx_not : x.1 ∉ X.regularLocus := (hmemS x.1).mp x.2
    have hother_closed : IsClosed ((X.regularLocusᶜ \ {x.1} : Set X)) := by
      have hfin : (X.regularLocusᶜ \ {x.1} : Set X).Finite := hS_fin.sdiff
      rw [← Set.biUnion_of_singleton (X.regularLocusᶜ \ {x.1})]
      exact hfin.isClosed_biUnion fun y hy ↦
        isClosed_singleton_of_notMem_regularLocus_of_isNormal_dim_le_two hdim hy.1
    have hopen : IsOpen ((X.regularLocusᶜ \ {x.1} : Set X)ᶜ) := hother_closed.isOpen_compl
    have hx_open : x.1 ∈ (X.regularLocusᶜ \ {x.1} : Set X)ᶜ := by simp
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hU_sub⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx_open hopen
    have hiso : ∀ y : X, y ∈ U → y ≠ x.1 → y ∈ X.regularLocus := fun y hyU hyx ↦ by
      by_contra hy_not
      exact hU_sub hyU ⟨hy_not, hyx⟩
    obtain ⟨J, hJ_supp, hJ_reg, hJ_dim⟩ :=
      exists_idealSheaf_blowup_regular_at_isolated_singular hdim hloc hx_not ⟨U, hU⟩ hxU hiso
    exact ⟨⟨U, hU⟩, J, hxU, hJ_supp, hiso, hJ_reg, hJ_dim⟩
  choose U J hU_mem hJ_supp hU_iso hJ_reg hJ_dim using hpoint
  let K : X.IdealSheafData := ∏ x : S, J x
  have hK_supp : (K.support : Set X) ⊆ X.regularLocusᶜ := by
    rw [Scheme.IdealSheafData.coe_support_prod]
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
    have hyx : y = x.1 := hJ_supp x hx
    exact hyx ▸ (hmemS x.1).mp x.2
  have hreg_disj : Disjoint (⟨X.regularLocus, IsExcellentScheme.isOpen_regularLocus X⟩ : X.Opens).1
      (K.support : Set X) :=
    Set.disjoint_left.mpr fun y hy hK ↦ hK_supp hK hy
  have hiso_reg : IsIso (K.blowupToBase ∣_
      ⟨X.regularLocus, IsExcellentScheme.isOpen_regularLocus X⟩) :=
    K.isIso_blowupToBase_restrict_of_disjoint_support hreg_disj
  have hK_reg_dim : IsRegular K.blowup ∧ topologicalKrullDim K.blowup ≤ 2 := by
    have : IsLocallyNoetherian K.blowup :=
      LocallyOfFiniteType.isLocallyNoetherian K.blowupToBase
    have hpt : ∀ z : K.blowup,
        IsRegularLocalRing (K.blowup.presheaf.stalk z) ∧
          (coheight z : WithBot ℕ∞) ≤ 2 := fun z ↦ by
      by_cases hz : K.blowupToBase z ∈ X.regularLocus
      · let Ureg : X.Opens := ⟨X.regularLocus, IsExcellentScheme.isOpen_regularLocus X⟩
        have hz_pre : z ∈ K.blowupToBase ⁻¹ᵁ Ureg := hz
        let zU : (K.blowupToBase ⁻¹ᵁ Ureg : Scheme.{u}) := ⟨z, hz_pre⟩
        let φ := K.blowupToBase ∣_ Ureg
        have : IsIso φ := hiso_reg
        have hφz : Ureg.ι (φ zU) = K.blowupToBase z := by
          change (φ ≫ Ureg.ι) zU = _
          rw [morphismRestrict_ι]
          rfl
        have htarget : IsRegularLocalRing (Ureg.toScheme.presheaf.stalk (φ zU)) :=
          (isRegularLocalRing_stalk_iff_of_isOpenImmersion Ureg.ι _).mp (hφz.symm ▸ hz)
        have hres : IsRegularLocalRing ((K.blowupToBase ⁻¹ᵁ Ureg).toScheme.presheaf.stalk zU) :=
          (isRegularLocalRing_stalk_iff_of_isOpenImmersion φ zU).mp htarget
        refine ⟨(isRegularLocalRing_stalk_iff_of_isOpenImmersion
          (K.blowupToBase ⁻¹ᵁ Ureg).ι zU).mpr hres, ?_⟩
        have hc1 : coheight z = coheight zU := by
          have h := coheight_eq_of_isOpenImmersion (K.blowupToBase ⁻¹ᵁ Ureg).ι (x := zU)
          rwa [Scheme.Opens.ι_apply] at h
        have hc2 : coheight (φ zU) = coheight zU := coheight_eq_of_isOpenImmersion φ (x := zU)
        have hc3 : coheight (K.blowupToBase z) = coheight (φ zU) :=
          hφz ▸ coheight_eq_of_isOpenImmersion Ureg.ι (x := φ zU)
        rw [hc1, ← hc2, ← hc3]
        exact (coheight_le_topologicalKrullDim (K.blowupToBase z)).trans hdim
      · let x : S := ⟨K.blowupToBase z, (hmemS _).mpr hz⟩
        have hK_comap_Ux : K.comap (U x).1.ι = (J x).comap (U x).1.ι := by
          dsimp only [K]
          rw [Scheme.IdealSheafData.comap_prod,
            ← Finset.mul_prod_erase Finset.univ (fun y : S ↦ (J y).comap (U x).1.ι)
              (Finset.mem_univ x)]
          have hprod_one : ∏ y ∈ Finset.univ.erase x, (J y).comap (U x).1.ι = 1 := by
            refine Finset.prod_eq_one fun y hy ↦ ?_
            have hyx : y.1 ≠ x.1 := fun h ↦ (Finset.ne_of_mem_erase hy) (Subtype.ext h)
            change (J y).comap (U x).1.ι = ⊤
            rw [Scheme.IdealSheafData.comap_eq_top_iff, eq_top_iff]
            intro w _
            change (U x).1.ι w ∉ ((J y).support : Set X)
            intro hJw
            have hwy : (U x).1.ι w = y.1 := hJ_supp y hJw
            have hw_reg : (U x).1.ι w ∈ X.regularLocus := hU_iso x _ w.2 (hwy.symm ▸ hyx)
            exact ((hmemS y.1).mp y.2) (hwy ▸ hw_reg)
          rw [hprod_one, mul_one]
        have hz_range : z ∈ (K.blowupMap (U x).1.ι).opensRange := by
          rw [K.opensRange_blowupMap (U x).1.ι]
          change K.blowupToBase z ∈ (U x).1.ι.opensRange
          rw [Scheme.Opens.opensRange_ι]
          exact hU_mem x
        obtain ⟨w, hw⟩ := hz_range
        have hreg_Ux : IsRegular (K.comap (U x).1.ι).blowup := hK_comap_Ux.symm ▸ hJ_reg x
        have hdim_Ux : topologicalKrullDim (K.comap (U x).1.ι).blowup ≤ 2 :=
          hK_comap_Ux.symm ▸ hJ_dim x
        rw [← hw]
        refine ⟨(isRegularLocalRing_stalk_iff_of_isOpenImmersion (K.blowupMap (U x).1.ι) w).mpr
          inferInstance, ?_⟩
        rw [coheight_eq_of_isOpenImmersion (K.blowupMap (U x).1.ι)]
        exact (coheight_le_topologicalKrullDim w).trans hdim_Ux
    refine ⟨⟨fun z ↦ (hpt z).1⟩, ?_⟩
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun z ↦ (hpt z).2
  have hK_reg : IsRegular K.blowup := hK_reg_dim.1
  have hdense_compl : Dense (K.support.compl : Set X) := by
    have hη_reg : genericPoint X ∈ X.regularLocus := by
      have hcl : closure {genericPoint X} ∈ irreducibleComponents X := by
        rw [genericPoint_spec X, irreducibleComponents_eq_singleton]
        exact Set.mem_singleton _
      have hfield : IsField (X.presheaf.stalk (genericPoint X)) :=
        isField_stalk_of_closure_mem_irreducibleComponents X (genericPoint X) hcl
      have : IsPrincipalIdealRing (X.presheaf.stalk (genericPoint X)) := hfield.isPrincipalIdealRing
      exact Scheme.mem_regularLocus.mpr inferInstance
    have hη_mem : genericPoint X ∈ (K.support.compl : Set X) := fun h ↦ hK_supp h hη_reg
    exact K.support.compl.isOpen.dense ⟨genericPoint X, hη_mem⟩
  have hmod : IsModification K.blowupToBase :=
    K.isModification_blowupToBase_of_isLocallyNoetherian hdense_compl
  have hdesing : IsDesingularization K.blowupToBase := { toIsModification := hmod }
  refine ⟨K, hK_supp, ?_, hK_reg_dim.2⟩
  exact (isStrongResolution_iff_of_isOpen_regularLocus K.blowupToBase
    (IsExcellentScheme.isOpen_regularLocus X)).mpr ⟨hdesing, hiso_reg⟩

end NormalSurfaceGlobal

/-! ### 3. Reduced-to-Integral Disjoint-Union Normalization and Projective Resolution -/

section ReducedToIntegral

private lemma topologicalKrullDim_le_of_isIntegralHom {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsIntegralHom f] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hfyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let V : Y.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU'.preimage f
  let _ : Algebra Γ(X, U) Γ(Y, V) := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, U) Γ(Y, V) := ⟨f.isIntegral_app U hU'⟩
  let yV : (V : Scheme.{u}) := ⟨y, hfyU⟩
  have h1 : (Order.coheight y : WithBot ℕ∞) ≤ topologicalKrullDim (V : Scheme.{u}) := by
    have hc : Order.coheight (V.ι yV) = Order.coheight yV := coheight_eq_of_isOpenImmersion V.ι
    rw [Scheme.Opens.ι_apply] at hc
    exact hc ▸ TauCeti.coheight_le_topologicalKrullDim yV
  have h2 : topologicalKrullDim (V : Scheme.{u}) = ringKrullDim Γ(Y, V) :=
    hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have h3 : ringKrullDim Γ(X, U) = topologicalKrullDim (U : Scheme.{u}) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
      hU'.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  exact h1.trans (h2.le.trans (TauCeti.ringKrullDim_le_of_isIntegral.trans
    (h3.le.trans (Scheme.Opens.ι U).isOpenEmbedding.isInducing.topologicalKrullDim_le)))

/-- Any finite coproduct `Sigma.desc f : (∐ i : ULift (Fin n), F i) ⟶ X` of finite morphisms is
finite. -/
theorem isFinite_sigmaDesc_uliftFin :
    ∀ {n : ℕ} {F : ULift.{u} (Fin n) → Scheme.{u}} {X : Scheme.{u}} (f : ∀ i, F i ⟶ X)
      [∀ i, IsFinite (f i)], IsFinite (Sigma.desc f)
  | 0, F, X, f, _ => by
    have hEmpty : IsEmpty (∐ F : Scheme.{u}) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨⟨i, _⟩, _⟩ := (sigmaMk F).surjective x
      exact Fin.elim0 i.down
    rw [isFinite_iff]
    refine ⟨⟨fun U _ ↦ by
      have : IsEmpty ((Sigma.desc f ⁻¹ᵁ U : (∐ F : Scheme.{u}).Opens) : Scheme.{u}) :=
        ⟨fun x ↦ isEmptyElim x.1⟩
      exact isAffine_of_isEmpty⟩, fun U _ ↦ ?_⟩
    have hbot : Sigma.desc f ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun x _ ↦ isEmptyElim x
    have hsub : Subsingleton Γ(∐ F, Sigma.desc f ⁻¹ᵁ U) := by
      rw [hbot]
      infer_instance
    let : Algebra Γ(X, U) Γ(∐ F, Sigma.desc f ⁻¹ᵁ U) := ((Sigma.desc f).app U).hom.toAlgebra
    exact RingHom.finite_algebraMap.mpr inferInstance
  | n + 1, F, X, f, hf => by
    let F' : ULift.{u} (Fin n) → Scheme.{u} := fun j ↦ F (ULift.up j.down.succ)
    let f' : ∀ j, F' j ⟶ X := fun j ↦ f (ULift.up j.down.succ)
    have : IsFinite (Sigma.desc f') := isFinite_sigmaDesc_uliftFin f'
    let e : (∐ F : Scheme.{u}) ≅ F (ULift.up 0) ⨿ (∐ F' : Scheme.{u}) :=
      { hom := Sigma.desc fun i ↦
          Fin.cases (motive := fun k ↦ F (ULift.up k) ⟶ F (ULift.up 0) ⨿ (∐ F' : Scheme.{u}))
            coprod.inl (fun j ↦ Sigma.ι F' (ULift.up j) ≫ coprod.inr) i.down
        inv := coprod.desc (Sigma.ι F (ULift.up 0))
          (Sigma.desc fun j ↦ Sigma.ι F (ULift.up j.down.succ))
        hom_inv_id := by
          ext ⟨i⟩
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        inv_hom_id := by
          apply coprod.hom_ext
          · simp
          · ext ⟨j⟩; simp }
    have hcomp : e.hom ≫ coprod.desc (f (ULift.up 0)) (Sigma.desc f') = Sigma.desc f := by
      ext ⟨i⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [e, f', Fin.cases_zero, Fin.cases_succ]
    have : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
    have : IsFinite e.hom := inferInstance
    have : IsFinite (coprod.desc (f (ULift.up 0)) (Sigma.desc f')) := inferInstance
    rw [← hcomp]
    infer_instance

/-- Every point in `X.regularLocus` of a Noetherian scheme `X` belongs to a unique irreducible
component of `X`, hence lies in `X.disjointComponentsOpen`. -/
theorem regularLocus_subset_disjointComponentsOpen
    (X : Scheme.{u}) [IsNoetherian X] :
    X.regularLocus ⊆ (X.disjointComponentsOpen : Set X) := by
  intro x hx
  change x ∈ X.disjointComponentsOpen
  rw [X.mem_disjointComponentsOpen_iff]
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.1 := by
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    exact ⟨⟨V, hV⟩, hxV⟩
  let R := Γ(X, U)
  have hNoethR : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let eU : Spec R ≅ (U.1 : Scheme.{u}) := U.2.isoSpec.symm
  let px : PrimeSpectrum R := eU.inv ⟨x, hxU⟩
  have hpx_eq : eU.hom px = ⟨x, hxU⟩ := by
    change (eU.inv ≫ eU.hom) ⟨x, hxU⟩ = ⟨x, hxU⟩
    rw [Iso.inv_hom_id]; rfl
  have hdom : IsDomain (Localization.AtPrime px.asIdeal) := by
    have hregR : IsRegularLocalRing (Localization.AtPrime px.asIdeal) := by
      have hreg_stalk : IsRegularLocalRing ((Spec R).presheaf.stalk px) := by
        have h1 : IsRegularLocalRing (U.1.toScheme.presheaf.stalk ⟨x, hxU⟩) :=
          (isRegularLocalRing_stalk_iff_of_isOpenImmersion U.1.ι ⟨x, hxU⟩).mp hx
        rw [← hpx_eq] at h1
        exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion eU.hom px).mp h1
      exact (isRegularLocalRing_stalk_Spec_iff R px).mp hreg_stalk
    infer_instance
  -- Every irreducible component containing `x` determines a minimal prime of `R` contained in `px`,
  -- and any two such minimal primes coincide because `R_{px}` is a domain.
  obtain ⟨Z₀, hZ₀, hxZ₀⟩ : ∃ Z ∈ irreducibleComponents X, x ∈ Z :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
      mem_irreducibleComponent⟩
  have huniq : ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = Z₀ := fun Z hZ hxZ ↦ by
    have hmin : ∀ W ∈ irreducibleComponents X, x ∈ W →
        ∃ q ∈ minimalPrimes R, (eU.hom ≫ U.1.ι) ⁻¹' W = PrimeSpectrum.zeroLocus (q : Set R) := by
      intro W hW hxW
      have hopen : Topology.IsOpenEmbedding (eU.hom ≫ U.1.ι) := (eU.hom ≫ U.1.ι).isOpenEmbedding
      have hne_inter : (W ∩ Set.range (eU.hom ≫ U.1.ι)).Nonempty :=
        ⟨x, hxW, px, by change U.1.ι (eU.hom px) = x; rw [hpx_eq, Scheme.Opens.ι_apply]⟩
      let S : Set (PrimeSpectrum R) := (eU.hom ≫ U.1.ι) ⁻¹' W
      have hWU_irr : IsIrreducible S := hW.1.preimage hopen hne_inter
      have hWU_cl : IsClosed S :=
        (isClosed_of_mem_irreducibleComponents W hW).preimage (eU.hom ≫ U.1.ι).continuous
      let q : PrimeSpectrum R := hWU_irr.genericPoint
      have hq_cl : PrimeSpectrum.zeroLocus (q.asIdeal : Set R) = S := by
        rw [← PrimeSpectrum.closure_singleton, hWU_irr.closure_genericPoint hWU_cl]
      have hq_min : q.asIdeal ∈ minimalPrimes R := by
        refine ⟨⟨q.isPrime, bot_le⟩, fun r ⟨hr_prime, _⟩ hrq ↦ ?_⟩
        let rpt : PrimeSpectrum R := ⟨r, hr_prime⟩
        have hW_sub : W ⊆ closure {(eU.hom ≫ U.1.ι) rpt} := by
          have hsub_pre : S ⊆ closure ({rpt} : Set (PrimeSpectrum R)) := by
            rw [← hq_cl, PrimeSpectrum.closure_singleton]
            exact PrimeSpectrum.zeroLocus_anti_mono hrq
          have hW_eq : W = closure ((eU.hom ≫ U.1.ι) '' ((eU.hom ≫ U.1.ι) ⁻¹' W)) := by
            rw [Set.image_preimage_eq_inter_range]
            exact le_antisymm
              (subset_closure_inter_of_isPreirreducible_of_isOpen hW.1.2
                hopen.isOpen_range hne_inter)
              (closure_minimal Set.inter_subset_left (isClosed_of_mem_irreducibleComponents W hW))
          rw [hW_eq]
          refine closure_minimal ?_ isClosed_closure
          rintro _ ⟨a, ha, rfl⟩
          have hmem : (eU.hom ≫ U.1.ι) a ∈
              (eU.hom ≫ U.1.ι) '' closure ({rpt} : Set (PrimeSpectrum R)) :=
            ⟨a, hsub_pre ha, rfl⟩
          have hcl := image_closure_subset_closure_image (eU.hom ≫ U.1.ι).continuous hmem
          have himg : (eU.hom ≫ U.1.ι) '' ({rpt} : Set (Spec R)) = {(eU.hom ≫ U.1.ι) rpt} :=
            Set.image_singleton
          exact himg ▸ hcl
        have hcl_irr : IsIrreducible (closure {(eU.hom ≫ U.1.ι) rpt}) :=
          isIrreducible_singleton.closure
        have hW_eq_cl : W = closure {(eU.hom ≫ U.1.ι) rpt} :=
          le_antisymm hW_sub (hW.2 hcl_irr hW_sub)
        have hrpt_mem : rpt ∈ S := by
          change (eU.hom ≫ U.1.ι) rpt ∈ W
          rw [hW_eq_cl]
          exact subset_closure (Set.mem_singleton _)
        rw [← hq_cl] at hrpt_mem
        exact hrpt_mem
      exact ⟨q.asIdeal, hq_min, hq_cl.symm⟩
    obtain ⟨q₀, hq₀_min, hq₀_eq⟩ := hmin Z₀ hZ₀ hxZ₀
    obtain ⟨q, hq_min, hq_eq⟩ := hmin Z hZ hxZ
    have hpx_q₀ : q₀ ≤ px.asIdeal := by
      have : px ∈ PrimeSpectrum.zeroLocus (q₀ : Set R) := by
        rw [← hq₀_eq]
        change U.1.ι (eU.hom px) ∈ Z₀
        rw [hpx_eq]; exact hxZ₀
      exact this
    have hpx_q : q ≤ px.asIdeal := by
      have : px ∈ PrimeSpectrum.zeroLocus (q : Set R) := by
        rw [← hq_eq]
        change U.1.ι (eU.hom px) ∈ Z
        rw [hpx_eq]; exact hxZ
      exact this
    have hq_eq_q₀ : q = q₀ := by
      have hdisj₀ : Disjoint (px.asIdeal.primeCompl : Set R) (q₀ : Set R) :=
        Set.disjoint_left.mpr fun a ha hq₀a ↦ ha (hpx_q₀ hq₀a)
      have hdisj : Disjoint (px.asIdeal.primeCompl : Set R) (q : Set R) :=
        Set.disjoint_left.mpr fun a ha hqa ↦ ha (hpx_q hqa)
      have hcomap₀ : (q₀.map (algebraMap R (Localization.AtPrime px.asIdeal))).comap
          (algebraMap R (Localization.AtPrime px.asIdeal)) = q₀ :=
        IsLocalization.under_map_of_isPrime_disjoint px.asIdeal.primeCompl _ hq₀_min.1.1 hdisj₀
      have hcomap : (q.map (algebraMap R (Localization.AtPrime px.asIdeal))).comap
          (algebraMap R (Localization.AtPrime px.asIdeal)) = q :=
        IsLocalization.under_map_of_isPrime_disjoint px.asIdeal.primeCompl _ hq_min.1.1 hdisj
      have hmap₀_min : q₀.map (algebraMap R (Localization.AtPrime px.asIdeal)) ∈
          minimalPrimes (Localization.AtPrime px.asIdeal) := by
        change q₀.map _ ∈ (⊥ : Ideal (Localization.AtPrime px.asIdeal)).minimalPrimes
        rw [show (⊥ : Ideal (Localization.AtPrime px.asIdeal)) =
            (⊥ : Ideal R).map (algebraMap R (Localization.AtPrime px.asIdeal)) by simp,
          IsLocalization.minimalPrimes_map px.asIdeal.primeCompl _ ⊥]
        change Ideal.comap (algebraMap R _) (q₀.map _) ∈ minimalPrimes R
        rwa [hcomap₀]
      have hmap_min : q.map (algebraMap R (Localization.AtPrime px.asIdeal)) ∈
          minimalPrimes (Localization.AtPrime px.asIdeal) := by
        change q.map _ ∈ (⊥ : Ideal (Localization.AtPrime px.asIdeal)).minimalPrimes
        rw [show (⊥ : Ideal (Localization.AtPrime px.asIdeal)) =
            (⊥ : Ideal R).map (algebraMap R (Localization.AtPrime px.asIdeal)) by simp,
          IsLocalization.minimalPrimes_map px.asIdeal.primeCompl _ ⊥]
        change Ideal.comap (algebraMap R _) (q.map _) ∈ minimalPrimes R
        rwa [hcomap]
      have hbot₀ : q₀.map (algebraMap R (Localization.AtPrime px.asIdeal)) = ⊥ :=
        Set.mem_singleton_iff.mp
          (IsDomain.minimalPrimes_eq_singleton_bot (Localization.AtPrime px.asIdeal) ▸ hmap₀_min)
      have hbot : q.map (algebraMap R (Localization.AtPrime px.asIdeal)) = ⊥ :=
        Set.mem_singleton_iff.mp
          (IsDomain.minimalPrimes_eq_singleton_bot (Localization.AtPrime px.asIdeal) ▸ hmap_min)
      rw [← hcomap, ← hcomap₀, hbot, hbot₀]
    have hpre_eq : (eU.hom ≫ U.1.ι) ⁻¹' Z = (eU.hom ≫ U.1.ι) ⁻¹' Z₀ := by
      rw [hq_eq, hq₀_eq, hq_eq_q₀]
    have hZ_cl : ∀ W ∈ irreducibleComponents X, x ∈ W →
        W = closure ((eU.hom ≫ U.1.ι) '' ((eU.hom ≫ U.1.ι) ⁻¹' W)) := fun W hW hxW ↦ by
      rw [Set.image_preimage_eq_inter_range]
      refine le_antisymm
        (subset_closure_inter_of_isPreirreducible_of_isOpen hW.1.2
          (eU.hom ≫ U.1.ι).isOpenEmbedding.isOpen_range
          ⟨x, hxW, px, by change U.1.ι (eU.hom px) = x; rw [hpx_eq, Scheme.Opens.ι_apply]⟩)
        (closure_minimal Set.inter_subset_left (isClosed_of_mem_irreducibleComponents W hW))
    rw [hZ_cl Z hZ hxZ, hZ_cl Z₀ hZ₀ hxZ₀, hpre_eq]
  refine ⟨Z₀, hZ₀, ?_⟩
  change x ∈ (⋃₀ (irreducibleComponents X \ {Z₀}))ᶜ
  rintro ⟨W, ⟨hW, hne⟩, hxW⟩
  exact hne (huniq W hW hxW)

/-- On a Noetherian scheme `X`, restricting `X.irreducibleComponentι Z hZ` to
`X.irreducibleComponentOpen Z` is an isomorphism. -/
private theorem isIso_irreducibleComponentι_restrict
    (X : Scheme.{u}) [IsNoetherian X] (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    IsIso (X.irreducibleComponentι Z hZ ∣_ X.irreducibleComponentOpen Z) := by
  let U : X.Opens := X.irreducibleComponentOpen Z
  let I : X.IdealSheafData := X.irreducibleComponentIdeal Z hZ
  have hmap_bot : (⊥ : U.toScheme.IdealSheafData).map U.ι = U.ι.ker := by
    change ((⊥ : U.toScheme.IdealSheafData).subschemeι ≫ U.ι).ker = U.ι.ker
    have : IsIso (⊥ : U.toScheme.IdealSheafData).subschemeι :=
      (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
    exact Scheme.Hom.ker_comp_of_isIso _ _
  have hcomap : I.comap U.ι = ⊥ := by
    dsimp only [I]
    rw [X.irreducibleComponentIdeal_def Z hZ, ← hmap_bot]
    exact Scheme.IdealSheafData.comap_map_of_isOpenImmersion _ U.ι
  have hbot : IsIso (I.comap U.ι).subschemeι := by
    rw [hcomap]
    exact (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
  let e : (I.comap U.ι).subscheme ≅ (I.subschemeι ⁻¹ᵁ U : Scheme.{u}) :=
    I.comapIso U.ι ≪≫ (isPullback_morphismRestrict I.subschemeι U).isoPullback.symm
  have hfac : e.hom ≫ (I.subschemeι ∣_ U) = (I.comap U.ι).subschemeι := by
    apply (IsOpenImmersion.mono U.ι).right_cancellation
    simp [e]
  have hfac' : (I.subschemeι ∣_ U) = e.inv ≫ (I.comap U.ι).subschemeι :=
    (Iso.eq_inv_comp e).mpr hfac
  change IsIso (I.subschemeι ∣_ U)
  rw [hfac']
  infer_instance

/-- **Reduced-to-Integral Disjoint-Union Resolution**: assuming the local complete-normal-surface
blowup oracle, every reduced separated Noetherian excellent Nagata scheme `X` with
`topologicalKrullDim X ≤ 2` admits a finite morphism `ν : X̃ ⟶ X` from a Noetherian separated
Nagata scheme `X̃` and an ideal sheaf `K : X̃.IdealSheafData` supported at finitely many closed
points with dense complement such that `K.blowupToBase ≫ ν` is a projective strong resolution of
`X` with `topologicalKrullDim K.blowup ≤ 2`. -/
theorem exists_finite_modification_blowup_strongResolution
    (X : Scheme.{u}) [IsReduced X] [X.IsSeparated] [IsNoetherian X]
    [IsExcellentScheme X] [IsNagataScheme X] (hdim : topologicalKrullDim X ≤ 2)
    (hloc : LocalCompleteNormalSurfaceBlowupOracle.{u}) :
    ∃ (Xtilde : Scheme.{u}) (ν : Xtilde ⟶ X) (K : Xtilde.IdealSheafData),
      IsFinite ν ∧ IsNoetherian Xtilde ∧ Xtilde.IsSeparated ∧ IsNagataScheme Xtilde ∧
      Dense (K.support.compl : Set Xtilde) ∧
      (K.support : Set Xtilde).Finite ∧
      (∀ s ∈ (K.support : Set Xtilde), IsClosed ({s} : Set Xtilde)) ∧
      topologicalKrullDim K.blowup ≤ 2 ∧
      IsStrongResolution (K.blowupToBase ≫ ν) ∧
      IsProjective (K.blowupToBase ≫ ν) := by
  let : DecidableEq (Set X) := Classical.decEq _
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  let n : ℕ := hfin.toFinset.card
  let eComp : ULift.{u} (Fin n) ≃ irreducibleComponents X :=
    Equiv.ulift.trans ((Finset.equivFinOfCardEq rfl).symm.trans
      (Equiv.subtypeEquivRight fun Z ↦ hfin.mem_toFinset))
  let Z : ULift.{u} (Fin n) → Set X := fun i ↦ (eComp i).1
  have hZ : ∀ i, Z i ∈ irreducibleComponents X := fun i ↦ (eComp i).2
  let Xi : ULift.{u} (Fin n) → Scheme.{u} := fun i ↦ X.irreducibleComponent (Z i) (hZ i)
  let ιi : ∀ i, Xi i ⟶ X := fun i ↦ X.irreducibleComponentι (Z i) (hZ i)
  have hXi_int : ∀ i, IsIntegral (Xi i) := fun i ↦
    X.isIntegral_irreducibleComponent_of_isReduced (Z i) (hZ i)
  have hXi_nag : ∀ i, IsNagataScheme (Xi i) := fun i ↦
    IsNagataScheme.of_isClosedImmersion (ιi i)
  have hXi_exc : ∀ i, IsExcellentScheme (Xi i) := fun i ↦
    IsExcellentScheme.of_isFinite (ιi i)
  have hXi_noeth : ∀ i, IsNoetherian (Xi i) := fun i ↦
    isNoetherian_of_finiteType (ιi i)
  have hXi_dim : ∀ i, topologicalKrullDim (Xi i) ≤ 2 := fun i ↦
    (topologicalKrullDim_le_of_isIntegralHom (ιi i)).trans hdim
  let Xti : ULift.{u} (Fin n) → Scheme.{u} := fun i ↦ (Xi i).normalization
  let νi : ∀ i, Xti i ⟶ X := fun i ↦ (Xi i).fromNormalization ≫ ιi i
  have hfrom_fin : ∀ i, IsFinite (Xi i).fromNormalization := fun i ↦ inferInstance
  have hνi_fin : ∀ i, IsFinite (νi i) := fun i ↦ inferInstance
  have hXti_int : ∀ i, IsIntegral (Xti i) := fun i ↦ inferInstance
  have hXti_norm : ∀ i, IsNormalScheme (Xti i) := fun i ↦ inferInstance
  have hXti_exc : ∀ i, IsExcellentScheme (Xti i) := fun i ↦
    IsExcellentScheme.of_isFinite (Xi i).fromNormalization
  have hXti_noeth : ∀ i, IsNoetherian (Xti i) := fun i ↦
    isNoetherian_of_finiteType (Xi i).fromNormalization
  have hXti_dim : ∀ i, topologicalKrullDim (Xti i) ≤ 2 := fun i ↦
    (topologicalKrullDim_le_of_isIntegralHom (Xi i).fromNormalization).trans (hXi_dim i)
  -- Resolve each integral normal excellent component `Xti i` by a single blowup `Ki i`.
  have hres_i : ∀ i, ∃ Ki : (Xti i).IdealSheafData,
      (Ki.support : Set (Xti i)) ⊆ (Xti i).regularLocusᶜ ∧
      IsStrongResolution Ki.blowupToBase ∧
      topologicalKrullDim Ki.blowup ≤ 2 := fun i ↦
    exists_blowup_strongResolution_of_local_completion (Xti i) (hXti_dim i) hloc
  choose Ki hKi_supp hKi_sr hKi_dim using hres_i
  -- Assemble `Xtilde := ∐ Xti`, `ν := Sigma.desc νi`, and `K := ∏ i, (Ki i).map (Sigma.ι Xti i)`.
  let Xtilde : Scheme.{u} := ∐ Xti
  let ν : Xtilde ⟶ X := Sigma.desc νi
  have hν_fin : IsFinite ν := isFinite_sigmaDesc_uliftFin νi
  have hXt_noeth : IsNoetherian Xtilde := isNoetherian_of_finiteType ν
  have hXt_nag : IsNagataScheme Xtilde := IsNagataScheme.of_isFinite ν
  have hXt_sep : Xtilde.IsSeparated := by
    have hterm : terminal.from Xtilde = ν ≫ terminal.from X := Subsingleton.elim _ _
    exact ⟨hterm ▸ inferInstance⟩
  let σi : ∀ i, Xti i ⟶ Xtilde := fun i ↦ Sigma.ι Xti i
  have hσi_open : ∀ i, IsOpenImmersion (σi i) := fun i ↦ inferInstance
  have hσi_qc : ∀ i, QuasiCompact (σi i) := fun i ↦ by
    have : IsNoetherian (Xti i) := hXti_noeth i
    infer_instance
  have hσ_disj : ∀ {i j : ULift.{u} (Fin n)}, i ≠ j →
      Disjoint (Set.range (σi i)) (Set.range (σi j)) := fun {i j} hij ↦ by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hmk : (sigmaMk Xti) ⟨i, a⟩ = (sigmaMk Xti) ⟨j, b⟩ := by
      simpa [sigmaMk_mk] using hb.symm
    exact hij (congrArg Sigma.fst ((sigmaMk Xti).injective hmk))
  have hσ_isClosed_image : ∀ (i : ULift.{u} (Fin n)) {S : Set (Xti i)}, IsClosed S →
      IsClosed ((σi i) '' S) := fun i {S} hS ↦ by
    have hcompl : ((σi i) '' S)ᶜ =
        (σi i) '' Sᶜ ∪ ⋃ (j : ULift.{u} (Fin n)) (_ : j ≠ i), Set.range (σi j) := by
      refine Set.ext fun w ↦ ?_
      obtain ⟨⟨k, a⟩, rfl⟩ := (sigmaMk Xti).surjective w
      simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_union, Set.mem_iUnion,
        Set.mem_range, sigmaMk_mk]
      by_cases hki : k = i
      · subst hki
        constructor
        · intro h
          left
          refine ⟨a, fun ha ↦ h ⟨a, ha, rfl⟩, rfl⟩
        · rintro (⟨b, hb, hba⟩ | ⟨j, hji, b, hba⟩)
          · rintro ⟨c, hc, hca⟩
            have hac : a = c := (σi k).isOpenEmbedding.injective hca.symm
            have hab : a = b := (σi k).isOpenEmbedding.injective hba.symm
            exact hb (hab ▸ hac ▸ hc)
          · exact (Set.disjoint_left.mp (hσ_disj hji) ⟨b, rfl⟩ ⟨a, hba.symm⟩).elim
      · constructor
        · intro _
          right
          exact ⟨k, hki, a, rfl⟩
        · intro _ ⟨b, _, hba⟩
          exact Set.disjoint_left.mp (hσ_disj hki) ⟨a, rfl⟩ ⟨b, hba⟩
    rw [← isOpen_compl_iff, hcompl]
    refine ((σi i).isOpenEmbedding.isOpenMap _ hS.isOpen_compl).union ?_
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (σi j).isOpenEmbedding.isOpen_range
  let K : Xtilde.IdealSheafData := ∏ i : ULift.{u} (Fin n), (Ki i).map (σi i)
  have hK_comap : ∀ i : ULift.{u} (Fin n), K.comap (σi i) = Ki i := fun i ↦ by
    dsimp only [K]
    rw [Scheme.IdealSheafData.comap_prod,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((Ki j).map (σi j)).comap (σi i))
        (Finset.mem_univ i)]
    rw [(Ki i).comap_map_of_isOpenImmersion (σi i)]
    have hprod_one : ∏ j ∈ Finset.univ.erase i, ((Ki j).map (σi j)).comap (σi i) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      change ((Ki j).map (σi j)).comap (σi i) = ⊤
      rw [Scheme.IdealSheafData.comap_eq_top_iff, eq_top_iff]
      intro w _
      change σi i w ∉ (((Ki j).map (σi j)).support : Set Xtilde)
      rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure,
        (hσ_isClosed_image j (Ki j).support.isClosed).closure_eq]
      rintro ⟨b, _, hbw⟩
      exact Set.disjoint_left.mp (hσ_disj hji) ⟨b, rfl⟩ ⟨w, hbw.symm⟩
    rw [hprod_one, mul_one]
  -- Regularity and Krull dimension `≤ 2` of `K.blowup`: covered by the opens `(Ki i).blowup`.
  have hK_reg_dim : IsRegular K.blowup ∧ topologicalKrullDim K.blowup ≤ 2 := by
    have : IsLocallyNoetherian K.blowup :=
      LocallyOfFiniteType.isLocallyNoetherian K.blowupToBase
    have hpt : ∀ z : K.blowup,
        IsRegularLocalRing (K.blowup.presheaf.stalk z) ∧
          (coheight z : WithBot ℕ∞) ≤ 2 := fun z ↦ by
      obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk Xti).surjective (K.blowupToBase z)
      have hmem_range : K.blowupToBase z ∈ (σi i).opensRange := by
        refine ⟨y, ?_⟩
        simpa [sigmaMk_mk] using hy
      have hz_range : z ∈ (K.blowupMap (σi i)).opensRange := by
        rw [K.opensRange_blowupMap (σi i)]
        exact hmem_range
      obtain ⟨w, hw⟩ := hz_range
      have hreg_i : IsRegular (K.comap (σi i)).blowup := by
        rw [hK_comap i]
        exact (hKi_sr i).isRegular_source
      have hdim_i : topologicalKrullDim (K.comap (σi i)).blowup ≤ 2 := by
        rw [hK_comap i]
        exact hKi_dim i
      rw [← hw]
      refine ⟨(isRegularLocalRing_stalk_iff_of_isOpenImmersion (K.blowupMap (σi i)) w).mpr
        inferInstance, ?_⟩
      rw [coheight_eq_of_isOpenImmersion (K.blowupMap (σi i))]
      exact (coheight_le_topologicalKrullDim w).trans hdim_i
    refine ⟨⟨fun z ↦ (hpt z).1⟩, ?_⟩
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun z ↦ (hpt z).2
  have hK_reg : IsRegular K.blowup := hK_reg_dim.1
  -- `K.support` is a finite set of closed points disjoint from `Xtilde.regularLocus`.
  have hK_supp_eq : (K.support : Set Xtilde) =
      ⋃ i : ULift.{u} (Fin n), (σi i) '' ((Ki i).support : Set (Xti i)) := by
    rw [Scheme.IdealSheafData.coe_support_prod]
    refine Set.iUnion_congr fun i ↦ ?_
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure,
      (hσ_isClosed_image i (Ki i).support.isClosed).closure_eq]
  have hK_supp_fin : (K.support : Set Xtilde).Finite := by
    rw [hK_supp_eq]
    refine Set.finite_iUnion fun i ↦ ?_
    have hfin_i : ((Ki i).support : Set (Xti i)).Finite :=
      (finite_compl_regularLocus_of_isNormal_dim_le_two (Xti i) (hXti_dim i)).subset (hKi_supp i)
    exact hfin_i.image (σi i)
  have hK_supp_closed : ∀ s ∈ (K.support : Set Xtilde), IsClosed ({s} : Set Xtilde) := by
    intro s hs
    rw [hK_supp_eq] at hs
    rcases Set.mem_iUnion.mp hs with ⟨i, a, ha, rfl⟩
    have ha_closed : IsClosed ({a} : Set (Xti i)) :=
      isClosed_singleton_of_notMem_regularLocus_of_isNormal_dim_le_two (hXti_dim i) (hKi_supp i ha)
    simpa [Set.image_singleton] using hσ_isClosed_image i ha_closed
  have hK_supp_sub : (K.support : Set Xtilde) ⊆ Xtilde.regularLocusᶜ := by
    rw [hK_supp_eq]
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, a, ha, rfl⟩
    intro hreg
    have ha_reg : a ∈ (Xti i).regularLocus :=
      (isRegularLocalRing_stalk_iff_of_isOpenImmersion (σi i) a).mp hreg
    exact hKi_supp i ha ha_reg
  have hdense_K : Dense (K.support.compl : Set Xtilde) := by
    rw [dense_iff_inter_open]
    intro V hV ⟨w, hwV⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := (sigmaMk Xti).surjective w
    have hpre_open : IsOpen ((σi i) ⁻¹' V) := hV.preimage (σi i).continuous
    have hpre_ne : ((σi i) ⁻¹' V).Nonempty := ⟨a, by simpa [sigmaMk_mk] using hwV⟩
    have hη_mem : genericPoint (Xti i) ∈ (σi i) ⁻¹' V :=
      ((genericPoint_spec (Xti i)).mem_open_set_iff hpre_open).mpr (by simpa using hpre_ne)
    have hη_reg : genericPoint (Xti i) ∈ (Xti i).regularLocus := by
      have hcl : closure {genericPoint (Xti i)} ∈ irreducibleComponents (Xti i) := by
        rw [genericPoint_spec (Xti i), irreducibleComponents_eq_singleton]
        exact Set.mem_singleton _
      have hfield : IsField ((Xti i).presheaf.stalk (genericPoint (Xti i))) :=
        isField_stalk_of_closure_mem_irreducibleComponents (Xti i) (genericPoint (Xti i)) hcl
      have : IsPrincipalIdealRing ((Xti i).presheaf.stalk (genericPoint (Xti i))) :=
        hfield.isPrincipalIdealRing
      exact Scheme.mem_regularLocus.mpr inferInstance
    refine ⟨σi i (genericPoint (Xti i)), hη_mem, fun hK ↦ hK_supp_sub hK ?_⟩
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion (σi i) _).mpr hη_reg
  -- Over `Ureg := X.regularLocus`, both `ν` and `K.blowupToBase` restrict to isomorphisms.
  let Ureg : X.Opens := ⟨X.regularLocus, IsExcellentScheme.isOpen_regularLocus X⟩
  have hν_iso_Ureg : IsIso (ν ∣_ Ureg) := by
    let Wi : ULift.{u} (Fin n) → Ureg.toScheme.Opens :=
      fun i ↦ Ureg.ι ⁻¹ᵁ X.irreducibleComponentOpen (Z i)
    have hWi_cover : ⨆ i, Wi i = ⊤ := by
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      obtain ⟨W, hW, hxW⟩ :=
        (X.mem_disjointComponentsOpen_iff).mp (regularLocus_subset_disjointComponentsOpen X hx)
      let i : ULift.{u} (Fin n) := eComp.symm ⟨W, hW⟩
      have hZi : Z i = W := congrArg Subtype.val (eComp.apply_symm_apply ⟨W, hW⟩)
      refine Opens.mem_iSup.mpr ⟨i, ?_⟩
      change x ∈ X.irreducibleComponentOpen (Z i)
      rwa [hZi]
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) Wi hWi_cover]
    intro i
    refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict ν Ureg (Wi i))).mpr ?_
    refine (MorphismProperty.isomorphisms.iff _).mpr ?_
    let Vi : X.Opens := Ureg ⊓ X.irreducibleComponentOpen (Z i)
    have hVi_eq : Ureg.ι ''ᵁ Wi i = Vi := by
      ext x
      change (∃ y : Ureg, y.1 ∈ X.irreducibleComponentOpen (Z i) ∧ y.1 = x) ↔
        x ∈ Ureg ∧ x ∈ X.irreducibleComponentOpen (Z i)
      constructor
      · rintro ⟨⟨y, hyU⟩, hyO, rfl⟩
        exact ⟨hyU, hyO⟩
      · rintro ⟨hxU, hxO⟩
        exact ⟨⟨x, hxU⟩, hxO, rfl⟩
    -- Show `ν ∣_ Vi` is an isomorphism by comparing with `νi i ∣_ Vi`.
    have hνi_iso : IsIso (νi i ∣_ Vi) := by
      have hιi_iso : IsIso (ιi i ∣_ Vi) := by
        have hle : Vi ≤ X.irreducibleComponentOpen (Z i) := inf_le_right
        have hres : IsIso (ιi i ∣_ X.irreducibleComponentOpen (Z i)) :=
          isIso_irreducibleComponentι_restrict X (Z i) (hZ i)
        exact (ιi i).le_maxIsoOpen_iff.mp (hle.trans ((ιi i).le_maxIsoOpen_iff.mpr hres))
      have hXi_Vi_reg : IsRegular ((ιi i ⁻¹ᵁ Vi : (Xi i).Opens) : Scheme.{u}) := by
        have hVi_reg : IsRegular (Vi : Scheme.{u}) :=
          (X.isRegular_opens_iff_subset_regularLocus Vi).mpr inf_le_left
        exact IsRegular.of_isOpenImmersion (ιi i ∣_ Vi)
      have hfrom_iso : IsIso ((Xi i).fromNormalization ∣_ (ιi i ⁻¹ᵁ Vi)) :=
        ((Xi i).isIso_morphismRestrict_fromNormalization_iff_isNormalScheme _).mpr inferInstance
      dsimp only [νi]
      rw [morphismRestrict_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hfrom_iso hιi_iso
    -- Over `Vi`, `ν ⁻¹ᵁ Vi` lands entirely inside the `i`-th summand `σi i`.
    have hpre_sub : ν ⁻¹ᵁ Vi ≤ (σi i).opensRange := by
      intro w hw
      obtain ⟨⟨j, a⟩, rfl⟩ := (sigmaMk Xti).surjective w
      rw [sigmaMk_mk] at hw ⊢
      by_cases hji : j = i
      · subst hji; exact ⟨a, rfl⟩
      · exfalso
        have hmem_Zj : ν (σi j a) ∈ Z j := by
          change (σi j ≫ ν) a ∈ Z j
          rw [show σi j ≫ ν = νi j from Sigma.ι_comp_desc νi j]
          have hrange : Set.range (ιi j) = Z j := by
            change Set.range (X.irreducibleComponentIdeal (Z j) (hZ j)).subschemeι = Z j
            rw [Scheme.IdealSheafData.range_subschemeι]
            exact X.coe_support_irreducibleComponentIdeal (Z j) (hZ j)
          exact hrange ▸ ⟨(Xi j).fromNormalization a, rfl⟩
        have hmem_open : ν (σi j a) ∈ X.irreducibleComponentOpen (Z i) := hw.2
        have hne_Z : Z j ≠ Z i := fun h ↦ hji (eComp.injective (Subtype.ext h))
        exact hmem_open ⟨Z j, ⟨hZ j, hne_Z⟩, hmem_Zj⟩
    have hσi_pre : σi i ⁻¹ᵁ (ν ⁻¹ᵁ Vi) = νi i ⁻¹ᵁ Vi := by
      rw [← Scheme.Hom.comp_preimage, show σi i ≫ ν = νi i from Sigma.ι_comp_desc νi i]
    have hσi_res_iso : IsIso ((σi i) ∣_ (ν ⁻¹ᵁ Vi)) := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ ?_
      rw [eq_top_iff]
      rintro ⟨w, hw⟩ _
      obtain ⟨a, ha⟩ := hpre_sub hw
      have ha_mem : a ∈ σi i ⁻¹ᵁ (ν ⁻¹ᵁ Vi) := by
        change σi i a ∈ ν ⁻¹ᵁ Vi
        rwa [ha]
      refine ⟨⟨a, ha_mem⟩, Subtype.ext ?_⟩
      have h1 : (ν ⁻¹ᵁ Vi).ι (((σi i) ∣_ (ν ⁻¹ᵁ Vi)) ⟨a, ha_mem⟩) = σi i a := by
        change (((σi i) ∣_ (ν ⁻¹ᵁ Vi)) ≫ (ν ⁻¹ᵁ Vi).ι) ⟨a, ha_mem⟩ = _
        rw [morphismRestrict_ι]
        rfl
      exact h1.trans ha
    have hcomp_res : ((σi i) ∣_ (ν ⁻¹ᵁ Vi)) ≫ (ν ∣_ Vi) =
        eqToHom (by rw [hσi_pre]) ≫ (νi i ∣_ Vi) := by
      apply (IsOpenImmersion.mono Vi.ι).right_cancellation
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc,
        show σi i ≫ ν = νi i from Sigma.ι_comp_desc νi i, Category.assoc, morphismRestrict_ι,
        ← Category.assoc]
      have heq : ∀ {U₁ U₂ : (Xti i).Opens} (h : U₁ = U₂),
          eqToHom (congrArg Scheme.Opens.toScheme h) ≫ U₂.ι = U₁.ι := by
        rintro _ _ rfl
        exact Category.id_comp _
      exact congrArg (· ≫ νi i) (heq hσi_pre).symm
    have hres_Vi : IsIso (ν ∣_ Vi) := by
      have h1 : IsIso (((σi i) ∣_ (ν ⁻¹ᵁ Vi)) ≫ (ν ∣_ Vi)) := by
        rw [hcomp_res]; infer_instance
      exact IsIso.of_isIso_comp_left ((σi i) ∣_ (ν ⁻¹ᵁ Vi)) (ν ∣_ Vi)
    exact hVi_eq.symm ▸ hres_Vi
  have hK_iso_Ureg : IsIso (K.blowupToBase ∣_ (ν ⁻¹ᵁ Ureg)) := by
    have hpre_reg : (ν ⁻¹ᵁ Ureg : Set Xtilde) ⊆ Xtilde.regularLocus := by
      have : IsRegular (Ureg : Scheme.{u}) :=
        (X.isRegular_opens_iff_subset_regularLocus Ureg).mpr subset_rfl
      have : IsRegular ((ν ⁻¹ᵁ Ureg : Xtilde.Opens) : Scheme.{u}) :=
        IsRegular.of_isOpenImmersion (ν ∣_ Ureg)
      exact (Xtilde.isRegular_opens_iff_subset_regularLocus _).mp inferInstance
    refine K.isIso_blowupToBase_restrict_of_disjoint_support ?_
    exact Set.disjoint_left.mpr fun w hw hK ↦ hK_supp_sub hK (hpre_reg hw)
  have hf_iso_Ureg : IsIso ((K.blowupToBase ≫ ν) ∣_ Ureg) := by
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hK_iso_Ureg hν_iso_Ureg
  -- Density of `Ureg` in `X` and `(K.blowupToBase ≫ ν) ⁻¹ᵁ Ureg` in `K.blowup`.
  have hdense_Ureg : Dense (Ureg : Set X) := by
    rw [dense_iff_inter_open]
    intro V hV ⟨x, hxV⟩
    obtain ⟨W, hW, hxW⟩ : ∃ W ∈ irreducibleComponents X, x ∈ W :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
        mem_irreducibleComponent⟩
    let η : X := hW.1.genericPoint
    have hη_cl : closure {η} = W :=
      hW.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
    have hηV : η ∈ V := by
      have hne : (W ∩ V).Nonempty := ⟨x, hxW, hxV⟩
      have hη_gen : IsGenericPoint η W :=
        hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
      exact (hη_gen.mem_open_set_iff hV).mpr hne
    have hη_reg : η ∈ X.regularLocus := by
      have hfield : IsField (X.presheaf.stalk η) :=
        isField_stalk_of_closure_mem_irreducibleComponents X η (hη_cl.symm ▸ hW)
      have : IsDomain (X.presheaf.stalk η) := hfield.isDomain
      have : IsPrincipalIdealRing (X.presheaf.stalk η) := hfield.isPrincipalIdealRing
      exact Scheme.mem_regularLocus.mpr inferInstance
    exact ⟨η, hηV, hη_reg⟩
  have hdense_ν_pre : Dense ((ν ⁻¹ᵁ Ureg : Xtilde.Opens) : Set Xtilde) := by
    rw [dense_iff_inter_open]
    intro V hV ⟨w, hwV⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := (sigmaMk Xti).surjective w
    have hpre_open : IsOpen ((σi i) ⁻¹' V) := hV.preimage (σi i).continuous
    have hpre_ne : ((σi i) ⁻¹' V).Nonempty := ⟨a, by simpa [sigmaMk_mk] using hwV⟩
    have hη_in : genericPoint (Xti i) ∈ (σi i) ⁻¹' V :=
      ((genericPoint_spec (Xti i)).mem_open_set_iff hpre_open).mpr (by simpa using hpre_ne)
    -- `ν (σi i (genericPoint (Xti i)))` is the generic point of `Z i`, hence in `X.regularLocus`.
    have hη_img : ν (σi i (genericPoint (Xti i))) ∈ X.regularLocus := by
      have hgen_Xi : (Xi i).fromNormalization (genericPoint (Xti i)) = genericPoint (Xi i) := by
        have hdom : IsDominant (Xi i).fromNormalization := inferInstance
        have himg : IsGenericPoint ((Xi i).fromNormalization (genericPoint (Xti i)))
            (closure ((Xi i).fromNormalization '' Set.univ)) :=
          (genericPoint_spec (Xti i)).image (Xi i).fromNormalization.continuous
        rw [Set.image_univ, hdom.denseRange.closure_eq] at himg
        exact himg.eq (genericPoint_spec (Xi i))
      have hgen_X : ιi i (genericPoint (Xi i)) = (hZ i).1.genericPoint := by
        have hspec : IsGenericPoint (ιi i (genericPoint (Xi i))) (Z i) := by
          have hrange : Set.range (ιi i) = Z i := by
            change Set.range (X.irreducibleComponentIdeal (Z i) (hZ i)).subschemeι = Z i
            rw [Scheme.IdealSheafData.range_subschemeι]
            exact X.coe_support_irreducibleComponentIdeal (Z i) (hZ i)
          have himg : IsGenericPoint (ιi i (genericPoint (Xi i)))
              (closure (ιi i '' Set.univ)) :=
            (genericPoint_spec (Xi i)).image (ιi i).continuous
          rw [Set.image_univ, hrange,
            (isClosed_of_mem_irreducibleComponents (Z i) (hZ i)).closure_eq] at himg
          exact himg
        exact hspec.eq ((hZ i).1.isGenericPoint_genericPoint
          (isClosed_of_mem_irreducibleComponents (Z i) (hZ i)))
      have hval : ν (σi i (genericPoint (Xti i))) = (hZ i).1.genericPoint := by
        change (σi i ≫ ν) (genericPoint (Xti i)) = _
        rw [show σi i ≫ ν = νi i from Sigma.ι_comp_desc νi i]
        change ιi i ((Xi i).fromNormalization (genericPoint (Xti i))) = _
        rw [hgen_Xi, hgen_X]
      rw [hval]
      let η : X := (hZ i).1.genericPoint
      have hη_cl : closure {η} = Z i :=
        (hZ i).1.closure_genericPoint (isClosed_of_mem_irreducibleComponents (Z i) (hZ i))
      have hfield : IsField (X.presheaf.stalk η) :=
        isField_stalk_of_closure_mem_irreducibleComponents X η (hη_cl.symm ▸ hZ i)
      have : IsDomain (X.presheaf.stalk η) := hfield.isDomain
      have : IsPrincipalIdealRing (X.presheaf.stalk η) := hfield.isPrincipalIdealRing
      exact Scheme.mem_regularLocus.mpr inferInstance
    exact ⟨σi i (genericPoint (Xti i)), hη_in, hη_img⟩
  have hmod_K : IsModification K.blowupToBase :=
    K.isModification_blowupToBase_of_isLocallyNoetherian hdense_K
  have hmod_ν : IsModification ν :=
    { exists_isIso_morphismRestrict := ⟨Ureg, hdense_Ureg, hdense_ν_pre, hν_iso_Ureg⟩ }
  have hmod_comp : IsModification (K.blowupToBase ≫ ν) := inferInstance
  have hdesing : IsDesingularization (K.blowupToBase ≫ ν) := { toIsModification := hmod_comp }
  have hsr : IsStrongResolution (K.blowupToBase ≫ ν) :=
    (isStrongResolution_iff_of_isOpen_regularLocus (K.blowupToBase ≫ ν)
      (IsExcellentScheme.isOpen_regularLocus X)).mpr ⟨hdesing, hf_iso_Ureg⟩
  have hproj : IsProjective (K.blowupToBase ≫ ν) :=
    isProjective_blowupToBase_comp_of_isFinite (f := ν) K
  exact ⟨Xtilde, ν, K, hν_fin, hXt_noeth, hXt_sep, hXt_nag, hdense_K, hK_supp_fin, hK_supp_closed,
    hK_reg_dim.2, hsr, hproj⟩

end ReducedToIntegral

end AlgebraicGeometry
