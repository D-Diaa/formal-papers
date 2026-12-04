module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Boundary
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NodeResolution
public import Mathlib.Algebra.DualNumber

import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.RingTheory.Etale.Locus
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Base Cases and Hypothesis-Sharpness Witnesses for Resolution of Singularities

Unconditional, base cases under standard Lean axioms and hypothesis-sharpness counterexamples for
Hironaka-type
strong resolution of singularities and embedded log principalization in characteristic zero.

## Main declarations

* Smooth / regular base cases: `AlgebraicGeometry.exists_strongResolution_snc_of_isRegular`,
  `AlgebraicGeometry.exists_strongResolution_snc_affinePlaneRat`.
* Nodal-curve base cases: `AlgebraicGeometry.exists_strongResolution_snc_of_atWorstNodal`,
  `AlgebraicGeometry.exists_nontrivial_strongResolution_snc_splitNodeRat`.
* Embedded log principalization on `𝔸²_ℚ`:
  `AlgebraicGeometry.exists_embeddedLogPrincipalization_coordCross_affinePlaneRat`,
  `AlgebraicGeometry.exists_embeddedLogPrincipalization_origin_affinePlaneRat`.
* Sharpness counterexamples: `AlgebraicGeometry.regularLocus_spec_dualNumberRat_eq_empty`,
  `AlgebraicGeometry.not_admitsDesingularization_spec_dualNumberRat`,
  `AlgebraicGeometry.not_admitsStrongResolution_spec_dualNumberRat`,
  `AlgebraicGeometry.not_isReduced_spec_dualNumberRatPoly`,
  `AlgebraicGeometry.regularLocus_spec_dualNumberRatPoly_eq_empty`,
  `AlgebraicGeometry.not_admitsDesingularization_spec_dualNumberRatPoly`,
  `AlgebraicGeometry.exists_nontrivial_nonreduced_separated_finiteType_not_admitsDesingularization`,
  `AlgebraicGeometry.not_exists_isLogResolution_bot_affineLineRat`,
  `AlgebraicGeometry.not_exists_embeddedLogPrincipalization_cuspidalBoundary_affinePlaneRat`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open scoped Polynomial

namespace AlgebraicGeometry

private lemma idealSheaf_mul_top {X : Scheme.{u}} (I : X.IdealSheafData) : I * ⊤ = I := by
  ext U : 2; rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]; exact Ideal.mul_top _

private lemma idealSheaf_top_mul {X : Scheme.{u}} (I : X.IdealSheafData) : ⊤ * I = I := by
  ext U : 2; rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]; exact Ideal.top_mul _

private lemma radical_ofIdealTop_map_ΓSpecIso_inv {R : Type u} [CommRing R] (L : Ideal R) :
    (Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)).radical =
      Scheme.IdealSheafData.ofIdealTop (L.radical.map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [Scheme.IdealSheafData.radical_ideal]
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
  let e := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  change (L.map e.toRingHom).radical = L.radical.map e.toRingHom
  have hmap (J : Ideal R) : J.map e.toRingHom = J.comap e.symm.toRingHom := by
    ext a; exact ⟨fun ha ↦ by
      have hm := Ideal.mem_map_of_mem e.symm.toRingHom ha
      rwa [Ideal.map_map, e.symm_toRingHom_comp_toRingHom, Ideal.map_id] at hm,
      fun ha ↦ by simpa using Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_comap.mp ha)⟩
  rw [hmap, hmap, Ideal.comap_radical]

private lemma nontrivial_spec_of_ringHom_poly {R : Type} [CommRing R] (φ : R →+* ℚ[X])
    {x : R} (hx : φ x = Polynomial.X) : Nontrivial (Spec (.of R)) := by
  let p₀ : PrimeSpectrum R := PrimeSpectrum.comap φ ⊥
  let p₁ : PrimeSpectrum R := PrimeSpectrum.comap φ ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : x ∈ p₁.asIdeal := by
    change φ x ∈ Ideal.span {Polynomial.X}; rw [hx]; exact Ideal.mem_span_singleton_self _
  have hmem0 : x ∈ p₀.asIdeal := (congrArg PrimeSpectrum.asIdeal h).symm ▸ hmem
  exact Polynomial.X_ne_zero (hx ▸ Ideal.mem_bot.mp hmem0)

/-! ### 1. standard Lean axioms Smooth / Regular Base Cases -/

section SmoothBaseCase

/-- **Smooth / regular base case for strong resolution**: over a characteristic-zero field `k`,
every regular `k`-scheme `X` locally of finite type over `Spec (.of k)` is already resolved by
`𝟙 X` in `0` blowup steps with empty exceptional locus cut out by the SNC ideal sheaf `⊤`. -/
theorem exists_strongResolution_snc_of_isRegular (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsRegular X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsStrongResolution f ∧ IsBlowupTower n f ∧ E.IsNormalCrossings k ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  have : Smooth (X ↘ Spec (.of k)) := (X ↘ Spec (.of k)).smooth_of_isRegularLocalRing_stalk
  refine ⟨X, inferInstance, 𝟙 X, inferInstance, 0, ⊤,
    IsStrongResolution.of_isIso (𝟙 X), IsBlowupTower.id X,
    Scheme.IdealSheafData.isNormalCrossings_top_of_smooth k, ?_⟩
  rw [Scheme.IdealSheafData.support_top, Closeds.coe_bot,
    Scheme.Hom.exceptionalLocus_eq_empty_of_isIso]

private lemma nontrivial_spec_mvPolynomial_fin2_rat :
    Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℚ))) := by
  let p₀ : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ)) := ⊥
  let p₁ : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ)) :=
    ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ),
      RingHom.ker_isPrime _⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ p₁.asIdeal := by
    change MvPolynomial.constantCoeff (MvPolynomial.X 0) = 0; simp
  exact MvPolynomial.X_ne_zero (0 : Fin 2)
    (Ideal.mem_bot.mp ((congrArg PrimeSpectrum.asIdeal h).symm ▸ hmem))

/-- **Concrete smooth base case on `𝔸²_ℚ`**: `Spec (.of (MvPolynomial (Fin 2) ℚ))` is a
nontrivial, reduced, separated, quasi-compact, locally-of-finite-type `ℚ`-scheme satisfying the
full Hironaka strong resolution conclusion unconditionally under standard Lean axioms. -/
theorem exists_strongResolution_snc_affinePlaneRat :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    Nontrivial X ∧ IsReduced X ∧ IsSeparated (X ↘ Spec (.of ℚ)) ∧
      QuasiCompact (X ↘ Spec (.of ℚ)) ∧ LocallyOfFiniteType (X ↘ Spec (.of ℚ)) ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
        (n : ℕ) (E : Y.IdealSheafData),
        IsStrongResolution f ∧ IsBlowupTower n f ∧ E.IsNormalCrossings ℚ ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  have hsm : Smooth (X ↘ Spec (.of ℚ)) := isNormalCrossings_coordCross_affinePlaneRat.smooth_over
  have hreg : IsRegular X := isNormalCrossings_coordCross_affinePlaneRat.isRegular
  have hsep : IsSeparated (X ↘ Spec (.of ℚ)) := by rw [specOverSpec_over]; infer_instance
  have hqc : QuasiCompact (X ↘ Spec (.of ℚ)) := by rw [specOverSpec_over]; infer_instance
  have : IsIntegral X := (affine_isIntegral_iff (.of (MvPolynomial (Fin 2) ℚ))).mpr inferInstance
  exact ⟨nontrivial_spec_mvPolynomial_fin2_rat, inferInstance, hsep, hqc, inferInstance,
    exists_strongResolution_snc_of_isRegular ℚ X⟩

end SmoothBaseCase

/-! ### 2. standard Lean axioms Nodal-Curve Base Cases (General and Split Nodal Curve over `ℚ`)
-/

section NodalCurveBaseCase

private lemma ideal_eq_top_of_disjoint_support {Y : Scheme.{u}} {E : Y.IdealSheafData}
    {U : Y.affineOpens} (hdisj : (U.1 : Set Y) ⊆ (E.support.compl : Set Y)) :
    E.ideal U = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (E.ideal U) hne
  let q : PrimeSpectrum Γ(Y, U) := ⟨m, hm.isPrime⟩
  have hU : IsAffineOpen U.1 := U.2
  have hq : q ∈ PrimeSpectrum.zeroLocus (E.ideal U : Set Γ(Y, U)) := by
    rw [PrimeSpectrum.mem_zeroLocus]; exact SetLike.coe_subset_coe.mpr hle
  have hmem : hU.fromSpec q ∈ (E.support : Set Y) :=
    (Set.ext_iff.mp (E.fromSpec_preimage_support hU) q).mpr hq
  exact hdisj (hU.range_fromSpec.le ⟨q, rfl⟩) hmem

private lemma formallyUnramified_quotient_ideal_of_etale_subscheme {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {E : Y.IdealSheafData}
    (het : Etale (E.subschemeι ≫ (Y ↘ Spec (.of k)))) (U : Y.affineOpens) :
    let _ : Algebra k Γ(Y, U) :=
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (Y ↘ Spec (.of k)).appLE ⊤ U.1 le_top).hom).toAlgebra
    Algebra.FormallyUnramified k (Γ(Y, U) ⧸ E.ideal U) := by
  let _ : Algebra k Γ(Y, U) :=
    (((Scheme.ΓSpecIso (.of k)).inv ≫ (Y ↘ Spec (.of k)).appLE ⊤ U.1 le_top).hom).toAlgebra
  have hu : FormallyUnramified (E.subschemeι ≫ (Y ↘ Spec (.of k))) := inferInstance
  have hP : ((E.subschemeι ≫ (Y ↘ Spec (.of k))).appLE ⊤ (E.subschemeι ⁻¹ᵁ U)
      (by simp)).hom.FormallyUnramified :=
    HasRingHomProperty.appLE (P := @FormallyUnramified) _ hu ⟨⊤, isAffineOpen_top _⟩
      ⟨E.subschemeι ⁻¹ᵁ U, U.2.preimage _⟩ _
  have key : (Y ↘ Spec (.of k)).appLE ⊤ U (by simp) ≫ E.subschemeι.app U =
      (E.subschemeι ≫ (Y ↘ Spec (.of k))).appLE ⊤ (E.subschemeι ⁻¹ᵁ U) (by simp) := by
    rw [Scheme.Hom.app_eq_appLE]; exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  rw [← key, E.subschemeι_app] at hP
  have h := (RingHom.FormallyUnramified.of_surjective
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective).comp
    (hP.comp (RingHom.FormallyUnramified.of_surjective
      (E.subschemeObjIso U).commRingCatIsoToRingEquiv.surjective))
  rw [← RingHom.formallyUnramified_algebraMap]
  convert h using 1
  ext a
  simp only [CommRingCat.comp_apply, RingHom.comp_apply]
  rw [Iso.inv_hom_id_apply]; rfl

private lemma isDedekindDomain_mvPolynomial_fin1 (k : Type u) [Field k] :
    IsDedekindDomain (MvPolynomial (Fin 1) k) := by
  let e : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) k) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  infer_instance

private lemma isNormalCrossings_of_isEffectiveCartier_of_etale_subscheme {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsRegular Y]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] {E : Y.IdealSheafData}
    (hcart : E.IsEffectiveCartier) (het : Etale (E.subschemeι ≫ (Y ↘ Spec (.of k)))) :
    E.IsNormalCrossings k := by
  have hsmY : Smooth (Y ↘ Spec (.of k)) := (Y ↘ Spec (.of k)).smooth_of_isRegularLocalRing_stalk
  rw [Scheme.IdealSheafData.isNormalCrossings_iff]
  intro y
  by_cases hy : y ∈ E.support
  · obtain ⟨U, hyU, g, hreg, hEg⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff E).mp hcart y
    have hU : IsAffineOpen U.1 := U.2
    let R := Γ(Y, U)
    let σ : k →+* R :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Y ↘ Spec (.of k)).appLE ⊤ U.1 le_top).hom
    let _ : Algebra k R := σ.toAlgebra
    have : Algebra.FiniteType k R := (Y ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE hU
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
    let A := MvPolynomial (Fin 1) k
    let φ : A →+* R := MvPolynomial.eval₂Hom σ fun _ ↦ g
    let _ : Algebra A R := φ.toAlgebra
    have hφC : ∀ a : k, φ (MvPolynomial.C a) = σ a := fun a ↦ MvPolynomial.eval₂Hom_C _ _ a
    have hφX : φ (MvPolynomial.X 0) = g := MvPolynomial.eval₂Hom_X' _ _ 0
    have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun a ↦ (hφC a).symm
    have : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType k A R
    have : Algebra.FinitePresentation A R :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    let Q : Ideal R := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
    have hQprime : Q.IsPrime := (hU.primeIdealOf ⟨y, hyU⟩).isPrime
    have hgQ : g ∈ Q := by
      have hmem : hU.primeIdealOf ⟨y, hyU⟩ ∈ PrimeSpectrum.zeroLocus (E.ideal U : Set R) :=
        (Set.ext_iff.mp (E.fromSpec_preimage_support hU) (hU.primeIdealOf ⟨y, hyU⟩)).mp
          (by change hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) ∈ (E.support : Set Y)
              rwa [hU.fromSpec_primeIdealOf])
      rw [PrimeSpectrum.mem_zeroLocus] at hmem
      exact SetLike.coe_subset_coe.mp hmem (hEg ▸ Ideal.mem_span_singleton_self g)
    let p : Ideal A := Q.under A
    have hp_prime : p.IsPrime := Ideal.IsPrime.under A Q
    have hp_eq : p = Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
      have hX_mem : MvPolynomial.X (0 : Fin 1) ∈ p := by
        change φ (MvPolynomial.X 0) ∈ Q; rwa [hφX]
      have hker : RingHom.ker (MvPolynomial.constantCoeff : A →+* k) =
          Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
        rw [MvPolynomial.ker_constantCoeff, MvPolynomial.idealOfVars]
        congr 1; ext f; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
      have hmax : (Ideal.span {MvPolynomial.X (0 : Fin 1)} : Ideal A).IsMaximal :=
        hker ▸ RingHom.ker_isMaximal_of_surjective _
          fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C (Fin 1) a⟩
      exact (hmax.eq_of_le hp_prime.ne_top ((Ideal.span_singleton_le_iff_mem p).mpr hX_mem)).symm
    have : IsDedekindDomain A := isDedekindDomain_mvPolynomial_fin1 k
    have : IsDedekindDomain (Localization.AtPrime p) :=
      IsLocalization.isDedekindDomain A (Ideal.primeCompl_le_nonZeroDivisors p)
        (Localization.AtPrime p)
    let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyU⟩
    have := hU.isLocalization_stalk ⟨y, hyU⟩
    have : IsRegularLocalRing (Localization.AtPrime Q) :=
      .of_ringEquiv (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
        (Y.presheaf.stalk y)).toRingEquiv.symm
    have hg_nzd : g ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
        hreg (by simpa only [smul_eq_mul, mul_zero] using hx)
    have hg_loc_ne : algebraMap R (Localization.AtPrime Q) g ≠ 0 := fun h0 ↦ by
      have hnzd := IsLocalization.map_nonZeroDivisors_le Q.primeCompl (Localization.AtPrime Q)
        ⟨g, hg_nzd, rfl⟩
      exact one_ne_zero ((mem_nonZeroDivisors_iff_left.mp hnzd) 1 (by simp [h0]))
    have hnotField : ¬ IsField (Localization.AtPrime Q) := fun hf ↦ by
      let _ := hf.toField
      have hmem : algebraMap R (Localization.AtPrime Q) g ∈ maximalIdeal (Localization.AtPrime Q) :=
        by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hgQ
      exact hg_loc_ne (by simpa [maximalIdeal_eq_bot] using hmem)
    have : Algebra.FormallyUnramified k (R ⧸ Ideal.span {g}) := by
      have h := formallyUnramified_quotient_ideal_of_etale_subscheme het U; rwa [hEg] at h
    let Qbar : Ideal (R ⧸ Ideal.span {g}) := Q.map (Ideal.Quotient.mk (Ideal.span {g}))
    have hQbar_prime : Qbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem])
    have hQbar_comap : Qbar.comap (Ideal.Quotient.mk (Ideal.span {g})) = Q := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hgQ)]
    have hsubmon : Qbar.primeCompl =
        Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {g}) Q.primeCompl :=
      (Qbar.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective).symm.trans <| by
        ext z; simp only [Submonoid.mem_map, Algebra.algebraMapSubmonoid]
        exact exists_congr fun r ↦ and_congr_left fun _ ↦ by
          change r ∉ Qbar.comap (Ideal.Quotient.mk (Ideal.span {g})) ↔ r ∉ Q; rw [hQbar_comap]
    let RQ := Localization.AtPrime Q
    have : IsLocalization Qbar.primeCompl (RQ ⧸ (Ideal.span {g}).map (algebraMap R RQ)) :=
      hsubmon ▸ inferInstance
    let eQbar_ring :=
      (IsLocalization.algEquiv Qbar.primeCompl
        (RQ ⧸ (Ideal.span {g}).map (algebraMap R RQ)) (Localization.AtPrime Qbar)).toRingEquiv
    let eQbar : (RQ ⧸ (Ideal.span {g}).map (algebraMap R RQ)) ≃ₐ[k] Localization.AtPrime Qbar :=
      AlgEquiv.ofRingEquiv (f := eQbar_ring) fun a ↦ by
        have hc := (IsLocalization.algEquiv Qbar.primeCompl
          (RQ ⧸ (Ideal.span {g}).map (algebraMap R RQ))
          (Localization.AtPrime Qbar)).commutes (Ideal.Quotient.mk (Ideal.span {g}) (σ a))
        exact hc
    have : Algebra.FormallyUnramified (R ⧸ Ideal.span {g}) (Localization.AtPrime Qbar) :=
      .of_isLocalization Qbar.primeCompl
    have : Algebra.FormallyUnramified k (Localization.AtPrime Qbar) :=
      .comp k (R ⧸ Ideal.span {g}) _
    have : Algebra.FormallyUnramified k (RQ ⧸ (Ideal.span {g}).map (algebraMap R RQ)) :=
      .of_equiv eQbar.symm
    have : Algebra.EssFiniteType k RQ := .comp k R RQ
    have hI_ne : (Ideal.span {g}).map (algebraMap R RQ) ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal RQ).ne_top
        ((Ideal.map_mono ((Ideal.span_singleton_le_iff_mem Q).mpr hgQ)).trans
          Localization.AtPrime.map_eq_maximalIdeal.le)
    have hI_max : (Ideal.span {g}).map (algebraMap R RQ) = maximalIdeal RQ :=
      Ideal.eq_maximalIdeal_of_formallyUnramified_quotient k hI_ne
    have hp_map_eq : p.map (algebraMap A RQ) = maximalIdeal RQ := by
      rw [hp_eq, Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply A R RQ]
      change Ideal.span {algebraMap R RQ (φ (MvPolynomial.X 0))} = _
      rw [hφX, ← Set.image_singleton, ← Ideal.map_span, hI_max]
    let eRes : (RQ ⧸ (Ideal.span {g}).map (algebraMap R RQ)) ≃ₐ[k] ResidueField RQ :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq hI_max) fun _ ↦ rfl
    have : Algebra.FormallyUnramified k Q.ResidueField := Algebra.FormallyUnramified.of_equiv eRes
    let _ := Localization.AtPrime.algebraOfLiesOver p Q
    have : Algebra.FormallyUnramified p.ResidueField Q.ResidueField :=
      .of_restrictScalars k p.ResidueField Q.ResidueField
    have : Algebra.IsSeparable p.ResidueField Q.ResidueField :=
      Algebra.FormallyUnramified.isSeparable _ _
    have : Algebra.IsUnramifiedAt A Q :=
      (Algebra.isUnramifiedAt_iff_map_eq A p Q).mpr ⟨inferInstance, hp_map_eq⟩
    have : Algebra.IsEtaleAt A Q :=
      Algebra.IsEtaleAt.of_isUnramifiedAt_of_isDedekindDomain (R := A) Q hnotField
    obtain ⟨s, hsQ, hs_et⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) Q
    let U' : Y.affineOpens := Y.affineBasicOpen s
    have hyU' : y ∈ U'.1 := (Y.mem_basicOpen s y hyU).mpr
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) Q s).mpr hsQ)
    have := hU.isLocalization_basicOpen s
    let eLoc : Localization.Away s ≃+* Γ(Y, Y.basicOpen s) :=
      (IsLocalization.algEquiv (.powers s) (Localization.Away s) Γ(Y, Y.basicOpen s)).toRingEquiv
    let res : R →+* Γ(Y, Y.basicOpen s) := (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom
    have hres_eq : res = eLoc.toRingHom.comp (algebraMap R (Localization.Away s)) := by
      ext r
      exact ((IsLocalization.algEquiv (.powers s) (Localization.Away s)
        Γ(Y, Y.basicOpen s)).commutes r).symm
    have het_comp : (res.comp φ).Etale := by
      rw [hres_eq, RingHom.comp_assoc]
      exact RingHom.Etale.respectsIso.1 _ eLoc (RingHom.etale_algebraMap.mpr hs_et)
    have hσ' : res.comp σ =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (Y ↘ Spec (.of k)).appLE ⊤ U'.1 le_top).hom := by
      dsimp only [σ]
      rw [← Y.baseRingToStructurePresheaf_app_eq_appLE k,
        ← Y.baseRingToStructurePresheaf_app_eq_appLE k, ← CommRingCat.hom_comp,
        ← (Y.baseRingToStructurePresheaf k).naturality]; rfl
    refine ⟨U', hyU', ⟨{
      n := 1
      r := 1
      le := le_rfl
      coord := res.comp φ
      coord_comp_C := by ext a; exact (congrArg res (hφC a)).trans (RingHom.congr_fun hσ' a)
      etale := het_comp
      ideal_eq := by
        rw [← E.map_ideal_basicOpen U s, hEg, Ideal.map_span, Set.image_singleton]
        change Ideal.span {res g} = Ideal.span {res (φ (∏ i : Fin 1, MvPolynomial.X i))}
        simp [hφX]
    }⟩⟩
  · obtain ⟨U, hUsub, hyU, ⟨c⟩⟩ :=
      (Scheme.IdealSheafData.isNormalCrossings_top_of_smooth (X := Y) k).exists_algebraicChart_le
        E.support.compl hy
    refine ⟨U, hyU, ⟨?_⟩⟩
    rw [ideal_eq_top_of_disjoint_support hUsub]; exact c

/-- **General nodal-curve strong resolution base case under standard Lean axioms**: over a
characteristic-zero
field `k`, blowing up any reduced at-worst-nodal `k`-curve `X` along its singular locus yields a
`1`-step strong resolution `f : Y ⟶ X` whose exceptional divisor `E` is an algebraic simple normal
crossings divisor over `k` with `(E.support : Set Y) = f.exceptionalLocus`. -/
theorem exists_strongResolution_snc_of_atWorstNodal (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) [IsReduced X] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (E : Y.IdealSheafData),
      IsStrongResolution f ∧ IsBlowupTower 1 f ∧ E.IsNormalCrossings k ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k)) := hnodal.syntomic
  have : LocallyOfFinitePresentation (X ↘ Spec (.of k)) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let I : X.IdealSheafData := X.singularLocus k
  let Y : Scheme.{u} := I.blowup
  let f : Y ⟶ X := I.blowupToBase
  let _ : Y.Over (Spec (.of k)) := ⟨f ≫ (X ↘ Spec (.of k))⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  let E : Y.IdealSheafData := I.comap f
  have hreg_eq : ((X ↘ Spec (.of k)).smoothLocus : Set X) = X.regularLocus :=
    (X ↘ Spec (.of k)).smoothLocus_eq_regularLocus_of_perfectField
  have hopen_reg : IsOpen X.regularLocus := (X ↘ Spec (.of k)).isOpen_regularLocus_of_perfectField
  have hsupp_compl : (I.support.compl : Set X) = X.regularLocus := by
    rw [Closeds.coe_compl, X.support_singularLocus_eq_compl_smoothLocus, compl_compl, hreg_eq]
  have hmod : IsModification f := I.isModification_blowupToBase_of_isLocallyNoetherian
    (hsupp_compl.symm ▸ X.dense_regularLocus_of_isReduced)
  have hregY : IsRegular Y := X.isRegular_blowup_singularLocus hnodal
  have : LocallyOfFiniteType f := (inferInstance : IsProper f).toLocallyOfFiniteType
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (f ≫ (X ↘ Spec (.of k))); infer_instance
  have hstrong : IsStrongResolution f := by
    rw [isStrongResolution_iff_of_isOpen_regularLocus f hopen_reg]
    refine ⟨IsBirational.isDesingularization f, ?_⟩
    have hsmIso : IsIso (f ∣_ (X ↘ Spec (.of k)).smoothLocus) :=
      X.isIso_blowupToBase_singularLocus_restrict_smoothLocus
    exact (Opens.ext hreg_eq :
      (X ↘ Spec (.of k)).smoothLocus = ⟨X.regularLocus, hopen_reg⟩) ▸ hsmIso
  have hbt : IsBlowupTower 1 f := isBlowupTower_one_blowupToBase I
  have : Etale (X.branchSchemeToSingularLocus k) := X.etale_branchSchemeToSingularLocus hnodal
  have : Etale (I.subschemeι ≫ (X ↘ Spec (.of k))) := X.etale_singularLocus_subschemeι_comp hnodal
  let e : E.subscheme ≅ X.branchScheme k :=
    I.comapIso f ≪≫ pullbackSymmetry _ _ ≪≫ (X.isPullback_branchScheme k).isoPullback.symm
  have hcomp_et : E.subschemeι ≫ (Y ↘ Spec (.of k)) =
      e.hom ≫ X.branchSchemeToSingularLocus k ≫ I.subschemeι ≫ (X ↘ Spec (.of k)) := by
    change E.subschemeι ≫ f ≫ (X ↘ Spec (.of k)) = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    have h1 : (X.isPullback_branchScheme k).isoPullback.inv ≫ X.branchSchemeToSingularLocus k =
        pullback.fst I.subschemeι f :=
      (Iso.inv_comp_eq _).mpr ((X.isPullback_branchScheme k).isoPullback_hom_fst).symm
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% h1, pullbackSymmetry_hom_comp_fst_assoc, ← pullback.condition,
      I.comapIso_hom_fst_assoc]
  have het_E : Etale (E.subschemeι ≫ (Y ↘ Spec (.of k))) := by rw [hcomp_et]; infer_instance
  have hncE : E.IsNormalCrossings k :=
    isNormalCrossings_of_isEffectiveCartier_of_etale_subscheme
      I.isEffectiveCartier_comap_blowupToBase het_E
  have hExc : (E.support : Set Y) = f.exceptionalLocus := by
    rw [IsStrongResolution.exceptionalLocus_eq_preimage_compl_regularLocus f hopen_reg,
      ← hreg_eq, ← X.support_singularLocus_eq_compl_smoothLocus]
    exact congrArg SetLike.coe (I.support_comap f)
  exact ⟨Y, inferInstance, f, inferInstance, E, hstrong, hbt, hncE, hExc⟩

/-- **Concrete split nodal plane curve base case over `ℚ`**: `Spec (.of (TauCeti.NodeAlgebra ℚ 0))`
is a nontrivial, reduced, separated, quasi-compact, finite-type, non-regular `ℚ`-scheme admitting a
non-isomorphism `1`-step strong resolution with SNC exceptional divisor in Lean with standard
axioms. -/
theorem exists_nontrivial_strongResolution_snc_splitNodeRat :
    let X : Scheme.{0} := Spec (.of (TauCeti.NodeAlgebra ℚ 0))
    Nontrivial X ∧ IsReduced X ∧ IsSeparated (X ↘ Spec (.of ℚ)) ∧
      QuasiCompact (X ↘ Spec (.of ℚ)) ∧ LocallyOfFiniteType (X ↘ Spec (.of ℚ)) ∧
      ¬ IsRegular X ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
        (E : Y.IdealSheafData),
        IsStrongResolution f ∧ IsBlowupTower 1 f ∧ ¬ IsIso f ∧
          E.IsNormalCrossings ℚ ∧ (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let A := TauCeti.NodeAlgebra ℚ 0
  let X : Scheme.{0} := Spec (.of A)
  have hnt : Nontrivial X := nontrivial_spec_of_ringHom_poly
    (TauCeti.NodeAlgebra.lift (0 : ℚ) Polynomial.X 0 (by simp)).toRingHom
    (TauCeti.NodeAlgebra.lift_coord_zero ..)
  have : _root_.IsReduced A := Ring.isReduced_nodeAlgebra_rat
  have hsep : IsSeparated (X ↘ Spec (.of ℚ)) := by rw [specOverSpec_over]; infer_instance
  have hqc : QuasiCompact (X ↘ Spec (.of ℚ)) := by rw [specOverSpec_over]; infer_instance
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _),
      Iso.refl_hom, Category.comp_id]
    exact TauCeti.NodeAlgebra.affineAtWorstNodalOfRelativeDimensionOne (0 : ℚ)
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of ℚ)) := hnodal.syntomic
  have : LocallyOfFinitePresentation (X ↘ Spec (.of ℚ)) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (X ↘ Spec (.of ℚ))
  have hnreg : ¬ IsRegular X := not_isRegular_spec_nodeAlgebra_rat
  obtain ⟨Y, _, f, _, E, hstrong, hbt, hncE, hExc⟩ :=
    exists_strongResolution_snc_of_atWorstNodal ℚ X hnodal
  have hniso : ¬ IsIso f := fun _ ↦ hnreg (IsStrongResolution.isRegular_of_isIso f)
  exact ⟨hnt, inferInstance, hsep, hqc, inferInstance, hnreg, Y, inferInstance, f, inferInstance, E,
    hstrong, hbt, hniso, hncE, hExc⟩

end NodalCurveBaseCase

/-! ### 3. standard Lean axioms Embedded Log Principalization Base Cases on `𝔸²_ℚ` -/

section EmbeddedLogPrincipalizationBaseCase

private lemma isNormalCrossings_xAxis_affinePlaneRat :
    (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)).IsNormalCrossings ℚ := by
  rw [Scheme.IdealSheafData.isNormalCrossings_iff]
  intro x
  let Utop : (Spec (.of (MvPolynomial (Fin 2) ℚ))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine ⟨Utop, trivial, ?_⟩
  let e := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv
  let φ : MvPolynomial (Fin 2) ℚ →+* Γ(Spec (.of (MvPolynomial (Fin 2) ℚ)), Utop) := e.toRingHom
  have het : φ.Etale := RingHom.Etale.of_bijective e.bijective
  have hideal : (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)).ideal Utop =
      (Ideal.span {∏ i : Fin 1, MvPolynomial.X (Fin.castLE (by decide : 1 ≤ 2) i)}).map φ := by
    rw [Fin.prod_univ_one]; exact ideal_top_affinePlanePrincipalIdealSheafRat _
  have hσ : φ.comp MvPolynomial.C = (((Scheme.ΓSpecIso (.of ℚ)).inv ≫
      (Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ)).appLE ⊤ Utop.1 le_top).hom) := by
    let g := Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))
    have hover : Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ) = g := specOverSpec_over
    rw [hover, show g.appLE ⊤ Utop.1 le_top = g.appTop by
      simp [Utop, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE], ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  exact ⟨hσ ▸ (modelAlgebraicChart ℚ 2 1 (by decide)).map φ het hideal.symm⟩

/-- **Embedded log principalization `0`-step base case on `𝔸²_ℚ`**: with coordinate-axis SNC
boundary `D = (X₀)` and coordinate-cross ideal `I = (X₀ X₁)`, `𝟙 𝔸²_ℚ` satisfies all conclusions
of embedded log principalization under standard Lean axioms with `n = 0` and `E = ⊤`. -/
theorem exists_embeddedLogPrincipalization_coordCross_affinePlaneRat :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let D : X.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)
    let I : X.IdealSheafData :=
      affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 * MvPolynomial.X 1)
    D.IsNormalCrossings ℚ ∧ Dense (I.support.compl : Set X) ∧
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
        (n : ℕ) (E : Y.IdealSheafData),
        IsLogResolution ℚ I f ∧ IsBlowupTower n f ∧ E.IsNormalCrossings ℚ ∧
          ((I.comap f) * (D.comap f) * E).radical.IsNormalCrossings ℚ ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let D : X.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)
  let I : X.IdealSheafData :=
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 * MvPolynomial.X 1)
  have hncI : I.IsNormalCrossings ℚ := isNormalCrossings_coordCross_affinePlaneRat
  have : Smooth (X ↘ Spec (.of ℚ)) := hncI.smooth_over
  have : IsRegular X := hncI.isRegular
  have hprinc : IsPrincipalization I (𝟙 X) :=
    { toIsDesingularization := IsDesingularization.of_isIso (𝟙 X)
      isEffectiveCartier_comap := by
        rw [Scheme.IdealSheafData.comap_id]; exact hncI.isEffectiveCartier
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun _ _ ↦ inferInstance }
  have hlog : IsLogResolution ℚ I (𝟙 X) :=
    { toIsPrincipalization := hprinc
      isNormalCrossings_radical_comap := by
        rw [Scheme.IdealSheafData.comap_id, hncI.radical_eq]; exact hncI }
  have hle : I ≤ D := fun U ↦ by
    dsimp only [I, D]
    rw [affinePlanePrincipalIdealSheafRat_def, affinePlanePrincipalIdealSheafRat_def]
    exact Ideal.map_mono (Ideal.map_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))))
  have hrad_eq : ((I.comap (𝟙 X)) * (D.comap (𝟙 X)) * ⊤).radical = I := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id, idealSheaf_mul_top]
    refine le_antisymm ?_ fun U x hx ↦ ⟨2, ?_⟩
    · intro U
      exact (Ideal.radical_mono Ideal.mul_le_left).trans_eq (congrArg (·.ideal U) hncI.radical_eq)
    · rw [sq, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]; exact Ideal.mul_mem_mul hx (hle U hx)
  refine ⟨isNormalCrossings_xAxis_affinePlaneRat, IsPrincipalization.dense_support_compl I (𝟙 X),
    X, inferInstance, 𝟙 X, inferInstance, 0, ⊤, hlog, IsBlowupTower.id X,
    Scheme.IdealSheafData.isNormalCrossings_top_of_smooth ℚ, by rwa [hrad_eq], ?_⟩
  rw [Scheme.IdealSheafData.support_top, Closeds.coe_bot,
    Scheme.Hom.exceptionalLocus_eq_empty_of_isIso]

private lemma isNormalCrossings_of_openCover_affine {k : Type u} [Field k] {P : Scheme.{u}}
    [P.Over (Spec (.of k))] {J : P.IdealSheafData} {ι : Type*}
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (g : ∀ i, Spec (.of (B i)) ⟶ P) [∀ i, IsOpenImmersion (g i)]
    (hg_over : ∀ i, (g i).IsOver (Spec (.of k)))
    (hcov : (⨆ i, (g i).opensRange) = ⊤) (L : ∀ i, Ideal (B i))
    (hJ : ∀ i, J.comap (g i) = Scheme.IdealSheafData.ofIdealTop
      ((L i).map (Scheme.ΓSpecIso (.of (B i))).inv.hom))
    (hc : ∀ i, AlgebraicChart k (algebraMap k (B i)) (L i)) :
    J.IsNormalCrossings k := by
  rw [Scheme.IdealSheafData.isNormalCrossings_iff]
  intro y
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top y)
  let U : P.affineOpens := ⟨(g i).opensRange, isAffineOpen_opensRange (g i)⟩
  have hpre : g i ⁻¹ᵁ U.1 = ⊤ := eq_top_iff.mpr fun z _ ↦ ⟨z, rfl⟩
  have : IsIso ((g i).app U.1) := (g i).isIso_app U.1 le_rfl
  let eSec : Γ(P, U.1) ≅ Γ(Spec (.of (B i)), ⊤) :=
    asIso ((g i).app U.1) ≪≫ (Spec (.of (B i))).presheaf.mapIso (eqToIso hpre.symm).op
  let eCat : CommRingCat.of (B i) ≅ Γ(P, U.1) :=
    (Scheme.ΓSpecIso (.of (B i))).symm ≪≫ eSec.symm
  let e : B i ≃+* Γ(P, U.1) := eCat.commRingCatIsoToRingEquiv
  have heSec_hom : eSec.hom = (g i).appLE U.1 ⊤ (le_of_eq hpre.symm) := rfl
  have hσ_cat : CommRingCat.ofHom (algebraMap k (B i)) ≫ eCat.hom =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (P ↘ Spec (.of k)).appLE ⊤ U.1 le_top := by
    have h1 : (P ↘ Spec (.of k)).appLE ⊤ U.1 le_top ≫ eSec.hom =
        (Spec (.of (B i)) ↘ Spec (.of k)).appTop := by
      rw [heSec_hom]
      exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans <| by
        rw [(hg_over i).comp_over]; simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    have h2 : CommRingCat.ofHom (algebraMap k (B i)) ≫ (Scheme.ΓSpecIso (.of (B i))).inv =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of (B i)) ↘ Spec (.of k)).appTop := by
      rw [specOverSpec_over, ← Scheme.ΓSpecIso_inv_naturality]
    calc CommRingCat.ofHom (algebraMap k (B i)) ≫ eCat.hom
        = (CommRingCat.ofHom (algebraMap k (B i)) ≫ (Scheme.ΓSpecIso (.of (B i))).inv) ≫
            eSec.inv := by simp [eCat, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of k)).inv ≫
            ((P ↘ Spec (.of k)).appLE ⊤ U.1 le_top ≫ eSec.hom) ≫ eSec.inv := by
              rw [h2, ← h1, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of k)).inv ≫ (P ↘ Spec (.of k)).appLE ⊤ U.1 le_top := by simp
  have hσ : e.toRingHom.comp (algebraMap k (B i)) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (P ↘ Spec (.of k)).appLE ⊤ U.1 le_top).hom :=
    congrArg CommRingCat.Hom.hom hσ_cat
  have hideal : (L i).map e.toRingHom = J.ideal U := by
    let Utop : (Spec (.of (B i))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have h1 : (J.ideal U).map eSec.hom.hom = (L i).map (Scheme.ΓSpecIso (.of (B i))).inv.hom := by
      rw [heSec_hom, ← J.ideal_comap_of_le (g i) U Utop (le_of_eq hpre.symm), hJ i]
      simp only [Utop, Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
        CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    have h2 := congrArg (Ideal.map eSec.inv.hom) h1.symm
    simp only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
      Ideal.map_id] at h2
    exact h2
  exact ⟨U, hi, ⟨hσ ▸
    (hc i).map e.toRingHom (RingHom.Etale.of_bijective e.bijective) hideal⟩⟩

private lemma coordCenterIdeal_fin2_rat_eq :
    coordCenterIdeal ℚ (le_rfl : 2 ≤ 2) = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  rw [coordCenterIdeal_def]; congr 1; ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact Or.inl hj.symm; exact Or.inr hj.symm],
    by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

private noncomputable def originBlowupProjIso :
    let I₀ := coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)
    Proj (reesAlgebra.grade I₀) ≅ affinePlaneOriginIdealSheaf.blowup := by
  let A := MvPolynomial (Fin 2) ℚ
  let I₀ : Ideal A := coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)
  let πI := Proj.toSpecZero (reesAlgebra.grade I₀) ≫
    Spec.map (reesAlgebra.gradeZeroEquiv I₀).toCommRingCatIso.hom
  let C := affinePlaneOriginIdealSheaf
  have hC : C = Scheme.IdealSheafData.ofIdealTop (I₀.map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
    rw [show I₀ = _ from coordCenterIdeal_fin2_rat_eq]; rfl
  have hCart₁ : (C.comap πI).IsEffectiveCartier := by
    rw [hC]; exact isEffectiveCartier_comap_toSpecZero_reesAlgebra I₀
  have hCart₂ : (C.comap C.blowupToBase).IsEffectiveCartier :=
    C.isEffectiveCartier_comap_blowupToBase
  exact
    { hom := C.blowupLift πI hCart₁
      inv := projReesAlgebraLift I₀ C.blowupToBase (hC ▸ hCart₂)
      hom_inv_id := projReesAlgebra_hom_ext
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase,
              Category.id_comp])
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase]
            exact hC ▸ hCart₁)
      inv_hom_id := C.blowup_hom_ext
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero,
              Category.id_comp])
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero]
            exact hCart₂) }

private lemma originBlowupProjIso_hom_blowupToBase :
    originBlowupProjIso.hom ≫ affinePlaneOriginIdealSheaf.blowupToBase =
      Proj.toSpecZero (reesAlgebra.grade (coordCenterIdeal ℚ le_rfl)) ≫
        Spec.map (reesAlgebra.gradeZeroEquiv
          (coordCenterIdeal ℚ le_rfl)).toCommRingCatIso.hom :=
  Scheme.IdealSheafData.blowupLift_blowupToBase _ _ _

/-- **Embedded log principalization non-isomorphism `1`-step base case on `𝔸²_ℚ`**: blowing up
`𝔸²_ℚ` along the origin ideal `I = (X₀, X₁)` with coordinate-axis SNC boundary `D = (X₀)` gives a
non-isomorphism `1`-step log resolution `f : Bl_{(X₀, X₁)}(𝔸²_ℚ) ⟶ 𝔸²_ℚ` whose exceptional divisor
`E = f^* I` and total boundary radical `((I.comap f) * (D.comap f) * E).radical` are both
algebraic normal crossings divisors over `ℚ`, with `(E.support : Set _) = f.exceptionalLocus`. -/
theorem exists_embeddedLogPrincipalization_origin_affinePlaneRat :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let D : X.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)
    let I : X.IdealSheafData := affinePlaneOriginIdealSheaf
    let f : I.blowup ⟶ X := I.blowupToBase
    let _ : I.blowup.Over (Spec (.of ℚ)) := ⟨f ≫ (X ↘ Spec (.of ℚ))⟩
    have : f.IsOver (Spec (.of ℚ)) := ⟨rfl⟩
    let E : I.blowup.IdealSheafData := I.exceptionalIdealSheaf
    D.IsNormalCrossings ℚ ∧ Dense (I.support.compl : Set X) ∧
      IsLogResolution ℚ I f ∧ IsBlowupTower 1 f ∧ ¬ IsIso f ∧ E.IsNormalCrossings ℚ ∧
        ((I.comap f) * (D.comap f) * E).radical.IsNormalCrossings ℚ ∧
        (E.support : Set I.blowup) = f.exceptionalLocus := by
  dsimp only
  let A := MvPolynomial (Fin 2) ℚ
  let X : Scheme.{0} := Spec (.of A)
  let D : X.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)
  let I : X.IdealSheafData := affinePlaneOriginIdealSheaf
  let f : I.blowup ⟶ X := I.blowupToBase
  let _ : I.blowup.Over (Spec (.of ℚ)) := ⟨f ≫ (X ↘ Spec (.of ℚ))⟩
  have : f.IsOver (Spec (.of ℚ)) := ⟨rfl⟩
  let E : I.blowup.IdealSheafData := I.exceptionalIdealSheaf
  have hprinc : IsPrincipalization I f :=
    isPrincipalization_blowupToBase_affinePlaneOriginIdealSheaf
  have : IsRegular I.blowup := hprinc.isRegular_source
  have hmod : IsModification f := isModification_blowupToBase_affinePlaneOriginIdealSheaf
  have hniso : ¬ IsIso f := not_isIso_blowupToBase_affinePlaneOriginIdealSheaf
  let I₀ : Ideal A := coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)
  let P : Scheme.{0} := Proj (reesAlgebra.grade I₀)
  let π : P ⟶ X := Proj.toSpecZero (reesAlgebra.grade I₀) ≫
    Spec.map (reesAlgebra.gradeZeroEquiv I₀).toCommRingCatIso.hom
  let _ : P.Over (Spec (.of ℚ)) := ⟨π ≫ (X ↘ Spec (.of ℚ))⟩
  have : originBlowupProjIso.hom.IsOver (Spec (.of ℚ)) := ⟨by
    change originBlowupProjIso.hom ≫ f ≫ (X ↘ Spec (.of ℚ)) = π ≫ (X ↘ Spec (.of ℚ))
    rw [← Category.assoc, originBlowupProjIso_hom_blowupToBase]⟩
  have hI_ofTop : I = Scheme.IdealSheafData.ofIdealTop (I₀.map (Scheme.ΓSpecIso (.of A)).inv.hom) :=
    by rw [show I₀ = _ from coordCenterIdeal_fin2_rat_eq]; rfl
  let B : Fin 2 → Type := fun i ↦
    I₀.affineBlowup (MvPolynomial.X (R := ℚ) i) (Localization.Away (MvPolynomial.X (R := ℚ) i))
  have hmemI₀ (i : Fin 2) : MvPolynomial.X (R := ℚ) i ∈ I₀ := by
    rw [show I₀ = _ from coordCenterIdeal_def ℚ le_rfl]; exact Ideal.subset_span ⟨i, rfl⟩
  let g : ∀ i : Fin 2, Spec (.of (B i)) ⟶ P := fun i ↦
    affineBlowupι (Localization.Away (MvPolynomial.X (R := ℚ) i)) (hmemI₀ i)
  have hg_comp (i : Fin 2) : g i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A (B i))) :=
    affineBlowupι_toSpecZero (Localization.Away (MvPolynomial.X (R := ℚ) i)) (hmemI₀ i)
  have hg_over (i : Fin 2) : (g i).IsOver (Spec (.of ℚ)) := ⟨by
    change g i ≫ π ≫ (X ↘ Spec (.of ℚ)) = Spec (.of (B i)) ↘ Spec (.of ℚ)
    rw [← Category.assoc, hg_comp i, specOverSpec_over, specOverSpec_over, ← Spec.map_comp]; rfl⟩
  have hcov : (⨆ i : Fin 2, (g i).opensRange) = ⊤ :=
    iSup_opensRange_affineBlowupι (I := I₀) (s := fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)
      (by rw [show I₀ = _ from coordCenterIdeal_def ℚ le_rfl]; rfl)
  have hncE : E.IsNormalCrossings ℚ := by
    refine Scheme.IdealSheafData.IsNormalCrossings.of_isIso (f := originBlowupProjIso.hom) ?_
    have hEπ : E.comap originBlowupProjIso.hom = I.comap π := by
      change (I.comap f).comap originBlowupProjIso.hom = I.comap π
      rw [← Scheme.IdealSheafData.comap_comp, originBlowupProjIso_hom_blowupToBase]
    rw [hEπ]
    refine isNormalCrossings_of_openCover_affine B g hg_over hcov
      (fun i ↦ (((coordBoundaryIdeal ℚ (Nat.zero_le 2)) * I₀).map (algebraMap A (B i))).radical)
      (fun i ↦ ?_) (fun i ↦ coordBlowupAlgebraicChart ℚ (le_rfl : 2 ≤ 2) (Nat.zero_le 2) i)
    rw [← Scheme.IdealSheafData.comap_comp, hg_comp i, hI_ofTop,
      Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_map, ← CommRingCat.hom_comp,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      ← Ideal.map_map]
    congr 2
    have htop0 : coordBoundaryIdeal ℚ (Nat.zero_le 2) = ⊤ := by
      rw [coordBoundaryIdeal_def, Finset.univ_eq_empty, Finset.prod_empty, Ideal.span_singleton_one]
    rw [htop0, Ideal.top_mul, Ideal.map_algebraMap_affineBlowup (hmemI₀ i)]
    symm; rw [Ideal.radical_eq_iff]
    let e := (coordBlowupAlgEquiv ℚ (le_rfl : 2 ≤ 2) i).toRingEquiv
    have hprime : Prime (algebraMap A (B i) (MvPolynomial.X i)) := by
      have heq := coordBlowupAlgEquiv_apply_X_eq_of_eq ℚ (le_rfl : 2 ≤ 2) i
      change e (MvPolynomial.X i) = algebraMap A (B i) (MvPolynomial.X i) at heq
      rw [← heq]
      exact (MulEquiv.prime_iff e.toMulEquiv).mpr MvPolynomial.prime_X
    exact ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime).isRadical
  have hlog : IsLogResolution ℚ I f :=
    { toIsPrincipalization := hprinc
      isNormalCrossings_radical_comap := by
        change E.radical.IsNormalCrossings ℚ; rwa [hncE.radical_eq] }
  have hrad_tot : ((I.comap f) * (D.comap f) * E).radical = ((D * I).comap f).radical := by
    rw [Scheme.IdealSheafData.comap_mul]
    refine le_antisymm ?_ ?_
    · intro U; refine Ideal.radical_mono ?_
      change (E * D.comap f * E).ideal U ≤ (D.comap f * E).ideal U
      rw [mul_comm E (D.comap f), Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      exact Ideal.mul_le_left
    · rintro U x ⟨k, hk⟩; refine ⟨2 * k, ?_⟩
      rw [two_mul, pow_add]
      change x ^ k ∈ (D.comap f * E).ideal U at hk
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hk
      change x ^ k * x ^ k ∈ (E * D.comap f * E).ideal U
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, Pi.mul_apply, mul_comm (E.ideal U) ((D.comap f).ideal U)]
      exact Ideal.mul_mem_mul hk (Ideal.mul_le_right hk)
  have hncTot : ((I.comap f) * (D.comap f) * E).radical.IsNormalCrossings ℚ := by
    rw [hrad_tot]
    refine Scheme.IdealSheafData.IsNormalCrossings.of_isIso (f := originBlowupProjIso.hom) ?_
    rw [comap_radical_of_isOpenImmersion, ← Scheme.IdealSheafData.comap_comp,
      originBlowupProjIso_hom_blowupToBase]
    refine isNormalCrossings_of_openCover_affine B g hg_over hcov
      (fun i ↦ (((coordBoundaryIdeal ℚ (by decide : 1 ≤ 2)) * I₀).map
        (algebraMap A (B i))).radical)
      (fun i ↦ ?_) (fun i ↦ coordBlowupAlgebraicChart ℚ (le_rfl : 2 ≤ 2) (by decide : 1 ≤ 2) i)
    rw [comap_radical_of_isOpenImmersion, ← Scheme.IdealSheafData.comap_comp, hg_comp i]
    have hDI_ofTop : D * I = Scheme.IdealSheafData.ofIdealTop
        (((coordBoundaryIdeal ℚ (by decide : 1 ≤ 2)) * I₀).map
          (Scheme.ΓSpecIso (.of A)).inv.hom) := by
      refine Scheme.IdealSheafData.ext_of_isAffine ?_
      change D.ideal ⟨⊤, isAffineOpen_top _⟩ * I.ideal ⟨⊤, isAffineOpen_top _⟩ = _
      rw [show D = affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0) from rfl,
        ideal_top_affinePlanePrincipalIdealSheafRat, hI_ofTop]
      simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
        CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id, Ideal.map_mul]
      rw [coordBoundaryIdeal_def, Fin.prod_univ_one]; rfl
    rw [hDI_ofTop, Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_map, ← CommRingCat.hom_comp,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      ← Ideal.map_map, radical_ofIdealTop_map_ΓSpecIso_inv]
  have hExc : (E.support : Set I.blowup) = f.exceptionalLocus := by
    have hle_max : I.support.compl ≤ f.maxIsoOpen := f.le_maxIsoOpen_iff.mpr
      (I.isIso_blowupToBase_restrict_of_disjoint_support disjoint_compl_left)
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (by
      rw [f.exceptionalLocus_eq_preimage_compl]
      have hsub : (f.maxIsoOpen : Set X)ᶜ ⊆ (I.support : Set X) :=
        fun x hx ↦ by by_contra hnx; exact hx (hle_max hnx)
      exact (Set.preimage_mono hsub).trans_eq (congrArg SetLike.coe (I.support_comap f)).symm)
    rw [f.mem_exceptionalLocus_iff]; intro hfy_max
    have hfy_supp : f y ∈ (I.support : Set X) := by
      change y ∈ (I.comap f).support at hy; rwa [I.support_comap] at hy
    have hker : RingHom.ker (MvPolynomial.constantCoeff : A →+* ℚ) = I₀ := by
      rw [MvPolynomial.ker_constantCoeff, MvPolynomial.idealOfVars,
        show I₀ = _ from coordCenterIdeal_fin2_rat_eq]
      congr 1; ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact Or.inl hj.symm; exact Or.inr hj.symm],
        by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
    have hmaxI₀ : I₀.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective _
      fun q ↦ ⟨MvPolynomial.C q, MvPolynomial.constantCoeff_C (Fin 2) q⟩
    have hpt (z : X) (hz : z ∈ (I.support : Set X)) : z.asIdeal = I₀ := by
      have hzero := (I.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) trivial).mp hz
      have hleI : I₀ ≤ z.asIdeal := fun a ha ↦ by
        by_contra hna
        have ha' : (Scheme.ΓSpecIso (.of A)).inv a ∈ I.ideal ⟨⊤, isAffineOpen_top _⟩ := by
          rw [hI_ofTop]; simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
            CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
          exact Ideal.mem_map_of_mem _ ha
        have hnb := (X.mem_zeroLocus_iff _ z).mp hzero _ ha'
        rw [basicOpen_eq_of_affine] at hnb; exact hnb hna
      exact (hmaxI₀.eq_of_le z.isPrime.ne_top hleI).symm
    have hmax_top : f.maxIsoOpen = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      by_cases hx : x ∈ (I.support : Set X)
      · exact (PrimeSpectrum.ext ((hpt x hx).trans (hpt (f y) hfy_supp).symm) : x = f y) ▸ hfy_max
      · exact hle_max hx
    exact hniso (f.maxIsoOpen_eq_top_iff.mp hmax_top)
  exact ⟨isNormalCrossings_xAxis_affinePlaneRat, IsPrincipalization.dense_support_compl I f,
    hlog, isBlowupTower_one_blowupToBase I, hniso, hncE, hncTot, hExc⟩

end EmbeddedLogPrincipalizationBaseCase

/-! ### 4. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- The fat point `Spec (.of (DualNumber ℚ))` has empty regular locus. -/
theorem regularLocus_spec_dualNumberRat_eq_empty :
    (Spec (.of (DualNumber ℚ))).regularLocus = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    (isRegularLocalRing_stalk_Spec_iff (.of (DualNumber ℚ)) p).mp (Scheme.mem_regularLocus.mp hp)
  have : IsDomain (Localization.AtPrime p.asIdeal) := TauCeti.IsRegularLocalRing.isDomain
  have h0 : algebraMap (DualNumber ℚ) (Localization.AtPrime p.asIdeal) DualNumber.eps = 0 :=
    isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, DualNumber.eps_pow_two, map_zero]⟩
  obtain ⟨⟨s, hs⟩, hse⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ _).mp h0
  have hfst : s.fst ≠ 0 := fun hfst0 ↦ by
    have hsq : s ^ 2 = 0 := by
      rw [sq]; ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hfst0]
    exact hs (p.isPrime.mem_of_pow_mem 2 (hsq.symm ▸ p.asIdeal.zero_mem))
  have hsnd := congrArg TrivSqZeroExt.snd hse
  simp only [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, mul_one,
    smul_eq_mul, MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_zero] at hsnd
  exact hfst hsnd

/-- The fat point `Spec (.of (DualNumber ℚ))` admits no desingularization. -/
theorem not_admitsDesingularization_spec_dualNumberRat :
    ¬ AdmitsDesingularization (Spec (.of (DualNumber ℚ))) :=
  not_admitsDesingularization_of_regularLocus_eq_empty regularLocus_spec_dualNumberRat_eq_empty

/-- The fat point `Spec (.of (DualNumber ℚ))` admits no strong resolution of singularities. -/
theorem not_admitsStrongResolution_spec_dualNumberRat :
    ¬ AdmitsStrongResolution (Spec (.of (DualNumber ℚ))) :=
  not_admitsStrongResolution_of_regularLocus_eq_empty regularLocus_spec_dualNumberRat_eq_empty

/-- The doubled affine line `Spec (.of (DualNumber ℚ)[X])` is not a reduced scheme. -/
theorem not_isReduced_spec_dualNumberRatPoly :
    ¬ IsReduced (Spec (.of (DualNumber ℚ)[X])) := by
  intro hred
  have : _root_.IsReduced (DualNumber ℚ)[X] :=
    (affine_isReduced_iff (.of (DualNumber ℚ)[X])).mp hred
  have h0 : Polynomial.C (DualNumber.eps : DualNumber ℚ) = 0 :=
    isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, DualNumber.eps_pow_two, map_zero]⟩
  have h1 : (DualNumber.eps : DualNumber ℚ) = 0 :=
    Polynomial.C_injective (h0.trans (map_zero _).symm)
  exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h1 : (1 : ℚ) = 0)

/-- The doubled affine line `Spec (.of (DualNumber ℚ)[X])` has empty regular locus. -/
theorem regularLocus_spec_dualNumberRatPoly_eq_empty :
    (Spec (.of (DualNumber ℚ)[X])).regularLocus = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    (isRegularLocalRing_stalk_Spec_iff (.of (DualNumber ℚ)[X]) p).mp (Scheme.mem_regularLocus.mp hp)
  have : IsDomain (Localization.AtPrime p.asIdeal) := TauCeti.IsRegularLocalRing.isDomain
  let cEps : (DualNumber ℚ)[X] := Polynomial.C DualNumber.eps
  have hcEps2 : cEps ^ 2 = 0 := by rw [← map_pow, DualNumber.eps_pow_two, map_zero]
  have h0 : algebraMap (DualNumber ℚ)[X] (Localization.AtPrime p.asIdeal) cEps = 0 :=
    isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, hcEps2, map_zero]⟩
  obtain ⟨⟨s, hs⟩, hse⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ _).mp h0
  by_cases hfst : ∀ n : ℕ, (s.coeff n).fst = 0
  · have hsq : s ^ 2 = 0 := by
      rw [sq]; refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun n ↦ ?_)
      rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun ab _ ↦ ?_
      ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hfst ab.1, hfst ab.2]
    exact hs (p.isPrime.mem_of_pow_mem 2 (hsq.symm ▸ p.asIdeal.zero_mem))
  · push Not at hfst
    obtain ⟨n, hn⟩ := hfst
    have hc := congrArg (fun f : (DualNumber ℚ)[X] ↦ (f.coeff n).snd) hse
    simp only [cEps, Polynomial.coeff_mul_C, Polynomial.coeff_zero, TrivSqZeroExt.snd_mul,
      DualNumber.fst_eps, DualNumber.snd_eps, mul_one, smul_eq_mul, MulOpposite.op_zero, zero_smul,
      add_zero, TrivSqZeroExt.snd_zero] at hc
    exact hn hc

/-- The doubled affine line `Spec (.of (DualNumber ℚ)[X])` admits no desingularization. -/
theorem not_admitsDesingularization_spec_dualNumberRatPoly :
    ¬ AdmitsDesingularization (Spec (.of (DualNumber ℚ)[X])) :=
  not_admitsDesingularization_of_regularLocus_eq_empty regularLocus_spec_dualNumberRatPoly_eq_empty

/-- **Reducedness sharpness witness**: `Spec (.of (DualNumber ℚ)[X])` is a nontrivial, separated,
quasi-compact, locally-of-finite-type `ℚ`-scheme that is not reduced and admits neither a
desingularization nor a strong resolution of singularities. -/
theorem exists_nontrivial_nonreduced_separated_finiteType_not_admitsDesingularization :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))),
      Nontrivial X ∧ IsSeparated (X ↘ Spec (.of ℚ)) ∧ QuasiCompact (X ↘ Spec (.of ℚ)) ∧
        LocallyOfFiniteType (X ↘ Spec (.of ℚ)) ∧ ¬ IsReduced X ∧
        ¬ AdmitsDesingularization X ∧ ¬ AdmitsStrongResolution X := by
  let X : Scheme.{0} := Spec (.of (DualNumber ℚ)[X])
  have hnt : Nontrivial X := nontrivial_spec_of_ringHom_poly
    (Polynomial.mapRingHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)
    (x := Polynomial.X) (by rw [Polynomial.coe_mapRingHom, Polynomial.map_X])
  have hftD : Algebra.FiniteType ℚ (DualNumber ℚ) := by
    refine ⟨⟨{DualNumber.eps}, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
    have hz : z = algebraMap ℚ (DualNumber ℚ) z.fst +
        algebraMap ℚ (DualNumber ℚ) z.snd * DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Finset.mem_singleton_self _)))
  have hlft : LocallyOfFiniteType (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.trans hftD inferInstance))
  exact ⟨X, inferInstance, hnt, by rw [specOverSpec_over]; infer_instance,
    by rw [specOverSpec_over]; infer_instance, hlft, not_isReduced_spec_dualNumberRatPoly,
    not_admitsDesingularization_spec_dualNumberRatPoly,
    not_admitsStrongResolution_of_regularLocus_eq_empty
      regularLocus_spec_dualNumberRatPoly_eq_empty⟩

/-- **Nowhere-dense support sharpness witness**: on `𝔸¹_ℚ = Spec (.of ℚ[X])`, the zero ideal sheaf
`⊥` has empty support complement and admits no log resolution over `ℚ`. -/
theorem not_exists_isLogResolution_bot_affineLineRat :
    let X : Scheme.{0} := Spec (.of ℚ[X])
    Nontrivial X ∧ Smooth (X ↘ Spec (.of ℚ)) ∧ IsSeparated (X ↘ Spec (.of ℚ)) ∧
      QuasiCompact (X ↘ Spec (.of ℚ)) ∧
      ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) ∧
      ¬ ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ))),
        IsLogResolution ℚ (⊥ : X.IdealSheafData) f := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ[X])
  have hnt : Nontrivial X := nontrivial_spec_of_ringHom_poly (RingHom.id ℚ[X]) rfl
  have hsm : Smooth (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr
      (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1))))
  have hnd : ¬ Dense ((⊥ : X.IdealSheafData).support.compl : Set X) := fun hd ↦ by
    rw [Scheme.IdealSheafData.support_bot] at hd; obtain ⟨_, hx⟩ := hd.nonempty; exact hx trivial
  refine ⟨hnt, hsm, by rw [specOverSpec_over]; infer_instance,
    by rw [specOverSpec_over]; infer_instance, hnd, fun ⟨_, _, f, _, hlog⟩ ↦
      not_isLogResolution_bot ℚ f hlog⟩

/-- **SNC boundary sharpness witness**: on `𝔸²_ℚ` with `I = ⊤` and the reduced cuspidal cubic
boundary `D = (X₁² - X₀³)`, no log resolution `f : Y ⟶ 𝔸²_ℚ` of `(𝔸²_ℚ, ⊤)` over `ℚ` with
`(E.support : Set Y) = f.exceptionalLocus` can make `((⊤.comap f) * (D.comap f) * E).radical` an
algebraic normal crossings divisor over `ℚ`. -/
theorem not_exists_embeddedLogPrincipalization_cuspidalBoundary_affinePlaneRat :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let D : X.IdealSheafData :=
      affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)
    ¬ D.IsNormalCrossings ℚ ∧ Dense ((⊤ : X.IdealSheafData).support.compl : Set X) ∧
      ¬ ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
        (E : Y.IdealSheafData),
        IsLogResolution ℚ (⊤ : X.IdealSheafData) f ∧
          (((⊤ : X.IdealSheafData).comap f) * (D.comap f) * E).radical.IsNormalCrossings ℚ ∧
          (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let D : X.IdealSheafData :=
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)
  have hnotD : ¬ D.IsNormalCrossings ℚ := not_isNormalCrossings_cuspidalCubic_affinePlaneRat
  refine ⟨hnotD, by
    rw [Scheme.IdealSheafData.support_top, Closeds.coe_compl, Closeds.coe_bot, Set.compl_empty]
    exact dense_univ, ?_⟩
  rintro ⟨Y, _, f, _, E, hlog, hnc, hsupp⟩
  have : Smooth (Y ↘ Spec (.of ℚ)) := by
    simpa only [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.radical_top,
      Scheme.IdealSheafData.isNormalCrossings_top_iff] using hlog.isNormalCrossings_radical_comap
  have hstrong : IsStrongResolution f := (isLogResolution_top_iff ℚ f).mp hlog
  have : IsRegular X := isNormalCrossings_coordCross_affinePlaneRat.isRegular
  have : IsIso f := IsStrongResolution.isIso_of_isRegular f
  have hEtop : E = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff E).mp <|
    SetLike.coe_injective (by rw [hsupp, f.exceptionalLocus_eq_empty_of_isIso, Closeds.coe_bot])
  have hDrad : D.radical = D :=
    D.isReduced_subscheme_iff_radical_eq.mp isReduced_subscheme_cuspidalCubic_affinePlaneRat
  rw [Scheme.IdealSheafData.comap_top, idealSheaf_top_mul, hEtop, idealSheaf_mul_top,
    ← comap_radical_of_isOpenImmersion, hDrad] at hnc
  exact hnotD (Scheme.IdealSheafData.IsNormalCrossings.of_isIso hnc)

end SharpnessCounterexamples

end AlgebraicGeometry
