module

public import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.RelativeProj.BaseChange.SymmetricAlgebra
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Basic
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Positivity
public import PaperLib.AlgebraicGeometry.TangentPositivity.FreeBundleMap
public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjBundleTrivial
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import PaperLib.AlgebraicGeometry.WeilDivisor.PolynomialHomotopy
public import PaperLib.AlgebraicGeometry.WeilDivisor.ProjectiveSpace.Basic
public import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback
public import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.Flat.LocalCriterion

/-!
# Picard and Class Group Lemmas for Trivial Projective Bundles

Develops class group and Picard group ingredients for trivial projective bundles
`ℙ_Y(𝒪_Y^{⊕(n+1)})` over a smooth projective variety `Y` over a field `K`:
`exists_zsmul_eq_projectiveSpaceTwistingOne` (`Pic(ℙⁿ_K)` generation by `[𝒪(1)]`),
`flat_freeProjToBase`/`flat_freeProjMap`/`freeBundle_smooth_properties` (flatness and regularity),
`weilClassGroupEquivPicardOfRegular_flatPullback` (compatibility with flat pullback),
`flatClassGroupPullback_proj_open_surjective` (`Cl(Y) → Cl(α⁻¹(D₊(X₀)))` via Nagata localization
and polynomial homotopy), and `codimensionOnePoint_notMem_basicOpen_zero_unique` (uniqueness of
the codimension-one point outside `α⁻¹(D₊(X₀))` and its identification with the ramified pullback).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite Order Polynomial IsLocalRing
open scoped TensorProduct
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjectiveSpaceGenerator

private noncomputable def projLineToProjNHom (K : Type u) (n : ℕ) [Field K] [NeZero n] :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) :=
  let ι₂ : Fin 2 → Fin (n + 1) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ
    (Nat.pos_of_ne_zero (NeZero.ne n)))⟩
  SymmetricAlgebra.gradedMap K (LinearMap.funLeft K K ι₂)

private lemma projLineToProjNHom_surjective (K : Type u) (n : ℕ) [Field K] [NeZero n] :
    Function.Surjective (projLineToProjNHom K n) := fun x ↦ by
  let ι₂ : Fin 2 → Fin (n + 1) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ
    (Nat.pos_of_ne_zero (NeZero.ne n)))⟩
  let π : (Fin (n + 1) → K) →ₗ[K] (Fin 2 → K) := LinearMap.funLeft K K ι₂
  have hπ : Function.Surjective π := fun w ↦
    ⟨fun j ↦ if hj : j.1 < 2 then w ⟨j.1, hj⟩ else 0, funext fun i ↦ by
      fin_cases i <;> simp [π, ι₂]⟩
  obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective K π hπ x
  exact ⟨y, SymmetricAlgebra.gradedMap_apply K π y⟩

private noncomputable def projectiveLineToProjectiveSpace (K : Type u) (n : ℕ) [Field K]
    [NeZero n] :
    projectiveLine K ⟶ projectiveSpace K n :=
  Proj.map (projLineToProjNHom K n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projLineToProjNHom_surjective K n)) ≫
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))).hom

private noncomputable def projectiveSpaceLineDegreeHom (K : Type u) (n : ℕ) [Field K]
    [NeZero n] :
    Additive (LineBundleClass (projectiveSpace K n)) →+ ℤ :=
  (projectiveLine.picardDegreeEquiv K).toAddMonoidHom.comp
    (MonoidHom.toAdditive (LineBundleClass.pullbackHom (projectiveLineToProjectiveSpace K n)))

private lemma projectiveSpaceLineDegreeHom_twistingOne (K : Type u) (n : ℕ) [Field K]
    [NeZero n] :
    projectiveSpaceLineDegreeHom K n
      (Additive.ofMul (LineBundleClass.mk (projectiveSpaceTwistingOne K n))) = 1 := by
  have hpb : LineBundleClass.pullback (projectiveLineToProjectiveSpace K n)
      (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1, inferInstance⟩ := by
    rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, projectiveLineToProjectiveSpace, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨Proj.pullbackTwistingSheafIso (projLineToProjNHom K n)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projLineToProjNHom_surjective K n))
      (_root_.SymmetricAlgebra.ι K (Fin (n + 1) → K))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K))
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) id (by simp)) 1⟩
  simp only [projectiveSpaceLineDegreeHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    MonoidHom.toAdditive_apply_apply, LineBundleClass.pullbackHom_apply, hpb,
    projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
    LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]

/-- Every element of `Pic(ℙⁿ_K)` (`n ≥ 1`) is an integer power of `[𝒪_{ℙⁿ_K}(1)]`. -/
theorem exists_zsmul_eq_projectiveSpaceTwistingOne (K : Type u) (n : ℕ) [Field K] [NeZero n]
    (x : Additive (LineBundleClass (projectiveSpace K n))) :
    ∃ k : ℤ,
      x = k • Additive.ofMul (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) := by
  let g : Additive (LineBundleClass (projectiveSpace K n)) :=
    (projectiveSpacePicardEquivInt K n).symm 1
  have hg : ∀ y : Additive (LineBundleClass (projectiveSpace K n)), ∃ k : ℤ, y = k • g :=
    fun y ↦ ⟨projectiveSpacePicardEquivInt K n y, by
      rw [← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply]⟩
  let h := Additive.ofMul (LineBundleClass.mk (projectiveSpaceTwistingOne K n))
  obtain ⟨m, hm⟩ := hg h
  obtain ⟨k, rfl⟩ := hg x
  have hm1 : m * projectiveSpaceLineDegreeHom K n g = 1 := by
    have h1 := congrArg (projectiveSpaceLineDegreeHom K n) hm
    rw [projectiveSpaceLineDegreeHom_twistingOne, map_zsmul, smul_eq_mul] at h1
    exact h1.symm
  have hm_sq : m * m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hm1 with rfl | rfl <;> norm_num
  refine ⟨k * m, ?_⟩
  change k • g = (k * m) • h
  rw [hm, smul_smul, mul_assoc, hm_sq, mul_one]

end ProjectiveSpaceGenerator

section BundleGeometry

private lemma isSmoothProjectiveVarietyOver_projSpace (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).IsSmoothProjectiveVarietyOver K := by
  let e : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) ≅
      projectiveSpace K n :=
    projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))
  have : e.symm.hom.IsOver (Spec (.of K)) := ⟨by
    change e.inv ≫ _ = _
    exact comp_over e.inv (Spec (.of K))⟩
  exact (Scheme.isSmoothProjectiveVarietyOver_iff_of_iso K e.symm).mpr inferInstance

private lemma flat_over_spec_field {K : Type u} [Field K] {W : Scheme.{u}}
    (f : W ⟶ Spec (.of K)) : Flat f := by
  have _ : Subsingleton (Spec (.of K)) := ⟨fun a b ↦ PrimeSpectrum.ext
    ((_root_.Ideal.eq_bot_or_top a.asIdeal).resolve_right a.isPrime.ne_top |>.trans
      ((_root_.Ideal.eq_bot_or_top b.asIdeal).resolve_right b.isPrime.ne_top).symm)⟩
  infer_instance

lemma flat_freeProjToBase (K : Type u) [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (.of K))] (n : ℕ) :
    Flat (Y.projectiveBundleToBase (freeQcoh Y n)) := by
  have _ : Flat (projectiveSpace K n ↘ Spec (.of K)) :=
    flat_over_spec_field (projectiveSpace K n ↘ Spec (.of K))
  exact MorphismProperty.of_isPullback (P := @Flat)
    (isPullback_freeProjMap (K := K) (Y := Y) n).flip inferInstance

lemma flat_freeProjMap (K : Type u) [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (.of K))] (n : ℕ) :
    Flat (freeProjMap Y K n) := by
  have _ : Flat (Y ↘ Spec (.of K)) := flat_over_spec_field (Y ↘ Spec (.of K))
  exact MorphismProperty.of_isPullback (P := @Flat)
    (isPullback_freeProjMap (K := K) (Y := Y) n) inferInstance

lemma freeBundle_smooth_properties (K : Type u) [Field K] [IsAlgClosed K]
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [hY : Y.IsSmoothProjectiveVarietyOver K] (n : ℕ) :
    let P := Y.projectiveBundle (freeQcoh Y n)
    IsIntegral P ∧ AlgebraicGeometry.IsNoetherian P ∧
      TauCeti.AlgebraicGeometry.IsRegular P := by
  intro P
  have _ : (projectiveSpace K n).IsSmoothProjectiveVarietyOver K :=
    isSmoothProjectiveVarietyOver_projSpace K n
  let _ : Y.IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed (X := Y) K
  let _ : (projectiveSpace K n).IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed
      (X := projectiveSpace K n) K
  have hProd : (Y.prodOverField K (projectiveSpace K n)).IsSmoothProperVarietyOver K :=
    inferInstance
  have hpb := isPullback_freeProjMap (K := K) (Y := Y) n
  let e : P ≅ Y.prodOverField K (projectiveSpace K n) := hpb.isoPullback
  let _ : Scheme.Over P (Spec (.of K)) :=
    ⟨Y.projectiveBundleToBase (freeQcoh Y n) ≫ (Y ↘ Spec (.of K))⟩
  have : e.hom.IsOver (Spec (.of K)) := ⟨by
    change hpb.isoPullback.hom ≫ pullback.fst _ _ ≫ (Y ↘ Spec (.of K)) =
      Y.projectiveBundleToBase (freeQcoh Y n) ≫ (Y ↘ Spec (.of K))
    rw [hpb.isoPullback_hom_fst_assoc]⟩
  have hP : P.IsSmoothVarietyOver K :=
    (Scheme.isSmoothVarietyOver_iff_of_iso K e).mpr hProd.toIsSmoothVarietyOver
  exact ⟨hP.toIsIntegral, Scheme.IsVarietyOver.isNoetherian K,
    Scheme.IsSmoothVarietyOver.isRegular K⟩

end BundleGeometry

section ClassGroupCompatibility

open TauCeti.AlgebraicGeometry.SchemeWeilDivisor

private lemma ramifiedPullback_iso_inv {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    [AlgebraicGeometry.IsNoetherian Z] (e : X ≅ Z)
    (D : SchemeWeilDivisor X) :
    ramifiedPullback e.inv D = Finsupp.domCongr (isoCodimOneEquiv e) D := by
  ext z
  have hz : coheight (e.inv z.1) = 1 :=
    (coheight_eq_of_isOpenImmersion e.inv).trans z.2
  rw [coeff_ramifiedPullback_of_coheight_eq_one e.inv D hz,
    e.inv.ramificationIdxAt_of_isOpenImmersion z.1, Nat.cast_one, one_mul]
  change WeilDivisor.coeff D ⟨e.inv z.1, hz⟩ =
    (Finsupp.domCongr (isoCodimOneEquiv e) D) z
  rw [Finsupp.domCongr_apply]
  rfl

private lemma flatClassGroupPullback_iso_inv {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Z]
    [IsNormalScheme X] [IsNormalScheme Z] (e : X ≅ Z) :
    flatClassGroupPullback e.inv = (isoWeilClassGroupEquiv e).toAddMonoidHom := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  rw [flatClassGroupPullback_divisorClass, ramifiedPullback_iso_inv]
  exact (isoWeilClassGroupEquiv_divisorClass e D).symm

private lemma flat_spec_mvPolynomial_C (R : Type u) [CommRing R] (n : ℕ) :
    Flat (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))))
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  infer_instance

private lemma flat_spec_polynomial_C (R : Type u) [CommRing R] :
    Flat (specPolynomialProj R) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  infer_instance

private lemma ringEquiv_map_maximalIdeal {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) : (maximalIdeal A).map (e : A →+* B) = maximalIdeal B :=
  eq_maximalIdeal ((maximalIdeal.isMaximal A).map_of_surjective_of_ker_le e.surjective
    fun _ hx ↦ by
      rw [RingHom.mem_ker, map_eq_zero_iff e e.injective] at hx; rw [hx]; exact zero_mem _)

private lemma map_maximalIdeal_specPolynomialProj {R : Type u} [CommRing R]
    [IsNoetherianRing R] (y : CodimensionOnePoint (Spec (.of R))) :
    let P := (polynomialCodimOneMap R y).1
    (maximalIdeal ((Spec (.of R)).presheaf.stalk (specPolynomialProj R P))).map
        ((specPolynomialProj R).stalkMap P).hom =
      maximalIdeal ((Spec (.of R[X])).presheaf.stalk P) := by
  intro P
  let f := specPolynomialProj R
  have : (f P : PrimeSpectrum R).asIdeal.IsPrime := (f P : PrimeSpectrum R).isPrime
  have : (P : PrimeSpectrum R[X]).asIdeal.IsPrime := (P : PrimeSpectrum R[X]).isPrime
  have hfP : (y.1 : PrimeSpectrum R).asIdeal = (f P : PrimeSpectrum R).asIdeal :=
    (_root_.Ideal.comap_C_map_C (y.1 : PrimeSpectrum R).asIdeal).symm
  have hcomp : (f.stalkMap P).hom =
      (Spec.stalkIso (.of R[X]) P).inv.hom.comp
        ((Localization.localRingHom (f P : PrimeSpectrum R).asIdeal
            (P : PrimeSpectrum R[X]).asIdeal Polynomial.C rfl).comp
          (Spec.stalkIso (.of R) (f P)).hom.hom) :=
    RingHom.ext fun z ↦ (Scheme.localRingHom_comp_stalkIso_apply
      (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) P z).symm
  have hmR : (maximalIdeal ((Spec (.of R)).presheaf.stalk (f P))).map
      (Spec.stalkIso (.of R) (f P)).hom.hom =
      maximalIdeal (Localization.AtPrime (f P : PrimeSpectrum R).asIdeal) :=
    ringEquiv_map_maximalIdeal (Spec.stalkIso (.of R) (f P)).commRingCatIsoToRingEquiv
  have hmRX : (maximalIdeal (Localization.AtPrime (P : PrimeSpectrum R[X]).asIdeal)).map
      (Spec.stalkIso (.of R[X]) P).inv.hom =
      maximalIdeal ((Spec (.of R[X])).presheaf.stalk P) :=
    ringEquiv_map_maximalIdeal (Spec.stalkIso (.of R[X]) P).symm.commRingCatIsoToRingEquiv
  rw [hcomp, ← _root_.Ideal.map_map, ← _root_.Ideal.map_map, hmR, ← hmRX]
  congr 1
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (f P : PrimeSpectrum R).asIdeal
      (Localization.AtPrime (f P : PrimeSpectrum R).asIdeal),
    ← IsLocalization.AtPrime.map_eq_maximalIdeal (P : PrimeSpectrum R[X]).asIdeal
      (Localization.AtPrime (P : PrimeSpectrum R[X]).asIdeal),
    _root_.Ideal.map_map]
  change _root_.Ideal.map _ (f P : PrimeSpectrum R).asIdeal =
    _root_.Ideal.map (algebraMap R[X] (Localization.AtPrime (P : PrimeSpectrum R[X]).asIdeal))
      ((y.1 : PrimeSpectrum R).asIdeal.map Polynomial.C)
  rw [hfP, _root_.Ideal.map_map]; congr 1; ext r
  exact Localization.localRingHom_to_map (f P : PrimeSpectrum R).asIdeal
    (P : PrimeSpectrum R[X]).asIdeal Polynomial.C rfl r

private lemma polynomialWeilPullback_eq_ramifiedPullback (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (D : SchemeWeilDivisor (Spec (.of R))) :
    polynomialWeilPullback R D = ramifiedPullback (specPolynomialProj R) D := by
  have _ : Flat (specPolynomialProj R) := flat_spec_polynomial_C R
  ext P
  by_cases hbot : (P.1 : PrimeSpectrum R[X]).asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥
  · have hgen : specPolynomialProj R P.1 = genericPoint (Spec (.of R)) :=
      (genericPoint_eq_bot_of_affine (.of R)).symm ▸ PrimeSpectrum.ext hbot
    have hne1 : coheight (specPolynomialProj R P.1) ≠ 1 := by
      rw [hgen, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint]
      exact zero_ne_one
    rw [coeff_polynomialWeilPullback_of_comap_eq_bot R D P hbot,
      coeff_ramifiedPullback_of_coheight_ne_one (specPolynomialProj R) D hne1]
  · obtain ⟨y, rfl⟩ := (range_polynomialCodimOneMap R).symm.subset hbot
    have hy := specPolynomialProj_polynomialCodimOneMap R y
    rw [coeff_polynomialWeilPullback_polynomialCodimOneMap,
      coeff_ramifiedPullback_of_coheight_eq_one (specPolynomialProj R) D (hy.symm ▸ y.2)]
    have hram : (specPolynomialProj R).ramificationIdxAt (polynomialCodimOneMap R y).1 = 1 := by
      have ⟨_, _, _, _, _, hpow, hpos⟩ := flat_stalkMap_dvr_and_maximalIdeal_pow
        (specPolynomialProj R) (polynomialCodimOneMap R y) (hy.symm ▸ y.2)
      change (_root_.Ideal.map ((specPolynomialProj R).stalkMap
        (polynomialCodimOneMap R y).1).hom
        (maximalIdeal ((Spec (.of R)).presheaf.stalk
          (specPolynomialProj R (polynomialCodimOneMap R y).1)))) = _ at hpow
      rw [map_maximalIdeal_specPolynomialProj y] at hpow
      have hdvr := IsNormalScheme.isDiscreteValuationRing_stalk (polynomialCodimOneMap R y).1
        (polynomialCodimOneMap R y).2
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
        ((Spec (.of R[X])).presheaf.stalk (polynomialCodimOneMap R y).1)
      have hsp := hpow.symm.trans (by rw [hϖ.maximalIdeal_eq])
      rw [hϖ.maximalIdeal_eq, _root_.Ideal.span_singleton_pow] at hsp
      have h1 : ϖ ∈ _root_.Ideal.span {ϖ ^ ((specPolynomialProj R).ramificationIdxAt
          (polynomialCodimOneMap R y).1)} := by
        rw [hsp]; exact _root_.Ideal.mem_span_singleton_self ϖ
      obtain ⟨c, hc⟩ := _root_.Ideal.mem_span_singleton.mp h1
      have hle : (specPolynomialProj R).ramificationIdxAt (polynomialCodimOneMap R y).1 ≤ 1 := by
        by_contra! hgt
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hgt
        have hpow_eq : ϖ ^ (specPolynomialProj R).ramificationIdxAt
            (polynomialCodimOneMap R y).1 = ϖ * ϖ ^ (k + 1) := by
          rw [hk, pow_add]; ring
        rw [hpow_eq, mul_assoc] at hc
        have hc' : ϖ * 1 = ϖ * (ϖ ^ (k + 1) * c) := (mul_one ϖ).trans hc
        have h1eq := mul_left_cancel₀ hϖ.ne_zero hc'
        have hunit : IsUnit (ϖ ^ (k + 1)) := isUnit_iff_exists_inv.mpr ⟨c, h1eq.symm⟩
        exact hϖ.not_isUnit (isUnit_pow_succ_iff.mp hunit)
      exact le_antisymm hle hpos
    rw [hram, Nat.cast_one, one_mul]
    exact congrArg (WeilDivisor.coeff D) (Subtype.ext hy.symm)

private lemma polynomialWeilClassGroupEquiv_eq_flat (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] :
    have : Flat (specPolynomialProj R) := flat_spec_polynomial_C R
    (polynomialWeilClassGroupEquiv R).toAddMonoidHom =
      flatClassGroupPullback (specPolynomialProj R) := by
  have _ : Flat (specPolynomialProj R) := flat_spec_polynomial_C R
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass_surjective c
  rw [AddEquiv.coe_toAddMonoidHom, polynomialWeilClassGroupEquiv_divisorClass,
    flatClassGroupPullback_divisorClass, polynomialWeilPullback_eq_ramifiedPullback]

private lemma mvPolynomialWeilClassGroupEquiv_eq_flat (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] :
    ∀ n : ℕ,
      have : Flat (Spec.map
          (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))) :=
        flat_spec_mvPolynomial_C R n
      (mvPolynomialWeilClassGroupEquiv R n).toAddMonoidHom =
        flatClassGroupPullback
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)))
  | 0 => by
    have _ : Flat (Spec.map
        (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 0) R))) :=
      flat_spec_mvPolynomial_C R 0
    rw [mvPolynomialWeilClassGroupEquiv_zero, ← flatClassGroupPullback_iso_inv]
    congr 1
  | n + 1 => by
    have _ : Flat (Spec.map
        (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))) :=
      flat_spec_mvPolynomial_C R n
    have _ : Flat (specPolynomialProj (MvPolynomial (Fin n) R)) :=
      flat_spec_polynomial_C (MvPolynomial (Fin n) R)
    have _ : Flat (Spec.map
        (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin (n + 1)) R))) :=
      flat_spec_mvPolynomial_C R (n + 1)
    refine AddMonoidHom.ext fun c ↦ ?_
    simp only [AddEquiv.coe_toAddMonoidHom, mvPolynomialWeilClassGroupEquiv_succ,
      AddEquiv.trans_apply]
    change isoWeilClassGroupEquiv _
        (polynomialWeilClassGroupEquiv (MvPolynomial (Fin n) R)
          (mvPolynomialWeilClassGroupEquiv R n c)) = _
    have h1 : (mvPolynomialWeilClassGroupEquiv R n) c = flatClassGroupPullback _ c :=
      DFunLike.congr_fun (mvPolynomialWeilClassGroupEquiv_eq_flat R n) c
    have h2 : ∀ x, polynomialWeilClassGroupEquiv (MvPolynomial (Fin n) R) x =
        flatClassGroupPullback (specPolynomialProj (MvPolynomial (Fin n) R)) x := fun x ↦
      DFunLike.congr_fun (polynomialWeilClassGroupEquiv_eq_flat (MvPolynomial (Fin n) R)) x
    have h3 : ∀ y, (isoWeilClassGroupEquiv
        (ringEquivSpecIso (MvPolynomial.finSuccEquiv R n).toRingEquiv)) y =
        flatClassGroupPullback
          (ringEquivSpecIso (MvPolynomial.finSuccEquiv R n).toRingEquiv).inv y := fun y ↦
      DFunLike.congr_fun (flatClassGroupPullback_iso_inv _).symm y
    rw [h1, h2, h3, ← AddMonoidHom.comp_apply, ← flatClassGroupPullback_comp,
      ← AddMonoidHom.comp_apply, ← flatClassGroupPullback_comp]
    congr 2
    rw [specPolynomialProj_def]
    change (Spec.map (CommRingCat.ofHom
          (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Polynomial.C :
            MvPolynomial (Fin n) R →+* Polynomial (MvPolynomial (Fin n) R)))) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin (n + 1)) R))
    rw [← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    change (MvPolynomial.finSuccEquiv R n).symm (Polynomial.C (MvPolynomial.C r)) =
      MvPolynomial.C r
    rw [← MvPolynomial.algebraMap_eq, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)
        (Polynomial (MvPolynomial (Fin n) R)), AlgEquiv.commutes]
    rfl

lemma weilClassGroupEquivPicardOfRegular_flatPullback {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] [IsRegular X] [IsRegular Y]
    (f : X ⟶ Y) [Flat f] (c : (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup) :
    Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular X (flatClassGroupPullback f c) =
      Additive.ofMul (LineBundleClass.pullback f
        (Additive.toMul (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular Y c))) := by
  have _ : IsNormalScheme X :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : IsNormalScheme Y :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  let cP := Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular Y c
  have hc : c = (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular Y).symm cP :=
    ((Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular Y).symm_apply_apply c).symm
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.divisorClass_surjective
    ((Scheme.CartierDivisor.classGroupAddEquivLineBundleClass Y).symm cP)
  have hL : cP = Additive.ofMul D.toLineBundleClass :=
    (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass Y).symm.injective
      (hD.symm.trans (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_symm_toLineBundleClass
        D).symm)
  have hc' : c = (WeilDivisor.OrderSystem.ofScheme Y).divisorClass D.toWeilDivisor := by
    rw [hc, hL, Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_symm_toLineBundleClass]
  rw [hc', flatClassGroupPullback_divisorClass, ← Scheme.CartierDivisor.toWeilDivisorHom_apply D,
    ← toWeilDivisor_pullback_eq_ramifiedPullback f D,
    Scheme.CartierDivisor.toWeilDivisorHom_apply,
    Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_divisorClass_toWeilDivisor,
    Scheme.CartierDivisor.toWeilDivisorHom_apply D,
    Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_divisorClass_toWeilDivisor,
    toMul_ofMul, Scheme.CartierDivisor.toLineBundleClass_pullback]

end ClassGroupCompatibility

section BundleCharts

private noncomputable def ringEquivSpecIso' {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Spec (.of B) ≅ Spec (.of A) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := RingHom.ext e.apply_symm_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := RingHom.ext e.symm_apply_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

private lemma isPullback_opens_inter {P X Y Z : Scheme.{u}}
    {π : P ⟶ X} {α : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback π α f g) (V : X.Opens) (U : Y.Opens) :
    let W : P.Opens := π ⁻¹ᵁ V ⊓ α ⁻¹ᵁ U
    IsPullback (π.resLE V W inf_le_left) (α.resLE U W inf_le_right)
      (V.ι ≫ f) (U.ι ≫ g) := by
  intro W
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · rw [Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, hpb.w]
  · intro s
    have hcone : (s.fst ≫ V.ι) ≫ f = (s.snd ≫ U.ι) ≫ g := by
      simpa only [Category.assoc] using s.condition
    let p : s.pt ⟶ P := hpb.isLimit.lift (PullbackCone.mk (s.fst ≫ V.ι) (s.snd ≫ U.ι) hcone)
    have hp1 : p ≫ π = s.fst ≫ V.ι := hpb.isLimit.fac _ WalkingCospan.left
    have hp2 : p ≫ α = s.snd ≫ U.ι := hpb.isLimit.fac _ WalkingCospan.right
    have hrange : Set.range p.base ⊆ Set.range W.ι.base := by
      rintro _ ⟨z, rfl⟩
      rw [W.range_ι]
      refine ⟨?_, ?_⟩
      · change π.base (p.base z) ∈ V
        have hz : π.base (p.base z) = V.ι.base (s.fst.base z) := by
          change (p ≫ π).base z = (s.fst ≫ V.ι).base z
          rw [hp1]
        rw [hz]
        exact (s.fst.base z).2
      · change α.base (p.base z) ∈ U
        have hz : α.base (p.base z) = U.ι.base (s.snd.base z) := by
          change (p ≫ α).base z = (s.snd ≫ U.ι).base z
          rw [hp2]
        rw [hz]
        exact (s.snd.base z).2
    exact IsOpenImmersion.lift W.ι p hrange
  · intro s
    rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι]
    dsimp only
    rw [← Category.assoc]
    exact (congrArg (· ≫ π) (IsOpenImmersion.lift_fac W.ι _ _)).trans
      (hpb.isLimit.fac _ WalkingCospan.left)
  · intro s
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι]
    dsimp only
    rw [← Category.assoc]
    exact (congrArg (· ≫ α) (IsOpenImmersion.lift_fac W.ι _ _)).trans
      (hpb.isLimit.fac _ WalkingCospan.right)
  · intro s m hm1 hm2
    rw [← cancel_mono W.ι]
    dsimp only
    refine (hpb.hom_ext ?_ ?_).trans (IsOpenImmersion.lift_fac W.ι _ _).symm
    · rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι π inf_le_left, reassoc_of% hm1]
      exact (hpb.isLimit.fac (PullbackCone.mk (s.fst ≫ V.ι) (s.snd ≫ U.ι) _)
        WalkingCospan.left).symm
    · rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι α inf_le_right, reassoc_of% hm2]
      exact (hpb.isLimit.fac (PullbackCone.mk (s.fst ≫ V.ι) (s.snd ≫ U.ι) _)
        WalkingCospan.right).symm

private noncomputable abbrev botHomIdeal (K : Type u) [CommRing K] (n : ℕ) :=
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

private noncomputable def projChartSpecIso (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceBasicOpen K n i).toScheme ≅ Spec (.of (MvPolynomial (Fin n) K)) :=
  (Proj.basicOpenIsoSpec (botHomIdeal K n).quotientGrading
      (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))
      ((botHomIdeal K n).mk_X_mem_quotientGrading i) Nat.one_pos) ≪≫
    (ringEquivSpecIso' (projectiveSpaceChartAwayEquiv K n i).toRingEquiv).symm

private lemma projChartSpecIso_inv_ι (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    (projChartSpecIso K n i).inv ≫ (projectiveSpaceBasicOpen K n i).ι =
      projectiveSpaceChartFromSpec K n i := by
  change (Spec.map (CommRingCat.ofHom (projectiveSpaceChartAwayEquiv K n i).toRingHom) ≫
      (Proj.basicOpenIsoSpec (botHomIdeal K n).quotientGrading
        (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))
        ((botHomIdeal K n).mk_X_mem_quotientGrading i) Nat.one_pos).inv) ≫
      (Proj.basicOpen (botHomIdeal K n).quotientGrading
        (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))).ι = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι, projectiveSpaceChartFromSpec_def]

private structure FreeBundleChartData {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ) (V : Y.Opens) (hV : IsAffineOpen V) (i : Fin (n + 1)) where
  iso : (Y.projectiveBundleToBase (freeQcoh Y n) ⁻¹ᵁ V ⊓
      freeProjMap Y K n ⁻¹ᵁ projectiveSpaceBasicOpen K n i).toScheme ≅
    Spec (.of (MvPolynomial (Fin n) Γ(Y, V)))
  inv_fst :
    iso.inv ≫ (Y.projectiveBundleToBase (freeQcoh Y n)).resLE V _ inf_le_left ≫ hV.isoSpec.hom =
      Spec.map (CommRingCat.ofHom MvPolynomial.C)
  inv_snd :
    iso.inv ≫ (freeProjMap Y K n).resLE (projectiveSpaceBasicOpen K n i) _ inf_le_right ≫
        (projChartSpecIso K n i).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map
        (Scheme.Spec.preimage (hV.isoSpec.inv ≫ V.ι ≫ (Y ↘ Spec (.of K)))).unop.hom))

private noncomputable def freeBundleChartData {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ) (V : Y.Opens) (hV : IsAffineOpen V) (i : Fin (n + 1)) :
    FreeBundleChartData (K := K) n V hV i :=
  let π₀ := Y.projectiveBundleToBase (freeQcoh Y n)
  let α := freeProjMap Y K n
  let Uᵢ := projectiveSpaceBasicOpen K n i
  let W := π₀ ⁻¹ᵁ V ⊓ α ⁻¹ᵁ Uᵢ
  let fBase : Y ⟶ Spec (.of K) := Y ↘ Spec (.of K)
  let φ : CommRingCat.of K ⟶ Γ(Y, V) :=
    (Scheme.Spec.preimage (hV.isoSpec.inv ≫ V.ι ≫ fBase)).unop
  let _ : Algebra K Γ(Y, V) := φ.hom.toAlgebra
  let hpbW := isPullback_opens_inter (isPullback_freeProjMap (K := K) (Y := Y) n) V Uᵢ
  have hV_over : Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, V))) =
      hV.isoSpec.inv ≫ V.ι ≫ fBase := by
    have hφ : CommRingCat.ofHom (algebraMap K Γ(Y, V)) = φ := rfl
    rw [hφ]
    exact Scheme.Spec.map_preimage (hV.isoSpec.inv ≫ V.ι ≫ fBase)
  have hU_over : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) =
      (projChartSpecIso K n i).inv ≫ Uᵢ.ι ≫
        (projectiveSpace K n ↘ Spec (.of K)) := by
    rw [← Category.assoc, projChartSpecIso_inv_ι]
    change _ = Spec.map _ ≫ (Proj.awayι _ _ _ _ ≫ Proj.toSpecCoeff _)
    rw [Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun r ↦ ?_
    change MvPolynomial.C r =
      (projectiveSpaceChartAwayEquiv K n i) (algebraMap K _ r)
    rw [AlgEquiv.commutes]
    rfl
  let hpbSpec : IsPullback
      (π₀.resLE V W inf_le_left ≫ hV.isoSpec.hom)
      (α.resLE Uᵢ W inf_le_right ≫ (projChartSpecIso K n i).hom)
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, V))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) := by
    refine hpbW.of_iso (Iso.refl W.toScheme) hV.isoSpec (projChartSpecIso K n i)
      (Iso.refl (Spec (.of K))) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]
    · rw [Iso.refl_hom, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id]
      exact (Iso.inv_comp_eq _).mp hV_over.symm
    · rw [Iso.refl_hom, Category.comp_id]
      exact (Iso.inv_comp_eq _).mp hU_over.symm
  let e1 : W.toScheme ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, V))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) :=
    hpbSpec.isoPullback
  let e2 : pullback (Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, V))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) ≅
      Spec (.of (Γ(Y, V) ⊗[K] MvPolynomial (Fin n) K)) :=
    pullbackSpecIso K Γ(Y, V) (MvPolynomial (Fin n) K)
  let eqv := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) K Γ(Y, V)
  let e3 : Spec (.of (Γ(Y, V) ⊗[K] MvPolynomial (Fin n) K)) ≅
      Spec (.of (MvPolynomial (Fin n) Γ(Y, V))) :=
    (ringEquivSpecIso' eqv.toRingEquiv).symm
  { iso := e1 ≪≫ e2 ≪≫ e3
    inv_fst := by
      dsimp only [e1, e2, e3, Iso.trans_inv, Iso.symm_inv, ringEquivSpecIso']
      have hf : hpbSpec.isoPullback.inv ≫
          (π₀.resLE V W inf_le_left ≫ hV.isoSpec.hom) = pullback.fst _ _ :=
        hpbSpec.isoPullback_inv_fst
      change Spec.map (CommRingCat.ofHom eqv.toRingEquiv.toRingHom) ≫
          (pullbackSpecIso K Γ(Y, V) (MvPolynomial (Fin n) K)).inv ≫
          hpbSpec.isoPullback.inv ≫ (π₀.resLE V W inf_le_left ≫ hV.isoSpec.hom) = _
      rw [hf, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
      change eqv (x ⊗ₜ 1) = MvPolynomial.C x
      simp [eqv, MvPolynomial.algebraTensorAlgEquiv, Algebra.smul_def]
    inv_snd := by
      dsimp only [e1, e2, e3, Iso.trans_inv, Iso.symm_inv, ringEquivSpecIso']
      have hs : hpbSpec.isoPullback.inv ≫
          (α.resLE Uᵢ W inf_le_right ≫ (projChartSpecIso K n i).hom) =
          pullback.snd _ _ :=
        hpbSpec.isoPullback_inv_snd
      change Spec.map (CommRingCat.ofHom eqv.toRingEquiv.toRingHom) ≫
          (pullbackSpecIso K Γ(Y, V) (MvPolynomial (Fin n) K)).inv ≫
          hpbSpec.isoPullback.inv ≫
          (α.resLE Uᵢ W inf_le_right ≫ (projChartSpecIso K n i).hom) = _
      rw [hs, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.ringHom_ext
        (fun x ↦ ?_) (fun j ↦ ?_)))
      · change eqv (1 ⊗ₜ MvPolynomial.C x) = MvPolynomial.map φ.hom (MvPolynomial.C x)
        simp [eqv, MvPolynomial.algebraTensorAlgEquiv]
        rfl
      · change eqv (1 ⊗ₜ MvPolynomial.X j) = MvPolynomial.map φ.hom (MvPolynomial.X j)
        exact eqv.eq_symm_apply.mp
          (MvPolynomial.algebraTensorAlgEquiv_symm_map K Γ(Y, V) (MvPolynomial.X j)).symm }

end BundleCharts

section PicardDecomposition

private lemma ramificationIdxAt_eq_one_of_map_maximalIdeal {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
    (f : X ⟶ Y) [Flat f] (x : CodimensionOnePoint X) (hy : coheight (f x.1) = 1)
    (hmax : (maximalIdeal (Y.presheaf.stalk (f x.1))).map (f.stalkMap x.1).hom =
      maximalIdeal (X.presheaf.stalk x.1)) :
    f.ramificationIdxAt x.1 = 1 := by
  have ⟨_, hdvr, _, _, _, hpow, hpos⟩ :=
    SchemeWeilDivisor.flat_stalkMap_dvr_and_maximalIdeal_pow f x hy
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x.1)
  have hsp : _root_.Ideal.span {ϖ ^ f.ramificationIdxAt x.1} = _root_.Ideal.span {ϖ} := by
    rw [← _root_.Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
      ← hpow, hmax, hϖ.maximalIdeal_eq]
  have h1 : ϖ ∈ _root_.Ideal.span {ϖ ^ f.ramificationIdxAt x.1} := by
    rw [hsp]; exact _root_.Ideal.mem_span_singleton_self ϖ
  obtain ⟨c, hc⟩ := _root_.Ideal.mem_span_singleton.mp h1
  have hle : f.ramificationIdxAt x.1 ≤ 1 := by
    by_contra! hgt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hgt
    have hpow_eq : ϖ ^ f.ramificationIdxAt x.1 = ϖ * ϖ ^ (k + 1) := by
      rw [hk, pow_add]; ring
    rw [hpow_eq, mul_assoc] at hc
    have hc' : ϖ * 1 = ϖ * (ϖ ^ (k + 1) * c) := (mul_one ϖ).trans hc
    have h1eq := mul_left_cancel₀ hϖ.ne_zero hc'
    have hunit : IsUnit (ϖ ^ (k + 1)) := isUnit_iff_exists_inv.mpr ⟨c, h1eq.symm⟩
    exact hϖ.not_isUnit (isUnit_pow_succ_iff.mp hunit)
  exact le_antisymm hle hpos

private lemma map_maximalIdeal_specMap_of_eq_map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : Spec (.of S))
    (hQ : (Q : PrimeSpectrum S).asIdeal =
      _root_.Ideal.map φ ((Spec.map (CommRingCat.ofHom φ) Q : PrimeSpectrum R).asIdeal)) :
    (maximalIdeal ((Spec (.of R)).presheaf.stalk (Spec.map (CommRingCat.ofHom φ) Q))).map
        ((Spec.map (CommRingCat.ofHom φ)).stalkMap Q).hom =
      maximalIdeal ((Spec (.of S)).presheaf.stalk Q) := by
  let f := Spec.map (CommRingCat.ofHom φ)
  have _ : (f Q : PrimeSpectrum R).asIdeal.IsPrime := (f Q : PrimeSpectrum R).isPrime
  have _ : (Q : PrimeSpectrum S).asIdeal.IsPrime := (Q : PrimeSpectrum S).isPrime
  have hcomp : (f.stalkMap Q).hom =
      (Spec.stalkIso (.of S) Q).inv.hom.comp
        ((Localization.localRingHom (f Q : PrimeSpectrum R).asIdeal
            (Q : PrimeSpectrum S).asIdeal φ rfl).comp
          (Spec.stalkIso (.of R) (f Q)).hom.hom) :=
    RingHom.ext fun z ↦
      (Scheme.localRingHom_comp_stalkIso_apply (CommRingCat.ofHom φ) Q z).symm
  have hmR : (maximalIdeal ((Spec (.of R)).presheaf.stalk (f Q))).map
      (Spec.stalkIso (.of R) (f Q)).hom.hom =
      maximalIdeal (Localization.AtPrime (f Q : PrimeSpectrum R).asIdeal) :=
    ringEquiv_map_maximalIdeal (Spec.stalkIso (.of R) (f Q)).commRingCatIsoToRingEquiv
  have hmS : (maximalIdeal (Localization.AtPrime (Q : PrimeSpectrum S).asIdeal)).map
      (Spec.stalkIso (.of S) Q).inv.hom =
      maximalIdeal ((Spec (.of S)).presheaf.stalk Q) :=
    ringEquiv_map_maximalIdeal (Spec.stalkIso (.of S) Q).symm.commRingCatIsoToRingEquiv
  rw [hcomp, ← _root_.Ideal.map_map, ← _root_.Ideal.map_map, hmR, ← hmS]
  congr 1
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (f Q : PrimeSpectrum R).asIdeal
      (Localization.AtPrime (f Q : PrimeSpectrum R).asIdeal),
    ← IsLocalization.AtPrime.map_eq_maximalIdeal (Q : PrimeSpectrum S).asIdeal
      (Localization.AtPrime (Q : PrimeSpectrum S).asIdeal),
    _root_.Ideal.map_map]
  change _root_.Ideal.map _ (f Q : PrimeSpectrum R).asIdeal =
    _root_.Ideal.map _ (Q : PrimeSpectrum S).asIdeal
  conv_rhs =>
    arg 2
    rw [hQ]
  rw [_root_.Ideal.map_map]
  congr 1
  ext r
  exact Localization.localRingHom_to_map (f Q : PrimeSpectrum R).asIdeal
    (Q : PrimeSpectrum S).asIdeal φ rfl r

private lemma ideal_map_isIso_hom {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsIso φ]
    [IsLocalRing R] [IsLocalRing S] :
    (maximalIdeal R).map φ.hom = maximalIdeal S :=
  ringEquiv_map_maximalIdeal (asIso φ).commRingCatIsoToRingEquiv

private lemma map_maximalIdeal_of_comm {U X V Y : Scheme.{u}}
    (e₁ : U ⟶ X) (e₂ : V ⟶ Y) (f : X ⟶ Y) (g : U ⟶ V)
    (hcomm : e₁ ≫ f = g ≫ e₂) (u : U) (x : X) (hx : e₁ u = x)
    [IsIso (e₁.stalkMap u)] [IsIso (e₂.stalkMap (g u))]
    (hg : (maximalIdeal (V.presheaf.stalk (g u))).map (g.stalkMap u).hom =
      maximalIdeal (U.presheaf.stalk u)) :
    (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  subst hx
  have hpt : f (e₁ u) = e₂ (g u) := congrArg (fun φ : U ⟶ Y ↦ φ.base u) hcomm
  have hst : f.stalkMap (e₁ u) ≫ e₁.stalkMap u =
      (Y.presheaf.stalkCongr (.of_eq hpt)).hom ≫
        e₂.stalkMap (g u) ≫ g.stalkMap u := by
    have h := Scheme.Hom.stalkMap_congr_hom _ _ hcomm u
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
    exact h
  have h1 : (maximalIdeal (Y.presheaf.stalk (f (e₁ u)))).map
      (f.stalkMap (e₁ u) ≫ e₁.stalkMap u).hom = maximalIdeal (U.presheaf.stalk u) := by
    rw [hst, CommRingCat.hom_comp, CommRingCat.hom_comp,
      ← _root_.Ideal.map_map, ← _root_.Ideal.map_map,
      ideal_map_isIso_hom ((Y.presheaf.stalkCongr (.of_eq hpt)).hom),
      ideal_map_isIso_hom (e₂.stalkMap (g u)), hg]
  rw [CommRingCat.hom_comp, ← _root_.Ideal.map_map] at h1
  have h2 := congrArg (_root_.Ideal.map (inv (e₁.stalkMap u)).hom) h1
  rw [_root_.Ideal.map_map, ← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id,
    _root_.Ideal.map_id] at h2
  rw [h2]
  exact ideal_map_isIso_hom (inv (e₁.stalkMap u))

private lemma ideal_map_mvPolynomial_C_isPrime {R : Type u} [CommRing R] {n : ℕ}
    {p : _root_.Ideal R} [hp : p.IsPrime] :
    (_root_.Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) p).IsPrime := by
  let π : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) (R ⧸ p) :=
    MvPolynomial.map (_root_.Ideal.Quotient.mk p)
  have hker : RingHom.ker π =
      _root_.Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) p := by
    ext f
    rw [RingHom.mem_ker]
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · rw [f.as_sum]
      refine _root_.Ideal.sum_mem _ fun m _ ↦ ?_
      have hc : f.coeff m ∈ p := by
        have h0 : (π f).coeff m = 0 := by rw [hf]; simp
        rw [MvPolynomial.coeff_map, _root_.Ideal.Quotient.eq_zero_iff_mem] at h0
        exact h0
      rw [← mul_one (f.coeff m), ← MvPolynomial.C_mul_monomial]
      exact _root_.Ideal.mul_mem_right _ _ (_root_.Ideal.mem_map_of_mem _ hc)
    · induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, hr, rfl⟩ := hx
        change π (MvPolynomial.C r) = 0
        rw [MvPolynomial.map_C, (_root_.Ideal.Quotient.eq_zero_iff_mem).mpr hr, map_zero]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul a _ _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
  rw [← hker]
  have _ : IsDomain (R ⧸ p) := _root_.Ideal.Quotient.isDomain p
  exact RingHom.ker_isPrime π

private lemma ideal_map_mvPolynomial_C_eq_of_height_eq_one {R : Type u} [CommRing R] [IsDomain R]
    {n : ℕ} (Q : PrimeSpectrum (MvPolynomial (Fin n) R))
    (hht : Q.asIdeal.height = 1)
    (hpne : Q.asIdeal.comap (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ≠ ⊥) :
    _root_.Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
        (Q.asIdeal.comap MvPolynomial.C) = Q.asIdeal := by
  let p := Q.asIdeal.comap (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
  have _ : p.IsPrime := Q.isPrime.comap MvPolynomial.C
  have _ : (_root_.Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) p).IsPrime :=
    ideal_map_mvPolynomial_C_isPrime
  have hle : _root_.Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) p ≤ Q.asIdeal :=
    _root_.Ideal.map_le_iff_le_comap.mpr le_rfl
  obtain ⟨r, hrp, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpne
  have hne : _root_.Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) p ≠ ⊥ := by
    intro hbot
    have hmem : MvPolynomial.C r ∈ (⊥ : _root_.Ideal (MvPolynomial (Fin n) R)) :=
      hbot ▸ _root_.Ideal.mem_map_of_mem _ hrp
    exact hr0 (MvPolynomial.C_injective (Fin n) R
      ((_root_.Ideal.mem_bot.mp hmem).trans (map_zero _).symm))
  refine eq_of_le_of_not_lt hle fun hlt ↦ hne ?_
  have _ : Q.asIdeal.FiniteHeight := by simp [Q.asIdeal.finiteHeight_iff, hht]
  rw [← _root_.Ideal.height_eq_zero_iff_eq_bot, ← Order.lt_one_iff, ← hht]
  exact _root_.Ideal.height_strict_mono_of_isPrime_of_isPrime hlt

private lemma isDomain_and_isNoetherian_and_isIntegrallyClosed_of_isAffineOpen {Y : Scheme.{u}}
    [IsIntegral Y] [IsRegular Y]
    {V : Y.Opens} (hV : IsAffineOpen V) [Nonempty V] :
    IsDomain Γ(Y, V) ∧ IsNoetherianRing Γ(Y, V) ∧ IsIntegrallyClosed Γ(Y, V) := by
  have _ : IsDomain Γ(Y, V) := IsIntegral.component_integral V
  have _ : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have _ : IsNormalScheme Y :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : IsIntegrallyClosed Γ(Y, V) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hV
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private lemma exists_mem_isAffineOpen {Y : Scheme.{u}} (y : Y) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ y ∈ V := by
  let i := Y.affineCover.idx y
  have _ : IsAffine (Y.affineCover.X i) := Scheme.isAffine_affineCover Y i
  refine ⟨(Y.affineCover.f i).opensRange, isAffineOpen_opensRange _, ?_⟩
  obtain ⟨x, hx⟩ := Y.affineCover.covers y
  exact ⟨x, hx⟩

lemma nonempty_freeBundle_open_zero (K : Type u) [Field K]
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [hY : Y.IsSmoothProjectiveVarietyOver K] (n : ℕ) :
    Nonempty (freeProjMap Y K n ⁻¹ᵁ projectiveSpaceBasicOpen K n 0) := by
  have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V, hV, hyV⟩ := exists_mem_isAffineOpen y
  have _ : Nonempty V := ⟨⟨y, hyV⟩⟩
  have _ : IsDomain Γ(Y, V) := IsIntegral.component_integral V
  let ch := freeBundleChartData (K := K) n V hV 0
  let p : Spec (.of (MvPolynomial (Fin n) Γ(Y, V))) := ⟨⊥, _root_.Ideal.isPrime_bot⟩
  exact ⟨⟨(ch.iso.inv p).1, (ch.iso.inv p).2.2⟩⟩

private lemma freeBundle_ramifiedPullback_ofPoint_eq {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [hY : Y.IsSmoothProjectiveVarietyOver K] (n : ℕ)
    (W : (Y.projectiveBundle (freeQcoh Y n)).Opens)
    (hW : W = freeProjMap Y K n ⁻¹ᵁ projectiveSpaceBasicOpen K n 0) [Nonempty W]
    (hP_int : IsIntegral (Y.projectiveBundle (freeQcoh Y n)))
    (hP_noeth : AlgebraicGeometry.IsNoetherian (Y.projectiveBundle (freeQcoh Y n)))
    (hP_reg : IsRegular (Y.projectiveBundle (freeQcoh Y n)))
    (z : CodimensionOnePoint W)
    (hy1 : coheight ((W.ι ≫ Y.projectiveBundleToBase (freeQcoh Y n)) z.1) = 1) :
    let π_W := W.ι ≫ Y.projectiveBundleToBase (freeQcoh Y n)
    have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
    have _ : Flat (Y.projectiveBundleToBase (freeQcoh Y n)) := flat_freeProjToBase K Y n
    have _ : Flat π_W := inferInstance
    SchemeWeilDivisor.ramifiedPullback π_W
        (WeilDivisor.ofPoint (⟨π_W z.1, hy1⟩ : CodimensionOnePoint Y)) =
      WeilDivisor.ofPoint z := by
  intro π_W
  have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
  have _ : AlgebraicGeometry.IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian K
  have _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular K
  have _ : Flat (Y.projectiveBundleToBase (freeQcoh Y n)) := flat_freeProjToBase K Y n
  have _ : Flat π_W := inferInstance
  let P := Y.projectiveBundle (freeQcoh Y n)
  let π₀ := Y.projectiveBundleToBase (freeQcoh Y n)
  let α := freeProjMap Y K n
  let U₀ := projectiveSpaceBasicOpen K n 0
  have _ : IsNormalScheme Y :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have _ : AlgebraicGeometry.IsNoetherian W.toScheme := inferInstance
  have _ : IsNormalScheme W.toScheme :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular P
    have _ : IsNormalScheme P := isNormalScheme_of_uniqueFactorizationMonoid_stalk
    IsNormalScheme.opens W
  obtain ⟨V, hV, hyV⟩ := exists_mem_isAffineOpen (π_W z.1)
  have _ : Nonempty V := ⟨⟨π_W z.1, hyV⟩⟩
  have ⟨_, _, _⟩ := isDomain_and_isNoetherian_and_isIntegrallyClosed_of_isAffineOpen hV
  let ch := freeBundleChartData (K := K) n V hV 0
  let W_V := π₀ ⁻¹ᵁ V ⊓ α ⁻¹ᵁ U₀
  have hleW : W_V ≤ W := hW ▸ inf_le_right
  let j_W : W_V.toScheme ⟶ W.toScheme := P.homOfLE hleW
  have hj_W_ι : j_W ≫ W.ι = W_V.ι := P.homOfLE_ι hleW
  have h_comm : (ch.iso.inv ≫ j_W) ≫ π_W =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ (hV.isoSpec.inv ≫ V.ι) := by
    change ch.iso.inv ≫ j_W ≫ (W.ι ≫ π₀) = _
    rw [← Category.assoc j_W W.ι π₀, hj_W_ι]
    have hres : W_V.ι ≫ π₀ = π₀.resLE V W_V inf_le_left ≫ V.ι :=
      (Scheme.Hom.resLE_comp_ι π₀ inf_le_left).symm
    rw [hres]
    conv_lhs =>
      rw [← hV.isoSpec.hom_inv_id_assoc V.ι,
        ← Category.assoc (π₀.resLE V W_V inf_le_left) hV.isoSpec.hom,
        ← Category.assoc ch.iso.inv, ch.inv_fst]
  have hmem_WV : ∀ w : CodimensionOnePoint W, π_W w.1 = π_W z.1 →
      ∃ w0 : W_V.toScheme, j_W w0 = w.1 := by
    intro w hw
    have hwV : π₀ (W.ι w.1) ∈ V := hw ▸ hyV
    have hwW : α (W.ι w.1) ∈ U₀ := by
      have hm : (W.ι w.1) ∈ W := w.1.2
      change W.ι w.1 ∈ α ⁻¹ᵁ U₀
      exact hW ▸ hm
    refine ⟨⟨W.ι w.1, hwV, hwW⟩, W.ι.isOpenEmbedding.injective ?_⟩
    change (j_W ≫ W.ι).base ⟨W.ι w.1, hwV, hwW⟩ = W.ι.base w.1
    rw [hj_W_ι]
    rfl
  obtain ⟨z0, hz0⟩ := hmem_WV z rfl
  let yV : V.toScheme := ⟨π_W z.1, hyV⟩
  let q_y : Spec (.of Γ(Y, V)) := hV.isoSpec.hom yV
  have hqy_coht : coheight q_y = 1 := by
    change coheight (hV.isoSpec.hom yV) = 1
    rw [coheight_eq_of_isOpenImmersion hV.isoSpec.hom,
      ← coheight_eq_of_isOpenImmersion V.ι]
    exact hy1
  have hqy_ne_bot : (q_y : PrimeSpectrum Γ(Y, V)).asIdeal ≠ ⊥ := by
    intro hbot
    rw [← idealHeight_eq_coheight, hbot, _root_.Ideal.height_bot] at hqy_coht
    exact zero_ne_one hqy_coht
  have hQ_spec : ∀ w : CodimensionOnePoint W, ∀ w0 : W_V.toScheme,
      j_W w0 = w.1 → π_W w.1 = π_W z.1 →
      Spec.map (CommRingCat.ofHom MvPolynomial.C) (ch.iso.hom w0) = q_y ∧
      (ch.iso.hom w0 : PrimeSpectrum (MvPolynomial (Fin n) Γ(Y, V))).asIdeal =
        _root_.Ideal.map MvPolynomial.C (q_y : PrimeSpectrum Γ(Y, V)).asIdeal := by
    intro w w0 hw0 hw_pi
    let Q := ch.iso.hom w0
    have hQ_coht : coheight Q = 1 := by
      change coheight (ch.iso.hom w0) = 1
      rw [coheight_eq_of_isOpenImmersion ch.iso.hom, ← coheight_eq_of_isOpenImmersion j_W, hw0]
      exact w.2
    have hQ_ht : Q.asIdeal.height = 1 := (idealHeight_eq_coheight (.of _) Q).trans hQ_coht
    have hmapQ : Spec.map (CommRingCat.ofHom MvPolynomial.C) Q = q_y := by
      apply (hV.isoSpec.inv ≫ V.ι).isOpenEmbedding.injective
      have h1 : (Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hV.isoSpec.inv ≫ V.ι) Q =
          ((ch.iso.inv ≫ j_W) ≫ π_W) Q := by rw [h_comm]
      dsimp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h1 ⊢
      change V.ι.base (hV.isoSpec.inv.base (Spec.map (CommRingCat.ofHom MvPolynomial.C) Q)) =
          π_W (j_W (ch.iso.inv (ch.iso.hom w0))) at h1
      have hch : ch.iso.inv (ch.iso.hom w0) = w0 :=
        congrArg (fun f : W_V.toScheme ⟶ W_V.toScheme ↦ f.base w0) ch.iso.hom_inv_id
      have hVinv : hV.isoSpec.inv (hV.isoSpec.hom ⟨π_W z.1, hyV⟩) = ⟨π_W z.1, hyV⟩ :=
        congrArg (fun f : V.toScheme ⟶ V.toScheme ↦ f.base ⟨π_W z.1, hyV⟩)
          hV.isoSpec.hom_inv_id
      rw [hch, hw0, hw_pi] at h1
      exact h1.trans (congrArg V.ι.base hVinv).symm
    have hcomap : Q.asIdeal.comap (MvPolynomial.C : Γ(Y, V) →+* MvPolynomial (Fin n) Γ(Y, V)) =
        (q_y : PrimeSpectrum Γ(Y, V)).asIdeal := by
      rw [← hmapQ]; rfl
    refine ⟨hmapQ, ?_⟩
    rw [← hcomap]
    exact (ideal_map_mvPolynomial_C_eq_of_height_eq_one Q hQ_ht (by rwa [hcomap])).symm
  have hQ_z := hQ_spec z z0 hz0 rfl
  have hram : π_W.ramificationIdxAt z.1 = 1 := by
    refine ramificationIdxAt_eq_one_of_map_maximalIdeal π_W z hy1 ?_
    let Q := ch.iso.hom z0
    have hpt : (ch.iso.inv ≫ j_W) Q = z.1 := by
      dsimp only [Q, Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply]
      have hch : ch.iso.inv (ch.iso.hom z0) = z0 :=
        congrArg (fun f : W_V.toScheme ⟶ W_V.toScheme ↦ f.base z0) ch.iso.hom_inv_id
      rw [hch, hz0]
    refine map_maximalIdeal_of_comm (ch.iso.inv ≫ j_W) (hV.isoSpec.inv ≫ V.ι) π_W
      (Spec.map (CommRingCat.ofHom MvPolynomial.C)) h_comm Q z.1 hpt ?_
    refine map_maximalIdeal_specMap_of_eq_map MvPolynomial.C Q ?_
    rw [hQ_z.1]
    exact hQ_z.2
  ext w
  by_cases hw : w = z
  · subst hw
    rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one π_W _ hy1,
      hram, Nat.cast_one, one_mul, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_self]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hw]
    rcases eq_or_ne (coheight (π_W w.1)) 1 with hw1 | hw1
    · rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one π_W _ hw1]
      have hne : (⟨π_W w.1, hw1⟩ : CodimensionOnePoint Y) ≠ ⟨π_W z.1, hy1⟩ := by
        intro heq
        have hpeq : π_W w.1 = π_W z.1 := congrArg Subtype.val heq
        obtain ⟨w0, hw0⟩ := hmem_WV w hpeq
        have hQw := hQ_spec w w0 hw0 hpeq
        have hQeq : ch.iso.hom w0 = ch.iso.hom z0 := PrimeSpectrum.ext (hQw.2.trans hQ_z.2.symm)
        have hw0z0 : w0 = z0 := ch.iso.hom.isOpenEmbedding.injective hQeq
        exact hw (Subtype.ext (hw0.symm.trans (hw0z0 ▸ hz0)))
      rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
    · exact SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_ne_one π_W _ hw1

lemma flatClassGroupPullback_proj_open_surjective {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [hY : Y.IsSmoothProjectiveVarietyOver K] (n : ℕ)
    (hP_int : IsIntegral (Y.projectiveBundle (freeQcoh Y n)))
    (hP_noeth : AlgebraicGeometry.IsNoetherian (Y.projectiveBundle (freeQcoh Y n)))
    (hP_reg : IsRegular (Y.projectiveBundle (freeQcoh Y n)))
    (W : (Y.projectiveBundle (freeQcoh Y n)).Opens)
    (hW : W = freeProjMap Y K n ⁻¹ᵁ projectiveSpaceBasicOpen K n 0) [Nonempty W] :
    have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
    have _ : AlgebraicGeometry.IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian K
    have _ : Flat (Y.projectiveBundleToBase (freeQcoh Y n)) := flat_freeProjToBase K Y n
    have _ : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    have _ : AlgebraicGeometry.IsNoetherian W.toScheme := inferInstance
    have _ : IsNormalScheme W.toScheme :=
      have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular
        (Y.projectiveBundle (freeQcoh Y n))
      have _ : IsNormalScheme (Y.projectiveBundle (freeQcoh Y n)) :=
        isNormalScheme_of_uniqueFactorizationMonoid_stalk
      IsNormalScheme.opens W
    have _ : IsNormalScheme Y :=
      have _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular K
      have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y
      isNormalScheme_of_uniqueFactorizationMonoid_stalk
    Function.Surjective
      (SchemeWeilDivisor.flatClassGroupPullback
        (W.ι ≫ Y.projectiveBundleToBase (freeQcoh Y n))) := by
  have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
  have _ : AlgebraicGeometry.IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian K
  have _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular K
  have _ : Flat (Y.projectiveBundleToBase (freeQcoh Y n)) := flat_freeProjToBase K Y n
  have _ : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have _ : AlgebraicGeometry.IsNoetherian W.toScheme := inferInstance
  have _ : IsNormalScheme W.toScheme :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular
      (Y.projectiveBundle (freeQcoh Y n))
    have _ : IsNormalScheme (Y.projectiveBundle (freeQcoh Y n)) :=
      isNormalScheme_of_uniqueFactorizationMonoid_stalk
    IsNormalScheme.opens W
  have _ : IsNormalScheme Y :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  let P := Y.projectiveBundle (freeQcoh Y n)
  let π₀ := Y.projectiveBundleToBase (freeQcoh Y n)
  let α := freeProjMap Y K n
  let U₀ := projectiveSpaceBasicOpen K n 0
  let π_W : W.toScheme ⟶ Y := W.ι ≫ π₀
  have _ : Flat π_W := inferInstance
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V₀, hV₀, hyV₀⟩ := exists_mem_isAffineOpen y₀
  have _ : Nonempty V₀ := ⟨⟨y₀, hyV₀⟩⟩
  have ⟨_, _, _⟩ := isDomain_and_isNoetherian_and_isIntegrallyClosed_of_isAffineOpen hV₀
  let ch := freeBundleChartData (K := K) n V₀ hV₀ 0
  let W_V := π₀ ⁻¹ᵁ V₀ ⊓ α ⁻¹ᵁ U₀
  have hleW : W_V ≤ W := hW ▸ inf_le_right
  let j_W : W_V.toScheme ⟶ W.toScheme := P.homOfLE hleW
  have hj_W_ι : j_W ≫ W.ι = W_V.ι := P.homOfLE_ι hleW
  let U_W : W.toScheme.Opens := π_W ⁻¹ᵁ V₀
  have hrange : Set.range j_W.base = Set.range U_W.ι.base := by
    rw [U_W.range_ι]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨w0, rfl⟩
      change π₀ (W.ι (j_W w0)) ∈ V₀
      have h1 : W.ι (j_W w0) = W_V.ι w0 := by
        change (j_W ≫ W.ι).base w0 = W_V.ι.base w0; rw [hj_W_ι]
      rw [h1]
      exact w0.2.1
    · intro hx
      have hxW : W.ι x ∈ W := x.2
      have hxU : α (W.ι x) ∈ U₀ := hW ▸ hxW
      refine ⟨⟨W.ι x, hx, hxU⟩, W.ι.isOpenEmbedding.injective ?_⟩
      change (j_W ≫ W.ι).base ⟨W.ι x, hx, hxU⟩ = W.ι.base x
      rw [hj_W_ι]; rfl
  let hU : W_V.toScheme ≅ U_W.toScheme := IsOpenImmersion.isoOfRangeEq j_W U_W.ι hrange
  have _ : Nonempty W_V :=
    .map ch.iso.inv.base ⟨⟨⊥, _root_.Ideal.isPrime_bot⟩⟩
  have _ : Nonempty U_W := .map hU.hom.base inferInstance
  have _ : IsIntegral W_V.toScheme := isIntegral_of_isOpenImmersion W_V.ι
  have _ : AlgebraicGeometry.IsNoetherian W_V.toScheme := inferInstance
  have _ : IsNormalScheme W_V.toScheme :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular P
    have _ : IsNormalScheme P := isNormalScheme_of_uniqueFactorizationMonoid_stalk
    IsNormalScheme.opens W_V
  have _ : IsIntegral U_W.toScheme := isIntegral_of_isOpenImmersion U_W.ι
  have _ : AlgebraicGeometry.IsNoetherian U_W.toScheme := inferInstance
  have _ : IsNormalScheme U_W.toScheme := IsNormalScheme.opens U_W
  have _ : IsIntegral V₀.toScheme := isIntegral_of_isOpenImmersion V₀.ι
  have _ : AlgebraicGeometry.IsNoetherian V₀.toScheme := inferInstance
  have _ : IsNormalScheme V₀.toScheme := IsNormalScheme.opens V₀
  have _ : IsIntegral (Spec (.of (MvPolynomial (Fin n) Γ(Y, V₀)))) := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian (Spec (.of (MvPolynomial (Fin n) Γ(Y, V₀)))) :=
    inferInstance
  have _ : IsNormalScheme (Spec (.of (MvPolynomial (Fin n) Γ(Y, V₀)))) := inferInstance
  have _ : IsIntegral (Spec (.of Γ(Y, V₀))) := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian (Spec (.of Γ(Y, V₀))) := inferInstance
  have _ : IsNormalScheme (Spec (.of Γ(Y, V₀))) := inferInstance
  have h_comm : ch.iso.inv ≫ j_W ≫ π_W =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hV₀.isoSpec.inv ≫ V₀.ι := by
    change ch.iso.inv ≫ j_W ≫ (W.ι ≫ π₀) = _
    rw [← Category.assoc j_W W.ι π₀, hj_W_ι]
    have hres : W_V.ι ≫ π₀ = π₀.resLE V₀ W_V inf_le_left ≫ V₀.ι :=
      (Scheme.Hom.resLE_comp_ι π₀ inf_le_left).symm
    rw [hres]
    conv_lhs =>
      rw [← hV₀.isoSpec.hom_inv_id_assoc V₀.ι,
        ← Category.assoc (π₀.resLE V₀ W_V inf_le_left) hV₀.isoSpec.hom,
        ← Category.assoc ch.iso.inv, ch.inv_fst]
  have _ : Flat (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : Γ(Y, V₀) →+* MvPolynomial (Fin n) Γ(Y, V₀)))) :=
    flat_spec_mvPolynomial_C Γ(Y, V₀) n
  have h_surj_comp : Function.Surjective
      (SchemeWeilDivisor.flatClassGroupPullback (ch.iso.inv ≫ j_W ≫ π_W)) := by
    have hcomp : SchemeWeilDivisor.flatClassGroupPullback (ch.iso.inv ≫ j_W ≫ π_W) =
        SchemeWeilDivisor.flatClassGroupPullback
          (Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hV₀.isoSpec.inv ≫ V₀.ι) := by
      congr 1
    rw [hcomp, SchemeWeilDivisor.flatClassGroupPullback_comp,
      SchemeWeilDivisor.flatClassGroupPullback_comp,
      SchemeWeilDivisor.flatClassGroupPullback_opens_ι V₀,
      flatClassGroupPullback_iso_inv hV₀.isoSpec,
      ← mvPolynomialWeilClassGroupEquiv_eq_flat Γ(Y, V₀) n]
    exact (SchemeWeilDivisor.mvPolynomialWeilClassGroupEquiv Γ(Y, V₀) n).surjective.comp
      ((SchemeWeilDivisor.isoWeilClassGroupEquiv hV₀.isoSpec).surjective.comp
        (SchemeWeilDivisor.restrictClassGroup_surjective V₀))
  change Function.Surjective (SchemeWeilDivisor.flatClassGroupPullback π_W)
  intro c
  obtain ⟨c₁, hc₁⟩ := h_surj_comp
    (SchemeWeilDivisor.flatClassGroupPullback ch.iso.inv
      (SchemeWeilDivisor.flatClassGroupPullback j_W c))
  have hc₁' : SchemeWeilDivisor.flatClassGroupPullback (j_W ≫ π_W) c₁ =
      SchemeWeilDivisor.flatClassGroupPullback j_W c := by
    have h_eq : SchemeWeilDivisor.flatClassGroupPullback ch.iso.inv
        (SchemeWeilDivisor.flatClassGroupPullback (j_W ≫ π_W) c₁) =
        SchemeWeilDivisor.flatClassGroupPullback ch.iso.inv
          (SchemeWeilDivisor.flatClassGroupPullback j_W c) := by
      rw [← AddMonoidHom.comp_apply, ← SchemeWeilDivisor.flatClassGroupPullback_comp]
      exact hc₁
    have hbij : Function.Bijective (SchemeWeilDivisor.flatClassGroupPullback ch.iso.inv) := by
      rw [flatClassGroupPullback_iso_inv]
      exact (SchemeWeilDivisor.isoWeilClassGroupEquiv ch.iso).bijective
    exact hbij.1 h_eq
  have hker : c - SchemeWeilDivisor.flatClassGroupPullback π_W c₁ ∈
      (SchemeWeilDivisor.restrictClassGroup U_W).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    have hj_eq : j_W = hU.hom ≫ U_W.ι := (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).symm
    have hbijU : Function.Bijective (SchemeWeilDivisor.flatClassGroupPullback hU.hom) := by
      have heq : SchemeWeilDivisor.flatClassGroupPullback hU.hom =
          SchemeWeilDivisor.flatClassGroupPullback hU.symm.inv := by congr 1
      rw [heq, flatClassGroupPullback_iso_inv]
      exact (SchemeWeilDivisor.isoWeilClassGroupEquiv hU.symm).bijective
    have hcongr : ∀ {f g : W_V.toScheme ⟶ W.toScheme} [Flat f] [Flat g] (h : f = g) (x),
        SchemeWeilDivisor.flatClassGroupPullback f x =
          SchemeWeilDivisor.flatClassGroupPullback g x := fun h _ ↦ by subst h; rfl
    apply hbijU.1
    rw [← SchemeWeilDivisor.flatClassGroupPullback_opens_ι U_W, ← AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply, ← SchemeWeilDivisor.flatClassGroupPullback_comp,
      hcongr hj_eq.symm, hcongr hj_eq.symm, ← hc₁',
      ← AddMonoidHom.comp_apply, ← SchemeWeilDivisor.flatClassGroupPullback_comp]
  have hmem_range : ∀ d ∈ (SchemeWeilDivisor.restrictClassGroup U_W).ker,
      d ∈ (SchemeWeilDivisor.flatClassGroupPullback π_W).range := by
    rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure]
    intro d hd
    refine AddSubgroup.closure_induction (fun _ hz ↦ ?_) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ ha ↦ neg_mem ha) hd
    rcases hz with ⟨z, hz, rfl⟩
    have hzV : π_W z.1 ∉ V₀ := hz
    have hne_gen : π_W z.1 ≠ genericPoint Y := fun hgen ↦
      hzV (hgen ▸ Scheme.genericPoint_mem V₀)
    have hy1 : coheight (π_W z.1) = 1 :=
      (SchemeWeilDivisor.apply_eq_genericPoint_or_coheight_eq_one_of_flat π_W z).resolve_left
        hne_gen
    refine ⟨(WeilDivisor.OrderSystem.ofScheme Y).divisorClass
        (WeilDivisor.ofPoint ⟨π_W z.1, hy1⟩), ?_⟩
    rw [SchemeWeilDivisor.flatClassGroupPullback_divisorClass,
      freeBundle_ramifiedPullback_ofPoint_eq n W hW hP_int hP_noeth hP_reg z hy1]
    rfl
  obtain ⟨c₂, hc₂⟩ := hmem_range _ hker
  refine ⟨c₁ + c₂, ?_⟩
  rw [map_add, hc₂]
  abel

private lemma notMem_basicOpen_one_hyperplane (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
    (projectiveSpaceHyperplane K n : projectiveSpace K n) ∈
      projectiveSpaceBasicOpen K n i₁ := by
  intro i₁ hmem
  change _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i₁) ∈
    ((projectiveSpaceHyperplane K n : projectiveSpace K n).asHomogeneousIdeal).toIdeal at hmem
  rw [projectiveSpaceHyperplane_def, asHomogeneousIdeal_projectiveSpaceHypersurfacePoint,
    _root_.Ideal.mem_span_singleton] at hmem
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨q, rfl⟩ := _root_.Ideal.Quotient.mk_surjective p
  rw [← map_mul, _root_.Ideal.Quotient.eq] at hp
  have hzero : MvPolynomial.X i₁ - MvPolynomial.X 0 * q = 0 := by
    simpa [HomogeneousIdeal.toIdeal_bot] using hp
  have heq : MvPolynomial.X i₁ = MvPolynomial.X 0 * q := sub_eq_zero.mp hzero
  have hev := congrArg (MvPolynomial.eval fun k : Fin (n + 1) ↦ if k = 0 then (0 : K) else 1) heq
  have hi₁0 : i₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg Fin.val h)
  simp [hi₁0] at hev

lemma codimensionOnePoint_notMem_basicOpen_zero_unique (K : Type u) [Field K]
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))]
    [hY : Y.IsSmoothProjectiveVarietyOver K] (n : ℕ) [NeZero n]
    (hP_int : IsIntegral (Y.projectiveBundle (freeQcoh Y n)))
    (hP_noeth : AlgebraicGeometry.IsNoetherian (Y.projectiveBundle (freeQcoh Y n)))
    (hP_reg : IsRegular (Y.projectiveBundle (freeQcoh Y n))) :
    have _ : Flat (freeProjMap Y K n) := flat_freeProjMap K Y n
    have _ : IsNormalScheme (Y.projectiveBundle (freeQcoh Y n)) :=
      have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular
        (Y.projectiveBundle (freeQcoh Y n))
      isNormalScheme_of_uniqueFactorizationMonoid_stalk
    ∃ p₀ : CodimensionOnePoint (Y.projectiveBundle (freeQcoh Y n)),
      {z : CodimensionOnePoint (Y.projectiveBundle (freeQcoh Y n)) |
        (z : Y.projectiveBundle (freeQcoh Y n)) ∉
          freeProjMap Y K n ⁻¹ᵁ projectiveSpaceBasicOpen K n 0} = {p₀} ∧
      SchemeWeilDivisor.ramifiedPullback (freeProjMap Y K n)
        (WeilDivisor.ofPoint (projectiveSpaceHyperplane K n)) = WeilDivisor.ofPoint p₀ := by
  have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
  have _ : AlgebraicGeometry.IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian K
  have _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular K
  let P := Y.projectiveBundle (freeQcoh Y n)
  let π₀ := Y.projectiveBundleToBase (freeQcoh Y n)
  let α := freeProjMap Y K n
  let U₀ := projectiveSpaceBasicOpen K n 0
  let W := α ⁻¹ᵁ U₀
  have _ : Flat α := flat_freeProjMap K Y n
  have _ : IsNormalScheme P :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular P
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : IsNormalScheme (projectiveSpace K n) := inferInstance
  let hn_pos := Nat.pos_of_ne_zero (NeZero.ne n)
  let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn_pos⟩
  let j₀ : Fin n := ⟨0, hn_pos⟩
  let U₁ := projectiveSpaceBasicOpen K n i₁
  have hj₀_eq : i₁.succAbove j₀ = 0 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [i₁, j₀, Fin.lt_def])]
    rfl
  have hdehom : TauCeti.dehomogenize i₁ (MvPolynomial.X (0 : Fin (n + 1)) :
      MvPolynomial (Fin (n + 1)) K) = MvPolynomial.X j₀ := by
    rw [TauCeti.dehomogenize_X, ← hj₀_eq, Fin.insertNth_apply_succAbove]
  have hH_mem : (projectiveSpaceHyperplane K n : projectiveSpace K n) ∈ U₁ :=
    notMem_basicOpen_one_hyperplane K n
  have h_alpha_eq : ∀ z : CodimensionOnePoint P, (z : P) ∉ W →
      ∃ h1 : coheight (α z.1) = 1,
        (⟨α z.1, h1⟩ : CodimensionOnePoint (projectiveSpace K n)) =
          projectiveSpaceHyperplane K n := by
    intro z hz
    have hnot_gen : α z.1 ≠ genericPoint (projectiveSpace K n) := fun hgen ↦
      hz (show α z.1 ∈ U₀ from hgen ▸ Scheme.genericPoint_mem U₀)
    have h1 : coheight (α z.1) = 1 :=
      (SchemeWeilDivisor.apply_eq_genericPoint_or_coheight_eq_one_of_flat α z).resolve_left
        hnot_gen
    have h_not_U0 : (⟨α z.1, h1⟩ : CodimensionOnePoint (projectiveSpace K n)).1 ∉ U₀ := hz
    have hmem_sing : (⟨α z.1, h1⟩ : CodimensionOnePoint (projectiveSpace K n)) ∈
        ({projectiveSpaceHyperplane K n} : Set (CodimensionOnePoint (projectiveSpace K n))) := by
      rw [← codimensionOnePoint_notMem_basicOpen_zero_eq_singleton K n]
      exact h_not_U0
    exact ⟨h1, Set.mem_singleton_iff.mp hmem_sing⟩
  have hchart_char : ∀ (V : Y.Opens) (hV : IsAffineOpen V) [Nonempty V]
      (z : CodimensionOnePoint P) (hzV : π₀ z.1 ∈ V) (hzW : z.1 ∉ W),
      let ch := freeBundleChartData (K := K) n V hV i₁
      have hzU₁ : α z.1 ∈ U₁ := by
        obtain ⟨_, hH⟩ := h_alpha_eq z hzW
        have hpt : α z.1 = projectiveSpaceHyperplane K n := congrArg Subtype.val hH
        exact hpt ▸ hH_mem
      (ch.iso.hom ⟨z.1, hzV, hzU₁⟩ : PrimeSpectrum (MvPolynomial (Fin n) Γ(Y, V))).asIdeal =
        _root_.Ideal.span {MvPolynomial.X j₀} ∧
      π₀ z.1 = genericPoint Y := by
    intro V hV _ z hzV hzW ch hzU₁
    have _ : IsDomain Γ(Y, V) := IsIntegral.component_integral V
    let W_V := π₀ ⁻¹ᵁ V ⊓ α ⁻¹ᵁ U₁
    let zW : W_V.toScheme := ⟨z.1, hzV, hzU₁⟩
    let Q := ch.iso.hom zW
    let φ : K →+* Γ(Y, V) :=
      (Scheme.Spec.preimage (hV.isoSpec.inv ≫ V.ι ≫ (Y ↘ Spec (.of K)))).unop.hom
    let q := Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) Q
    have hq_chart : projectiveSpaceChartFromSpec K n i₁ q = projectiveSpaceHyperplane K n := by
      rw [← projChartSpecIso_inv_ι]
      change ((projChartSpecIso K n i₁).inv ≫ U₁.ι) q = _
      have h1 : (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) ≫
          (projChartSpecIso K n i₁).inv ≫ U₁.ι) Q =
          (ch.iso.inv ≫ α.resLE U₁ W_V inf_le_right ≫ U₁.ι) Q := by
        have hsnd := congrArg (· ≫ (projChartSpecIso K n i₁).inv ≫ U₁.ι) ch.inv_snd
        simp only [Category.assoc, Iso.hom_inv_id_assoc] at hsnd
        exact congrArg (fun f : Spec (.of (MvPolynomial (Fin n) Γ(Y, V))) ⟶
            projectiveSpace K n ↦ f.base Q) hsnd.symm
      have h2 :
          (α.resLE U₁ W_V inf_le_right ≫ U₁.ι) (ch.iso.inv Q) = (W_V.ι ≫ α) zW := by
        rw [Scheme.Hom.resLE_comp_ι]
        have hiz : ch.iso.inv Q = zW :=
          congrArg (fun f : W_V.toScheme ⟶ W_V.toScheme ↦ f.base zW) ch.iso.hom_inv_id
        rw [hiz]
      have h3 : ((projChartSpecIso K n i₁).inv ≫ U₁.ι) q =
          (α.resLE U₁ W_V inf_le_right ≫ U₁.ι) (ch.iso.inv Q) := h1
      rw [h3, h2]
      obtain ⟨_, hH⟩ := h_alpha_eq z hzW
      exact congrArg Subtype.val hH
    have hXj₀_q : MvPolynomial.X j₀ ∈ q.asIdeal := by
      rw [← hdehom, ← mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec K n i₁ q
        (MvPolynomial.isHomogeneous_X K 0), hq_chart]
      change _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X 0) ∈
        ((projectiveSpaceHyperplane K n : projectiveSpace K n).asHomogeneousIdeal).toIdeal
      rw [projectiveSpaceHyperplane_def, asHomogeneousIdeal_projectiveSpaceHypersurfacePoint]
      exact _root_.Ideal.mem_span_singleton_self _
    have hXj₀_Q : MvPolynomial.X j₀ ∈ Q.asIdeal := by
      have hmem : MvPolynomial.map φ (MvPolynomial.X j₀) ∈ Q.asIdeal := hXj₀_q
      rwa [MvPolynomial.map_X] at hmem
    have hQ_coht : coheight Q = 1 := by
      change coheight (ch.iso.hom zW) = 1
      rw [coheight_eq_of_isOpenImmersion ch.iso.hom, ← coheight_eq_of_isOpenImmersion W_V.ι]
      exact z.2
    have hQ_ht : Q.asIdeal.height = 1 := (idealHeight_eq_coheight (.of _) Q).trans hQ_coht
    have hsp_prime : (_root_.Ideal.span {MvPolynomial.X j₀} :
        _root_.Ideal (MvPolynomial (Fin n) Γ(Y, V))).IsPrime :=
      (_root_.Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j₀)).mpr MvPolynomial.prime_X
    have hQ_eq : Q.asIdeal = _root_.Ideal.span {MvPolynomial.X j₀} := by
      refine (eq_of_le_of_not_lt (_root_.Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXj₀_Q))
        fun hlt ↦ MvPolynomial.X_ne_zero (R := Γ(Y, V)) j₀ ?_).symm
      have _ : Q.asIdeal.FiniteHeight := by simp [Q.asIdeal.finiteHeight_iff, hQ_ht]
      have hbot : (_root_.Ideal.span {MvPolynomial.X j₀} :
          _root_.Ideal (MvPolynomial (Fin n) Γ(Y, V))) = ⊥ := by
        have _ : Q.asIdeal.IsPrime := Q.isPrime
        rw [← _root_.Ideal.height_eq_zero_iff_eq_bot, ← Order.lt_one_iff, ← hQ_ht]
        exact _root_.Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
      exact _root_.Ideal.span_singleton_eq_bot.mp hbot
    refine ⟨hQ_eq, ?_⟩
    have hcomap_bot : Q.asIdeal.comap
        (MvPolynomial.C : Γ(Y, V) →+* MvPolynomial (Fin n) Γ(Y, V)) = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      rw [_root_.Ideal.mem_comap, hQ_eq, _root_.Ideal.mem_span_singleton] at hr
      obtain ⟨p, hp⟩ := hr
      have hev := congrArg (MvPolynomial.eval fun _ : Fin n ↦ (0 : Γ(Y, V))) hp
      rw [MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, zero_mul] at hev
      exact _root_.Ideal.mem_bot.mpr hev
    have h_pi_spec : (Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(Y, V) →+*
        MvPolynomial (Fin n) Γ(Y, V)))) Q = ⟨⊥, _root_.Ideal.isPrime_bot⟩ :=
      PrimeSpectrum.ext hcomap_bot
    have hpiV : hV.isoSpec.hom ⟨π₀ z.1, hzV⟩ = ⟨⊥, _root_.Ideal.isPrime_bot⟩ := by
      have h1 : (ch.iso.inv ≫ π₀.resLE V W_V inf_le_left ≫ hV.isoSpec.hom) Q =
          Spec.map (CommRingCat.ofHom MvPolynomial.C) Q := by rw [ch.inv_fst]
      rw [h_pi_spec] at h1
      have hinv : ch.iso.inv Q = zW :=
        congrArg (fun f : W_V.toScheme ⟶ W_V.toScheme ↦ f.base zW) ch.iso.hom_inv_id
      have hres : π₀.resLE V W_V inf_le_left zW = ⟨π₀ z.1, hzV⟩ :=
        V.ι.isOpenEmbedding.injective (congrArg (fun f : W_V.toScheme ⟶ Y ↦ f.base zW)
          (Scheme.Hom.resLE_comp_ι π₀ inf_le_left))
      change hV.isoSpec.hom (π₀.resLE V W_V inf_le_left (ch.iso.inv Q)) = _ at h1
      rwa [hinv, hres] at h1
    have hVgen : (⟨π₀ z.1, hzV⟩ : V.toScheme) = genericPoint V.toScheme := by
      apply hV.isoSpec.hom.isOpenEmbedding.injective
      have hgenSpec : (⟨⊥, _root_.Ideal.isPrime_bot⟩ : Spec (.of Γ(Y, V))) =
          genericPoint (Spec (.of Γ(Y, V))) :=
        (genericPoint_eq_bot_of_affine (.of Γ(Y, V))).symm
      change hV.isoSpec.hom ⟨π₀ z.1, hzV⟩ = hV.isoSpec.hom (genericPoint V.toScheme)
      rw [hpiV, hgenSpec]
      exact (genericPoint_eq_of_isOpenImmersion hV.isoSpec.hom).symm
    have hV_gen_Y : V.ι (genericPoint V.toScheme) = genericPoint Y :=
      genericPoint_eq_of_isOpenImmersion V.ι
    exact (congrArg V.ι.base hVgen).trans hV_gen_Y
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V₀, hV₀, hyV₀⟩ := exists_mem_isAffineOpen y₀
  have _ : Nonempty V₀ := ⟨⟨y₀, hyV₀⟩⟩
  have ⟨_, _, _⟩ := isDomain_and_isNoetherian_and_isIntegrallyClosed_of_isAffineOpen hV₀
  let ch₀ := freeBundleChartData (K := K) n V₀ hV₀ i₁
  let W_V₀ := π₀ ⁻¹ᵁ V₀ ⊓ α ⁻¹ᵁ U₁
  let Q₀ : Spec (.of (MvPolynomial (Fin n) Γ(Y, V₀))) :=
    ⟨_root_.Ideal.span {MvPolynomial.X j₀},
      (_root_.Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j₀)).mpr MvPolynomial.prime_X⟩
  have hQ₀_ht : Q₀.asIdeal.height = 1 :=
    _root_.Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero j₀)) MvPolynomial.prime_X.not_isUnit
  have hQ₀_coht : coheight Q₀ = 1 := (idealHeight_eq_coheight (.of _) Q₀).symm.trans hQ₀_ht
  let p₀ : CodimensionOnePoint P :=
    ⟨W_V₀.ι (ch₀.iso.inv Q₀), by
      rw [coheight_eq_of_isOpenImmersion W_V₀.ι, coheight_eq_of_isOpenImmersion ch₀.iso.inv]
      exact hQ₀_coht⟩
  have hp₀_notMem : p₀.1 ∉ W := by
    let φ₀ : K →+* Γ(Y, V₀) :=
      (Scheme.Spec.preimage (hV₀.isoSpec.inv ≫ V₀.ι ≫ (Y ↘ Spec (.of K)))).unop.hom
    let q₀ := Spec.map (CommRingCat.ofHom (MvPolynomial.map φ₀)) Q₀
    have hq₀_mem : MvPolynomial.X j₀ ∈ q₀.asIdeal := by
      change MvPolynomial.map φ₀ (MvPolynomial.X j₀) ∈ Q₀.asIdeal
      rw [MvPolynomial.map_X]
      exact _root_.Ideal.mem_span_singleton_self _
    have halpha : α p₀.1 = projectiveSpaceChartFromSpec K n i₁ q₀ := by
      rw [← projChartSpecIso_inv_ι]
      have hsnd := congrArg (· ≫ (projChartSpecIso K n i₁).inv ≫ U₁.ι) ch₀.inv_snd
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at hsnd
      have hres : (freeProjMap Y K n).resLE U₁ W_V₀ inf_le_right ≫ U₁.ι =
          W_V₀.ι ≫ freeProjMap Y K n := Scheme.Hom.resLE_comp_ι _ inf_le_right
      rw [hres, ← Category.assoc] at hsnd
      exact congrArg (fun f : Spec (.of (MvPolynomial (Fin n) Γ(Y, V₀))) ⟶
        projectiveSpace K n ↦ f.base Q₀) hsnd
    intro hpW
    change α p₀.1 ∈ U₀ at hpW
    rw [halpha] at hpW
    exact hpW ((mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec K n i₁ q₀
      (MvPolynomial.isHomogeneous_X K 0)).mpr (hdehom ▸ hq₀_mem))
  refine ⟨p₀, ?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hEq ↦ hEq ▸ hp₀_notMem⟩
    obtain ⟨V, hV, hzV⟩ := exists_mem_isAffineOpen (π₀ z.1)
    have _ : Nonempty V := ⟨⟨π₀ z.1, hzV⟩⟩
    have ⟨_, hz_gen⟩ := hchart_char V hV z hzV hz
    have hzV₀ : π₀ z.1 ∈ V₀ := hz_gen ▸ Scheme.genericPoint_mem V₀
    have ⟨hQz, _⟩ := hchart_char V₀ hV₀ z hzV₀ hz
    have hzU₁ : α z.1 ∈ U₁ := by
      have hpt : α z.1 = projectiveSpaceHyperplane K n := congrArg Subtype.val (h_alpha_eq z hz).2
      exact hpt.symm ▸ hH_mem
    let zW : W_V₀.toScheme := ⟨z.1, hzV₀, hzU₁⟩
    have hQeq : ch₀.iso.hom zW = Q₀ := PrimeSpectrum.ext hQz
    have hpt : zW = ch₀.iso.inv Q₀ := by
      have hiz : ch₀.iso.inv (ch₀.iso.hom zW) = zW :=
        congrArg (fun f : W_V₀.toScheme ⟶ W_V₀.toScheme ↦ f.base zW) ch₀.iso.hom_inv_id
      rw [← hiz, hQeq]
    exact Subtype.ext (congrArg W_V₀.ι.base hpt)
  · have hp₀_alpha : α p₀.1 = (projectiveSpaceHyperplane K n : projectiveSpace K n) :=
      congrArg Subtype.val (h_alpha_eq p₀ hp₀_notMem).2
    have hram : α.ramificationIdxAt p₀.1 = 1 := by
      refine ramificationIdxAt_eq_one_of_map_maximalIdeal α p₀
        (hp₀_alpha ▸ (projectiveSpaceHyperplane K n).2) ?_
      let φ₀ : K →+* Γ(Y, V₀) :=
        (Scheme.Spec.preimage (hV₀.isoSpec.inv ≫ V₀.ι ≫ (Y ↘ Spec (.of K)))).unop.hom
      have h_comm_alpha : (ch₀.iso.inv ≫ W_V₀.ι) ≫ α =
          Spec.map (CommRingCat.ofHom (MvPolynomial.map φ₀)) ≫
            ((projChartSpecIso K n i₁).inv ≫ U₁.ι) := by
        have hsnd := congrArg (· ≫ (projChartSpecIso K n i₁).inv ≫ U₁.ι) ch₀.inv_snd
        simp only [Category.assoc, Iso.hom_inv_id_assoc] at hsnd
        have hres : (freeProjMap Y K n).resLE U₁ W_V₀ inf_le_right ≫ U₁.ι =
            W_V₀.ι ≫ freeProjMap Y K n := Scheme.Hom.resLE_comp_ι _ inf_le_right
        rwa [hres, ← Category.assoc] at hsnd
      refine map_maximalIdeal_of_comm (ch₀.iso.inv ≫ W_V₀.ι)
        ((projChartSpecIso K n i₁).inv ≫ U₁.ι) α
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ₀))) h_comm_alpha Q₀ p₀.1 rfl ?_
      refine map_maximalIdeal_specMap_of_eq_map (MvPolynomial.map φ₀) Q₀ ?_
      let q₀ := Spec.map (CommRingCat.ofHom (MvPolynomial.map φ₀)) Q₀
      have hq₀_chart :
          projectiveSpaceChartFromSpec K n i₁ q₀ = projectiveSpaceHyperplane K n := by
        rw [← projChartSpecIso_inv_ι]
        exact (congrArg (fun f : Spec (.of (MvPolynomial (Fin n) Γ(Y, V₀))) ⟶
          projectiveSpace K n ↦ f.base Q₀) h_comm_alpha).symm.trans hp₀_alpha
      have hXj₀_q₀ : MvPolynomial.X j₀ ∈ q₀.asIdeal := by
        rw [← hdehom, ← mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec K n i₁ q₀
          (MvPolynomial.isHomogeneous_X K 0), hq₀_chart]
        change _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X 0) ∈
          ((projectiveSpaceHyperplane K n : projectiveSpace K n).asHomogeneousIdeal).toIdeal
        rw [projectiveSpaceHyperplane_def, asHomogeneousIdeal_projectiveSpaceHypersurfacePoint]
        exact _root_.Ideal.mem_span_singleton_self _
      have hq₀_coht : coheight q₀ = 1 := by
        have h1 : ((projChartSpecIso K n i₁).inv ≫ U₁.ι) q₀ =
            projectiveSpaceChartFromSpec K n i₁ q₀ :=
          congrArg (fun f : _ ⟶ projectiveSpace K n ↦ f.base q₀)
            (projChartSpecIso_inv_ι K n i₁)
        rw [← coheight_eq_of_isOpenImmersion ((projChartSpecIso K n i₁).inv ≫ U₁.ι),
          h1, hq₀_chart]
        exact (projectiveSpaceHyperplane K n).2
      have hq₀_ht : q₀.asIdeal.height = 1 :=
        (idealHeight_eq_coheight (.of _) q₀).trans hq₀_coht
      have hsp_prime : (_root_.Ideal.span {MvPolynomial.X j₀} :
          _root_.Ideal (MvPolynomial (Fin n) K)).IsPrime :=
        (_root_.Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j₀)).mpr MvPolynomial.prime_X
      have hq₀_eq : q₀.asIdeal = _root_.Ideal.span {MvPolynomial.X j₀} := by
        refine (eq_of_le_of_not_lt
          (_root_.Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXj₀_q₀))
          fun hlt ↦ MvPolynomial.X_ne_zero (R := K) j₀ ?_).symm
        have _ : q₀.asIdeal.FiniteHeight := by simp [q₀.asIdeal.finiteHeight_iff, hq₀_ht]
        have hbot : (_root_.Ideal.span {MvPolynomial.X j₀} :
            _root_.Ideal (MvPolynomial (Fin n) K)) = ⊥ := by
          have _ : q₀.asIdeal.IsPrime := q₀.isPrime
          rw [← _root_.Ideal.height_eq_zero_iff_eq_bot, ← Order.lt_one_iff, ← hq₀_ht]
          exact _root_.Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
        exact _root_.Ideal.span_singleton_eq_bot.mp hbot
      change Q₀.asIdeal = _root_.Ideal.map (MvPolynomial.map φ₀) q₀.asIdeal
      rw [hq₀_eq, _root_.Ideal.map_span, Set.image_singleton, MvPolynomial.map_X]
    ext z
    by_cases hz : z = p₀
    · subst hz
      rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one α _
        (hp₀_alpha ▸ (projectiveSpaceHyperplane K n).2), hram, Nat.cast_one, one_mul,
        WeilDivisor.coeff_ofPoint_self]
      have heq : (⟨α p₀.1, hp₀_alpha ▸ (projectiveSpaceHyperplane K n).2⟩ :
          CodimensionOnePoint (projectiveSpace K n)) = projectiveSpaceHyperplane K n :=
        Subtype.ext hp₀_alpha
      rw [heq, WeilDivisor.coeff_ofPoint_self]
    · rw [WeilDivisor.coeff_ofPoint_of_ne hz]
      rcases eq_or_ne (coheight (α z.1)) 1 with hz1 | hz1
      · rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one α _ hz1]
        have hne : (⟨α z.1, hz1⟩ : CodimensionOnePoint (projectiveSpace K n)) ≠
            projectiveSpaceHyperplane K n := by
          intro heq
          have hz_notW : z.1 ∉ W := by
            change α z.1 ∉ U₀
            have hpt : α z.1 = projectiveSpaceHyperplane K n := congrArg Subtype.val heq
            rw [hpt]
            intro hmem
            have hsing := codimensionOnePoint_notMem_basicOpen_zero_eq_singleton K n
            have hnot : (projectiveSpaceHyperplane K n : projectiveSpace K n) ∉ U₀ := by
              have : projectiveSpaceHyperplane K n ∈
                  ({projectiveSpaceHyperplane K n} :
                    Set (CodimensionOnePoint (projectiveSpace K n))) :=
                Set.mem_singleton _
              rwa [← hsing] at this
            exact hnot hmem
          obtain ⟨V, hV, hzV⟩ := exists_mem_isAffineOpen (π₀ z.1)
          have _ : Nonempty V := ⟨⟨π₀ z.1, hzV⟩⟩
          have ⟨_, hz_gen⟩ := hchart_char V hV z hzV hz_notW
          have hzV₀ : π₀ z.1 ∈ V₀ := hz_gen ▸ Scheme.genericPoint_mem V₀
          have ⟨hQz, _⟩ := hchart_char V₀ hV₀ z hzV₀ hz_notW
          have hzU₁ : α z.1 ∈ U₁ := by
            have hpt : α z.1 = projectiveSpaceHyperplane K n :=
              congrArg Subtype.val (h_alpha_eq z hz_notW).2
            exact hpt.symm ▸ hH_mem
          let zW : W_V₀.toScheme := ⟨z.1, hzV₀, hzU₁⟩
          have hQeq : ch₀.iso.hom zW = Q₀ := PrimeSpectrum.ext hQz
          have hpt : zW = ch₀.iso.inv Q₀ := by
            have hiz : ch₀.iso.inv (ch₀.iso.hom zW) = zW :=
              congrArg (fun f : W_V₀.toScheme ⟶ W_V₀.toScheme ↦ f.base zW)
                ch₀.iso.hom_inv_id
            rw [← hiz, hQeq]
          exact hz (Subtype.ext (congrArg W_V₀.ι.base hpt))
        rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
      · exact SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_ne_one α _ hz1

end PicardDecomposition

end AlgebraicGeometry
