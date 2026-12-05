/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.RingTheory.ClassGroup.RelNorm
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.Iwasawa.RamifiedTowerRank
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# CM Relative Class Numbers, Kummer's Formula, and $p$-Adic Weierstrass Bounds

CM relative class numbers, all-prime $p$-torsion reflection bounds, Kummer's archimedean and
$p$-adic relative class number formulas for $\mathbb{Q}(\zeta_N)$, $p$-adic Weierstrass product
bounds, and generalized Bernoulli reductions (Washington, Ch. 4, 7 & §10.2).
-/

public section
noncomputable section
open Complex Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Iwasawa
  NumberField NumberField.InfinitePlace NumberField.IsCMField NumberField.Units PowerSeries
  TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
  UniqueFactorizationMonoid ValuativeRel ClassGroup IsGalois PadicAlgCl
open Algebra (IsQuadraticExtension IsUnramifiedAt)
open DirichletCharacter (changeLevel changeLevel_primitiveCharacter changeLevel_trans
  changeLevel_injective changeLevel_eq_cast_of_dvd mem_conductorSet_iff_conductor_dvd
  natCast_mul_generalizedBernoulli_one_of_ne_one natCast_mul_generalizedBernoulli_one_of_dvd
  primitiveCharacter_isPrimitive primitiveCharacter_apply_of_isCoprime even_or_odd even_one)
open Ideal (span_singleton_eq_span_singleton span_singleton_eq_bot span_singleton_mul_span_singleton
  span_singleton_pow map_span dvd_span_singleton relNorm_algebraMap absNorm_span_singleton
  mem_comap comap_comap span_singleton_one relNorm_singleton)
open IntermediateField (fixedField mem_fixedField_iff finrank_fixedField_eq_card
  fixingSubgroup_fixedField mem_bot)
open Module (finrank finrank_mul_finrank finrank_pos)
open MonoidHom (mem_ker comp_apply)
open MulEquiv (apply_symm_apply symm_apply_apply)
open NumberField.RingOfIntegers (coe_injective coe_eq_algebraMap)
open Polynomial (nthRootsFinset mem_nthRootsFinset eval₂_eq_sum_range eval_sub eval_X eval_C
  eval_pow eval_prod eval₂_congr aeval_def hom_eval₂ cyclotomic degree_cyclotomic
  isRoot_cyclotomic_iff monic_X_pow_sub_one nthRoots evalRingHom X_sub_C_ne_zero coe_evalRingHom)
open Subgroup (mem_zpowers zpowers_le mem_top index_mul_card index_eq_card card_subgroup_dvd_card)
open TauCeti.Iwasawa (levelCoordinate levelCoordinate_coe)
open Units (val_pow_eq_pow_val val_inv_eq_inv_val val_mul val_one val_mk0)
open ZMod (unitOfCoprime coe_unitOfCoprime isUnit_iff_coprime natCast_zmod_val cast_eq_val)
open scoped ComplexConjugate NumberField Pointwise Polynomial PowerSeries Real ValuativeRel
  nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.CyclotomicRelativeClass
/-! ### 1. CM Norm Surjectivity, Capitulation Bound, and `p`-Torsion Reflection -/
section CMTorsionReflection
/-- The relative class number $h^-(K) = h(K) / h(K^+)$ of a number field $K$. -/
@[expose] def relativeClassNumber (K : Type*) [Field K] [NumberField K] : ℕ :=
  classNumber K / classNumber (maximalRealSubfield K)

/-- Definitional unfolding of `relativeClassNumber`. -/
theorem relativeClassNumber_def (K : Type*) [Field K] [NumberField K] : relativeClassNumber K =
  classNumber K / classNumber (maximalRealSubfield K) := rfl

private theorem ideal_pow_inj {R : Type*} [CommRing R] [IsDedekindDomain R]
    {n : ℕ} (hn : n ≠ 0) {J₁ J₂ : Ideal R} (h : J₁ ^ n = J₂ ^ n) : J₁ = J₂ := by
  have hbot (J : Ideal R) (hJ : J ^ n = 0) : J = 0 := by_contra fun hne ↦ Nat.rec one_ne_zero (fun _
   ih ↦ (by rw [pow_succ]; exact Ideal.mul_eq_bot.not.mpr (not_or.mpr ⟨ih, hne⟩))) n hJ
  by_cases h1 : J₁ = 0; · rw [h1, zero_pow hn] at h; exact h1.trans (hbot J₂ h.symm).symm
  by_cases h2 : J₂ = 0; · rw [h2, zero_pow hn] at h; exact (hbot J₁ h).trans h2.symm
  have hnf := congrArg normalizedFactors h; simp only [normalizedFactors_pow] at hnf; have hnf_eq :
   normalizedFactors J₁ = normalizedFactors J₂ := Multiset.ext.mpr fun P ↦ Nat.eq_of_mul_eq_mul_left
   (Nat.pos_of_ne_zero hn) (by simpa [Multiset.count_nsmul] using congrArg (Multiset.count P) hnf);
   obtain ⟨u, hu⟩ := (prod_normalizedFactors h1).symm.trans (hnf_eq ▸ prod_normalizedFactors h2);
   rwa [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu

private theorem card_ker_ext_le_two (K : Type*) [Field K] [NumberField K] [IsCMField K] : Nat.card
  (extendedHom (𝓞 (maximalRealSubfield K)) (𝓞 K)).ker ≤ 2 := by
  let Kp := maximalRealSubfield K; let τ := complexConj K; let τO := RingOfIntegers.mapRingEquiv
   τ.toRingEquiv; let ιO := algebraMap (𝓞 Kp) (𝓞 K); let ιK := algebraMap (𝓞 K) K; let ιKp :=
   algebraMap (𝓞 Kp) Kp; let Q := (torsion K) ⧸ (unitsMulComplexConjInv K).range; let extI :=
   extendedIdeal (𝓞 Kp) (𝓞 K); let hKer := (extendedHom (𝓞 Kp) (𝓞 K)).ker; let uK (w : (𝓞 K)ˣ) : K
   := ((w : 𝓞 K) : K); let tK (w : torsion K) : K := uK w.1
  have hker_data : ∀ c ∈ hKer, ∃ (I : (Ideal (𝓞 Kp))⁰) (a : 𝓞 K) (u : torsion K), a ≠ 0 ∧ mk0 I = c
   ∧ (extI I : Ideal (𝓞 K)) = Ideal.span {a} ∧ ((u : (𝓞 K)ˣ) : 𝓞 K) * a = τO a := fun c hc ↦ by
    obtain ⟨I, rfl⟩ := mk0_surjective c; rw [mem_ker, extendedHom_mk0, mk0_eq_one_iff] at hc; obtain
     ⟨a, ha⟩ := hc; change Ideal.map ιO I.1 = Ideal.span {a} at ha; have ha0 : a ≠ 0 := fun h0 ↦
     mem_nonZeroDivisors_iff_ne_zero.mp (extI I).2
     (by change Ideal.map ιO I.1 = 0; rw [ha, h0, Ideal.zero_eq_bot, span_singleton_eq_bot]); obtain
     ⟨u, hu⟩ := span_singleton_eq_span_singleton.mp (show Ideal.span {a} = Ideal.span {τO a} from
     (by
     rw [show Ideal.span {τO a} = Ideal.map τO.toRingHom (Ideal.span {a}) from
      (by rw [map_span, Set.image_singleton]; rfl), ← ha, Ideal.map_map, show τO.toRingHom.comp ιO =
      ιO from RingHom.ext fun x ↦ coe_injective (τ.commutes x)])); have hτa : τO a = (u : 𝓞 K) * a
     := (by simpa [mul_comm] using hu.symm); have hτu : τO (u : 𝓞 K) * (u : 𝓞 K) = 1 :=
     mul_right_cancel₀ ha0 (by
     rw [mul_assoc, ← hτa, ← map_mul, ← hτa, one_mul, show τO (τO a) = a from coe_injective
      (complexConj_apply_apply K (a : K))])
    refine ⟨I, a, ⟨u, (mem_torsion K).mpr fun w ↦ by
      rw [← InfinitePlace.norm_embedding_eq]; have h2 := congrArg (fun x ↦ Complex.re (w.embedding
       (ιK x))) hτu; have hτw : w.embedding (ιK (τO (u : 𝓞 K))) = conj (w.embedding (ιK (u : 𝓞 K)))
       := complexEmbedding_complexConj K w.embedding ((u : 𝓞 K) : K); simp only [map_mul, map_one,
       hτw] at h2; rw [mul_comm, mul_conj, ofReal_re, one_re, normSq_eq_norm_sq] at h2; nlinarith
       [norm_nonneg (w.embedding ((u : 𝓞 K) : K))]⟩, ha0, rfl, ha, hτa.symm⟩
  choose I a u ha hI hsp hτ using hker_data; refine (Nat.card_le_card_of_injective (fun c : hKer ↦
   (QuotientGroup.mk (u c.1 c.2) : Q)) fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h12 ↦ ?_).trans (Nat.le_of_dvd
   (by norm_num) (by simpa [Q, index_eq_card] using index_unitsMulComplexConjInv_range_dvd K))
  let I₁ := I c₁ hc₁; let a₁ := a c₁ hc₁; let u₁ := u c₁ hc₁; let I₂ := I c₂ hc₂; let a₂ := a c₂
   hc₂; let u₂ := u c₂ hc₂; obtain ⟨v, hv⟩ := QuotientGroup.eq.mp h12; have hv_eq : uK v * (τ (uK
   v))⁻¹ = (tK u₁)⁻¹ * tK u₂ := (by
   simpa [uK, tK, unitsMulComplexConjInv_apply, coe_eq_algebraMap, τ, Subgroup.coe_mul]
    using congrArg tK hv); let x : K := (a₂ : K) * uK v * (a₁ : K)⁻¹; have ha₁K : (a₁ : K) ≠ 0 :=
   (map_ne_zero_iff _ coe_injective).mpr (ha c₁ hc₁); have ha₂K : (a₂ : K) ≠ 0 := (map_ne_zero_iff _
   coe_injective).mpr (ha c₂ hc₂); have hnv : uK v ≠ 0 := (by simp [uK]); have hτx : τ x = x := (by
   have hτa₁ : τ (a₁ : K) = tK u₁ * (a₁ : K) := (congrArg ιK (hτ c₁ hc₁).symm).trans (map_mul ..);
    have hτa₂ : τ (a₂ : K) = tK u₂ * (a₂ : K) := (congrArg ιK (hτ c₂ hc₂).symm).trans (map_mul ..);
    have hnu₁ : tK u₁ ≠ 0 := (by simp [tK, uK]); have hnu₂ : tK u₂ ≠ 0 := (by simp [tK, uK]);
    have hτv : τ (uK v) = uK v * tK u₁ * (tK u₂)⁻¹ := (by
    field_simp [(map_ne_zero_iff τ τ.injective).mpr hnv, hnu₁, hnu₂] at hv_eq ⊢; linear_combination
     -hv_eq); simp only [x, map_mul, map_inv₀, hτa₁, hτa₂, hτv]; field_simp [ha₁K, ha₂K, hnv, hnu₁,
    hnu₂]); obtain ⟨r, den, hden, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 Kp) (⟨x,
   (complexConj_eq_self_iff K x).mp hτx⟩ : Kp); have hden0 : (den : 𝓞 Kp) ≠ 0 :=
   mem_nonZeroDivisors_iff_ne_zero.mp hden; have hdenK : ιKp (den : 𝓞 Kp) ≠ 0 := (map_ne_zero_iff _
   coe_injective).mpr hden0; have hnum : ιKp r = ιKp (den : 𝓞 Kp) * ⟨x, (complexConj_eq_self_iff K
   x).mp hτx⟩ := (by rw [← hdiv, mul_div_cancel₀ _ hdenK]); have hr0 : r ≠ 0 := fun hr0 ↦
   mul_ne_zero (mul_ne_zero ha₂K hnv) (inv_ne_zero ha₁K) (congrArg Subtype.val ((mul_eq_zero.mp
   (by rw [hr0, map_zero] at hnum; exact hnum.symm)).resolve_left hdenK)); have heq_alg : ιO r * a₁
   = ιO (den : 𝓞 Kp) * (a₂ * (v : 𝓞 K)) := coe_injective (by
   have h1 := congrArg (algebraMap Kp K) hnum; rw [map_mul] at h1; change ιK (ιO r * a₁) = ιK (ιO
    (den : 𝓞 Kp) * (a₂ * (v : 𝓞 K))); simp only [map_mul, show ιK (ιO r) = ιK (ιO (den : 𝓞 Kp)) * x
    from h1, x]; change _ * (a₁ : K) = _ * ((a₂ : K) * uK v); field_simp [ha₁K]); have hnorm :=
   congrArg (Ideal.relNorm (𝓞 Kp)) (show Ideal.map ιO (Ideal.span {r} * I₁.1) = Ideal.map ιO
   (Ideal.span {(den : 𝓞 Kp)} * I₂.1) from (by
   simp only [Ideal.map_mul, map_span, Set.image_singleton]; change Ideal.span _ * (extI I₁ : Ideal
    (𝓞 K)) = Ideal.span _ * (extI I₂ : Ideal (𝓞 K)); rw [hsp c₁ hc₁, hsp c₂ hc₂,
    span_singleton_mul_span_singleton, span_singleton_mul_span_singleton, heq_alg, ← mul_assoc];
    exact Ideal.span_singleton_mul_right_unit v.isUnit _)); rw [relNorm_algebraMap,
   relNorm_algebraMap] at hnorm; exact Subtype.ext (by
   dsimp only; rw [← hI c₁ hc₁, ← hI c₂ hc₂, mk0_eq_mk0_iff]; exact ⟨r, den, hr0, hden0,
    ideal_pow_inj (finrank_pos (R := 𝓞 Kp) (M := 𝓞 K)).ne' hnorm⟩)

private theorem surj_res_cm {Kp K H E : Type*} [Field Kp] [NumberField Kp] [Field K] [NumberField K]
  [IsTotallyComplex K] [Algebra Kp K] [IsQuadraticExtension Kp K] [Field H] [NumberField H]
  [IsTotallyReal H] [Algebra Kp H] [IsGalois Kp H] [Field E] [Algebra K E] [FiniteDimensional K E]
  [IsGalois K E] [Algebra Kp E] [IsScalarTower Kp K E] (jH : H →ₐ[Kp] E) : Function.Surjective
  (jH.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom Kp) : Gal(E/K) →* Gal(H/Kp)) := by
  let resH : Gal(E/K) →* Gal(H/Kp) := jH.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom Kp);
   let F0 : IntermediateField Kp H := fixedField resH.range; have hmemK (x : F0) : ∃ y : K,
   algebraMap K E y = jH x.1 := (by
   have hfix : jH x.1 ∈ fixedField (⊤ : Subgroup Gal(E/K)) := (by
    rw [mem_fixedField_iff]; intro σ _; exact (jH.restrictNormalHom_commutes (σ.restrictScalars Kp)
     x.1).symm.trans (congrArg jH (x.2 ⟨resH σ, ⟨σ, rfl⟩⟩))); rwa [fixedField_top (F := K) (E := E),
    mem_bot] at hfix); have hinj := (algebraMap K E).injective; have hm (x : F0) := (hmemK
   x).choose_spec; let fK : F0 →ₐ[Kp] K := ⟨⟨⟨⟨fun x ↦ (hmemK x).choose, hinj
   (by rw [map_one, hm 1]; exact map_one jH)⟩, fun x y ↦ hinj (by rw [map_mul, hm, hm, hm]; simp)⟩,
   hinj (by rw [map_zero, hm 0]; exact map_zero jH), fun x y ↦ hinj
   (by rw [map_add, hm, hm, hm]; simp)⟩, fun r ↦ hinj
   (by rw [hm]; exact (jH.commutes r).trans (IsScalarTower.algebraMap_apply ..))⟩
  have hdeg1 : finrank Kp F0 = 1 := by
    have hle : finrank Kp F0 ≤ 2 := (by
     rw [LinearEquiv.finrank_eq fK.equivFieldRange.toLinearEquiv,
      ← IsQuadraticExtension.finrank_eq_two Kp K]; exact Submodule.finrank_le
      fK.fieldRange.toSubmodule)
    have hne2 : finrank Kp F0 ≠ 2 := fun h2 ↦ by
      have htop : fK.fieldRange = ⊤ := IntermediateField.ext fun x ↦ by
        simpa using Submodule.eq_top_iff'.mp (Submodule.eq_top_of_finrank_eq (S :=
         fK.fieldRange.toSubmodule) (by
         change finrank Kp fK.fieldRange = finrank Kp K; rw [← LinearEquiv.finrank_eq
          fK.equivFieldRange.toLinearEquiv, h2, IsQuadraticExtension.finrank_eq_two Kp K])) x
      have : IsTotallyReal F0 := ⟨fun w ↦ by
        let : Algebra F0 ℂ := w.embedding.toAlgebra; have : Algebra.IsAlgebraic F0 H :=
         Algebra.IsAlgebraic.tower_top (K := Kp) F0; let ψ : H →ₐ[F0] ℂ := IsAlgClosed.lift; rw
         [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]; ext x; change conj (algebraMap F0
         ℂ x) = algebraMap F0 ℂ x; simpa only [ComplexEmbedding.conjugate_coe_eq,
         AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ.commutes x] using RingHom.congr_fun
         (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal ψ.toRingHom))
         (algebraMap F0 H x)⟩
      have : IsTotallyReal K := IsTotallyReal.ofRingEquiv (fK.equivFieldRange.toRingEquiv.trans
       ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv); exact
       (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex (Classical.arbitrary _)))
       (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace K)))
    have := finrank_pos (R := Kp) (M := F0); omega
  intro g; change g ∈ resH.range; rw [Subgroup.eq_top_of_card_eq resH.range (by
   have h2 := finrank_mul_finrank Kp F0 H; rwa [hdeg1, one_mul, finrank_fixedField_eq_card
    resH.range, ← card_aut_eq_finrank Kp H] at h2)]; exact mem_top g

private theorem frob_hilbertArtin (E0 : Type) [Field E0] [NumberField E0] (P0 : HeightOneSpectrum (𝓞
  E0)) (QH : Ideal (𝓞 ↥(hilbertClassField E0))) [QH.IsPrime] [QH.LiesOver P0.asIdeal] :
  IsArithFrobAt (𝓞 E0) (hilbertClassArtinEquiv E0 P0.classGroupMk) QH := by
  let I : integralIdealsPrimeTo (Modulus.one E0) := ⟨P0.asIdeal,
   Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨P0.ne_bot, fun _ hv _ ↦
   absurd (Modulus.support_one (K := E0) ▸ hv) (notMem_empty _)⟩)⟩; have hmk_eq :
   hilbertClassArtinEquiv E0 P0.classGroupMk = rayClassArtinMap (Modulus.one E0)
   (isAdmissibleModulus_rayClassField _) (idealClass _ I) := (by
   rw [P0.classGroupMk_eq_mk E0, idealClass_apply, ← rayClassArtinEquiv_apply,
    ← hilbertClassArtinEquiv_mk]; congr 2; exact Units.ext
    (by rw [val_mk0, NumberFieldArithmetic.coe_integralIdealsAwayHom])); exact hmk_eq.symm ▸
   isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField _) I QH

private theorem artin_comp_relNorm {Kp K : Type} [Field Kp] [NumberField Kp] [Field K] [NumberField
  K] [Algebra Kp K] [Algebra Kp ↥(hilbertClassField K)] [IsScalarTower Kp K ↥(hilbertClassField K)]
  (jHK : ↥(hilbertClassField Kp) →ₐ[Kp] ↥(hilbertClassField K)) (c : ClassGroup (𝓞 K)) :
  (jHK.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom Kp)) (hilbertClassArtinEquiv K c) =
  hilbertClassArtinEquiv Kp (relNorm (𝓞 Kp) c) := by
  let H := hilbertClassField Kp; let HK := hilbertClassField K; let : Algebra H HK :=
   jHK.toRingHom.toAlgebra; have : IsScalarTower Kp H HK := IsScalarTower.of_algebraMap_eq fun x ↦
   (jHK.commutes x).symm; let lhs : ClassGroup (𝓞 K) →* Gal(H/Kp) := (jHK.restrictNormalHom.comp
   (AlgEquiv.restrictScalarsHom Kp)).comp (hilbertClassArtinEquiv K).toMonoidHom; let rhs :
   ClassGroup (𝓞 K) →* Gal(H/Kp) := (hilbertClassArtinEquiv Kp).toMonoidHom.comp (relNorm (𝓞 Kp));
   obtain ⟨T, _, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 K);
   refine ((top_unique (hT ▸ Subgroup.closure_mono (Set.image_subset_range _ T))) ▸
   (Subgroup.closure_le (K := lhs.eqLocus rhs)).mpr ?_) (mem_top c)
  rintro _ ⟨P, rfl⟩; let v := P.under (𝓞 Kp); have : P.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩; obtain
   ⟨Q, hQ_p, hQ_o⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 HK))); have : Q.IsPrime :=
   hQ_p; have : Q.LiesOver P.asIdeal := hQ_o; let Q' : Ideal (𝓞 H) := Q.under (𝓞 H);
   have : Q'.IsPrime := Ideal.comap_isPrime _ _; have hQ'_ne : Q' ≠ ⊥ := Ideal.under_ne_bot _
   (Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q); have : Q'.LiesOver v.asIdeal := ⟨by
   have : IsScalarTower (𝓞 Kp) (𝓞 K) (𝓞 HK) := IsScalarTower.of_algebraMap_eq fun r ↦ coe_injective
    (IsScalarTower.algebraMap_apply Kp K HK (r : Kp)); have : IsScalarTower (𝓞 Kp) (𝓞 H) (𝓞 HK) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ coe_injective (jHK.commutes (r : Kp)).symm; change
    P.asIdeal.comap _ = (Q.comap _).comap _; rw [Q.over_def P.asIdeal, comap_comap, comap_comap,
    ← IsScalarTower.algebraMap_eq (𝓞 Kp) (𝓞 K) (𝓞 HK), IsScalarTower.algebraMap_eq (𝓞 Kp) (𝓞 H) (𝓞
    HK)]⟩; let f := P.asIdeal.inertiaDeg (𝓞 Kp); let q1 := Nat.card (𝓞 Kp ⧸ v.asIdeal); let σ1 :=
   hilbertClassArtinEquiv Kp v.classGroupMk; let σK := hilbertClassArtinEquiv K P.classGroupMk; let
   mkQ := Ideal.Quotient.mk Q'; let : Field (𝓞 Kp ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal;
   let : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal; have hcard_P : Nat.card (𝓞 K ⧸
   P.asIdeal) = q1 ^ f := (by
   dsimp only [f, q1]; rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal P.asIdeal, Nat.card_congr
    (Module.finBasis (𝓞 Kp ⧸ v.asIdeal) (𝓞 K ⧸ P.asIdeal)).equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin]); have hpf (x : 𝓞 H) : mkQ ((σ1 ^ f) • x) = (mkQ x) ^ (q1 ^ f) :=
   (by have h1 := (frob_hilbertArtin Kp v Q').mk_pow_smul f x; rwa [← Q'.over_def v.asIdeal] at h1);
   have hlhs_frob (x : 𝓞 H) : mkQ ((lhs P.classGroupMk) • x) = (mkQ x) ^ (q1 ^ f) := (by
   have hmem2 := frob_hilbertArtin K P Q (algebraMap (𝓞 H) (𝓞 HK) x); rw [← Q.over_def P.asIdeal,
    hcard_P] at hmem2; have hsm : algebraMap (𝓞 H) (𝓞 HK) ((lhs P.classGroupMk) • x) = σK •
    algebraMap (𝓞 H) (𝓞 HK) x := coe_injective (jHK.restrictNormalHom_commutes (σK.restrictScalars
    Kp) (x : H)); have : Q.LiesOver Q' := ⟨rfl⟩; apply Ideal.Quotient.eq.mpr; rwa [Q.over_def Q',
    mem_comap, map_sub, map_pow, hsm]); have : Q'.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
   hQ'_ne inferInstance; let : Field (𝓞 H ⧸ Q') := Ideal.Quotient.field Q'; have : Module.Finite (𝓞
   Kp) (𝓞 H) := Module.Finite.of_restrictScalars_finite ℤ _ _; have : IsGaloisGroup Gal(H/Kp) (𝓞 Kp)
   (𝓞 H) := IsGaloisGroup.of_isFractionRing Gal(H/Kp) (𝓞 Kp) (𝓞 H) Kp H
  have hdiff : (σ1 ^ f)⁻¹ * lhs P.classGroupMk ∈ Q'.inertia Gal(H/Kp) := Ideal.mem_inertia.mpr fun x
   ↦ by
    have h1 := hpf ((σ1 ^ f)⁻¹ • ((lhs P.classGroupMk) • x - (σ1 ^ f) • x)); rw [smul_inv_smul,
     Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.Quotient.eq.mp ((hlhs_frob x).trans (hpf x).symm))]
     at h1; have hinv := Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h1.symm); rwa
     [smul_sub, inv_smul_smul, ← mul_smul] at hinv
  rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal Q').mp (isUnramifiedAt_hilbertClassField
   Kp ⟨Q', inferInstance, hQ'_ne⟩), Subgroup.mem_bot, inv_mul_eq_one] at hdiff; change lhs
   P.classGroupMk = rhs P.classGroupMk; rw [← hdiff]; have hrel : relNorm (𝓞 Kp) P.classGroupMk =
   v.classGroupMk ^ f := (by
   rw [P.classGroupMk_eq_mk0, relNorm_mk0, v.classGroupMk_eq_mk0, ← map_pow]; exact congrArg mk0
    (Subtype.ext (by
    rw [Ideal.coe_relNorm0, SubmonoidClass.coe_pow]; exact Ideal.relNorm_eq_pow_of_isMaximal
     P.asIdeal v.asIdeal))); simp [rhs, hrel, σ1]

private theorem norm_real_eq_conj (E : Type*) [Field E] [NumberField E] [IsCMField E] (y : E) :
  ((Algebra.norm (maximalRealSubfield E) y : maximalRealSubfield E) : E) = y * complexConj E y := by
  classical
  have hne : (1 : Gal(E / maximalRealSubfield E)) ≠ complexConj E := fun heq ↦
    let ⟨φ⟩ := Embeddings.instNonemptyRingHom E ℂ
    (ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal φ))
     (RingHom.ext fun z ↦ (by simpa [← heq] using (complexEmbedding_complexConj E φ z).symm))
  have huniv : (univ : Finset Gal(E / maximalRealSubfield E)) = {1, complexConj E} :=
   (Finset.eq_of_subset_of_card_le (subset_univ _) (by
   rw [card_pair hne, card_univ, ← Nat.card_eq_fintype_card, card_aut_eq_finrank]; exact
    (IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E).le)).symm; change algebraMap
   (maximalRealSubfield E) E (Algebra.norm (maximalRealSubfield E) y) = _; rw
   [Algebra.norm_eq_prod_automorphisms (maximalRealSubfield E) y, huniv, prod_pair hne]; rfl
section CMTypeZero
variable (K : Type) [Field K] [NumberField K] [IsCMField K]
/-- **Surjectivity of the CM ideal-class norm**: for every CM number field $K$, the relative norm
$\mathrm{Cl}(\mathcal{O}_K) \to \mathrm{Cl}(\mathcal{O}_{K^+})$ is surjective. -/
theorem surjective_relNorm_classGroup_maximalRealSubfield : Function.Surjective (relNorm (𝓞
  (maximalRealSubfield K)) : ClassGroup (𝓞 K) →* ClassGroup (𝓞 (maximalRealSubfield K))) := by
  let Kp : Type := maximalRealSubfield K; let H := hilbertClassField Kp;
   have : IsUnramifiedAtInfinitePlaces Kp H := isUnramifiedAtInfinitePlaces_hilbertClassField Kp;
   have : IsTotallyReal H := IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := Kp) (K := H);
   obtain ⟨M, _, _, _, _, hinfM, j, hj, _, hurM⟩ := exists_unramified_abelian_compositum (E1 := Kp)
   (E2 := K) (L1 := H) (isUnramifiedAt_hilbertClassField Kp); let ιM : M →ₐ[K] SeparableClosure K :=
   IsSepClosed.lift; let HK := hilbertClassField K; have hle_HK : ιM.fieldRange ≤ HK :=
   (fieldRange_le_hilbertClassField_iff ιM).mpr ⟨hurM, hinfM⟩; let jHK : H →ₐ[Kp] HK := ⟨⟨⟨⟨fun x ↦
   ⟨ιM (j x), hle_HK ⟨j x, rfl⟩⟩, Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by simp)⟩,
   Subtype.ext (by simp), fun _ _ ↦ Subtype.ext (by simp)⟩, fun x ↦ Subtype.ext (by
   change ιM (j (algebraMap Kp H x)) = algebraMap K (SeparableClosure K) (algebraMap Kp K x); rw [hj
    x, ιM.commutes])⟩; intro c; obtain ⟨σ, hσ⟩ := surj_res_cm (K := K) jHK (hilbertClassArtinEquiv
   Kp c); refine ⟨(hilbertClassArtinEquiv K).symm σ, (hilbertClassArtinEquiv Kp).injective ?_⟩
  rw [← artin_comp_relNorm (Kp := Kp) (K := K) jHK, apply_symm_apply, hσ]

private theorem classNum_eq_mul_ker : classNumber K = classNumber (maximalRealSubfield K) * Nat.card
  (relNorm (𝓞 (maximalRealSubfield K)) (S := 𝓞 K)).ker := by
  let N := relNorm (𝓞 (maximalRealSubfield K)) (S := 𝓞 K); have hlag := (index_mul_card N.ker).symm;
   rw [index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective N
   (surjective_relNorm_classGroup_maximalRealSubfield K)).toEquiv] at hlag; simpa [classNumber,
   Nat.card_eq_fintype_card] using hlag

/-- **Divisibility $h(K^+) \mid h(K)$ for every CM number field $K$.** -/
theorem classNumber_maximalRealSubfield_dvd_classNumber : classNumber (maximalRealSubfield K) ∣
  classNumber K := (classNum_eq_mul_ker K).symm ▸ dvd_mul_right _ _

/-- The kernel of $\mathrm{Cl}(\mathcal{O}_K) \to \mathrm{Cl}(\mathcal{O}_{K^+})$ has
cardinality $h^-(K)$. -/
theorem natCard_ker_relNorm_eq_relativeClassNumber : Nat.card (relNorm (𝓞 (maximalRealSubfield K))
  (S := 𝓞 K)).ker = relativeClassNumber K := by
  rw [relativeClassNumber_def, classNum_eq_mul_ker K, Nat.mul_div_cancel_left _ (classNumber_pos _)]

private theorem card_le_ker_mul {A B : Type*} [Group A] [Group B] [Finite B] (f : A →* B) : Nat.card
  A ≤ Nat.card f.ker * Nat.card B := by
  have hlag := (index_mul_card f.ker).symm; rw [index_eq_card, Nat.card_congr
   (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm] at hlag; rw [hlag]; exact
   Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card f.range))

private theorem card_subPowKer {G : Type*} [CommGroup G] (H : Subgroup G) (p : ℕ) : Nat.card
  (powMonoidHom p : H →* H).ker = Nat.card {c : H // c.1 ^ p = 1} := Nat.card_congr ⟨fun x ↦ ⟨x.1,
  congrArg Subtype.val x.2⟩, fun x ↦ ⟨x.1, Subtype.ext x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem pval_torsion_le (p : ℕ) [hp : Fact p.Prime] (hKp_le : Nat.card {c : ClassGroup (𝓞
  (maximalRealSubfield K)) // c ^ p = 1} ≤
      p * Nat.card {c : (relNorm (𝓞 (maximalRealSubfield K)) (S := 𝓞 K)).ker // c.1 ^ p = 1}) :
    padicValNat p (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1}) ≤ 2 * padicValNat p
     (relativeClassNumber K) + 1 := by
  let Kp : Type := maximalRealSubfield K; let N := relNorm (𝓞 Kp) (S := 𝓞 K); let TK :=
   (powMonoidHom p : ClassGroup (𝓞 K) →* _).ker; let TKp := (powMonoidHom p : ClassGroup (𝓞 Kp) →*
   _).ker; let Np := (powMonoidHom p : N.ker →* _).ker; let N_T : TK →* TKp := ⟨⟨fun c ↦ ⟨N c.1,
   (by change (N c.1) ^ p = 1; rw [← map_pow, show c.1 ^ p = 1 from c.2, map_one])⟩, Subtype.ext
   (map_one N)⟩, fun a b ↦ Subtype.ext (map_mul N a.1 b.1)⟩
  have hker_le : Nat.card N_T.ker ≤ Nat.card Np := Nat.card_le_card_of_injective (fun x : N_T.ker ↦
   (⟨⟨x.1.1, congrArg Subtype.val (mem_ker.mp x.2)⟩, Subtype.ext x.1.2⟩ : Np))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (·.1.1) h)))
  have hTK_le : Nat.card TK ≤ p * Nat.card Np ^ 2 := (by
   rw [sq, ← mul_assoc, mul_comm p, mul_assoc]; rw [← card_subPowKer N.ker p] at hKp_le; exact
    (card_le_ker_mul N_T).trans (Nat.mul_le_mul hker_le hKp_le)); obtain ⟨a, ha⟩ :=
   IsPGroup.iff_card.mp (show IsPGroup p TK from fun c ↦ ⟨1, Subtype.ext
   (by rw [pow_one]; exact c.2)⟩); obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (show IsPGroup p Np from
   fun c ↦ ⟨1, Subtype.ext (by rw [pow_one]; exact c.2)⟩); have hab : a ≤ 2 * b + 1 :=
   (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (by
   rw [← ha, show p ^ (2 * b + 1) = p * (p ^ b) ^ 2 from
    (by rw [← pow_mul, mul_comm b 2, mul_comm p, ← pow_succ]), ← hb]; exact hTK_le); have hb_le : b
   ≤ padicValNat p (relativeClassNumber K) := (by
   rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le
    (natCard_ker_relNorm_eq_relativeClassNumber K ▸ Nat.card_pos.ne')).mp (hb ▸
    natCard_ker_relNorm_eq_relativeClassNumber K ▸ card_subgroup_dvd_card Np)); change padicValNat p
   (Nat.card TK) ≤ _; rw [ha, Nat.padicValNat_def, Nat.multiplicity_prime_pow a]; omega

/-- **Dyadic CM $2$-torsion bound**: for every CM number field $K$,
$v_2(|\mathrm{Cl}(\mathcal{O}_K)[2]|) \le 2 v_2(h^-(K)) + 1$. -/
theorem padicValNat_card_two_torsion_le_of_isCMField : padicValNat 2 (Nat.card {c : ClassGroup (𝓞 K)
  // c ^ 2 = 1}) ≤ 2 * padicValNat 2 (relativeClassNumber K) + 1 := by
  let Kp : Type := maximalRealSubfield K; let N := relNorm (𝓞 Kp) (S := 𝓞 K); let j := extendedHom
   (𝓞 Kp) (𝓞 K); let TKp := (powMonoidHom 2 : ClassGroup (𝓞 Kp) →* _).ker; let N2 := (powMonoidHom 2
   : N.ker →* _).ker; let j_T : TKp →* N2 := ⟨⟨fun c ↦ ⟨⟨j c.1, (by
   rw [mem_ker, relNorm_extendedHom, (IsFractionRing.finrank_eq (𝓞 Kp) Kp (𝓞 K) K).symm,
    IsQuadraticExtension.finrank_eq_two Kp K]; exact c.2)⟩, Subtype.ext
   (by change (j c.1) ^ 2 = 1; rw [← map_pow, show c.1 ^ 2 = 1 from c.2, map_one])⟩, Subtype.ext
   (Subtype.ext (map_one j))⟩, fun a b ↦ Subtype.ext (Subtype.ext (map_mul j a.1 b.1))⟩;
   have hker_le : Nat.card j_T.ker ≤ 2 := (Nat.card_le_card_of_injective (fun x : j_T.ker ↦ (⟨x.1.1,
   mem_ker.mpr (congrArg (fun y : N2 ↦ y.1.1) (mem_ker.mp x.2))⟩ : j.ker)) (fun _ _ h ↦ Subtype.ext
   (Subtype.ext (congrArg (fun z : j.ker ↦ z.1) h)))).trans (card_ker_ext_le_two K); refine
   pval_torsion_le K 2 ?_; change Nat.card TKp ≤ 2 * _; rw [← card_subPowKer N.ker 2]
  exact (card_le_ker_mul j_T).trans (Nat.mul_le_mul_right _ hker_le)
end CMTypeZero
private theorem exists_ideal_pow {p : ℕ} [_hp : Fact p.Prime] {K L : Type*} [Field K] [NumberField
  K] [Field L] [NumberField L] [Algebra K L] (hur : ∀ Q : HeightOneSpectrum (𝓞 L), IsUnramifiedAt (𝓞
  K) Q.asIdeal)
    {x : 𝓞 K} (hx : x ≠ 0) {γ : 𝓞 L} (hγ : algebraMap (𝓞 K) (𝓞 L) x = γ ^ p) :
    ∃ I : Ideal (𝓞 K), I ^ p = Ideal.span {x} := by
  classical
  let f := algebraMap (𝓞 K) (𝓞 L); let S := normalizedFactors (Ideal.span {x}); have hf_inj :
   Function.Injective f := fun _ _ h ↦ coe_injective ((algebraMap K L).injective (congrArg
   (algebraMap (𝓞 L) L) h))
  have hmap_ne (J : Ideal (𝓞 K)) (hJ : J ≠ 0) : Ideal.map f J ≠ 0 := fun h0 ↦
    let ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    (map_ne_zero_iff f hf_inj).mpr ha0 (Ideal.mem_bot.mp
     (by rw [← Ideal.zero_eq_bot, ← h0]; exact Ideal.mem_map_of_mem f ha))
  have hS_prod : S.prod = Ideal.span {x} := (by
   obtain ⟨u, hu⟩ := prod_normalizedFactors (mt span_singleton_eq_bot.mp hx : Ideal.span {x} ≠ (0 :
    Ideal (𝓞 K))); rwa [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu)
  have hdvd_cnt (P : Ideal (𝓞 K)) (hPS : P ∈ S) : p ∣ Multiset.count P S := by
    have hPp := prime_of_normalized_factor P hPS; have hPprime := Ideal.isPrime_of_prime hPp; obtain
     ⟨Q, hQp, hQo⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L))); have : Q.IsPrime := hQp;
     have : Q.LiesOver P := hQo; have : IsUnramifiedAt (𝓞 K) Q := hur ⟨Q, hQp,
     Ideal.ne_bot_of_liesOver_of_ne_bot hPp.ne_zero Q⟩
    let k := Multiset.count P S; let T := S.filter (· ≠ P)
    have hsplit : Ideal.span {x} = P ^ k * T.prod := by
      simpa [hS_prod, Multiset.prod_add, Multiset.prod_nsmul] using congrArg Multiset.prod
        (Multiset.ext.mpr fun P' ↦ by by_cases h : P' = P <;> simp [T, k, h] : S = k • {P} + T)
    have hT0 : T.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (prime_of_normalized_factor 0
     (Multiset.mem_filter.mp h0).1).ne_zero rfl
    have hcntT : Multiset.count Q (normalizedFactors (Ideal.map f T.prod)) = 0 :=
     Multiset.count_eq_zero_of_notMem fun hmem ↦ by
        obtain ⟨P', hP'T, hP'le⟩ := hPprime.multiset_prod_le.mp (by
         rw [Q.over_def P]; exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp
          (dvd_of_mem_normalizedFactors hmem))); have hP'p := prime_of_normalized_factor P'
         (Multiset.mem_filter.mp hP'T).1; exact (Multiset.mem_filter.mp hP'T).2
         ((Ring.DimensionLEOne.maximalOfPrime hP'p.ne_zero (Ideal.isPrime_of_prime hP'p)).eq_of_le
         hPprime.ne_top hP'le)
    refine ⟨Multiset.count Q (normalizedFactors (Ideal.span {γ})), ?_⟩
    have h1 := congrArg (fun J ↦ Multiset.count Q (normalizedFactors J)) ((show Ideal.map f
     (Ideal.span {x}) = Ideal.span {γ} ^ p from
     (by rw [map_span, Set.image_singleton, hγ, span_singleton_pow])).symm.trans (congrArg
     (Ideal.map f) hsplit)); rw [Ideal.map_mul, Ideal.map_pow, normalizedFactors_pow,
     Multiset.count_nsmul, normalizedFactors_mul (pow_ne_zero k (hmap_ne P hPp.ne_zero)) (hmap_ne
     T.prod hT0), Multiset.count_add, normalizedFactors_pow, Multiset.count_nsmul, hcntT, add_zero,
     ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (p := P) (q := Q) (hmap_ne
     P hPp.ne_zero), Ideal.ramificationIdx_eq_one Q (𝓞 K), mul_one] at h1; exact h1.symm
  refine ⟨∏ P ∈ S.toFinset, P ^ (Multiset.count P S / p), ?_⟩
  have hS_fin : ∏ P ∈ S.toFinset, P ^ Multiset.count P S = S.prod := (by
   have hps (t : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → Multiset (Ideal (𝓞 K))) : (∑ P ∈ t, g
    P).prod = ∏ P ∈ t, (g P).prod := Finset.induction_on t (by simp) fun a s has ih ↦
    (by rw [sum_insert has, Multiset.prod_add, ih, Finset.prod_insert has]); rw [← congrArg
    Multiset.prod (Multiset.toFinset_sum_count_nsmul_eq S), hps]; simp [Multiset.prod_nsmul]); rw [←
   prod_pow, ← hS_fin.trans hS_prod]; exact prod_congr rfl fun P hP ↦
   (by rw [← pow_mul, Nat.div_mul_cancel (hdvd_cnt P (Multiset.mem_toFinset.mp hP))])

private theorem card_quot_pow {G : Type*} [CommGroup G] [Finite G] (p : ℕ) : Nat.card (G ⧸
  (powMonoidHom p : G →* G).range) = Nat.card (powMonoidHom p : G →* G).ker := by
  let f : G →* G := powMonoidHom p; have h1 := (index_mul_card f.range).symm; have h2 :=
   (index_mul_card f.ker).symm; rw [index_eq_card] at h1; rw [index_eq_card, Nat.card_congr
   (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm] at h2; exact
   Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range)) (h1.symm.trans h2)

private theorem card_hom_roots (p : ℕ) [hp : Fact p.Prime]
    {G K : Type*} [CommGroup G] [Finite G] [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Nat.card (G →* rootsOfUnity p K) = Nat.card {g : G // g ^ p = 1} := by
  let powP : G →* G := powMonoidHom p; let Q := G ⧸ powP.range
  have hq_pow (q : Q) : q ^ p = 1 := let ⟨g, hg⟩ := QuotientGroup.mk_surjective q; hg ▸ by
    change QuotientGroup.mk' powP.range g ^ p = 1; rw [← map_pow]; exact (QuotientGroup.eq_one_iff
     (g ^ p)).mpr ⟨g, rfl⟩
  have : HasEnoughRootsOfUnity K (Monoid.exponent Q) := by
    rcases (Nat.dvd_prime hp.out).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hq_pow) with h1 | h1
    · exact h1 ▸ ⟨⟨1, IsPrimitiveRoot.one⟩, rootsOfUnity.isCyclic K 1⟩
    · exact h1 ▸ ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K p⟩
  let e : (Q →* Kˣ) ≃ (G →* rootsOfUnity p K) := ⟨fun φ ↦ ⟨⟨fun g ↦ ⟨φ (QuotientGroup.mk g),
   (_root_.mem_rootsOfUnity p _).mpr (by rw [← map_pow, hq_pow, map_one])⟩, Subtype.ext (by simp)⟩,
   fun _ _ ↦ Subtype.ext (by simp)⟩, fun ψ ↦ QuotientGroup.lift powP.range ((rootsOfUnity p
   K).subtype.comp ψ) (by
   rintro _ ⟨g, rfl⟩; change (ψ (g ^ p) : Kˣ) = 1; rw [map_pow, Subgroup.coe_pow]; exact
    (_root_.mem_rootsOfUnity p _).mp (ψ g).2), fun _ ↦ MonoidHom.ext fun q ↦
   (by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl), fun _ ↦ MonoidHom.ext fun _ ↦
   Subtype.ext rfl⟩; rw [← Nat.card_congr e, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q K,
   card_quot_pow p]; rfl

private structure KummerDatum (p : ℕ) (K M : Type) [Field K] [NumberField K] [IsCMField K]
    [Field M] [NumberField M] [Algebra K M] (τM : M ≃+* M) (χ : Gal(M/K) →* rootsOfUnity p K) where
  γ : Mˣ
  b : 𝓞 K
  x' : 𝓞 K
  I : (Ideal (𝓞 K))⁰
  hσ : ∀ σ : Gal(M/K), σ (γ : M) = algebraMap K M ((χ σ : Kˣ) : K) * (γ : M)
  hτ : τM (γ : M) = (γ : M)⁻¹
  hb : b ≠ 0
  hγp : (algebraMap (𝓞 K) M b * (γ : M)) ^ p = algebraMap (𝓞 K) M x'
  hIp : I.1 ^ p = Ideal.span {x'}
  hrel : relNorm (𝓞 (maximalRealSubfield K)) (mk0 I) = 1

private theorem card_hom_roots_le (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (K M : Type) [Field K]
    [NumberField K] [IsCMField K] [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (hurM : ∀ w : HeightOneSpectrum (𝓞 M), IsUnramifiedAt (𝓞 K) w.asIdeal)
    (τM : M ≃+* M) (hτM_sq : ∀ z : M, τM (τM z) = z)
    (hτM_K : ∀ a : K, τM (algebraMap K M a) = algebraMap K M (complexConj K a))
    (hτM_comm : ∀ (σ : Gal(M/K)) (z : M), τM (σ z) = σ (τM z)) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Nat.card (Gal(M/K) →* rootsOfUnity p K) ≤
      p * Nat.card {c : (relNorm (𝓞 (maximalRealSubfield K)) (S := 𝓞 K)).ker // c.1 ^ p = 1} := by
  classical
  let Kp := maximalRealSubfield K; let τ := complexConj K; let tHom := unitsMulComplexConjInv K
  let N := relNorm (𝓞 Kp) (S := 𝓞 K); let X := Gal(M/K) →* rootsOfUnity p K
  let Np := (powMonoidHom p : N.ker →* _).ker; let ι := algebraMap K M
  let ιO := algebraMap (𝓞 K) K; let ιOM := algebraMap (𝓞 K) M; let iN := Algebra.intNorm (𝓞 Kp) (𝓞
    K)
  let rK (u : rootsOfUnity p K) : K := ((u : Kˣ) : K); let uK (w : (𝓞 K)ˣ) : K := ((w : 𝓞 K) : K)
  let tK (u : torsion K) : K := uK u.1
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hnz (z : 𝓞 K) (hz : z ≠ 0) : algebraMap (𝓞 K) K z ≠ 0 := (map_ne_zero_iff _
    coe_injective).mpr hz
  have hnzM (z : 𝓞 K) (hz : z ≠ 0) : algebraMap (𝓞 K) M z ≠ 0 := (by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K M]; exact (map_ne_zero_iff _ ι.injective).mpr (hnz z
     hz))
  have htHom (u : (𝓞 K)ˣ) : tK (tHom u) = uK u * (τ (uK u))⁻¹ :=
    (by simp [tK, uK, tHom, τ, unitsMulComplexConjInv_apply, coe_eq_algebraMap])
  have hτ_root (u : rootsOfUnity p K) : τ (rK u) = (rK u)⁻¹ := (by
    obtain ⟨φ⟩ := Embeddings.instNonemptyRingHom K ℂ; exact φ.injective (by
     rw [complexEmbedding_complexConj K, map_inv₀]; exact (inv_eq_conj (norm_eq_one_of_pow_eq_one
      (by
      rw [← map_pow]; change φ (((u : Kˣ) : K) ^ p) = 1; rw [← val_pow_eq_pow_val,
       (_root_.mem_rootsOfUnity p _).mp u.2, val_one, map_one]) hp.out.ne_zero)).symm))
  have hX_datum (χ : X) : Nonempty (KummerDatum p K M τM χ) := by
    let k2 := (p + 1) / 2; have hk2 : 2 * k2 = p + 1 := (by omega); let χ' : X := χ ^ k2
    obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units (fun σ :
      Gal(M/K) ↦ Units.map ι.toMonoidHom (χ' σ : Kˣ)) (fun σ₁ σ₂ ↦ Units.ext (by
      change ι (rK (χ' (σ₁ * σ₂))) = σ₁ (ι (rK (χ' σ₂))) * ι (rK (χ' σ₁)); rw [σ₁.commutes, map_mul,
       mul_comm]; simp [ι, rK]))
    have hβ_ap (σ : Gal(M/K)) : σ (β : M) = ι (rK (χ' σ)) * (β : M) := (by
      have h1 : σ (β : M) / (β : M) = ι (rK (χ' σ)) :=
       (by simpa [AlgEquiv.smul_units_def, ι, rK] using congrArg Units.val (hβ σ)); field_simp
       [β.ne_zero] at h1; exact h1.trans (mul_comm _ _))
    let γ : Mˣ := β * (Units.map τM.toMonoidHom β)⁻¹; have hγv : (γ : M) = (β : M) * (τM (β : M))⁻¹
      := (by simp [γ])
    have hγσ (σ : Gal(M/K)) : σ (γ : M) = ι (rK (χ σ)) * (γ : M) := (by
      have hpow_χ' : rK (χ' σ) ^ 2 = rK (χ σ) := (by
       simpa [rK, Subgroup.coe_pow, val_pow_eq_pow_val] using congrArg rK (show χ' σ ^ 2 = χ σ from
        (by
        change (χ σ ^ k2) ^ 2 = χ σ; rw [← pow_mul, mul_comm k2 2, hk2, pow_succ, (Subtype.ext
         ((_root_.mem_rootsOfUnity p _).mp (χ σ).2) : χ σ ^ p = 1), one_mul]))); rw [hγv, map_mul,
       map_inv₀, ← hτM_comm, hβ_ap, map_mul, hτM_K, hτ_root, map_inv₀, ← hpow_χ', map_pow]; dsimp
       only [ι]; field_simp [show algebraMap K M (rK (χ' σ)) ≠ 0 from (by simp [rK]),
       (map_ne_zero_iff τM τM.injective).mpr β.ne_zero])
    have hγτ : τM (γ : M) = (γ : M)⁻¹ :=
      (by rw [hγv, map_mul, map_inv₀, hτM_sq, mul_inv, inv_inv, mul_comm])
    have hx_fix : (γ : M) ^ p ∈ fixedField (⊤ : Subgroup Gal(M/K)) := (by
      rw [mem_fixedField_iff]; intro σ _; rw [map_pow, hγσ σ, mul_pow, ← map_pow]; change ι (((χ σ :
       Kˣ) : K) ^ p) * _ = _; rw [← val_pow_eq_pow_val, (_root_.mem_rootsOfUnity p _).mp (χ σ).2,
       val_one, map_one, one_mul])
    rw [fixedField_top, mem_bot] at hx_fix; obtain ⟨x0, hx0_eq⟩ := hx_fix
    let x : Kˣ := Units.mk0 x0 fun h0 ↦ pow_ne_zero p γ.ne_zero (by rw [← hx0_eq, h0, map_zero])
    obtain ⟨a, b, hb0, hx_div⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (x : K)
    have hb_ne : (b : 𝓞 K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb0; let x' : 𝓞 K := a * (b : 𝓞
      K) ^ (p - 1)
    have hx'K : ιO x' = (x : K) * ιO (b : 𝓞 K) ^ p := (by
      dsimp only [ιO]; rw [← hx_div]; simp only [x', map_mul, map_pow]; field_simp [hnz b hb_ne]; rw
       [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.pos])
    have hx'_ne : x' ≠ 0 := fun h0 ↦ mul_ne_zero x.ne_zero (pow_ne_zero p (hnz b hb_ne))
      (by rw [← hx'K, h0, map_zero])
    have hγ'_pow : (ιOM (b : 𝓞 K) * (γ : M)) ^ p = ιOM x' := by
      conv_rhs => rw [show ιOM x' = ι (ιO x') from IsScalarTower.algebraMap_apply (𝓞 K) K M x']
      rw [mul_pow, ← hx0_eq, hx'K, map_mul, map_pow, mul_comm]; rfl
    let γO : 𝓞 M := ⟨ιOM (b : 𝓞 K) * (γ : M), IsIntegral.of_pow hp.out.pos (hγ'_pow ▸
      (RingOfIntegers.isIntegral_coe x').map (IsScalarTower.toAlgHom ℤ K M))⟩
    obtain ⟨I, hIp⟩ := exists_ideal_pow hurM hx'_ne (coe_injective
      (by change ιOM x' = algebraMap (𝓞 M) M (γO ^ p); rw [map_pow]; exact hγ'_pow.symm))
    let I0 : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ hx'_ne
      (span_singleton_eq_bot.mp (by rw [h0, zero_pow hp.out.ne_zero] at hIp; exact hIp.symm))⟩
    have hrel1 : relNorm (𝓞 Kp) (mk0 I0) = 1 := (by
      rw [relNorm_mk0, mk0_eq_one_iff]; have hτx : τ (x : K) = (x : K)⁻¹ := ι.injective
       (by change ι (τ x0) = ι x0⁻¹; rw [← hτM_K, hx0_eq, map_pow, hγτ, inv_pow, map_inv₀, hx0_eq]);
       have hnorm_eq : iN x' = iN (b : 𝓞 K) ^ p := coe_injective ((algebraMap Kp K).injective (by
       rw [map_pow, Algebra.algebraMap_intNorm (L := K), Algebra.algebraMap_intNorm (L := K),
        map_pow]; change ((Algebra.norm Kp ((x' : 𝓞 K) : K) : Kp) : K) = ((Algebra.norm Kp ((b : 𝓞
        K) : K) : Kp) : K) ^ p; rw [norm_real_eq_conj, norm_real_eq_conj]; simp only
        [coe_eq_algebraMap]; change ιO x' * τ (ιO x') = (ιO (b : 𝓞 K) * τ (ιO (b : 𝓞 K))) ^ p; rw
        [hx'K, map_mul, map_pow, hτx, mul_pow]; field_simp [x.ne_zero])); exact ⟨iN (b : 𝓞 K), (by
       rw [Ideal.coe_relNorm0]; exact ideal_pow_inj hp.out.ne_zero
        (by rw [← map_pow, hIp, relNorm_singleton, hnorm_eq, span_singleton_pow]))⟩)
    exact ⟨⟨γ, b, x', I0, hγσ, hγτ, hb_ne, hγ'_pow, hIp, hrel1⟩⟩
  let dat (χ : X) := (hX_datum χ).some
  let fFun (χ : X) : Np := ⟨⟨mk0 (dat χ).I, (dat χ).hrel⟩, Subtype.ext (by
    change mk0 (dat χ).I ^ p = 1; rw [← map_pow, mk0_eq_one_iff]; exact ⟨(dat χ).x', (dat χ).hIp⟩)⟩
  let powTor : torsion K →* torsion K := powMonoidHom p; let Qtor := torsion K ⧸ powTor.range
  have hQtor_le : Nat.card Qtor ≤ p := by
    rw [card_quot_pow p]; refine (Nat.card_le_card_of_injective (fun u : powTor.ker ↦ (⟨tK u.1,
      (mem_nthRootsFinset hp.out.pos (1 : K)).mpr (by simpa [powTor, tK, uK] using congrArg tK u.2)⟩
      : nthRootsFinset p (1 : K))) fun _ _ h ↦ Subtype.ext (Subtype.ext (Units.ext (coe_injective
      (by simpa [tK, uK] using congrArg Subtype.val h))))).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact (Multiset.toFinset_card_le _).trans
      (Polynomial.card_nthRoots p (1 : K))
  let : Fintype X := Fintype.ofFinite _; let : Fintype Np := Fintype.ofFinite _
  have hfib (y0 : Np) : (univ.filter fun χ : X ↦ fFun χ = y0).card ≤ p := by
    let F := {χ : X // fFun χ = y0}; rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    by_cases hne : Nonempty F
    swap; · have : IsEmpty F := not_nonempty_iff.mp hne; simp
    obtain ⟨χ₀⟩ := hne; let d₀ := dat χ₀.1
    have hfib_pair (χ : F) : ∃ (u : (𝓞 K)ˣ) (y : Kˣ), ((d₀.γ⁻¹ * (dat χ.1).γ : Mˣ) : M) ^ p = ι (uK
      u * (y : K) ^ p) := by
      let d := dat χ.1
      obtain ⟨r, s, hr0, hs0, hrs⟩ := mk0_eq_mk0_iff.mp (congrArg (fun z : Np ↦ z.1.1) (χ.2.trans
        χ₀.2.symm))
      obtain ⟨u, hu⟩ := span_singleton_eq_span_singleton.mp (show Ideal.span {s ^ p * d₀.x'} =
        Ideal.span {r ^ p * d.x'} from (by
        rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton,
         ← span_singleton_pow, ← span_singleton_pow, ← d₀.hIp, ← d.hIp, ← mul_pow, ← mul_pow, hrs]))
      refine ⟨u, Units.mk0 (ιO (s * d₀.b) / ιO (r * d.b)) (div_ne_zero (hnz _ (mul_ne_zero hs0
        d₀.hb)) (hnz _ (mul_ne_zero hr0 d.hb))), ?_⟩
      have huM := congrArg (algebraMap (𝓞 K) M) hu; simp only [map_mul, map_pow, ← d₀.hγp, ← d.hγp,
        mul_pow] at huM
      simp only [val_mul, val_inv_eq_inv_val, val_mk0, mul_pow, inv_pow, div_pow, map_mul, map_div₀,
        map_pow, uK, coe_eq_algebraMap, ι, ιO, ← IsScalarTower.algebraMap_apply (𝓞 K) K M]
      field_simp [d₀.γ.ne_zero, hnzM r hr0, hnzM d.b d.hb, hnzM s hs0, hnzM d₀.b d₀.hb];
        linear_combination -huM
    choose uF yF huyF using hfib_pair
    refine (Nat.card_le_card_of_injective (fun χ : F ↦ (QuotientGroup.mk (tHom (uF χ)) : Qtor))
      fun χ₁ χ₂ h12 ↦ ?_).trans hQtor_le
    let d₁ := dat χ₁.1; let d₂ := dat χ₂.1; obtain ⟨w, hw⟩ := QuotientGroup.eq.mp h12
    let γ : Mˣ := d₁.γ⁻¹ * d₂.γ; let y : Kˣ := (yF χ₁)⁻¹ * yF χ₂; let u := (uF χ₁)⁻¹ * uF χ₂
    have hwK : uK u * (τ (uK u))⁻¹ = tK w ^ p := (by
      rw [← htHom u, show tHom u = (tHom (uF χ₁))⁻¹ * tHom (uF χ₂) from (by simp [u])]; simpa
       [powTor, tK, uK] using (congrArg tK hw).symm)
    have hγ_pow : (γ : M) ^ p = ι (uK u * (y : K) ^ p) := (by
      have hinv : ιO ((uF χ₁)⁻¹ : (𝓞 K)ˣ) = (ιO (uF χ₁ : (𝓞 K)ˣ))⁻¹ := eq_inv_of_mul_eq_one_right
       (by rw [← map_mul, ← val_mul, mul_inv_cancel, val_one, map_one]); rw [show γ = (d₀.γ⁻¹ *
       d₁.γ)⁻¹ * (d₀.γ⁻¹ * d₂.γ) from (by dsimp only [γ]; group), val_mul, val_inv_eq_inv_val,
       mul_pow, inv_pow, huyF χ₁, huyF χ₂, ← map_inv₀, ← map_mul]; congr 1; simp only [u, y, uK,
       val_mul, val_inv_eq_inv_val, map_mul, mul_pow, inv_pow, mul_inv, coe_eq_algebraMap,
       show algebraMap (𝓞 K) K _ = _ from hinv]; ring)
    have hγτ : τM (γ : M) = (γ : M)⁻¹ := (by
      simp only [γ, val_mul, val_inv_eq_inv_val, map_mul, map_inv₀, d₁.hτ, d₂.hτ, inv_inv, mul_inv])
    let cK : K := tK w * (y : K) * (τ (y : K))⁻¹
    have hc_pow : ((γ : M) ^ 2) ^ p = ι cK ^ p := (by
      rw [show ((γ : M) ^ 2) ^ p = (γ : M) ^ p * (τM ((γ : M) ^ p))⁻¹ from
       (by rw [map_pow, hγτ, inv_pow, inv_inv, ← pow_mul, two_mul, pow_add]), hγ_pow, hτM_K,
       ← map_inv₀, ← map_mul, ← map_pow]; congr 1; rw [map_mul, map_pow, mul_inv, ← inv_pow]; simp
       only [cK, mul_pow]; linear_combination ((y : K) ^ p * (τ (y : K))⁻¹ ^ p) * hwK)
    have hc0 : cK ≠ 0 := mul_ne_zero (mul_ne_zero (by simp [tK, uK]) y.ne_zero) (inv_ne_zero
      ((map_ne_zero_iff τ τ.injective).mpr y.ne_zero))
    obtain ⟨k, _, hk⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one (by
      rw [mul_pow, inv_pow, hc_pow, mul_inv_cancel₀ (pow_ne_zero p ((map_ne_zero_iff _
       ι.injective).mpr hc0))] : ((γ : M) ^ 2 * (ι cK)⁻¹) ^ p = 1)
    have hγ2_in_K : (γ : M) ^ 2 = ι (ζ ^ k * cK) :=
      (by rw [map_mul, map_pow, hk]; field_simp [(map_ne_zero_iff _ ι.injective).mpr hc0])
    exact Subtype.ext (inv_mul_eq_one.mp (MonoidHom.ext fun σ ↦ Subtype.ext (Units.ext (by
      let r : K := rK ((χ₁.1⁻¹ * χ₂.1 : X) σ); have hγσ : σ (γ : M) = ι r * (γ : M) := (by
       rw [show r = (rK (χ₁.1 σ))⁻¹ * rK (χ₂.1 σ) from
        (by change (((χ₁.1 σ)⁻¹ * χ₂.1 σ : rootsOfUnity p K) : Kˣ).1 = _; simp [rK]), map_mul,
        map_inv₀]; simp only [γ, val_mul, val_inv_eq_inv_val, map_mul, map_inv₀, d₁.hσ σ, d₂.hσ σ];
        dsimp only [ι, rK]; field_simp [d₁.γ.ne_zero, show algebraMap K M ((χ₁.1 σ : Kˣ) : K) ≠ 0
        from (by simp)]); have hσ2 : r ^ 2 = 1 := ι.injective (by
       rw [map_pow, map_one]; have hfix2 : σ ((γ : M) ^ 2) = (γ : M) ^ 2 :=
        (by rw [hγ2_in_K, σ.commutes]); rw [map_pow, hγσ, mul_pow] at hfix2; exact mul_right_cancel₀
        (pow_ne_zero 2 γ.ne_zero) (hfix2.trans (one_mul _).symm)); have hσp : r ^ p = 1 := (by
       dsimp only [r, rK]; rw [← val_pow_eq_pow_val, (_root_.mem_rootsOfUnity p _).mp ((χ₁.1⁻¹ *
        χ₂.1) σ).2, val_one]); rwa [show p = 2 * (p / 2) + 1 from (by omega), pow_succ, pow_mul,
       hσ2, one_pow, one_mul] at hσp))))
  rw [← card_subPowKer N.ker p, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← card_univ,
    ← card_univ, card_eq_sum_card_fiberwise (f := fFun) (t := univ) fun _ _ ↦ mem_univ _]
  exact (sum_le_sum fun y _ ↦ hfib y).trans (by rw [sum_const, smul_eq_mul, mul_comm])

private theorem cm_lift_aut {Kp K H M : Type} [Field Kp] [NumberField Kp]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra Kp K] [IsQuadraticExtension Kp K]
    [Field H] [NumberField H] [IsTotallyReal H] [Algebra Kp H] [IsGalois Kp H] [Field M]
    [NumberField M] [Algebra K M] [IsAbelianGalois K M] [Algebra Kp M] [IsScalarTower Kp K M]
    (jHAlg : H →ₐ[Kp] M) (hdvdM : finrank K M ∣ finrank Kp H) (τ : Gal(K/Kp))
    (hτ_conj : ∀ (φ : K →+* ℂ) (x : K), φ (τ x) = conj (φ x)) :
    Function.Bijective (jHAlg.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom Kp) : Gal(M/K) →*
      Gal(H/Kp)) ∧
    ∃ τM : M ≃+* M, (∀ z : M, τM (τM z) = z) ∧ (∀ a : K, τM (algebraMap K M a) = algebraMap K M (τ
      a)) ∧ (∀ (σ : Gal(M/K)) (z : M), τM (σ z) = σ (τM z)) := by
  let : Algebra H M := jHAlg.toRingHom.toAlgebra; let jR := jHAlg.restrictNormalHom
  let toM := IsScalarTower.toAlgHom Kp K M
  have : IsScalarTower Kp H M := IsScalarTower.of_algebraMap_eq fun x ↦ (jHAlg.commutes x).symm
  have : FiniteDimensional H M := Module.Finite.of_restrictScalars_finite Kp H M
  let resH : Gal(M/K) →* Gal(H/Kp) := jR.comp (AlgEquiv.restrictScalarsHom Kp)
  have hresH_surj := surj_res_cm (K := K) jHAlg
  let : Fintype Gal(M/K) := Fintype.ofFinite _; let : Fintype Gal(H/Kp) := Fintype.ofFinite _
  have hresH_bij : Function.Bijective resH := (Fintype.bijective_iff_surjective_and_card resH).mpr
    ⟨hresH_surj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact le_antisymm
      (by rw [card_aut_eq_finrank, card_aut_eq_finrank]; exact Nat.le_of_dvd finrank_pos hdvdM)
      (Nat.card_le_card_of_surjective resH hresH_surj)⟩
  have hfin_HM : finrank H M = 2 := Nat.eq_of_mul_eq_mul_left finrank_pos ((finrank_mul_finrank Kp H
    M).trans ((finrank_mul_finrank Kp K M).symm.trans (by
    rw [IsQuadraticExtension.finrank_eq_two Kp K, ← card_aut_eq_finrank, ← card_aut_eq_finrank,
     Nat.card_congr (Equiv.ofBijective resH hresH_bij), mul_comm])))
  have : IsQuadraticExtension H M := ⟨hfin_HM⟩; let : Fintype Gal(M/H) := Fintype.ofFinite _
  obtain ⟨τM, hτM_ne⟩ : ∃ g : Gal(M/H), g ≠ 1 := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, card_aut_eq_finrank, hfin_HM]; norm_num) 1
  have hτM_sq (z : M) : τM (τM z) = z := (by
    have hp1 := pow_card_eq_one' (x := τM); rw [card_aut_eq_finrank, hfin_HM, sq] at hp1; simpa
     using AlgEquiv.ext_iff.mp hp1 z)
  have hτ_sq (a : K) : τ (τ a) = a := let ⟨φ⟩ := Embeddings.instNonemptyRingHom K ℂ
    φ.injective (by rw [hτ_conj, hτ_conj, starRingEnd_self_apply])
  have hτM_K (a : K) : τM (algebraMap K M a) = algebraMap K M (τ a) := by
    let resK : Gal(M/Kp) →* Gal(K/Kp) := toM.restrictNormalHom
    have hK_ne : resK (τM.restrictScalars Kp) ≠ 1 := fun h1 ↦ by
      let σ : Gal(M/K) := ⟨τM.toEquiv, τM.map_mul', τM.map_add', fun x ↦ by
        have hc := toM.restrictNormalHom_commutes (τM.restrictScalars Kp) x; rw [h1] at hc; exact
          hc.symm⟩
      have hres_σ : resH σ = 1 := AlgEquiv.ext fun y ↦ jHAlg.injective (by
        change jHAlg (jR (σ.restrictScalars Kp) y) = jHAlg y; rw [jHAlg.restrictNormalHom_commutes];
         exact τM.commutes y)
      exact hτM_ne (AlgEquiv.ext fun z ↦ AlgEquiv.ext_iff.mp (hresH_bij.1 (hres_σ.trans (map_one
        resH).symm)) z)
    have hτ_ne : τ ≠ 1 := fun h1 ↦ let ⟨φ⟩ := Embeddings.instNonemptyRingHom K ℂ
      (ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal φ))
        (RingHom.ext fun z ↦ (by have := hτ_conj φ z; rw [h1] at this; exact this.symm))
    have hK_eq : resK (τM.restrictScalars Kp) = τ := by_contra fun hne ↦ by
      have h3 : 3 ≤ Nat.card Gal(K/Kp) := (by
        simpa using Nat.card_le_card_of_injective (![1, τ, resK (τM.restrictScalars Kp)] : Fin 3 →
         Gal(K/Kp)) fun i j hij ↦ (by fin_cases i <;> fin_cases j <;> simp_all))
      rw [card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two Kp K] at h3; omega
    have hc := toM.restrictNormalHom_commutes (τM.restrictScalars Kp) a; rw [hK_eq] at hc; exact
      hc.symm
  refine ⟨hresH_bij, τM.toRingEquiv, hτM_sq, hτM_K, fun σ z ↦ ?_⟩
  let σ' : Gal(M/K) :=
    { (τM.toRingEquiv.trans σ.toRingEquiv).trans τM.toRingEquiv with
      commutes' := fun a ↦ (by
        change τM (σ (τM (algebraMap K M a))) = algebraMap K M a; rw [hτM_K a, σ.commutes, hτM_K,
         hτ_sq] )}
  have hres_eq : resH σ' = resH σ := AlgEquiv.ext fun y ↦ jHAlg.injective (by
    change jHAlg (jR (σ'.restrictScalars Kp) y) = jHAlg (jR (σ.restrictScalars Kp) y); rw
     [jHAlg.restrictNormalHom_commutes, jHAlg.restrictNormalHom_commutes]; have hsy :=
     (jHAlg.restrictNormalHom_commutes (σ.restrictScalars Kp) y).symm; change τM (σ (τM (algebraMap
     H M y))) = σ (jHAlg y); rw [τM.commutes y]; exact (congrArg τM hsy).trans ((τM.commutes
     _).trans hsy.symm))
  have h1 := AlgEquiv.ext_iff.mp (hresH_bij.1 hres_eq) (τM z)
  change τM (σ (τM (τM z))) = σ (τM z) at h1; rwa [hτM_sq] at h1

/-- **Odd-prime CM $p$-torsion reflection bound**: for odd prime $p$ and CM field $K$ containing a
primitive $p$-th root of unity, $v_p(|\mathrm{Cl}(\mathcal{O}_K)[p]|) \le 2 v_p(h^-(K)) + 1$. -/
theorem padicValNat_card_p_torsion_le_of_isCMField_of_zeta (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type) [Field K] [NumberField K] [IsCMField K] (ζ : K) (hζ : IsPrimitiveRoot ζ p) :
    padicValNat p (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1}) ≤ 2 * padicValNat p
      (relativeClassNumber K) + 1 := by
  refine pval_torsion_le K p ?_; let Kp : Type := maximalRealSubfield K; let H := hilbertClassField
    Kp
  have : IsUnramifiedAtInfinitePlaces Kp H := isUnramifiedAtInfinitePlaces_hilbertClassField Kp
  have : IsTotallyReal H := IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := Kp) (K := H)
  obtain ⟨M, _, _, _, _, _, jH, hjH, hdvdM, hurM⟩ := exists_unramified_abelian_compositum (E1 := Kp)
    (E2 := K) (L1 := H) (isUnramifiedAt_hilbertClassField Kp)
  let jHAlg : H →ₐ[Kp] M := { jH with commutes' := hjH }
  obtain ⟨hresH_bij, τM, hτM_sq, hτM_K, hτM_comm⟩ := cm_lift_aut (Kp := Kp) (K := K) jHAlg hdvdM
    (complexConj K) (complexEmbedding_complexConj K)
  let eGal : Gal(M/K) ≃* ClassGroup (𝓞 Kp) := (MulEquiv.ofBijective (jHAlg.restrictNormalHom.comp
    (AlgEquiv.restrictScalarsHom Kp)) hresH_bij).trans (hilbertClassArtinEquiv Kp).symm
  rw [← card_hom_roots p hζ, ← Nat.card_congr (⟨fun φ ↦ φ.comp eGal.symm.toMonoidHom, fun ψ ↦ ψ.comp
    eGal.toMonoidHom, fun _ ↦ MonoidHom.ext fun _ ↦ (by simp), fun _ ↦ MonoidHom.ext fun _ ↦
    (by simp)⟩ : (Gal(M/K) →* rootsOfUnity p K) ≃ (ClassGroup (𝓞 Kp) →* rootsOfUnity p K))]
  exact card_hom_roots_le p hp2 K M hurM τM hτM_sq hτM_K hτM_comm hζ
end CMTorsionReflection

/-! ### 2. Kummer's Analytic Relative Class Number Formula -/
section KummerAnalyticClassNumber
private theorem norm_L1_odd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive)
  (hodd : χ.Odd) : ‖χ.LFunction 1‖ = (Real.pi / Real.sqrt N) * ‖χ.generalizedBernoulli 1‖ := by
  have hχi1 : χ⁻¹ ≠ 1 := fun h1 ↦ DirichletCharacter.Odd.not_even 1 (h1 ▸ (show χ⁻¹.Odd from
   (by rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]))) even_one;
   have hL := χ.two_mul_LFunction_one_eq_sum_mul_cot hodd; have hsum :=
   hprim.inv.sum_inv_mul_pi_mul_cot (dvd_refl N) hχi1; simp only [inv_inv, natCast_zmod_val]
   at hsum; simp_rw [div_mul_eq_mul_div] at hL; rw [← sum_div, hsum] at hL; have hL' : χ.LFunction 1
   = (Real.pi : ℂ) * Complex.I / (N : ℂ) * gaussSum χ ZMod.stdAddChar * χ⁻¹.generalizedBernoulli 1
   := (by
   field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℂ) ≠ 0), (two_ne_zero : (2 : ℂ) ≠ 0)]
    at hL ⊢; linear_combination hL); have hconj : (χ.ringHomComp (starRingEnd ℂ) :
   DirichletCharacter ℂ N) = χ⁻¹ := MulChar.ext fun u ↦ (MulChar.ringHomComp_apply ..).trans
   ((inv_eq_conj (norm_eq_one_of_pow_eq_one (show χ u ^ Fintype.card (ZMod N)ˣ = 1 from
   (by rw [← map_pow, ← val_pow_eq_pow_val, pow_card_eq_one, val_one, map_one]))
   Fintype.card_ne_zero)).symm.trans (MulChar.inv_apply_eq_inv' χ u).symm); have hB_norm :
   ‖χ⁻¹.generalizedBernoulli 1‖ = ‖χ.generalizedBernoulli 1‖ := (by
   have hmap := DirichletCharacter.map_generalizedBernoulli χ (⟨starRingEnd ℂ, fun _ ↦ (by simp)⟩ :
    ℂ →ₐ[ℚ] ℂ) 1; change starRingEnd ℂ (χ.generalizedBernoulli 1) =
    DirichletCharacter.generalizedBernoulli (χ.ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ N)
    1 at hmap; rw [hconj] at hmap; rw [← hmap, RCLike.norm_conj]); rw [hL', norm_mul, norm_mul,
   norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one,
   Complex.norm_natCast, hprim.norm_gaussSum (ZMod.isPrimitive_stdAddChar N), hB_norm]; congr 1;
   field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne', (Nat.cast_ne_zero.mpr
   (NeZero.ne N) : (N : ℝ) ≠ 0)]; rw [Real.sq_sqrt (Nat.cast_nonneg N)]

private theorem normCoeff_ratDir {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hprim :
  χ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) : normCoeff ℚ ((PrimitiveRayClassCharacter.of
  ((ratDirichletEquiv q (NeZero.ne q)).symm χ)).character.toUnitaryIdealWeight
        |>.toIdealArithmeticFunction) n = χ n := by
  let rm := ratModulus q (NeZero.ne q); let η := (ratDirichletEquiv q (NeZero.ne q)).symm χ; let ψ
   := PrimitiveRayClassCharacter.of η; let toD :=
   Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd; have hsupp_eq : ψ.conductor.support =
   rm.support := (by
   ext v; simp only [ψ, η, rm, Modulus.mem_support_iff, PrimitiveRayClassCharacter.conductor_of,
    RayClassCharacter.conductor_finitePart_eq_span, apply_symm_apply,
    (DirichletCharacter.isPrimitive_def χ).mp hprim, ratModulus_finitePart])
  have hw_eq : ψ.character.toUnitaryIdealWeight = η.toUnitaryIdealWeight := by
    have h1 := RayClassCharacter.toUnitaryIdealWeight_induced
     (PrimitiveRayClassCharacter.conductor_of_dvd η) ψ.character; rw
     [PrimitiveRayClassCharacter.induced_character_of η] at h1; refine (Subtype.ext ?_).symm; rw
     [h1, UnitaryIdealWeight.val_restrictAway]
    refine MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_; rw
     [MultiplicativeIdealWeight.restrictAway_apply, Ideal.isPrimeTo_asIdeal_iff]
    by_cases hv : v ∈ rm.support
    · simp [hv, rm, RayClassCharacter.val_toUnitaryIdealWeight,
       RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo ψ.character
       (by rw [Ideal.isPrimeTo_asIdeal_iff]; exact not_not.mpr (hsupp_eq.symm ▸ hv))]
    · simp [hv, rm]
  let I : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ hn
   (Nat.cast_eq_zero.mp (span_singleton_eq_bot.mp h0))⟩; have hI_norm : Ideal.absNorm (I : Ideal (𝓞
   ℚ)) = n := (by
   rw [← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv, show (I : Ideal (𝓞 ℚ)).map
    Rat.ringOfIntegersEquiv = Ideal.span {(n : ℤ)} from (by simp [I, map_span]),
    absNorm_span_singleton]; simp); rw [hw_eq, normCoeff_eq_sum_normFiber, ← hI_norm,
   normFiber_rat_absNorm, sum_singleton, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
   RayClassCharacter.val_toUnitaryIdealWeight]
  have hcop_iff : Ideal.IsPrimeTo (I : Ideal (𝓞 ℚ)) rm.support ↔ IsUnit (n : ZMod q) := by
    rw [isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one, Ideal.isPrimeTo_iff]; refine ⟨fun ⟨_, hp'⟩ ↦
     by_contra fun hg ↦ ?_, fun hgcd ↦ ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2, fun v hv hd ↦
     (Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ Rat.HeightOneSpectrum.prime_natGenerator
     v).not_dvd_one (hgcd ▸ Nat.dvd_gcd ((toD v).mp (dvd_span_singleton.mp hd)) ((toD v).mp
     (mem_ratModulus_support_iff.mp hv)))⟩⟩
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hg; obtain ⟨v, hv⟩ :=
     Rat.HeightOneSpectrum.exists_absNorm_eq hr_pr; exact hp' v (mem_coe.mpr
     (by rw [mem_ratModulus_support_iff, toD, hv]; exact hr_dvd.trans (Nat.gcd_dvd_right n q))) (by
     rw [show (I : Ideal (𝓞 ℚ)) = Ideal.span {(n : 𝓞 ℚ)} from rfl, dvd_span_singleton, toD, hv];
      exact hr_dvd.trans (Nat.gcd_dvd_left n q))
  by_cases hu : IsUnit (n : ZMod q)
  · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ (hcop_iff.mpr hu)]; simp
     [η, rm, hI_norm]
  · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ (mt hcop_iff.mp hu),
     hI_norm, MulChar.map_nonunit _ hu]

private theorem artinHecke_cyc {N : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {N} ℚ K] [IsAbelianGalois ℚ K] (χ : Gal(K/ℚ) →* ℂˣ) : artinHeckeCharacter ℚ
  K χ = HeckeCharacter.ofRayClassCharacter (ratModulus N (NeZero.ne N)) (χ.comp (ratModulusEquivGal
  N K).toMonoidHom) := by
  ext c; rw [artinHeckeCharacter_apply, HeckeCharacter.ofRayClassCharacter_apply]; exact congrArg
   (fun g ↦ (χ g : ℂ)) (ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient N K c)

private theorem contL_ratDir_one {N : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] [IsAbelianGalois ℚ K] (χ : Gal(K/ℚ) →* ℂˣ) (hχ1 : χ ≠ 1) :
    let ψ : DirichletCharacter ℂ N := ratDirichletEquiv N (NeZero.ne N) (χ.comp (ratModulusEquivGal
      N K).toMonoidHom)
    have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
    continuedLFunctionOfWeight (primitiveArtinCharacter ℚ K χ).character.toUnitaryIdealWeight 1 =
      ψ.primitiveCharacter.LFunction 1 := by
  let rD := ratDirichletEquiv N (NeZero.ne N); let qG := ratModulusEquivGal N K; intro ψ _; let η :=
   χ.comp qG.toMonoidHom; let η₀ := (ratDirichletEquiv ψ.conductor ψ.conductor_ne_zero).symm
   ψ.primitiveCharacter; have hη_ind : η₀.induced (ratModulus_dvd_ratModulus_iff.mpr
   ψ.conductor_dvd_level) = η := rD.injective
   (by rw [ratDirichletEquiv_induced, apply_symm_apply]; exact changeLevel_primitiveCharacter ψ);
   have hprim_eq : primitiveArtinCharacter ℚ K χ = PrimitiveRayClassCharacter.of η₀ :=
   PrimitiveRayClassCharacter.eq_of_ofRayClassCharacter_eq (by
   dsimp only [η] at hη_ind; rw [ofRayClassCharacter_character_primitiveArtinCharacter,
    artinHecke_cyc (N := N), ← hη_ind, ← HeckeCharacter.ofRayClassCharacter_induced
    (PrimitiveRayClassCharacter.conductor_of_dvd η₀),
    PrimitiveRayClassCharacter.induced_character_of η₀, HeckeCharacter.ofRayClassCharacter_induced])
  have hψp1 : ψ.primitiveCharacter ≠ 1 := fun h1 ↦ hχ1 (MonoidHom.ext fun σ ↦ by
    have hη1 : η = 1 := rD.injective
     (by rw [map_one]; change ψ = 1; rw [← changeLevel_primitiveCharacter ψ, h1, map_one]); have hσ
     := DFunLike.congr_fun hη1 (qG.symm σ); dsimp only [η, comp_apply] at hσ; rwa
     [MulEquiv.coe_toMonoidHom, apply_symm_apply] at hσ)
  exact (eqOn_continuedLFunctionOfWeight_of_differentiableOn
    (hasCancellation_primitiveArtinCharacter hχ1) (DirichletCharacter.differentiable_LFunction
    hψp1).differentiableOn (fun s hs ↦ by
      rw [DirichletCharacter.LFunction_eq_LSeries _ hs, hprim_eq]; exact (LSeries_congr (fun hn ↦
       normCoeff_ratDir (primitiveCharacter_isPrimitive ψ) hn) s).symm) (by simp)).symm

private theorem absNorm_discr_rat (K : Type*) [Field K] [NumberField K] : Ideal.absNorm
  (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) = (discr K).natAbs := by
  have ht := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 ℚ) (C := 𝓞 K); rw
   [TauCeti.NumberField.relDiscr_int_ringOfIntegers K,
   TauCeti.NumberField.relDiscr_int_ringOfIntegers ℚ, Rat.numberField_discr, span_singleton_one,
   ← Ideal.one_eq_top, one_pow, one_mul, Ideal.relNorm_int] at ht; have hnorm := congrArg
   Ideal.absNorm ht; rw [absNorm_span_singleton, absNorm_span_singleton] at hnorm; simpa
   using hnorm.symm

private abbrev pBern {R : Type*} [Field R] [CharZero R] {N : ℕ} [NeZero N] (χ : DirichletCharacter R
  N) : R :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.generalizedBernoulli 1

private abbrev pL1 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.LFunction 1

/-- **Kummer's Analytic Relative Class Number Formula** (Washington, Thm. 4.17) for CM
$K = \mathbb{Q}(\zeta_N)$: $h^-(K) = Q_K w_K \prod_{\chi\ \text{odd}} |-B_{1,\chi}/2|$. -/
theorem relativeClassNumber_eq_of_isCyclotomicExtension (N : ℕ) [NeZero N] (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {N} ℚ K] [IsCMField K] :
    (relativeClassNumber K : ℝ) = (indexRealUnits K : ℝ) * (torsionOrder K : ℝ) * ∏ᶠ χ : {χ :
      DirichletCharacter ℂ N // χ.Odd}, (have : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩;
      ‖-(1 / 2 : ℂ) * χ.1.primitiveCharacter.generalizedBernoulli 1‖) := by
  classical
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {N} ℚ K; let Kp : Type :=
   maximalRealSubfield K; let qG := ratModulusEquivGal N K; let rD := ratDirichletEquiv N (NeZero.ne
   N); let τ0 : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod N K).symm (-1); let Fp :
   IntermediateField ℚ K := fixedField (Subgroup.zpowers τ0); have hFp_eq : Fp.toSubfield =
   maximalRealSubfield K :=
   TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one N K;
   have hEq := SetLike.ext_iff.mp hFp_eq; let eFp : Fp ≃ₐ[ℚ] Kp := ⟨⟨fun x ↦ ⟨x.1, (hEq x.1).mp
   x.2⟩, fun x ↦ ⟨x.1, (hEq x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
   fun _ ↦ rfl⟩; have : (Subgroup.zpowers τ0).Normal := ⟨fun _ h g ↦
   (by rwa [IsMulCommutative.is_comm.comm g, mul_inv_cancel_right])⟩; have : IsGalois ℚ Fp :=
   IsGalois.of_fixedField_normal_subgroup (Subgroup.zpowers τ0); have : IsGalois ℚ Kp :=
   eFp.transfer_galois.mp inferInstance
  let ιKp : Kp →ₐ[ℚ] K := { (maximalRealSubfield K).subtype with commutes' := fun _ ↦ rfl }
  let res : Gal(K/ℚ) →* Gal(Kp/ℚ) := ιKp.restrictNormalHom
  have hres_surj : Function.Surjective res := fun σ ↦ by
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := Fp) (E := K) (eFp.trans
     (σ.trans eFp.symm)); exact ⟨g, AlgEquiv.ext fun x ↦ Subtype.ext
     ((ιKp.restrictNormalHom_commutes g x).trans ((AlgEquiv.restrictNormal_commutes g Fp (eFp.symm
     x)).symm.trans (congrArg (fun a : Fp ↦ (a : K)) (AlgEquiv.ext_iff.mp hg (eFp.symm x)))))⟩
  have : IsMulCommutative Gal(Kp/ℚ) := ⟨⟨fun a b ↦ by
    obtain ⟨ga, rfl⟩ := hres_surj a; obtain ⟨gb, rfl⟩ := hres_surj b; rw [← map_mul, ← map_mul,
     IsMulCommutative.is_comm.comm ga gb]⟩⟩
  have : IsAbelianGalois ℚ Kp := {}; let GK := Gal(K/ℚ) →* ℂˣ; let GKp := Gal(Kp/ℚ) →* ℂˣ; let eChar
   : GK ≃* DirichletCharacter ℂ N := (⟨⟨fun χ ↦ χ.comp qG.toMonoidHom, fun η ↦ η.comp
   qG.symm.toMonoidHom, fun χ ↦ MonoidHom.ext fun g ↦ congrArg χ (qG.apply_symm_apply g), fun η ↦
   MonoidHom.ext fun r ↦ congrArg η (qG.symm_apply_apply r)⟩, fun _ _ ↦ rfl⟩ : GK ≃*
   RayClassCharacter (ratModulus N (NeZero.ne N))).trans rD; have hres_ker : res.ker =
   Subgroup.zpowers τ0 := (by
   have hff := fixingSubgroup_fixedField (F := ℚ) (E := K) (Subgroup.zpowers τ0); ext g; rw
    [mem_ker, AlgEquiv.ext_iff]; exact ⟨fun hg ↦ hff ▸ fun ⟨x, hx⟩ ↦ (ιKp.restrictNormalHom_commutes
    g ⟨x, (hEq x).mp hx⟩).symm.trans (congrArg Subtype.val (hg ⟨x, (hEq x).mp hx⟩)), fun hg x ↦
    Subtype.ext ((ιKp.restrictNormalHom_commutes g x).trans ((hff.symm ▸ hg : g ∈ Fp.fixingSubgroup)
    ⟨x.1, (hEq x.1).mpr x.2⟩))⟩); let pull : GKp →* GK := ⟨⟨fun ψ ↦ ψ.comp res, rfl⟩, fun _ _ ↦ rfl⟩
  have hpull_inj : Function.Injective pull := fun _ _ hab ↦ MonoidHom.ext fun σ ↦ by
    obtain ⟨g, rfl⟩ := hres_surj σ; exact DFunLike.congr_fun hab g
  have hmem_range_iff (χ : GK) : χ ∈ pull.range ↔ (eChar χ).Even := by
    have hev : (eChar χ).Even ↔ χ τ0 = 1 := (by
     change (rD (χ.comp qG.toMonoidHom)) (((-1 : (ZMod N)ˣ) : ZMod N)) = 1 ↔ χ τ0 = 1; rw
      [ratDirichletEquiv_apply_coe]; change (χ (qG ((ratModulusEquivZMod N (NeZero.ne N)).symm
      (-1))) : ℂ) = 1 ↔ χ τ0 = 1; rw [ratModulusEquivGal_apply, apply_symm_apply, Units.val_eq_one])
    rw [hev]; refine ⟨fun ⟨ψ, hψ⟩ ↦ by
        have hτ0 : res τ0 = 1 := mem_ker.mp (hres_ker.symm ▸ mem_zpowers τ0); rw [← hψ]; change ψ
         (res τ0) = 1; rw [hτ0, map_one], fun hτ1 ↦ ?_⟩
    let eQ := QuotientGroup.quotientKerEquivOfSurjective res hres_surj; have hle : res.ker ≤ χ.ker
     := hres_ker.symm ▸ zpowers_le.mpr hτ1
    exact ⟨(QuotientGroup.lift res.ker χ hle).comp eQ.symm.toMonoidHom, MonoidHom.ext fun g ↦ by
      change QuotientGroup.lift res.ker χ hle (eQ.symm (eQ (QuotientGroup.mk g))) = χ g; rw
       [symm_apply_apply]; rfl⟩
  let Sodd : Finset GK := univ.filter fun χ ↦ (eChar χ).Odd; let Seven : Finset GK := univ.image
   pull; have hSeven_mem (χ : GK) : χ ∈ Seven ↔ (eChar χ).Even :=
   (by simpa [Seven, MonoidHom.mem_range] using hmem_range_iff χ); have heven_disj : Disjoint Seven
   Sodd := disjoint_left.mpr fun _ he ho ↦ DirichletCharacter.Odd.not_even _ (mem_filter.mp ho).2
   ((hSeven_mem _).mp he); have heven_union : Seven ∪ Sodd = univ := (by
   ext χ; simp only [Sodd, mem_union, hSeven_mem, mem_filter, mem_univ, true_and, iff_true]; exact
    even_or_odd (eChar χ)); have h1_not_odd : (1 : GK) ∉ Sodd := disjoint_left.mp heven_disj
   ((hSeven_mem 1).mpr (by simp [map_one, even_one])); let lVal (E : Type) [Field E] [NumberField E]
   [IsAbelianGalois ℚ E] (χ : Gal(E/ℚ) →* ℂˣ) : ℂ := continuedLFunctionOfWeight
   (primitiveArtinCharacter ℚ E χ).character.toUnitaryIdealWeight 1; have hres_ratio :
   ((dedekindZeta_residue K / dedekindZeta_residue Kp : ℝ) : ℂ) = ∏ χ ∈ Sodd, pL1 (eChar χ) := (by
   have hKp_prod : ∏ ψ ∈ univ.erase (1 : GKp), lVal Kp ψ = ∏ χ ∈ Seven.erase 1, lVal K χ := (by
    have himg : (univ.erase (1 : GKp)).image pull = Seven.erase 1 := (by
     ext χ; simp only [mem_image, mem_erase, mem_univ, and_true, true_and, Seven]; exact ⟨fun ⟨ψ,
      hψ1, h⟩ ↦ ⟨fun h1 ↦ hψ1 (hpull_inj (h.trans (h1.trans (map_one pull).symm))), ⟨ψ, h⟩⟩,
      fun ⟨hχ1, ψ, h⟩ ↦ ⟨ψ, fun h1 ↦ hχ1 (by rw [← h, h1, map_one]), h⟩⟩); rw [← himg, prod_image
     fun _ _ _ _ h ↦ hpull_inj h]; exact prod_congr rfl fun ψ _ ↦ (congrArg (fun a ↦
     continuedLFunctionOfWeight a.character.toUnitaryIdealWeight 1)
     (primitiveArtinCharacter_comp_restrictNormalHom ℚ K ιKp ψ)).symm); have hsplit : ∏ χ ∈
    univ.erase (1 : GK), lVal K χ = (∏ χ ∈ Seven.erase 1, lVal K χ) * (∏ χ ∈ Sodd, lVal K χ) := (by
    rw [← prod_union (heven_disj.mono_left (erase_subset 1 Seven))]; congr 1; ext χ; simp only
     [mem_erase, mem_union, mem_univ, and_true]; exact ⟨fun hχ1 ↦ (mem_union.mp (heven_union.symm ▸
     mem_univ χ)).imp (fun h ↦ ⟨hχ1, h⟩) id, fun h ↦ h.elim And.left fun h' h1 ↦ h1_not_odd (h1 ▸
     h')⟩); rw [ofReal_div, div_eq_iff (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero Kp)),
    mul_comm, dedekindZeta_residue_eq_mul_prod_continuedLFunctionOfWeight ℚ K, show _ = _ * _ from
    hsplit, ← mul_assoc, ← hKp_prod, ← dedekindZeta_residue_eq_mul_prod_continuedLFunctionOfWeight ℚ
    Kp]; exact congrArg _ (prod_congr rfl fun χ hχ ↦ contL_ratDir_one χ fun h1 ↦ h1_not_odd (h1 ▸
    hχ))); have hdiscr_ratio : |(discr K : ℝ)| / |(discr Kp : ℝ)| = ∏ χ ∈ Sodd, ((eChar χ).conductor
   : ℝ) := (by
   have hcond_eq (χ : GK) : Ideal.absNorm (artinHeckeCharacter ℚ K χ).finiteConductor = (eChar
    χ).conductor := (by
    let η := χ.comp qG.toMonoidHom; rw [finiteConductor_artinHeckeCharacter,
     ← conductor_primitiveArtinCharacter ℚ K χ,
     PrimitiveRayClassCharacter.eq_of_ofRayClassCharacter_eq (ψ := primitiveArtinCharacter ℚ K χ)
     (ψ' := PrimitiveRayClassCharacter.of η) (by
     rw [ofRayClassCharacter_character_primitiveArtinCharacter, artinHecke_cyc (N := N),
      ← HeckeCharacter.ofRayClassCharacter_induced (PrimitiveRayClassCharacter.conductor_of_dvd η),
      PrimitiveRayClassCharacter.induced_character_of η]), PrimitiveRayClassCharacter.conductor_of,
     RayClassCharacter.absNorm_conductor_finitePart]; rfl); have hDK : (discr K).natAbs = (discr
    Kp).natAbs * ∏ χ ∈ Sodd, (eChar χ).conductor := (by
    rw [← absNorm_discr_rat K, relDiscr_eq_prod_finiteConductor_artinHeckeCharacter (K := ℚ) (L :=
     K), map_prod, prod_congr rfl fun χ _ ↦ hcond_eq χ, ← heven_union, prod_union heven_disj]; congr
     1; rw [← absNorm_discr_rat Kp, relDiscr_eq_prod_finiteConductor_artinHeckeCharacter (K := ℚ) (L
     := Kp), map_prod, prod_image fun _ _ _ _ h ↦ hpull_inj h]; exact (prod_congr rfl fun ψ _ ↦ (by
     rw [← artinHeckeCharacter_comp_restrictNormalHom ℚ K ιKp ψ]; exact hcond_eq (pull ψ))).symm);
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast, hDK, Nat.cast_mul, Nat.cast_prod, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero Kp)))]); have hnorm_res := congrArg
   norm hres_ratio; rw [norm_real, Real.norm_of_nonneg (div_nonneg (dedekindZeta_residue_pos K).le
   (dedekindZeta_residue_pos Kp).le), norm_prod] at hnorm_res
  have hprod_odd : (∏ χ ∈ Sodd, ‖pL1 (eChar χ)‖) = ∏ χ ∈ Sodd, (Real.pi / Real.sqrt (eChar
   χ).conductor) * ‖pBern (eChar χ)‖ := prod_congr rfl fun χ hχ ↦ by
      have : NeZero (eChar χ).conductor := ⟨(eChar χ).conductor_ne_zero⟩; exact norm_L1_odd
       (primitiveCharacter_isPrimitive (eChar χ)) (by
       rw [DirichletCharacter.Odd, ← Int.cast_one, ← Int.cast_neg,
        primitiveCharacter_apply_of_isCoprime (eChar χ) isCoprime_one_left.neg_left, Int.cast_neg,
        Int.cast_one]; exact (mem_filter.mp hχ).2)
  have hr1K := IsTotallyComplex.nrRealPlaces_eq_zero K; have hr2Kp :=
   IsTotallyReal.nrComplexPlaces_eq_zero Kp; have hfinK := IsTotallyComplex.finrank K; have hfinKp
   := IsTotallyReal.finrank Kp; have hr1Kp : nrRealPlaces Kp = nrComplexPlaces K := (by
   have h3 := finrank_mul_finrank ℚ Kp K; rw [IsQuadraticExtension.finrank_eq_two Kp K] at h3;
    omega)
  have hm_card : Sodd.card = nrComplexPlaces K := by
    have hcard_gal (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E] : Fintype.card
     (Gal(E/ℚ) →* ℂˣ) = finrank ℚ E := by
      let cg : CommGroup Gal(E/ℚ) := { mul_comm := fun a b ↦ IsMulCommutative.is_comm.comm a b }
      have : NeZero (Monoid.exponent Gal(E/ℚ)) := ⟨Monoid.exponent_ne_zero_of_finite⟩;
       have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(E/ℚ)) := ⟨⟨_, Complex.isPrimitiveRoot_exp
       _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩; rw [← Nat.card_eq_fintype_card,
       @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(E/ℚ) ℂ cg _ _ _, card_aut_eq_finrank]
    have hsum : Seven.card + Sodd.card = finrank ℚ K :=
     (by rw [← card_union_of_disjoint heven_disj, heven_union, card_univ, hcard_gal K]); rw
     [card_image_of_injective _ hpull_inj, card_univ, hcard_gal Kp] at hsum; omega
  rw [hprod_odd, prod_mul_distrib, prod_div_distrib, prod_const, hm_card, ← Real.sqrt_prod _ fun _ _
   ↦ Nat.cast_nonneg _, ← hdiscr_ratio, dedekindZeta_residue_def K, dedekindZeta_residue_def Kp]
   at hnorm_res; have hreg := regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K; rw [show
   Units.rank K = nrComplexPlaces K - 1 from
   (by rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1K, zero_add])]
   at hreg
  have hfinprod_eq : (∏ᶠ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, ‖-(1 / 2 : ℂ) * pBern χ.1‖) =
   ((2 : ℝ) ^ nrComplexPlaces K)⁻¹ * ∏ χ ∈ Sodd, ‖pBern (eChar χ)‖ := by
    rw [finprod_eq_prod_of_fintype, ← inv_pow, ← hm_card, ← prod_const, ← prod_mul_distrib]
    refine prod_nbij (fun χ : {χ : DirichletCharacter ℂ N // χ.Odd} ↦ eChar.symm χ.1) (fun χ _ ↦
     mem_filter.mpr ⟨mem_univ _, (by simpa using χ.2)⟩) (fun _ _ _ _ h ↦ Subtype.ext
     (eChar.symm.injective h)) (fun χ hχ ↦ ⟨⟨eChar χ, (mem_filter.mp hχ).2⟩, mem_univ _,
     eChar.symm_apply_apply χ⟩) fun χ _ ↦ by
        generalize hψ : eChar (eChar.symm χ.1) = ψ; have hψ_eq : ψ = χ.1 := hψ ▸
         eChar.apply_symm_apply χ.1; subst hψ_eq; simp
  have hdK_pos : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K));
   have hdKp_pos : 0 < |(discr Kp : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero Kp));
   have hRKp_ne : regulator Kp ≠ 0 := (regulator_pos Kp).ne'; have h2pow : (2 : ℝ) ^
   (nrComplexPlaces K - 1) * 2 = (2 : ℝ) ^ nrComplexPlaces K :=
   (by have := finrank_pos (R := ℚ) (M := K); rw [← pow_succ, Nat.sub_add_cancel (by omega)]);
   change _ = _ * _ * (∏ᶠ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, ‖-(1 / 2 : ℂ) * pBern χ.1‖)
  rw [hfinprod_eq]; rw [hr1K, hr2Kp, hr1Kp, TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
    (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace Kp))), pow_zero, pow_zero, one_mul,
    mul_one, mul_pow,
    Real.sqrt_div hdK_pos.le, (by exact_mod_cast (Nat.mul_div_cancel'
      (classNumber_maximalRealSubfield_dvd_classNumber K)).symm :
      (classNumber K : ℝ) = (classNumber Kp : ℝ) * (relativeClassNumber K : ℝ)), (div_eq_iff
       hRKp_ne).mp hreg] at hnorm_res
  field_simp [pow_ne_zero (nrComplexPlaces K) Real.pi_pos.ne', pow_ne_zero (nrComplexPlaces K)
   (two_ne_zero : (2 : ℝ) ≠ 0), (by
   rcases indexRealUnits_eq_one_or_two K with hQ | hQ <;> simp [hQ] : (indexRealUnits K : ℝ) ≠ 0),
   (Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne' : (torsionOrder K : ℝ) ≠ 0), (Nat.cast_ne_zero.mpr
   (classNumber_pos Kp).ne' : (classNumber Kp : ℝ) ≠ 0), hRKp_ne, (Real.sqrt_pos.mpr hdK_pos).ne',
   (Real.sqrt_pos.mpr hdKp_pos).ne'] at hnorm_res ⊢
  linear_combination hnorm_res - (relativeClassNumber K : ℝ) * h2pow

private theorem map_primBern {N : ℕ} [NeZero N] {R S : Type*} [Field R] [CharZero R] [Field S]
  [CharZero S] (f : R →ₐ[ℚ] S) (χ : DirichletCharacter R N) : f (pBern χ) = pBern (χ.ringHomComp
  f.toRingHom : DirichletCharacter S N) := by
  let ψ0 : DirichletCharacter S N := χ.ringHomComp f.toRingHom; have : NeZero χ.conductor :=
   ⟨χ.conductor_ne_zero⟩; have : NeZero ψ0.conductor := ⟨ψ0.conductor_ne_zero⟩; suffices ∀ (M : ℕ)
   [NeZero M] (hM : M = χ.conductor) (ψ : DirichletCharacter S M), changeLevel (hM ▸
   χ.conductor_dvd_level) ψ = ψ0 → DirichletCharacter.generalizedBernoulli
   (χ.primitiveCharacter.ringHomComp f.toRingHom : DirichletCharacter S χ.conductor) 1 =
   ψ.generalizedBernoulli 1 from (DirichletCharacter.map_generalizedBernoulli χ.primitiveCharacter f
   1).trans (this _ (DirichletCharacter.conductor_ringHomComp χ f.toRingHom f.injective)
   ψ0.primitiveCharacter (changeLevel_primitiveCharacter _)); rintro M _ rfl ψ hψ
  have hch : changeLevel χ.conductor_dvd_level (χ.primitiveCharacter.ringHomComp f.toRingHom :
   DirichletCharacter S χ.conductor) = ψ0 := MulChar.ext fun u ↦ by
      rw [changeLevel_eq_cast_of_dvd, MulChar.ringHomComp_apply]; have h2 := DFunLike.congr_fun
       (changeLevel_primitiveCharacter χ) (u : ZMod N); rw [changeLevel_eq_cast_of_dvd] at h2; exact
       congrArg f h2
  rw [changeLevel_injective χ.conductor_dvd_level (hch.trans hψ.symm)]

private def compOddEquiv {N : ℕ} [NeZero N] {R S : Type*} [Field R] [Field S] [HasEnoughRootsOfUnity
  R (Fintype.card (ZMod N)ˣ)] (f : R →+* S) :
    {χ : DirichletCharacter R N // χ.Odd} ≃ {χ : DirichletCharacter S N // χ.Odd} := by
  classical
  have hodd_iff (χ : DirichletCharacter R N) : DirichletCharacter.Odd (χ.ringHomComp f :
   DirichletCharacter S N) ↔ χ.Odd :=
   (by change f (χ (-1)) = -1 ↔ χ (-1) = -1; rw [← f.map_one, ← f.map_neg, f.injective.eq_iff]);
   refine Equiv.ofBijective (fun χ ↦ ⟨χ.1.ringHomComp f, (hodd_iff χ.1).mpr χ.2⟩) ⟨fun _ _ hab ↦
   Subtype.ext (MulChar.ext fun u ↦ f.injective (DFunLike.congr_fun (congrArg Subtype.val hab) (u :
   ZMod N))), fun ψ ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R (Fintype.card (ZMod N)ˣ);
   have hval (u : (ZMod N)ˣ) : ∃ r : R, f r = ψ.1 (u : ZMod N) := (by
   obtain ⟨k, _, hk⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one (show ψ.1 (u : ZMod
    N) ^ Fintype.card (ZMod N)ˣ = 1 from
    (by rw [← map_pow, ← val_pow_eq_pow_val, pow_card_eq_one, val_one, map_one])); exact ⟨ζ ^ k,
    (by rw [map_pow, hk])⟩); choose r hr using hval; let χ : DirichletCharacter R N :=
   MulChar.ofUnitHom ⟨⟨fun u ↦ Units.mk0 (r u) fun h0 ↦ (ψ.1.toUnitHom u).ne_zero
   (by rw [MulChar.coe_toUnitHom, ← hr u, h0, map_zero]), Units.ext (f.injective (by simp [hr 1]))⟩,
   fun a b ↦ Units.ext (f.injective
   (by change f (r (a * b)) = f (r a * r b); rw [map_mul, hr, hr, hr, val_mul, map_mul]))⟩;
   have hcomp : (χ.ringHomComp f : DirichletCharacter S N) = ψ.1 := MulChar.ext fun u ↦
   (by rw [MulChar.ringHomComp_apply, MulChar.ofUnitHom_coe]; exact hr u); exact ⟨⟨χ, (hodd_iff
   χ).mp (hcomp.symm ▸ ψ.2)⟩, Subtype.ext hcomp⟩

/-- **$p$-adic Kummer relative class number formula** for CM $K = \mathbb{Q}(\zeta_N)$:
$|h^-(K)|_p = |Q_K|_p |w_K|_p \prod_{\chi\ \text{odd}} |-B_{1,\chi^{\mathrm{prim}}}/2|_p$. -/
theorem norm_relativeClassNumber_padicAlgCl_of_isCyclotomicExtension (p : ℕ) [Fact p.Prime]
    (N : ℕ) [NeZero N] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    [IsCMField K] :
    ‖(relativeClassNumber K : PadicAlgCl p)‖ = ‖(indexRealUnits K : PadicAlgCl p)‖ * ‖(torsionOrder
      K : PadicAlgCl p)‖ * ∏ᶠ χ : {χ : DirichletCharacter (PadicAlgCl p) N // χ.Odd},
      (have : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩; ‖-(1 / 2 : PadicAlgCl p) *
      χ.1.primitiveCharacter.generalizedBernoulli 1‖) := by
  classical
  let m : ℕ := Fintype.card (ZMod N)ˣ; have : NeZero m := ⟨Fintype.card_ne_zero⟩; let E : Type :=
   CyclotomicField m ℚ; have : IsCyclotomicExtension {m} ℚ E :=
   CyclotomicField.isCyclotomicExtension m ℚ; have : IsGalois ℚ E := IsCyclotomicExtension.isGalois
   {m} ℚ E; have : HasEnoughRootsOfUnity E m := ⟨⟨IsCyclotomicExtension.zeta m ℚ E,
   IsCyclotomicExtension.zeta_spec m ℚ E⟩, rootsOfUnity.isCyclic E m⟩; let prodB (L : Type) [Field
   L] [CharZero L] : L := ∏ χ : {χ : DirichletCharacter L N // χ.Odd}, -(1 / 2 : L) * pBern χ.1
  have hmap_P {L : Type} [Field L] [CharZero L] (f : E →ₐ[ℚ] L) : f (prodB E) = prodB L := by
    dsimp only [prodB]; rw [map_prod]; let e := compOddEquiv (N := N) f.toRingHom; refine
     Fintype.prod_equiv e _ _ fun χ ↦ ?_
    rw [map_mul, map_neg, map_div₀, map_one, map_ofNat]; exact congrArg (-(1 / 2 : _) * ·)
      (map_primBern f χ.1)
  have hfix : prodB E ∈ fixedField (⊤ : Subgroup Gal(E/ℚ)) :=
   (by rw [mem_fixedField_iff]; intro σ _; exact hmap_P σ.toAlgHom); rw [fixedField_top (F := ℚ) (E
   := E), mem_bot] at hfix; obtain ⟨q, hq⟩ := hfix; have hcast_prod {L : Type} [Field L] [CharZero
   L] [IsAlgClosed L] : (q : L) = prodB L := (by
   have h1 := hmap_P (IsAlgClosed.lift : E →ₐ[ℚ] L); rw [← hq, AlgHom.commutes] at h1; simpa
    using h1); have hKummer := relativeClassNumber_eq_of_isCyclotomicExtension N K; dsimp only
   [prodB] at hcast_prod; rw [finprod_eq_prod_of_fintype, ← norm_prod, ← hcast_prod (L := ℂ),
   Complex.norm_ratCast] at hKummer; let Qw : ℚ := (indexRealUnits K : ℚ) * (torsionOrder K)
  have hq_sq : (q * Qw) ^ 2 = (relativeClassNumber K : ℚ) ^ 2 := by
    exact_mod_cast (by push_cast [Qw]; rw [mul_pow, ← sq_abs (q : ℝ)]; nlinarith :
      ((q : ℝ) * (Qw : ℝ)) ^ 2 = (relativeClassNumber K : ℝ) ^ 2)
  have hnsq := congrArg (fun x : ℚ ↦ ‖(x : PadicAlgCl p)‖) hq_sq; simp only [Rat.cast_pow, norm_pow,
   Rat.cast_mul, Rat.cast_natCast, norm_mul, Qw] at hnsq; rw [finprod_eq_prod_of_fintype,
   ← norm_prod, ← hcast_prod (L := PadicAlgCl p)]; exact (sq_eq_sq₀ (norm_nonneg _)
   (by positivity)).mp (by linear_combination -hnsq)
end KummerAnalyticClassNumber

/-! ### 3. $p$-Adic Weierstrass Product Bounds and Generalized Bernoulli Reductions -/
section PAdicWeierstrassAndBernoulli
private abbrev Cp (p : ℕ) [Fact p.Prime] := PadicAlgCl p

private abbrev MZ (p n : ℕ) := Multiplicative (ZMod (p ^ n))

private abbrev ZModPowChar (p : ℕ) [Fact p.Prime] (n : ℕ) := MZ p n →* (Cp p)ˣ

private theorem norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → Cp p) {B : ℝ}
  (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a t hat ih =>
    rw [sum_insert hat]; exact (isNonarchimedean p _ _).trans (max_le (hf a (mem_insert_self a t))
     (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))
section EvalAndLocalField
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra ℚ_[p] M] [ValuativeRel M]
/-- Level-$n$ evaluation $\mathcal{O}_M[\mathbb{Z}/p^n\mathbb{Z}] \to \overline{\mathbb{Q}}_p$
for $j$ and $\psi$. -/
@[expose] def evalLevelRingHom (j : M →ₐ[ℚ_[p]] PadicAlgCl p) (n : ℕ)
    (ψ : Multiplicative (ZMod (p ^ n)) →* (PadicAlgCl p)ˣ) :
    MonoidAlgebra 𝒪[M] (Multiplicative (ZMod (p ^ n))) →+* PadicAlgCl p :=
  MonoidAlgebra.liftNCRingHom (j.toRingHom.comp (algebraMap 𝒪[M] M)) ((Units.coeHom (PadicAlgCl
   p)).comp ψ) (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of a single monomial under `evalLevelRingHom`. -/
theorem evalLevelRingHom_single (j : M →ₐ[ℚ_[p]] PadicAlgCl p) (n : ℕ) (ψ : Multiplicative (ZMod (p
  ^ n)) →* (PadicAlgCl p)ˣ) (g : Multiplicative (ZMod (p ^ n))) (a : 𝒪[M]) : evalLevelRingHom j n ψ
  (MonoidAlgebra.single g a) = j (algebraMap 𝒪[M] M a) * ψ g := MonoidAlgebra.liftNC_single _ _ _ _
end EvalAndLocalField
private theorem norm_eq_one_of_pow {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) {z : Cp p} (h : z ^ k = 1)
  : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hk).mp (by rw [← norm_pow, h, norm_one])

private theorem norm_sub_one_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) {ζ : Cp p} (hζ :
  IsPrimitiveRoot ζ (p ^ k)) : ‖ζ - 1‖ ^ Nat.totient (p ^ k) = (p : ℝ)⁻¹ := by
  have hle_sub {a b : Cp p} (ha : IsPrimitiveRoot a (p ^ k)) (hb : IsPrimitiveRoot b (p ^ k)) : ‖1 -
   a‖ ≤ ‖1 - b‖ := (by
   obtain ⟨m, -, hm⟩ := hb.eq_pow_of_pow_eq_one ha.pow_eq_one; rw [show 1 - a = (1 - b) * ∑ i ∈
    range m, b ^ i from (by rw [← hm, ← geom_sum_mul_neg, mul_comm]), norm_mul]; have hnb :=
    norm_eq_one_of_pow (pow_ne_zero k hp.out.ne_zero) hb.pow_eq_one; exact mul_le_of_le_one_right
    (norm_nonneg _) (norm_sum_le _ _ zero_le_one fun _ _ ↦ (by rw [norm_pow, hnb, one_pow])));
   obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have hev := congrArg (Polynomial.eval (1 : Cp p))
   (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ); rw
   [Polynomial.eval_one_cyclotomic_prime_pow m, eval_prod] at hev; rw [show (p : ℝ)⁻¹ = ‖(p : Cp p)‖
   from (by rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_extends, Padic.norm_p]), hev,
   norm_prod]; simp only [eval_sub, eval_X, eval_C]
  rw [prod_congr rfl (g := fun _ ↦ ‖ζ - 1‖) fun t ht ↦ by
    have ht' := (mem_primitiveRoots (pow_pos hp.out.pos _)).mp ht; rw [← norm_sub_rev 1 ζ]; exact
     le_antisymm (hle_sub ht' hζ) (hle_sub hζ ht'), prod_const, hζ.card_primitiveRoots]
section MemInt
variable (p : ℕ) [Fact p.Prime] {M : Type} [Field M] [Algebra ℚ_[p] M] [Module.Finite ℚ_[p] M]
  [ValuativeRel M] [ValuativeExtension ℚ_[p] M] (j : M →ₐ[ℚ_[p]] PadicAlgCl p)
private theorem mem_int_iff (x : M) : x ∈ 𝒪[M] ↔ ‖j x‖ ≤ 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] M; let w : Valuation M NNReal :=
   (PadicAlgCl.valued p).v.comap j.toRingHom
  have hw : (w.comap (algebraMap ℚ_[p] M)).IsEquiv (ValuativeRel.valuation ℚ_[p]) := fun a b ↦ by
    have h1 : (w.comap (algebraMap ℚ_[p] M)) a ≤ (w.comap (algebraMap ℚ_[p] M)) b ↔ ‖a‖ ≤ ‖b‖ := (by
     change (Valued.v (j (algebraMap ℚ_[p] M a)) : NNReal) ≤ Valued.v (j (algebraMap ℚ_[p] M b)) ↔
      _; rw [j.commutes, j.commutes, ← NNReal.coe_le_coe, valuation_coe, valuation_coe,
      norm_extends, norm_extends]); rw [h1, ← not_lt, ← not_lt,
     Padic.norm_lt_norm_iff_mulValuation_lt, not_lt, not_lt]; exact (ValuativeRel.isEquiv
     (Padic.mulValuation (p := p)) (ValuativeRel.valuation ℚ_[p])).le_iff_le (x := a) (y := b)
  have hvle : ValuativeRel.vle x (1 : M) ↔ ‖x‖ ≤ 1 := (by
   simpa [norm_one] using TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] x (1 : M)); rw
   [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation M), ← (ValuativeRel.valuation
   M).vle_iff_le, hvle, TauCeti.algebraicExtensionNormedField_norm_le_one_iff hw x]; change
   (Valued.v (j x) : NNReal) ≤ 1 ↔ _; rw [← NNReal.coe_le_coe, valuation_coe, NNReal.coe_one]

/-- $x \in \mathcal{O}_M$ lies in the maximal ideal of $\mathcal{O}_M$ iff $|j(x)|_p < 1$. -/
theorem padicAlgCl_mem_maximalIdeal_iff_norm_lt_one (x : 𝒪[M]) : x ∈ maximalIdeal 𝒪[M] ↔ ‖j x.1‖ < 1
  := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; have hx_le := (mem_int_iff p j x.1).mp x.2
  refine ⟨fun hnu ↦ by_contra fun hge ↦ hnu (isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, (mem_int_iff p j
    _).mpr (by simp [le_antisymm hx_le (not_lt.mp hge)])⟩, Subtype.ext (mul_inv_cancel₀ fun h0 ↦
    (by have := le_antisymm hx_le (not_lt.mp hge); simp [h0] at this))⟩), fun hlt hu ↦ by
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu; have hmul := congrArg (fun z : 𝒪[M] ↦ ‖j z.1‖)
       hy; simp only [Subring.coe_mul, OneMemClass.coe_one, map_mul, map_one, norm_mul, norm_one]
       at hmul; nlinarith [norm_nonneg (j x.1), norm_nonneg (j y.1), (mem_int_iff p j y.1).mp y.2]⟩
end MemInt
private theorem mz_eq_pow {m : ℕ} [NeZero m] (g : Multiplicative (ZMod m)) : g =
  (Multiplicative.ofAdd (1 : ZMod m)) ^ g.toAdd.val := Multiplicative.toAdd.injective (by simp)

private theorem mz_pow_one {m : ℕ} (g : Multiplicative (ZMod m)) : g ^ m = 1 :=
  Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])

private def homEquivRoots (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : ZModPowChar p n ≃ nthRootsFinset (p
  ^ n) (1 : Cp p) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩; refine Equiv.ofBijective (fun ψ ↦ ⟨(ψ
   (Multiplicative.ofAdd 1) : Cp p), (mem_nthRootsFinset (pow_pos hp.out.pos n) (1 : Cp p)).mpr
   (by rw [← val_pow_eq_pow_val, ← map_pow, mz_pow_one, map_one, val_one])⟩) ⟨fun _ _ h12 ↦
   MonoidHom.ext fun g ↦
   (by rw [mz_eq_pow g, map_pow, map_pow, Units.ext (congrArg Subtype.val h12)]), fun ⟨ζ, hζ⟩ ↦ ?_⟩
  have hζ_pow : ζ ^ (p ^ n) = 1 := (mem_nthRootsFinset (pow_pos hp.out.pos n) 1).mp hζ; let uζ : (Cp
   p)ˣ := Units.mk0 ζ fun h0 ↦
   (by rw [h0, zero_pow (pow_ne_zero n hp.out.ne_zero)] at hζ_pow; simp at hζ_pow)
  refine ⟨⟨⟨fun g ↦ uζ ^ g.toAdd.val, (by simp)⟩, fun a b ↦ by
      change uζ ^ (Multiplicative.toAdd (a * b)).val = uζ ^ a.toAdd.val * uζ ^ b.toAdd.val; rw
       [toAdd_mul, ZMod.val_add, ← pow_add]; exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _)
       (Units.ext (by simpa [uζ] using hζ_pow))⟩,
    Subtype.ext (by
      by_cases hn : n = 0
      · subst hn; rw [pow_zero, pow_one] at hζ_pow; change (uζ ^ (Multiplicative.toAdd (.ofAdd (1 :
         ZMod (p ^ 0)))).val : Cp p) = ζ; simp [uζ, hζ_pow]
      · have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.out.one_lt hn⟩; simp [uζ, ZMod.val_one])⟩

/-- The group of $\overline{\mathbb{Q}}_p^\times$-valued characters of
$\mathbb{Z}/p^n\mathbb{Z}$ is finite. -/
theorem finite_hom_zmodPow_padicAlgCl (p : ℕ) [Fact p.Prime] (n : ℕ) : Finite (Multiplicative (ZMod
  (p ^ n)) →* (PadicAlgCl p)ˣ) := Finite.of_equiv _ (homEquivRoots p n).symm
section LocalNorm
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [Field M] [Algebra ℚ_[p] M] [Module.Finite ℚ_[p] M]
  [ValuativeRel M] [ValuativeExtension ℚ_[p] M] (j : M →ₐ[ℚ_[p]] PadicAlgCl p)
private theorem norm_eval_le_one (n : ℕ) (ψ : ZModPowChar p n) (z : MonoidAlgebra 𝒪[M] (MZ p n)) :
  ‖evalLevelRingHom j n ψ z‖ ≤ 1 := by
  refine MonoidAlgebra.induction_linear z (by simp) (fun _ _ hx hy ↦
   (by rw [map_add]; exact (isNonarchimedean p _ _).trans (max_le hx hy))) fun g a ↦ ?_
  have hψ1 : ‖(ψ g : Cp p)‖ = 1 := norm_eq_one_of_pow (pow_ne_zero n hp.out.ne_zero)
   (by rw [← val_pow_eq_pow_val, ← map_pow, mz_pow_one, map_one, val_one]); rw
   [evalLevelRingHom_single, norm_mul, hψ1, mul_one]; exact (mem_int_iff p j a.1).mp a.2

/-- Every unit $u \in \mathcal{O}_M\llbracket X\rrbracket^\times$ evaluates to a $p$-adic unit
under `evalLevelRingHom` composed with `levelCoordinate`. -/
theorem norm_evalLevelRingHom_levelCoordinate_eq_one_of_isUnit [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [IsAdicComplete (maximalIdeal 𝒪[M]) 𝒪[M]] (hpO : (p : 𝒪[M]) ∈
  maximalIdeal 𝒪[M]) (n : ℕ) (ψ : Multiplicative (ZMod (p ^ n)) →* (PadicAlgCl p)ˣ) {u : 𝒪[M]⟦X⟧}
  (hu : IsUnit u) : ‖evalLevelRingHom j n ψ (levelCoordinate hpO n u)‖ = 1 := by
  let ev (x : 𝒪[M]⟦X⟧) := evalLevelRingHom j n ψ (levelCoordinate hpO n x); obtain ⟨v, hv⟩ :=
   isUnit_iff_exists_inv.mp hu; have h1 := congrArg (fun x ↦ ‖ev x‖) hv; simp only [ev, map_mul,
   map_one, norm_mul, norm_one] at h1; nlinarith [norm_nonneg (ev u), norm_nonneg (ev v),
   norm_eval_le_one j n ψ (levelCoordinate hpO n u), norm_eval_le_one j n ψ (levelCoordinate hpO n
   v)]
end LocalNorm
/-- **Weierstrass $\mu = 0$ product lower bound**: if $\mu(F) = 0$, then
$\prod_{\psi \neq 1} |F(\psi(1) - 1)|_p \ge p^{-(\lambda(F) n + C)}$ for nonzero evaluations. -/
theorem exists_prod_norm_evalLevelRingHom_levelCoordinate_ge (p : ℕ) [hp : Fact p.Prime] {M : Type}
  [Field M] [Algebra ℚ_[p] M] [Module.Finite ℚ_[p] M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [ValuativeExtension ℚ_[p] M] [IsAdicComplete (maximalIdeal 𝒪[M])
  𝒪[M]] (j : M →ₐ[ℚ_[p]] PadicAlgCl p) (hpO : (p : 𝒪[M]) ∈ maximalIdeal 𝒪[M]) (F : 𝒪[M]⟦X⟧) (hμ :
  F.muInvariant = 0) : ∃ C : ℕ, ∀ n : ℕ, (∀ ψ : Multiplicative (ZMod (p ^ n)) →* (PadicAlgCl p)ˣ, ψ
  ≠ 1 → evalLevelRingHom j n ψ (levelCoordinate hpO n F) ≠ 0) → ((p : ℝ)⁻¹) ^ (F.lambdaInvariant * n
  + C) ≤ ∏ᶠ ψ : {ψ : Multiplicative (ZMod (p ^ n)) →* (PadicAlgCl p)ˣ // ψ ≠ 1}, ‖evalLevelRingHom j
  n ψ.1 (levelCoordinate hpO n F)‖ := by
  classical
  let ι : 𝒪[M] →+* Cp p := j.toRingHom.comp (algebraMap 𝒪[M] M); let ev := evalLevelRingHom j; let
   lC := levelCoordinate hpO; have hι_le (a : 𝒪[M]) : ‖ι a‖ ≤ 1 := (mem_int_iff p j a.1).mp a.2;
   obtain ⟨P, _, H⟩ := PowerSeries.exists_isWeierstrassFactorization
   (PowerSeries.muInvariant_eq_zero_iff.mp hμ); let d := P.natDegree; have hd_eq : d =
   F.lambdaInvariant := H.natDegree_eq_lambdaInvariant; let q (ζ : Cp p) := P.eval₂ ι (ζ - 1); let
   Rn (m : ℕ) : Finset (Cp p) := nthRootsFinset (p ^ m) 1; have hrt (m : ℕ) (ζ : Cp p) : ζ ∈ Rn m ↔
   ζ ^ (p ^ m) = 1 := mem_nthRootsFinset (pow_pos hp.out.pos m) 1; have hnorm_F (n : ℕ) (ψ :
   ZModPowChar p n) : ‖ev n ψ (lC n F)‖ = ‖q (ψ (.ofAdd 1) : Cp p)‖ := (by
   rw [H.eq_mul, map_mul, map_mul, norm_mul, norm_evalLevelRingHom_levelCoordinate_eq_one_of_isUnit
    j hpO n ψ H.isUnit, mul_one, levelCoordinate_coe, aeval_def, hom_eval₂, map_sub, (ev n
    ψ).map_one, evalLevelRingHom_single, map_one, map_one, one_mul]; congr 1; exact eval₂_congr
    (RingHom.ext fun a ↦ (by
    change ev n ψ (MonoidAlgebra.single 1 a) = ι a; rw [evalLevelRingHom_single, map_one, val_one,
     mul_one]; rfl)) rfl rfl); let cNN : NNReal := (range d).sup fun i ↦ ‖ι (P.coeff i)‖₊
  have hc_lt_one : (cNN : ℝ) < 1 := by
    exact_mod_cast (Finset.sup_lt_iff (zero_lt_one : (0 : NNReal) < 1)).mpr fun i hi ↦ by
      exact_mod_cast (padicAlgCl_mem_maximalIdeal_iff_norm_lt_one p j _).mp
       (H.isDistinguishedAt.toIsWeaklyEisensteinAt.mem (mem_range.mp hi))
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos);
   have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt); obtain
   ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (pow_pos hp_inv_pos d) hc_lt_one; let k₀ := N₀ + 2; let R₀
   := Rn k₀; let m_min : ℝ := ∏ ζ ∈ R₀.filter (fun ζ ↦ q ζ ≠ 0), ‖q ζ‖; have hm_pos : 0 < m_min :=
   prod_pos fun _ hζ ↦ norm_pos_iff.mpr (mem_filter.mp hζ).2; obtain ⟨C, hC⟩ :=
   exists_pow_lt_of_lt_one hm_pos hp_inv_lt; refine ⟨C, fun n hne ↦ ?_⟩
  let eR := homEquivRoots p n; have : Finite (ZModPowChar p n) := Finite.of_equiv _ eR.symm; let :
   Fintype (ZModPowChar p n) := Fintype.ofFinite _; let S_n := (Rn n).erase 1; have heR1 (ψ :
   ZModPowChar p n) : (eR ψ).1 = 1 ↔ ψ = 1 := ⟨fun h1 ↦ eR.injective (Subtype.ext h1), fun h1 ↦
   (by rw [h1]; rfl)⟩
  have hprod_bij : ∏ᶠ ψ : {ψ : ZModPowChar p n // ψ ≠ 1}, ‖ev n ψ.1 (lC n F)‖ = ∏ ζ ∈ S_n, ‖q ζ‖
   := by
    rw [finprod_eq_prod_of_fintype, ← prod_subtype (univ.filter (· ≠ 1)) (fun _ ↦ (by simp)) (fun ψ
      ↦ ‖ev n ψ (lC n F)‖)]
    refine prod_nbij (fun ψ ↦ (eR ψ).1) (fun ψ hψ ↦ mem_erase.mpr ⟨mt (heR1 ψ).mp (mem_filter.mp
     hψ).2, (eR ψ).2⟩) (fun _ _ _ _ h12 ↦ eR.injective (Subtype.ext h12)) (fun ζ hζ ↦ ⟨eR.symm ⟨ζ,
     (mem_erase.mp hζ).2⟩, mem_filter.mpr ⟨mem_univ _, mt (heR1 _).mpr
     (by rw [eR.apply_symm_apply]; exact (mem_erase.mp hζ).1)⟩, congrArg Subtype.val
     (eR.apply_symm_apply _)⟩) fun ψ _ ↦ hnorm_F n ψ
  have hnorm_le1 (ζ : Cp p) (k : ℕ) (hζ : ζ ^ (p ^ k) = 1) : ‖ζ - 1‖ ≤ 1 := (by
   have hnb := norm_eq_one_of_pow (pow_ne_zero k hp.out.ne_zero) hζ; rw [sub_eq_add_neg]; exact
    (isNonarchimedean p ζ (-1)).trans (by simp [hnb]))
  have hdom (ζ : Cp p) (hζ : ζ ∈ S_n) (hnot : ζ ∉ R₀) : ‖q ζ‖ = ‖ζ - 1‖ ^ d := by
    obtain ⟨k, _, hk_ord⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one ((hrt n ζ).mp
     (mem_erase.mp hζ).2))
    have hkk0 : k₀ < k := by_contra fun hle ↦ hnot ((hrt k₀ ζ).mpr ((pow_dvd_pow p (not_lt.mp
      hle)).elim fun r hr ↦ by
      rw [hr, pow_mul, ← hk_ord, pow_orderOf_eq_one, one_pow]))
    have hnt_pow := norm_sub_one_pow p k (by omega) (hk_ord ▸ IsPrimitiveRoot.orderOf ζ);
     have hnt_lt : ‖ζ - 1‖ < 1 := by_contra fun hge ↦
     (by have := one_le_pow₀ (n := Nat.totient (p ^ k)) (not_lt.mp hge); linarith); have hphi_ge :
     N₀ ≤ Nat.totient (p ^ k) := (by
     obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k from (by omega)); rw
      [Nat.totient_prime_pow hp.out (Nat.succ_pos m), Nat.succ_sub_one]; have := hp.out.two_le;
      have := (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left hp.out.two_le m);
      have : N₀ ≤ m + 1 := (by dsimp only [k₀] at hkk0; omega); nlinarith [Nat.sub_pos_of_lt
      hp.out.one_lt]); have hc_lt_td : (cNN : ℝ) < ‖ζ - 1‖ ^ d := lt_of_pow_lt_pow_left₀
     (Nat.totient (p ^ k)) (pow_nonneg (norm_nonneg _) d) (by
     rw [← pow_mul, mul_comm d, pow_mul, hnt_pow]; exact (pow_le_pow_of_le_one (NNReal.coe_nonneg
      cNN) hc_lt_one.le hphi_ge).trans_lt hN₀)
    have hlt : ‖∑ i ∈ range d, ι (P.coeff i) * (ζ - 1) ^ i‖ < ‖(ζ - 1) ^ d‖ := by
      rw [norm_pow]; exact (norm_sum_le (range d) _ (NNReal.coe_nonneg cNN) fun i hi ↦ by
        rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀
         (norm_nonneg _) hnt_lt.le)).trans
         (by exact_mod_cast le_sup (f := fun i ↦ ‖ι (P.coeff i)‖₊) hi)).trans_lt hc_lt_td
    dsimp only [q]; rw [eval₂_eq_sum_range, sum_range_succ,
     H.isDistinguishedAt.monic.coeff_natDegree, map_one, one_mul, add_comm, (isNonarchimedean
     p).add_eq_max_of_ne norm_neg hlt.ne', max_eq_left hlt.le, norm_pow]
  have hprod_Sn : ∏ ζ ∈ S_n, ‖ζ - 1‖ = ((p : ℝ)⁻¹) ^ n := (by
   let X : (Cp p)[X] := Polynomial.X; obtain ⟨ζ₀, hζ₀_rt⟩ := IsAlgClosed.exists_root (cyclotomic (p
    ^ n) (Cp p))
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.out.pos n)).ne');
    have hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n) := (isRoot_cyclotomic_iff (n := p ^ n)).mp hζ₀_rt;
    have hpoly : X ^ (p ^ n) - 1 = ∏ ζ ∈ Rn n, (X - Polynomial.C ζ) := (by
    have h1 := (IsAlgClosed.splits (X ^ (p ^ n) - 1)).eq_prod_roots_of_monic (monic_X_pow_sub_one (R
     := Cp p) (pow_ne_zero n hp.out.ne_zero)); rw [h1, show (X ^ (p ^ n) - 1).roots = nthRoots (p ^
     n) 1 from (by simp [X, nthRoots]), ← Multiset.dedup_eq_self.mpr hζ₀.nthRoots_one_nodup]; rfl);
    have hev := congrArg (fun r ↦ ‖evalRingHom (1 : Cp p) r‖) (mul_left_cancel₀
    (by simpa [X] using X_sub_C_ne_zero (1 : Cp p)) (show (X - 1) * ∑ j ∈ range (p ^ n), X ^ j = (X
    - 1) * ∏ ζ ∈ S_n, (X - Polynomial.C ζ) from (by
    rw [mul_comm, geom_sum_mul, hpoly, ← mul_prod_erase _ _ ((hrt n 1).mpr (one_pow _)),
     map_one]))); simp only [X, map_sum, coe_evalRingHom, eval_pow, eval_X, one_pow, sum_const,
    card_range, nsmul_eq_mul, mul_one, eval_prod, eval_sub, eval_C, norm_prod] at hev; rw
    [prod_congr rfl fun ζ _ ↦ norm_sub_rev ζ 1, ← hev, show ((p ^ n : ℕ) : Cp p) = algebraMap ℚ_[p]
    (Cp p) ((p : ℚ_[p]) ^ n) from (by simp), norm_extends, norm_pow, Padic.norm_p]); change _ ≤ ∏ᶠ ψ
   : {ψ : ZModPowChar p n // ψ ≠ 1}, ‖ev n ψ.1 (lC n F)‖
  rw [hprod_bij, ← prod_filter_mul_prod_filter_not S_n (· ∈ R₀), ← hd_eq, pow_add, mul_comm (((p :
    ℝ)⁻¹) ^ (d * n))]
  refine (mul_le_mul hC.le ?_ (by positivity) hm_pos.le).trans (mul_le_mul ?_ le_rfl (prod_nonneg
   fun _ _ ↦ norm_nonneg _) (prod_nonneg fun _ _ ↦ norm_nonneg _))
  · rw [prod_congr rfl fun ζ hζ ↦ hdom ζ (mem_filter.mp hζ).1 (mem_filter.mp hζ).2, mul_comm d n,
    pow_mul,
      ← hprod_Sn, ← prod_pow, ← prod_filter_mul_prod_filter_not S_n (· ∈ R₀)]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ (by positivity)) (prod_le_one₀ (fun _ _ ↦
     (by positivity)) fun ζ hζ ↦ pow_le_one₀ (norm_nonneg _) (hnorm_le1 ζ n ((hrt n ζ).mp
     (mem_erase.mp (mem_filter.mp hζ).1).2)))
  · have hsub : S_n.filter (· ∈ R₀) ⊆ R₀.filter (fun ζ ↦ q ζ ≠ 0) := fun ζ hζ ↦ by
      obtain ⟨hζS, hζR⟩ := mem_filter.mp hζ; let ψ := eR.symm ⟨ζ, (mem_erase.mp hζS).2⟩; have hnz :=
       norm_ne_zero_iff.mpr (hne ψ (mt (heR1 ψ).mpr
       (by rw [eR.apply_symm_apply]; exact (mem_erase.mp hζS).1))); rw [hnorm_F n ψ, show (ψ (.ofAdd
       1) : Cp p) = ζ from congrArg Subtype.val (eR.apply_symm_apply _), norm_ne_zero_iff] at hnz;
       exact mem_filter.mpr ⟨hζR, hnz⟩
    dsimp only [m_min]; rw [← prod_sdiff hsub]
    refine mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ norm_nonneg _) (prod_le_one₀ (fun _ _ ↦
      norm_nonneg _) fun ζ hζ ↦ by
      have ht := hnorm_le1 ζ k₀ ((hrt k₀ ζ).mp (mem_filter.mp (mem_sdiff.mp hζ).1).1)
      dsimp only [q]; rw [eval₂_eq_sum_range]; exact norm_sum_le _ _ zero_le_one fun i _ ↦ by
        rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀
         (norm_nonneg _) ht)).trans (hι_le _))

/-- If every prime divisor of $M$ divides the conductor of nontrivial $\eta \bmod M$, then
$B_{1, \eta} = B_{1, \eta^{\mathrm{prim}}}$. -/
theorem generalizedBernoulli_one_eq_primitiveCharacter_of_prime_support {p M : ℕ} [Fact p.Prime]
    [NeZero M] {η : DirichletCharacter (PadicAlgCl p) M} (hη : η ≠ 1)
    (hsupp : ∀ r : ℕ, r.Prime → r ∣ M → r ∣ η.conductor) :
    have : NeZero η.conductor := ⟨η.conductor_ne_zero⟩
    η.generalizedBernoulli 1 = η.primitiveCharacter.generalizedBernoulli 1 := by
  have : NeZero η.conductor := ⟨η.conductor_ne_zero⟩; have hηp : η.primitiveCharacter ≠ 1 := fun h1
   ↦ hη (by rw [← changeLevel_primitiveCharacter η, h1, map_one]); apply mul_left_cancel₀
   (Nat.cast_ne_zero.mpr (NeZero.ne M) : (M : Cp p) ≠ 0); rw
   [natCast_mul_generalizedBernoulli_one_of_ne_one hη, natCast_mul_generalizedBernoulli_one_of_dvd
   η.conductor_dvd_level hηp]
  refine sum_congr rfl fun a _ ↦ congrArg (· * (a.val : Cp p)) ?_
  have hcop_iff : Nat.Coprime a.val M ↔ Nat.Coprime a.val η.conductor := ⟨fun h ↦
    h.coprime_dvd_right η.conductor_dvd_level, fun h ↦ by_contra fun hnc ↦ by
      obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hnc; exact hrp.not_dvd_one (h ▸ Nat.dvd_gcd
       (hrd.trans (Nat.gcd_dvd_left _ _)) (hsupp r hrp (hrd.trans (Nat.gcd_dvd_right _ _))))⟩
  by_cases ha : Nat.Coprime a.val M
  · obtain ⟨u, rfl⟩ : IsUnit a :=
     (by rw [← natCast_zmod_val a]; exact (isUnit_iff_coprime a.val M).mpr ha); have hch :=
     DFunLike.congr_fun (changeLevel_primitiveCharacter η) (u : ZMod M); rw
     [changeLevel_eq_cast_of_dvd] at hch; rw [← hch, cast_eq_val]
  · rw [MulChar.map_nonunit _ fun hu ↦ ha ((isUnit_iff_coprime a.val M).mp
     (by rwa [natCast_zmod_val])), MulChar.map_nonunit _ fun hu ↦ ha (hcop_iff.mpr
     ((isUnit_iff_coprime a.val _).mp hu))]

/-- $B_{1, \eta^{\mathrm{prim}}}$ is invariant under `changeLevel`. -/
theorem primitiveCharacter_generalizedBernoulli_changeLevel {p N M : ℕ} [Fact p.Prime]
    [NeZero N] [NeZero M] (hNM : N ∣ M) (η₀ : DirichletCharacter (PadicAlgCl p) N) :
    have : NeZero (changeLevel hNM η₀).conductor := ⟨(changeLevel hNM η₀).conductor_ne_zero⟩
    have : NeZero η₀.conductor := ⟨η₀.conductor_ne_zero⟩
    (changeLevel hNM η₀).primitiveCharacter.generalizedBernoulli 1 =
      η₀.primitiveCharacter.generalizedBernoulli 1 := by
  let η : DirichletCharacter (Cp p) M := changeLevel hNM η₀; have : NeZero η.conductor :=
   ⟨η.conductor_ne_zero⟩; have : NeZero η₀.conductor := ⟨η₀.conductor_ne_zero⟩; have hc1 :
   η.conductor ∣ η₀.conductor := (mem_conductorSet_iff_conductor_dvd η (η₀.conductor_dvd_level.trans
   hNM)).mp ⟨η₀.conductor_dvd_level.trans hNM, η₀.primitiveCharacter, (by
   rw [changeLevel_trans η₀.primitiveCharacter η₀.conductor_dvd_level hNM,
    changeLevel_primitiveCharacter])⟩; have hc2 : η₀.conductor ∣ η.conductor :=
   (mem_conductorSet_iff_conductor_dvd η₀ (hc1.trans η₀.conductor_dvd_level)).mp ⟨hc1.trans
   η₀.conductor_dvd_level, η.primitiveCharacter, changeLevel_injective hNM (by
   rw [← changeLevel_trans η.primitiveCharacter (hc1.trans η₀.conductor_dvd_level) hNM,
    changeLevel_primitiveCharacter])⟩; suffices ∀ (f : ℕ) [NeZero f] (hf : f = η₀.conductor) (ψ :
   DirichletCharacter (Cp p) f), changeLevel (hf ▸ η₀.conductor_dvd_level) ψ = η₀ →
   ψ.generalizedBernoulli 1 = η₀.primitiveCharacter.generalizedBernoulli 1 from this η.conductor
   (Nat.dvd_antisymm hc1 hc2) η.primitiveCharacter (changeLevel_injective hNM
   (by rw [← changeLevel_trans, changeLevel_primitiveCharacter])); rintro f _ rfl ψ hψ; rw
   [changeLevel_injective η₀.conductor_dvd_level (hψ.trans (changeLevel_primitiveCharacter
   η₀).symm)]

/-- Regularized linear character sum: for $\gcd(c, N) = 1$, $\eta \neq 1$, and $b$,
$\sum_{a \bmod N} \eta(a) ((c a \bmod N) - c a + b) = (\eta(c)^{-1} - c) N B_{1, \eta}$. -/
theorem sum_reg_linear_eq_generalizedBernoulli {N c : ℕ} [NeZero N] {R : Type*} [Field R] [CharZero
  R] (hc : Nat.Coprime c N) {η : DirichletCharacter R N} (hη : η ≠ 1) (b : R) : ∑ a : ZMod N, η a *
  ((((c * a.val) % N : ℕ) : R) - (c : R) * (a.val : R) + b) = ((η c)⁻¹ - (c : R)) * ((N : R) *
  η.generalizedBernoulli 1) := by
  let uc : (ZMod N)ˣ := unitOfCoprime c hc; have huc : (uc : ZMod N) = (c : ZMod N) :=
   coe_unitOfCoprime c hc; have hηc : η c ≠ 0 := (by rw [← huc]; exact (η.toUnitHom uc).ne_zero)
  have hmod : ∑ a : ZMod N, η a * (((c * a.val) % N : ℕ) : R) = (η c)⁻¹ * ((N : R) *
   η.generalizedBernoulli 1) := by
    rw [natCast_mul_generalizedBernoulli_one_of_ne_one hη, mul_sum]
    refine sum_nbij' (fun a ↦ (uc : ZMod N) * a) (fun w ↦ (↑uc⁻¹ : ZMod N) * w) (fun _ _ ↦ mem_univ
     _) (fun _ _ ↦ mem_univ _) (fun a _ ↦
     (by rw [← mul_assoc, ← val_mul, inv_mul_cancel, val_one, one_mul a])) (fun w _ ↦
     (by rw [← mul_assoc, ← val_mul, mul_inv_cancel, val_one, one_mul w])) fun a _ ↦ by
        rw [huc, map_mul, ← mul_assoc, inv_mul_cancel_left₀ hηc]
        exact congrArg (η a * ·) (congrArg Nat.cast
          (by rw [← ZMod.val_natCast (n := N) (c * a.val), Nat.cast_mul, natCast_zmod_val]))
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, mul_left_comm _ (c : R),
   ← mul_sum]; rw [hmod, ← natCast_mul_generalizedBernoulli_one_of_ne_one hη,
   MulChar.sum_eq_zero_of_ne_one hη]; ring

/-- The $p$-adic norm in $\overline{\mathbb{Q}}_p$ of a nonzero natural $m$ is $p^{-v_p(m)}$. -/
theorem norm_natCast_padicAlgCl (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : m ≠ 0) : ‖(m : PadicAlgCl
  p)‖ = ((p : ℝ)⁻¹) ^ (padicValNat p m) := by
  rw [show (m : Cp p) = algebraMap ℚ_[p] (Cp p) (m : ℚ_[p]) from (by simp), norm_extends]; let u :=
   ordCompl[p] m; have hu_norm : ‖(u : ℚ_[p])‖ = 1 := le_antisymm
   (by rw [← Int.cast_natCast u]; exact Padic.norm_int_le_one (u : ℤ)) (not_lt.mp fun hlt ↦
   Nat.not_dvd_ordCompl hp.out hm (Padic.norm_natCast_lt_one_iff.mp hlt))
  conv_lhs => rw [(Nat.ordProj_mul_ordCompl_eq_self m p).symm]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p, hu_norm, mul_one,
   Nat.factorization_def m hp.out, ← Nat.padicValNat_def]

/-- Every Dirichlet character value $\eta(c)$ at a coprime residue has $p$-adic norm $1$. -/
theorem norm_dirichletChar_unit_eq_one {p N c : ℕ} [Fact p.Prime] [NeZero N] (hc : Nat.Coprime c N)
  (η : DirichletCharacter (PadicAlgCl p) N) : ‖η (c : ZMod N)‖ = 1 := norm_eq_one_of_pow
  (Fintype.card_pos (α := (ZMod N)ˣ)).ne' (by
  rw [← coe_unitOfCoprime c hc, ← map_pow, ← val_pow_eq_pow_val, pow_card_eq_one, val_one, map_one])

/-- Lifting $\theta_0 \bmod K_{\mathrm{mod}}$ to $\mathcal{O}_M$ over the $m$-th cyclotomic
extension $M / \mathbb{Q}_p$ with $|(\mathbb{Z}/K_{\mathrm{mod}}\mathbb{Z})^\times| \mid m$. -/
theorem exists_mulChar_lift_to_localInt (p m K_mod : ℕ) [Fact p.Prime] [NeZero m] [NeZero K_mod]
  (hm_dvd : Fintype.card (ZMod K_mod)ˣ ∣ m) {M : Type} [Field M] [Algebra ℚ_[p] M] [Module.Finite
  ℚ_[p] M] [ValuativeRel M] [ValuativeExtension ℚ_[p] M] [IsCyclotomicExtension {m} ℚ_[p] M] (j : M
  →ₐ[ℚ_[p]] PadicAlgCl p) (θ₀ : DirichletCharacter (PadicAlgCl p) K_mod) : ∃ θO : MulChar (ZMod
  K_mod) 𝒪[M], ∀ x : ZMod K_mod, j (algebraMap 𝒪[M] M (θO x)) = θ₀ x := by
  let ι : 𝒪[M] →+* Cp p := j.toRingHom.comp (algebraMap 𝒪[M] M); have hι_inj : Function.Injective ι
   := j.injective.comp Subtype.val_injective; let ζ : M := IsCyclotomicExtension.zeta m ℚ_[p] M;
   have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ_[p] M; have hlift (u : (ZMod
   K_mod)ˣ) : ∃ v : 𝒪[M]ˣ, ι (v : 𝒪[M]) = θ₀ u := (by
   obtain ⟨r, hr⟩ := hm_dvd; obtain ⟨k, _, hk⟩ := (hζ.map_of_injective
    j.injective).eq_pow_of_pow_eq_one (show (θ₀ u) ^ m = 1 from (by
    rw [hr, pow_mul, ← map_pow, ← val_pow_eq_pow_val, pow_card_eq_one, val_one, map_one, one_pow]));
    have hzk : (ζ ^ k) ^ m = 1 := (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]);
    let zO : 𝒪[M] := ⟨ζ ^ k, (mem_int_iff p j _).mpr (norm_eq_one_of_pow (NeZero.ne m)
    (by rw [← map_pow, hzk, map_one])).le⟩; have hzpow : zO ^ m = 1 := Subtype.ext
    (by simpa [zO] using hzk); exact ⟨⟨zO, zO ^ (m - 1),
    (by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos m), hzpow]),
    (by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m), hzpow])⟩,
    (by change j (ζ ^ k) = θ₀ u; rwa [map_pow])⟩); refine ⟨MulChar.ofUnitHom ⟨⟨fun u ↦ (hlift
   u).choose, Units.ext (hι_inj
   (by rw [(hlift 1).choose_spec, val_one, map_one, val_one, map_one]))⟩, fun a b ↦ Units.ext
   (hι_inj (by
   rw [(hlift (a * b)).choose_spec, val_mul, map_mul, val_mul, map_mul, (hlift a).choose_spec,
    (hlift b).choose_spec]))⟩, fun x ↦ ?_⟩
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx; simpa [ι] using (hlift u).choose_spec
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, map_zero, map_zero]

/-- For every odd $\overline{\mathbb{Q}}_p$-valued Dirichlet character $\chi \bmod N$ ($N > 2$),
$B_{1, \chi^{\mathrm{prim}}} \neq 0$. -/
theorem odd_primitiveCharacter_generalizedBernoulli_ne_zero (p N : ℕ) [Fact p.Prime] [NeZero N]
    (hN : 2 < N) (χ : DirichletCharacter (PadicAlgCl p) N) (hχ : χ.Odd) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.generalizedBernoulli 1 ≠ 0 := by
  classical
  let K : Type := CyclotomicField N ℚ; have : IsCyclotomicExtension {N} ℚ K :=
   CyclotomicField.isCyclotomicExtension N ℚ; have : IsCMField K :=
   IsCyclotomicExtension.Rat.isCMField K ⟨N, Set.mem_singleton N, hN⟩; have hlhs :
   ‖(relativeClassNumber K : Cp p)‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Nat.div_pos
   (Nat.le_of_dvd (classNumber_pos K) (classNumber_maximalRealSubfield_dvd_classNumber K))
   (classNumber_pos _)).ne'); rw [norm_relativeClassNumber_padicAlgCl_of_isCyclotomicExtension p N
   K, finprod_eq_prod_of_fintype] at hlhs; exact fun h0 ↦ hlhs (by
   rw [prod_eq_zero (mem_univ (⟨χ, hχ⟩ : {ψ : DirichletCharacter (Cp p) N // ψ.Odd})) (by
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; change ‖-(1 / 2 : Cp p) *
     χ.primitiveCharacter.generalizedBernoulli 1‖ = 0; simp [h0]), mul_zero])
end PAdicWeierstrassAndBernoulli
end PaperLib.NumberTheory.Iwasawa.CyclotomicRelativeClass
