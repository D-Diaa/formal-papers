/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitCongruenceCounts

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Symbol
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Odd Ramified Congruence Counts and Bad-Modulus Formula

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields, and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`)
of positive rank $\dim_E V = n \ge 1$. Building on `SplitCongruenceCounts`, following H. Braun
(*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*,
CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes
Études Sci.* **93** (2001), 149–196), this module proves under standard Lean axioms (`0`
megatheorems):

1. **Odd ramified prime unit-norm coset count**: proves `natCard_unitNormCosets_prime_of_ramified`
   via `TauCeti.hilbertSymbol_unit_uniformizer_eq_quadraticChar` and finite-field quadric counts.
2. **Global bad-modulus unit-norm congruence formula**: proves
   `natCard_unitNormCosets_badModulusIdeal_eq` across `badModulusFinset F E T` by CRT.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  InertCongruenceCounts SplitCongruenceCounts
open scoped Matrix NumberField Pointwise TensorProduct ValuativeRel WithZero nonZeroDivisors
  AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass
  QuasiSelfDual QuasiDualGenus InertCongruenceCounts SplitCongruenceCounts

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalCongruenceCounts
/-! ### 1. Odd Ramified Prime Norm-One Coset Count -/

section RamifiedCongruenceCounts

private theorem quadraticChar_ringEquiv_apply {k₁ k₂ : Type*} [Field k₁] [Fintype k₁]
    [DecidableEq k₁] [Field k₂] [Fintype k₂] [DecidableEq k₂] (φ : k₁ ≃+* k₂) (a : k₁) :
    quadraticChar k₂ (φ a) = quadraticChar k₁ a := by
  by_cases ha : a = 0
  · rw [ha, map_zero, quadraticChar_zero, quadraticChar_zero]
  · have hφa : φ a ≠ 0 := (map_ne_zero φ).mpr ha
    have hsq : IsSquare (φ a) ↔ IsSquare a :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨φ.symm y, φ.injective (by rw [map_mul, φ.apply_symm_apply, hy])⟩,
        fun ⟨x, hx⟩ ↦ ⟨φ x, by rw [hx, map_mul]⟩⟩
    by_cases hs : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare hφa).mpr (hsq.mpr hs),
        (quadraticChar_one_iff_isSquare ha).mpr hs]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (hsq.not.mpr hs),
        quadraticChar_neg_one_iff_not_isSquare.mpr hs]

private theorem hilbertSymbol_int_unit_uniformizer_eq_quadraticChar
    {F : Type*} [Field F] [NumberField F] {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hodd : (2 : 𝓞 F) ∉ 𝔭.asIdeal) {πF : 𝓞 F} (hπF : 𝔭.intValuation πF = WithZero.exp (-1))
    {a : 𝓞 F} (ha : a ∉ 𝔭.asIdeal) (aU πU : Fˣ)
    (haU : (aU : F) = algebraMap (𝓞 F) F a) (hπU : (πU : F) = algebraMap (𝓞 F) F πF)
    [Fintype (𝓞 F ⧸ 𝔭.asIdeal)] [DecidableEq (𝓞 F ⧸ 𝔭.asIdeal)] :
    ((TauCeti.hilbertSymbol
        (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom aU)
        (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom πU) : ℤˣ) : ℤ) =
      @quadraticChar (𝓞 F ⧸ 𝔭.asIdeal) (Ideal.Quotient.field 𝔭.asIdeal) _ _
        (Ideal.Quotient.mk 𝔭.asIdeal a) := by
  let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Finite.of_fintype _
  let K𝔭 := 𝔭.adicCompletion F
  let _ : Fintype 𝓀[K𝔭] := Fintype.ofFinite 𝓀[K𝔭]
  let _ : DecidableEq 𝓀[K𝔭] := Classical.decEq 𝓀[K𝔭]
  have h2 : IsUnit (2 : 𝒪[K𝔭]) :=
    (𝔭.isUnit_natCast_integer_adicCompletion_iff (K := F) 2).mpr hodd
  have hπ_unif : TauCeti.IsUniformizer K𝔭 (Units.map (algebraMap F K𝔭).toMonoidHom πU) := by
    rw [𝔭.isUniformizer_iff_valued_eq_exp_neg_one]
    change Valued.v (algebraMap F K𝔭 (πU : F)) = WithZero.exp (-1)
    rw [hπU, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply,
      HeightOneSpectrum.valuation_of_algebraMap, hπF]
  let y : 𝒪[K𝔭] := ⟨algebraMap (𝓞 F) K𝔭 a, 𝔭.algebraMap_mem_integer_adicCompletion (K := F) a⟩
  have hy_coe : algebraMap 𝒪[K𝔭] K𝔭 y = algebraMap F K𝔭 (algebraMap (𝓞 F) F a) :=
    (IsScalarTower.algebraMap_apply (𝓞 F) F K𝔭 a).symm
  have hy_unit : IsUnit y :=
    (TauCeti.isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 F) 𝔭 hy_coe).mpr
      ((𝔭.valuation_of_algebraMap a).trans (𝔭.intValuation_eq_one_iff.mpr ha))
  let u : 𝒪[K𝔭]ˣ := hy_unit.unit
  have hu_map : Units.map (Subring.subtype 𝒪[K𝔭] : 𝒪[K𝔭] →* K𝔭) u =
      Units.map (algebraMap F K𝔭).toMonoidHom aU := Units.ext <| by
    change ((u : 𝒪[K𝔭]) : K𝔭) = algebraMap F K𝔭 (aU : F)
    rw [IsUnit.unit_spec, haU]
    exact hy_coe
  rw [← hu_map, TauCeti.hilbertSymbol_unit_uniformizer_eq_quadraticChar h2 u hπ_unif]
  have hres_u : ((Units.map (IsLocalRing.residue 𝒪[K𝔭] : 𝒪[K𝔭] →* 𝓀[K𝔭]) u : 𝓀[K𝔭]ˣ) : 𝓀[K𝔭]) =
      𝔭.residueFieldEquivAdicCompletion (K := F) (Ideal.Quotient.mk 𝔭.asIdeal a) := by
    change IsLocalRing.residue 𝒪[K𝔭] (u : 𝒪[K𝔭]) = _
    rw [IsUnit.unit_spec]
    dsimp only [y, K𝔭]
    exact (𝔭.residueFieldEquivAdicCompletion_apply_mk (K := F) a).symm
  rw [hres_u]
  exact quadraticChar_ringEquiv_apply (𝔭.residueFieldEquivAdicCompletion (K := F)) _

private theorem ramified_odd_anti_uniformizer
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E)
    (hodd : (2 : 𝓞 F) ∉ 𝔭.asIdeal) :
    ∃ (Q : HeightOneSpectrum (𝓞 E)) (δ₁ : 𝓞 E) (πF : 𝓞 F),
      Q.asIdeal.LiesOver 𝔭.asIdeal ∧
      Q.asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = Q.asIdeal ^ 2 ∧
      Q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q.asIdeal ∧
      (∀ z : 𝓞 E, RingOfIntegers.mapRingEquiv σ.toRingEquiv z - z ∈ Q.asIdeal) ∧
      δ₁ ∈ Q.asIdeal ∧
      Ideal.span {δ₁} ⊔ Q.asIdeal ^ 2 = Q.asIdeal ∧
      σ (algebraMap (𝓞 E) E δ₁) = -algebraMap (𝓞 E) E δ₁ ∧
      algebraMap (𝓞 E) E δ₁ ≠ 0 ∧
      δ₁ ^ 2 = algebraMap (𝓞 F) (𝓞 E) πF ∧
      𝔭.intValuation πF = WithZero.exp (-1) := by
  classical
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have hover : Q.asIdeal.LiesOver 𝔭.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
  obtain ⟨hcard1, he2, hf1⟩ := ramified_card_and_inertiaDeg hram Q.asIdeal
  have hQ_mem : Q.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨Q.isPrime, hover⟩
  have hfin_eq : IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) = {Q.asIdeal} :=
    Finset.card_eq_one.mp hcard1 |>.elim fun P hP ↦
      by rw [hP] at hQ_mem
         rw [Finset.mem_singleton.mp hQ_mem]
         exact hP
  have hmap : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = Q.asIdeal ^ 2 := by
    rw [map_asIdeal_eq_prod_primesOverFinset F E 𝔭, hfin_eq, Finset.prod_singleton, he2]
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσ_alg : ∀ r : 𝓞 F, σO (algebraMap (𝓞 F) (𝓞 E) r) = algebraMap (𝓞 F) (𝓞 E) r :=
    fun r ↦ FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
      change σ (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
        IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes]
  have hcomap_mem : Q.asIdeal.comap σO.toRingHom ∈
      IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    rw [IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)]
    refine ⟨Q.isPrime.comap _, (Ideal.liesOver_iff _ _).mpr ?_⟩
    ext r
    change r ∈ 𝔭.asIdeal ↔ σO (algebraMap (𝓞 F) (𝓞 E) r) ∈ Q.asIdeal
    rw [hσ_alg]
    exact @Ideal.mem_of_liesOver _ _ _ _ _ Q.asIdeal 𝔭.asIdeal hover r
  rw [hfin_eq, Finset.mem_singleton] at hcomap_mem
  have hσ_modQ : ∀ z : 𝓞 E, σO z - z ∈ Q.asIdeal := fun z ↦ by
    have hbij := residue_algebraMap_bijective_of_inertiaDeg_eq_one 𝔭 Q.asIdeal hf1
    obtain ⟨q, hq⟩ := hbij.2 (Ideal.Quotient.mk Q.asIdeal z)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal),
      IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) (𝓞 E ⧸ Q.asIdeal),
      Ideal.Quotient.algebraMap_eq] at hq
    have hzr : z - algebraMap (𝓞 F) (𝓞 E) r ∈ Q.asIdeal := Ideal.Quotient.eq.mp hq.symm
    have hσzr : σO z - algebraMap (𝓞 F) (𝓞 E) r ∈ Q.asIdeal := by
      rw [← hσ_alg r, ← map_sub]
      change z - algebraMap (𝓞 F) (𝓞 E) r ∈ Q.asIdeal.comap σO.toRingHom
      rwa [hcomap_mem]
    have hrel : σO z - z = (σO z - algebraMap (𝓞 F) (𝓞 E) r) -
        (z - algebraMap (𝓞 F) (𝓞 E) r) := by ring
    rw [hrel]
    exact Q.asIdeal.sub_mem hσzr hzr
  obtain ⟨ϖ, hϖ_val⟩ := Q.intValuation_exists_uniformizer
  have hϖ_mem : ϖ ∈ Q.asIdeal := (Q.intValuation_lt_one_iff_mem ϖ).mp (by rw [hϖ_val]
                                                                          simp)
  have hσϖ_mem : σO ϖ ∈ Q.asIdeal := by
    have hs : σO ϖ = ϖ + (σO ϖ - ϖ) := by ring
    rw [hs]
    exact Q.asIdeal.add_mem hϖ_mem (hσ_modQ ϖ)
  let δ₁ : 𝓞 E := ϖ - σO ϖ
  have hδ₁_mem : δ₁ ∈ Q.asIdeal := Q.asIdeal.sub_mem hϖ_mem hσϖ_mem
  obtain ⟨s₀, _, hs₀⟩ := trace_ringOfIntegers_exists hσ ϖ
  have hs₀_mem : s₀ ∈ 𝔭.asIdeal :=
    (@Ideal.mem_of_liesOver _ _ _ _ _ Q.asIdeal 𝔭.asIdeal hover s₀).mpr
      (hs₀ ▸ Q.asIdeal.add_mem hϖ_mem hσϖ_mem)
  have hsum_sq : ϖ + σO ϖ ∈ Q.asIdeal ^ 2 := by
    rw [← hs₀, ← hmap]
    exact Ideal.mem_map_of_mem _ hs₀_mem
  have h2_not_Q : (2 : 𝓞 E) ∉ Q.asIdeal := by
    rw [← map_ofNat (algebraMap (𝓞 F) (𝓞 E)) 2]
    exact (@Ideal.mem_of_liesOver _ _ _ _ _ Q.asIdeal 𝔭.asIdeal hover 2).not.mp hodd
  have h2ϖ_val : Q.intValuation (2 * ϖ) = WithZero.exp (-1) := by
    rw [map_mul, Q.intValuation_eq_one_iff.mpr h2_not_Q, one_mul, hϖ_val]
  have hδ₁_not_sq : δ₁ ∉ Q.asIdeal ^ 2 := fun hsq ↦ by
    have h2ϖ_sq : 2 * ϖ ∈ Q.asIdeal ^ 2 := by
      rw [show 2 * ϖ = δ₁ + (ϖ + σO ϖ) by dsimp only [δ₁]
                                          ring]
      exact (Q.asIdeal ^ 2).add_mem hsq hsum_sq
    have hle := (Q.intValuation_le_pow_iff_mem (2 * ϖ) 2).mpr h2ϖ_sq
    rw [h2ϖ_val, WithZero.exp_le_exp] at hle
    omega
  have hδ₁_val : Q.intValuation δ₁ = WithZero.exp (-1) :=
    Q.intValuation_eq_exp_neg_one_of_mem_of_notMem_sq hδ₁_mem hδ₁_not_sq
  have hδ₁_ne : δ₁ ≠ 0 := fun h0 ↦ hδ₁_not_sq (h0 ▸ (Q.asIdeal ^ 2).zero_mem)
  have hδ_ne : algebraMap (𝓞 E) E δ₁ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hδ₁_ne
  have hδ₁_coe : algebraMap (𝓞 E) E δ₁ =
      algebraMap (𝓞 E) E ϖ - σ (algebraMap (𝓞 E) E ϖ) := by
    dsimp only [δ₁]
    rw [map_sub]
    rfl
  have hσδ : σ (algebraMap (𝓞 E) E δ₁) = -algebraMap (𝓞 E) E δ₁ := by
    rw [hδ₁_coe, map_sub, cmInvolutive_of_ne_one hσ]
    ring
  have hδ₁_sup : Ideal.span {δ₁} ⊔ Q.asIdeal ^ 2 = Q.asIdeal := by
    let J := Ideal.span {δ₁} ⊔ Q.asIdeal ^ 2
    have hJ_le : J ≤ Q.asIdeal :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hδ₁_mem) (Ideal.pow_le_self two_ne_zero)
    have hJ_ne : J ≠ ⊥ := fun h0 ↦
      hδ₁_ne (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (le_sup_left.trans h0.le)))
    have hprod : (UniqueFactorizationMonoid.normalizedFactors J).prod = J :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ_ne)
    have hsub_Q : (UniqueFactorizationMonoid.normalizedFactors J).toFinset ⊆ {Q.asIdeal} := by
      intro P hP
      rw [Multiset.mem_toFinset] at hP
      have hP_pr : P.IsPrime :=
        Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
      have hQ_le_P : Q.asIdeal ≤ P := hP_pr.le_of_pow_le
        (le_sup_right.trans
          (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)))
      exact Finset.mem_singleton.mpr (Q.isMaximal.eq_of_le hP_pr.ne_top hQ_le_P).symm
    rcases Finset.subset_singleton_iff.mp hsub_Q with hemp | hsing
    · exfalso
      have hJ_top : J = ⊤ := by
        rw [← hprod, Finset.prod_multiset_count, hemp, Finset.prod_empty, Ideal.one_eq_top]
      exact Q.isMaximal.ne_top (eq_top_iff.mpr (hJ_top ▸ hJ_le))
    · let k := (UniqueFactorizationMonoid.normalizedFactors J).count Q.asIdeal
      have hJ_pow : J = Q.asIdeal ^ k := by
        rw [← hprod, Finset.prod_multiset_count, hsing, Finset.prod_singleton]
      have hk0 : k ≠ 0 := fun h0 ↦ Q.isMaximal.ne_top <| by
        rw [h0, pow_zero, Ideal.one_eq_top] at hJ_pow
        exact eq_top_iff.mpr (hJ_pow ▸ hJ_le)
      have hk2 : ¬ 2 ≤ k := fun h2 ↦ hδ₁_not_sq <| by
        have hδ_in_J : δ₁ ∈ J := Submodule.mem_sup_left (Ideal.mem_span_singleton_self δ₁)
        exact Ideal.pow_le_pow_right h2 (hJ_pow ▸ hδ_in_J)
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hJ_pow
      exact hJ_pow
  have hfix_sq : σ (algebraMap (𝓞 E) E (δ₁ ^ 2)) = algebraMap (𝓞 E) E (δ₁ ^ 2) := by
    rw [map_pow, map_pow, hσδ, neg_sq]
  let π_raw : F := toBaseOfFixed hσ hfix_sq
  have hπ_raw : algebraMap F E π_raw = algebraMap (𝓞 E) E (δ₁ ^ 2) :=
    algebraMap_toBaseOfFixed hσ hfix_sq
  obtain ⟨p, hp_m, hp_e⟩ := (δ₁ ^ 2).isIntegral_coe
  have hint_π : IsIntegral ℤ π_raw := ⟨p, hp_m, (algebraMap F E).injective <| by
    rw [map_zero, Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F E),
      show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from RingHom.ext_int _ _,
      hπ_raw]
    exact hp_e⟩
  let πF : 𝓞 F := ⟨π_raw, hint_π⟩
  have hδ₁_sq : δ₁ ^ 2 = algebraMap (𝓞 F) (𝓞 E) πF :=
    FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
      exact hπ_raw.symm
  have hπF_mem : πF ∈ 𝔭.asIdeal :=
    (@Ideal.mem_of_liesOver _ _ _ _ _ Q.asIdeal 𝔭.asIdeal hover πF).mpr
      (by rw [← hδ₁_sq, sq]
          exact Q.asIdeal.mul_mem_left _ hδ₁_mem)
  have hπF_not_sq : πF ∉ 𝔭.asIdeal ^ 2 := fun hsq ↦ by
    have hmap_sq : algebraMap (𝓞 F) (𝓞 E) πF ∈ Q.asIdeal ^ 4 := by
      have hm : algebraMap (𝓞 F) (𝓞 E) πF ∈
          Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (𝔭.asIdeal ^ 2) := Ideal.mem_map_of_mem _ hsq
      rwa [Ideal.map_pow, hmap, ← pow_mul] at hm
    rw [← hδ₁_sq] at hmap_sq
    have hle := (Q.intValuation_le_pow_iff_mem (δ₁ ^ 2) 4).mpr hmap_sq
    rw [map_pow, hδ₁_val, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hle
    simp only [smul_neg, nsmul_eq_mul] at hle
    omega
  exact ⟨Q, δ₁, πF, hover, hf1, hmap, hcomap_mem, hσ_modQ, hδ₁_mem, hδ₁_sup, hσδ, hδ_ne,
    hδ₁_sq, 𝔭.intValuation_eq_exp_neg_one_of_mem_of_notMem_sq hπF_mem hπF_not_sq⟩

private theorem ramified_linearIndependent_of_quotient_basis
    {E V : Type*} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {L' : Submodule (𝓞 E) V} (Q : HeightOneSpectrum (𝓞 E)) {m : ℕ} (g : Fin m → ↥L')
    (hli_mod : let _instM : Module (𝓞 E ⧸ Q.asIdeal) (↥L' ⧸ (Q.asIdeal • L').comap L'.subtype) :=
        moduleQuotientIdealSmul Q.asIdeal L'
      LinearIndependent (𝓞 E ⧸ Q.asIdeal)
        (fun i ↦ Submodule.Quotient.mk (p := (Q.asIdeal • L').comap L'.subtype) (g i))) :
    LinearIndependent E (fun i : Fin m ↦ (g i).1) := by
  classical
  let kQ := 𝓞 E ⧸ Q.asIdeal
  let pQ := (Q.asIdeal • L').comap L'.subtype
  let _ : Module kQ (↥L' ⧸ pQ) := moduleQuotientIdealSmul Q.asIdeal L'
  rw [Fintype.linearIndependent_iff]
  intro c hc_sum i₀
  by_contra hci₀
  let S_nz : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  obtain ⟨i_max, hi_mem, hi_max⟩ := Finset.exists_max_image S_nz (fun i ↦ Q.valuation E (c i))
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hci₀⟩⟩
  have hc_max : c i_max ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  let q : Fin m → E := fun i ↦ c i / c i_max
  have hq_le : ∀ i : Fin m, Q.valuation E (q i) ≤ 1 := fun i ↦ by
    by_cases hci : c i = 0
    · simp [q, hci]
    · rw [map_div₀]
      exact div_le_one_of_le₀ (hi_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) zero_le
  choose a s hs using fun i : Fin m ↦ Q.exists_primeCompl_mul_eq_of_integer (q i) (hq_le i)
  let S_prod : 𝓞 E := ∏ j : Fin m, (s j : 𝓞 E)
  have hS_not_Q : S_prod ∉ Q.asIdeal := Q.asIdeal.primeCompl.prod_mem fun j _ ↦ (s j).2
  let r : Fin m → 𝓞 E := fun i ↦ (∏ j ∈ Finset.univ.erase i, (s j : 𝓞 E)) * a i
  have hr_eq : ∀ i : Fin m,
      algebraMap (𝓞 E) E (r i) = algebraMap (𝓞 E) E S_prod * q i := fun i ↦ by
    dsimp only [r, S_prod]
    rw [map_mul, ← hs i, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ algebraMap (𝓞 E) E (s j : 𝓞 E))
        (Finset.mem_univ i)]
    ring
  have hr_max : r i_max = S_prod := FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [hr_eq i_max, show q i_max = 1 from div_self hc_max, mul_one]
  have hsum_L' : ∑ i : Fin m, r i • g i = 0 := Subtype.ext <| by
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    have hsc : (algebraMap (𝓞 E) E S_prod / c i_max) • ∑ i : Fin m, c i • (g i).1 = 0 := by
      rw [hc_sum, smul_zero]
    rw [Finset.smul_sum] at hsc
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsc
    rw [SetLike.val_smul, ← algebraMap_smul E (r i), hr_eq i, smul_smul]
    congr 1
    dsimp only [q]
    ring
  have hmk0 : (Submodule.mkQ pQ) (∑ i : Fin m, r i • g i) = 0 := by rw [hsum_L', map_zero]
  rw [map_sum] at hmk0
  have hsum_mod : ∑ i : Fin m,
      Ideal.Quotient.mk Q.asIdeal (r i) • Submodule.Quotient.mk (p := pQ) (g i) = 0 := hmk0
  have hri0 := Fintype.linearIndependent_iff.mp hli_mod
    (fun i ↦ Ideal.Quotient.mk Q.asIdeal (r i)) hsum_mod i_max
  exact hS_not_Q (hr_max ▸ Ideal.Quotient.eq_zero_iff_mem.mp hri0)

/-- **Odd Ramified Prime Norm-One Coset Count Outside `T`**: at any odd ramified prime
`𝔭 ∈ ramifiedSupport F E` (`𝔭 ∉ T`, `(2 : 𝓞 F) ∉ 𝔭.asIdeal`), the number of unit-norm congruence
cosets in `L' / (𝔭 𝓞_E · L')` equals `N(𝔭)^(2n - 1) * localCongruenceFactor hσ H T n 𝔭`. -/
theorem natCard_unitNormCosets_prime_of_ramified
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L')
    (hqsd : IsQuasiUnimodular H T L') {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hT : 𝔭 ∉ T) (hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E)
    (hodd : (2 : 𝓞 F) ∉ 𝔭.asIdeal) :
    ((Nat.card {c : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (2 * n - 1) * localCongruenceFactor hσ H T n 𝔭 := by
  classical
  have hint := ((isQuasiUnimodular_def H T L').mp hqsd).1
  obtain ⟨Q, δ₁, πF, hover, hf1, hmap, hcomap, hσ_modQ, hδ₁_mem, hδ₁_sup, hσδ, hδ_ne,
    hδ₁_sq, hπF_val⟩ := ramified_odd_anti_uniformizer hσ hram hodd
  have _ : Q.asIdeal.LiesOver 𝔭.asIdeal := hover
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let kp := 𝓞 F ⧸ 𝔭.asIdeal
  let kQ := 𝓞 E ⧸ Q.asIdeal
  let _ : Field kp := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field kQ := Ideal.Quotient.field Q.asIdeal
  have : Finite kp := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite kQ := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  let _ : Fintype kp := Fintype.ofFinite kp
  let eRes : kp ≃+* kQ :=
    RingEquiv.ofBijective (algebraMap kp kQ)
      (residue_algebraMap_bijective_of_inertiaDeg_eq_one 𝔭 Q.asIdeal hf1)
  have heRes_mk : ∀ a : 𝓞 F, eRes (Ideal.Quotient.mk 𝔭.asIdeal a) =
      Ideal.Quotient.mk Q.asIdeal (algebraMap (𝓞 F) (𝓞 E) a) := fun a ↦ by
    change algebraMap kp kQ (Ideal.Quotient.mk 𝔭.asIdeal a) = _
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (𝓞 F) kp kQ,
      IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) kQ, Ideal.Quotient.algebraMap_eq]
  let pI := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype
  let pQ := (Q.asIdeal • L').comap L'.subtype
  have hpI_le_pQ : pI ≤ pQ := fun x hx ↦ by
    change x.1 ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L' at hx
    rw [hmap] at hx
    exact Submodule.smul_mono_left (Ideal.pow_le_self two_ne_zero) hx
  let W := ↥L' ⧸ pI
  let WQ := ↥L' ⧸ pQ
  let _ : Module (𝓞 E ⧸ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal) W :=
    moduleQuotientIdealSmul _ L'
  let _ : Module kp W :=
    Module.compHom W (algebraMap kp (𝓞 E ⧸ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal))
  let _ : Module kQ WQ := moduleQuotientIdealSmul Q.asIdeal L'
  have hkp_smul_mk : ∀ (a : 𝓞 F) (x : ↥L'),
      (Ideal.Quotient.mk 𝔭.asIdeal a : kp) • Submodule.Quotient.mk (p := pI) x =
        Submodule.Quotient.mk (p := pI) (algebraMap (𝓞 F) (𝓞 E) a • x) := fun _ _ ↦ rfl
  have hcardW : Nat.card W = (Ideal.absNorm 𝔭.asIdeal) ^ (2 * n) :=
    natCard_quotient_prime_smul_eq 𝔭 hn hfull
  have hq1 : 1 < Ideal.absNorm 𝔭.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [hcardW]
                                                    positivity)
  have : Finite WQ := Finite.of_surjective _ (Submodule.factor_surjective hpI_le_pQ)
  have : FiniteDimensional kp W := Module.Finite.of_finite
  have : FiniteDimensional kQ WQ := Module.Finite.of_finite
  have hdimW : Module.finrank kp W = 2 * n := by
    have hm := Module.natCard_eq_pow_finrank (K := kp) (V := W)
    rw [hcardW, ← Ideal.absNorm_eq_natCard 𝔭.asIdeal] at hm
    exact (Nat.pow_right_injective hq1 hm).symm
  let m := Module.finrank kQ WQ
  let bWQ : Module.Basis (Fin m) kQ WQ := Module.finBasis kQ WQ
  choose g hg using fun i : Fin m ↦ Submodule.Quotient.mk_surjective _ (bWQ i)
  -- Surjectivity of `Φ : (Fin m → kp) × (Fin m → kp) →ₗ[kp] W`
  let Φ : ((Fin m → kp) × (Fin m → kp)) →ₗ[kp] W :=
    (Fintype.linearCombination kp fun i : Fin m ↦ Submodule.Quotient.mk (p := pI) (g i)).coprod
      (Fintype.linearCombination kp fun i : Fin m ↦ Submodule.Quotient.mk (p := pI) (δ₁ • g i))
  have hexp_modQ : ∀ x : ↥L', ∃ a : Fin m → 𝓞 F,
      (x - ∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (a i) • g i).1 ∈ Q.asIdeal • L' := fun x ↦ by
    choose a ha using fun i : Fin m ↦
      Ideal.Quotient.mk_surjective (eRes.symm (bWQ.repr (Submodule.Quotient.mk (p := pQ) x) i))
    refine ⟨a, (Submodule.Quotient.eq pQ).mp ?_⟩
    rw [← bWQ.sum_repr (Submodule.Quotient.mk (p := pQ) x)]
    change ∑ i : Fin m, bWQ.repr (Submodule.Quotient.mk (p := pQ) x) i • bWQ i =
      (Submodule.mkQ pQ) (∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (a i) • g i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hai : bWQ.repr (Submodule.Quotient.mk (p := pQ) x) i =
        Ideal.Quotient.mk Q.asIdeal (algebraMap (𝓞 F) (𝓞 E) (a i)) := by
      rw [← heRes_mk, ha i, eRes.apply_symm_apply]
    rw [hai, ← hg i]
    rfl
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hQ_in_range : ∀ y : V, (hy : y ∈ Q.asIdeal • L') →
        Submodule.Quotient.mk (p := pI) ⟨y, Submodule.smul_le.mpr
          (fun _ _ _ hv ↦ L'.smul_mem _ hv) hy⟩ ∈ LinearMap.range Φ := by
      intro y hy
      have hsup_smul : Q.asIdeal • L' = Ideal.span {δ₁} • L' ⊔ (Q.asIdeal ^ 2) • L' := by
        rw [← Submodule.sup_smul, hδ₁_sup]
      rw [hsup_smul, Submodule.mem_sup] at hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
      have hy₁L : y₁ ∈ L' := Submodule.smul_le.mpr (fun _ _ _ hv ↦ L'.smul_mem _ hv) hy₁
      have hy₂L : y₂ ∈ L' := Submodule.smul_le.mpr (fun _ _ _ hv ↦ L'.smul_mem _ hv) hy₂
      have hy₂0 : Submodule.Quotient.mk (p := pI) ⟨y₂, hy₂L⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero pI).mpr (by dsimp only [pI]
                                                   rwa [hmap])
      have hsplit_mk : Submodule.Quotient.mk (p := pI) ⟨y₁ + y₂, L'.add_mem hy₁L hy₂L⟩ =
          Submodule.Quotient.mk (p := pI) ⟨y₁, hy₁L⟩ +
            Submodule.Quotient.mk (p := pI) ⟨y₂, hy₂L⟩ := rfl
      rw [hsplit_mk, hy₂0, add_zero]
      have hspan_mem : ∃ hy₁' : y₁ ∈ L',
          Submodule.Quotient.mk (p := pI) ⟨y₁, hy₁'⟩ ∈ LinearMap.range Φ := by
        refine Submodule.smul_induction_on hy₁ (fun r hr w hw ↦ ?_)
          fun u₁ u₂ ⟨hu₁L, ih₁⟩ ⟨hu₂L, ih₂⟩ ↦
            ⟨L'.add_mem hu₁L hu₂L, (LinearMap.range Φ).add_mem ih₁ ih₂⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
        refine ⟨L'.smul_mem (c * δ₁) hw, ?_⟩
        obtain ⟨b, hb⟩ := hexp_modQ ⟨c • w, L'.smul_mem c hw⟩
        refine ⟨(0, fun i ↦ Ideal.Quotient.mk 𝔭.asIdeal (b i)), ?_⟩
        dsimp only [Φ, LinearMap.coprod_apply]
        rw [map_zero, zero_add, Fintype.linearCombination_apply]
        have hsum_mk : ∑ i : Fin m, (Ideal.Quotient.mk 𝔭.asIdeal (b i) : kp) •
            Submodule.Quotient.mk (p := pI) (δ₁ • g i) =
            (Submodule.mkQ pI) (∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (b i) • (δ₁ • g i)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hkp_smul_mk (b i) (δ₁ • g i)
        rw [hsum_mk]
        refine (Submodule.Quotient.eq pI).mpr ?_
        dsimp only [pI]
        rw [hmap, Submodule.mem_comap, Submodule.coe_subtype]
        have hrel : (∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (b i) • (δ₁ • g i) -
            ⟨(c * δ₁) • w, L'.smul_mem (c * δ₁) hw⟩).1 =
            -(δ₁ • (⟨c • w, L'.smul_mem c hw⟩ -
              ∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (b i) • g i).1) := by
          simp only [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul]
          rw [mul_comm c δ₁, mul_smul, smul_sub, Finset.smul_sum, neg_sub]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
        rw [hrel]
        refine neg_mem ?_
        have hδ_in : δ₁ • (⟨c • w, L'.smul_mem c hw⟩ -
            ∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (b i) • g i).1 ∈
            Q.asIdeal • (Q.asIdeal • L') := Submodule.smul_mem_smul hδ₁_mem hb
        rwa [← Submodule.smul_assoc, show Q.asIdeal • Q.asIdeal = Q.asIdeal ^ 2 from (sq _).symm]
          at hδ_in
      obtain ⟨_, hmem_r⟩ := hspan_mem
      exact hmem_r
    intro q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha⟩ := hexp_modQ x
    have hx_Range1 : Submodule.Quotient.mk (p := pI)
        (∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (a i) • g i) ∈ LinearMap.range Φ := by
      refine ⟨(fun i ↦ Ideal.Quotient.mk 𝔭.asIdeal (a i), 0), ?_⟩
      dsimp only [Φ, LinearMap.coprod_apply]
      rw [map_zero, add_zero, Fintype.linearCombination_apply]
      change ∑ i : Fin m, _ = (Submodule.mkQ pI) _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hkp_smul_mk (a i) (g i)
    have hx_Range2 := hQ_in_range _ ha
    have hsum_q : Submodule.Quotient.mk (p := pI) x =
        Submodule.Quotient.mk (p := pI) (∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (a i) • g i) +
          Submodule.Quotient.mk (p := pI) ⟨(x - ∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (a i) • g i).1,
            (x - ∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (a i) • g i).2⟩ := by
      change (Submodule.mkQ pI) x = (Submodule.mkQ pI) _ + (Submodule.mkQ pI) (x - _)
      rw [← map_add, add_sub_cancel]
    rw [hsum_q]
    exact (LinearMap.range Φ).add_mem hx_Range1 hx_Range2
  have hn_le_m : n ≤ m := by
    have hle := LinearMap.finrank_range_le Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, hdimW,
      Module.finrank_prod, Module.finrank_fin_fun] at hle
    omega
  have hg_li : LinearIndependent E (fun i : Fin m ↦ (g i).1) :=
    ramified_linearIndependent_of_quotient_basis Q g
      (by simpa only [hg] using bWQ.linearIndependent)
  have hm_le_n : m ≤ n := by
    have hle := hg_li.fintype_card_le_finrank
    rwa [Fintype.card_fin, hn] at hle
  have hm_eq : m = n := le_antisymm hm_le_n hn_le_m
  let e : Fin n → ↥L' := fun i ↦ g (Fin.cast hm_eq.symm i)
  have he_li : LinearIndependent E (fun i : Fin n ↦ (e i).1) :=
    hg_li.comp (Fin.cast hm_eq.symm) (Fin.cast_injective hm_eq.symm)
  let _ : NeZero n := ⟨by omega⟩
  let bE : Module.Basis (Fin n) E V :=
    basisOfLinearIndependentOfCardEqFinrank he_li (by rw [Fintype.card_fin, hn])
  have hbE_apply : ∀ i : Fin n, bE i = (e i).1 := fun i ↦ by
    simp [bE]
  let Ψ : ((Fin n → kp) × (Fin n → kp)) →ₗ[kp] W :=
    (Fintype.linearCombination kp fun i : Fin n ↦ Submodule.Quotient.mk (p := pI) (e i)).coprod
      (Fintype.linearCombination kp fun i : Fin n ↦ Submodule.Quotient.mk (p := pI) (δ₁ • e i))
  have hΨ_surj : Function.Surjective Ψ := fun w ↦ by
    obtain ⟨⟨u, v⟩, rfl⟩ := hΦ_surj w
    let ec : Fin n ≃ Fin m := (Fin.castOrderIso hm_eq.symm).toEquiv
    refine ⟨(fun i ↦ u (ec i), fun i ↦ v (ec i)), ?_⟩
    dsimp only [Ψ, Φ, LinearMap.coprod_apply, Fintype.linearCombination_apply, e]
    exact congrArg₂ (· + ·)
      (ec.sum_comp fun j ↦ u j • Submodule.Quotient.mk (p := pI) (g j))
      (ec.sum_comp fun j ↦ v j • Submodule.Quotient.mk (p := pI) (δ₁ • g j))
  have hdim_dom : Module.finrank kp ((Fin n → kp) × (Fin n → kp)) = Module.finrank kp W := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hdimW]
    omega
  let eΨ : ((Fin n → kp) × (Fin n → kp)) ≃ₗ[kp] W :=
    LinearEquiv.ofBijective Ψ
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dom).mpr hΨ_surj, hΨ_surj⟩
  -- Reduced symmetric matrix `Abar` on `Fin n → kp`
  let Abar : Matrix (Fin n) (Fin n) kp :=
    Matrix.of fun i j ↦ eRes.symm (Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e i) (e j)))
  have hAbar_symm : Abar.IsSymm := Matrix.ext fun i j ↦ by
    dsimp only [Matrix.transpose_apply, Abar, Matrix.of_apply]
    congr 1
    rw [← inertIntForm_symm hint (e i) (e j)]
    exact Ideal.Quotient.eq.mpr (hσ_modQ _)
  have hexp_e : ∀ y : ↥L', ∃ c : Fin n → 𝓞 F,
      (y - ∑ j : Fin n, algebraMap (𝓞 F) (𝓞 E) (c j) • e j).1 ∈ Q.asIdeal • L' := fun y ↦ by
    obtain ⟨c₀, hc₀⟩ := hexp_modQ y
    refine ⟨fun j ↦ c₀ (Fin.cast hm_eq.symm j), ?_⟩
    have hsum_eq : (∑ j : Fin n, algebraMap (𝓞 F) (𝓞 E) (c₀ (Fin.cast hm_eq.symm j)) • e j) =
        ∑ i : Fin m, algebraMap (𝓞 F) (𝓞 E) (c₀ i) • g i :=
      (Fin.castOrderIso hm_eq.symm).toEquiv.sum_comp
        (fun i ↦ algebraMap (𝓞 F) (𝓞 E) (c₀ i) • g i)
    rwa [hsum_eq]
  have hAbar_det_ne : Abar.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨u, hu0, hAu⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Abar)).mpr hdet0
    choose a ha using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (u i)
    let x₀ : ↥L' := ∑ i : Fin n, algebraMap (𝓞 F) (𝓞 E) (a i) • (δ₁ • e i)
    have hx₀_mk : eΨ (0, u) = Submodule.Quotient.mk (p := pI) x₀ := by
      change Ψ (0, u) = _
      dsimp only [Ψ, LinearMap.coprod_apply]
      rw [map_zero, zero_add, Fintype.linearCombination_apply]
      change _ = (Submodule.mkQ pI) x₀
      dsimp only [x₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ha i]
      exact hkp_smul_mk (a i) (δ₁ • e i)
    have hx₀_not_pI : x₀.1 ∉ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L' := fun hmem ↦ by
      have h0 : eΨ (0, u) = 0 := hx₀_mk.trans ((Submodule.Quotient.mk_eq_zero pI).mpr hmem)
      exact hu0 (Prod.mk.inj (eΨ.injective (h0.trans (map_zero eΨ).symm))).2
    have hx₀_in_Q : x₀.1 ∈ Q.asIdeal • L' := by
      dsimp only [x₀]
      rw [Submodule.coe_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      change (algebraMap (𝓞 F) (𝓞 E) (a i) • (δ₁ • (e i).1)) ∈ Q.asIdeal • L'
      rw [smul_comm]
      exact Submodule.smul_mem_smul hδ₁_mem (L'.smul_mem _ (e i).2)
    have hform_ej : ∀ j : Fin n, inertIntForm hint x₀ (e j) ∈ Q.asIdeal ^ 2 := fun j ↦ by
      let y₁ : ↥L' := ∑ i : Fin n, algebraMap (𝓞 F) (𝓞 E) (a i) • e i
      have hx₀_eq : x₀ = δ₁ • y₁ := by
        dsimp only [x₀, y₁]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ δ₁ (e i)
      have hy₁_ej : inertIntForm hint y₁ (e j) ∈ Q.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply eRes.symm.injective
        rw [map_zero]
        have hAu_j : (Abar *ᵥ u) j = 0 := congrFun hAu j
        rw [← hAu_j]
        dsimp only [y₁]
        rw [inertIntForm_sum_left, map_sum, map_sum]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym_ij : Abar j i = Abar i j := congrFun (congrFun hAbar_symm i) j
        rw [inertIntForm_smul_left, map_mul, map_mul, ← heRes_mk, eRes.symm_apply_apply, ha i,
          hsym_ij, mul_comm]
        rfl
      rw [hx₀_eq, inertIntForm_smul_left, sq]
      exact Ideal.mul_mem_mul hδ₁_mem hy₁_ej
    have hall_form : ∀ y : ↥L',
        inertIntForm hint x₀ y ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal := fun y ↦ by
      rw [hmap]
      obtain ⟨c, hc⟩ := hexp_e y
      let y₀ : ↥L' := ∑ j : Fin n, algebraMap (𝓞 F) (𝓞 E) (c j) • e j
      have hz_form : inertIntForm hint x₀ (y - y₀) ∈ Q.asIdeal ^ 2 := by
        have hx₀_all : ∀ u : ↥L', inertIntForm hint x₀ u ∈ Q.asIdeal := fun u ↦ by
          have hm := inertIntForm_mem_mul_of_mem_smul_left hint (K := ⊤) (y := u) hx₀_in_Q
            (fun _ ↦ Submodule.mem_top)
          rwa [← Ideal.one_eq_top, mul_one] at hm
        rw [sq]
        exact inertIntForm_mem_mul_of_mem_smul_right hint (J := Q.asIdeal) (K := Q.asIdeal)
          (x := x₀) (fun r hr ↦ by
            change r ∈ Q.asIdeal.comap σO.toRingHom
            rwa [hcomap])
          hx₀_all hc
      have hy₀_form : inertIntForm hint x₀ y₀ ∈ Q.asIdeal ^ 2 := by
        dsimp only [y₀]
        rw [inertIntForm_sum_right]
        refine (Q.asIdeal ^ 2).sum_mem fun j _ ↦ ?_
        rw [inertIntForm_smul_right]
        exact (Q.asIdeal ^ 2).mul_mem_left _ (hform_ej j)
      have hsplit_y : inertIntForm hint x₀ y =
          inertIntForm hint x₀ (y - y₀) + inertIntForm hint x₀ y₀ := by
        rw [← inertIntForm_add_right, sub_add_cancel]
      rw [hsplit_y]
      exact (Q.asIdeal ^ 2).add_mem hz_form hy₀_form
    exact hx₀_not_pI (mem_prime_smul_of_forall_inertIntForm_mem hfull hqsd hT x₀ hall_form)
  -- Identify `Abar.det` with `mk_𝔭 d_O` where `algebraMap (𝓞 F) F d_O = cmGramDet H hσ bE`
  let GO : Matrix (Fin n) (Fin n) (𝓞 E) := Matrix.of fun i j ↦ inertIntForm hint (e i) (e j)
  have hGO_map : (algebraMap (𝓞 E) E).mapMatrix GO = cmGramMatrix H bE := Matrix.ext fun i j ↦ by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, GO, Matrix.of_apply,
      algebraMap_inertIntForm, cmGramMatrix_apply, hbE_apply]
  have hGO_det : algebraMap F E (cmGramDet H hσ bE : F) = algebraMap (𝓞 E) E GO.det := by
    rw [algebraMap_cmGramDet, ← hGO_map, ← RingHom.map_det]
  obtain ⟨p_det, hp_det_m, hp_det_e⟩ := GO.det.isIntegral_coe
  have hint_det : IsIntegral ℤ (cmGramDet H hσ bE : F) :=
    ⟨p_det, hp_det_m, (algebraMap F E).injective <| by
      rw [map_zero, Polynomial.hom_eval₂ p_det (algebraMap ℤ F) (algebraMap F E),
        show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from RingHom.ext_int _ _,
        hGO_det]
      exact hp_det_e⟩
  let dO : 𝓞 F := ⟨(cmGramDet H hσ bE : F), hint_det⟩
  have hdO_F : algebraMap (𝓞 F) F dO = (cmGramDet H hσ bE : F) := rfl
  have hdO_OE : algebraMap (𝓞 F) (𝓞 E) dO = GO.det :=
    FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E,
        hdO_F, hGO_det]
  have hAbar_det_eq : Abar.det = Ideal.Quotient.mk 𝔭.asIdeal dO := by
    apply eRes.injective
    have hmat : eRes.toRingHom.mapMatrix Abar = (Ideal.Quotient.mk Q.asIdeal).mapMatrix GO :=
      Matrix.ext fun i j ↦ by
        dsimp only [RingHom.mapMatrix_apply, Matrix.map_apply, Abar, GO, Matrix.of_apply]
        exact eRes.apply_symm_apply _
    rw [heRes_mk, hdO_OE]
    change eRes.toRingHom Abar.det = (Ideal.Quotient.mk Q.asIdeal) GO.det
    rw [RingHom.map_det, hmat, ← RingHom.map_det]
  have hdO_not_p : dO ∉ 𝔭.asIdeal := fun hm_dO ↦
    hAbar_det_ne (hAbar_det_eq.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm_dO))
  -- Evaluate unit-norm predicate on `eΨ (u, v)`
  have hpred_uv : ∀ p : (Fin n → kp) × (Fin n → kp),
      (∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧
        H.quadFForm ((eΨ p).out.1) = algebraMap (𝓞 F) F t) ↔
        p.1 ⬝ᵥ (Abar *ᵥ p.1) = 1 := by
    rintro ⟨u, v⟩
    choose a ha using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (u i)
    choose b hb using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (v i)
    let x₁ : ↥L' := ∑ i : Fin n, algebraMap (𝓞 F) (𝓞 E) (a i) • e i
    let y₂ : ↥L' := ∑ i : Fin n, algebraMap (𝓞 F) (𝓞 E) (b i) • e i
    have heΨ_eq : eΨ (u, v) = Submodule.Quotient.mk (p := pI) (x₁ + δ₁ • y₂) := by
      change Ψ (u, v) = (Submodule.mkQ pI) x₁ + (Submodule.mkQ pI) (δ₁ • y₂)
      dsimp only [Ψ, LinearMap.coprod_apply, Fintype.linearCombination_apply, x₁, y₂]
      congr 1
      · rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ha i]
        exact hkp_smul_mk (a i) (e i)
      · rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hb i, smul_comm δ₁]
        exact hkp_smul_mk (b i) (δ₁ • e i)
    rw [heΨ_eq, unitNormCoset_iff_inertIntQuad hσ hint 𝔭.asIdeal (x₁ + δ₁ • y₂)]
    suffices hquad_eq : Ideal.Quotient.mk 𝔭.asIdeal (inertIntQuad hσ hint (x₁ + δ₁ • y₂)) =
        u ⬝ᵥ (Abar *ᵥ u) by
      rw [← hquad_eq, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔭.asIdeal), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
    apply eRes.injective
    rw [heRes_mk, ← inertIntForm_self_eq_algebraMap_inertIntQuad hσ hint (x₁ + δ₁ • y₂),
      inertIntForm_add_left, inertIntForm_add_right, inertIntForm_add_right,
      inertIntForm_smul_left, inertIntForm_smul_left, inertIntForm_smul_right]
    have hσδ₁_mem : σO δ₁ ∈ Q.asIdeal := by
      have hs : σO δ₁ = δ₁ + (σO δ₁ - δ₁) := by ring
      rw [hs]
      exact Q.asIdeal.add_mem hδ₁_mem (hσ_modQ δ₁)
    have h0_δ₁ : Ideal.Quotient.mk Q.asIdeal δ₁ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hδ₁_mem
    have h0_σδ₁ :
        Ideal.Quotient.mk Q.asIdeal (RingOfIntegers.mapRingEquiv σ.toRingEquiv δ₁) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hσδ₁_mem
    simp only [map_add, map_mul, h0_δ₁, h0_σδ₁, zero_mul, add_zero]
    dsimp only [x₁]
    rw [inertIntForm_sum_left, map_sum, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inertIntForm_sum_right, map_sum, Matrix.mulVec, dotProduct, map_mul, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hσ_ai : σO (algebraMap (𝓞 F) (𝓞 E) (a j)) = algebraMap (𝓞 F) (𝓞 E) (a j) :=
      FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
        change σ (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) (a j))) = _
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes]
    rw [inertIntForm_smul_left, inertIntForm_smul_right, hσ_ai, map_mul, map_mul, map_mul,
      ← heRes_mk, ← heRes_mk, ha i, ha j]
    dsimp only [Abar, Matrix.of_apply]
    rw [eRes.apply_symm_apply]
    ring
  have hbij_uv : {c : W //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} ≃
      {u : Fin n → kp // u ⬝ᵥ (Abar *ᵥ u) = 1} × (Fin n → kp) :=
    { toFun := fun ⟨c, hc⟩ ↦
        (⟨(eΨ.symm c).1, (hpred_uv (eΨ.symm c)).mp (by rw [eΨ.apply_symm_apply]
                                                       exact hc)⟩,
          (eΨ.symm c).2)
      invFun := fun ⟨⟨u, hu⟩, v⟩ ↦ ⟨eΨ (u, v), (hpred_uv (u, v)).mpr hu⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨⟨u, _⟩, v⟩ ↦ Prod.ext (Subtype.ext (by simp)) (by simp) }
  have hcard_prod : (Nat.card {c : W //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℤ) =
      (#{u : Fin n → kp | u ⬝ᵥ (Abar *ᵥ u) = 1} : ℤ) *
        (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ n := by
    have hcard_kp : Fintype.card kp = Ideal.absNorm 𝔭.asIdeal := by
      rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    have hcard_sub : Nat.card {u : Fin n → kp // u ⬝ᵥ (Abar *ᵥ u) = 1} =
        #{u : Fin n → kp | u ⬝ᵥ (Abar *ᵥ u) = 1} := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (Finset.univ.filter fun u : Fin n → kp ↦ u ⬝ᵥ (Abar *ᵥ u) = 1)]
      intro u
      simp
    rw [Nat.card_congr hbij_uv, Nat.card_prod, hcard_sub, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, hcard_kp, Nat.cast_mul, Nat.cast_pow]
  -- Bridge Hilbert symbols to `quadraticChar kp`
  have hchar2 : ringChar kp ≠ 2 := fun h2 ↦ hodd <| by
    have h0 : ((2 : ℕ) : kp) = 0 := h2 ▸ CharP.cast_eq_zero kp (ringChar kp)
    dsimp only [kp] at h0
    rw [Nat.cast_ofNat, ← map_ofNat (Ideal.Quotient.mk 𝔭.asIdeal) 2] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hπF_ne0 : algebraMap (𝓞 F) F πF ≠ 0 := fun h0 ↦ pow_ne_zero 2 hδ_ne <| by
    rw [← map_pow, hδ₁_sq, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E, h0, map_zero]
  let πU : Fˣ := Units.mk0 (algebraMap (𝓞 F) F πF) hπF_ne0
  have hδ_sq_F : (algebraMap (𝓞 E) E δ₁) ^ 2 = algebraMap F E (πU : F) := by
    dsimp only [πU]
    rw [Units.val_mk0, ← map_pow, hδ₁_sq, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E]
  have hsign_minus1 : ((cmMinusOneLocalSign F E hσ 𝔭 : ℤˣ) : ℤ) = quadraticChar kp (-1) := by
    have hm1_not_p : (-1 : 𝓞 F) ∉ 𝔭.asIdeal := fun hm1 ↦
      𝔭.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hm1 isUnit_one.neg)
    rw [cmMinusOneLocalSign_def, hilbertSymbol_cmDiscrUnit_eq hσ (-1) hδ_ne hσδ hδ_sq_F]
    have hmap_m1 : (-1 : (𝔭.adicCompletion F)ˣ) =
        Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (-1 : Fˣ) := by
      ext
      simp
    rw [hmap_m1, hilbertSymbol_int_unit_uniformizer_eq_quadraticChar hodd hπF_val hm1_not_p
      (-1 : Fˣ) πU (by simp) rfl, map_neg (Ideal.Quotient.mk 𝔭.asIdeal),
      map_one (Ideal.Quotient.mk 𝔭.asIdeal)]
  have hsign_det : ((cmSpaceLocalInv H hσ 𝔭 : ℤˣ) : ℤ) = quadraticChar kp Abar.det := by
    rw [cmSpaceLocalInv_eq_of_basis H hσ bE 𝔭,
      hilbertSymbol_cmDiscrUnit_eq hσ _ hδ_ne hσδ hδ_sq_F,
      hilbertSymbol_int_unit_uniformizer_eq_quadraticChar hodd hπF_val hdO_not_p
        (cmGramDet H hσ bE) πU hdO_F.symm rfl, hAbar_det_eq]
  have hsign_comb : ∀ r : ℕ,
      quadraticChar kp ((-1) ^ r * Abar.det) =
        (cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ r * (cmSpaceLocalInv H hσ 𝔭 : ℤ) := fun r ↦ by
    rw [map_mul, map_pow, ← hsign_minus1, ← hsign_det]
  have hcard_kp_eq : Fintype.card kp = Ideal.absNorm 𝔭.asIdeal := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
  have hq_pos : (Ideal.absNorm 𝔭.asIdeal : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : Ideal.absNorm 𝔭.asIdeal ≠ 0)
  rw [localCongruenceFactor_of_ramified hσ H n hT hram]
  dsimp only
  rcases Nat.even_or_odd n with heven | ⟨m₀, rfl⟩
  · obtain ⟨k, hk⟩ := heven
    have : 1 ≤ k := by omega
    let m₀ := k - 1
    have hn_eq : n = 2 * m₀ + 2 := by omega
    have hdiv_eq : n / 2 = m₀ + 1 := by omega
    have hquad_cnt := hAbar_symm.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two
      hchar2 hAbar_det_ne (m := m₀) (by rw [Fintype.card_fin]
                                        exact hn_eq) 1
    rw [ite_eq_right (one_ne_zero : (1 : kp) ≠ 0), hcard_kp_eq, hsign_comb (m₀ + 1)] at hquad_cnt
    rw [hquad_cnt] at hcard_prod
    have hQ_cast : ((Nat.card {c : W //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
        ((((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * m₀ + 1) +
          ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ (m₀ + 1) * (cmSpaceLocalInv H hσ 𝔭 : ℤ)) *
            (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ m₀ * (-1)) *
          (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ n : ℤ) : ℚ) := by exact_mod_cast hcard_prod
    rw [ite_eq_left ⟨k, hk⟩, hQ_cast, hdiv_eq]
    have hqm : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (m₀ + 1)) ≠ 0 := pow_ne_zero (m₀ + 1) hq_pos
    have hexp1 : 2 * n - 1 = (2 * m₀ + 1) + n := by omega
    have hexp2 : (2 * m₀ + 1) + n = (m₀ + n) + (m₀ + 1) := by omega
    push_cast
    rw [hexp1, pow_add, hexp2, pow_add]
    field_simp [hqm]
    ring
  · have hnot_even : ¬ Even (2 * m₀ + 1) := Nat.not_even_iff_odd.mpr ⟨m₀, rfl⟩
    have hdiv1 : (2 * m₀ + 1) / 2 = m₀ := by omega
    have hdiv2 : (2 * m₀ + 1 - 1) / 2 = m₀ := by omega
    have hquad_cnt := hAbar_symm.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_one
      hchar2 hAbar_det_ne (m := m₀) (by rw [Fintype.card_fin]) 1
    rw [mul_one, hcard_kp_eq, hsign_comb m₀] at hquad_cnt
    rw [hquad_cnt] at hcard_prod
    have hQ_cast : ((Nat.card {c : W //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
        ((((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * m₀) +
          ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ m₀ * (cmSpaceLocalInv H hσ 𝔭 : ℤ)) *
            (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ m₀) *
          (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * m₀ + 1) : ℤ) : ℚ) := by
      exact_mod_cast hcard_prod
    rw [ite_eq_right hnot_even, hQ_cast, hdiv1, hdiv2]
    have hqm : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ m₀) ≠ 0 := pow_ne_zero m₀ hq_pos
    have hexp1 : 2 * (2 * m₀ + 1) - 1 = 2 * m₀ + (2 * m₀ + 1) := by omega
    have hexp2 : 2 * m₀ + (2 * m₀ + 1) = (m₀ + (2 * m₀ + 1)) + m₀ := by omega
    push_cast
    rw [hexp1, pow_add, hexp2, pow_add]
    field_simp [hqm]
    ring

end RamifiedCongruenceCounts

/-! ### 2. Global Bad-Modulus Norm-One Congruence Formula -/

section BadModulusCounts

private theorem natCard_unitNormCosets_mul_coprime
    {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') {I₁ I₂ : Ideal (𝓞 F)} (hcop : IsCoprime I₁ I₂) :
    Nat.card {q : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (I₁ * I₂) • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ I₁ * I₂ ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} =
      Nat.card {q : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I₁ • L').comap L'.subtype //
          ∃ t : 𝓞 F, t - 1 ∈ I₁ ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} *
        Nat.card {q : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I₂ • L').comap L'.subtype //
          ∃ t : 𝓞 F, t - 1 ∈ I₂ ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} := by
  let J₁ := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I₁
  let J₂ := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I₂
  have hmap_mul : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (I₁ * I₂) = J₁ * J₂ := Ideal.map_mul _ I₁ I₂
  have hsup_J : J₁ ⊔ J₂ = ⊤ := by
    rw [← Ideal.map_sup, Ideal.isCoprime_iff_sup_eq.mp hcop, Ideal.map_top]
  obtain ⟨e₁, he₁, e₂, he₂, he12⟩ :=
    Submodule.mem_sup.mp (hsup_J ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ J₁ ⊔ J₂)
  have hsmul_inf : (J₁ * J₂) • L' = (J₁ • L') ⊓ (J₂ • L') := by
    refine le_antisymm
      (le_inf (Submodule.smul_mono_left Ideal.mul_le_left)
        (Submodule.smul_mono_left Ideal.mul_le_right))
      fun v ⟨hv₁, hv₂⟩ ↦ ?_
    have hv : v = e₁ • v + e₂ • v := by rw [← add_smul, he12, one_smul]
    have h1 : e₁ • v ∈ (J₁ * J₂) • L' := by
      rw [show J₁ * J₂ = J₁ • J₂ from rfl, Submodule.smul_assoc]
      exact Submodule.smul_mem_smul he₁ hv₂
    have h2 : e₂ • v ∈ (J₁ * J₂) • L' := by
      rw [mul_comm J₁ J₂, show J₂ * J₁ = J₂ • J₁ from rfl, Submodule.smul_assoc]
      exact Submodule.smul_mem_smul he₂ hv₁
    rw [hv]
    exact add_mem h1 h2
  let p12 := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (I₁ * I₂) • L').comap L'.subtype
  let p1 := (J₁ • L').comap L'.subtype
  let p2 := (J₂ • L').comap L'.subtype
  have hp12_inf : p12 = p1 ⊓ p2 := by
    ext x
    simp only [p12, p1, p2, Submodule.mem_comap, Submodule.mem_inf, hmap_mul, hsmul_inf]
  let eCRT : (↥L' ⧸ p12) ≃ (↥L' ⧸ p1) × (↥L' ⧸ p2) :=
    { toFun := Quotient.lift
        (fun x : ↥L' ↦ (Submodule.Quotient.mk (p := p1) x, Submodule.Quotient.mk (p := p2) x))
        fun x y h ↦ by
          have hxy : x - y ∈ p1 ⊓ p2 := hp12_inf ▸ (Submodule.quotientRel_def p12).mp h
          exact Prod.ext ((Submodule.Quotient.eq p1).mpr hxy.1)
            ((Submodule.Quotient.eq p2).mpr hxy.2)
      invFun := fun qp ↦ Submodule.Quotient.mk (p := p12) (e₂ • qp.1.out + e₁ • qp.2.out)
      left_inv := Quotient.ind fun x ↦ by
        dsimp only [Quotient.lift_mk]
        let q₁ := Submodule.Quotient.mk (p := p1) x
        let q₂ := Submodule.Quotient.mk (p := p2) x
        have hq₁ : (q₁.out - x).1 ∈ J₁ • L' :=
          (Submodule.Quotient.eq p1).mp (Quotient.out_eq q₁)
        have hq₂ : (q₂.out - x).1 ∈ J₂ • L' :=
          (Submodule.Quotient.eq p2).mp (Quotient.out_eq q₂)
        refine (Submodule.Quotient.eq p12).mpr ?_
        rw [hp12_inf]
        have hrel : e₂ • q₁.out + e₁ • q₂.out - x =
            e₂ • (q₁.out - x) + e₁ • (q₂.out - x) := by
          calc e₂ • q₁.out + e₁ • q₂.out - x
              = e₂ • q₁.out + e₁ • q₂.out - (e₁ + e₂) • x := by rw [he12, one_smul]
            _ = e₂ • (q₁.out - x) + e₁ • (q₂.out - x) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
        rw [hrel]
        exact ⟨add_mem (p1.smul_mem e₂ hq₁) (Submodule.smul_mem_smul he₁ (q₂.out - x).2),
          add_mem (Submodule.smul_mem_smul he₂ (q₁.out - x).2) (p2.smul_mem e₁ hq₂)⟩
      right_inv := fun ⟨q₁, q₂⟩ ↦ by
        dsimp only [Quotient.lift_mk]
        have h1 : Submodule.Quotient.mk (p := p1) (e₂ • q₁.out + e₁ • q₂.out) =
            Submodule.Quotient.mk (p := p1) q₁.out := (Submodule.Quotient.eq p1).mpr <| by
          have hr : e₂ • q₁.out + e₁ • q₂.out - q₁.out = e₁ • (q₂.out - q₁.out) := by
            calc e₂ • q₁.out + e₁ • q₂.out - q₁.out
                = e₂ • q₁.out + e₁ • q₂.out - (e₁ + e₂) • q₁.out := by rw [he12, one_smul]
              _ = e₁ • (q₂.out - q₁.out) := by
                  rw [add_smul, smul_sub]
                  abel
          rw [hr]
          exact Submodule.smul_mem_smul he₁ (q₂.out - q₁.out).2
        have h2 : Submodule.Quotient.mk (p := p2) (e₂ • q₁.out + e₁ • q₂.out) =
            Submodule.Quotient.mk (p := p2) q₂.out := (Submodule.Quotient.eq p2).mpr <| by
          have hr : e₂ • q₁.out + e₁ • q₂.out - q₂.out = e₂ • (q₁.out - q₂.out) := by
            calc e₂ • q₁.out + e₁ • q₂.out - q₂.out
                = e₂ • q₁.out + e₁ • q₂.out - (e₁ + e₂) • q₂.out := by rw [he12, one_smul]
              _ = e₂ • (q₁.out - q₂.out) := by
                  rw [add_smul, smul_sub]
                  abel
          rw [hr]
          exact Submodule.smul_mem_smul he₂ (q₁.out - q₂.out).2
        exact Prod.ext (h1.trans (Quotient.out_eq q₁)) (h2.trans (Quotient.out_eq q₂)) }
  have hpred_crt : ∀ q : ↥L' ⧸ p12,
      (∃ t : 𝓞 F, t - 1 ∈ I₁ * I₂ ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t) ↔
        (∃ t : 𝓞 F, t - 1 ∈ I₁ ∧ H.quadFForm (eCRT q).1.out.1 = algebraMap (𝓞 F) F t) ∧
          (∃ t : 𝓞 F, t - 1 ∈ I₂ ∧ H.quadFForm (eCRT q).2.out.1 = algebraMap (𝓞 F) F t) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have he_mk : eCRT (Submodule.Quotient.mk (p := p12) x) =
        (Submodule.Quotient.mk (p := p1) x, Submodule.Quotient.mk (p := p2) x) := rfl
    rw [he_mk, unitNormCoset_iff_inertIntQuad hσ hint (I₁ * I₂) x,
      unitNormCoset_iff_inertIntQuad hσ hint I₁ x, unitNormCoset_iff_inertIntQuad hσ hint I₂ x,
      Ideal.mul_eq_inf_of_isCoprime hcop, Submodule.mem_inf]
  let eSub : {q : ↥L' ⧸ p12 //
      ∃ t : 𝓞 F, t - 1 ∈ I₁ * I₂ ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} ≃
      {q₁ : ↥L' ⧸ p1 // ∃ t : 𝓞 F, t - 1 ∈ I₁ ∧ H.quadFForm q₁.out.1 = algebraMap (𝓞 F) F t} ×
      {q₂ : ↥L' ⧸ p2 // ∃ t : 𝓞 F, t - 1 ∈ I₂ ∧ H.quadFForm q₂.out.1 = algebraMap (𝓞 F) F t} :=
    { toFun := fun ⟨q, hq⟩ ↦
        (⟨(eCRT q).1, ((hpred_crt q).mp hq).1⟩, ⟨(eCRT q).2, ((hpred_crt q).mp hq).2⟩)
      invFun := fun ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ ↦
        ⟨eCRT.symm (q₁, q₂), (hpred_crt (eCRT.symm (q₁, q₂))).mpr
          (by rw [eCRT.apply_symm_apply]
              exact ⟨hq₁, hq₂⟩)⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (eCRT.symm_apply_apply q)
      right_inv := fun ⟨⟨q₁, _⟩, ⟨q₂,
        _⟩⟩ ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  rw [Nat.card_congr eSub, Nat.card_prod]

private theorem natCard_unitNormCosets_prod_primes_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Nat.card {q : ↥L' ⧸
        (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (∏ 𝔭 ∈ S, 𝔭.asIdeal) • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ ∏ 𝔭 ∈ S, 𝔭.asIdeal ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} =
      ∏ 𝔭 ∈ S, Nat.card {q : ↥L' ⧸
          (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
          ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    let pTop := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) ⊤ • L').comap L'.subtype
    have hpTop : pTop = ⊤ := by
      dsimp only [pTop]
      rw [Ideal.map_top, ← Ideal.one_eq_top, one_smul, Submodule.comap_subtype_self]
    have hsub_quot : Subsingleton (↥L' ⧸ pTop) :=
      Submodule.Quotient.subsingleton_iff.mpr hpTop
    let q0 : ↥L' ⧸ pTop := 0
    have hq0_mem : ∃ t : 𝓞 F, t - 1 ∈ (⊤ : Ideal (𝓞 F)) ∧
        H.quadFForm q0.out.1 = algebraMap (𝓞 F) F t :=
      ⟨inertIntQuad hσ hint q0.out, Submodule.mem_top,
        (algebraMap_inertIntQuad hσ hint q0.out).symm⟩
    have : Unique {q : ↥L' ⧸ pTop //
        ∃ t : 𝓞 F, t - 1 ∈ (⊤ : Ideal (𝓞 F)) ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} :=
      ⟨⟨⟨q0, hq0_mem⟩⟩, fun ⟨q, _⟩ ↦ Subtype.ext (hsub_quot.elim q q0)⟩
    exact Nat.card_unique
  | insert 𝔭₀ s hnot ih =>
    have hcop : IsCoprime 𝔭₀.asIdeal (∏ 𝔭 ∈ s, 𝔭.asIdeal) :=
      IsCoprime.prod_right fun 𝔭 h𝔭 ↦ Ideal.isCoprime_iff_sup_eq.mpr <| by
        by_contra hlt
        have hne : 𝔭₀ ≠ 𝔭 := fun heq ↦ hnot (heq ▸ h𝔭)
        exact hne (HeightOneSpectrum.ext ((𝔭₀.isMaximal.eq_of_le hlt le_sup_left).trans
          (𝔭.isMaximal.eq_of_le hlt le_sup_right).symm))
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot,
      natCard_unitNormCosets_mul_coprime hσ hint hcop, ih]

/-- **Global Bad-Modulus Norm-One Congruence Count**: assuming no dyadic ramified primes in
`E / F`, for `dim_E V = n ≥ 1`, an odd inert prime set `IsOddInert F E T`, and any full
`T`-quasi-self-dual `𝓞 E`-lattice `L' ⊆ V`, the number of unit-norm congruence cosets modulo
`badModulusIdeal F E T` equals
`N(badModulusIdeal F E T)^(2n - 1)` times
`∏ 𝔭 ∈ badModulusFinset F E T, localCongruenceFactor hσ H T n 𝔭`. -/
theorem natCard_unitNormCosets_badModulusIdeal_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    (hT : IsOddInert F E T) {L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L') (hqsd : IsQuasiUnimodular H T L') :
    ((Nat.card {q : ↥L' ⧸
        (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧
          H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      (Ideal.absNorm (badModulusIdeal F E T) : ℚ) ^ (2 * n - 1) *
        ∏ 𝔭 ∈ badModulusFinset F E T, localCongruenceFactor hσ H T n 𝔭 := by
  classical
  have hint := ((isQuasiUnimodular_def H T L').mp hqsd).1
  have hprod_nat : Nat.card {q : ↥L' ⧸
      (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L').comap L'.subtype //
      ∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} =
      ∏ 𝔭 ∈ badModulusFinset F E T, Nat.card {q : ↥L' ⧸
          (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
          ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} := by
    rw [badModulusIdeal_def]
    exact natCard_unitNormCosets_prod_primes_eq hσ hint (badModulusFinset F E T)
  rw [hprod_nat, Nat.cast_prod]
  have hlocal : ∀ 𝔭 ∈ badModulusFinset F E T,
      ((Nat.card {q : ↥L' ⧸
        (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (2 * n - 1) * localCongruenceFactor hσ H T n 𝔭 := by
    intro 𝔭 _
    by_cases h𝔭T : 𝔭 ∈ T
    · exact natCard_unitNormCosets_prime_of_mem hσ H hn1 hn hT hfull hqsd h𝔭T
    · by_cases hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E
      · exact natCard_unitNormCosets_prime_of_ramified hσ H hn1 hn hfull hqsd h𝔭T hram
          (hndyad 𝔭 hram)
      · rcases unramified_prime_inert_or_split F E 𝔭 hram with hinert | hsplit
        · exact natCard_unitNormCosets_prime_of_inert hσ H hn1 hn hfull hqsd h𝔭T hinert
        · exact natCard_unitNormCosets_prime_of_split hσ H hn1 hn hfull hqsd h𝔭T hsplit
  rw [Finset.prod_congr rfl hlocal, Finset.prod_mul_distrib, Finset.prod_pow, ← Nat.cast_prod,
    ← map_prod Ideal.absNorm, ← badModulusIdeal_def]

end BadModulusCounts

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalCongruenceCounts
