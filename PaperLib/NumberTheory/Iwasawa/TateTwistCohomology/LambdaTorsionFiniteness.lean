/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.PoitouTate
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion

import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Length
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Coates–Lichtenbaum Finiteness and Twisted Euler Characteristics of $\Lambda$-Modules

Combining the cyclotomic twist automorphisms $\tau_{u^k}$ and twisted $\Lambda$-modules
$M\langle u^k \rangle$ of `Iwasawa.CoatesLichtenbaumTorsion`
with Nakayama descent, Weierstrass preparation, and Greenberg's Euler-characteristic theorem at
$X = 0$ yields the classical Coates–Lichtenbaum finiteness equivalence and twisted
Euler-characteristic formula (Coates–Lichtenbaum, *Ann. of Math.* (2) **98** (1973), §2 and
Theorem 2.4; Soulé, *Invent. Math.* **55** (1979), §III; Washington, *Introduction to Cyclotomic
Fields*, Ch. 13). All results are proved from standard Lean axioms with zero custom axioms or
megatheorems.

## Main declarations

* `Iwasawa.LambdaTorsionFiniteness.subsingleton_of_subsingleton_quotSMulTop_twist`,
  `Iwasawa.LambdaTorsionFiniteness.isTorsion_of_isTorsion_quotSMulTop_twist`,
  `Iwasawa.LambdaTorsionFiniteness.isTorsion_of_finite_quotSMulTop_twist`: twisted Nakayama
  vanishing and $\Lambda$-torsion descent from twisted coinvariants.
* `Iwasawa.LambdaTorsionFiniteness.tfae_twisted_eulerChar_length`,
  `Iwasawa.LambdaTorsionFiniteness.tfae_coates_lichtenbaum_finiteness`,
  `Iwasawa.LambdaTorsionFiniteness.isPseudoNull_torsionBy_twist`,
  `Iwasawa.LambdaTorsionFiniteness.twisted_eulerChar_length_enat`,
  `Iwasawa.LambdaTorsionFiniteness.twisted_eulerChar_length_toNat`,
  `Iwasawa.LambdaTorsionFiniteness.twisted_eulerChar_natCard`: Coates–Lichtenbaum finiteness
  equivalences and exact $\mathcal{O}$-length and cardinality Euler-characteristic formulas.
* `Iwasawa.LambdaTorsionFiniteness.maximalIdealZeroSet`,
  `Iwasawa.LambdaTorsionFiniteness.finite_maximalIdealZeroSet`,
  `Iwasawa.LambdaTorsionFiniteness.ncard_maximalIdealZeroSet_le_lambdaInvariant`,
  `Iwasawa.LambdaTorsionFiniteness.exceptionalTwistSet`,
  `Iwasawa.LambdaTorsionFiniteness.finite_exceptionalTwistSet`,
  `Iwasawa.LambdaTorsionFiniteness.exists_natAbs_ge_finite_twisted_coinvariants`,
  `Iwasawa.LambdaTorsionFiniteness.padicInt_finite_exceptionalTwistSet`: finiteness and
  $\lambda$-invariant bound for exceptional integer twists $k \in \mathbb{Z}$.
* `Iwasawa.LambdaTorsionFiniteness.padicInt_quotient_X_twist_one_finiteness`,
  `Iwasawa.LambdaTorsionFiniteness.padicInt_quotient_X_sub_p_twist_one_finiteness`,
  `Iwasawa.LambdaTorsionFiniteness.padicInt_quotient_twistSeries_sharpness_counterexample`:
  concrete non-vacuity witnesses and sharpness counterexample over
  $\mathbb{Z}_p\llbracket X \rrbracket$.
-/

public section

open IsLocalRing PowerSeries Submodule PaperLib.Iwasawa.CoatesLichtenbaumTorsion
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.Iwasawa.LambdaTorsionFiniteness

attribute [local instance]
  instInhabitedTwistedModule instSubsingletonTwistedModule instNontrivialTwistedModule
  instAddCommMonoidTwistedModule instAddCommGroupTwistedModule instModuleBaseTwistedModule
  instSMulPowerSeriesTwistedModule instModulePowerSeriesTwistedModule
  instIsScalarTowerTwistedModule instModuleFiniteTwistedModule
  instRingHomInvPairTwist instRingHomInvPairTwistInv

/-! ### 1. Coates–Lichtenbaum Finiteness Equivalence and Twisted Euler Characteristic -/

section CoatesLichtenbaumEulerChar

/-- **Twisted Nakayama vanishing:** if $M$ is finitely generated over $\Lambda$ and
$M / (u(1 + X) - 1) M = 0$ for $u \in U^{(1)}(\mathcal{O})$, then $M = 0$. -/
theorem subsingleton_of_subsingleton_quotSMulTop_twist {O : Type*} [CommRing O] [IsLocalRing O]
    (u : principalUnits O) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    [Subsingleton (QuotSMulTop (twistSeries ((u : Oˣ) : O)) M)] : Subsingleton M :=
  Iwasawa.subsingleton_of_subsingleton_quotSMulTop (g := twistSeries ((u : Oˣ) : O))
    (by rw [constantCoeff_twistSeries]; exact coe_sub_one_mem_maximalIdeal u)

/-- **Twisted coinvariant torsion descent:** if $M / (u(1 + X) - 1) M$ is $\mathcal{O}$-torsion,
then $M$ is $\mathcal{O}\llbracket X \rrbracket$-torsion. -/
theorem isTorsion_of_isTorsion_quotSMulTop_twist {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (u : principalUnits O) {M : Type*}
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (htors : Module.IsTorsion O (QuotSMulTop (twistSeries ((u : Oˣ) : O)) M)) :
    Module.IsTorsion O⟦X⟧ M := by
  refine (isTorsion_twistedModule_iff u).mp
    (Iwasawa.isTorsion_of_isTorsion_quotSMulTop_X fun q ↦ ?_)
  obtain ⟨a, ha⟩ := @htors (twistedQuotSMulTopXEquiv u q)
  refine ⟨a, (twistedQuotSMulTopXEquiv u).injective ?_⟩
  change a.1 • twistedQuotSMulTopXEquiv u q = 0 at ha
  change twistedQuotSMulTopXEquiv u (a.1 • q) = twistedQuotSMulTopXEquiv u 0
  rw [map_smul, ha, map_zero]

/-- **Twisted finite coinvariant torsion descent** in characteristic $0$. -/
theorem isTorsion_of_finite_quotSMulTop_twist {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (u : principalUnits O) {M : Type*}
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : Finite (QuotSMulTop (twistSeries ((u : Oˣ) : O)) M)) :
    Module.IsTorsion O⟦X⟧ M := by
  refine isTorsion_of_isTorsion_quotSMulTop_twist u fun q ↦ ?_
  have hc0 : (Nat.card (QuotSMulTop (twistSeries ((u : Oˣ) : O)) M) : O) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
  change (Nat.card (QuotSMulTop (twistSeries ((u : Oˣ) : O)) M) : O) • q = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact card_nsmul_eq_zero'

section DVRLengthHelpers

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma length_self_eq_top : Module.length O O = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro m
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) m]
  exact Module.length_le_of_surjective (maximalIdeal O ^ m).mkQ (Submodule.mkQ_surjective _)

private lemma length_ne_top_of_finite {T : Type*} [AddCommGroup T] [Module O T] [Finite T] :
    Module.length O T ≠ ⊤ := by
  have : Finite (Submodule O T) :=
    Finite.of_injective _ (SetLike.coe_injective (A := Submodule O T))
  rw [Module.length_ne_top_iff_finiteDimensionalOrder]
  infer_instance

private lemma finite_and_natCard_of_length_ne_top [Finite (ResidueField O)] {T : Type*}
    [AddCommGroup T] [Module O T] (hlen : Module.length O T ≠ ⊤) :
    Finite T ∧ Nat.card T = Nat.card (ResidueField O) ^ (Module.length O T).toNat := by
  classical
  have hfl : IsFiniteLength O T := Module.length_ne_top_iff.mp hlen
  have hnoeth : IsNoetherian O T := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have htors : Module.IsTorsion O T := fun x ↦ by
    have hker : LinearMap.ker (LinearMap.toSpanSingleton O T x) ≠ ⊥ := fun hbot ↦ by
      have hle := Module.length_le_of_injective _ (LinearMap.ker_eq_bot.mp hbot)
      rw [length_self_eq_top (O := O)] at hle
      exact hlen (top_le_iff.mp hle)
    obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr_ne⟩, LinearMap.mem_ker.mp hr_mem⟩
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi : T ≃ₗ[O] ∀ i : ι, O ⧸ maximalIdeal O ^ k i :=
    e.trans ((DirectSum.linearEquivFunOnFintype O ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  have hlen_sum : Module.length O T = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O (k i)
  have hfin_i (i : ι) : Finite (O ⧸ maximalIdeal O ^ k i) :=
    Nat.finite_of_card_ne_zero <| by
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      exact pow_ne_zero _ Nat.card_pos.ne'
  have hfinT : Finite T := Finite.of_equiv _ ePi.symm.toEquiv
  refine ⟨hfinT, ?_⟩
  have hpow (s : Finset ι) :
      ∏ i ∈ s, Nat.card (ResidueField O) ^ k i = Nat.card (ResidueField O) ^ ∑ i ∈ s, k i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
  rw [Nat.card_congr ePi.toEquiv, Nat.card_pi, hlen_sum, ENat.toNat_natCast, ← hpow Finset.univ]
  exact Finset.prod_congr rfl fun i _ ↦
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (k i)

private lemma length_ne_top_of_isPseudoNull {N : Type*} [AddCommGroup N] [Module O N]
    [Module O⟦X⟧ N] [IsScalarTower O O⟦X⟧ N] (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) :
    Module.length O N ≠ ⊤ := by
  classical
  have _ := hN.finite
  have hdim : ringKrullDim O⟦X⟧ = (1 : ℕ) + 1 := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O))
  have hrad : maximalIdeal O⟦X⟧ ≤ (Module.annihilator O⟦X⟧ N).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    have _ := hP_prime
    have hht : 1 < P.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN) ⟨P, hP_prime⟩ hP_le
    rw [(Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hht]
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hX_mem : (X : O⟦X⟧) ^ t ∈ Module.annihilator O⟦X⟧ N :=
    ht (Ideal.pow_mem_pow TauCeti.PowerSeries.X_mem_maximalIdeal t)
  have hϖ_mem : (PowerSeries.C (ϖ ^ t) : O⟦X⟧) ∈ Module.annihilator O⟦X⟧ N := by
    rw [map_pow]
    exact ht (Ideal.pow_mem_pow
      (Iwasawa.mem_maximalIdeal_of_constantCoeff_mem
        (by rw [constantCoeff_C]; exact (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)) t)
  let IX : Ideal O⟦X⟧ := Ideal.span {(X : O⟦X⟧) ^ t}
  have _ : Module.Finite O (O⟦X⟧ ⧸ IX) := by
    refine ⟨(Finset.range t).image fun i ↦ Ideal.Quotient.mk IX ((X : O⟦X⟧) ^ i),
      eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    let p : O⟦X⟧ := ∑ i ∈ Finset.range t, PowerSeries.C (coeff i g) * (X : O⟦X⟧) ^ i
    have hmk : Ideal.Quotient.mk IX g = Ideal.Quotient.mk IX p := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
      intro d hd
      simp [p, coeff_C_mul, coeff_X_pow, hd]
    rw [hmk]
    simp only [p, map_sum, map_mul]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hsmul : Ideal.Quotient.mk IX (PowerSeries.C (coeff i g)) *
        Ideal.Quotient.mk IX ((X : O⟦X⟧) ^ i) =
        coeff i g • Ideal.Quotient.mk IX ((X : O⟦X⟧) ^ i) := by
      rw [← algebraMap_eq, ← map_mul, Algebra.smul_def]
      rfl
    exact hsmul ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
  have _ : Module.Finite (O⟦X⟧ ⧸ IX) (QuotSMulTop ((X : O⟦X⟧) ^ t) N) :=
    Module.Finite.of_restrictScalars_finite O⟦X⟧ _ _
  have _ : Module.Finite O (QuotSMulTop ((X : O⟦X⟧) ^ t) N) := Module.Finite.trans (O⟦X⟧ ⧸ IX) _
  have hbot : ((X : O⟦X⟧) ^ t) • (⊤ : Submodule O⟦X⟧ N) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨y, -, rfl⟩
    exact Module.mem_annihilator.mp hX_mem y
  have _ : Module.Finite O N :=
    Module.Finite.equiv ((Submodule.quotEquivOfEqBot _ hbot).restrictScalars O)
  have hN_tors : Module.IsTorsion O N := fun x ↦
    ⟨⟨ϖ ^ t, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t hϖ.ne_zero)⟩, by
      change (ϖ ^ t) • x = 0
      rw [← algebraMap_smul O⟦X⟧ (ϖ ^ t) x, algebraMap_eq, Module.mem_annihilator.mp hϖ_mem x]⟩
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN_tors
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [e.length_eq, (DirectSum.linearEquivFunOnFintype O ι _).length_eq,
    Module.length_pi_of_fintype, show (∑ i : ι, Module.length O (O ⧸ (O ∙ q i ^ k i))) =
      ((∑ i : ι, k i : ℕ) : ℕ∞) by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
          IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]]
  exact ENat.natCast_ne_top _

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma length_quotSMulTop_eq_top_of_coker_ne_top {A N E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup N] [Module O N] [Module A N] [IsScalarTower O A N]
    [AddCommGroup E] [Module O E] [Module A E] [IsScalarTower O A E]
    (a : A) (φ : N →ₗ[A] E) (hcoker : Module.length O (E ⧸ LinearMap.range φ) ≠ ⊤)
    (hE : Module.length O (QuotSMulTop a E) = ⊤) :
    Module.length O (QuotSMulTop a N) = ⊤ := by
  let d₄ := (QuotSMulTop.map a (LinearMap.range φ).subtype).restrictScalars O
  let d₅ := (QuotSMulTop.map a (LinearMap.range φ).mkQ).restrictScalars O
  have hd₄₅ : Function.Exact d₄ d₅ :=
    QuotSMulTop.map_exact a (LinearMap.exact_subtype_mkQ (LinearMap.range φ))
      (LinearMap.range φ).mkQ_surjective
  have hs := Module.length_eq_add_of_exact (LinearMap.range d₄).subtype d₅
    (LinearMap.range d₄).injective_subtype
    (QuotSMulTop.map_surjective a (LinearMap.range φ).mkQ_surjective)
    (LinearMap.exact_iff.mpr (hd₄₅.linearMap_ker_eq.trans (Submodule.range_subtype _).symm))
  have hcoker_q : Module.length O (QuotSMulTop a (E ⧸ LinearMap.range φ)) ≠ ⊤ := fun htop ↦ by
    let S : Submodule A (E ⧸ LinearMap.range φ) := a • ⊤
    have hle := Module.length_le_of_surjective (S.mkQ.restrictScalars O) S.mkQ_surjective
    change Module.length O (QuotSMulTop a (E ⧸ LinearMap.range φ)) ≤ _ at hle
    rw [htop] at hle
    exact hcoker (top_le_iff.mp hle)
  rw [hE] at hs
  have hran_top : Module.length O (LinearMap.range d₄) = ⊤ :=
    (ENat.add_eq_top.mp hs.symm).resolve_right hcoker_q
  have hle₁ := Module.length_le_of_surjective d₄.rangeRestrict d₄.surjective_rangeRestrict
  rw [hran_top] at hle₁
  have him_top : Module.length O (QuotSMulTop a (LinearMap.range φ)) = ⊤ := top_le_iff.mp hle₁
  have hle₂ := Module.length_le_of_surjective
    ((QuotSMulTop.map a φ.rangeRestrict).restrictScalars O)
    (QuotSMulTop.map_surjective a φ.surjective_rangeRestrict)
  rw [him_top] at hle₂
  exact top_le_iff.mp hle₂

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma length_torsionBy_eq_top_of_ker_ne_top {A E N : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module O E] [Module A E] [IsScalarTower O A E]
    [AddCommGroup N] [Module O N] [Module A N] [IsScalarTower O A N]
    (a : A) (ψ : E →ₗ[A] N) (hker : Module.length O (LinearMap.ker ψ) ≠ ⊤)
    (hE : Module.length O (Submodule.torsionBy A E a) = ⊤) :
    Module.length O (Submodule.torsionBy A N a) = ⊤ := by
  let fT : Submodule.torsionBy A E a →ₗ[O] Submodule.torsionBy A N a :=
    { toFun := fun z ↦ ⟨ψ z.1, by
        rw [Submodule.mem_torsionBy_iff, ← map_smul, (Submodule.mem_torsionBy_iff a z.1).mp z.2,
          map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ψ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (LinearMap.map_smul_of_tower ψ r x.1) }
  let kInc : LinearMap.ker fT →ₗ[O] LinearMap.ker ψ :=
    { toFun := fun z ↦
        ⟨z.1.1, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp z.2))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hkInc_inj : Function.Injective kInc := fun x y h ↦ by
    have hv : (kInc x).1 = (kInc y).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hv)
  have hker_fT : Module.length O (LinearMap.ker fT) ≠ ⊤ := fun htop ↦ by
    have hle := Module.length_le_of_injective kInc hkInc_inj
    rw [htop] at hle
    exact hker (top_le_iff.mp hle)
  have hex : Function.Exact (LinearMap.ker fT).subtype fT.rangeRestrict :=
    fun x ↦ Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map fT x)
  have hsum := Module.length_eq_add_of_exact (LinearMap.ker fT).subtype fT.rangeRestrict
    (LinearMap.ker fT).injective_subtype fT.surjective_rangeRestrict hex
  rw [hE] at hsum
  have hran_top : Module.length O (LinearMap.range fT) = ⊤ :=
    (ENat.add_eq_top.mp hsum.symm).resolve_left hker_fT
  have hle_ran := Module.length_le_of_injective (LinearMap.range fT).subtype
    (LinearMap.range fT).injective_subtype
  rw [hran_top] at hle_ran
  exact top_le_iff.mp hle_ran

private lemma length_torsionBy_and_quotSMulTop_X_eq_top_of_constantCoeff_eq_zero :
    ∀ {N : Type*} [AddCommGroup N] [Module O N] [Module O⟦X⟧ N] [IsScalarTower O O⟦X⟧ N]
      [Module.Finite O⟦X⟧ N] (_ : Module.IsTorsion O⟦X⟧ N) {g : O⟦X⟧},
      TauCeti.Iwasawa.charIdeal O⟦X⟧ N = Ideal.span {g} → g.constantCoeff = 0 →
      Module.length O (Submodule.torsionBy O⟦X⟧ N (X : O⟦X⟧)) = ⊤ ∧
        Module.length O (QuotSMulTop (X : O⟦X⟧) N) = ⊤ := by
  classical
  intro N _ _ _ _ _ hN g hchar hg0
  have _ : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := O⟦X⟧) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨ι, _, 𝔭, n, h𝔭n, φ, hφ⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow (A := O⟦X⟧) hN
  have hprinc (i : ι) : ((𝔭 i).asIdeal ^ n i).IsPrincipal := Ideal.mem_isPrincipalSubmonoid_iff.mp
    (pow_mem (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (h𝔭n i).1) (n i))
  let q (i : ι) : O⟦X⟧ :=
    @Submodule.IsPrincipal.generator _ _ _ _ _ ((𝔭 i).asIdeal ^ n i) (hprinc i)
  have hq_span (i : ι) : Ideal.span {q i} = (𝔭 i).asIdeal ^ n i :=
    @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ ((𝔭 i).asIdeal ^ n i) (hprinc i)
  have hq_ne (i : ι) : q i ≠ 0 := fun h0 ↦
    (𝔭 i).asIdeal.ne_bot_of_height_eq_one (h𝔭n i).1 <| by
      by_contra hne
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hpow : x ^ n i ∈ (⊥ : Ideal O⟦X⟧) := by
        rw [← Ideal.span_singleton_eq_bot.mpr h0, hq_span i]
        exact Ideal.pow_mem_pow hx_mem (n i)
      exact pow_ne_zero (n i) hx_ne ((Submodule.mem_bot _).mp hpow)
  let Q (i : ι) := O⟦X⟧ ⧸ Ideal.span {q i}
  let E := ∀ i : ι, Q i
  have hpg : ∏ i : ι, q i ∈ nonZeroDivisors O⟦X⟧ :=
    mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne i)
  have hE_tors : Module.IsTorsion O⟦X⟧ E := fun x ↦ ⟨⟨∏ i, q i, hpg⟩, funext fun i ↦ by
    change (∏ j, q j) • x i = 0
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
    rw [← hr, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨(∏ j ∈ Finset.univ.erase i, q j) * r, by ring⟩)⟩
  have hcharE : TauCeti.Iwasawa.charIdeal O⟦X⟧ E = Ideal.span {∏ i : ι, q i} := by
    have heqv := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ E)
      (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hE_tors x))
    let D (i : ι) := TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (Q i))
    have hsum_prod (s : Finset ι) : ((∑ i ∈ s, D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) =
        ∏ i ∈ s, ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
          (fun _ _ _ ↦ pow_add _ _ _), ih, Finset.prod_insert hi]
    rw [TauCeti.Iwasawa.charIdeal_def, ← heqv.charDivisor_eq,
      TauCeti.Iwasawa.charDivisor_torsion_pi, hsum_prod Finset.univ]
    have hfac (i : ι) : ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) = Ideal.span {q i} := by
      have hi_tors : Module.IsTorsion O⟦X⟧ (Q i) :=
        Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
          (mem_nonZeroDivisors_of_ne_zero (hq_ne i))
      have heq_i := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ (Q i))
        (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hi_tors x))
      dsimp only [D]
      rw [heq_i.charDivisor_eq, ← TauCeti.Iwasawa.charIdeal_def,
        TauCeti.Iwasawa.charIdeal_quotient_span_singleton (hq_ne i)]
    simp only [hfac, Ideal.prod_span_singleton]
  let eG : (∀ i : ι, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) ≃ₗ[O⟦X⟧] E :=
    LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hq_span i).symm
  let φE : N →ₗ[O⟦X⟧] E := eG.toLinearMap ∘ₗ φ
  have hφE : TauCeti.Iwasawa.IsPseudoIsomorphism φE :=
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eG.bijective).comp hφ
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hchar.symm.trans (hφE.charIdeal_eq.trans hcharE))
  have hprod0 : ∏ i : ι, (q i).constantCoeff = 0 := by
    have hc := congrArg (constantCoeff (R := O)) hw
    rw [map_mul, hg0, zero_mul, map_prod] at hc
    exact hc.symm
  obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
  obtain ⟨h₁, hh₁⟩ := PowerSeries.X_dvd_iff.mpr hi₀
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hq_ne i₀ (by rw [hh₁, h0, mul_zero])
  let embQ : O →ₗ[O] Submodule.torsionBy O⟦X⟧ (Q i₀) (X : O⟦X⟧) :=
    { toFun := fun a ↦ ⟨Ideal.Quotient.mk _ (PowerSeries.C a * h₁), by
        rw [Submodule.mem_torsionBy_iff]
        change Ideal.Quotient.mk (Ideal.span {q i₀}) ((X : O⟦X⟧) * (PowerSeries.C a * h₁)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr ⟨PowerSeries.C a, by rw [hh₁]; ring⟩)⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change Ideal.Quotient.mk _ (PowerSeries.C (a + b) * h₁) =
          Ideal.Quotient.mk _ (PowerSeries.C a * h₁) + Ideal.Quotient.mk _ (PowerSeries.C b * h₁)
        rw [map_add, add_mul, map_add])
      map_smul' := fun r a ↦ Subtype.ext (by
        change Ideal.Quotient.mk _ (PowerSeries.C (r * a) * h₁) =
          Ideal.Quotient.mk _ (r • (PowerSeries.C a * h₁))
        congr 1
        rw [Algebra.smul_def, PowerSeries.algebraMap_eq, map_mul, mul_assoc]) }
  have hembQ_inj : Function.Injective embQ := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have ha0 : Ideal.Quotient.mk (Ideal.span {q i₀}) (PowerSeries.C a * h₁) = 0 :=
      congrArg Subtype.val ha
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha0)
    have hcanc : PowerSeries.C a = (X : O⟦X⟧) * k :=
      mul_right_cancel₀ hh₁_ne (by calc
        PowerSeries.C a * h₁ = q i₀ * k := hk
        _ = ((X : O⟦X⟧) * k) * h₁ := by rw [hh₁]; ring)
    simpa using congrArg (constantCoeff (R := O)) hcanc
  let s₀ : Q i₀ →ₗ[O⟦X⟧] E := LinearMap.single O⟦X⟧ Q i₀
  let incE : Submodule.torsionBy O⟦X⟧ (Q i₀) (X : O⟦X⟧) →ₗ[O]
      Submodule.torsionBy O⟦X⟧ E (X : O⟦X⟧) :=
    { toFun := fun z ↦ ⟨s₀ z.1, by
        rw [Submodule.mem_torsionBy_iff, ← map_smul, (Submodule.mem_torsionBy_iff _ z.1).mp z.2,
          map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add s₀ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (LinearMap.map_smul_of_tower s₀ r x.1) }
  have hincE_inj : Function.Injective incE := fun x y h ↦ Subtype.ext <| by
    have hi : LinearMap.single O⟦X⟧ Q i₀ x.1 i₀ = LinearMap.single O⟦X⟧ Q i₀ y.1 i₀ :=
      congrFun (congrArg Subtype.val h) i₀
    rwa [LinearMap.single_apply, LinearMap.single_apply, Pi.single_eq_same,
      Pi.single_eq_same] at hi
  have hE_tors_top : Module.length O (Submodule.torsionBy O⟦X⟧ E (X : O⟦X⟧)) = ⊤ := by
    have hle := Module.length_le_of_injective (incE ∘ₗ embQ) (hincE_inj.comp hembQ_inj)
    rw [length_self_eq_top (O := O)] at hle
    exact top_le_iff.mp hle
  let projO : QuotSMulTop (X : O⟦X⟧) (Q i₀) →ₗ[O] O :=
    Submodule.liftQ (((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (Q i₀))).restrictScalars O)
      (Submodule.liftQ ((Ideal.span {q i₀}).restrictScalars O)
        { toFun := constantCoeff (R := O), map_add' := map_add _, map_smul' := by simp }
        (fun f hf ↦ by
          obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hf
          change constantCoeff (q i₀ * k) = 0
          rw [map_mul, hi₀, zero_mul]) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv O (Ideal.span {q i₀})).symm.toLinearMap)
      (by
        rintro _ ⟨y, -, rfl⟩
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        change constantCoeff ((X : O⟦X⟧) * f) = 0
        rw [map_mul, constantCoeff_X, zero_mul]) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv O
        ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (Q i₀)))).symm.toLinearMap
  have hprojO_surj : Function.Surjective projO := fun a ↦
    ⟨Submodule.Quotient.mk (Ideal.Quotient.mk _ (PowerSeries.C a)), by
      change constantCoeff (PowerSeries.C a) = a; simp⟩
  have hE_quot_top : Module.length O (QuotSMulTop (X : O⟦X⟧) E) = ⊤ := by
    have hle := (Module.length_le_of_surjective projO hprojO_surj).trans
      (Module.length_le_of_surjective
        ((QuotSMulTop.map (X : O⟦X⟧)
          (LinearMap.proj (R := O⟦X⟧) (φ := Q) i₀)).restrictScalars O)
        (QuotSMulTop.map_surjective (X : O⟦X⟧)
          (fun x ↦ ⟨Pi.single i₀ x, Pi.single_eq_same i₀ x⟩)))
    rw [length_self_eq_top (O := O)] at hle
    exact top_le_iff.mp hle
  obtain ⟨ψ, hψ⟩ := hφE.exists_reverse hE_tors
  exact ⟨length_torsionBy_eq_top_of_ker_ne_top (X : O⟦X⟧) ψ
      (length_ne_top_of_isPseudoNull hψ.isPseudoNull_ker) hE_tors_top,
    length_quotSMulTop_eq_top_of_coker_ne_top (X : O⟦X⟧) φE
      (length_ne_top_of_isPseudoNull hφE.isPseudoNull_coker) hE_quot_top⟩

end DVRLengthHelpers

section DVRTwistedEulerChar

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : principalUnits O) (k : ℤ)
  {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
  [Module.Finite O⟦X⟧ M]

/-- **Four-way Coates–Lichtenbaum $\mathcal{O}$-length equivalence** over any complete discrete
valuation ring $\mathcal{O}$. -/
theorem tfae_twisted_eulerChar_length (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    [evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0,
     ¬ twistSeries (((u ^ k : principalUnits O) : Oˣ) : O) ∣ F,
     Module.length O
       (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) ≠ ⊤,
     Module.length O
       (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) ≠ ⊤].TFAE := by
  have hdvd : twistSeries (((u ^ k : principalUnits O) : Oˣ) : O) ∣ F ↔
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F = 0 := by
    simpa [Subgroup.coe_zpow] using twistSeries_zpow_dvd_iff u.2 k F
  have hN_tors : Module.IsTorsion O⟦X⟧ (TwistedModule O (u ^ k) M) :=
    (isTorsion_twistedModule_iff (u ^ k)).mpr hM
  have hN_char := charIdeal_twistedModule_zpow_eq_span u k hchar
  have hc0 : (twistRingEquiv (u ^ (-k)).2 F).constantCoeff =
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F :=
    constantCoeff_twistRingEquiv (u ^ (-k)).2 F
  have hlen_tors := (twistedTorsionByXEquiv (u ^ k) (M := M)).length_eq
  have hlen_quot := (twistedQuotSMulTopXEquiv (u ^ k) (M := M)).length_eq
  tfae_have 1 ↔ 2 := hdvd.not.symm
  tfae_have 1 → 3 := fun hne ↦ by
    rw [← hlen_tors]
    exact (Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff hN_tors hN_char
      (hc0.trans_ne hne)).2.1
  tfae_have 1 → 4 := fun hne ↦ by
    rw [← hlen_quot]
    exact (Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff hN_tors hN_char
      (hc0.trans_ne hne)).2.2
  tfae_have 3 → 1 := fun hfin h0 ↦ hfin <| by
    rw [← hlen_tors]
    exact (length_torsionBy_and_quotSMulTop_X_eq_top_of_constantCoeff_eq_zero hN_tors hN_char
      (hc0.trans h0)).1
  tfae_have 4 → 1 := fun hfin h0 ↦ hfin <| by
    rw [← hlen_quot]
    exact (length_torsionBy_and_quotSMulTop_X_eq_top_of_constantCoeff_eq_zero hN_tors hN_char
      (hc0.trans h0)).2
  tfae_finish

/-- **Six-way Coates–Lichtenbaum finiteness equivalence** when $\mathcal{O} / \mathfrak{m}$ is
finite. -/
theorem tfae_coates_lichtenbaum_finiteness [Finite (ResidueField O)] (hM : Module.IsTorsion O⟦X⟧ M)
    {F : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    [evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0,
     ¬ twistSeries (((u ^ k : principalUnits O) : Oˣ) : O) ∣ F,
     Module.length O
       (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) ≠ ⊤,
     Module.length O
       (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) ≠ ⊤,
     Finite (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))),
     Finite (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M)].TFAE := by
  have h4 := tfae_twisted_eulerChar_length u k hM hchar
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 1 ↔ 3 := h4.out 1 3
  tfae_have 1 ↔ 4 := h4.out 1 4
  tfae_have 3 ↔ 5 := ⟨fun h ↦ (finite_and_natCard_of_length_ne_top h).1,
    fun _ ↦ length_ne_top_of_finite⟩
  tfae_have 4 ↔ 6 := ⟨fun h ↦ (finite_and_natCard_of_length_ne_top h).1,
    fun _ ↦ length_ne_top_of_finite⟩
  tfae_finish

omit [Module O M] [IsScalarTower O O⟦X⟧ M] in
/-- **Pseudo-nullity of twisted torsion $M[u^k(1 + X) - 1]$ when $F(u^{-k} - 1) \neq 0$.** -/
theorem isPseudoNull_torsionBy_twist (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧
      (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) := by
  have hN_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧
      (Submodule.torsionBy O⟦X⟧ (TwistedModule O (u ^ k) M) (X : O⟦X⟧)) :=
    Iwasawa.isPseudoNull_torsionBy_X_of_charIdeal_eq_span
      ((isTorsion_twistedModule_iff (u ^ k)).mpr hM)
      (charIdeal_twistedModule_zpow_eq_span u k hchar)
      ((constantCoeff_twistRingEquiv (u ^ (-k)).2 F).trans_ne hne)
  let eL : TwistedModule O (u ^ k)
      (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) ≃ₗ[O⟦X⟧]
      Submodule.torsionBy O⟦X⟧ (TwistedModule O (u ^ k) M) (X : O⟦X⟧) :=
    { toFun := fun x ↦ ⟨⟨x.ofTwisted.1⟩, by
        rw [Submodule.mem_torsionBy_iff]
        ext
        rw [ofTwisted_smul, twistRingEquiv_X, ofTwisted_zero]
        exact (Submodule.mem_torsionBy_iff _ x.ofTwisted.1).mp x.ofTwisted.2⟩
      invFun := fun y ↦ ⟨⟨y.1.ofTwisted, by
        rw [Submodule.mem_torsionBy_iff]
        have h0 := congrArg TwistedModule.ofTwisted ((Submodule.mem_torsionBy_iff _ y.1).mp y.2)
        rwa [ofTwisted_smul, twistRingEquiv_X, ofTwisted_zero] at h0⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (isPseudoNull_twistedModule_iff (u ^ k)).mp
    (hN_pn.of_surjective eL.symm.toLinearMap eL.symm.surjective)

/-- **`ℕ∞`-valued Coates–Lichtenbaum Euler-characteristic length formula.** -/
theorem twisted_eulerChar_length_enat (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0) :
    Module.length O (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) =
      Module.length O
          (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) +
        IsDiscreteValuationRing.addVal O
          (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F) := by
  have hc0 := constantCoeff_twistRingEquiv (u ^ (-k)).2 F
  obtain ⟨heq, -, -⟩ := Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff
    ((isTorsion_twistedModule_iff (u ^ k)).mpr hM)
    (charIdeal_twistedModule_zpow_eq_span u k hchar) (hc0.trans_ne hne)
  rw [← (twistedQuotSMulTopXEquiv (u ^ k) (M := M)).length_eq,
    ← (twistedTorsionByXEquiv (u ^ k) (M := M)).length_eq, ← hc0]
  exact heq

/-- **`ℕ`-valued Coates–Lichtenbaum Euler-characteristic length formula.** -/
theorem twisted_eulerChar_length_toNat (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0) :
    (Module.length O (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M)).toNat =
      (Module.length O
          (Submodule.torsionBy O⟦X⟧ M
            (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)))).toNat +
        (IsDiscreteValuationRing.addVal O
          (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F)).toNat := by
  have htors_fin : Module.length O
      (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) ≠ ⊤ :=
    ((tfae_twisted_eulerChar_length u k hM hchar).out 1 3).mp hne
  rw [twisted_eulerChar_length_enat u k hM hchar hne,
    ENat.toNat_add htors_fin (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hne)]

/-- **Exact cardinality Coates–Lichtenbaum Euler-characteristic formula** when
$\mathcal{O} / \mathfrak{m}$ is finite. -/
theorem twisted_eulerChar_natCard [Finite (ResidueField O)] (hM : Module.IsTorsion O⟦X⟧ M)
    {F : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0) :
    Nat.card (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) =
      Nat.card (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) *
        Nat.card (ResidueField O) ^
          (IsDiscreteValuationRing.addVal O
            (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F)).toNat := by
  have htors_fin := ((tfae_twisted_eulerChar_length u k hM hchar).out 1 3).mp hne
  have hquot_fin := ((tfae_twisted_eulerChar_length u k hM hchar).out 1 4).mp hne
  rw [(finite_and_natCard_of_length_ne_top hquot_fin).2,
    (finite_and_natCard_of_length_ne_top htors_fin).2,
    twisted_eulerChar_length_toNat u k hM hchar hne, pow_add]

end DVRTwistedEulerChar

end CoatesLichtenbaumEulerChar

/-! ### 2. Finiteness and $\lambda$-Invariant Bound for Exceptional Cyclotomic Twists -/

section ExceptionalTwistsFiniteness

/-- The set $Z_{\mathfrak{m}}(F) = \{c \in \mathfrak{m} \mid F(c) = 0\}$ of zeros of
$F \in \mathcal{O}\llbracket X \rrbracket$ in the maximal ideal $\mathfrak{m}$. -/
@[expose] def maximalIdealZeroSet {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (F : O⟦X⟧) : Set O :=
  {c : O | ∃ hc : c ∈ maximalIdeal O, evalAtMaximalIdeal hc F = 0}

section ZeroSetBounds

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- **Weierstrass finiteness of zeros in $\mathfrak{m}$** for any nonzero $F \in \Lambda$. -/
theorem finite_maximalIdealZeroSet {F : O⟦X⟧} (hF : F ≠ 0) :
    (maximalIdealZeroSet F).Finite := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, w, -, -, hP_dist, hF_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hF
  refine (Finset.finite_toSet P.roots.toFinset).subset fun c ⟨hc, hev⟩ ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_dist.monic.ne_zero,
    Polynomial.IsRoot.def]
  rw [hF_eq, map_mul, map_mul, evalAtMaximalIdeal_C, evalAtMaximalIdeal_coe] at hev
  have h1 : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
  have h2 : evalAtMaximalIdeal hc (w : O⟦X⟧) ≠ 0 :=
    (w.isUnit.map (evalAtMaximalIdeal hc)).ne_zero
  exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero h1 h2)

/-- **Weierstrass root-count bound:** $\# Z_{\mathfrak{m}}(F) \le \lambda(F)$ for $F \neq 0$. -/
theorem ncard_maximalIdealZeroSet_le_lambdaInvariant {F : O⟦X⟧} (hF : F ≠ 0) :
    (maximalIdealZeroSet F).ncard ≤ F.lambdaInvariant := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, w, -, hdeg, hP_dist, hF_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hF
  have hsub : maximalIdealZeroSet F ⊆ (P.roots.toFinset : Set O) := fun c ⟨hc, hev⟩ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_dist.monic.ne_zero,
      Polynomial.IsRoot.def]
    rw [hF_eq, map_mul, map_mul, evalAtMaximalIdeal_C, evalAtMaximalIdeal_coe] at hev
    exact (mul_eq_zero.mp hev).resolve_left
      (mul_ne_zero (pow_ne_zero m hϖ.ne_zero) (w.isUnit.map (evalAtMaximalIdeal hc)).ne_zero)
  calc (maximalIdealZeroSet F).ncard
      ≤ (P.roots.toFinset : Set O).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = F.lambdaInvariant := hdeg

private lemma lambdaInvariant_eq_module_lambdaInvariant {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    F.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O M := by
  have _ : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := O⟦X⟧) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hF0 : F ≠ 0 := fun h0 ↦ TauCeti.Iwasawa.charIdeal_ne_bot (M := M) (A := O⟦X⟧)
    (by rw [hchar, h0, Ideal.span_singleton_eq_bot])
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspan := hchar.symm.trans (TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM)
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hmon : (TauCeti.Iwasawa.charPoly O M).Monic := TauCeti.Iwasawa.monic_charPoly
  have hP_ne : (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (coeff (R := O) (TauCeti.Iwasawa.charPoly O M).natDegree) h0
    rw [Polynomial.coeff_coe, hmon.coeff_natDegree, map_zero] at hc
    exact one_ne_zero hc
  have hWF : ((TauCeti.Iwasawa.charPoly O M : O⟦X⟧) * 1).IsWeierstrassFactorization
      (TauCeti.Iwasawa.charPoly O M) 1 :=
    ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly, isUnit_one, rfl⟩
  have hdeg := hWF.natDegree_eq_lambdaInvariant
  rw [mul_one] at hdeg
  have hlam := congrArg PowerSeries.lambdaInvariant hw
  rwa [PowerSeries.lambdaInvariant_mul hF0 w.ne_zero,
    PowerSeries.lambdaInvariant_eq_zero_of_isUnit w.isUnit, add_zero,
    PowerSeries.lambdaInvariant_C_mul (pow_ne_zero _ hϖ.ne_zero), ← hdeg,
    ← TauCeti.Iwasawa.lambdaInvariant_def] at hlam

end ZeroSetBounds

/-- The set $\mathcal{E}_u(M) \subseteq \mathbb{Z}$ of integer twists $k$ for which the twisted
coinvariant quotient $M / (u^k(1 + X) - 1) M$ is infinite. -/
@[expose] def exceptionalTwistSet {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O)
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] : Set ℤ :=
  {k : ℤ | ¬ Finite (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M)}

section InfiniteOrderPrincipalUnit

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

omit [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] in
private lemma injective_zpow_neg_sub_one {u : principalUnits O} (hu_inf : ¬ IsOfFinOrder (u : Oˣ)) :
    Function.Injective (fun k : ℤ ↦ (((u ^ (-k) : principalUnits O) : Oˣ) : O) - 1) := by
  intro k₁ k₂ h
  dsimp only at h
  have hval : ((u : Oˣ) ^ (-k₁)) = ((u : Oˣ) ^ (-k₂)) :=
    Units.ext (by simpa [Subgroup.coe_zpow] using sub_left_inj.mp h)
  by_contra hne
  have hdiff : -k₁ - (-k₂) ≠ 0 := by omega
  have hzpow : (u : Oˣ) ^ (-k₁ - (-k₂)) = 1 := by
    rw [zpow_sub, hval, mul_inv_cancel]
  exact hu_inf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨-k₁ - (-k₂), hdiff, hzpow⟩)

/-- **Coates–Lichtenbaum finiteness of exceptional twists** for any torsion-free principal unit $u$
and finitely generated torsion $\Lambda$-module $M$. -/
theorem finite_exceptionalTwistSet {u : principalUnits O} (hu_inf : ¬ IsOfFinOrder (u : Oˣ))
    {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    (exceptionalTwistSet u M).Finite := by
  have _ : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := O⟦X⟧) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F, hF_span⟩ : ∃ F : O⟦X⟧, TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have hF0 : F ≠ 0 := fun h0 ↦ TauCeti.Iwasawa.charIdeal_ne_bot (M := M) (A := O⟦X⟧)
    (by rw [hF_span, h0, Ideal.span_singleton_eq_bot])
  let φ : ℤ → O := fun k ↦ (((u ^ (-k) : principalUnits O) : Oˣ) : O) - 1
  have hsub : exceptionalTwistSet u M ⊆ φ ⁻¹' maximalIdealZeroSet F := fun k hk ↦ by
    have h0 : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F = 0 := by
      by_contra hne
      exact hk (((tfae_coates_lichtenbaum_finiteness u k hM hF_span).out 1 6).mp hne)
    exact ⟨coe_sub_one_mem_maximalIdeal (u ^ (-k)), h0⟩
  exact ((finite_maximalIdealZeroSet hF0).preimage (injective_zpow_neg_sub_one hu_inf).injOn).subset
    hsub

/-- **Cardinality bound on exceptional twists:**
$\# \mathcal{E}_u(M) \le \# Z_{\mathfrak{m}}(F) \le \lambda_{\mathcal{O}}(M)$. -/
theorem ncard_exceptionalTwistSet_le_zeros_and_lambdaInvariant {u : principalUnits O}
    (hu_inf : ¬ IsOfFinOrder (u : Oˣ)) {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    (exceptionalTwistSet u M).ncard ≤ (maximalIdealZeroSet F).ncard ∧
      (maximalIdealZeroSet F).ncard ≤ TauCeti.Iwasawa.lambdaInvariant O M := by
  have _ : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := O⟦X⟧) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hF0 : F ≠ 0 := fun h0 ↦ TauCeti.Iwasawa.charIdeal_ne_bot (M := M) (A := O⟦X⟧)
    (by rw [hchar, h0, Ideal.span_singleton_eq_bot])
  let φ : ℤ → O := fun k ↦ (((u ^ (-k) : principalUnits O) : Oˣ) : O) - 1
  have hle₁ : (exceptionalTwistSet u M).ncard ≤ (maximalIdealZeroSet F).ncard :=
    Set.ncard_le_ncard_of_injOn φ
      (fun k hk ↦ by
        have h0 : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F = 0 := by
          by_contra hne
          exact hk (((tfae_coates_lichtenbaum_finiteness u k hM hchar).out 1 6).mp hne)
        exact ⟨coe_sub_one_mem_maximalIdeal (u ^ (-k)), h0⟩)
      (injective_zpow_neg_sub_one hu_inf).injOn (finite_maximalIdealZeroSet hF0)
  exact ⟨hle₁, (ncard_maximalIdealZeroSet_le_lambdaInvariant hF0).trans_eq
    (lambdaInvariant_eq_module_lambdaInvariant hM hchar)⟩

/-- **Asymptotic finiteness for all sufficiently large $|k|$:** both $M[u^k(1 + X) - 1]$ and
$M / (u^k(1 + X) - 1) M$ are finite for every $k \in \mathbb{Z}$ with $|k| \ge K_0$. -/
theorem exists_natAbs_ge_finite_twisted_coinvariants {u : principalUnits O}
    (hu_inf : ¬ IsOfFinOrder (u : Oˣ)) {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    ∃ K₀ : ℕ, ∀ k : ℤ, K₀ ≤ k.natAbs →
      Finite (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))) ∧
        Finite (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) := by
  have _ : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := O⟦X⟧) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F, hF_span⟩ : ∃ F : O⟦X⟧, TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  let s := (finite_exceptionalTwistSet hu_inf hM).toFinset
  refine ⟨s.sup Int.natAbs + 1, fun k hk ↦ ?_⟩
  have hfin_quot :
      Finite (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) := by
    by_contra hinf
    have hmem : k ∈ s := (Set.Finite.mem_toFinset _).mpr hinf
    have hle : k.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    omega
  exact ⟨((tfae_coates_lichtenbaum_finiteness u k hM hF_span).out 6 5).mp hfin_quot, hfin_quot⟩

/-- **Twist $k = 1$ specialization:** whenever $F(u^{-1} - 1) \neq 0$, both $M[u(1 + X) - 1]$ and
$M / (u(1 + X) - 1) M$ are finite. -/
theorem finite_twisted_coinvariants_at_one (u : principalUnits O) {M : Type*} [AddCommGroup M]
    [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) F ≠ 0) :
    Finite (Submodule.torsionBy O⟦X⟧ M (twistSeries ((u : Oˣ) : O))) ∧
      Finite (QuotSMulTop (twistSeries ((u : Oˣ) : O)) M) := by
  have hne1 : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-1 : ℤ))) F ≠ 0 := by
    rwa [evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) F]
  have h := tfae_coates_lichtenbaum_finiteness u 1 hM hchar
  have ht := (h.out 1 5).mp hne1
  have hq := (h.out 1 6).mp hne1
  rw [zpow_one] at ht hq
  exact ⟨ht, hq⟩

end InfiniteOrderPrincipalUnit

/-- Over $\mathbb{Z}_p$ for odd prime $p$, every nontrivial principal unit
$u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$ satisfies $u^k - 1 \neq 0$ for all $k \neq 0$. -/
theorem padicInt_zpow_sub_one_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {u : principalUnits ℤ_[p]} (hu1 : u ≠ 1) {k : ℤ} (hk : k ≠ 0) :
    (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 := by
  have hu_mem : (u : ℤ_[p]ˣ) ∈ TauCeti.unitsPrincipal p 1 :=
    principalUnits_padicInt_eq p ▸ u.2
  have hu_ne : (u : ℤ_[p]ˣ) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
  have hu_inf : ¬ IsOfFinOrder (u : ℤ_[p]ˣ) :=
    TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal one_pos (fun h2 ↦ absurd h2 hp) hu_mem hu_ne
  intro hsub
  have hz1 : (u : ℤ_[p]ˣ) ^ k = 1 :=
    Units.ext (by simpa [Subgroup.coe_zpow] using sub_eq_zero.mp hsub)
  exact hu_inf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, hk, hz1⟩)

/-- **Coates–Lichtenbaum finiteness of exceptional twists over
$\mathbb{Z}_p\llbracket X \rrbracket$** for odd $p$ and any
$u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$. -/
theorem padicInt_finite_exceptionalTwistSet {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {u : principalUnits ℤ_[p]} (hu1 : u ≠ 1) {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    (exceptionalTwistSet u M).Finite ∧
      (exceptionalTwistSet u M).ncard ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := by
  have hu_inf : ¬ IsOfFinOrder (u : ℤ_[p]ˣ) :=
    TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal one_pos (fun h2 ↦ absurd h2 hp)
      (principalUnits_padicInt_eq p ▸ u.2) (fun h ↦ hu1 (Subtype.ext h))
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F, hF_span⟩ : ∃ F : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {F} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  obtain ⟨h1, h2⟩ := ncard_exceptionalTwistSet_le_zeros_and_lambdaInvariant hu_inf hM hF_span
  exact ⟨finite_exceptionalTwistSet hu_inf hM, h1.trans h2⟩

end ExceptionalTwistsFiniteness

/-! ### 3. Concrete $\mathbb{Z}_p\llbracket X \rrbracket$ Non-Vacuity Witnesses and Sharpness -/

section PadicConcreteWitnesses

private lemma subsingleton_torsionBy_twist_quotient_span {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (u : principalUnits O) {F : O⟦X⟧}
    (hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) F ≠ 0) :
    Subsingleton
      (Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {F}) (twistSeries ((u : Oˣ) : O))) := by
  refine subsingleton_of_forall_eq 0 fun ⟨q, hq⟩ ↦ Subtype.ext ?_
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Submodule.mem_torsionBy_iff] at hq
  change Ideal.Quotient.mk (Ideal.span {F}) (twistSeries ((u : Oˣ) : O) * h) = 0 at hq
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have htr := congrArg (twistRingEquiv (u⁻¹).2) hr
  rw [map_mul, map_mul, twistRingEquiv_inv_twistSeries u.2] at htr
  have hc0 : (twistRingEquiv (u⁻¹).2 F).constantCoeff *
      (twistRingEquiv (u⁻¹).2 r).constantCoeff = 0 := by
    have hc := congrArg (constantCoeff (R := O)) htr.symm
    rwa [map_mul, map_mul, constantCoeff_X, zero_mul] at hc
  have hF0 : (twistRingEquiv (u⁻¹).2 F).constantCoeff ≠ 0 :=
    (constantCoeff_twistRingEquiv (u⁻¹).2 F).trans_ne hne
  obtain ⟨r', hr'⟩ := PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp hc0).resolve_left hF0)
  rw [hr'] at htr
  have hmul : twistRingEquiv (u⁻¹).2 h = twistRingEquiv (u⁻¹).2 F * r' :=
    mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination htr)
  have hh := congrArg (twistRingEquiv u.2) hmul
  rw [map_mul, ← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, hh⟩)

/-- **Concrete witness 1 ($M_0 = \mathbb{Z}_p\llbracket X \rrbracket / (X)$, $u = 1 + p$):**
untwisted coinvariants $M_0 / X M_0$ are infinite, whereas the $k = 1$ twisted coinvariants are
finite of exact $\mathbb{Z}_p$-length $1$ and cardinality $p$. -/
theorem padicInt_quotient_X_twist_one_finiteness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let M₀ := Λ ⧸ Ideal.span {(X : Λ)}
    Nontrivial M₀ ∧ Infinite (QuotSMulTop (X : Λ) M₀) ∧
      Subsingleton (Submodule.torsionBy Λ M₀ (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p]))) ∧
      Finite (QuotSMulTop (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])) M₀) ∧
      (Module.length ℤ_[p] (QuotSMulTop (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])) M₀)).toNat = 1 ∧
      Nat.card (QuotSMulTop (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])) M₀) = p := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let M₀ := Λ ⧸ Ideal.span {(X : Λ)}
  have _ : UniqueFactorizationMonoid Λ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := Λ) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hnt : Nontrivial M₀ := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
      PowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hM₀_tors : Module.IsTorsion Λ M₀ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
  have hchar : TauCeti.Iwasawa.charIdeal Λ M₀ = Ideal.span {(X : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton PowerSeries.X_ne_zero
  have hinf0 : Infinite (QuotSMulTop (X : Λ) M₀) := by
    rw [← not_finite_iff_infinite]
    intro hfin0
    have hfin0' : Finite (QuotSMulTop
        (twistSeries (((u ^ (0 : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M₀) := by
      simpa using hfin0
    have hne0 := ((tfae_coates_lichtenbaum_finiteness u 0 hM₀_tors hchar).out 6 1).mp hfin0'
    simp at hne0
  set v : ℤ_[p] := (((u⁻¹ : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
  have huv : (1 + (p : ℤ_[p])) * (v - 1) = -(p : ℤ_[p]) := by
    have hmul : (((u : ℤ_[p]ˣ) : ℤ_[p])) * v = 1 := Units.mul_inv u.1
    rw [coe_padicOneAddP] at hmul
    linear_combination hmul
  have hu_val : ((u.1 : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := coe_padicOneAddP p
  have hassoc : Associated (v - 1) (p : ℤ_[p]) :=
    ⟨-u.1, by rw [Units.val_neg, hu_val]; linear_combination -huv⟩
  have hval : IsDiscreteValuationRing.addVal ℤ_[p]
      (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) (X : Λ)) = 1 := by
    rw [evalAtMaximalIdeal_X, (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p]
  have hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) (X : Λ) ≠ 0 :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mp (by rw [hval]; exact ENat.one_ne_top)
  have hsub : Subsingleton (Submodule.torsionBy Λ M₀ (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p]))) :=
    subsingleton_torsionBy_twist_quotient_span u hne
  have hfin1 := (finite_twisted_coinvariants_at_one u hM₀_tors hchar hne).2
  have hne1 : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-1 : ℤ))) (X : Λ) ≠ 0 := by
    rwa [evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) (X : Λ)]
  have hlen1 := twisted_eulerChar_length_toNat u 1 hM₀_tors hchar hne1
  have hcard1 := twisted_eulerChar_natCard u 1 hM₀_tors hchar hne1
  rw [zpow_one, evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) (X : Λ),
    hval, ENat.toNat_one] at hlen1 hcard1
  rw [Module.length_eq_zero_iff.mpr hsub, ENat.toNat_zero, zero_add] at hlen1
  have hcard_tors :
      Nat.card (Submodule.torsionBy Λ M₀ (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p]))) = 1 :=
    Nat.card_unique
  rw [hcard_tors, one_mul, PadicInt.card_residueField, pow_one] at hcard1
  exact ⟨hnt, hinf0, hsub, hfin1, hlen1, hcard1⟩

/-- **Concrete witness 2 ($M_1 = \mathbb{Z}_p\llbracket X \rrbracket / (X - p)$, $p \ge 3$,
$u = 1 + p$, $k = 1$):** horizontal Weierstrass quotient with exact twisted coinvariant length $1$
and cardinality $p$. -/
theorem padicInt_quotient_X_sub_p_twist_one_finiteness {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let M₁ := Λ ⧸ Ideal.span {(X - PowerSeries.C (p : ℤ_[p]) : Λ)}
    Nontrivial M₁ ∧ Module.IsTorsion Λ M₁ ∧
      Subsingleton (Submodule.torsionBy Λ M₁ (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p]))) ∧
      Finite (QuotSMulTop (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])) M₁) ∧
      (Module.length ℤ_[p] (QuotSMulTop (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])) M₁)).toNat = 1 ∧
      Nat.card (QuotSMulTop (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])) M₁) = p := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let F : Λ := X - PowerSeries.C (p : ℤ_[p])
  let M₁ := Λ ⧸ Ideal.span {F}
  have _ : UniqueFactorizationMonoid Λ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := Λ) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hF_ne : F ≠ 0 := fun h ↦ by
    have hc := congrArg (coeff (R := ℤ_[p]) 1) h
    have hC : coeff (R := ℤ_[p]) 1 (PowerSeries.C (p : ℤ_[p])) = 0 := by rw [coeff_C]; rfl
    rw [map_sub, coeff_one_X, hC, sub_zero, map_zero] at hc
    exact one_ne_zero hc
  have hnt : Nontrivial M₁ := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
      PowerSeries.isUnit_iff_constantCoeff]
    simp [F, PadicInt.irreducible_p.not_isUnit]
  have hM₁_tors : Module.IsTorsion Λ M₁ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hF_ne)
  have hchar : TauCeti.Iwasawa.charIdeal Λ M₁ = Ideal.span {F} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF_ne
  set v : ℤ_[p] := (((u⁻¹ : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
  have huv : (1 + (p : ℤ_[p])) * ((v - 1) - (p : ℤ_[p])) = -(p : ℤ_[p]) * (2 + (p : ℤ_[p])) := by
    have hmul : (((u : ℤ_[p]ˣ) : ℤ_[p])) * v = 1 := Units.mul_inv u.1
    rw [coe_padicOneAddP] at hmul
    linear_combination hmul
  have hu2p : IsUnit (2 + (p : ℤ_[p])) := by
    rw [show (2 + (p : ℤ_[p])) = ((2 + p : ℕ) : ℤ_[p]) by push_cast; ring,
      PadicInt.isUnit_natCast_iff]
    intro hdvd
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by omega) (Nat.dvd_add_self_right.mp hdvd)
    omega
  have hassoc : Associated ((v - 1) - (p : ℤ_[p])) (p : ℤ_[p]) := by
    refine ⟨-u.1 * hu2p.unit⁻¹, ?_⟩
    rw [Units.val_mul, Units.val_neg, coe_padicOneAddP, ← mul_assoc]
    have hspec : (2 + (p : ℤ_[p])) * ((hu2p.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
      Units.mul_inv hu2p.unit
    calc ((v - 1) - (p : ℤ_[p])) * -(1 + (p : ℤ_[p])) * ((hu2p.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
        = ((p : ℤ_[p]) * (2 + (p : ℤ_[p]))) * ((hu2p.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
            congr 1; linear_combination -huv
      _ = (p : ℤ_[p]) := by rw [mul_assoc, hspec, mul_one]
  have hval : IsDiscreteValuationRing.addVal ℤ_[p]
      (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) F) = 1 := by
    rw [show evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) F = (v - 1) - (p : ℤ_[p]) by
      simp [F, v],
      (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p]
  have hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) F ≠ 0 :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mp (by rw [hval]; exact ENat.one_ne_top)
  have hsub : Subsingleton (Submodule.torsionBy Λ M₁ (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p]))) :=
    subsingleton_torsionBy_twist_quotient_span u hne
  have hfin1 := (finite_twisted_coinvariants_at_one u hM₁_tors hchar hne).2
  have hne1 : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-1 : ℤ))) F ≠ 0 := by
    rwa [evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) F]
  have hlen1 := twisted_eulerChar_length_toNat u 1 hM₁_tors hchar hne1
  have hcard1 := twisted_eulerChar_natCard u 1 hM₁_tors hchar hne1
  rw [zpow_one, evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) F,
    hval, ENat.toNat_one] at hlen1 hcard1
  rw [Module.length_eq_zero_iff.mpr hsub, ENat.toNat_zero, zero_add] at hlen1
  have hcard_tors :
      Nat.card (Submodule.torsionBy Λ M₁ (twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p]))) = 1 :=
    Nat.card_unique
  rw [hcard_tors, one_mul, PadicInt.card_residueField, pow_one] at hcard1
  exact ⟨hnt, hM₁_tors, hsub, hfin1, hlen1, hcard1⟩

/-- **Sharpness counterexample ($M_{\mathrm{bad}} = \mathbb{Z}_p\llbracket X \rrbracket /
((1 + p)(1 + X) - 1)$, $p \ge 3$):** $M_{\mathrm{bad}}$ is a nontrivial finitely generated torsion
$\Lambda$-module whose characteristic generator vanishes at $u^{-1} - 1$, so at $k = 1$ its twisted
coinvariant quotient $M_{\mathrm{bad}} / (u(1 + X) - 1) M_{\mathrm{bad}} \simeq_{\mathbb{Z}_p}
\mathbb{Z}_p$ is infinite, whereas for every $k \neq 1$ the $k$-th twisted coinvariants are
finite. -/
theorem padicInt_quotient_twistSeries_sharpness_counterexample {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let θ₁ := twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])
    let M_bad := Λ ⧸ Ideal.span {θ₁}
    Nontrivial M_bad ∧ Module.IsTorsion Λ M_bad ∧
      TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {θ₁} ∧
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) θ₁ = 0 ∧
      Nonempty (QuotSMulTop θ₁ M_bad ≃ₗ[ℤ_[p]] ℤ_[p]) ∧
      Infinite (QuotSMulTop θ₁ M_bad) ∧
      ∀ k : ℤ, k ≠ 1 → Finite
        (QuotSMulTop (twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M_bad) := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let θ₁ : Λ := twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])
  let M_bad := Λ ⧸ Ideal.span {θ₁}
  have _ : UniqueFactorizationMonoid Λ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := Λ) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hθ_ne : θ₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (constantCoeff (R := ℤ_[p])) h0
    rw [constantCoeff_twistSeries, coe_padicOneAddP, add_sub_cancel_left, map_zero] at hc
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hc
  have hnt : Nontrivial M_bad := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
      PowerSeries.isUnit_iff_constantCoeff, constantCoeff_twistSeries, coe_padicOneAddP,
      add_sub_cancel_left]
    exact PadicInt.irreducible_p.not_isUnit
  have hM_tors : Module.IsTorsion Λ M_bad :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hθ_ne)
  have hchar : TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {θ₁} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hθ_ne
  have hroot : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) θ₁ = 0 := by
    have hdvd := (twistSeries_zpow_dvd_iff u.2 1 θ₁).mp (by rw [zpow_one])
    rwa [evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) θ₁] at hdvd
  let ev : Λ →ₗ[ℤ_[p]] ℤ_[p] :=
    (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹)).toLinearMap
  have hev_surj : Function.Surjective ev := fun a ↦
    ⟨PowerSeries.C a, evalAtMaximalIdeal_C (coe_sub_one_mem_maximalIdeal u⁻¹) a⟩
  have hev_ker : LinearMap.ker ev = (Ideal.span {θ₁}).restrictScalars ℤ_[p] := by
    ext g
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    change evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u⁻¹) g = 0 ↔ θ₁ ∣ g
    have hdvd := twistSeries_zpow_dvd_iff u.2 1 g
    rw [zpow_one, evalAtMaximalIdeal_congr (by simp) _ (coe_sub_one_mem_maximalIdeal u⁻¹) g] at hdvd
    exact hdvd.symm
  have hbot : θ₁ • (⊤ : Submodule Λ M_bad) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩)
  let eBad : QuotSMulTop θ₁ M_bad ≃ₗ[ℤ_[p]] ℤ_[p] :=
    ((Submodule.quotEquivOfEqBot _ hbot).restrictScalars ℤ_[p]).trans
      ((Submodule.Quotient.restrictScalarsEquiv ℤ_[p] (Ideal.span {θ₁})).symm.trans
        ((Submodule.quotEquivOfEq _ _ hev_ker.symm).trans
          (ev.quotKerEquivOfSurjective hev_surj)))
  have hinf : Infinite (QuotSMulTop θ₁ M_bad) :=
    Infinite.of_injective eBad.symm eBad.symm.injective
  refine ⟨hnt, hM_tors, hchar, hroot, ⟨eBad⟩, hinf, fun k hk ↦ ?_⟩
  have hk_ne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) θ₁ ≠ 0 := by
    have hval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) θ₁ =
        (((u ^ (1 - k) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
      simp only [θ₁, twistSeries_def, map_sub, map_mul, evalAtMaximalIdeal_C, map_add, map_one,
        evalAtMaximalIdeal_X, Subgroup.coe_zpow]
      rw [add_sub_cancel, ← Units.val_mul, show u.1 * u.1 ^ (-k) = u.1 ^ (1 - k) by
        rw [sub_eq_add_neg, zpow_add, zpow_one]]
    rw [hval]
    exact padicInt_zpow_sub_one_ne_zero (by omega) (padicOneAddP_ne_one p) (by omega)
  exact ((tfae_coates_lichtenbaum_finiteness u k hM_tors hchar).out 1 6).mp hk_ne

end PadicConcreteWitnesses

end PaperLib.Iwasawa.LambdaTorsionFiniteness

end
