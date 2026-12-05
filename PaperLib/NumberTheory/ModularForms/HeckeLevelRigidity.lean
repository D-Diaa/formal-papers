/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
public import TauCeti.NumberTheory.NumberField.ResidueDegree

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.Data.Nat.ExactDivisor
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.LFunctions.Data.Basic
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Ramified
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Vanishing
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Level Rigidity of Weight-One Newforms Matching Imaginary Quadratic Ray-Class Characters

This module proves level-rigidity results comparing Dirichlet characters, GL(2) weight-one
newforms, and primitive ray-class characters of imaginary quadratic fields when their local Euler
factors agree away from a finite modulus.

## Main results

* `PaperLib.ModularForm.dirichletConductor_dvd_of_eq_on_primes`: if a Dirichlet character `χ`
  modulo `M` agrees with a primitive Dirichlet character `ψ` modulo `D` at all primes `p ∤ N`
  (`N ≠ 0`), then `D ∣ M`.
* `PaperLib.ModularForm.level_eq_of_newform_away_from_level_eq_rayClass`: if a weight-`1` newform
  `g` of level `M ∣ |discr F| * N(𝔣)` matches a primitive ray-class character `ψ` of an imaginary
  quadratic field `F` away from `|discr F| * N(𝔣)`, and `ψ` satisfies the additional hypotheses
  `hψ_conj_cond` (conductor compatibility with `ψ⁻¹`), `hψ_int` (behaviour on rational integers),
  and `hψ_dual` (equality of norm coefficients of `ψ⁻¹` and `ψ`), then `M = |discr F| * N(𝔣)`.

## References

* E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. **97**, 210–242.
* T. Miyake (1989), *Modular Forms*, Springer, §4.6 and §4.8.
* W.-C. W. Li (1975), *Newforms and functional equations*, Math. Ann. **212**, 285–315.
-/

public section

open Complex CongruenceSubgroup Filter IsDedekindDomain Matrix.SpecialLinearGroup NumberField
  TauCeti TauCeti.LFunctions UpperHalfPlane
open scoped BigOperators ComplexConjugate NumberField Topology

namespace PaperLib.ModularForm

/-! ### 1. Dirichlet conductor divisibility from prime agreement -/

/-- If a complex Dirichlet character `χ` modulo `M` agrees with a primitive complex Dirichlet
character `ψ` modulo `D` at all primes not dividing a nonzero integer `N`, then `D ∣ M`. -/
theorem dirichletConductor_dvd_of_eq_on_primes {N M D : ℕ} [NeZero N] [NeZero M] [NeZero D]
    (χ : DirichletCharacter ℂ M) (ψ : DirichletCharacter ℂ D) (hψ : ψ.IsPrimitive)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N → χ p = ψ p) : D ∣ M := by
  have hev : ∀ᶠ p : ℕ in cofinite, p.Prime → χ p = ψ p := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop N] with p hpN hp
    exact h p hp fun hdvd ↦ (Nat.le_of_dvd (NeZero.pos N) hdvd).not_gt hpN
  rw [← (DirichletCharacter.isPrimitive_def ψ).mp hψ,
    ← DirichletCharacter.conductor_eq_of_eventually_apply_prime_eq hev]
  exact χ.conductor_dvd_level

/-! ### 2. Local Euler factors and quadratic prime splitting -/

private noncomputable def heightOnePrimesAbove (F : Type*) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (TauCeti.primesDividing F (p : ℤ) (Int.natCast_ne_zero.mpr hp.ne_zero)).filter
    fun P ↦ TauCeti.rationalPrimeBelow P = p

private theorem mem_heightOnePrimesAbove_iff {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 F)) :
    P ∈ heightOnePrimesAbove F hp ↔ TauCeti.rationalPrimeBelow P = p := by
  simp only [heightOnePrimesAbove, Finset.mem_filter, TauCeti.mem_primesDividing,
    and_iff_right_iff_imp]; intro h; rw [h]

private theorem mem_heightOnePrimesAbove_of_natCast_mem {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 F)) (hP : (p : 𝓞 F) ∈ P.asIdeal) :
    P ∈ heightOnePrimesAbove F hp :=
  (mem_heightOnePrimesAbove_iff hp P).mpr ((Nat.prime_dvd_prime_iff_eq
    (TauCeti.prime_rationalPrimeBelow P) hp).mp (Int.natCast_dvd_natCast.mp
      ((P.intCast_mem_asIdeal_iff (p : ℤ)).mp (by simpa using hP))))

private theorem span_int_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
  ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.ne_zero])

private theorem heightOnePrimesAbove_image_asIdeal {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (hfin : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).Finite) :
    (heightOnePrimesAbove F hp).image HeightOneSpectrum.asIdeal = hfin.toFinset := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := span_int_isMaximal hp
  ext Q; rw [Finset.mem_image, hfin.mem_toFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP, rfl⟩; exact ⟨P.isPrime, ⟨by
      rw [TauCeti.under_eq_span_rationalPrimeBelow, (mem_heightOnePrimesAbove_iff hp P).mp hP]⟩⟩
  · rintro ⟨hQp, hQover⟩; let _ := hQp; let _ := hQover
    refine ⟨TauCeti.NumberField.heightOneSpectrumOfLiesOver p Q,
      mem_heightOnePrimesAbove_of_natCast_mem hp _ ?_,
      TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal p Q⟩
    rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal]
    simpa using (hQover.over ▸ Ideal.mem_span_singleton_self (p : ℤ) : (p : ℤ) ∈ Ideal.under ℤ Q)

private theorem heightOnePrimesAbove_ncard_primesOver (F : Type*) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = (heightOnePrimesAbove F hp).card := by
  classical
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := span_int_isMaximal hp
  have hfin := IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [Set.ncard_eq_toFinset_card _ hfin, ← heightOnePrimesAbove_image_asIdeal hp hfin,
    Finset.card_image_of_injective _ fun _ _ h ↦ HeightOneSpectrum.ext h]

private theorem sum_ramification_inertia_heightOnePrimesAbove (F : Type*) [Field F]
    [NumberField F] {p : ℕ} (hp : p.Prime) :
    ∑ P ∈ heightOnePrimesAbove F hp,
      P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ = Module.finrank ℚ F := by
  classical
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := span_int_isMaximal hp
  have hfin := IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 F)
  let _ := hfin.fintype
  rw [← NumberField.RingOfIntegers.rank F,
    ← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F),
    ← Finset.sum_image (f := fun Q : Ideal (𝓞 F) ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h), heightOnePrimesAbove_image_asIdeal hp hfin]
  exact (Finset.sum_bij (fun q _ ↦ q.1) (fun q _ ↦ hfin.mem_toFinset.mpr q.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun Q hQ ↦ ⟨⟨Q, hfin.mem_toFinset.mp hQ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_inertiaDeg_heightOnePrimesAbove_le (F : Type*) [Field F] [NumberField F]
    (hFdeg : Module.finrank ℚ F = 2) {p : ℕ} (hp : p.Prime) :
    ∑ P ∈ heightOnePrimesAbove F hp, P.asIdeal.inertiaDeg ℤ ≤ 2 := by
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp [hp.ne_zero]
  have hle : ∑ P ∈ heightOnePrimesAbove F hp, P.asIdeal.inertiaDeg ℤ ≤
      ∑ P ∈ heightOnePrimesAbove F hp, P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ :=
    Finset.sum_le_sum fun P hP ↦ by
      let _ := P.isPrime
      let _ : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(by
        rw [TauCeti.under_eq_span_rationalPrimeBelow, (mem_heightOnePrimesAbove_iff hp P).mp hP] :
          Ideal.under ℤ P.asIdeal = Ideal.span {(p : ℤ)}).symm⟩
      have he_pos : 0 < P.asIdeal.ramificationIdx ℤ := Nat.pos_of_ne_zero <| by
        rw [← Ideal.ramificationIdx'_eq_ramificationIdx (R := ℤ) (S := 𝓞 F)
          (p := Ideal.span {(p : ℤ)}) (q := P.asIdeal) hp0]
        exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal hp0
      simpa using Nat.mul_le_mul_right (P.asIdeal.inertiaDeg ℤ) he_pos
  rwa [sum_ramification_inertia_heightOnePrimesAbove F hp, hFdeg] at hle

section RayWeightHelpers
open GlobalNumberFields (RayClassCharacter)
open TauCeti.IdealArithmeticFunction
  (localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq localArithmeticFactor_apply_pow
    normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor)

private theorem toUnitaryIdealWeight_inv_apply {F : Type*} [Field F] [NumberField F]
    (ψ : PrimitiveRayClassCharacter F) (I : Ideal (𝓞 F)) :
    ψ⁻¹.character.toUnitaryIdealWeight.1 I =
      starRingEnd ℂ (ψ.character.toUnitaryIdealWeight.1 I) := by
  classical
  rw [PrimitiveRayClassCharacter.character_inv, RayClassCharacter.val_toUnitaryIdealWeight,
    RayClassCharacter.val_toUnitaryIdealWeight]
  change (ψ.character⁻¹).toMultiplicativeIdealWeight I =
    starRingEnd ℂ (ψ.character.toMultiplicativeIdealWeight I)
  by_cases hI : Ideal.IsPrimeTo I ψ.conductor.support
  · have hIinv : Ideal.IsPrimeTo I ψ⁻¹.conductor.support := by
      simpa [PrimitiveRayClassCharacter.conductor_inv] using hI
    have hmem : I ∈ GlobalNumberFields.integralIdealsPrimeTo ψ.conductor :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hI)
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hIinv,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hI]
    have hpow : ((ψ.character.onIdeals ⟨I, hmem⟩ : ℂˣ) : ℂ) ^
        Nat.card (GlobalNumberFields.RayClassGroup ψ.conductor) = 1 := by
      rw [← Units.val_pow_eq_pow_val, RayClassCharacter.onIdeals_apply, ← map_pow,
        pow_card_eq_one', map_one, Units.val_one]
    have hinv : ((ψ.character⁻¹.onIdeals ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
        (Ideal.isPrimeTo_iff.mp hIinv)⟩ : ℂˣ) : ℂ) =
        (((ψ.character.onIdeals ⟨I, hmem⟩ : ℂˣ) : ℂ))⁻¹ := by
      simp [RayClassCharacter.onIdeals_apply]
    rw [hinv]; exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne')
  · have hIinv : ¬ Ideal.IsPrimeTo I ψ⁻¹.conductor.support := by
      simpa [PrimitiveRayClassCharacter.conductor_inv] using hI
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hIinv,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hI, map_zero]

private theorem normCoeff_inv_apply {F : Type*} [Field F] [NumberField F]
    (ψ : PrimitiveRayClassCharacter F) (n : ℕ) :
    TauCeti.normCoeff F ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
      starRingEnd ℂ
        (TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) := by
  rw [show ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction =
      star ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction from by
    ext I; simp only [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply, Pi.star_apply]
    exact toUnitaryIdealWeight_inv_apply ψ (I : Ideal (𝓞 F)), TauCeti.normCoeff_star_apply]; rfl

private def MatchesRayAway {F : Type*} [Field F] [NumberField F]
    (hFdeg : Module.finrank ℚ F = 2) (chi : PrimitiveRayClassCharacter F)
    {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1) : Prop :=
  chi.conductor.infinitePart = ∅ ∧
  (∀ d : ℤ, IsCoprime d (Ideal.absNorm chi.conductor.finitePart : ℤ) →
    TauCeti.LFunctions.finiteMulChar chi.character
      (Ideal.Quotient.mk chi.conductor.finitePart (d : 𝓞 F)) = 1) ∧
  (∀ p : ℕ, p.Prime →
    ¬ p ∣ (NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart →
    f.dirichletLift p =
      ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg)) p : ℂ)) ∧
  (∀ p : ℕ, p.Prime →
    ¬ p ∣ (NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart →
    (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p =
      TauCeti.normCoeff F chi.character.toUnitaryIdealWeight.toIdealArithmeticFunction p)

private theorem toUnitaryIdealWeight_span_natCast_eq_one {F : Type*} [Field F] [NumberField F]
    {hFdeg : Module.finrank ℚ F = 2} {chi : PrimitiveRayClassCharacter F}
    {M : ℕ} [NeZero M] {f : HeckeRing.GL2.Newform M 1} (hm : MatchesRayAway hFdeg chi f)
    {p : ℕ} (hp : p.Prime) (hp_cond : ¬ p ∣ Ideal.absNorm chi.conductor.finitePart) :
    chi.character.toUnitaryIdealWeight.1 (Ideal.span {(p : 𝓞 F)}) = 1 := by
  have hsign : ∀ g : chi.conductor.infinitePart → ℤˣ,
      ((TauCeti.LFunctions.infiniteSignChar chi.character g : ℂˣ) : ℂ) = 1 := fun g ↦ by
    rw [show g = 1 from by ext w; exact False.elim (Finset.notMem_empty w.1 (hm.1 ▸ w.2)),
      map_one, Units.val_one]
  rw [TauCeti.LFunctions.toUnitaryIdealWeight_span_singleton chi.character
    (Nat.cast_ne_zero.mpr hp.ne_zero),
    show TauCeti.LFunctions.finiteMulChar chi.character
      (Ideal.Quotient.mk chi.conductor.finitePart (p : 𝓞 F)) = 1 by
      simpa only [Int.cast_natCast] using hm.2.1 (p : ℤ)
        (Int.isCoprime_iff_nat_coprime.mpr <| by simpa using hp.coprime_iff_not_dvd.mpr hp_cond),
    one_mul, hsign]

private noncomputable def formEulerPoly {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1)
    (p : ℕ) (X : ℂ) : ℂ :=
  1 - (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p * X + f.dirichletLift p * X ^ 2

private noncomputable def rayEulerPoly {F : Type*} [Field F] [NumberField F]
    (chi : PrimitiveRayClassCharacter F) {p : ℕ} (hp : p.Prime) (X : ℂ) : ℂ :=
  ∏ P ∈ heightOnePrimesAbove F hp,
    (1 - chi.character.toUnitaryIdealWeight.1 P.asIdeal * X ^ (P.asIdeal.inertiaDeg ℤ))

private theorem rayEulerPoly_eq_formEulerPoly_of_not_dvd {F : Type*} [Field F] [NumberField F]
    {hFdeg : Module.finrank ℚ F = 2} {chi : PrimitiveRayClassCharacter F}
    {M : ℕ} [NeZero M] {f : HeckeRing.GL2.Newform M 1} (hm : MatchesRayAway hFdeg chi f)
    {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ (NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart)
    (X : ℂ) : rayEulerPoly chi hp X = formEulerPoly f p X := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp_disc : ¬ p ∣ (NumberField.discr F).natAbs := fun h ↦ hpN (dvd_mul_of_dvd_left h _)
  have hp_cond : ¬ p ∣ Ideal.absNorm chi.conductor.finitePart :=
    fun h ↦ hpN (dvd_mul_of_dvd_right h _)
  have hnot_ram : p ∉ NumberField.ramifiedPrimes F := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp]
    exact fun h ↦ hp_disc (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))
  have hunram := (NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hp).mp
    (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hp_disc))
  have he1 : ∀ P ∈ heightOnePrimesAbove F hp, P.asIdeal.ramificationIdx ℤ = 1 := fun P hP ↦
    (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunram) P.asIdeal
      ⟨by rw [TauCeti.under_eq_span_rationalPrimeBelow, (mem_heightOnePrimesAbove_iff hp P).mp hP]⟩
  have hsum_f : ∑ P ∈ heightOnePrimesAbove F hp, P.asIdeal.inertiaDeg ℤ = 2 := by
    simpa only [← hFdeg, ← sum_ramification_inertia_heightOnePrimesAbove F hp] using
      Finset.sum_congr rfl fun P hP ↦ by rw [he1 P hP, one_mul]
  have hspan_one := toUnitaryIdealWeight_span_natCast_eq_one hm hp hp_cond
  have hcoeff_p := normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor (K := F)
    (TauCeti.UnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction
      chi.character.toUnitaryIdealWeight) hp (heightOnePrimesAbove F hp)
    (mem_heightOnePrimesAbove_of_natCast_mem hp) 1
  rw [pow_one] at hcoeff_p
  have ha_p := hm.2.2.2 p hp hpN; have hχ_p := hm.2.2.1 p hp hpN
  rcases NumberField.ncard_primesOver_eq_one_or_eq_two hFdeg p with hnc1 | hnc2
  · obtain ⟨P, hPT⟩ :=
      Finset.card_eq_one.mp (by rw [← heightOnePrimesAbove_ncard_primesOver F hp, hnc1])
    have hP_below := (mem_heightOnePrimesAbove_iff hp P).mp (hPT ▸ Finset.mem_singleton_self P)
    have hf_eq : P.asIdeal.inertiaDeg ℤ = 2 := by simpa [hPT] using hsum_f
    have hnorm_P : Ideal.absNorm P.asIdeal = p ^ 2 := by
      rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hP_below, hf_eq]
    have hP_span : P.asIdeal = Ideal.span {(p : 𝓞 F)} := by
      simpa [hP_below] using TauCeti.asIdeal_eq_span_singleton_of_absNorm_eq_pow_finrank
        (by rw [hnorm_P, hFdeg, hP_below] :
          Ideal.absNorm P.asIdeal = TauCeti.rationalPrimeBelow P ^ Module.finrank ℚ F)
    have hcoeff_zero : (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p = 0 := by
      rw [ha_p, hcoeff_p, hPT, Finset.prod_singleton]
      exact localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ P fun ⟨n, hn⟩ ↦ by
        rw [hnorm_P, ← pow_mul] at hn
        have := (Nat.pow_right_injective hp.two_le) (hn.trans (pow_one p).symm); omega
    have hchar_neg : f.dirichletLift p = -1 := by
      rw [hχ_p, (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff
        hFdeg p).mpr ⟨hnot_ram, hnc1⟩]; norm_num
    rw [rayEulerPoly, hPT, Finset.prod_singleton, hf_eq, hP_span, hspan_one, one_mul,
      formEulerPoly, hcoeff_zero, hchar_neg]; ring
  · obtain ⟨P₁, P₂, hne, hPT⟩ :=
      Finset.card_eq_two.mp (by rw [← heightOnePrimesAbove_ncard_primesOver F hp, hnc2])
    have hP₁ : P₁ ∈ heightOnePrimesAbove F hp := hPT ▸ by simp
    have hP₂ : P₂ ∈ heightOnePrimesAbove F hp := hPT ▸ by simp
    rw [hPT, Finset.sum_pair hne] at hsum_f
    have := Ideal.inertiaDeg_pos P₁.asIdeal ℤ; have := Ideal.inertiaDeg_pos P₂.asIdeal ℤ
    have hf1 : P₁.asIdeal.inertiaDeg ℤ = 1 := by omega
    have hf2 : P₂.asIdeal.inertiaDeg ℤ = 1 := by omega
    have hnorm {P} (hP : P ∈ heightOnePrimesAbove F hp) (hf : P.asIdeal.inertiaDeg ℤ = 1) :
        Ideal.absNorm P.asIdeal = p := by
      rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, (mem_heightOnePrimesAbove_iff hp P).mp hP,
        hf, pow_one]
    have hprod_span : P₁.asIdeal * P₂.asIdeal = Ideal.span {(p : 𝓞 F)} := by
      have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := span_int_isMaximal hp
      have hfin := IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 F)
      let _ := hfin.fintype
      have hfac := Ideal.map_algebraMap_eq_finsetProd_pow (S := ℤ) (R := 𝓞 F)
        (p := Ideal.span {(p : ℤ)}) (by simp [hp.ne_zero])
      have him := heightOnePrimesAbove_image_asIdeal hp hfin
      rw [hPT, Finset.image_insert, Finset.image_singleton] at him
      rw [Ideal.map_span, Set.image_singleton, (Set.Finite.toFinset_eq_toFinset hfin).symm, ← him,
        Finset.prod_pair (fun h ↦ hne (HeightOneSpectrum.ext h)), he1 P₁ hP₁, he1 P₂ hP₂,
        pow_one, pow_one] at hfac
      simpa using hfac.symm
    have hchi_mul : chi.character.toUnitaryIdealWeight.1 P₁.asIdeal *
        chi.character.toUnitaryIdealWeight.1 P₂.asIdeal = 1 := by
      rw [← map_mul chi.character.toUnitaryIdealWeight.1, hprod_span, hspan_one]
    have hdiv : Nat.divisorsAntidiagonal p = {(1, p), (p, 1)} := by
      ext ⟨a, b⟩; simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, hp.ne_zero, ne_eq, not_false_eq_true, and_true]
      refine ⟨fun hab ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
      rcases hp.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with rfl | rfl
      · exact Or.inl ⟨rfl, by simpa using hab⟩
      · exact Or.inr ⟨rfl, mul_left_cancel₀ hp.ne_zero (by simpa [mul_one] using hab)⟩
    have hloc1 (P) :
        chi.character.toUnitaryIdealWeight.toIdealArithmeticFunction.localArithmeticFactor
          P 1 = 1 := by
      simpa using localArithmeticFactor_apply_pow
        chi.character.toUnitaryIdealWeight.toIdealArithmeticFunction P 0
    have hloc_p {P : HeightOneSpectrum (𝓞 F)} (hN : Ideal.absNorm P.asIdeal = p) :
        chi.character.toUnitaryIdealWeight.toIdealArithmeticFunction.localArithmeticFactor
          P p = chi.character.toUnitaryIdealWeight.1 P.asIdeal := by
      have hpow := localArithmeticFactor_apply_pow
        chi.character.toUnitaryIdealWeight.toIdealArithmeticFunction P 1
      rwa [hN, pow_one, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        HeightOneSpectrum.coe_primeIdealPow, pow_one] at hpow
    have hcoeff_sum : (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p =
        chi.character.toUnitaryIdealWeight.1 P₁.asIdeal +
          chi.character.toUnitaryIdealWeight.1 P₂.asIdeal := by
      rw [ha_p, hcoeff_p, hPT, Finset.prod_pair hne, ArithmeticFunction.mul_apply, hdiv,
        Finset.sum_pair (by simp [hp.ne_one.symm]), hloc1 P₁, hloc_p (hnorm hP₁ hf1),
        hloc1 P₂, hloc_p (hnorm hP₂ hf2), one_mul, mul_one, add_comm]
    have hchar_one : f.dirichletLift p = 1 := by
      rw [hχ_p, (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hFdeg p).mpr
        hnc2]; norm_num
    rw [rayEulerPoly, hPT, Finset.prod_pair hne, hf1, hf2, pow_one, formEulerPoly, hcoeff_sum,
      hchar_one]; linear_combination X ^ 2 * hchi_mul

/-! ### 3. Euler product identity, non-triviality `ψ ≠ 1`, and global continuation -/

private theorem natCast_pow_cpow (a n : ℕ) (z : ℂ) : ((a ^ n : ℕ) : ℂ) ^ z = ((a : ℂ) ^ z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (a ^ n), ← Complex.ofReal_natCast a,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

private theorem finset_prod_natCast_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z = ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ih, Nat.cast_mul]
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using
      (Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (f a))
        (Nat.cast_nonneg (∏ i ∈ s, f i)) z).symm

private theorem hasProd_ne_zero {β : Type*} {u : β → ℂ} {a : ℂ}
    (hu : HasProd u a) (ha : a ≠ 0) (b : β) : u b ≠ 0 := by
  classical
  intro hb; refine ha (tendsto_nhds_unique hu (tendsto_const_nhds.congr' ?_))
  exact Eventually.mono (eventually_atTop.mpr ⟨{b}, fun _ hs ↦
    Finset.prod_eq_zero (hs (Finset.mem_singleton_self b)) hb⟩) fun _ h ↦ h.symm

private noncomputable def badPrimesFinset (N : ℕ) : Finset Nat.Primes :=
  N.primeFactors.attach.map
    ⟨fun x : ↥N.primeFactors ↦ (⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩ : Nat.Primes),
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.1) h)⟩

private theorem mem_badPrimesFinset_iff {N : ℕ} [NeZero N] (p : Nat.Primes) :
    p ∈ badPrimesFinset N ↔ (p : ℕ) ∣ N := by
  refine ⟨fun hp ↦ ?_, fun hpN ↦ Finset.mem_map.mpr
    ⟨⟨p.1, Nat.mem_primeFactors.mpr ⟨p.2, hpN, NeZero.ne N⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  rcases Finset.mem_map.mp hp with ⟨⟨q, hq⟩, _, hqp⟩
  exact (congrArg (fun x : Nat.Primes ↦ x.1) hqp) ▸ Nat.dvd_of_mem_primeFactors hq

private theorem prod_badPrimesFinset {N : ℕ} [NeZero N] (f : ℕ → ℕ) :
    ∏ p ∈ badPrimesFinset N, f p.1 = ∏ p ∈ N.primeFactors, f p :=
  Finset.prod_bij (fun p _ ↦ p.1)
    (fun p hp ↦ Nat.mem_primeFactors.mpr ⟨p.2, (mem_badPrimesFinset_iff p).mp hp, NeZero.ne N⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩,
      (mem_badPrimesFinset_iff ⟨p, _⟩).mpr (Nat.dvd_of_mem_primeFactors hp), rfl⟩) (fun _ _ ↦ rfl)

private noncomputable def formBadEulerProd {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1)
    (N : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ badPrimesFinset N, formEulerPoly f p.1 ((p.1 : ℂ) ^ (-z))

private noncomputable def rayBadEulerProd {F : Type*} [Field F] [NumberField F]
    (chi : PrimitiveRayClassCharacter F) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ badPrimesFinset N, rayEulerPoly chi p.2 ((p.1 : ℂ) ^ (-z))

private theorem differentiable_formBadEulerProd {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1)
    (N : ℕ) : Differentiable ℂ (formBadEulerProd f N) :=
  Differentiable.fun_finsetProd fun p _ ↦ by
    have := differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr p.2.ne_zero))
    unfold formEulerPoly; fun_prop

private theorem differentiable_rayBadEulerProd {F : Type*} [Field F] [NumberField F]
    (chi : PrimitiveRayClassCharacter F) (N : ℕ) : Differentiable ℂ (rayBadEulerProd chi N) :=
  Differentiable.fun_finsetProd fun p _ ↦ Differentiable.fun_finsetProd fun _ _ ↦ by
    have := differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr p.2.ne_zero))
    fun_prop

private theorem rayClass_eulerProduct_hasProd_primes {F : Type*} [Field F] [NumberField F]
    (chi : PrimitiveRayClassCharacter F) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (rayEulerPoly chi p.2 ((p.1 : ℂ) ^ (-s)))⁻¹)
      (heckeLFunctionC chi.character s) := by
  classical
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
    chi.character.toUnitaryIdealWeight hs
  rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
  have hprod := TauCeti.MultiplicativeIdealWeight.hasProd_eulerFactor
    chi.character.toUnitaryIdealWeight.1 hsum
  rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    ← TauCeti.LFunctions.heckeLFunctionC_eq_LSeries _ hs] at hprod
  let e : (Σ p : Nat.Primes, heightOnePrimesAbove F p.2) ≃ HeightOneSpectrum (𝓞 F) :=
    { toFun := fun x ↦ x.2.1
      invFun := fun P ↦ ⟨⟨TauCeti.rationalPrimeBelow P, TauCeti.prime_rationalPrimeBelow P⟩,
        ⟨P, (mem_heightOnePrimesAbove_iff (TauCeti.prime_rationalPrimeBelow P) P).mpr rfl⟩⟩
      left_inv := fun ⟨⟨_, pp⟩, ⟨P, hP⟩⟩ ↦ by
        have hp := (mem_heightOnePrimesAbove_iff pp P).mp hP; subst hp; rfl
      right_inv := fun _ ↦ rfl }
  refine (HasProd.sigma_of_finite (e.hasProd_iff.mpr hprod)).congr_fun fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [rayEulerPoly, ← Finset.prod_inv_distrib, ← Finset.prod_coe_sort (heightOnePrimesAbove F p.2)]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have he : e ⟨p, P⟩ = P.1 := rfl; rw [he]; congr 1
  rw [← natCast_pow_cpow, TauCeti.absNorm_eq_rationalPrimeBelow_pow,
    (mem_heightOnePrimesAbove_iff p.2 P.1).mp P.2, Complex.cpow_neg,
    div_eq_mul_inv, RayClassCharacter.val_toUnitaryIdealWeight]

private theorem form_mul_badProd_eq_ray_mul_badProd_of_three_halves_lt_re
    {F : Type*} [Field F] [NumberField F] {hFdeg : Module.finrank ℚ F = 2}
    {chi : PrimitiveRayClassCharacter F} {M : ℕ} [NeZero M] {f : HeckeRing.GL2.Newform M 1}
    (hm : MatchesRayAway hFdeg chi f) {s : ℂ} (hs : 3 / 2 < s.re) :
    ModularForm.L Int.one_pos f.toCuspForm s * formBadEulerProd f
        ((NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart) s =
      heckeLFunctionC chi.character s * rayBadEulerProd chi
        ((NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart) s := by
  classical
  set N := (NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart
  have : NeZero N := ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
    (Ideal.absNorm_eq_zero_iff.not.mpr chi.conductor.finitePart_ne_bot)⟩
  have hs1 : 1 < s.re := by linarith
  have hs_form : ((1 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  have hprod_form := f.L_eulerProduct_hasProd Int.one_pos hs_form
  have hform_congr : (fun p : Nat.Primes ↦ (formEulerPoly f p.1 ((p.1 : ℂ) ^ (-s)))⁻¹) =
      fun p : Nat.Primes ↦ (1 - (qExpansion 1 f.toCuspForm).coeff p.1 * (p.1 : ℂ) ^ (-s) +
        f.dirichletLift p.1 * (p.1 : ℂ) ^ ((1 : ℤ) - 1) * (p.1 : ℂ) ^ (-2 * s))⁻¹ := by
    funext p; have h2 : ((p.1 : ℂ) ^ (-s)) ^ 2 = (p.1 : ℂ) ^ (-2 * s) := by
      rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.2.ne_zero)]; congr 1; ring
    rw [formEulerPoly, sub_self, zpow_zero, mul_one, h2]
  rw [← hform_congr] at hprod_form
  have hprod_ray := rayClass_eulerProduct_hasProd_primes chi hs1
  have hray_ne : heckeLFunctionC chi.character s ≠ 0 := by
    have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
      chi.character.toUnitaryIdealWeight hs1
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
    rw [TauCeti.LFunctions.heckeLFunctionC_eq_LSeries _ hs1,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.MultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm _ hsum
  let S := badPrimesFinset N
  let uf : Nat.Primes → ℂ := fun p ↦ (formEulerPoly f p.1 ((p.1 : ℂ) ^ (-s)))⁻¹
  let uchi : Nat.Primes → ℂ := fun p ↦ (rayEulerPoly chi p.2 ((p.1 : ℂ) ^ (-s)))⁻¹
  have hfin (u : Nat.Primes → ℂ) (v : ℂ) (hv : (∏ p ∈ S, (u p)⁻¹) = v) :
      HasProd (fun p : Nat.Primes ↦ if p ∈ S then (u p)⁻¹ else 1) v := by
    rw [← hv, Finset.prod_congr rfl fun p hp ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm]
    exact hasProd_prod_of_ne_finset_one fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
  have hm1 := hprod_form.mul (hfin uf (formBadEulerProd f N s)
    (Finset.prod_congr rfl fun _ _ ↦ inv_inv _))
  have hm2 := hprod_ray.mul (hfin uchi (rayBadEulerProd chi N s)
    (Finset.prod_congr rfl fun _ _ ↦ inv_inv _))
  have hEq : (fun p : Nat.Primes ↦ uf p * if p ∈ S then (uf p)⁻¹ else 1) =
      fun p : Nat.Primes ↦ uchi p * if p ∈ S then (uchi p)⁻¹ else 1 := by
    funext p; by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte]
      rw [mul_inv_cancel₀ (hasProd_ne_zero hprod_form (f.L_ne_zero_of_lt_re Int.one_pos hs_form) p),
        mul_inv_cancel₀ (hasProd_ne_zero hprod_ray hray_ne p)]
    · simp only [hp, ↓reduceIte, mul_one]; dsimp only [uf, uchi]; congr 1
      exact (rayEulerPoly_eq_formEulerPoly_of_not_dvd hm p.2
        ((mem_badPrimesFinset_iff p).not.mp hp) _).symm
  rw [hEq] at hm1; exact hm1.unique hm2

private theorem ray_ne_one_of_form_match {F : Type*} [Field F] [NumberField F]
    {hFdeg : Module.finrank ℚ F = 2} (ψ : PrimitiveRayClassCharacter F)
    {M : ℕ} [NeZero M] {g : HeckeRing.GL2.Newform M 1} (hm : MatchesRayAway hFdeg ψ g) :
    ψ ≠ 1 := by
  intro h1; subst h1
  let χ₁ : PrimitiveRayClassCharacter F := 1
  let N := (NumberField.discr F).natAbs * Ideal.absNorm χ₁.conductor.finitePart
  have hunit_one : χ₁.character.toUnitaryIdealWeight.toIdealArithmeticFunction = 1 := by
    rw [PrimitiveRayClassCharacter.character_one,
      ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
    ext I; simp [χ₁, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      RayClassCharacter.val_toUnitaryIdealWeight, RayClassCharacter.toMultiplicativeIdealWeight_one,
      TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply, GlobalNumberFields.Modulus.support_one]
  have hEq_1 : Set.EqOn
      (fun s ↦ ModularForm.L Int.one_pos g.toCuspForm s * formBadEulerProd g N s)
      (fun s ↦ TauCeti.LFunctions.dedekindZetaC F s * rayBadEulerProd χ₁ N s)
      {s : ℂ | 1 < s.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun s _ ↦ ((CuspForm.differentiable_L Int.one_pos g.toCuspForm).mul
        (differentiable_formBadEulerProd g N)).analyticAt s)
      (fun s hs ↦ (TauCeti.LFunctions.analyticOnNhd_dedekindZetaC_compl_one s
        (fun h ↦ by subst h; norm_num at hs)).mul
        ((differentiable_rayBadEulerProd χ₁ N).analyticAt s))
      (convex_halfSpace_re_gt 1).isPreconnected (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})
      (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)) fun s (hs : 3 / 2 < s.re) ↦ by
        have h := form_mul_badProd_eq_ray_mul_badProd_of_three_halves_lt_re hm hs
        rwa [TauCeti.LFunctions.heckeLFunctionC_eq_LSeries _ (by linarith : 1 < s.re), hunit_one,
          ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
          ← TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta (by linarith : 1 < s.re)] at h)
  have ht_lhs : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) *
      (ModularForm.L Int.one_pos g.toCuspForm t * formBadEulerProd g N t))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ ((t : ℂ) - 1) *
        (ModularForm.L Int.one_pos g.toCuspForm t * formBadEulerProd g N t) :=
      (Complex.continuous_ofReal.sub continuous_const).mul
        (((CuspForm.differentiable_L Int.one_pos g.toCuspForm).continuous.mul
          (differentiable_formBadEulerProd g N).continuous).comp Complex.continuous_ofReal)
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have ht_rhs : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) *
      (ModularForm.L Int.one_pos g.toCuspForm t * formBadEulerProd g N t)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue F : ℂ) * rayBadEulerProd χ₁ N 1)) := by
    refine ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (K := F)).mul
      ((((differentiable_rayBadEulerProd χ₁ N).continuous.comp
        Complex.continuous_ofReal).tendsto 1).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have h1 := hEq_1 (by simpa using ht : 1 < (t : ℂ).re); dsimp only at h1
    rw [h1, TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta (by simpa using ht)]
    dsimp only [Function.comp_apply]; ring
  have hbad_ne : rayBadEulerProd χ₁ N 1 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun P _ h0 ↦ ?_
    have hP1 : χ₁.character.toUnitaryIdealWeight.1 P.asIdeal = 1 := by
      simp [χ₁, PrimitiveRayClassCharacter.character_one,
        RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_one,
        TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply, P.ne_bot]
    rw [hP1, one_mul, sub_eq_zero] at h0
    have hlt : ‖(((p.1 : ℕ) : ℂ) ^ (-1 : ℂ)) ^ (P.asIdeal.inertiaDeg ℤ)‖ < 1 := by
      rw [norm_pow, ← Complex.ofReal_natCast p.1,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.2.pos), Complex.neg_re,
        Complex.one_re, Real.rpow_neg_one]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))
        (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne'
    exact hlt.ne (by rw [← h0, norm_one])
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_pos F).ne')
    hbad_ne (tendsto_nhds_unique ht_rhs ht_lhs)

private theorem form_mul_badProd_eq_ray_mul_badProd
    {F : Type*} [Field F] [NumberField F] {hFdeg : Module.finrank ℚ F = 2}
    {chi : PrimitiveRayClassCharacter F} (hchi_ne : chi ≠ 1)
    {M : ℕ} [NeZero M] {f : HeckeRing.GL2.Newform M 1} (hm : MatchesRayAway hFdeg chi f)
    (z : ℂ) :
    ModularForm.L Int.one_pos f.toCuspForm z * formBadEulerProd f
        ((NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart) z =
      heckeLFunctionC chi.character z * rayBadEulerProd chi
        ((NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart) z :=
  let N := (NumberField.discr F).natAbs * Ideal.absNorm chi.conductor.finitePart
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w _ ↦ ((CuspForm.differentiable_L Int.one_pos f.toCuspForm).mul
      (differentiable_formBadEulerProd f N)).analyticAt w)
    (fun w _ ↦ ((TauCeti.LFunctions.differentiable_heckeLFunctionC
      ((TauCeti.LFunctions.primitive_character_eq_one_iff chi).not.mpr hchi_ne)).mul
      (differentiable_rayBadEulerProd chi N)).analyticAt w)
    isPreconnected_univ (Set.mem_univ 2)
    (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)) fun w (hw : 3 / 2 < w.re) ↦
      form_mul_badProd_eq_ray_mul_badProd_of_three_halves_lt_re hm hw) (Set.mem_univ z)

end RayWeightHelpers

/-! ### 4. Functional equation comparison -/

private theorem gammaℂ_ne_zero_of_re_not_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z.re ≠ -(m : ℝ)) :
    Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    (Complex.Gamma_ne_zero fun m h ↦ hz m (by simpa using congrArg Complex.re h))

private theorem gammaℂ_one_sub_ne_zero_of_strip {z : ℂ} (hz1 : 3 / 2 < z.re) (hz2 : z.re < 2) :
    Gammaℂ (1 - z) ≠ 0 :=
  gammaℂ_ne_zero_of_re_not_neg_nat fun m hm ↦ by
    rcases m with _ | m
    · simp at hm; linarith
    · have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      simp at hm; linarith

private theorem gammaℂ_ne_zero_of_pos_re {z : ℂ} (hz : 0 < z.re) : Gammaℂ z ≠ 0 :=
  gammaℂ_ne_zero_of_re_not_neg_nat fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem form_functional_eq_ratio {M : ℕ} [NeZero M] (g : HeckeRing.GL2.Newform M 1)
    {z : ℂ} (hz1 : 3 / 2 < z.re) (hz2 : z.re < 2) :
    ModularForm.L Int.one_pos g.toCuspForm (1 - z) * Gammaℂ (1 - z) * (M : ℂ) ^ ((1 - z) / 2) =
      (Complex.I * g.frickePseudoEigenvalue) *
        ModularForm.L Int.one_pos g.conj.toCuspForm z * Gammaℂ z * (M : ℂ) ^ (z / 2) := by
  have hfe := CuspForm.frickeCompletedL_functional_equation_gamma1 g.toCuspForm z
  rw [g.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul,
    CuspForm.frickeCompletedL_smul, CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ Int.one_pos,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ Int.one_pos] at hfe
  simp only [Nat.toPNat, PNat.mk_coe, Int.cast_one, zpow_one] at hfe
  have hΛz : ModularForm.Λ Int.one_pos g.conj.toCuspForm z =
      ModularForm.L Int.one_pos g.conj.toCuspForm z * Gammaℂ z / 2 := by
    rw [ModularForm.L_apply_of_ne_zero Int.one_pos g.conj.toCuspForm
      (by intro h; rw [h] at hz1; norm_num at hz1)]
    field_simp [gammaℂ_ne_zero_of_pos_re (by linarith : 0 < z.re)]
  have hΛ1z : ModularForm.Λ Int.one_pos g.toCuspForm (1 - z) =
      ModularForm.L Int.one_pos g.toCuspForm (1 - z) * Gammaℂ (1 - z) / 2 := by
    rw [ModularForm.L_apply_of_ne_zero Int.one_pos g.toCuspForm
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)]
    field_simp [gammaℂ_one_sub_ne_zero_of_strip hz1 hz2]
  rw [hΛ1z, hΛz] at hfe; linear_combination 2 * hfe

private theorem ray_functional_eq_ratio {F : Type*} [Field F] [NumberField F]
    (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    (ψ : PrimitiveRayClassCharacter F) (hψ_ne : ψ ≠ 1) (hψ_inf : ψ.conductor.infinitePart = ∅)
    (hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n)
    {z : ℂ} (hz1 : 3 / 2 < z.re) (hz2 : z.re < 2) :
    let N := (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart
    heckeLFunctionC ψ.character (1 - z) * Gammaℂ (1 - z) * (N : ℂ) ^ ((1 - z) / 2) =
      rayClassRootNumber ψ * heckeLFunctionC ψ.character z * Gammaℂ z * (N : ℂ) ^ (z / 2) := by
  intro N
  have hC := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hFdisc (by omega)
  have hR : NumberField.InfinitePlace.nrRealPlaces F = 0 := by
    have hsum : NumberField.InfinitePlace.nrRealPlaces F +
        2 * NumberField.InfinitePlace.nrComplexPlaces F = Module.finrank ℚ F :=
      NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
    omega
  have hγ_eq : ∀ w : ℂ, (rayClassLFunctionData ψ).gammaFactor w = Gammaℂ w := fun w ↦ by
    rw [rayClassLFunctionData_gammaFactor, hR, hψ_inf, Finset.card_empty, Nat.sub_zero,
      pow_zero, pow_zero, one_mul, one_mul, hC, pow_one]
  have hdual_γ : (rayClassLFunctionData ψ).dual.gammaFactor z = Gammaℂ z := by
    rw [AnalyticLFunctionData.gammaFactor_dual, hγ_eq, Complex.Gammaℂ_conj]; simp
  have hfe := (rayClassLFunctionData_hasFunctionalEquation ψ).completed_eq
    (1 - z) (by simp [hψ_ne]) (by simp [hψ_ne])
  have hM := rayClassLFunctionData_hasMeromorphicContinuation ψ
  rw [sub_sub_cancel,
    PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction hM
      (by simp [hψ_ne]) (by rw [hγ_eq]; exact gammaℂ_one_sub_ne_zero_of_strip hz1 hz2),
    PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction hM.dual
      (by simp [hψ_ne]) (by rw [hdual_γ]; exact gammaℂ_ne_zero_of_pos_re (by linarith : 0 < z.re)),
    hγ_eq, hdual_γ, rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ,
    PaperLib.LSeries.dual_lFunction, rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ,
    rayClassLFunctionData_rootNumber, rayClassLFunctionData_conductor,
    AnalyticLFunctionData.dual_conductor, rayClassLFunctionData_conductor] at hfe
  have hdual_val : starRingEnd ℂ (heckeLFunctionC ψ.character (starRingEnd ℂ z)) =
      heckeLFunctionC ψ.character z := by
    rw [heckeLFunctionC_eq_LSeries _ (by simpa using (by linarith : 1 < z.re)),
      heckeLFunctionC_eq_LSeries _ (by linarith : 1 < z.re), LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, ← normCoeff_inv_apply,
        hψ_dual n]
      congr 1
      have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm
      change (starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ z)) = (n : ℂ) ^ z
      rw [← Complex.conj_natCast n, ← Complex.cpow_conj _ _ harg]; simp
  rw [hdual_val] at hfe; change _ = _ at hfe; linear_combination hfe

private theorem cpow_bad_ratio_identity
    {F : Type*} [Field F] [NumberField F] {hFdeg : Module.finrank ℚ F = 2}
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (hψ_ne : ψ ≠ 1)
    {M : ℕ} [NeZero M] (g : HeckeRing.GL2.Newform M 1) (hm : MatchesRayAway hFdeg ψ g)
    (hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) :
    let N := (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart
    ∃ C₁ : ℂ, C₁ ≠ 0 ∧ ∀ z : ℂ,
      (M : ℂ) ^ z * formBadEulerProd g N (1 - z) * rayBadEulerProd ψ N z =
        C₁ * (N : ℂ) ^ z * rayBadEulerProd ψ N (1 - z) * formBadEulerProd g.conj N z := by
  intro N
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr <|
    mul_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
      (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)
  have hc_g_ne : Complex.I * g.frickePseudoEigenvalue ≠ 0 := mul_ne_zero Complex.I_ne_zero
    fun h0 ↦ by have hn :=
      g.norm_frickePseudoEigenvalue; rw [h0, norm_zero] at hn; exact one_ne_zero hn.symm
  let C₁ : ℂ := (rayClassRootNumber ψ / (Complex.I * g.frickePseudoEigenvalue)) *
    ((M : ℂ) ^ ((1 : ℂ) / 2) * (N : ℂ) ^ (-((1 : ℂ) / 2)))
  have hC₁_ne : C₁ ≠ 0 := mul_ne_zero (div_ne_zero (rayClassRootNumber_ne_zero ψ) hc_g_ne)
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hM_ne))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hN_ne)))
  refine ⟨C₁, hC₁_ne, fun z ↦ ?_⟩
  have hD₀ := TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg
  have hm_conj : MatchesRayAway hFdeg ψ g.conj := by
    refine ⟨hm.1, hm.2.1, fun p hp hpN ↦ ?_, fun p hp hpN ↦ ?_⟩
    · rw [g.dirichletLift_conj, MulChar.inv_apply_eq_inv', hm.2.2.1 p hp hpN]
      rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD₀ p with h | h | h <;>
        simp [h]
    · rw [g.qExpansion_conj, PowerSeries.coeff_map, hm.2.2.2 p hp hpN, ← normCoeff_inv_apply,
        hψ_dual p]
  have hStrip : Set.EqOn
      (fun w ↦ (M : ℂ) ^ w * formBadEulerProd g N (1 - w) * rayBadEulerProd ψ N w)
      (fun w ↦ C₁ * (N : ℂ) ^ w * rayBadEulerProd ψ N (1 - w) * formBadEulerProd g.conj N w)
      {w : ℂ | 3 / 2 < w.re ∧ w.re < 2} := fun w ⟨hw1, hw2⟩ ↦ by
    dsimp only
    let Lg1 := ModularForm.L Int.one_pos g.toCuspForm (1 - w)
    let Lg2 := ModularForm.L Int.one_pos g.conj.toCuspForm w
    let Lψ1 := heckeLFunctionC ψ.character (1 - w); let Lψ2 := heckeLFunctionC ψ.character w
    let bg1 := formBadEulerProd g N (1 - w); let bg2 := formBadEulerProd g.conj N w
    let bψ1 := rayBadEulerProd ψ N (1 - w); let bψ2 := rayBadEulerProd ψ N w
    have hL1 : Lg1 * bg1 = Lψ1 * bψ1 := form_mul_badProd_eq_ray_mul_badProd hψ_ne hm (1 - w)
    have hL2 : Lg2 * bg2 = Lψ2 * bψ2 := form_mul_badProd_eq_ray_mul_badProd hψ_ne hm_conj w
    have hFE_g := form_functional_eq_ratio g hw1 hw2
    have hFE_ψ : Lψ1 * Gammaℂ (1 - w) * (N : ℂ) ^ ((1 - w) / 2) =
        rayClassRootNumber ψ * Lψ2 * Gammaℂ w * (N : ℂ) ^ (w / 2) :=
      ray_functional_eq_ratio hFdeg hFdisc ψ hψ_ne hm.1 hψ_dual hw1 hw2
    have hM_mul : (M : ℂ) ^ w * (M : ℂ) ^ ((1 - w) / 2) =
        (M : ℂ) ^ (w / 2) * (M : ℂ) ^ ((1 : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ hM_ne, ← Complex.cpow_add _ _ hM_ne]; congr 1; ring
    have hN_mul : (N : ℂ) ^ w * (N : ℂ) ^ ((1 - w) / 2) * (N : ℂ) ^ (-((1 : ℂ) / 2)) =
        (N : ℂ) ^ (w / 2) := by
      rw [← Complex.cpow_add _ _ hN_ne, ← Complex.cpow_add _ _ hN_ne]; congr 1; ring
    let cg := Complex.I * g.frickePseudoEigenvalue
    let U := Lg2 * Gammaℂ w * cg * (M : ℂ) ^ ((1 - w) / 2) * (N : ℂ) ^ ((1 - w) / 2)
    have hU_ne : U ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (g.conj.L_ne_zero_of_lt_re Int.one_pos (by norm_num; exact hw1))
      (gammaℂ_ne_zero_of_pos_re (by linarith : 0 < w.re))) hc_g_ne)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hM_ne))) (Complex.cpow_ne_zero_iff.mpr (Or.inl hN_ne))
    let rhs := (M : ℂ) ^ ((1 : ℂ) / 2) * (M : ℂ) ^ ((1 - w) / 2) * bψ1 *
      rayClassRootNumber ψ * Gammaℂ w * (N : ℂ) ^ (w / 2) * (Lg2 * bg2)
    have hU1 : U * ((M : ℂ) ^ w * bg1 * bψ2) = rhs := calc
      U * ((M : ℂ) ^ w * bg1 * bψ2) = (N : ℂ) ^ ((1 - w) / 2) * bψ2 * bg1 *
          ((cg * Lg2 * Gammaℂ w) * ((M : ℂ) ^ w * (M : ℂ) ^ ((1 - w) / 2))) := by
            dsimp only [U, cg]; ring
      _ = (M : ℂ) ^ ((1 : ℂ) / 2) * (N : ℂ) ^ ((1 - w) / 2) * bψ2 *
          ((Lg1 * bg1) * Gammaℂ (1 - w) * (M : ℂ) ^ ((1 - w) / 2)) := by
            rw [hM_mul, ← mul_assoc _ ((M : ℂ) ^ (w / 2)), ← hFE_g]; ring
      _ = (M : ℂ) ^ ((1 : ℂ) / 2) * (M : ℂ) ^ ((1 - w) / 2) * bψ1 * bψ2 *
          (Lψ1 * Gammaℂ (1 - w) * (N : ℂ) ^ ((1 - w) / 2)) := by rw [hL1]; ring
      _ = (M : ℂ) ^ ((1 : ℂ) / 2) * (M : ℂ) ^ ((1 - w) / 2) * bψ1 * rayClassRootNumber ψ *
          Gammaℂ w * (N : ℂ) ^ (w / 2) * (Lψ2 * bψ2) := by rw [hFE_ψ]; ring
      _ = rhs := by rw [← hL2]
    have hU2 : U * (C₁ * (N : ℂ) ^ w * bψ1 * bg2) = rhs := calc
      U * (C₁ * (N : ℂ) ^ w * bψ1 * bg2) = (cg * (rayClassRootNumber ψ / cg)) *
          (M : ℂ) ^ ((1 : ℂ) / 2) * (M : ℂ) ^ ((1 - w) / 2) * bψ1 * Gammaℂ w *
          ((N : ℂ) ^ w * (N : ℂ) ^ ((1 - w) / 2) * (N : ℂ) ^ (-((1 : ℂ) / 2))) *
          Lg2 * bg2 := by dsimp only [U, C₁, cg]; ring
      _ = rhs := by rw [mul_div_cancel₀ _ hc_g_ne, hN_mul]; dsimp only [rhs]; ring
    exact mul_left_cancel₀ hU_ne (hU1.trans hU2.symm)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w _ ↦ (((differentiable_id.const_cpow (Or.inl hM_ne)).mul ((differentiable_formBadEulerProd
      g N).comp (differentiable_const 1 |>.sub differentiable_id))).mul
      (differentiable_rayBadEulerProd ψ N)).analyticAt w)
    (fun w _ ↦ (((differentiable_const C₁ |>.mul (differentiable_id.const_cpow (Or.inl hN_ne))).mul
      ((differentiable_rayBadEulerProd ψ N).comp (differentiable_const 1 |>.sub
        differentiable_id))).mul (differentiable_formBadEulerProd g.conj N)).analyticAt w)
    isPreconnected_univ (Set.mem_univ _)
    (Filter.mem_of_superset (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      (by simp; constructor <;> norm_num : ((7 / 4 : ℝ) : ℂ) ∈ {w : ℂ | 3 / 2 < w.re ∧ w.re < 2}))
      hStrip) (Set.mem_univ z)

/-! ### 5. Polynomial extraction and bad-prime valuation comparison -/

section PolynomialExtraction

open Polynomial

private noncomputable def formPolyAtZ {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1)
    (p : ℕ) : Polynomial ℂ :=
  1 - C ((UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p) * X + C (f.dirichletLift p) * X ^ 2

private noncomputable def formPolyAtOneSub {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1)
    (p : ℕ) : Polynomial ℂ :=
  X ^ 2 - C ((UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p * (p : ℂ)⁻¹) * X +
    C (f.dirichletLift p * (p : ℂ) ^ (-2 : ℤ))

private noncomputable def rayPolyAtZ {F : Type*} [Field F] [NumberField F]
    (chi : PrimitiveRayClassCharacter F) {p : ℕ} (hp : p.Prime) : Polynomial ℂ :=
  ∏ P ∈ heightOnePrimesAbove F hp,
    (1 - C (chi.character.toUnitaryIdealWeight.1 P.asIdeal) * X ^ (P.asIdeal.inertiaDeg ℤ))

private noncomputable def rayPolyAtOneSub {F : Type*} [Field F] [NumberField F]
    (chi : PrimitiveRayClassCharacter F) {p : ℕ} (hp : p.Prime) : Polynomial ℂ :=
  X ^ (2 - ∑ P ∈ heightOnePrimesAbove F hp, P.asIdeal.inertiaDeg ℤ) *
    ∏ P ∈ heightOnePrimesAbove F hp, (X ^ (P.asIdeal.inertiaDeg ℤ) -
      C (chi.character.toUnitaryIdealWeight.1 P.asIdeal * ((p : ℂ)⁻¹) ^ (P.asIdeal.inertiaDeg ℤ)))

private theorem cpow_neg_one_sub {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (p : ℂ) ^ (-(1 - z)) = (p : ℂ)⁻¹ * ((p : ℂ) ^ (-z))⁻¹ := by
  rw [← Complex.cpow_neg, neg_neg, ← Complex.cpow_neg_one,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]; congr 1; ring

private theorem eval_formPolyAtOneSub {M : ℕ} [NeZero M] (f : HeckeRing.GL2.Newform M 1)
    {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (formPolyAtOneSub f p).eval ((p : ℂ) ^ (-z)) =
      ((p : ℂ) ^ (-z)) ^ 2 * formEulerPoly f p ((p : ℂ) ^ (-(1 - z))) := by
  have h2 : ((p : ℂ)⁻¹ * ((p : ℂ) ^ (-z))⁻¹) ^ 2 =
      (p : ℂ) ^ (-2 : ℤ) * (((p : ℂ) ^ (-z))⁻¹) ^ 2 := by rw [mul_pow]; congr 1; simp [zpow_neg]
  simp only [formPolyAtOneSub, formEulerPoly, eval_add, eval_sub, eval_pow, eval_X, eval_mul,
    eval_C, cpow_neg_one_sub hp z, h2]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))]

private theorem eval_rayPolyAtOneSub {F : Type*} [Field F] [NumberField F]
    (hFdeg : Module.finrank ℚ F = 2) (chi : PrimitiveRayClassCharacter F)
    {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (rayPolyAtOneSub chi hp).eval ((p : ℂ) ^ (-z)) =
      ((p : ℂ) ^ (-z)) ^ 2 * rayEulerPoly chi hp ((p : ℂ) ^ (-(1 - z))) := by
  have hu : (p : ℂ) ^ (-z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hfactor (P : HeightOneSpectrum (𝓞 F)) : ((p : ℂ) ^ (-z)) ^ (P.asIdeal.inertiaDeg ℤ) -
      chi.character.toUnitaryIdealWeight.1 P.asIdeal * ((p : ℂ)⁻¹) ^ (P.asIdeal.inertiaDeg ℤ) =
      ((p : ℂ) ^ (-z)) ^ (P.asIdeal.inertiaDeg ℤ) * (1 - chi.character.toUnitaryIdealWeight.1
        P.asIdeal * ((p : ℂ) ^ (-(1 - z))) ^ (P.asIdeal.inertiaDeg ℤ)) := by
    rw [cpow_neg_one_sub hp z, mul_pow, mul_sub, mul_one]; congr 1
    rw [mul_left_comm (((p : ℂ) ^ (-z)) ^ _), mul_left_comm (((p : ℂ) ^ (-z)) ^ _),
      ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
  rw [rayPolyAtOneSub, rayEulerPoly, eval_mul, eval_pow, eval_X, eval_prod]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  rw [Finset.prod_congr rfl fun P _ ↦ hfactor P, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (sum_inertiaDeg_heightOnePrimesAbove_le F hFdeg hp)]

private theorem poly_prod_eval_eq_sum {S : Finset Nat.Primes} {D : ℕ}
    (P : Nat.Primes → Polynomial ℂ) (hD : ∀ p ∈ S, (P p).natDegree ≤ D) (z : ℂ) :
    ∏ p ∈ S, (P p).eval ((p.1 : ℂ) ^ (-z)) = ∑ α ∈ S.pi (fun _ ↦ Finset.range (D + 1)),
      (∏ p ∈ S.attach, (P p.1).coeff (α p.1 p.2)) *
        ((∏ p ∈ S.attach, p.1.1 ^ α p.1 p.2 : ℕ) : ℂ) ^ (-z) := by
  classical
  have hterm (p : Nat.Primes) (hp : p ∈ S) : (P p).eval ((p.1 : ℂ) ^ (-z)) =
      ∑ i ∈ Finset.range (D + 1), (P p).coeff i * ((p.1 : ℂ) ^ (-z)) ^ i := by
    simpa [Nat.succ_eq_add_one] using
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hD p hp)) ((p.1 : ℂ) ^ (-z))
  rw [Finset.prod_congr rfl hterm, Finset.prod_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib, show ∏ x ∈ S.attach, ((x.1.1 : ℂ) ^ (-z)) ^ α x.1 x.2 =
    ∏ x ∈ S.attach, (((x.1.1 ^ α x.1 x.2 : ℕ) : ℂ)) ^ (-z) from
    Finset.prod_congr rfl fun x _ ↦ (natCast_pow_cpow x.1.1 (α x.1 x.2) (-z)).symm,
    finset_prod_natCast_cpow]

private theorem LSeries_finset_monom_eq {S : Finset Nat.Primes} {Idx : Finset (∀ p ∈ S, ℕ)}
    (monom : (∀ p ∈ S, ℕ) → ℕ) (hmonom_ne : ∀ α, monom α ≠ 0) (c : (∀ p ∈ S, ℕ) → ℂ) :
    let f : ℕ → ℂ := fun n ↦ ∑ α ∈ Idx, if monom α = n then c α else 0
    (∀ z : ℂ, LSeries f z = ∑ α ∈ Idx, c α * (monom α : ℂ) ^ (-z)) ∧
      LSeries.abscissaOfAbsConv f < ⊤ := by
  classical
  intro f; let Tset : Finset ℕ := Idx.image monom
  have hsupp : ∀ n ∉ Tset, f n = 0 := fun n hn ↦ Finset.sum_eq_zero fun α hα ↦
    ite_eq_right_iff.mpr fun heq ↦ absurd (Finset.mem_image.mpr ⟨α, hα, heq⟩) hn
  refine ⟨fun z ↦ ?_, lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
    fun _ _ ↦ summable_of_ne_finset_zero (s := Tset) fun n hn ↦ by simp [LSeries.term, hsupp n hn])
    (EReal.coe_lt_top 0)⟩
  rw [LSeries, tsum_eq_sum (s := Tset) fun n hn ↦ by simp [LSeries.term, hsupp n hn]]
  have hterm_n (n : ℕ) : LSeries.term f z n =
      ∑ α ∈ Idx, if monom α = n then c α * (monom α : ℂ) ^ (-z) else 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero]; exact (Finset.sum_eq_zero fun α _ ↦ by simp [hmonom_ne α]).symm
    · rw [LSeries.term_of_ne_zero hn]; dsimp only [f]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun α _ ↦ by
        split_ifs with h <;> simp [h, div_eq_mul_inv, Complex.cpow_neg]
  simp_rw [hterm_n]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α hα ↦ (Finset.sum_eq_single (monom α)
    (fun _ _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd (Finset.mem_image_of_mem monom hα) h)).trans
    (by simp)

private theorem poly_factor_relation_of_prod_eval_eq
    {S : Finset Nat.Primes} {A B : Nat.Primes → Polynomial ℂ}
    (hB : ∀ p ∈ S, B p ≠ 0) {C₁ : ℂ} (hC₁ : C₁ ≠ 0)
    (hEq : ∀ z : ℂ, ∏ p ∈ S, (A p).eval ((p.1 : ℂ) ^ (-z)) =
      C₁ * ∏ p ∈ S, (B p).eval ((p.1 : ℂ) ^ (-z))) :
    ∀ p ∈ S, ∃ lam : ℂ, lam ≠ 0 ∧ A p = C lam * B p := by
  classical
  let D : ℕ := S.sup fun p ↦ max (A p).natDegree (B p).natDegree
  have hDA {q} (hq : q ∈ S) : (A q).natDegree ≤ D :=
    (le_max_left _ _).trans (Finset.le_sup (f := fun p ↦ max (A p).natDegree (B p).natDegree) hq)
  have hDB {q} (hq : q ∈ S) : (B q).natDegree ≤ D :=
    (le_max_right _ _).trans (Finset.le_sup (f := fun p ↦ max (A p).natDegree (B p).natDegree) hq)
  let Idx : Finset (∀ p ∈ S, ℕ) := S.pi fun _ ↦ Finset.range (D + 1)
  let monom (α : ∀ p ∈ S, ℕ) : ℕ := ∏ p ∈ S.attach, p.1.1 ^ α p.1 p.2
  have hmonom_ne : ∀ α, monom α ≠ 0 :=
    fun α ↦ Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ p.1.2.ne_zero
  have hmonom_inj : ∀ α ∈ Idx, ∀ β ∈ Idx, monom α = monom β → α = β := fun α _ β _ hm ↦ by
    ext p hp
    have hval (γ : ∀ q ∈ S, ℕ) : (monom γ).factorization p.1 = γ p hp := by
      let rest := S.attach.erase ⟨p, hp⟩
      have hdvd (t : Finset {x // x ∈ S}) : p.1 ∣ ∏ q ∈ t, q.1.1 ^ γ q.1 q.2 →
          ∃ q ∈ t, p.1 ∣ q.1.1 ^ γ q.1 q.2 := by
        induction t using Finset.induction_on with
        | empty => simp [p.2.ne_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]; rintro h
          rcases p.2.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨q, hqs, hqd⟩ := ih h2; exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩
      have hndvd : ¬ p.1 ∣ ∏ q ∈ rest, q.1.1 ^ γ q.1 q.2 := fun hd ↦ by
        obtain ⟨q, hq, hdq⟩ := hdvd rest hd
        exact (Finset.ne_of_mem_erase hq) (Subtype.ext (Subtype.ext
          ((Nat.prime_dvd_prime_iff_eq p.2 q.1.2).mp (p.2.dvd_of_dvd_pow hdq)).symm))
      rw [show monom γ = p.1 ^ γ p hp * ∏ q ∈ rest, q.1.1 ^ γ q.1 q.2 from
          (Finset.mul_prod_erase S.attach (fun q ↦ q.1.1 ^ γ q.1 q.2)
            (Finset.mem_attach S ⟨p, hp⟩)).symm,
        Nat.factorization_mul (pow_ne_zero _ p.2.ne_zero) (Finset.prod_ne_zero_iff.mpr
          fun q _ ↦ pow_ne_zero _ q.1.2.ne_zero), Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_pow p.2, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    have hfac := congrArg (fun n ↦ n.factorization p.1) hm; rwa [hval α, hval β] at hfac
  let cL (α : ∀ p ∈ S, ℕ) := ∏ p ∈ S.attach, (A p.1).coeff (α p.1 p.2)
  let cR (α : ∀ p ∈ S, ℕ) := ∏ p ∈ S.attach, (B p.1).coeff (α p.1 p.2)
  obtain ⟨hL_fL, habL⟩ := LSeries_finset_monom_eq (Idx := Idx) monom hmonom_ne cL
  obtain ⟨hL_fR, habR⟩ := LSeries_finset_monom_eq (Idx := Idx) monom hmonom_ne (fun α ↦ C₁ * cR α)
  have hc_eq : ∀ α ∈ Idx, cL α = C₁ * cR α := fun α hα ↦ by
    have hL_eq : LSeries (fun n ↦ ∑ α ∈ Idx, if monom α = n then cL α else 0) =
        LSeries (fun n ↦ ∑ α ∈ Idx, if monom α = n then C₁ * cR α else 0) := by
      ext z; rw [hL_fL z, hL_fR z, ← poly_prod_eval_eq_sum A (fun _ h ↦ hDA h) z]
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← poly_prod_eval_eq_sum B (fun _ h ↦ hDB h) z,
        hEq z]
    have h := (LSeries_eq_iff_of_abscissaOfAbsConv_lt_top habL habR).mp hL_eq
      (monom α) (hmonom_ne α)
    have huniq (g : (∀ p ∈ S, ℕ) → ℂ) :
        (∑ β ∈ Idx, if monom β = monom α then g β else 0) = g α :=
      (Finset.sum_eq_single α (fun β hβ hne ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (hmonom_inj β hβ α hα heq) hne) (fun hnot ↦ absurd hα hnot)).trans (by simp)
    rwa [huniq cL, huniq (fun β ↦ C₁ * cR β)] at h
  intro p hp
  have hpick (q) (hq : q ∈ S) : ∃ i < D + 1, (B q).coeff i ≠ 0 :=
    ⟨(B q).natDegree, Nat.lt_succ_of_le (hDB hq), Polynomial.leadingCoeff_ne_zero.mpr (hB q hq)⟩
  choose β hβ_lt hβ_ne using fun q : {q // q ∈ S} ↦ hpick q.1 q.2
  let α_of (j : ℕ) : ∀ q ∈ S, ℕ := fun q hq ↦ if q = p then j else β ⟨q, hq⟩
  let prodEr (P : Nat.Primes → Polynomial ℂ) :=
    ∏ q ∈ (S.erase p).attach, (P q.1).coeff (β ⟨q.1, Finset.mem_of_mem_erase q.2⟩)
  have hsplit (P : Nat.Primes → Polynomial ℂ) (j : ℕ) :
      ∏ q ∈ S.attach, (P q.1).coeff (α_of j q.1 q.2) = (P p).coeff j * prodEr P := by
    let g (q : Nat.Primes) : ℂ := if hq : q ∈ S then (P q).coeff (α_of j q hq) else 0
    rw [show ∏ q ∈ S.attach, (P q.1).coeff (α_of j q.1 q.2) = ∏ q ∈ S, g q from
        (Finset.prod_congr rfl fun q _ ↦ by simp [g, q.2]).trans (Finset.prod_attach S g),
      ← Finset.mul_prod_erase S g hp, show prodEr P = ∏ q ∈ S.erase p, g q from
        (Finset.prod_congr rfl fun q _ ↦ by
          simp [g, Finset.mem_of_mem_erase q.2, α_of, Finset.ne_of_mem_erase q.2]).trans
          (Finset.prod_attach (S.erase p) g)]; simp [g, hp, α_of]
  let c_p := prodEr A; let d_p := prodEr B
  have hrel_j {j : ℕ} (hj : j < D + 1) : (A p).coeff j * c_p = C₁ * ((B p).coeff j * d_p) := by
    have hmem : α_of j ∈ Idx := Finset.mem_pi.mpr fun q hq ↦ Finset.mem_range.mpr <| by
      dsimp only [α_of]; split_ifs; exacts [hj, hβ_lt ⟨q, hq⟩]
    have hrel := hc_eq (α_of j) hmem; dsimp only [cL, cR] at hrel; rwa [hsplit A j,
      hsplit B j] at hrel
  have hd_p_ne : d_p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ hβ_ne ⟨q.1, Finset.mem_of_mem_erase q.2⟩
  have hc_p_ne : c_p ≠ 0 := fun h0 ↦ by
    obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hpick p hp; have h := hrel_j hj₀_lt; rw [h0, mul_zero] at h
    exact mul_ne_zero hC₁ (mul_ne_zero hj₀_ne hd_p_ne) h.symm
  refine ⟨C₁ * d_p / c_p, div_ne_zero (mul_ne_zero hC₁ hd_p_ne) hc_p_ne, ?_⟩
  ext j; rw [Polynomial.coeff_C_mul]
  by_cases hj : j < D + 1
  · calc (A p).coeff j = ((A p).coeff j * c_p) / c_p := (mul_div_cancel_right₀ _ hc_p_ne).symm
      _ = _ := by rw [hrel_j hj]; ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hDA hp) (not_lt.mp hj)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hDB hp) (not_lt.mp hj)), mul_zero]

private theorem qExpansion_coeff_prime_norm_sq_ne_prime {M p : ℕ} [NeZero M]
    (g : HeckeRing.GL2.Newform M 1) (hp : p.Prime) (hpM : p ∣ M) :
    ‖(UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p‖ ^ 2 ≠ (p : ℝ) := by
  intro hsq; have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hfac : g.dirichletLift.FactorsThrough (M / p)
  · by_cases hpsq : p ^ 2 ∣ M
    · rw [g.qExpansion_coeff_prime_eq_zero_of_sq_dvd hp hpsq hfac, norm_zero,
        zero_pow two_ne_zero] at hsq; linarith
    · have hex := TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hpM hpsq
      obtain ⟨χ₀, hχ₀⟩ := DirichletCharacter.exists_eq_comp_unitsMap_of_factorsThrough
        (Nat.div_dvd_of_dvd hpM) (g.dirichletLift_def ▸ hfac)
      have hnorm_sq := congrArg norm (g.qExpansion_coeff_prime_sq_of_isExactDivisor hp hex hχ₀)
      rw [norm_pow, norm_mul, show ((1 : ℤ) - 2 : ℤ) = -1 by rfl, zpow_neg_one, norm_inv,
        Complex.norm_natCast] at hnorm_sq
      have : NeZero (M / p) :=
        ⟨Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (NeZero.pos M) hpM⟩⟩
      have hpow : ((χ₀ (ZMod.unitOfCoprime p hex.coprime) : ℂˣ) : ℂ) ^
          Nat.card (ZMod (M / p))ˣ = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
      rw [Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne', one_mul, hsq] at hnorm_sq
      linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
  · have hram := g.sq_norm_qExpansion_coeff_prime_of_not_factorsThrough hp hpM hfac
    rw [sub_self, zpow_zero, hsq] at hram; linarith

private theorem natDegree_C_mul_sq_sub_add_eq_two {a b c : ℂ} (ha : a ≠ 0) :
    (C a * X ^ 2 - C b * X + C c).natDegree = 2 :=
  le_antisymm ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans
      (by simp)))) (by simp only [natDegree_C, zero_le])))
    (le_natDegree_of_ne_zero (by simp [coeff_C_mul, ha]))

private theorem bad_prime_conductor_dvd_level_eq {M p : ℕ} [NeZero M]
    (g : HeckeRing.GL2.Newform M 1) (hp : p.Prime) {Δ : ℕ} {lam : ℂ} (hlam : lam ≠ 0)
    (hΔ_eq : X ^ Δ * formPolyAtOneSub g p = C lam * (X ^ 2 * formPolyAtZ g.conj p)) :
    Δ = 0 := by
  let a : ℂ := (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hpM : p ∣ M
  · have hχ0 : g.dirichletLift p = 0 :=
      g.dirichletLift_apply_eq_zero p (hp.coprime_iff_not_dvd.not.mpr (not_not.mpr hpM))
    have hχc0 : g.conj.dirichletLift p = 0 := by
      rw [g.dirichletLift_conj, MulChar.inv_apply_eq_inv', hχ0, inv_zero]
    have hF1 : formPolyAtOneSub g p = X * (X - C (a * (p : ℂ)⁻¹)) := by
      simp only [formPolyAtOneSub, a, hχ0, zero_mul, map_zero, add_zero]; ring
    have hF2 : formPolyAtZ g.conj p = 1 - C (starRingEnd ℂ a) * X := by
      rw [formPolyAtZ, g.qExpansion_conj, PowerSeries.coeff_map, hχc0, map_zero, zero_mul, add_zero]
    by_cases ha0 : a = 0
    · rw [hF1, hF2, ha0] at hΔ_eq
      simp only [zero_mul, map_zero, sub_zero, mul_one] at hΔ_eq; rw [← sq, ← pow_add] at hΔ_eq
      have hdeg := congrArg natDegree hΔ_eq
      rw [natDegree_X_pow, natDegree_C_mul hlam, natDegree_X_pow] at hdeg; omega
    · exfalso
      have hX : X ^ (Δ + 1) * (X - C (a * (p : ℂ)⁻¹)) =
          C lam * (X ^ 2 * (1 - C (starRingEnd ℂ a) * X)) := by
        simpa [hF1, hF2, pow_add, mul_assoc] using hΔ_eq
      have hdeg2 : ((1 : Polynomial ℂ) - C (starRingEnd ℂ a) * X).natDegree = 1 := by
        rw [sub_eq_add_neg, ← Polynomial.C_1, ← neg_mul, ← C_neg, natDegree_C_add]
        exact natDegree_C_mul_X _ (neg_ne_zero.mpr (by simpa using ha0))
      have hdeg := congrArg natDegree hX
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (monic_X_sub_C _).ne_zero, natDegree_X_pow,
        natDegree_X_sub_C, natDegree_C_mul hlam, natDegree_mul (pow_ne_zero _ X_ne_zero)
          (fun h0 ↦ by simpa using congrArg (eval 0) h0), natDegree_X_pow, hdeg2] at hdeg
      rw [show Δ = 1 by omega, show (1 + 1 : ℕ) = 2 by rfl, mul_left_comm (C lam)] at hX
      have hcancel := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) hX
      have hc0 : -(a * (p : ℂ)⁻¹) = lam := by simpa using congrArg (eval 0) hcancel
      have hc1 : (1 : ℂ) = -(lam * starRingEnd ℂ a) := by
        simpa [coeff_sub, coeff_C_mul, coeff_one, coeff_X, coeff_C] using
          congrArg (fun q : Polynomial ℂ ↦ q.coeff 1) hcancel
      have hmul_a : a * starRingEnd ℂ a = (p : ℂ) := by
        rw [← hc0, neg_mul, neg_neg] at hc1; field_simp [hp0] at hc1; exact hc1.symm
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul_a
      exact qExpansion_coeff_prime_norm_sq_ne_prime g hp hpM (by exact_mod_cast hmul_a)
  · exfalso
    have hχ_norm : ‖g.dirichletLift p‖ = 1 := by
      simpa [ZMod.coe_unitOfCoprime] using
        g.dirichletLift.unit_norm_eq_one (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpM))
    have hχ_conj_norm : ‖g.conj.dirichletLift p‖ = 1 := by
      rw [g.dirichletLift_conj, MulChar.inv_apply_eq_inv', norm_inv, hχ_norm, inv_one]
    have hdeg1 : (formPolyAtOneSub g p).natDegree = 2 := by
      rw [show formPolyAtOneSub g p = C 1 * X ^ 2 - C (a * (p : ℂ)⁻¹) * X +
          C (g.dirichletLift p * (p : ℂ) ^ (-2 : ℤ)) by simp [formPolyAtOneSub, a]]
      exact natDegree_C_mul_sq_sub_add_eq_two one_ne_zero
    have hdeg2 : (formPolyAtZ g.conj p).natDegree = 2 := by
      rw [show formPolyAtZ g.conj p = C (g.conj.dirichletLift p) * X ^ 2 -
          C ((UpperHalfPlane.qExpansion 1 g.conj.toCuspForm).coeff p) * X + C 1 by
        simp only [formPolyAtZ, map_one]; ring]
      exact natDegree_C_mul_sq_sub_add_eq_two
        (norm_ne_zero_iff.mp (by rw [hχ_conj_norm]; exact one_ne_zero))
    have hdeg := congrArg natDegree hΔ_eq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (fun h ↦ by simp [h] at hdeg1), natDegree_X_pow,
      hdeg1, natDegree_C_mul hlam, natDegree_mul (pow_ne_zero _ X_ne_zero)
        (fun h ↦ by simp [h] at hdeg2), natDegree_X_pow, hdeg2] at hdeg
    rw [show Δ = 2 by omega, mul_left_comm (C lam)] at hΔ_eq
    have hcancel := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) hΔ_eq
    have hc0 : g.dirichletLift p * (p : ℂ) ^ (-2 : ℤ) = lam := by
      simpa [formPolyAtOneSub, formPolyAtZ] using congrArg (eval 0) hcancel
    have hc2 : (1 : ℂ) = lam * g.conj.dirichletLift p := by
      have h := congrArg (fun q : Polynomial ℂ ↦ q.coeff 2) hcancel
      dsimp only [formPolyAtOneSub, formPolyAtZ] at h
      rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C, coeff_C_mul, coeff_add,
        coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow] at h; simpa using h
    have hn0 : ‖lam‖ = (p : ℝ) ^ (-2 : ℤ) := by
      simpa [norm_zpow, hχ_norm] using (congrArg norm hc0).symm
    have hn2 : ‖lam‖ = 1 := by
      have h1 : (1 : ℝ) = ‖lam‖ * ‖g.conj.dirichletLift p‖ := by
        simpa [norm_mul] using congrArg norm hc2
      rw [hχ_conj_norm, mul_one] at h1; exact h1.symm
    have hpow_lt : (p : ℝ) ^ (-2 : ℤ) < 1 := by
      rw [zpow_neg, zpow_two]; exact inv_lt_one_of_one_lt₀
        (by have : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt; nlinarith)
    linarith [hn0, hn2]

end PolynomialExtraction

/-! ### 6. Main level rigidity theorem -/

/-- **Level rigidity for weight-one newforms matching imaginary quadratic ray-class characters**:
if `g : HeckeRing.GL2.Newform M 1` has level `M ∣ |discr F| * N(𝔣)` and matches a primitive
ray-class character `ψ` of an imaginary quadratic field `F` at all primes not dividing
`|discr F| * N(𝔣)`, under the additional hypotheses `hψ_conj_cond` (conductor compatibility with
`ψ⁻¹`), `hψ_int` (condition on rational integers), and `hψ_dual` (equality of norm coefficients of
`ψ⁻¹` and `ψ`), then `M = |discr F| * N(𝔣)`. -/
theorem level_eq_of_newform_away_from_level_eq_rayClass
    (F : Type*) [Field F] [NumberField F]
    (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F)
    (hψ_inf : ψ.conductor.infinitePart = ∅)
    (hψ_conj_cond : ∀ (p : ℕ), p.Prime → p ∣ Ideal.absNorm ψ.conductor.finitePart →
      ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
        TauCeti.rationalPrimeBelow P = p → P.asIdeal ∣ ψ.conductor.finitePart)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    (hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n)
    {M : ℕ} [NeZero M]
    (hMN : M ∣ (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart)
    (g : HeckeRing.GL2.Newform M 1)
    (hg_char : ∀ p : ℕ, p.Prime →
      ¬ p ∣ (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart →
      g.dirichletLift p =
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg)) p : ℂ))
    (hg_coeff : ∀ p : ℕ, p.Prime →
      ¬ p ∣ (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart →
      (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction p) :
    M = (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart := by
  let D₀ := NumberField.discr F; let 𝔣 := ψ.conductor.finitePart
  let N := D₀.natAbs * Ideal.absNorm 𝔣
  have hD₀ := TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg
  have hD₀_ne : D₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have h𝔣_ne : Ideal.absNorm 𝔣 ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
  have : NeZero D₀.natAbs := ⟨hD₀_ne⟩; have : NeZero N := ⟨mul_ne_zero hD₀_ne h𝔣_ne⟩
  have hD₀_dvd_M : D₀.natAbs ∣ M := by
    refine dirichletConductor_dvd_of_eq_on_primes (N := N) g.dirichletLift
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₀ hD₀)
      (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD₀) fun p hp hpN ↦ ?_
    rw [hg_char p hp hpN]
    exact (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply hD₀ _).symm
  have hm : MatchesRayAway hFdeg ψ g := ⟨hψ_inf, hψ_int, hg_char, hg_coeff⟩
  obtain ⟨C₁, hC₁_ne, hRatio⟩ :=
    cpow_bad_ratio_identity hFdisc ψ (ray_ne_one_of_form_match ψ hm) g hm hψ_dual
  let S := badPrimesFinset N
  let Δp (p : Nat.Primes) : ℕ := N.factorization p.1 - M.factorization p.1
  let A (p : Nat.Primes) : Polynomial ℂ :=
    Polynomial.X ^ Δp p * formPolyAtOneSub g p.1 * rayPolyAtZ ψ p.2
  let B (p : Nat.Primes) : Polynomial ℂ := rayPolyAtOneSub ψ p.2 * formPolyAtZ g.conj p.1
  have hB_ne : ∀ p ∈ S, B p ≠ 0 := fun p _ ↦ mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Finset.prod_ne_zero_iff.mpr fun P _ ↦
      (Polynomial.monic_X_pow_sub_C _ (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne').ne_zero))
    (fun h0 ↦ by have h := congrArg (fun q : Polynomial ℂ ↦ q.eval 0) h0; simp [formPolyAtZ] at h)
  have hProdEval : ∀ z : ℂ, ∏ p ∈ S, (A p).eval ((p.1 : ℂ) ^ (-z)) =
      C₁ * ∏ p ∈ S, (B p).eval ((p.1 : ℂ) ^ (-z)) := fun z ↦ by
    have hS_prod (K : ℕ) (hK0 : K ≠ 0) (hsub : K.primeFactors ⊆ N.primeFactors) :
        ∏ p ∈ S, p.1 ^ K.factorization p.1 = K := by
      dsimp only [S]
      rw [prod_badPrimesFinset (fun p ↦ p ^ K.factorization p), ← Finset.prod_subset hsub
        fun p hpN hpK ↦ by rw [Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpK
          (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hpN).1, h, hK0⟩)), pow_zero],
        ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hK0]
    have hΔ_cpow : ∏ p ∈ S, ((p.1 : ℂ) ^ (-z)) ^ (Δp p) = (M : ℂ) ^ z * (N : ℂ) ^ (-z) := by
      have hterm (p : Nat.Primes) : ((p.1 : ℂ) ^ (-z)) ^ (Δp p) *
          ((p.1 ^ M.factorization p.1 : ℕ) : ℂ) ^ (-z) =
            ((p.1 ^ N.factorization p.1 : ℕ) : ℂ) ^ (-z) := by
        rw [natCast_pow_cpow p.1 _ (-z), natCast_pow_cpow p.1 _ (-z), ← pow_add,
          Nat.sub_add_cancel ((Nat.factorization_le_iff_dvd (NeZero.ne M) (NeZero.ne N)).mpr hMN _)]
      have hM_prod := hS_prod M (NeZero.ne M) fun p hp ↦ Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1.trans hMN, NeZero.ne N⟩
      have h2 := congrArg (· * (M : ℂ) ^ z) <| show (∏ p ∈ S, ((p.1 : ℂ) ^ (-z)) ^ (Δp p)) *
          (M : ℂ) ^ (-z) = (N : ℂ) ^ (-z) by
        rw [← hM_prod, ← finset_prod_natCast_cpow, ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl fun p _ ↦ hterm p, finset_prod_natCast_cpow,
          hS_prod N (NeZero.ne N) Finset.Subset.rfl]
      rw [mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne M)), neg_add_cancel,
        Complex.cpow_zero, mul_one] at h2; rw [h2]; ring
    have hA (p : Nat.Primes) : (A p).eval ((p.1 : ℂ) ^ (-z)) = ((p.1 : ℂ) ^ (-z)) ^ 2 *
        (((p.1 : ℂ) ^ (-z)) ^ (Δp p) * formEulerPoly g p.1 ((p.1 : ℂ) ^ (-(1 - z))) *
          rayEulerPoly ψ p.2 ((p.1 : ℂ) ^ (-z))) := by
      simp only [A, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        eval_formPolyAtOneSub g p.2 z, rayPolyAtZ, rayEulerPoly, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
      rw [mul_left_comm (((p.1 : ℂ) ^ (-z)) ^ Δp p) (((p.1 : ℂ) ^ (-z)) ^ 2), mul_assoc]
    have hB (p : Nat.Primes) : (B p).eval ((p.1 : ℂ) ^ (-z)) = ((p.1 : ℂ) ^ (-z)) ^ 2 *
        (rayEulerPoly ψ p.2 ((p.1 : ℂ) ^ (-(1 - z))) *
          formEulerPoly g.conj p.1 ((p.1 : ℂ) ^ (-z))) := by
      simp only [B, Polynomial.eval_mul, eval_rayPolyAtOneSub hFdeg ψ p.2 z, formPolyAtZ,
        formEulerPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, mul_assoc]
    have hLHS : ∏ p ∈ S, (A p).eval ((p.1 : ℂ) ^ (-z)) = (∏ p ∈ S, ((p.1 : ℂ) ^ (-z)) ^ 2) *
        ((M : ℂ) ^ z * (N : ℂ) ^ (-z) * formBadEulerProd g N (1 - z) * rayBadEulerProd ψ N z) := by
      simp_rw [hA, Finset.prod_mul_distrib, hΔ_cpow]; rfl
    have hRHS : C₁ * ∏ p ∈ S, (B p).eval ((p.1 : ℂ) ^ (-z)) = (∏ p ∈ S, ((p.1 : ℂ) ^ (-z)) ^ 2) *
        (C₁ * rayBadEulerProd ψ N (1 - z) * formBadEulerProd g.conj N z) := by
      simp_rw [hB, Finset.prod_mul_distrib]; dsimp only [rayBadEulerProd, formBadEulerProd, S]; ring
    rw [hLHS, hRHS]; congr 1
    calc (M : ℂ) ^ z * (N : ℂ) ^ (-z) * formBadEulerProd g N (1 - z) * rayBadEulerProd ψ N z
        = ((M : ℂ) ^ z * formBadEulerProd g N (1 - z) * rayBadEulerProd ψ N z) *
            (N : ℂ) ^ (-z) := by ring
      _ = (C₁ * rayBadEulerProd ψ N (1 - z) * formBadEulerProd g.conj N z) *
            ((N : ℂ) ^ z * (N : ℂ) ^ (-z)) := by rw [hRatio z]; ring
      _ = _ := by rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
          add_neg_cancel, Complex.cpow_zero, mul_one]
  have hRel := poly_factor_relation_of_prod_eval_eq hB_ne hC₁_ne hProdEval
  refine Nat.factorization_inj (NeZero.ne M) (NeZero.ne N) (Finsupp.ext fun p ↦ ?_)
  have hMN_fac : M.factorization p ≤ N.factorization p :=
    (Nat.factorization_le_iff_dvd (NeZero.ne M) (NeZero.ne N)).mpr hMN p
  by_cases hpS : p ∈ N.primeFactors
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
    by_cases hp_cond : p ∣ Ideal.absNorm 𝔣
    · obtain ⟨lam, hlam_ne, hAB⟩ := hRel ⟨p, hp⟩
        ((mem_badPrimesFinset_iff ⟨p, hp⟩).mpr (Nat.dvd_of_mem_primeFactors hpS))
      have hnot_sup {P : HeightOneSpectrum (𝓞 F)} (hP : P ∈ heightOnePrimesAbove F hp) :
          ψ.character.toUnitaryIdealWeight.1 P.asIdeal = 0 := by
        have hmem := (TauCeti.GlobalNumberFields.Modulus.mem_support_iff ψ.conductor P).mpr
          (hψ_conj_cond p hp hp_cond P ((mem_heightOnePrimesAbove_iff hp P).mp hP))
        rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
            _ (fun hg ↦ (Ideal.isPrimeTo_asIdeal_iff.mp hg) hmem)]
      have hray1 : rayPolyAtOneSub ψ hp = Polynomial.X ^ 2 := by
        rw [rayPolyAtOneSub, Finset.prod_congr rfl fun P hP ↦ by
            rw [hnot_sup hP, zero_mul, map_zero, sub_zero], Finset.prod_pow_eq_pow_sum, ← pow_add,
          Nat.sub_add_cancel (sum_inertiaDeg_heightOnePrimesAbove_le F hFdeg hp)]
      have hray2 : rayPolyAtZ ψ hp = 1 := Finset.prod_eq_one fun P hP ↦ by
        rw [hnot_sup hP, map_zero, zero_mul, sub_zero]
      dsimp only [A, B] at hAB; rw [hray1, hray2, mul_one] at hAB
      have hΔ0 := bad_prime_conductor_dvd_level_eq g hp hlam_ne hAB
      dsimp only [Δp] at hΔ0; exact le_antisymm hMN_fac (Nat.sub_eq_zero_iff_le.mp hΔ0)
    · have hle1 := (Nat.factorization_le_iff_dvd hD₀_ne (NeZero.ne M)).mpr hD₀_dvd_M p
      have hN_fac : N.factorization p = D₀.natAbs.factorization p +
          (Ideal.absNorm 𝔣).factorization p := by
        dsimp only [N]; rw [Nat.factorization_mul hD₀_ne h𝔣_ne, Finsupp.coe_add, Pi.add_apply]
      rw [hN_fac, Nat.factorization_eq_zero_of_not_dvd hp_cond, add_zero] at hMN_fac ⊢
      exact le_antisymm hMN_fac hle1
  · have hN0 : N.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hN0] at hMN_fac ⊢; exact Nat.le_zero.mp hMN_fac

end PaperLib.ModularForm
