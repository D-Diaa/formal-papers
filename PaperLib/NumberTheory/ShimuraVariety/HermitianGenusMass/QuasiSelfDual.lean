/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LevelGenusMass
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Quadratic Ideal Characters, Quasi-Self-Dual Genera, and Step Volume Factors

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields, and let
$(V, H)$ be a finite-dimensional Hermitian space over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `LevelGenusMass`, following H. Braun
(*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*,
CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes
Études Sci.*
**93** (2001), 149–196), this module establishes under standard Lean axioms (`0` megatheorems):

1. **Prime splitting trichotomy and quadratic ideal character**: `IsInertPrime`,
   `IsSplitPrime`, `unramified_prime_inert_or_split`, `cmPrimeChar`, `cmIdealChar`, and
   `cmIdealWeight`.
2. **Radical bad-prime modulus and quasi-self-dual lattice genera**: `dyadicPrimesFinset`,
   `badModulusFinset`, `badModulusIdeal`, `IsOddInert`, `IsQuasiUnimodular`
   (`isQuasiUnimodular_empty_iff`), `quasiDualFactor`, and `localCongruenceFactor`.
3. **General-CM rank-step volume factor and telescoping**: `stepVolFactor`,
   `cmVolFactorProd_eq_prod_stepVolFactor`, and `cmVolFactorProd_zero_succ`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Bornology Complex Filter Finset IsDedekindDomain MeasureTheory NumberField UnitaryShimura
  PaperLib.UnitaryShimura
  ValuativeRel AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass
open scoped ENNReal NNReal NumberField Pointwise TensorProduct Topology nonZeroDivisors
  AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiSelfDual
/-! ### 1. Prime Splitting Trichotomy and Quadratic Ideal Character -/

section PrimeSplittingAndCharacter

/-- A prime `𝔭` of `𝓞 F` is **inert and unramified** in `E / F` if `𝔭 ∉ ramifiedSupport F E` and
`primesOverFinset 𝔭.asIdeal (𝓞 E)` has cardinality `1`. -/
@[expose]
def IsInertPrime (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E ∧
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1

/-- Unfolding characterization of `IsInertPrime`. -/
theorem isInertPrime_def (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    IsInertPrime F E 𝔭 ↔
      𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E ∧
        (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1 := by
  rfl

/-- A prime `𝔭` of `𝓞 F` is **split and unramified** in `E / F` if `𝔭 ∉ ramifiedSupport F E` and
`primesOverFinset 𝔭.asIdeal (𝓞 E)` has cardinality `2`. -/
@[expose]
def IsSplitPrime (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E ∧
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 2

/-- Unfolding characterization of `IsSplitPrime`. -/
theorem isSplitPrime_def (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    IsSplitPrime F E 𝔭 ↔
      𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E ∧
        (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 2 := by
  rfl

/-- Local quadratic splitting character `χ_{E/F}(𝔭) ∈ {0, -1, 1}` at a height-one prime `𝔭`. -/
@[expose]
def cmPrimeChar (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔭 : HeightOneSpectrum (𝓞 F)) : ℤ := by
  classical
  exact if 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E then 0
    else if (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1 then -1 else 1

/-- At a ramified prime `𝔭 ∈ ramifiedSupport F E`, `cmPrimeChar F E 𝔭 = 0`. -/
@[scoped simp]
theorem cmPrimeChar_of_ramified {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E) :
    cmPrimeChar F E 𝔭 = 0 := by
  classical
  rw [cmPrimeChar, ite_eq_left h𝔭]

/-- At an inert unramified prime, `cmPrimeChar F E 𝔭 = -1`. -/
theorem cmPrimeChar_of_inert {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : IsInertPrime F E 𝔭) :
    cmPrimeChar F E 𝔭 = -1 := by
  classical
  rw [cmPrimeChar, ite_eq_right h𝔭.1, ite_eq_left h𝔭.2]

/-- At a split unramified prime, `cmPrimeChar F E 𝔭 = 1`. -/
theorem cmPrimeChar_of_split {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : IsSplitPrime F E 𝔭) :
    cmPrimeChar F E 𝔭 = 1 := by
  classical
  have h2 := h𝔭.2
  have hne1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card ≠ 1 := by omega
  rw [cmPrimeChar, ite_eq_right h𝔭.1, ite_eq_right hne1]

/-- Fundamental Galois identity `(primesOverFinset 𝔭 (𝓞 E)).card * (e * f) = 2` in `[E : F] = 2`. -/
theorem quadratic_primesOverFinset_card_mul_ramification_inertia (F E : Type*)
    [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (𝔭 : HeightOneSpectrum (𝓞 F))
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card *
      (P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F)) = 2 := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
  let _ : MulSemiringAction Gal(E/F) (𝓞 E) := IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    𝔭.asIdeal (𝓞 E) Gal(E/F)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal P Gal(E/F),
    Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal P Gal(E/F),
    ← IsDedekindDomain.coe_primesOverFinset 𝔭.ne_bot (𝓞 E), Set.ncard_coe_finset,
    IsGalois.card_aut_eq_finrank F E, Algebra.IsQuadraticExtension.finrank_eq_two F E] at hfund
  exact hfund

/-- **Unramified Quadratic Prime Dichotomy**: in a quadratic extension `E / F` of number fields,
every prime `𝔭 ∉ ramifiedSupport F E` is either inert (`card = 1`) or split (`card = 2`). -/
theorem unramified_prime_inert_or_split (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E) :
    IsInertPrime F E 𝔭 ∨ IsSplitPrime F E 𝔭 := by
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ
  have hfund := quadratic_primesOverFinset_card_mul_ramification_inertia F E 𝔭 Q.asIdeal
  have he : 0 < Q.asIdeal.ramificationIdx (𝓞 F) := Q.asIdeal.ramificationIdx_pos (𝓞 F)
  have hf : 0 < Q.asIdeal.inertiaDeg (𝓞 F) := Q.asIdeal.inertiaDeg_pos (𝓞 F)
  have hef : 1 ≤ Q.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.inertiaDeg (𝓞 F) := Nat.mul_pos he hf
  let S := IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)
  have hQ_mem : Q.asIdeal ∈ S :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨Q.isPrime, inferInstance⟩
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨Q.asIdeal, hQ_mem⟩
  have hcard_le : S.card ≤ 2 := by nlinarith
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hc1 | hc2
  · exact Or.inl ⟨h𝔭, hc1⟩
  · exact Or.inr ⟨h𝔭, hc2⟩

/-- At a ramified prime `𝔭 ∈ ramifiedSupport F E` in `[E : F] = 2`, there is a unique prime `P`
of `𝓞 E` over `𝔭`, with `e = 2` and `f = 1`. -/
theorem ramified_card_and_inertiaDeg {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1 ∧
      P.ramificationIdx (𝓞 F) = 2 ∧ P.inertiaDeg (𝓞 F) = 1 := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
  let _ : MulSemiringAction Gal(E/F) (𝓞 E) := IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  obtain ⟨Q, hQ⟩ := (TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp h𝔭)
  have : Q.1.IsPrime := Q.2.1
  have : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  have he : 1 < P.ramificationIdx (𝓞 F) := by
    rwa [Ideal.ramificationIdx_eq_of_isGaloisGroup 𝔭.asIdeal P Q.1 Gal(E/F)]
  have hfund := quadratic_primesOverFinset_card_mul_ramification_inertia F E 𝔭 P
  have hf : 0 < P.inertiaDeg (𝓞 F) := P.inertiaDeg_pos (𝓞 F)
  have hef : 2 ≤ P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) := by nlinarith
  have hP_mem : P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨inferInstance, inferInstance⟩
  have hcard_pos : 1 ≤ (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card :=
    Finset.card_pos.mpr ⟨P, hP_mem⟩
  have hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1 := by nlinarith
  rw [hcard1, one_mul] at hfund
  exact ⟨hcard1, by nlinarith, by nlinarith⟩

/-- At an inert unramified prime `𝔭` in `[E : F] = 2`, every `P | 𝔭` has `e = 1` and `f = 2`. -/
theorem inert_ramification_and_inertiaDeg {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : IsInertPrime F E 𝔭)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    P.ramificationIdx (𝓞 F) = 1 ∧ P.inertiaDeg (𝓞 F) = 2 := by
  have hfund := quadratic_primesOverFinset_card_mul_ramification_inertia F E 𝔭 P
  rw [h𝔭.2, one_mul] at hfund
  have he_le : P.ramificationIdx (𝓞 F) ≤ 1 := by
    by_contra hgt
    exact h𝔭.1 (TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mpr
      ⟨⟨P, inferInstance, inferInstance⟩, Nat.lt_of_not_ge hgt⟩)
  have he_pos : 0 < P.ramificationIdx (𝓞 F) := P.ramificationIdx_pos (𝓞 F)
  have he1 : P.ramificationIdx (𝓞 F) = 1 := by omega
  exact ⟨he1, by rw [he1, one_mul] at hfund
                 exact hfund⟩

/-- At a split unramified prime `𝔭` in `[E : F] = 2`, every `P | 𝔭` has `e = 1` and `f = 1`. -/
theorem split_ramification_and_inertiaDeg {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : IsSplitPrime F E 𝔭)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    P.ramificationIdx (𝓞 F) = 1 ∧ P.inertiaDeg (𝓞 F) = 1 := by
  have hfund := quadratic_primesOverFinset_card_mul_ramification_inertia F E 𝔭 P
  rw [h𝔭.2] at hfund
  have he_pos : 0 < P.ramificationIdx (𝓞 F) := P.ramificationIdx_pos (𝓞 F)
  have hf_pos : 0 < P.inertiaDeg (𝓞 F) := P.inertiaDeg_pos (𝓞 F)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Quadratic splitting sign in `ℤ` attached to a prime factor of an `𝓞 F`-ideal. -/
@[expose]
def primeFactorSign (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (P : Ideal (𝓞 F)) : ℤ := by
  classical
  exact if hP : P.IsPrime ∧ P ≠ ⊥ then cmPrimeChar F E ⟨P, hP.1, hP.2⟩ else 1

/-- Completely multiplicative quadratic ideal character `χ_{E/F} : Ideal (𝓞 F) →*₀ ℤ`. -/
@[expose]
def cmIdealChar (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    Ideal (𝓞 F) →*₀ ℤ where
  toFun I := by
    classical
    exact if I = ⊥ then 0
      else ((UniqueFactorizationMonoid.normalizedFactors I).map (primeFactorSign F E)).prod
  map_zero' := by simp
  map_one' := by
    classical
    have h1 : (1 : Ideal (𝓞 F)) ≠ ⊥ := by
      rw [Ideal.one_eq_top]
      exact top_ne_bot
    rw [ite_eq_right h1, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
      Multiset.prod_zero]
  map_mul' I J := by
    classical
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hJ : J = ⊥
      · simp [hJ]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp only [hI, hJ, hIJ, ↓reduceIte]
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add,
          Multiset.prod_add]

/-- At any height-one prime `𝔭`, `cmIdealChar F E 𝔭.asIdeal = cmPrimeChar F E 𝔭`. -/
@[scoped simp]
theorem cmIdealChar_asIdeal (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    cmIdealChar F E 𝔭.asIdeal = cmPrimeChar F E 𝔭 := by
  classical
  change (if 𝔭.asIdeal = ⊥ then (0 : ℤ)
    else ((UniqueFactorizationMonoid.normalizedFactors 𝔭.asIdeal).map
      (primeFactorSign F E)).prod) = _
  rw [ite_eq_right 𝔭.ne_bot,
    UniqueFactorizationMonoid.normalizedFactors_irreducible 𝔭.prime.irreducible,
    normalize_eq, Multiset.map_singleton, Multiset.prod_singleton]
  have hP : 𝔭.asIdeal.IsPrime ∧ 𝔭.asIdeal ≠ ⊥ := ⟨𝔭.isPrime, 𝔭.ne_bot⟩
  simp [primeFactorSign, hP]

/-- `cmPrimeChar F E 𝔭` lies in `{-1, 0, 1}`, hence `|cmPrimeChar F E 𝔭| ≤ 1`. -/
theorem abs_cmPrimeChar_le_one (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    |cmPrimeChar F E 𝔭| ≤ 1 := by
  classical
  dsimp only [cmPrimeChar]
  split_ifs
  all_goals norm_num

/-- Complex-valued `MultiplicativeIdealWeight F` attached to `cmIdealChar F E`. -/
@[expose]
def cmIdealWeight (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : TauCeti.MultiplicativeIdealWeight F where
  toMonoidWithZeroHom := (Int.castRingHom ℂ).toMonoidWithZeroHom.comp (cmIdealChar F E)
  finite_setOf_apply_eq_zero := by
    refine (TauCeti.NumberField.ramifiedSupport F E).finite_toSet.subset fun 𝔭 h𝔭 ↦ ?_
    change ((cmIdealChar F E 𝔭.asIdeal : ℤ) : ℂ) = 0 at h𝔭
    rw [cmIdealChar_asIdeal, Int.cast_eq_zero] at h𝔭
    by_contra hnot
    classical
    have hnot' : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E := hnot
    dsimp only [cmPrimeChar] at h𝔭
    rw [ite_eq_right hnot'] at h𝔭
    split_ifs at h𝔭
    omega

/-- Value of `cmIdealWeight` on any ideal `I : Ideal (𝓞 F)`. -/
@[scoped simp]
theorem cmIdealWeight_apply (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (I : Ideal (𝓞 F)) :
    cmIdealWeight F E I = (cmIdealChar F E I : ℂ) := by rfl

end PrimeSplittingAndCharacter

/-! ### 2. Radical Bad-Prime Modulus and Quasi-Self-Dual Lattice Genera -/

section QuasiSelfDualGenera

/-- Finite set of dyadic primes `{𝔭 : HeightOneSpectrum (𝓞 F) | (2 : 𝓞 F) ∈ 𝔭.asIdeal}`. -/
@[expose]
def dyadicPrimesFinset (F : Type*) [Field F] [NumberField F] :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors
    (Ideal.span_singleton_eq_bot.not.mpr (two_ne_zero : (2 : 𝓞 F) ≠ 0))).toFinset

/-- Membership in `dyadicPrimesFinset F` is `(2 : 𝓞 F) ∈ 𝔭.asIdeal`. -/
@[scoped simp]
theorem mem_dyadicPrimesFinset {F : Type*} [Field F] [NumberField F]
    {𝔭 : HeightOneSpectrum (𝓞 F)} :
    𝔭 ∈ dyadicPrimesFinset F ↔ (2 : 𝓞 F) ∈ 𝔭.asIdeal := by
  rw [dyadicPrimesFinset, Set.Finite.mem_toFinset]
  exact Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem 𝔭.asIdeal)

/-- Combined finite set of bad primes `ramifiedSupport F E ∪ dyadicPrimesFinset F ∪ T`. -/
@[expose]
def badModulusFinset (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Finset (HeightOneSpectrum (𝓞 F)) := by
  classical
  exact TauCeti.NumberField.ramifiedSupport F E ∪ dyadicPrimesFinset F ∪ T

/-- Membership in `badModulusFinset F E T`. -/
@[scoped simp]
theorem mem_badModulusFinset {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {T : Finset (HeightOneSpectrum (𝓞 F))} {𝔭 : HeightOneSpectrum (𝓞 F)} :
    𝔭 ∈ badModulusFinset F E T ↔
      (𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E ∨ (2 : 𝓞 F) ∈ 𝔭.asIdeal) ∨ 𝔭 ∈ T := by
  classical
  simp only [badModulusFinset, Finset.mem_union, mem_dyadicPrimesFinset]

/-- Radical bad-prime modulus ideal `M₀ = ∏ 𝔭 ∈ badModulusFinset F E T, 𝔭.asIdeal`. -/
@[expose]
def badModulusIdeal (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) : Ideal (𝓞 F) :=
  ∏ 𝔭 ∈ badModulusFinset F E T, 𝔭.asIdeal

/-- Defining formula for `badModulusIdeal`. -/
theorem badModulusIdeal_def (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    badModulusIdeal F E T = ∏ 𝔭 ∈ badModulusFinset F E T, 𝔭.asIdeal := by
  rfl

/-- `badModulusIdeal F E T` is nonzero. -/
theorem badModulusIdeal_ne_bot (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    badModulusIdeal F E T ≠ ⊥ := by
  rw [badModulusIdeal]
  exact Finset.prod_ne_zero_iff.mpr fun 𝔭 _ ↦ 𝔭.ne_bot

/-- Every prime `𝔭 ∈ badModulusFinset F E T` contains `badModulusIdeal F E T`. -/
theorem badModulusIdeal_le_of_mem {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {T : Finset (HeightOneSpectrum (𝓞 F))} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ badModulusFinset F E T) :
    badModulusIdeal F E T ≤ 𝔭.asIdeal := by
  rw [badModulusIdeal, ← Ideal.dvd_iff_le]
  exact Finset.dvd_prod_of_mem _ h𝔭

/-- A finite set `T` of primes of `𝓞 F` is an **odd inert prime set** for `E / F` if every `𝔮 ∈ T`
is non-dyadic (`(2 : 𝓞 F) ∉ 𝔮.asIdeal`) and inert unramified in `E / F`. -/
@[expose]
def IsOddInert (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ 𝔮 ∈ T, (2 : 𝓞 F) ∉ 𝔮.asIdeal ∧ IsInertPrime F E 𝔮

/-- Unfolding characterization of `IsOddInert`. -/
theorem isOddInert_def (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    IsOddInert F E T ↔
      ∀ 𝔮 ∈ T, (2 : 𝓞 F) ∉ 𝔮.asIdeal ∧ IsInertPrime F E 𝔮 := by
  rfl

/-- The empty set `∅` is vacuously an odd inert prime set. -/
@[scoped simp]
theorem isOddInert_empty (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : IsOddInert F E ∅ := fun _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- An `𝓞 E`-submodule `L ⊆ V` is **`T`-quasi-self-dual** for `H` if `L` is integral
(`L ≤ cmHermitianDual H L`), locally self-dual outside `T`, and locally almost-self-dual of
Hermitian dual index `N(𝔮)²` with `𝔮 L^∨_𝔮 ≤ L_𝔮` at every `𝔮 ∈ T`. -/
@[expose]
def IsQuasiUnimodular {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (L : Submodule (𝓞 E) V) : Prop :=
  L ≤ cmHermitianDual H L ∧
    (∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭 ∉ T →
      adicBaseLattice F 𝔭 (cmHermitianDual H L) = adicBaseLattice F 𝔭 L) ∧
    ∀ 𝔮 ∈ T,
      Ideal.map (algebraMap (𝓞 F) (𝔮.adicCompletionIntegers F)) 𝔮.asIdeal •
          adicBaseLattice F 𝔮 (cmHermitianDual H L) ≤ adicBaseLattice F 𝔮 L ∧
        Nat.card (↥(adicBaseLattice F 𝔮 (cmHermitianDual H L)) ⧸
          (adicBaseLattice F 𝔮 L).comap (adicBaseLattice F 𝔮 (cmHermitianDual H L)).subtype) =
          (Ideal.absNorm 𝔮.asIdeal) ^ 2

/-- Unfolding characterization of `IsQuasiUnimodular`. -/
theorem isQuasiUnimodular_def {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (L : Submodule (𝓞 E) V) :
    IsQuasiUnimodular H T L ↔
      L ≤ cmHermitianDual H L ∧
        (∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭 ∉ T →
          adicBaseLattice F 𝔭 (cmHermitianDual H L) = adicBaseLattice F 𝔭 L) ∧
        ∀ 𝔮 ∈ T,
          Ideal.map (algebraMap (𝓞 F) (𝔮.adicCompletionIntegers F)) 𝔮.asIdeal •
              adicBaseLattice F 𝔮 (cmHermitianDual H L) ≤ adicBaseLattice F 𝔮 L ∧
            Nat.card (↥(adicBaseLattice F 𝔮 (cmHermitianDual H L)) ⧸
              (adicBaseLattice F 𝔮 L).comap (adicBaseLattice F 𝔮 (cmHermitianDual H L)).subtype) =
              (Ideal.absNorm 𝔮.asIdeal) ^ 2 := by
  rfl

/-- For `T = ∅`, `IsQuasiUnimodular H ∅ L ↔ IsSelfDualOELattice H L`. -/
theorem isQuasiUnimodular_empty_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    IsQuasiUnimodular H ∅ L ↔ IsSelfDualOELattice H L := by
  rw [IsQuasiUnimodular, isSelfDualOELattice_def]
  refine ⟨fun ⟨_, hall, _⟩ ↦ (eq_iff_forall_adicBaseLattice_eq (F := F) (E := E) _ _).mpr
    fun 𝔭 ↦ hall 𝔭 (Finset.notMem_empty 𝔭),
    fun hsd ↦ ⟨hsd.symm.le, fun 𝔭 _ ↦ by rw [hsd], fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩

/-- Rank-`m` quasi-self-dual modification factor at odd inert primes `𝔮 ∈ T`:
`∏ 𝔮 ∈ T, q^(m - 1) * (1 - (-1)^m * q^(-m)) / (1 + q⁻¹)`. -/
@[expose]
def quasiDualFactor (F : Type*) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) : ℚ :=
  ∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℚ) ^ (m - 1) *
    (1 - (-1 : ℚ) ^ m * ((Ideal.absNorm 𝔮.asIdeal : ℚ) ^ m)⁻¹) /
    (1 + (Ideal.absNorm 𝔮.asIdeal : ℚ)⁻¹)

/-- Defining formula for `quasiDualFactor`. -/
theorem quasiDualFactor_def (F : Type*) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) :
    quasiDualFactor F T m =
      ∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℚ) ^ (m - 1) *
        (1 - (-1 : ℚ) ^ m * ((Ideal.absNorm 𝔮.asIdeal : ℚ) ^ m)⁻¹) /
        (1 + (Ideal.absNorm 𝔮.asIdeal : ℚ)⁻¹) := by
  rfl

/-- At `T = ∅`, `quasiDualFactor F ∅ m = 1`. -/
@[scoped simp]
theorem quasiDualFactor_empty (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    quasiDualFactor F ∅ m = 1 := by
  rw [quasiDualFactor, Finset.prod_empty]

/-- At rank `m = 1`, `quasiDualFactor F T 1 = 1` for every `T`. -/
@[scoped simp]
theorem quasiDualFactor_one (F : Type*) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    quasiDualFactor F T 1 = 1 := by
  rw [quasiDualFactor]
  refine Finset.prod_eq_one fun 𝔮 _ ↦ ?_
  have hq_pos : (0 : ℚ) < Ideal.absNorm 𝔮.asIdeal :=
    Nat.cast_pos.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮).pos
  have hden : (1 : ℚ) + (Ideal.absNorm 𝔮.asIdeal : ℚ)⁻¹ ≠ 0 := by positivity
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, neg_mul, sub_neg_eq_add]
  exact div_self hden

/-- Local unit-norm mod-`𝔭` congruence density factor at `𝔭 ∈ badModulusFinset F E T`. -/
@[expose]
def localCongruenceFactor {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (T : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : ℚ := by
  classical
  let q : ℚ := Ideal.absNorm 𝔭.asIdeal
  exact if 𝔭 ∈ T then
    1 - (-1 : ℚ) ^ (n - 1) * (q ^ (n - 1))⁻¹
  else if 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E then
    let ε : ℚ := (((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ (n / 2) *
      (cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℤ) : ℚ)
    if Even n then 1 - ε * (q ^ (n / 2))⁻¹ else 1 + ε * (q ^ ((n - 1) / 2))⁻¹
  else
    1 - (cmPrimeChar F E 𝔭 : ℚ) ^ n * (q ^ n)⁻¹

/-- Branch of `localCongruenceFactor` at `𝔮 ∈ T`. -/
theorem localCongruenceFactor_of_mem {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))} (n : ℕ)
    {𝔮 : HeightOneSpectrum (𝓞 F)} (h𝔮 : 𝔮 ∈ T) :
    localCongruenceFactor hσ H T n 𝔮 =
      1 - (-1 : ℚ) ^ (n - 1) * ((Ideal.absNorm 𝔮.asIdeal : ℚ) ^ (n - 1))⁻¹ := by
  classical
  rw [localCongruenceFactor, ite_eq_left h𝔮]

/-- Branch of `localCongruenceFactor` at `𝔭 ∉ T` with `𝔭 ∈ ramifiedSupport F E`. -/
theorem localCongruenceFactor_of_ramified {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))} (n : ℕ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T)
    (hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E) :
    localCongruenceFactor hσ H T n 𝔭 =
      let q : ℚ := Ideal.absNorm 𝔭.asIdeal
      let ε : ℚ := (((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ (n / 2) *
        (cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℤ) : ℚ)
      if Even n then 1 - ε * (q ^ (n / 2))⁻¹ else 1 + ε * (q ^ ((n - 1) / 2))⁻¹ := by
  classical
  rw [localCongruenceFactor, ite_eq_right hT, ite_eq_left hram]

/-- Branch of `localCongruenceFactor` at unramified `𝔭 ∉ T`. -/
theorem localCongruenceFactor_of_unramified {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))} (n : ℕ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hT : 𝔭 ∉ T)
    (hunram : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E) :
    localCongruenceFactor hσ H T n 𝔭 =
      1 - (cmPrimeChar F E 𝔭 : ℚ) ^ n * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n)⁻¹ := by
  classical
  rw [localCongruenceFactor, ite_eq_right hT, ite_eq_right hunram]

end QuasiSelfDualGenera

/-! ### 3. General-CM Step Volume Factors and Rank-Step Telescoping -/

section StepVolumeFactors

private theorem intUnits_sq_and_norm_qsd (u : ℤˣ) : (u : ℤ) ^ 2 = 1 ∧ ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

/-- Space-dependent general-CM rank-step volume factor $\mathbf{b}_{E/F, V, k}(s)$. -/
@[expose]
def stepVolFactor {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (k : ℕ) (s : ℂ) : ℂ :=
  if k ≤ 1 then cmVolFactorA F E k s
  else if Even k then
    cmVolFactorA F E k s *
      ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
        (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ (k / 2) *
          ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s - (k : ℂ) / 2))
  else
    cmVolFactorA F E k s *
      ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
        (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ ((k - 1) / 2) *
          ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s + (1 - (k : ℂ)) / 2))⁻¹

/-- Defining formula for `stepVolFactor`. -/
theorem stepVolFactor_def {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (k : ℕ) (s : ℂ) :
    stepVolFactor hσ H k s =
      if k ≤ 1 then cmVolFactorA F E k s
      else if Even k then
        cmVolFactorA F E k s *
          ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
            (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ (k / 2) *
              ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
              (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s - (k : ℂ) / 2))
      else
        cmVolFactorA F E k s *
          ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
            (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ ((k - 1) / 2) *
              ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
              (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s + (1 - (k : ℂ)) / 2))⁻¹ := by
  rfl

private theorem cm_prod_ramified_pair_cancel_qsd {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {r : ℕ} (hr : 1 ≤ r) (s : ℂ) (hs : -((r : ℝ) / 2) < s.re) :
    (∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
      (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ r *
        ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s - ((r + r : ℕ) : ℂ) / 2))) *
    (∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
      (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ r *
        ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s + (1 - ((r + r + 1 : ℕ) : ℂ)) / 2))⁻¹) = 1 := by
  have hexp1 : -s + (1 - ((r + r + 1 : ℕ) : ℂ)) / 2 = -s - (r : ℂ) := by
    push_cast
    ring
  have hexp2 : -s - ((r + r : ℕ) : ℂ) / 2 = -s - (r : ℂ) := by
    push_cast
    ring
  simp_rw [hexp1, hexp2, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun 𝔭 _ ↦ mul_inv_cancel₀ fun h0 ↦ ?_
  have hq1 : 1 < Ideal.absNorm 𝔭.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnorm : ‖((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ r *
      ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
      (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s - (r : ℂ))‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, (intUnits_sq_and_norm_qsd _).2, one_pow, one_mul,
      (intUnits_sq_and_norm_qsd _).2, one_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hexp_neg : (-s - (r : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq1) hexp_neg
  have h1 := eq_neg_of_add_eq_zero_right h0
  rw [h1, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- **Step Factorization of `cmVolFactorProd`** for `1 ≤ n` and `-(1 / 2 : ℝ) < s.re`. -/
theorem cmVolFactorProd_eq_prod_stepVolFactor {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    cmVolFactorProd F E hσ H n s = ∏ k ∈ Finset.Icc 1 n, stepVolFactor hσ H k s := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [cmVolFactorProd_def, Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton,
      ite_eq_right (Nat.not_even_iff_odd.mpr odd_one), mul_one, stepVolFactor, ite_eq_left le_rfl]
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ho
    · have hr : 1 ≤ r := by omega
      have hdiv : (r + r) / 2 = r := by omega
      have hodd1 : ¬ Even (r + r + 1) := Nat.even_add_one.not.mpr (not_not.mpr ⟨r, rfl⟩)
      rw [cmVolFactorProd_def, cmVolFactorProd_def,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ r + r + 1), ite_eq_right hodd1, mul_one,
        ite_eq_left ⟨r, rfl⟩, stepVolFactor, ite_eq_right (by omega : ¬ r + r + 1 ≤ 1),
        ite_eq_right hodd1, Nat.add_sub_cancel, hdiv]
      have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hcan := cm_prod_ramified_pair_cancel_qsd hσ H hr s (by linarith)
      symm
      rw [mul_mul_mul_comm, hcan, mul_one]
    · have he1 : Even (m + 1) := ho.add_one
      rw [cmVolFactorProd_def, cmVolFactorProd_def,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ite_eq_left he1,
        ite_eq_right (Nat.not_even_iff_odd.mpr ho), mul_one, stepVolFactor,
        ite_eq_right (by omega : ¬ m + 1 ≤ 1), ite_eq_left he1]
      ring

/-- **Single-Step Volume Recurrence at `s = 0`** across `m → m + 1` (`1 ≤ m`). -/
theorem cmVolFactorProd_zero_succ {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {m : ℕ} (hm : 1 ≤ m) :
    cmVolFactorProd F E hσ H (m + 1) 0 =
      cmVolFactorProd F E hσ H m 0 * stepVolFactor hσ H (m + 1) 0 := by
  rw [cmVolFactorProd_eq_prod_stepVolFactor hσ H (by omega : 1 ≤ m + 1) (by norm_num),
    Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
    ← cmVolFactorProd_eq_prod_stepVolFactor hσ H hm (by norm_num)]

end StepVolumeFactors


/-! ### 1. Boundedness, Summability, and Quadratic Euler-Product Factorization -/

section QuadraticEulerProduct

/-- Every value of `cmIdealWeight F E` has complex norm at most `1`. -/
theorem norm_cmIdealWeight_le_one (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (I : Ideal (𝓞 F)) :
    ‖cmIdealWeight F E I‖ ≤ 1 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx, TauCeti.MultiplicativeIdealWeight.apply_top, norm_one]
  | h₃ a p _ hp ih =>
    let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hp_eq : p = 𝔭.asIdeal := rfl
    rw [hp_eq, map_mul, norm_mul, cmIdealWeight_apply, cmIdealChar_asIdeal, Complex.norm_intCast]
    have h𝔭 : |(cmPrimeChar F E 𝔭 : ℝ)| ≤ 1 := by exact_mod_cast abs_cmPrimeChar_le_one F E 𝔭
    nlinarith [norm_nonneg (cmIdealWeight F E a), abs_nonneg (cmPrimeChar F E 𝔭 : ℝ)]

/-- Absolute summability of `cmIdealWeight F E` over nonzero ideals for `1 < s.re`. -/
theorem summable_idealTerm_cmIdealWeight (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {s : ℂ} (hs : 1 < s.re) :
    Summable (TauCeti.idealTerm F (cmIdealWeight F E).toIdealArithmeticFunction s) :=
  TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := 1)
    (fun I ↦ by
      rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      exact norm_cmIdealWeight_le_one F E I.1) hs

private def sigmaPrimesOverFinsetEquiv_qez (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] :
    (Σ 𝔭 : HeightOneSpectrum (𝓞 F),
      {P : Ideal (𝓞 E) // P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)}) ≃
      HeightOneSpectrum (𝓞 E) :=
  Equiv.ofBijective
    (fun p ↦
      have hmem := (IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot (𝓞 E)).mp p.2.2
      have : p.2.1.LiesOver p.1.asIdeal := hmem.2
      ⟨p.2.1, hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot p.1.ne_bot p.2.1⟩)
    ⟨fun ⟨𝔭₁, P₁, hP₁⟩ ⟨𝔭₂, P₂, hP₂⟩ h ↦ by
      have hP : P₁ = P₂ := congrArg HeightOneSpectrum.asIdeal h
      subst hP
      have hm₁ := ((IsDedekindDomain.mem_primesOverFinset_iff 𝔭₁.ne_bot (𝓞 E)).mp hP₁).2.over
      have hm₂ := ((IsDedekindDomain.mem_primesOverFinset_iff 𝔭₂.ne_bot (𝓞 E)).mp hP₂).2.over
      obtain rfl : 𝔭₁ = 𝔭₂ := HeightOneSpectrum.ext (hm₁.trans hm₂.symm)
      rfl,
     fun Q ↦ ⟨⟨Q.under (𝓞 F), Q.asIdeal,
       (IsDedekindDomain.mem_primesOverFinset_iff (Q.under (𝓞 F)).ne_bot (𝓞 E)).mpr
         ⟨Q.isPrime, inferInstance⟩⟩, HeightOneSpectrum.ext rfl⟩⟩

private theorem dedekindZeta_eq_tprod_primesOverFinset_qez (F E : Type*)
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta E s = ∏' 𝔭 : HeightOneSpectrum (𝓞 F),
      ∏ P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E),
        (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹ := by
  have hprod := (sigmaPrimesOverFinsetEquiv_qez F E).hasProd_iff.mpr
    (TauCeti.dedekindZeta_eulerProduct_hasProd (K := E) hs)
  have hsig := hprod.sigma fun _ ↦ hasProd_fintype _
  rw [← hsig.tprod_eq]
  refine tprod_congr fun 𝔭 ↦ ?_
  exact Finset.prod_coe_sort (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E))
    (fun P ↦ (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹)

private theorem prod_primesOverFinset_one_sub_eq_quadratic_qez (F E : Type*)
    [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    ∏ P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E),
        (1 - (Ideal.absNorm P : ℂ) ^ (-s)) =
      (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) *
        (1 - cmIdealWeight F E 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) := by
  set x : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have hdiv : cmIdealWeight F E 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s =
      (cmPrimeChar F E 𝔭 : ℂ) * x := by
    rw [cmIdealWeight_apply, cmIdealChar_asIdeal, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [hdiv]
  have hnorm_pow : ∀ P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E),
      (Ideal.absNorm P : ℂ) ^ (-s) = x ^ P.inertiaDeg (𝓞 F) := fun P hP ↦ by
    have hPmem := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP
    have : P.IsPrime := hPmem.1
    have : P.LiesOver 𝔭.asIdeal := hPmem.2
    rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal P, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [Finset.prod_congr rfl fun P hP ↦ by rw [hnorm_pow P hP]]
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ
  have hQ_mem : Q.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨Q.isPrime, inferInstance⟩
  by_cases hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E
  · obtain ⟨hcard, -, hf1⟩ := ramified_card_and_inertiaDeg hram Q.asIdeal
    have hset : IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) = {Q.asIdeal} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hQ_mem, fun P hP ↦ Finset.card_le_one.mp hcard.le P hP Q.asIdeal hQ_mem⟩
    rw [hset, Finset.prod_singleton, hf1, pow_one, cmPrimeChar_of_ramified hram]
    simp
  · rcases unramified_prime_inert_or_split F E 𝔭 hram with hinert | hsplit
    · obtain ⟨he1, hf2⟩ := inert_ramification_and_inertiaDeg hinert Q.asIdeal
      have hcard : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1 := by
        have hfund := quadratic_primesOverFinset_card_mul_ramification_inertia F E 𝔭 Q.asIdeal
        rw [he1, hf2] at hfund
        omega
      have hset : IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) = {Q.asIdeal} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hQ_mem, fun P hP ↦ Finset.card_le_one.mp hcard.le P hP Q.asIdeal hQ_mem⟩
      rw [hset, Finset.prod_singleton, hf2, cmPrimeChar_of_inert hinert, Int.cast_neg, Int.cast_one]
      ring
    · obtain ⟨he1, hf1⟩ := split_ramification_and_inertiaDeg hsplit Q.asIdeal
      have hcard : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 2 := by
        have hfund := quadratic_primesOverFinset_card_mul_ramification_inertia F E 𝔭 Q.asIdeal
        rw [he1, hf1] at hfund
        omega
      have hconst : ∀ P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E),
          1 - x ^ P.inertiaDeg (𝓞 F) = 1 - x := fun P hP ↦ by
        have hPmem := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP
        have : P.IsPrime := hPmem.1
        have : P.LiesOver 𝔭.asIdeal := hPmem.2
        rw [(split_ramification_and_inertiaDeg hsplit P).2, pow_one]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard,
        cmPrimeChar_of_split hsplit, Int.cast_one]
      ring

/-- **Quadratic Dedekind Zeta Factorization**: for any quadratic extension `E / F` of number fields
and `s : ℂ` with `1 < s.re`,
`dedekindZeta E s = dedekindZeta F s * LSeries (normCoeff F (cmIdealWeight F E)) s`. -/
theorem dedekindZeta_eq_mul_LSeries_cmIdealWeight (F E : Type*)
    [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta E s =
      dedekindZeta F s *
        LSeries (TauCeti.normCoeff F (cmIdealWeight F E).toIdealArithmeticFunction) s := by
  have hζF := TauCeti.dedekindZeta_eulerProduct_hasProd (K := F) hs
  have hL := (cmIdealWeight F E).hasProd_eulerFactor (summable_idealTerm_cmIdealWeight F E hs)
  rw [dedekindZeta_eq_tprod_primesOverFinset_qez F E hs, ← (hζF.mul hL).tprod_eq]
  refine tprod_congr fun 𝔭 ↦ ?_
  rw [Finset.prod_inv_distrib, ← mul_inv, prod_primesOverFinset_one_sub_eq_quadratic_qez]

end QuadraticEulerProduct


/-! ### 2. Odd Local Square Hensel Lemma -/

section OddLocalSquareHensel

/-- **Odd Local Square Hensel Lemma**: at any non-dyadic finite place `𝔭` of `F`
(`(2 : 𝓞 F) ∉ 𝔭.asIdeal`), every integral element `t : 𝓞 F` with `t - 1 ∈ 𝔭.asIdeal` becomes a
nonzero square in `𝔭.adicCompletion F`. -/
theorem exists_local_square_of_one_sub_mem
    {F : Type*} [Field F] [NumberField F] {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hodd : (2 : 𝓞 F) ∉ 𝔭.asIdeal) {t : 𝓞 F} (ht : t - 1 ∈ 𝔭.asIdeal) :
    ∃ c : 𝔭.adicCompletion F, c ≠ 0 ∧
      algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F t) = c ^ 2 := by
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have h2 : IsUnit (2 : 𝒪[𝔭.adicCompletion F]) :=
    (𝔭.isUnit_natCast_integer_adicCompletion_iff (K := F) 2).mpr hodd
  have ht_not : t ∉ 𝔭.asIdeal := fun ht_mem ↦
    𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭.asIdeal
      (by simpa only [sub_sub_cancel] using 𝔭.asIdeal.sub_mem ht_mem ht) isUnit_one)
  have ht_ne : t ≠ 0 := fun h0 ↦ ht_not (h0 ▸ 𝔭.asIdeal.zero_mem)
  let tk : 𝔭.adicCompletion F := algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F t)
  have htk_ne : tk ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (𝔭.adicCompletion F)).injective).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ht_ne)
  let u : (𝔭.adicCompletion F)ˣ := Units.mk0 tk htk_ne
  have hv_eq : ∀ r : 𝓞 F,
      Valued.v (algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F r)) =
        𝔭.intValuation r :=
    fun r ↦ (𝔭.valuedAdicCompletion_eq_valuation' _).trans (𝔭.valuation_of_algebraMap r)
  have hu1 : u ∈ TauCeti.unitFiltration (𝔭.adicCompletion F) 1 := by
    rw [𝔭.mem_unitFiltration_adicCompletion_iff]
    refine ⟨?_, ?_⟩
    · change Valued.v tk = 1
      rw [hv_eq t, 𝔭.intValuation_eq_one_iff]
      exact ht_not
    · change Valued.v (tk - 1) ≤ WithZero.exp (-(1 : ℤ))
      have hsub : tk - 1 = algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F (t - 1)) := by
        simp [tk]
      rw [hsub, hv_eq (t - 1)]
      have hlt : 𝔭.intValuation (t - 1) < 1 := (𝔭.intValuation_lt_one_iff_mem (t - 1)).mpr ht
      by_cases hv0 : 𝔭.intValuation (t - 1) = 0
      · rw [hv0]
        exact zero_le
      · rw [← WithZero.exp_log hv0] at hlt ⊢
        rw [WithZero.exp_lt_one_iff] at hlt
        exact WithZero.exp_le_exp.mpr (by omega)
  obtain ⟨c₀, hc₀⟩ := TauCeti.unitFiltration_one_le_range_powMonoidHom_of_isUnit (n := 2) h2 hu1
  refine ⟨(c₀ : 𝔭.adicCompletion F), c₀.ne_zero, ?_⟩
  exact (congrArg Units.val hc₀).symm

end OddLocalSquareHensel

/-! ### 3. Bad-Modulus Sublattice Index and Coset Norm Invariance -/

section BadModulusIndexAndCoset

/-- Any `E`-vector space admitting a full `𝓞 E`-lattice is finite-dimensional over `E`. -/
theorem finiteDimensional_of_isFullOELattice {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L) :
    FiniteDimensional E V := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp hfull.2
  refine Module.finite_def.mpr ⟨S, ?_⟩
  rw [← hfull.1, ← hS, Submodule.span_span_of_tower]



/-- Compatibility of `adicBaseLattice` with scalar multiplication by a base-field ideal `I`. -/
theorem adicBaseLattice_map_smul_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (w : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) (M : Submodule (𝓞 E) V) :
    adicBaseLattice F w (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • M) =
      Ideal.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)) I • adicBaseLattice F w M := by
  have hsmul_tower : ∀ (r : 𝓞 F) (v : V),
      (algebraMap (𝓞 F) (𝓞 E) r) • v = algebraMap (𝓞 F) F r • v := fun r v ↦ by
    rw [← algebraMap_smul E, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
  have htmul_of : ∀ (r : 𝓞 F) (v : V),
      (1 : w.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F r • v) =
        algebraMap (𝓞 F) (w.adicCompletionIntegers F) r •
          ((1 : w.adicCompletion F) ⊗ₜ[F] v) := fun r v ↦ by
    have hcoe : ((algebraMap (𝓞 F) (w.adicCompletionIntegers F) r :
          w.adicCompletionIntegers F) : w.adicCompletion F) =
        algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F r) :=
      IsScalarTower.algebraMap_apply (𝓞 F) F (w.adicCompletion F) r
    change (1 : w.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F r • v) =
      ((algebraMap (𝓞 F) (w.adicCompletionIntegers F) r : w.adicCompletionIntegers F) :
        w.adicCompletion F) • ((1 : w.adicCompletion F) ⊗ₜ[F] v)
    rw [hcoe, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  apply le_antisymm
  · rw [adicBaseLattice_def, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.smul_induction_on hu (fun s hs v hv ↦ ?_) (fun u₁ u₂ h₁ h₂ ↦ ?_)
    · rw [Ideal.map] at hs
      have hall : ∀ y ∈ M,
          (1 : w.adicCompletion F) ⊗ₜ[F] (s • y) ∈
            Ideal.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)) I •
              adicBaseLattice F w M := by
        induction hs using Submodule.span_induction with
        | mem _ hr =>
          obtain ⟨r, hrI, rfl⟩ := hr
          intro y hy
          rw [hsmul_tower, htmul_of]
          exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hrI)
            (Submodule.subset_span ⟨y, hy, rfl⟩)
        | zero =>
          intro y _
          rw [zero_smul, TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        | add s₁ s₂ _ _ ih₁ ih₂ =>
          intro y hy
          rw [add_smul, TensorProduct.tmul_add]
          exact add_mem (ih₁ y hy) (ih₂ y hy)
        | smul c s₀ _ ih =>
          intro y hy
          have hcy : (c • s₀) • y = s₀ • (c • y) := by
            rw [smul_eq_mul, mul_comm, mul_smul]
          rw [hcy]
          exact ih (c • y) (M.smul_mem c hy)
      exact hall v hv
    · dsimp only
      rw [TensorProduct.tmul_add]
      exact add_mem h₁ h₂
  · refine Submodule.smul_le.mpr fun o ho z hz ↦ ?_
    rw [Ideal.map] at ho
    induction ho using Submodule.span_induction generalizing z with
    | mem _ hr =>
      obtain ⟨r, hrI, rfl⟩ := hr
      rw [adicBaseLattice_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ hv =>
        obtain ⟨v, hvM, rfl⟩ := hv
        rw [← htmul_of, ← hsmul_tower]
        exact Submodule.subset_span ⟨_, Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hrI) hvM,
          rfl⟩
      | zero =>
        rw [smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [smul_add]
        exact add_mem h₁ h₂
      | smul c z₀ _ hz₀ =>
        rw [smul_comm]
        exact Submodule.smul_mem _ c hz₀
    | zero =>
      have h0 : (0 : w.adicCompletionIntegers F) • z = 0 := zero_smul _ z
      rw [h0]
      exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      rw [add_smul]
      exact add_mem (h₁ z hz) (h₂ z hz)
    | smul c o₀ _ ho₀ =>
      rw [smul_eq_mul, mul_comm, mul_smul]
      exact ho₀ (c • z) (Submodule.smul_mem _ c hz)

/-- Completion ideal of a product of distinct primes in `adicCompletionIntegers F`. -/
theorem map_prod_asIdeal_adicCompletionIntegers
    {F : Type*} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w : HeightOneSpectrum (𝓞 F)) :
    Ideal.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)) (∏ 𝔭 ∈ S, 𝔭.asIdeal) =
      if w ∈ S then IsLocalRing.maximalIdeal (w.adicCompletionIntegers F) else ⊤ := by
  have hsingle : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      Ideal.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)) 𝔭.asIdeal =
        if w = 𝔭 then IsLocalRing.maximalIdeal (w.adicCompletionIntegers F) else ⊤ := fun 𝔭 ↦ by
    by_cases hw : w = 𝔭
    · subst hw
      rw [ite_eq_left rfl, w.map_asIdeal_adicCompletionIntegers]
    · rw [ite_eq_right hw]
      obtain ⟨a, ha𝔭, haw⟩ := HeightOneSpectrum.exists_mem_notMem hw
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha𝔭)
        ((w.isUnit_algebraMap_adicCompletionIntegers_iff a).mpr haw)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, ite_eq_right (Finset.notMem_empty w)]
  | insert 𝔭₀ s hnot ih =>
    rw [Finset.prod_insert hnot, Ideal.map_mul, hsingle 𝔭₀, ih]
    by_cases hw0 : w = 𝔭₀
    · subst hw0
      rw [ite_eq_left rfl, ite_eq_right hnot, ite_eq_left (Finset.mem_insert_self _ _),
        ← Ideal.one_eq_top, mul_one]
    · rw [ite_eq_right hw0]
      by_cases hws : w ∈ s
      · rw [ite_eq_left hws, ite_eq_left (Finset.mem_insert_of_mem hws), ← Ideal.one_eq_top,
          one_mul]
      · have hnot_ins : w ∉ insert 𝔭₀ s := by simp [hw0, hws]
        rw [ite_eq_right hws, ite_eq_right hnot_ins, ← Ideal.one_eq_top, mul_one]

/-- Quotient cardinality `|L'_𝔭 ⧸ 𝔪_𝔭 L'_𝔭| = N(𝔭)^(2n)` for a full `𝓞 E`-lattice. -/
theorem natCard_adicBaseLattice_quotient_maximalIdeal_smul
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {n : ℕ} (hn : Module.finrank E V = n) {L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L') (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Nat.card (↥(adicBaseLattice F 𝔭 L') ⧸
      (IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers F) • adicBaseLattice F 𝔭 L').comap
        (adicBaseLattice F 𝔭 L').subtype) = (Ideal.absNorm 𝔭.asIdeal) ^ (2 * n) := by
  have : FiniteDimensional E V := finiteDimensional_of_isFullOELattice hfull
  have : FiniteDimensional F E :=
    Module.finite_of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
                                     omega)
  have : FiniteDimensional F V := Module.Finite.trans E V
  let O𝔭 := 𝔭.adicCompletionIntegers F
  let K𝔭 := 𝔭.adicCompletion F
  let 𝔪𝔭 := IsLocalRing.maximalIdeal O𝔭
  let Λ := adicBaseLattice F 𝔭 L'
  have : Module.Finite (𝓞 E) L' := hfull.2
  have : IsScalarTower ℤ (𝓞 E) L' := ⟨fun c s x ↦ by
    rw [← Int.cast_smul_eq_zsmul (𝓞 E) c s, smul_eq_mul, mul_smul,
      Int.cast_smul_eq_zsmul (𝓞 E) c (s • x)]⟩
  have : Module.Finite ℤ L' := Module.Finite.trans (𝓞 E) L'
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := ℤ) (M := L')
  have hΛ_fg : Submodule.FG Λ := by
    classical
    refine ⟨Finset.univ.image (fun i : Fin m ↦ (1 : K𝔭) ⊗ₜ[F] (w i).1), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(w i).1, (w i).2, rfl⟩
    · rw [show Λ = _ from adicBaseLattice_def F 𝔭 L', Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hw_span ▸ Submodule.mem_top : (⟨v, hv⟩ : L') ∈ _)
      have hval : (∑ i ∈ c.support, (c i • w i).1) = v := by
        rw [← Submodule.coe_sum]
        exact congrArg Subtype.val hc
      rw [← hval, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hcz : (1 : K𝔭) ⊗ₜ[F] (c i • w i).1 =
          (c i : O𝔭) • ((1 : K𝔭) ⊗ₜ[F] (w i).1) := by
        rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul F (c i),
          ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, map_intCast]
        simp only [Algebra.smul_def]
        rfl
      rw [hcz]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (mem_univ i)))
  have : Module.Finite O𝔭 Λ := Module.Finite.iff_fg.mpr hΛ_fg
  have : Module.IsTorsionFree O𝔭 Λ := ⟨fun o ho x y hxy ↦ by
    apply Subtype.ext
    have ho_ne : (o : K𝔭) ≠ 0 := by
      intro h0
      have h0' : o = 0 := Subtype.ext h0
      have hreg : (0 : O𝔭) = 1 := ho.left (by simp [h0'])
      exact zero_ne_one hreg
    exact (smul_right_inj ho_ne).mp (congrArg Subtype.val hxy)⟩
  have : IsPrincipalIdealRing O𝔭 := inferInstance
  obtain ⟨k_Λ, bΛ⟩ : Σ k_Λ, Module.Basis (Fin k_Λ) O𝔭 Λ :=
    Module.basisOfFiniteTypeTorsionFree' (R := O𝔭) (M := Λ)
  let ι := Fin k_Λ
  have hliK : LinearIndependent K𝔭 (fun i : ι ↦ (bΛ i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq i
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite O𝔭⁰ q
    have hd_ne : (d.1 : K𝔭) ≠ 0 :=
      ZeroMemClass.coe_eq_zero.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.2)
    choose r hr using hd
    have hsumΛ : ∑ j : ι, r j • bΛ j = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hsc : (d.1 : K𝔭) • ∑ j : ι, q j • (bΛ j).1 = 0 := by rw [hq, smul_zero]
      rw [Finset.smul_sum] at hsc
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsc
      change (r j : K𝔭) • (bΛ j).1 = (d.1 : K𝔭) • (q j • (bΛ j).1)
      have hrj : (r j : K𝔭) = (d.1 : K𝔭) * q j := hr j
      rw [hrj, mul_smul]
    have hri : r i = 0 :=
      congrFun (bΛ.equivFun.symm.injective
        ((bΛ.equivFun_symm_apply r).trans (hsumΛ.trans bΛ.equivFun.symm.map_zero.symm))) i
    have h0 : (d.1 : K𝔭) * q i = 0 := by
      have hri' : (r i : K𝔭) = (d.1 : K𝔭) * q i := hr i
      rw [← hri', hri, ZeroMemClass.coe_zero]
    exact (mul_eq_zero.mp h0).resolve_left hd_ne
  have hspanK : Submodule.span K𝔭 (Set.range fun i : ι ↦ (bΛ i).1) = ⊤ := by
    have hspanF : Submodule.span F (L' : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
    have hΛ_le : (Λ : Set (K𝔭 ⊗[F] V)) ⊆
        Submodule.span K𝔭 (Set.range fun i : ι ↦ (bΛ i).1) := fun z hz ↦ by
      have hrepr := congrArg Subtype.val (bΛ.sum_repr ⟨z, hz⟩)
      rw [Submodule.coe_sum] at hrepr
      change ∑ i : ι, ((bΛ.repr ⟨z, hz⟩ i : K𝔭) • (bΛ i).1) = z at hrepr
      rw [← hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      have hv : v ∈ Submodule.span F (L' : Set V) := hspanF ▸ Submodule.mem_top
      have h1v : (1 : K𝔭) ⊗ₜ[F] v ∈ Submodule.span K𝔭 (Set.range fun i : ι ↦ (bΛ i).1) := by
        induction hv using Submodule.span_induction with
        | mem u hu => exact hΛ_le (Submodule.subset_span ⟨u, hu, rfl⟩)
        | zero =>
          rw [TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          exact add_mem h₁ h₂
        | smul c u _ hu_ih =>
          have hcu : (1 : K𝔭) ⊗ₜ[F] (c • u) =
              algebraMap F K𝔭 c • ((1 : K𝔭) ⊗ₜ[F] u) := by
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
          rw [hcu]
          exact Submodule.smul_mem _ _ hu_ih
      have ha : a ⊗ₜ[F] v = a • ((1 : K𝔭) ⊗ₜ[F] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha]
      exact Submodule.smul_mem _ a h1v
    | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  let bK : Module.Basis ι K𝔭 (K𝔭 ⊗[F] V) := Module.Basis.mk hliK hspanK.ge
  have hcard_ι : Fintype.card ι = 2 * n := by
    have h1 := (Module.finrank_eq_card_basis bK).symm
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul,
      ← Module.finrank_mul_finrank F E V, Algebra.IsQuadraticExtension.finrank_eq_two F E,
      hn] at h1
    exact h1
  have hmem_smul : ∀ x : ↥Λ,
      x ∈ (𝔪𝔭 • Λ).comap Λ.subtype ↔ ∀ i : ι, bΛ.repr x i ∈ 𝔪𝔭 := by
    let Ssub : Submodule O𝔭 (K𝔭 ⊗[F] V) :=
      { carrier := {z | ∃ hz : z ∈ Λ, ∀ i : ι, bΛ.repr ⟨z, hz⟩ i ∈ 𝔪𝔭}
        zero_mem' := ⟨Λ.zero_mem, fun i ↦ by
          change bΛ.repr 0 i ∈ 𝔪𝔭
          rw [map_zero, Finsupp.zero_apply]
          exact 𝔪𝔭.zero_mem⟩
        add_mem' := fun {z₁ z₂} ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩ ↦ ⟨Λ.add_mem hz₁ hz₂, fun i ↦ by
          change bΛ.repr (⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩) i ∈ 𝔪𝔭
          rw [map_add, Finsupp.add_apply]
          exact 𝔪𝔭.add_mem (h₁ i) (h₂ i)⟩
        smul_mem' := fun c {z} ⟨hz, h⟩ ↦ ⟨Λ.smul_mem c hz, fun i ↦ by
          change bΛ.repr (c • ⟨z, hz⟩) i ∈ 𝔪𝔭
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          exact 𝔪𝔭.mul_mem_left c (h i)⟩ }
    have hsmul_le : 𝔪𝔭 • Λ ≤ Ssub := Submodule.smul_le.mpr fun r hr u hu ↦
      ⟨Λ.smul_mem r hu, fun i ↦ by
        change bΛ.repr (r • ⟨u, hu⟩) i ∈ 𝔪𝔭
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact 𝔪𝔭.mul_mem_right _ hr⟩
    intro x
    refine ⟨fun hx ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨_, hi⟩ := hsmul_le (show x.1 ∈ 𝔪𝔭 • Λ from hx)
      exact hi
    · change x.1 ∈ 𝔪𝔭 • Λ
      have hrepr := congrArg Subtype.val (bΛ.sum_repr x)
      rw [Submodule.coe_sum] at hrepr
      rw [← hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hall i) (bΛ i).2
  let rawQ : ↥Λ → (ι → (O𝔭 ⧸ 𝔪𝔭)) := fun x i ↦ Ideal.Quotient.mk 𝔪𝔭 (bΛ.repr x i)
  have hrawQ_rel : ∀ x₁ x₂ : ↥Λ,
      (Submodule.quotientRel ((𝔪𝔭 • Λ).comap Λ.subtype)).r x₁ x₂ → rawQ x₁ = rawQ x₂ := by
    intro x₁ x₂ hrel
    have hsub := (hmem_smul (x₁ - x₂)).mp ((Submodule.quotientRel_def _).mp hrel)
    funext i
    dsimp only [rawQ]
    have hadd : bΛ.repr x₁ i = bΛ.repr (x₁ - x₂) i + bΛ.repr x₂ i := by
      conv_lhs => rw [show x₁ = x₁ - x₂ + x₂ from (sub_add_cancel x₁ x₂).symm]
      rw [map_add, Finsupp.add_apply]
    rw [Ideal.Quotient.eq, hadd, add_sub_cancel_right]
    exact hsub i
  let qHom : (↥Λ ⧸ (𝔪𝔭 • Λ).comap Λ.subtype) →+ (ι → (O𝔭 ⧸ 𝔪𝔭)) :=
    AddMonoidHom.mk' (Quotient.lift rawQ hrawQ_rel) (by
      intro q₁ q₂
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      funext i
      change Ideal.Quotient.mk 𝔪𝔭 (bΛ.repr (x₁ + x₂) i) = _
      rw [map_add, Finsupp.add_apply, map_add]
      rfl)
  have hq_bij : Function.Bijective qHom := ⟨by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro qx hqx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
    have hx : rawQ x = 0 := hqx
    rw [AddSubgroup.mem_bot, Submodule.Quotient.mk_eq_zero, hmem_smul]
    intro i
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i), fun f ↦ by
    choose c hc using fun i : ι ↦ Ideal.Quotient.mk_surjective (f i)
    refine ⟨Submodule.Quotient.mk (bΛ.equivFun.symm c), funext fun i ↦ ?_⟩
    change Ideal.Quotient.mk 𝔪𝔭 (bΛ.repr (bΛ.equivFun.symm c) i) = f i
    have hci : bΛ.repr (bΛ.equivFun.symm c) i = c i :=
      congrFun (bΛ.equivFun.apply_symm_apply c) i
    rw [hci, hc]⟩
  rw [Nat.card_congr (AddEquiv.ofBijective qHom hq_bij).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι), hcard_ι,
    ← Nat.card_congr (𝔭.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv,
    Ideal.absNorm_of_ne_bot 𝔭.ne_bot, Submodule.cardQuot_apply]

end BadModulusIndexAndCoset

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiSelfDual
