/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Krull Dimension Bounds under Localization, Finite Polynomial Maps, and Dimension-One Domains

This module establishes basic Krull dimension bounds and prime classifications under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Localization monotonicity**: localizing a commutative ring does not increase its Krull
  dimension (`ringKrullDim_le_of_isLocalization`).
* **Finite algebras over polynomial rings**: an algebra finite over `A[X]` (`[IsNoetherianRing A]`)
  has Krull dimension at most `ringKrullDim A + 1` (`ringKrullDim_le_of_finite_polynomial`), and
  in particular at most `1` over a field `K` (`ringKrullDim_le_one_of_finite_polynomial`).
* **Primes in dimension-one local domains**: every prime ideal of a local integral domain of
  Krull dimension at most one (in particular, any discrete valuation ring or `PowerSeries k` over a
  field `k`) is either `⊥` or `IsLocalRing.maximalIdeal R`.

## Main results

* `PaperLib.RingTheory.KrullDimension.ringKrullDim_le_of_isLocalization`
* `PaperLib.RingTheory.KrullDimension.ringKrullDim_le_of_finite_polynomial`
* `PaperLib.RingTheory.KrullDimension.ringKrullDim_le_one_of_finite_polynomial`
* `PaperLib.RingTheory.KrullDimension.isPrime_eq_bot_or_maximalIdeal_of_krullDimLE_one`
* `PaperLib.RingTheory.KrullDimension.isDiscreteValuationRing_prime_eq_bot_or_maximalIdeal`
* `PaperLib.RingTheory.KrullDimension.powerSeries_prime_eq_bot_or_maximalIdeal`

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
-/

namespace PaperLib.RingTheory.KrullDimension

universe u v

/-- Localizing a commutative ring does not increase its Krull dimension. -/
public theorem ringKrullDim_le_of_isLocalization
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro p q hpq
  refine lt_of_le_of_ne (fun x hx => hpq.le hx) fun heq => hpq.ne ?_
  have hcomap : p.asIdeal.comap (algebraMap R S) = q.asIdeal.comap (algebraMap R S) :=
    congrArg PrimeSpectrum.asIdeal heq
  ext z
  obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [IsLocalization.mk'_mem_iff, IsLocalization.mk'_mem_iff]
  exact SetLike.ext_iff.mp hcomap x

/-- An algebra finite over `Polynomial A` (for a Noetherian ring `A`) has Krull dimension at
most `ringKrullDim A + 1`. -/
public theorem ringKrullDim_le_of_finite_polynomial
    {A : Type u} {B : Type v} [CommRing A] [IsNoetherianRing A] [CommRing B]
    {φ : Polynomial A →+* B} (hφ : φ.Finite) :
    ringKrullDim B ≤ ringKrullDim A + 1 := by
  let _ : Algebra (Polynomial A) B := φ.toAlgebra
  have _ : Module.Finite (Polynomial A) B := RingHom.finite_algebraMap.mp hφ
  have _ : Algebra.IsIntegral (Polynomial A) B := Algebra.IsIntegral.of_finite (Polynomial A) B
  refine (TauCeti.ringKrullDim_le_of_isIntegral (R := Polynomial A) (S := B)).trans_eq ?_
  exact Polynomial.ringKrullDim_of_isNoetherianRing

/-- An algebra finite over `Polynomial K` (for a field `K`) has Krull dimension at most `1`. -/
public theorem ringKrullDim_le_one_of_finite_polynomial
    {K : Type u} {B : Type v} [Field K] [CommRing B]
    {φ : Polynomial K →+* B} (hφ : φ.Finite) :
    ringKrullDim B ≤ 1 :=
  (ringKrullDim_le_of_finite_polynomial hφ).trans_eq <| by
    rw [ringKrullDim_eq_zero_of_field, zero_add]

/-- Every prime ideal of a local integral domain of Krull dimension at most one is either `⊥` or
`IsLocalRing.maximalIdeal R`. -/
public theorem isPrime_eq_bot_or_maximalIdeal_of_krullDimLE_one
    {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (p : Ideal R) [hp : p.IsPrime] :
    p = ⊥ ∨ p = IsLocalRing.maximalIdeal R := by
  by_cases hp0 : p = ⊥
  · exact Or.inl hp0
  · exact Or.inr (IsLocalRing.eq_maximalIdeal (hp.isMaximal_of_ne_bot hp0))

/-- Every prime ideal of a discrete valuation ring is either `⊥` or `IsLocalRing.maximalIdeal R`. -/
public theorem isDiscreteValuationRing_prime_eq_bot_or_maximalIdeal
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : Ideal R) [p.IsPrime] :
    p = ⊥ ∨ p = IsLocalRing.maximalIdeal R :=
  isPrime_eq_bot_or_maximalIdeal_of_krullDimLE_one p

/-- Every prime ideal of `PowerSeries k` (over a field `k`) is either `⊥` or
`IsLocalRing.maximalIdeal (PowerSeries k)`. -/
public theorem powerSeries_prime_eq_bot_or_maximalIdeal
    {k : Type u} [Field k] (p : Ideal (PowerSeries k)) [p.IsPrime] :
    p = ⊥ ∨ p = IsLocalRing.maximalIdeal (PowerSeries k) :=
  isDiscreteValuationRing_prime_eq_bot_or_maximalIdeal p

end PaperLib.RingTheory.KrullDimension
