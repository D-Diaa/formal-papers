/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Unramified Regular Local Rings of Mixed Characteristic

A regular local ring `(S, 𝔪)` is *unramified of mixed characteristic `p > 0`* if `S` has
characteristic zero, `p` is a prime integer lying in `𝔪`, and `p ∉ 𝔪²` (equivalently, `p` is part
of a regular system of parameters of `S`, so the quotient `S ⧸ (p)` is again a regular local ring
of Krull dimension `dim S - 1` and characteristic `p`).

## Main definitions

- `IsLocalRing.IsUnramifiedMixedChar`: predicate class for an unramified regular local ring of
  mixed characteristic `p`.

## Main results

- `IsLocalRing.isUnramifiedMixedChar_iff`, `IsLocalRing.IsUnramifiedMixedChar.prime_p`,
  `IsLocalRing.IsUnramifiedMixedChar.natCast_ne_zero`,
  `IsLocalRing.IsUnramifiedMixedChar.one_le_ringKrullDim`: basic API and Krull-dimension lower
  bound `1 ≤ dim S`.
- `IsLocalRing.IsUnramifiedMixedChar.prime_natCast`,
  `IsLocalRing.IsUnramifiedMixedChar.isPrime_span_natCast`,
  `IsLocalRing.IsUnramifiedMixedChar.isRegularLocalRing_quotient`,
  `IsLocalRing.IsUnramifiedMixedChar.uniqueFactorizationMonoid_quotient`,
  `IsLocalRing.IsUnramifiedMixedChar.ringKrullDim_quotient_add_one`,
  `IsLocalRing.IsUnramifiedMixedChar.charP_quotient`: primality of `(p)` and regular local UFD
  structure of the characteristic-`p` quotient `S ⧸ (p)`.
- `IsLocalRing.IsUnramifiedMixedChar.isUnramifiedMixedChar_localization_atPrime`: stability under
  localization at any prime `q` containing `(p : S)`.
- `IsLocalRing.isUnramifiedMixedChar_localization_int_prime`: the localization `ℤ_{(p)}` is an
  unramified regular local ring of mixed characteristic `p`.
- `IsLocalRing.not_isUnramifiedMixedChar_of_field`, `IsLocalRing.not_isUnramifiedMixedChar_rat`:
  no field (in particular `ℚ`) is unramified of mixed characteristic `p`.

## References

- M. Auslander, *Modules over unramified regular local rings*, Illinois J. Math. **5** (1961),
  631–647, doi:10.1215/ijm/1255631585.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  ISBN 978-0-521-36764-6, doi:10.1017/cbo9781139171762.
- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge University Press, 1998,
  ISBN 0-521-56674-6, doi:10.1017/cbo9780511608681.

## Tags

unramified regular local ring, mixed characteristic, prime ideal, unique factorization domain
-/

public section

open Ideal IsLocalRing

namespace IsLocalRing

universe u

private lemma charZero_atPrime {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : Ideal R) [q.IsPrime] : CharZero (Localization.AtPrime q) := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime q)) :=
    IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors
  refine ⟨fun _ _ h ↦ Nat.cast_injective (hinj ?_)⟩
  rw [map_natCast, map_natCast]
  exact h

/-- An *unramified regular local ring of mixed characteristic `p > 0`*: `S` is a regular local ring
of characteristic zero, `p` is prime, `(p : S) ∈ 𝔪_S`, and `(p : S) ∉ 𝔪_S²`. -/
class IsUnramifiedMixedChar (p : ℕ) (S : Type u) [CommRing S] : Prop
    extends IsRegularLocalRing S, CharZero S where
  hp : Nat.Prime p
  mem_maximalIdeal : (p : S) ∈ maximalIdeal S
  notMem_maximalIdeal_sq : (p : S) ∉ maximalIdeal S ^ 2

/-- Unfolding characterization of `IsLocalRing.IsUnramifiedMixedChar`. -/
theorem isUnramifiedMixedChar_iff (p : ℕ) (S : Type u) [CommRing S] :
    IsUnramifiedMixedChar p S ↔
      ∃ (_ : IsRegularLocalRing S), CharZero S ∧ Nat.Prime p ∧
        (p : S) ∈ maximalIdeal S ∧ (p : S) ∉ maximalIdeal S ^ 2 :=
  ⟨fun h ↦ ⟨h.toIsRegularLocalRing, h.toCharZero, h.hp, h.mem_maximalIdeal,
      h.notMem_maximalIdeal_sq⟩,
    fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsUnramifiedMixedChar

section Explicit

variable (p : ℕ) (S : Type u) [CommRing S] [hS : IsUnramifiedMixedChar p S]
include hS

/-- The residue characteristic `p` is prime. -/
theorem prime_p : Nat.Prime p := hS.hp

/-- The image of `p` in `S` is nonzero. -/
theorem natCast_ne_zero : (p : S) ≠ 0 := by
  exact_mod_cast hS.hp.ne_zero

/-- An unramified regular local ring of mixed characteristic has Krull dimension at least `1`. -/
theorem one_le_ringKrullDim : (1 : WithBot ℕ∞) ≤ ringKrullDim S := by
  have : IsRegularLocalRing (S ⧸ Ideal.span {(p : S)}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hS.mem_maximalIdeal
      hS.notMem_maximalIdeal_sq
  have : IsDomain S := TauCeti.IsRegularLocalRing.isDomain
  have hdim : ringKrullDim (S ⧸ Ideal.span {(p : S)}) + 1 = ringKrullDim S :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (IsSMulRegular.of_ne_zero (natCast_ne_zero p S)) hS.mem_maximalIdeal
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span {(p : S)}) :=
    ringKrullDim_nonneg_of_nontrivial
  calc (1 : WithBot ℕ∞) = 0 + 1 := (zero_add 1).symm
    _ ≤ ringKrullDim (S ⧸ Ideal.span {(p : S)}) + 1 := add_le_add_left h0 1
    _ = ringKrullDim S := hdim

end Explicit

variable {p : ℕ} {S : Type u} [CommRing S] [hS : IsUnramifiedMixedChar p S]

/-- The image of `p` in `S` is a prime element (as a regular parameter in `𝔪 \ 𝔪²`). -/
theorem prime_natCast : Prime (p : S) :=
  IsRegularLocalRing.prime_of_mem_maximalIdeal_notMem_sq hS.mem_maximalIdeal
    hS.notMem_maximalIdeal_sq

/-- The principal ideal `(p)` in `S` is prime. -/
theorem isPrime_span_natCast : (Ideal.span {(p : S)}).IsPrime :=
  TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hS.mem_maximalIdeal
    hS.notMem_maximalIdeal_sq

/-- The quotient `S ⧸ (p)` of an unramified regular local ring of mixed characteristic `p` is
again a regular local ring. -/
theorem isRegularLocalRing_quotient :
    IsRegularLocalRing (S ⧸ Ideal.span {(p : S)}) :=
  TauCeti.IsRegularLocalRing.quotient_span_singleton hS.mem_maximalIdeal
    hS.notMem_maximalIdeal_sq

/-- The quotient `S ⧸ (p)` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_quotient :
    UniqueFactorizationMonoid (S ⧸ Ideal.span {(p : S)}) := by
  have : IsRegularLocalRing (S ⧸ Ideal.span {(p : S)}) := isRegularLocalRing_quotient
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- The quotient `S ⧸ (p)` has Krull dimension `dim S - 1`, i.e., `dim (S ⧸ (p)) + 1 = dim S`. -/
theorem ringKrullDim_quotient_add_one :
    ringKrullDim (S ⧸ Ideal.span {(p : S)}) + 1 = ringKrullDim S := by
  have : IsDomain S := TauCeti.IsRegularLocalRing.isDomain
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (IsSMulRegular.of_ne_zero (natCast_ne_zero p S)) hS.mem_maximalIdeal

/-- The quotient `S ⧸ (p)` has characteristic `p`. -/
theorem charP_quotient : CharP (S ⧸ Ideal.span {(p : S)}) p := by
  have : IsRegularLocalRing (S ⧸ Ideal.span {(p : S)}) := isRegularLocalRing_quotient
  have hp0 : ((p : ℕ) : S ⧸ Ideal.span {(p : S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S)})), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (p : S)
  exact (CharP.charP_iff_prime_eq_zero hS.hp).mpr hp0

/-- Every localization `S_q` at a prime `q` containing `p` is again an unramified regular local
ring of mixed characteristic `p`. -/
theorem isUnramifiedMixedChar_localization_atPrime (q : Ideal S) [q.IsPrime]
    (hpq : (p : S) ∈ q) :
    IsUnramifiedMixedChar p (Localization.AtPrime q) := by
  have : IsDomain S := TauCeti.IsRegularLocalRing.isDomain
  have : IsRegularRing S := TauCeti.isRegularRing_of_isRegularLocalRing
  have : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have : CharZero (Localization.AtPrime q) := charZero_atPrime q
  have hmem : (p : Localization.AtPrime q) ∈ maximalIdeal (Localization.AtPrime q) := by
    rw [← map_natCast (algebraMap S (Localization.AtPrime q)),
      ← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
    exact Ideal.mem_map_of_mem _ hpq
  have hnot2 : (p : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ 2 := by
    have : IsRegularLocalRing (S ⧸ Ideal.span {(p : S)}) := isRegularLocalRing_quotient
    have : IsRegularRing (S ⧸ Ideal.span {(p : S)}) :=
      TauCeti.isRegularRing_of_isRegularLocalRing
    let q' : Ideal (S ⧸ Ideal.span {(p : S)}) :=
      q.map (Ideal.Quotient.mk (Ideal.span {(p : S)}))
    have hle : Ideal.span {(p : S)} ≤ q := (Ideal.span_singleton_le_iff_mem q).mpr hpq
    have : q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)
    have hcomap : q'.comap (Ideal.Quotient.mk (Ideal.span {(p : S)})) = q := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hle]
    have : IsRegularLocalRing (Localization.AtPrime q') := inferInstance
    have hspan : (Ideal.span {(p : S)}).map (algebraMap S (Localization.AtPrime q)) =
        Ideal.span {(p : Localization.AtPrime q)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hsub : Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {(p : S)}) q.primeCompl =
        q'.primeCompl := by
      rw [← q'.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk (Ideal.span {(p : S)}))
        Ideal.Quotient.mk_surjective]
      ext x
      simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff,
        Ideal.Quotient.algebraMap_eq, hcomap]
    have : IsLocalization q'.primeCompl
        (Localization.AtPrime q ⧸
          (Ideal.span {(p : S)}).map (algebraMap S (Localization.AtPrime q))) := by
      rw [← hsub]
      infer_instance
    have : IsRegularLocalRing
        (Localization.AtPrime q ⧸ Ideal.span {(p : Localization.AtPrime q)}) :=
      .of_ringEquiv ((IsLocalization.algEquiv q'.primeCompl _
        (Localization.AtPrime q')).toRingEquiv.symm.trans
        (Ideal.quotientEquivAlgOfEq S hspan).toRingEquiv)
    have hp0 : (p : Localization.AtPrime q) ≠ 0 := by exact_mod_cast hS.hp.ne_zero
    exact (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hmem hp0).mp inferInstance
  exact ⟨hS.hp, hmem, hnot2⟩

end IsUnramifiedMixedChar

/-- For every prime `p`, the localization `ℤ_{(p)}` is an unramified regular local ring
of mixed characteristic `p`. -/
theorem isUnramifiedMixedChar_localization_int_prime (p : ℕ) (hp : Nat.Prime p)
    [hpPrime : (Ideal.span {(p : ℤ)}).IsPrime] :
    IsUnramifiedMixedChar p (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  let S := Localization.AtPrime (Ideal.span {(p : ℤ)})
  have : CharZero S := charZero_atPrime (Ideal.span {(p : ℤ)})
  have hp_ne : (p : S) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmax : maximalIdeal S = Ideal.span {(p : S)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)}) S,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsRegularLocalRing S :=
    TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
      (mem_nonZeroDivisors_of_ne_zero hp_ne) hmax
  have hmem : (p : S) ∈ maximalIdeal S := by
    rw [hmax]
    exact Ideal.mem_span_singleton_self (p : S)
  have hnot2 : (p : S) ∉ maximalIdeal S ^ 2 := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    have hu1 : (p : S) * u = (1 : S) := mul_left_cancel₀ hp_ne (by
      calc (p : S) * ((p : S) * u) = (p : S) ^ 2 * u := by ring
        _ = (p : S) := hu.symm
        _ = (p : S) * 1 := (mul_one _).symm)
    exact (IsLocalRing.mem_maximalIdeal (p : S)).mp hmem (isUnit_iff_exists_inv.mpr ⟨u, hu1⟩)
  exact ⟨hp, hmem, hnot2⟩

/-- No field is unramified of mixed characteristic `p`, since its maximal ideal is `(0)`. -/
theorem not_isUnramifiedMixedChar_of_field (p : ℕ) (K : Type u) [Field K] :
    ¬ IsUnramifiedMixedChar p K := by
  intro h
  have : CharZero K := h.toCharZero
  have hmem : (p : K) ∈ maximalIdeal K := h.mem_maximalIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hmem
  exact h.hp.ne_zero (by exact_mod_cast hmem)

/-- The field `ℚ` is a regular local ring of characteristic zero, yet is not unramified of mixed
characteristic `p` for any `p`. -/
theorem not_isUnramifiedMixedChar_rat (p : ℕ) : ¬ IsUnramifiedMixedChar p ℚ :=
  not_isUnramifiedMixedChar_of_field p ℚ

end IsLocalRing
