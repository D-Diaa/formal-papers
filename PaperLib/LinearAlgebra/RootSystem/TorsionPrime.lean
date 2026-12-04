/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.BadPrime
public import PaperLib.RepresentationTheory.GeometricSatake.BadPrime
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Torsion Primes, Good Springer Exponents, and Rather Good Coefficient Rings

This module develops exceptional Dynkin types, good Springer characteristic exponents, Steinberg
torsion primes, nilpotent centralizer component-group primes, and rather good and easy coefficient
semirings on `TauCeti.DynkinType` and `Finset TauCeti.DynkinType`, all proved under standard Lean
axioms.

## Main definitions

- `PaperLib.DynkinType.IsExceptional`: predicate carving out the five exceptional Dynkin types
  (`E6`, `E7`, `E8`, `F4`, `G2`), defined as `¬ t.IsClassical`.
- `PaperLib.DynkinType.IsGoodSpringerChar`: characteristic-exponent hypothesis on a finite set of
  Dynkin factors `factors` and `p : ℕ` (`p = 1`, or `p` is prime, is a good characteristic for
  every classical factor in `factors`, and strictly exceeds `t.coxeterNumber` for every
  exceptional factor in `factors`).
- `PaperLib.DynkinType.torsionPrimes`: Steinberg torsion primes of the simply connected root
  system of a Dynkin type (`∅` for `A n`, `C n`, `B n` with `n < 3`, and `D n` with `n < 4`;
  `{2}` for `B n` with `3 ≤ n`, `D n` with `4 ≤ n`, and `G2`; `{2, 3}` for `E6`, `E7`, `F4`; and
  `{2, 3, 5}` for `E8`).
- `PaperLib.DynkinType.nilpotentCentralizerCompPrimes`: prime divisors of the nilpotent
  centralizer component groups `A_G(O)` for adjoint groups of a given Dynkin type.
- `PaperLib.DynkinType.IsRatherGoodRing`: predicate asserting that every bad prime of every
  Dynkin factor in `factors` is a unit in a commutative semiring `Λ`.
- `PaperLib.DynkinType.IsEasyRing`: predicate asserting that `Λ` is rather good for `factors` and
  the Weyl group order `|W(t)|` of every `t ∈ factors` is a unit in `Λ`.

## Main results

- `PaperLib.DynkinType.isExceptional_dual_iff`
- `PaperLib.DynkinType.isGoodSpringerChar_of_charZero`,
  `PaperLib.DynkinType.IsGoodSpringerChar.expChar_is_prime_or_one`,
  `PaperLib.DynkinType.IsGoodSpringerChar.isGoodCharacteristic_of_mem`,
  `PaperLib.DynkinType.isGoodSpringerChar_typeA_any`,
  `PaperLib.DynkinType.isGoodSpringerChar_typeA_of_expChar`
- `PaperLib.DynkinType.isBadPrime_of_mem_torsionPrimes`,
  `PaperLib.DynkinType.prime_of_mem_torsionPrimes`,
  `PaperLib.DynkinType.nilpotentCentralizerCompPrimes_eq_badPrimeFinset`,
  `PaperLib.DynkinType.mem_nilpotentCentralizerCompPrimes_iff_isBadPrime`,
  `PaperLib.DynkinType.torsionPrimes_subset_nilpotentCentralizerCompPrimes`
- `PaperLib.DynkinType.isRatherGoodRing_iff_isUnit_groupBadPrimeProd`,
  `PaperLib.DynkinType.isEasyRing_of_isUnit_weylGroupOrder`,
  `PaperLib.DynkinType.isRatherGoodRing_of_algebra_localization_away`,
  `PaperLib.DynkinType.isRatherGood_int_typeA`,
  `PaperLib.DynkinType.isRatherGood_localization_two_classical`,
  `PaperLib.DynkinType.isRatherGood_localization_thirty_general`

## References

- N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser Boston, 2009,
  DOI: `10.1007/978-0-8176-4938-8`.
- J. E. Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, Mathematical Surveys and
  Monographs, vol. 43, American Mathematical Society, 2011, DOI: `10.1090/surv/043`.
- R. Steinberg, *Torsion in reductive groups*, Advances in Mathematics **15** (1975), 63–92,
  DOI: `10.1016/0001-8708(75)90125-5`.
-/

public section

namespace PaperLib.DynkinType

open TauCeti (DynkinType)
open TauCeti.DynkinType

/-! ### Exceptional Dynkin types -/

section Exceptional

/-- Predicate carving out the five exceptional Dynkin types `E6`, `E7`, `E8`, `F4`, and `G2`. -/
def IsExceptional (t : DynkinType) : Prop :=
  ¬ t.IsClassical

/-- Decidability of `PaperLib.DynkinType.IsExceptional`. -/
instance instDecidablePredIsExceptional : DecidablePred IsExceptional := fun t ↦
  inferInstanceAs (Decidable (¬ t.IsClassical))

/-- Characterization of `PaperLib.DynkinType.IsExceptional` as the negation of `IsClassical`. -/
@[grind =]
theorem isExceptional_iff_not_isClassical (t : DynkinType) :
    IsExceptional t ↔ ¬ t.IsClassical :=
  Iff.rfl

/-- Type `A n` is not exceptional. -/
@[simp, grind .]
theorem not_isExceptional_A (n : ℕ) : ¬ IsExceptional (A n) :=
  fun h ↦ h (isClassical_A n)

/-- Type `B n` is not exceptional. -/
@[simp, grind .]
theorem not_isExceptional_B (n : ℕ) : ¬ IsExceptional (B n) :=
  fun h ↦ h (isClassical_B n)

/-- Type `C n` is not exceptional. -/
@[simp, grind .]
theorem not_isExceptional_C (n : ℕ) : ¬ IsExceptional (C n) :=
  fun h ↦ h (isClassical_C n)

/-- Type `D n` is not exceptional. -/
@[simp, grind .]
theorem not_isExceptional_D (n : ℕ) : ¬ IsExceptional (D n) :=
  fun h ↦ h (isClassical_D n)

/-- Type `E6` is exceptional. -/
@[simp, grind .]
theorem isExceptional_E6 : IsExceptional E6 :=
  not_isClassical_E6

/-- Type `E7` is exceptional. -/
@[simp, grind .]
theorem isExceptional_E7 : IsExceptional E7 :=
  not_isClassical_E7

/-- Type `E8` is exceptional. -/
@[simp, grind .]
theorem isExceptional_E8 : IsExceptional E8 :=
  not_isClassical_E8

/-- Type `F4` is exceptional. -/
@[simp, grind .]
theorem isExceptional_F4 : IsExceptional F4 :=
  not_isClassical_F4

/-- Type `G2` is exceptional. -/
@[simp, grind .]
theorem isExceptional_G2 : IsExceptional G2 :=
  not_isClassical_G2

/-- Langlands/root-system duality preserves `PaperLib.DynkinType.IsExceptional`. -/
@[simp, grind =]
theorem isExceptional_dual_iff (t : DynkinType) :
    IsExceptional t.dual ↔ IsExceptional t := by
  rw [isExceptional_iff_not_isClassical, isExceptional_iff_not_isClassical, isClassical_dual_iff]

end Exceptional

/-! ### Good Springer characteristic exponents -/

section GoodSpringerChar

/-- Good Springer characteristic-exponent hypothesis on `p : ℕ` for a finite set of Dynkin factors
`factors`: either `p = 1` (characteristic zero), or `p` is prime, is a good characteristic for
every classical factor in `factors`, and strictly exceeds the Coxeter number `t.coxeterNumber` of
every exceptional factor in `factors`. -/
def IsGoodSpringerChar (factors : Finset DynkinType) (p : ℕ) : Prop :=
  p = 1 ∨
    Nat.Prime p ∧
      (∀ t ∈ factors, t.IsClassical → t.IsGoodCharacteristic p) ∧
      (∀ t ∈ factors, IsExceptional t → t.coxeterNumber < p)

/-- Characterization of `PaperLib.DynkinType.IsGoodSpringerChar`. -/
@[grind =]
theorem isGoodSpringerChar_iff (factors : Finset DynkinType) (p : ℕ) :
    IsGoodSpringerChar factors p ↔
      p = 1 ∨
        Nat.Prime p ∧
          (∀ t ∈ factors, t.IsClassical → t.IsGoodCharacteristic p) ∧
          (∀ t ∈ factors, IsExceptional t → t.coxeterNumber < p) :=
  Iff.rfl

/-- Characteristic exponent `p = 1` satisfies `IsGoodSpringerChar` for any Dynkin factor set. -/
@[grind .]
theorem isGoodSpringerChar_one (factors : Finset DynkinType) :
    IsGoodSpringerChar factors 1 :=
  Or.inl rfl

/-- Over any semiring `R` of characteristic zero (`[CharZero R]`), its exponential characteristic
`p` satisfies `IsGoodSpringerChar` for any Dynkin factor set. -/
theorem isGoodSpringerChar_of_charZero (R : Type*) [Semiring R] [CharZero R]
    (p : ℕ) [ExpChar R p] (factors : Finset DynkinType) :
    IsGoodSpringerChar factors p :=
  (expChar_one_of_char_zero R p).symm ▸ isGoodSpringerChar_one factors

/-- Every natural number satisfying `IsGoodSpringerChar` is either prime or equal to `1`. -/
theorem IsGoodSpringerChar.expChar_is_prime_or_one {factors : Finset DynkinType} {p : ℕ}
    (h : IsGoodSpringerChar factors p) :
    Nat.Prime p ∨ p = 1 := by
  rcases h with rfl | ⟨hp, _, _⟩
  · exact Or.inr rfl
  · exact Or.inl hp

/-- Contravariant monotonicity of `IsGoodSpringerChar` under subset inclusion of factor sets. -/
theorem IsGoodSpringerChar.mono {factors₁ factors₂ : Finset DynkinType} {p : ℕ}
    (h : IsGoodSpringerChar factors₂ p) (hsub : factors₁ ⊆ factors₂) :
    IsGoodSpringerChar factors₁ p := by
  rcases h with rfl | ⟨hp, hC, hE⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hp, fun t ht ↦ hC t (hsub ht), fun t ht ↦ hE t (hsub ht)⟩

/-- When `p ≠ 1` satisfies `IsGoodSpringerChar factors p`, every valid member `t ∈ factors`
(classical or exceptional) has `p` as a good characteristic. -/
theorem IsGoodSpringerChar.isGoodCharacteristic_of_mem {factors : Finset DynkinType} {p : ℕ}
    (h : IsGoodSpringerChar factors p) (hp : p ≠ 1) {t : DynkinType} (ht : t ∈ factors)
    (hvalid : t.Valid) :
    t.IsGoodCharacteristic p := by
  rcases h with rfl | ⟨hprime, hC, hE⟩
  · exact absurd rfl hp
  · by_cases hcl : t.IsClassical
    · exact hC t ht hcl
    · exact isGoodCharacteristic_of_valid_of_coxeterNumber_lt hvalid hprime (hE t ht hcl)

/-- Type `A n` satisfies `IsGoodSpringerChar {.A n} p` for every characteristic exponent
`p = 1 ∨ Nat.Prime p`. -/
theorem isGoodSpringerChar_typeA_any (n p : ℕ) (hp : p = 1 ∨ Nat.Prime p) :
    IsGoodSpringerChar {.A n} p := by
  rcases hp with rfl | hp
  · exact Or.inl rfl
  · refine Or.inr ⟨hp, fun t ht _ ↦ ?_, fun t ht hex ↦ ?_⟩
    · rw [Finset.mem_singleton] at ht
      subst ht
      exact (isGoodCharacteristic_iff_not_isBadPrime hp).mpr (not_isBadPrime_A n p)
    · rw [Finset.mem_singleton] at ht
      subst ht
      exact False.elim (not_isExceptional_A n hex)

/-- Any finite collection of type-`A` factors satisfies `IsGoodSpringerChar` for every
characteristic exponent `p` of a semiring `R` (`[ExpChar R p]`). -/
theorem isGoodSpringerChar_typeA_of_expChar (R : Type*) [Semiring R] (p : ℕ) [ExpChar R p]
    (factors : Finset DynkinType) (hA : ∀ t ∈ factors, t.IsTypeA) :
    IsGoodSpringerChar factors p := by
  rcases expChar_is_prime_or_one R p with hp | rfl
  · refine Or.inr ⟨hp, fun t ht _ ↦ ?_, fun t ht hex ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := (isTypeA_iff_exists t).mp (hA t ht)
      exact (isGoodCharacteristic_iff_not_isBadPrime hp).mpr (not_isBadPrime_A n p)
    · exact False.elim (hex (hA t ht).isClassical)
  · exact Or.inl rfl

/-- Negative witness: `p = 5` is not a good Springer characteristic exponent for `E8`
(`h(E8) = 30 ≥ 5`). -/
theorem not_isGoodSpringerChar_e8_char_5 : ¬ IsGoodSpringerChar {E8} 5 := by
  rintro (h | ⟨_, _, hE⟩)
  · omega
  · have hlt := hE E8 (Finset.mem_singleton_self E8) isExceptional_E8
    rw [coxeterNumber_E8] at hlt
    omega

/-- Negative witness: composite `p = 32` is not a good Springer characteristic exponent for `E8`,
even though `h(E8) = 30 < 32`. -/
theorem not_isGoodSpringerChar_e8_char_32 : ¬ IsGoodSpringerChar {E8} 32 := by
  rintro (h | ⟨hp, _, _⟩)
  · omega
  · exact (by decide : ¬ Nat.Prime 32) hp

/-- Negative witness: `p = 0` is not a good Springer characteristic exponent even for `∅`. -/
theorem not_isGoodSpringerChar_empty_zero : ¬ IsGoodSpringerChar ∅ 0 := by
  rintro (h | ⟨hp, _, _⟩)
  · omega
  · exact Nat.not_prime_zero hp

/-- Negative witness: `p = 2` is not a good Springer characteristic exponent for `B 2` (`2` is a
bad prime of the classical factor `B 2`). -/
theorem not_isGoodSpringerChar_b2_char_2 : ¬ IsGoodSpringerChar {.B 2} 2 := by
  rintro (h | ⟨_, hC, _⟩)
  · omega
  · have hgood := hC (B 2) (Finset.mem_singleton_self (B 2)) (isClassical_B 2)
    exact hgood.not_isBadPrime ((isBadPrime_B 2 2).mpr rfl)

example : IsGoodSpringerChar {.B 2, .E8} 31 := by
  refine Or.inr ⟨by decide, fun t ht hcl ↦ ?_, fun t ht hex ↦ ?_⟩
  · rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact (isGoodCharacteristic_iff_not_isBadPrime (by decide)).mpr (by simp)
    · rw [Finset.mem_singleton] at ht'
      subst ht'
      exact False.elim (not_isClassical_E8 hcl)
  · rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact False.elim (not_isExceptional_B 2 hex)
    · rw [Finset.mem_singleton] at ht'
      subst ht'
      rw [coxeterNumber_E8]
      omega

end GoodSpringerChar

/-! ### Steinberg torsion primes and nilpotent centralizer component-group primes -/

section TorsionAndCompPrimes

/-- Steinberg torsion primes of the simply connected root system of Dynkin type `t`: `∅` for
`A n`, `C n`, `B n` with `n < 3`, and `D n` with `n < 4`; `{2}` for `B n` with `3 ≤ n`, `D n`
with `4 ≤ n`, and `G2`; `{2, 3}` for `E6`, `E7`, and `F4`; and `{2, 3, 5}` for `E8`. -/
def torsionPrimes : DynkinType → Finset ℕ
  | .A _ | .C _ => ∅
  | .B n => if 3 ≤ n then {2} else ∅
  | .D n => if 4 ≤ n then {2} else ∅
  | .G2 => {2}
  | .E6 | .E7 | .F4 => {2, 3}
  | .E8 => {2, 3, 5}

/-- Type `A n` has no Steinberg torsion primes. -/
@[simp, grind =]
theorem torsionPrimes_A (n : ℕ) : torsionPrimes (A n) = ∅ := by rfl

/-- Type `B n` has Steinberg torsion primes `{2}` when `3 ≤ n` and `∅` otherwise. -/
@[simp, grind =]
theorem torsionPrimes_B (n : ℕ) : torsionPrimes (B n) = if 3 ≤ n then {2} else ∅ := by rfl

/-- For `n < 3`, type `B n` has no Steinberg torsion primes. -/
theorem torsionPrimes_B_of_lt {n : ℕ} (hn : n < 3) : torsionPrimes (B n) = ∅ := by
  rw [torsionPrimes_B, ite_eq_right (by omega)]

/-- For `3 ≤ n`, the Steinberg torsion primes of type `B n` are `{2}`. -/
theorem torsionPrimes_B_of_le {n : ℕ} (hn : 3 ≤ n) : torsionPrimes (B n) = {2} := by
  rw [torsionPrimes_B, ite_eq_left hn]

/-- Type `B 2` (isomorphic to `C 2`) has no Steinberg torsion primes. -/
theorem torsionPrimes_B_two : torsionPrimes (B 2) = ∅ :=
  torsionPrimes_B_of_lt (by omega)

/-- Type `C n` has no Steinberg torsion primes. -/
@[simp, grind =]
theorem torsionPrimes_C (n : ℕ) : torsionPrimes (C n) = ∅ := by rfl

/-- Type `D n` has Steinberg torsion primes `{2}` when `4 ≤ n` and `∅` otherwise. -/
@[simp, grind =]
theorem torsionPrimes_D (n : ℕ) : torsionPrimes (D n) = if 4 ≤ n then {2} else ∅ := by rfl

/-- For `n < 4`, type `D n` has no Steinberg torsion primes. -/
theorem torsionPrimes_D_of_lt {n : ℕ} (hn : n < 4) : torsionPrimes (D n) = ∅ := by
  rw [torsionPrimes_D, ite_eq_right (by omega)]

/-- For `4 ≤ n`, the Steinberg torsion primes of type `D n` are `{2}`. -/
theorem torsionPrimes_D_of_le {n : ℕ} (hn : 4 ≤ n) : torsionPrimes (D n) = {2} := by
  rw [torsionPrimes_D, ite_eq_left hn]

/-- Type `D 3` (isomorphic to `A 3`) has no Steinberg torsion primes. -/
theorem torsionPrimes_D_three : torsionPrimes (D 3) = ∅ :=
  torsionPrimes_D_of_lt (by omega)

/-- Type `E6` has Steinberg torsion primes `{2, 3}`. -/
@[simp, grind =]
theorem torsionPrimes_E6 : torsionPrimes E6 = {2, 3} := by rfl

/-- Type `E7` has Steinberg torsion primes `{2, 3}`. -/
@[simp, grind =]
theorem torsionPrimes_E7 : torsionPrimes E7 = {2, 3} := by rfl

/-- Type `E8` has Steinberg torsion primes `{2, 3, 5}`. -/
@[simp, grind =]
theorem torsionPrimes_E8 : torsionPrimes E8 = {2, 3, 5} := by rfl

/-- Type `F4` has Steinberg torsion primes `{2, 3}`. -/
@[simp, grind =]
theorem torsionPrimes_F4 : torsionPrimes F4 = {2, 3} := by rfl

/-- Type `G2` has Steinberg torsion primes `{2}`. -/
@[simp, grind =]
theorem torsionPrimes_G2 : torsionPrimes G2 = {2} := by rfl

example : torsionPrimes (B 0) = ∅ ∧ torsionPrimes (B 1) = ∅ ∧
    torsionPrimes (D 0) = ∅ ∧ torsionPrimes (D 1) = ∅ ∧ torsionPrimes (D 2) = ∅ :=
  ⟨torsionPrimes_B_of_lt (by omega), torsionPrimes_B_of_lt (by omega),
    torsionPrimes_D_of_lt (by omega), torsionPrimes_D_of_lt (by omega),
    torsionPrimes_D_of_lt (by omega)⟩

/-- Every Steinberg torsion prime of a Dynkin type is a bad prime of that type. -/
theorem isBadPrime_of_mem_torsionPrimes {t : DynkinType} {q : ℕ} (hq : q ∈ torsionPrimes t) :
    t.IsBadPrime q := by
  cases t with
  | A _ | C _ => simp at hq
  | B n =>
    rw [torsionPrimes_B] at hq
    by_cases hn : 3 ≤ n
    · rw [ite_eq_left hn, Finset.mem_singleton] at hq
      rw [isBadPrime_B]
      exact hq
    · rw [ite_eq_right hn] at hq
      simp at hq
  | D n =>
    rw [torsionPrimes_D] at hq
    by_cases hn : 4 ≤ n
    · rw [ite_eq_left hn, Finset.mem_singleton] at hq
      rw [isBadPrime_D]
      exact hq
    · rw [ite_eq_right hn] at hq
      simp at hq
  | G2 =>
    rw [torsionPrimes_G2, Finset.mem_singleton] at hq
    rw [isBadPrime_G2]
    exact Or.inl hq
  | E6 =>
    rw [torsionPrimes_E6, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [isBadPrime_E6]
    exact hq
  | E7 =>
    rw [torsionPrimes_E7, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [isBadPrime_E7]
    exact hq
  | F4 =>
    rw [torsionPrimes_F4, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [isBadPrime_F4]
    exact hq
  | E8 =>
    rw [torsionPrimes_E8, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [isBadPrime_E8]
    exact hq

/-- Every Steinberg torsion prime of a Dynkin type is prime. -/
theorem prime_of_mem_torsionPrimes {t : DynkinType} {q : ℕ} (hq : q ∈ torsionPrimes t) :
    Nat.Prime q :=
  (isBadPrime_of_mem_torsionPrimes hq).prime

/-- Prime divisors of the nilpotent centralizer component groups `A_G(O)` for adjoint groups of
Dynkin type `t`: `∅` for `A n`, `{2}` for `B n`, `C n`, `D n`, `{2, 3}` for `E6`, `E7`, `F4`,
`G2`, and `{2, 3, 5}` for `E8`. -/
def nilpotentCentralizerCompPrimes : DynkinType → Finset ℕ
  | .A _ => ∅
  | .B _ | .C _ | .D _ => {2}
  | .E6 | .E7 | .F4 | .G2 => {2, 3}
  | .E8 => {2, 3, 5}

/-- Type `A n` has no nilpotent centralizer component-group primes. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_A (n : ℕ) :
    nilpotentCentralizerCompPrimes (A n) = ∅ := by rfl

/-- Type `B n` has nilpotent centralizer component-group primes `{2}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_B (n : ℕ) :
    nilpotentCentralizerCompPrimes (B n) = {2} := by rfl

/-- Type `C n` has nilpotent centralizer component-group primes `{2}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_C (n : ℕ) :
    nilpotentCentralizerCompPrimes (C n) = {2} := by rfl

/-- Type `D n` has nilpotent centralizer component-group primes `{2}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_D (n : ℕ) :
    nilpotentCentralizerCompPrimes (D n) = {2} := by rfl

/-- Type `E6` has nilpotent centralizer component-group primes `{2, 3}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_E6 :
    nilpotentCentralizerCompPrimes E6 = {2, 3} := by rfl

/-- Type `E7` has nilpotent centralizer component-group primes `{2, 3}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_E7 :
    nilpotentCentralizerCompPrimes E7 = {2, 3} := by rfl

/-- Type `E8` has nilpotent centralizer component-group primes `{2, 3, 5}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_E8 :
    nilpotentCentralizerCompPrimes E8 = {2, 3, 5} := by rfl

/-- Type `F4` has nilpotent centralizer component-group primes `{2, 3}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_F4 :
    nilpotentCentralizerCompPrimes F4 = {2, 3} := by rfl

/-- Type `G2` has nilpotent centralizer component-group primes `{2, 3}`. -/
@[simp, grind =]
theorem nilpotentCentralizerCompPrimes_G2 :
    nilpotentCentralizerCompPrimes G2 = {2, 3} := by rfl

/-- The nilpotent centralizer component-group primes of a Dynkin type coincide with its bad-prime
finset `t.badPrimeFinset`. -/
theorem nilpotentCentralizerCompPrimes_eq_badPrimeFinset (t : DynkinType) :
    nilpotentCentralizerCompPrimes t = t.badPrimeFinset := by
  cases t <;> simp

/-- Membership in `PaperLib.DynkinType.nilpotentCentralizerCompPrimes t` is equivalent to
`t.IsBadPrime`. -/
theorem mem_nilpotentCentralizerCompPrimes_iff_isBadPrime {t : DynkinType} {q : ℕ} :
    q ∈ nilpotentCentralizerCompPrimes t ↔ t.IsBadPrime q := by
  rw [nilpotentCentralizerCompPrimes_eq_badPrimeFinset, mem_badPrimeFinset_iff]

/-- Every Steinberg torsion prime belongs to
`PaperLib.DynkinType.nilpotentCentralizerCompPrimes t`. -/
theorem torsionPrimes_subset_nilpotentCentralizerCompPrimes (t : DynkinType) :
    torsionPrimes t ⊆ nilpotentCentralizerCompPrimes t := fun _ hq ↦
  mem_nilpotentCentralizerCompPrimes_iff_isBadPrime.mpr (isBadPrime_of_mem_torsionPrimes hq)

end TorsionAndCompPrimes

/-! ### Rather good and easy coefficient semirings -/

section CoefficientRings

/-- A commutative semiring `Λ` (in particular, any `ℤ[1/p]`-algebra) is *rather good* for a finite
set of Dynkin factors `factors` if every bad prime of every factor `t ∈ factors` is a unit in
`Λ`. -/
def IsRatherGoodRing (factors : Finset DynkinType) (Λ : Type*) [CommSemiring Λ] : Prop :=
  ∀ t ∈ factors, ∀ q : ℕ, t.IsBadPrime q → IsUnit (q : Λ)

/-- Every bad prime of every Dynkin factor `t ∈ factors` is a unit in a rather good semiring. -/
theorem IsRatherGoodRing.isUnit_of_isBadPrime {factors : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsRatherGoodRing factors Λ) (t : DynkinType) (ht : t ∈ factors)
    (q : ℕ) (hq : t.IsBadPrime q) :
    IsUnit (q : Λ) :=
  h t ht q hq

/-- Every Steinberg torsion prime of every Dynkin factor `t ∈ factors` is a unit in a rather good
semiring. -/
theorem IsRatherGoodRing.isUnit_of_mem_torsionPrimes {factors : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsRatherGoodRing factors Λ) (t : DynkinType) (ht : t ∈ factors)
    (q : ℕ) (hq : q ∈ torsionPrimes t) :
    IsUnit (q : Λ) :=
  h t ht q (isBadPrime_of_mem_torsionPrimes hq)

/-- Every nilpotent centralizer component-group prime of every Dynkin factor `t ∈ factors` is a
unit in a rather good semiring. -/
theorem IsRatherGoodRing.isUnit_of_mem_compPrimes {factors : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsRatherGoodRing factors Λ) (t : DynkinType) (ht : t ∈ factors)
    (q : ℕ) (hq : q ∈ nilpotentCentralizerCompPrimes t) :
    IsUnit (q : Λ) :=
  h t ht q (mem_nilpotentCentralizerCompPrimes_iff_isBadPrime.mp hq)

/-- A commutative semiring `Λ` is rather good for `factors` if and only if the squarefree group
bad-prime product `groupBadPrimeProd factors` maps to a unit in `Λ`. -/
theorem isRatherGoodRing_iff_isUnit_groupBadPrimeProd (factors : Finset DynkinType) (Λ : Type*)
    [CommSemiring Λ] :
    IsRatherGoodRing factors Λ ↔ IsUnit (groupBadPrimeProd factors : Λ) :=
  (isUnit_natCast_groupBadPrimeProd_iff (R := Λ) factors).symm

/-- Contravariant monotonicity of `IsRatherGoodRing` under subset inclusion of factor sets. -/
theorem IsRatherGoodRing.mono {factors₁ factors₂ : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsRatherGoodRing factors₂ Λ) (hsub : factors₁ ⊆ factors₂) :
    IsRatherGoodRing factors₁ Λ :=
  fun t ht q hq ↦ h t (hsub ht) q hq

/-- A commutative semiring `Λ` is *easy* for `factors` if it is rather good for `factors` and the
Weyl group order `|W(t)|` of every `t ∈ factors` is invertible in `Λ`. -/
def IsEasyRing (factors : Finset DynkinType) (Λ : Type*) [CommSemiring Λ] : Prop :=
  IsRatherGoodRing factors Λ ∧ ∀ t ∈ factors, IsUnit (t.weylGroupOrder : Λ)

/-- Every easy semiring for `factors` is rather good for `factors`. -/
theorem IsEasyRing.isRatherGoodRing {factors : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsEasyRing factors Λ) :
    IsRatherGoodRing factors Λ :=
  h.left

/-- The Weyl group order `|W(t)|` of every Dynkin factor `t ∈ factors` is a unit in an easy
semiring. -/
theorem IsEasyRing.isUnit_weylGroupOrder {factors : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsEasyRing factors Λ) (t : DynkinType) (ht : t ∈ factors) :
    IsUnit (t.weylGroupOrder : Λ) :=
  h.right t ht

/-- Characterization of `PaperLib.DynkinType.IsEasyRing`. -/
@[grind =]
theorem isEasyRing_iff (factors : Finset DynkinType) (Λ : Type*) [CommSemiring Λ] :
    IsEasyRing factors Λ ↔
      IsRatherGoodRing factors Λ ∧ ∀ t ∈ factors, IsUnit (t.weylGroupOrder : Λ) :=
  Iff.rfl

/-- If every factor in `factors` is valid and `|W(t)|` is invertible in `Λ` for all
`t ∈ factors`, then `Λ` is an easy semiring (and in particular rather good) for `factors`. -/
theorem isEasyRing_of_isUnit_weylGroupOrder {factors : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (hvalid : ∀ t ∈ factors, t.Valid)
    (hW : ∀ t ∈ factors, IsUnit (t.weylGroupOrder : Λ)) :
    IsEasyRing factors Λ := by
  refine ⟨fun t ht q hq ↦ ?_, hW⟩
  obtain ⟨m, hm⟩ := hq.dvd_weylGroupOrder (hvalid t ht)
  have hdvd : (q : Λ) ∣ (t.weylGroupOrder : Λ) := ⟨m, by rw [hm, Nat.cast_mul]⟩
  exact isUnit_of_dvd_unit hdvd (hW t ht)

/-- Contravariant monotonicity of `IsEasyRing` under subset inclusion of factor sets. -/
theorem IsEasyRing.mono {factors₁ factors₂ : Finset DynkinType} {Λ : Type*}
    [CommSemiring Λ] (h : IsEasyRing factors₂ Λ) (hsub : factors₁ ⊆ factors₂) :
    IsEasyRing factors₁ Λ :=
  ⟨h.isRatherGoodRing.mono hsub, fun t ht ↦ h.isUnit_weylGroupOrder t (hsub ht)⟩

/-- A `ℤ[1/p]`-algebra `Λ` is rather good for `factors` whenever every bad prime of every factor
in `factors` divides `p`. -/
theorem isRatherGoodRing_of_algebra_localization_away (p : ℕ) {factors : Finset DynkinType}
    {Λ : Type*} [CommSemiring Λ] [Algebra (Localization.Away (p : ℤ)) Λ]
    (hdvd : ∀ t ∈ factors, ∀ q : ℕ, t.IsBadPrime q → q ∣ p) :
    IsRatherGoodRing factors Λ := by
  intro t ht q hq
  obtain ⟨m, hm⟩ := hdvd t ht q hq
  have hzdvd : (q : ℤ) ∣ (p : ℤ) := ⟨(m : ℤ), by rw [hm, Nat.cast_mul]⟩
  have hq_unit : IsUnit (algebraMap ℤ (Localization.Away (p : ℤ)) ((q : ℕ) : ℤ)) :=
    IsLocalization.Away.isUnit_of_dvd (p : ℤ) hzdvd
  rw [map_natCast] at hq_unit
  have hunit := hq_unit.map (algebraMap (Localization.Away (p : ℤ)) Λ)
  rw [map_natCast] at hunit
  exact hunit

/-- Verified table theorem: `ℤ` is a rather good ring for any finite collection of type-`A`
Dynkin factors (all component-group orders equal `1` and torsion/bad primes are `∅`). -/
theorem isRatherGood_int_typeA (factors : Finset DynkinType)
    (hA : ∀ t ∈ factors, t.IsTypeA) :
    IsRatherGoodRing factors ℤ := by
  intro t ht q hq
  obtain ⟨n, rfl⟩ := (isTypeA_iff_exists t).mp (hA t ht)
  exact False.elim (not_isBadPrime_A n q hq)

/-- Verified table theorem: `ℤ[1/2]` (`Localization.Away (2 : ℤ)`) is a rather good ring for any
finite collection of classical Dynkin factors (`A_n`, `B_n`, `C_n`, `D_n`). -/
theorem isRatherGood_localization_two_classical (factors : Finset DynkinType)
    (hCl : ∀ t ∈ factors, t.IsClassical) :
    IsRatherGoodRing factors (Localization.Away (2 : ℤ)) := by
  refine isRatherGoodRing_of_algebra_localization_away 2 fun t ht q hq ↦ ?_
  have hcl := hCl t ht
  cases t with
  | A n => exact False.elim (not_isBadPrime_A n q hq)
  | B n => rw [isBadPrime_B] at hq; rw [hq]
  | C n => rw [isBadPrime_C] at hq; rw [hq]
  | D n => rw [isBadPrime_D] at hq; rw [hq]
  | E6 => exact False.elim (not_isClassical_E6 hcl)
  | E7 => exact False.elim (not_isClassical_E7 hcl)
  | E8 => exact False.elim (not_isClassical_E8 hcl)
  | F4 => exact False.elim (not_isClassical_F4 hcl)
  | G2 => exact False.elim (not_isClassical_G2 hcl)

/-- Verified table theorem: `ℤ[1/30]` (`Localization.Away (30 : ℤ)`) is a rather good ring for
every finite set of Cartan--Killing Dynkin factors (`A_n` through `G_2`), inverting `{2, 3, 5}`. -/
theorem isRatherGood_localization_thirty_general (factors : Finset DynkinType) :
    IsRatherGoodRing factors (Localization.Away (30 : ℤ)) := by
  refine isRatherGoodRing_of_algebra_localization_away 30 fun t _ q hq ↦ ?_
  cases t with
  | A n => exact False.elim (not_isBadPrime_A n q hq)
  | B n => rw [isBadPrime_B] at hq; rw [hq]; decide
  | C n => rw [isBadPrime_C] at hq; rw [hq]; decide
  | D n => rw [isBadPrime_D] at hq; rw [hq]; decide
  | E6 => rw [isBadPrime_E6] at hq; rcases hq with rfl | rfl <;> decide
  | E7 => rw [isBadPrime_E7] at hq; rcases hq with rfl | rfl <;> decide
  | F4 => rw [isBadPrime_F4] at hq; rcases hq with rfl | rfl <;> decide
  | G2 => rw [isBadPrime_G2] at hq; rcases hq with rfl | rfl <;> decide
  | E8 => rw [isBadPrime_E8] at hq; rcases hq with rfl | rfl | rfl <;> decide

/-- Negative witness: `ℤ` is not rather good for `B 2` because `2` is not invertible in `ℤ`. -/
theorem not_isRatherGoodRing_int_B2 : ¬ IsRatherGoodRing {.B 2} ℤ := by
  intro h
  have h2 : IsUnit ((2 : ℕ) : ℤ) :=
    h.isUnit_of_isBadPrime (.B 2) (Finset.mem_singleton_self _) 2 ((isBadPrime_B 2 2).mpr rfl)
  rw [Nat.cast_ofNat, Int.isUnit_iff] at h2
  omega

/-- Negative witness: `ℤ[1/2]` is not rather good for `E6` because `3` is not a unit in
`Localization.Away (2 : ℤ)`. -/
theorem not_isRatherGoodRing_localization_two_E6 :
    ¬ IsRatherGoodRing {.E6} (Localization.Away (2 : ℤ)) := by
  intro h
  have h3 : IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) (3 : ℤ)) := by
    simpa using h.isUnit_of_isBadPrime .E6 (Finset.mem_singleton_self _) 3 (by simp)
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (2 : ℤ)).mp h3
  have hnat : 3 ∣ 2 ^ k := by
    simpa using Int.natCast_dvd.mp hk
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hnat
  omega

/-- Negative witness: `ℤ` is not an easy ring for `A 2` because `|W(A₂)| = 6` is not a unit in
`ℤ`. -/
theorem not_isEasyRing_int_A2 : ¬ IsEasyRing {.A 2} ℤ := by
  intro h
  have h6 : IsUnit ((A 2).weylGroupOrder : ℤ) :=
    h.isUnit_weylGroupOrder (.A 2) (Finset.mem_singleton_self _)
  have hval : ((A 2).weylGroupOrder : ℤ) = 6 := by decide
  rw [hval, Int.isUnit_iff] at h6
  omega

example : IsEasyRing {.A 2} (Localization.Away (6 : ℤ)) := by
  refine ⟨fun t ht q hq ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Finset.mem_singleton] at ht
    subst ht
    exact False.elim (not_isBadPrime_A 2 q hq)
  · rw [Finset.mem_singleton] at ht
    subst ht
    have h6 : (A 2).weylGroupOrder = 6 := by decide
    rw [h6]
    simpa using IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (6 : ℤ)) (6 : ℤ)

end CoefficientRings

end PaperLib.DynkinType
