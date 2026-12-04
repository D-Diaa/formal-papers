/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pseudoprime.MillerRabin

import PaperLib.NumberTheory.Korselt
import PaperLib.NumberTheory.Pseudoprime.Euler
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Korselt's Criterion, Solovay--Strassen Index Bound, and the Monier--Rabin Quarter Bound

This module develops the classical algebraic theory of pseudoprimes and probabilistic primality
tests:

1. **Korselt's Criterion and Carmichael Numbers**: characterizes Carmichael numbers via the
   universal congruence $a^n \equiv a \pmod{n}$ for all integers $a$ and Korselt's squarefreeness
   and divisibility criterion $p - 1 \mid n - 1$, deduces parity and the three-prime lower bound,
   and records that $561 = 3 \cdot 11 \cdot 17$ is the least Carmichael number.
2. **Solovay--Strassen Euler--Jacobi Subgroup**: packages the Euler--Jacobi liar subgroup of
   $(\mathbb{Z}/n\mathbb{Z})^\times$ for odd $n$, proves that its index is at least $2$ (so at
   most $\varphi(n)/2$ units are Euler--Jacobi liars) for odd composite $n > 1$, and establishes
   membership of $-1$ and equality with $\top$ at odd primes.
3. **Exact Monier--Rabin Formula and the $1/4$ Strong-Liar Bound**: defines the strong-liar finset
   in $(\mathbb{Z}/n\mathbb{Z})^\times$ with algebraic and Euler--Jacobi inclusion API, proves
   Monier's exact Chinese Remainder Theorem counting formula via prime-power cyclic groups, and
   deduces the Monier--Rabin $1/4$ bound ($4 |L(n)| \le \varphi(n) \le n - 1$ for odd composite
   $n > 9$, and $4 |L(n)| \le n - 1$ for all odd composite $n > 1$) alongside sharpness at $n = 9$
   and evaluations at $n = 9, 15, 25, 561$.

## Main definitions

* `PaperLib.NumberTheory.Pseudoprime.eulerJacobiSubgroup`: the Euler--Jacobi liar subgroup of
  `(ZMod n)ˣ` for an odd modulus `n`.
* `PaperLib.NumberTheory.Pseudoprime.strongLiarSet`: the finite set of Miller--Rabin strong liars
  in `(ZMod n)ˣ`.

## Main results

* `PaperLib.NumberTheory.Pseudoprime.isCarmichael_iff_forall_zmod_pow`,
  `PaperLib.NumberTheory.Pseudoprime.korseltCriterion_carmichaelNumber_iff`,
  `PaperLib.NumberTheory.Pseudoprime.isCarmichael_odd_and_three_primeFactors`,
  `PaperLib.NumberTheory.Pseudoprime.isLeast_carmichael_561`,
  `PaperLib.NumberTheory.Pseudoprime.carmichael_561_factorization`: Korselt's criterion and
  minimality of `561`.
* `PaperLib.NumberTheory.Pseudoprime.mem_eulerJacobiSubgroup_iff`,
  `PaperLib.NumberTheory.Pseudoprime.neg_one_mem_eulerJacobiSubgroup`,
  `PaperLib.NumberTheory.Pseudoprime.eulerJacobiSubgroup_eq_top_of_prime`,
  `PaperLib.NumberTheory.Pseudoprime.two_le_index_eulerJacobiSubgroup`,
  `PaperLib.NumberTheory.Pseudoprime.two_mul_card_eulerJacobiSubgroup_le_totient`:
  Solovay--Strassen subgroup characterization and index bound.
* `PaperLib.NumberTheory.Pseudoprime.mem_strongLiarSet_iff`,
  `PaperLib.NumberTheory.Pseudoprime.inv_mem_strongLiarSet_iff`,
  `PaperLib.NumberTheory.Pseudoprime.pow_sub_one_eq_one_of_mem_strongLiarSet`,
  `PaperLib.NumberTheory.Pseudoprime.mem_eulerJacobiSubgroup_of_mem_strongLiarSet`,
  `PaperLib.NumberTheory.Pseudoprime.mem_strongLiarSet_iff_isStrongProbablePrime`,
  `PaperLib.NumberTheory.Pseudoprime.strongLiarSet_eq_univ_of_prime`: algebraic, containment, and
  probable-primality API for `PaperLib.NumberTheory.Pseudoprime.strongLiarSet`.
* `PaperLib.NumberTheory.Pseudoprime.monier_twoAdicMin_eq_inf'`,
  `PaperLib.NumberTheory.Pseudoprime.monier_exact_card_strongLiarSet`: Monier's exact strong-liar
  counting formula.
* `PaperLib.NumberTheory.Pseudoprime.monierRabin_strongWitness_threeQuarters`,
  `PaperLib.NumberTheory.Pseudoprime.monierRabin_four_mul_card_le_sub_one`,
  `PaperLib.NumberTheory.Pseudoprime.card_strongLiarSet_nine`,
  `PaperLib.NumberTheory.Pseudoprime.card_strongLiarSet_fifteen`,
  `PaperLib.NumberTheory.Pseudoprime.card_strongLiarSet_twentyFive`,
  `PaperLib.NumberTheory.Pseudoprime.card_strongLiarSet_561`: the Monier--Rabin `1/4` bound,
  sharpness at `n = 9`, and concrete evaluations.

## References

* A. Korselt, *Problème chinois* (1899), L'Intermédiaire des Mathématiciens 6, 142--143.
* R. D. Carmichael, *On composite numbers P which satisfy the Fermat congruence a^(P-1) ≡ 1 mod P*
  (1912), Amer. Math. Monthly 19(2), 22--27.
* R. Solovay and V. Strassen, *A fast Monte-Carlo test for primality* (1977), SIAM J. Comput.
  6(1), 84--85.
* L. Monier, *Evaluation and comparison of two efficient probabilistic primality testing
  algorithms* (1980), Theoret. Comput. Sci. 12(1), 97--108.
* M. O. Rabin, *Probabilistic algorithm for testing primality* (1980), J. Number Theory 12(1),
  128--138.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Springer-Verlag, Berlin, Chapter 8, Section 8.2,
  doi:10.1007/978-3-662-02945-9.

## Tags

carmichael number, korselt criterion, solovay-strassen, miller-rabin, monier-rabin, pseudoprime
-/

public section

namespace PaperLib.NumberTheory.Pseudoprime

/-! ## Section 1: Korselt's Criterion and Carmichael Numbers -/

/-- A natural number `n` is a Carmichael number if and only if `1 < n`, `n` is composite, and
`a ^ n ≡ a (mod n)` holds for every integer `a`. -/
theorem isCarmichael_iff_forall_zmod_pow {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, (a : ZMod n) ^ n = (a : ZMod n) := by
  rw [Nat.isCarmichael_iff_forall_zmod_pow_eq_self]
  constructor
  · rintro ⟨hn1, hnp, hall⟩
    exact ⟨hn1, hnp, fun a ↦ hall (a : ZMod n)⟩
  · rintro ⟨hn1, hnp, hall⟩
    refine ⟨hn1, hnp, fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    exact hall a

/-- Korselt's criterion: a composite integer `n > 1` satisfies `a ^ n ≡ a (mod n)` for all
integers `a` if and only if `n` is squarefree and `p - 1 ∣ n - 1` for every prime `p ∣ n`. -/
theorem korseltCriterion_carmichaelNumber_iff {n : ℕ} (hn1 : 1 < n) (hnp : ¬ n.Prime) :
    (∀ a : ℤ, (a : ZMod n) ^ n = (a : ZMod n)) ↔
      Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  have h1 : n.IsCarmichael ↔ ∀ a : ℤ, (a : ZMod n) ^ n = (a : ZMod n) := by
    rw [isCarmichael_iff_forall_zmod_pow]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hn1, hnp, h⟩⟩
  have h2 : n.IsCarmichael ↔
      Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
    rw [Nat.isCarmichael_iff_korselt_one_lt]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hn1, hnp, h⟩⟩
  exact h1.symm.trans h2

/-- Every Carmichael number is odd and has at least three distinct prime factors. -/
theorem isCarmichael_odd_and_three_primeFactors {n : ℕ} (h : n.IsCarmichael) :
    Odd n ∧ 3 ≤ n.primeFactors.card :=
  ⟨h.odd, h.three_le_card_primeFactors⟩

/-- The smallest Carmichael number is `561`. -/
theorem isLeast_carmichael_561 : IsLeast {n : ℕ | n.IsCarmichael} 561 :=
  Nat.isLeast_isCarmichael_561

/-- Explicit factorization of the smallest Carmichael number `561 = 3 * 11 * 17`. -/
theorem carmichael_561_factorization :
    (561 : ℕ).IsCarmichael ∧ 561 = 3 * 11 * 17 ∧
      Nat.Prime 3 ∧ Nat.Prime 11 ∧ Nat.Prime 17 :=
  ⟨Nat.isCarmichael_561, by decide, by decide, by decide, by decide⟩

/-! ## Section 2: Solovay--Strassen Euler--Jacobi Subgroup -/

/-- The Euler--Jacobi liar subgroup of `(ZMod n)ˣ` for an odd modulus `n`, consisting of units
`u` satisfying `(u / n) ≡ u ^ ((n - 1) / 2) (mod n)`. -/
def eulerJacobiSubgroup (n : ℕ) (hn : Odd n) : Subgroup (ZMod n)ˣ :=
  PaperLib.Nat.eulerLiarSubgroup n hn

/-- Membership characterization of `PaperLib.NumberTheory.Pseudoprime.eulerJacobiSubgroup`. -/
@[simp]
theorem mem_eulerJacobiSubgroup_iff {n : ℕ} {hn : Odd n} {u : (ZMod n)ˣ} :
    u ∈ eulerJacobiSubgroup n hn ↔
      ((jacobiSym (u.val.val : ℤ) n : ℤ) : ZMod n) = (u : ZMod n) ^ ((n - 1) / 2) :=
  PaperLib.Nat.mem_eulerLiarSubgroup_iff

/-- `-1` always belongs to `PaperLib.NumberTheory.Pseudoprime.eulerJacobiSubgroup` for any odd
modulus `n`. -/
theorem neg_one_mem_eulerJacobiSubgroup (n : ℕ) (hn : Odd n) :
    (-1 : (ZMod n)ˣ) ∈ eulerJacobiSubgroup n hn := by
  rw [mem_eulerJacobiSubgroup_iff]
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn.pos) with rfl | _
  · exact Subsingleton.elim _ _
  · have hval : ((-1 : (ZMod n)ˣ).val.val : ℤ) ≡ (-1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Units.coe_neg_one, Int.cast_neg, Int.cast_one]
    have hj : jacobiSym ((-1 : (ZMod n)ˣ).val.val : ℤ) n = jacobiSym (-1) n := by
      rw [jacobiSym.mod_left ((-1 : (ZMod n)ˣ).val.val : ℤ) n, jacobiSym.mod_left (-1) n]
      exact congrArg (jacobiSym · n) hval
    rw [hj, jacobiSym.at_neg_one hn, ZMod.χ₄_nat_eq_if_mod_four, Units.coe_neg_one]
    have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hn
    simp only [hmod2, one_ne_zero, ↓reduceIte]
    split_ifs with h4
    · have hev : Even ((n - 1) / 2) := by rw [Nat.even_iff]; omega
      simp [hev.neg_one_pow]
    · have hodd : Odd ((n - 1) / 2) := by
        rw [Nat.odd_iff]
        rcases hn with ⟨k, rfl⟩
        omega
      simp [hodd.neg_one_pow]

/-- Every unit modulo an odd prime `p` belongs to
`PaperLib.NumberTheory.Pseudoprime.eulerJacobiSubgroup`. -/
theorem eulerJacobiSubgroup_eq_top_of_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    eulerJacobiSubgroup p hp_odd = ⊤ :=
  PaperLib.Nat.eulerLiarSubgroup_eq_top_of_prime hp hp_odd

private lemma isComposite_of_one_lt_not_prime {n : ℕ} (hn_gt : 1 < n) (hn_not_prime : ¬ n.Prime) :
    PaperLib.Nat.IsComposite n :=
  ⟨hn_gt, hn_not_prime⟩

/-- For every odd composite `n > 1`, the Euler--Jacobi liar subgroup has index at least `2` in
`(ZMod n)ˣ`. -/
theorem two_le_index_eulerJacobiSubgroup {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n)
    (hn_not_prime : ¬ n.Prime) : 2 ≤ (eulerJacobiSubgroup n hn_odd).index := by
  have _ : NeZero n := ⟨by omega⟩
  have hcomp : PaperLib.Nat.IsComposite n := isComposite_of_one_lt_not_prime hn_gt hn_not_prime
  have hne : eulerJacobiSubgroup n hn_odd ≠ ⊤ :=
    PaperLib.Nat.eulerLiarSubgroup_ne_top hn_odd hcomp
  have hpos : (eulerJacobiSubgroup n hn_odd).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  have hne1 : (eulerJacobiSubgroup n hn_odd).index ≠ 1 := by
    intro h1
    exact hne (Subgroup.index_eq_one.mp h1)
  omega

/-- For every odd composite `n > 1`, at most half of the units in `(ZMod n)ˣ` lie in the
Euler--Jacobi liar subgroup. -/
theorem two_mul_card_eulerJacobiSubgroup_le_totient {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n)
    (hn_not_prime : ¬ n.Prime) :
    2 * Nat.card (eulerJacobiSubgroup n hn_odd) ≤ n.totient :=
  PaperLib.Nat.two_mul_card_eulerLiarSubgroup_le_totient hn_odd
    (isComposite_of_one_lt_not_prime hn_gt hn_not_prime)

/-! ## Section 3: Strong-Liar Finset and Monier's Exact CRT Formula -/

/-- The finite set of Miller--Rabin strong liars in `(ZMod n)ˣ`, consisting of units `u` such
that `u ^ d = 1` or `u ^ (d * 2 ^ r) = -1` for some `r < s`, where `n - 1 = 2 ^ s * d` with `d`
odd. -/
def strongLiarSet (n : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter fun u : (ZMod n)ˣ ↦
    (u : ZMod n) ^ ordCompl[2] (n - 1) = 1 ∨
      ∃ r < (n - 1).factorization 2,
        (u : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1

/-- Membership characterization of `PaperLib.NumberTheory.Pseudoprime.strongLiarSet`. -/
theorem mem_strongLiarSet_iff {n : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u ∈ strongLiarSet n ↔
      (u : ZMod n) ^ ordCompl[2] (n - 1) = 1 ∨
        ∃ r < (n - 1).factorization 2,
          (u : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1 := by
  simp only [strongLiarSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Introduction rule for `PaperLib.NumberTheory.Pseudoprime.strongLiarSet` from `u ^ d = 1`. -/
theorem mem_strongLiarSet_of_pow_ordCompl_eq_one {n : ℕ} [NeZero n] {u : (ZMod n)ˣ}
    (h : (u : ZMod n) ^ ordCompl[2] (n - 1) = 1) : u ∈ strongLiarSet n :=
  mem_strongLiarSet_iff.mpr (Or.inl h)

/-- Introduction rule for `PaperLib.NumberTheory.Pseudoprime.strongLiarSet` from
`u ^ (d * 2 ^ r) = -1` with `r < v_2(n - 1)`. -/
theorem mem_strongLiarSet_of_pow_two_pow_eq_neg_one {n : ℕ} [NeZero n] {u : (ZMod n)ˣ} {r : ℕ}
    (hr : r < (n - 1).factorization 2)
    (h : (u : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1) : u ∈ strongLiarSet n :=
  mem_strongLiarSet_iff.mpr (Or.inr ⟨r, hr, h⟩)

/-- `1` is always a strong liar modulo `n`. -/
@[simp]
theorem one_mem_strongLiarSet (n : ℕ) [NeZero n] : (1 : (ZMod n)ˣ) ∈ strongLiarSet n :=
  mem_strongLiarSet_of_pow_ordCompl_eq_one (by simp)

/-- For every odd `n > 1`, `-1` is a strong liar modulo `n`. -/
theorem neg_one_mem_strongLiarSet {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn_gt : 1 < n) :
    (-1 : (ZMod n)ˣ) ∈ strongLiarSet n := by
  have hs : 0 < (n - 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega)
      (by rcases hn_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩)
  have hd : Odd (ordCompl[2] (n - 1)) :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two (by omega)))
  refine mem_strongLiarSet_of_pow_two_pow_eq_neg_one hs ?_
  simp only [pow_zero, mul_one, Units.coe_neg_one]
  exact hd.neg_one_pow

/-- Every unit `u ∈ strongLiarSet n` satisfies `u ^ (n - 1) = 1`. -/
theorem pow_sub_one_eq_one_of_mem_strongLiarSet {n : ℕ} [NeZero n] {u : (ZMod n)ˣ}
    (hu : u ∈ strongLiarSet n) : u ^ (n - 1) = 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))) with
    rfl | _hn_gt
  · exact Subsingleton.elim _ _
  · set d := ordCompl[2] (n - 1)
    set s := (n - 1).factorization 2
    have hsplit : d * 2 ^ s = n - 1 := by
      rw [mul_comm]
      exact Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← hsplit]
    rcases mem_strongLiarSet_iff.mp hu with h1 | ⟨r, hr, hneg⟩
    · rw [pow_mul, h1, one_pow]
    · have hexp : s = r + 1 + (s - (r + 1)) := by omega
      rw [hexp, pow_add, ← mul_assoc, pow_succ, ← mul_assoc, pow_mul, pow_mul, hneg, neg_one_sq,
        one_pow]

private lemma units_pow_eq_one_iff {n : ℕ} {u : (ZMod n)ˣ} {k : ℕ} :
    (u : ZMod n) ^ k = 1 ↔ u ^ k = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj]

private lemma units_pow_eq_neg_one_iff {n : ℕ} {u : (ZMod n)ˣ} {k : ℕ} :
    (u : ZMod n) ^ k = -1 ↔ u ^ k = -1 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.coe_neg_one, Units.val_inj]

/-- Strong-liar membership is closed under inversion: `u⁻¹ ∈ strongLiarSet n ↔ u ∈ strongLiarSet n`.
-/
@[simp]
theorem inv_mem_strongLiarSet_iff {n : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u⁻¹ ∈ strongLiarSet n ↔ u ∈ strongLiarSet n := by
  suffices h : ∀ v : (ZMod n)ˣ, v ∈ strongLiarSet n → v⁻¹ ∈ strongLiarSet n from
    ⟨fun hi ↦ inv_inv u ▸ h u⁻¹ hi, h u⟩
  intro v hv
  simp only [mem_strongLiarSet_iff, units_pow_eq_one_iff, units_pow_eq_neg_one_iff] at hv ⊢
  rcases hv with h1 | ⟨r, hr, hneg⟩
  · left
    rw [inv_pow, h1, inv_one]
  · right
    refine ⟨r, hr, ?_⟩
    rw [inv_pow, hneg]
    simp

/-- Modulo `1`, every unit belongs to `strongLiarSet 1`. -/
@[simp]
theorem strongLiarSet_one : strongLiarSet 1 = Finset.univ := by
  ext u
  simp only [Finset.mem_univ, iff_true]
  exact Subsingleton.elim (1 : (ZMod 1)ˣ) u ▸ one_mem_strongLiarSet 1

/-- Every modulus `n ≠ 0` has at least one strong liar (`1`). -/
theorem card_strongLiarSet_pos (n : ℕ) [NeZero n] : 0 < (strongLiarSet n).card :=
  Finset.card_pos.mpr ⟨1, one_mem_strongLiarSet n⟩

/-- The number of strong liars modulo `n` is at most `n.totient`. -/
theorem card_strongLiarSet_le_totient (n : ℕ) [NeZero n] : (strongLiarSet n).card ≤ n.totient := by
  calc (strongLiarSet n).card
      ≤ (Finset.univ : Finset (ZMod n)ˣ).card := Finset.card_le_univ _
    _ = n.totient := ZMod.card_units_eq_totient n

/-- For `n > 1`, a unit `u : (ZMod n)ˣ` belongs to `strongLiarSet n` if and only if `n` is a
strong probable prime to base `u.val.val`. -/
theorem mem_strongLiarSet_iff_isStrongProbablePrime {n : ℕ} [NeZero n] (hn : 1 < n)
    (u : (ZMod n)ˣ) : u ∈ strongLiarSet n ↔ Nat.IsStrongProbablePrime n u.val.val := by
  rw [mem_strongLiarSet_iff, Nat.isStrongProbablePrime_iff]
  have hcast : ((u.val.val : ℕ) : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val u.val
  rw [hcast]
  exact ⟨fun h ↦ ⟨hn, h⟩, fun h ↦ h.2⟩

/-- For every odd `n > 1`, every Miller--Rabin strong liar belongs to the Solovay--Strassen
Euler--Jacobi liar subgroup `PaperLib.NumberTheory.Pseudoprime.eulerJacobiSubgroup`. -/
theorem mem_eulerJacobiSubgroup_of_mem_strongLiarSet {n : ℕ} [NeZero n] {hn_odd : Odd n}
    (hn_gt : 1 < n) {u : (ZMod n)ˣ} (hu : u ∈ strongLiarSet n) :
    u ∈ eulerJacobiSubgroup n hn_odd := by
  by_cases hp : n.Prime
  · rw [eulerJacobiSubgroup_eq_top_of_prime hp hn_odd]
    exact Subgroup.mem_top u
  · have hcomp : PaperLib.Nat.IsComposite n := isComposite_of_one_lt_not_prime hn_gt hp
    have hcop : u.val.val.Coprime n := ZMod.val_coe_unit_coprime u
    have hstrong : PaperLib.Nat.StrongPsp n u.val.val := by
      have hs : (n - 1).factorization 2 = padicValNat 2 (n - 1) := by
        rw [Nat.factorization_def _ Nat.prime_two, Nat.padicValNat_def]
      have hd : ordCompl[2] (n - 1) = (n - 1) / 2 ^ padicValNat 2 (n - 1) := by
        simpa using congrArg ((n - 1) / 2 ^ ·) hs
      rw [mem_strongLiarSet_iff, ← ZMod.natCast_zmod_val u.val] at hu
      refine ⟨hn_odd, hcomp, hcop, ?_⟩
      rcases hu with h1 | ⟨r, hr, hneg⟩
      · left
        rwa [← hd]
      · right
        refine ⟨r, hs ▸ hr, ?_⟩
        rwa [mul_comm, ← hd]
    have hueq : ZMod.unitOfCoprime u.val.val hcop = u :=
      Units.ext (ZMod.natCast_zmod_val u.val)
    rw [← hueq]
    exact (PaperLib.Nat.eulerPsp_iff_unitOfCoprime_mem hn_odd hcomp hcop).mp hstrong.eulerPsp

/-- Every unit modulo a prime `p` is a strong liar. -/
theorem strongLiarSet_eq_univ_of_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    strongLiarSet p = Finset.univ := by
  ext u
  simp only [Finset.mem_univ, iff_true]
  rw [mem_strongLiarSet_iff_isStrongProbablePrime hp.one_lt]
  have hcop : Nat.Coprime u.val.val p := by
    have hinv : IsUnit (u.val.val : ZMod p) := by
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit
    exact (ZMod.isUnit_iff_coprime u.val.val p).mp hinv
  exact hp.isStrongProbablePrime_of_coprime hcop

/-! ### Private Helpers for Monier's Exact Formula -/

private lemma odd_ordCompl_two {m : ℕ} (hm : m ≠ 0) : Odd (ordCompl[2] m) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hm))

private lemma neg_one_ne_one_zmod_units {n : ℕ} (hn : 2 < n) :
    (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod n) = 1 := congrArg Units.val h
  rw [ZMod.neg_one_eq_one_iff] at hval
  omega

private lemma card_strongLiarSet_eq_add_sum {n : ℕ} [NeZero n] (hn_gt : 2 < n) :
    (strongLiarSet n).card =
      (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ ordCompl[2] (n - 1) = 1).card +
        ∑ r ∈ Finset.range ((n - 1).factorization 2),
          (Finset.univ.filter fun u : (ZMod n)ˣ ↦
            u ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1).card := by
  set d := ordCompl[2] (n - 1)
  set s := (n - 1).factorization 2
  set A₀ : Finset (ZMod n)ˣ := Finset.univ.filter fun u ↦ u ^ d = 1
  set B : ℕ → Finset (ZMod n)ˣ := fun r ↦
    Finset.univ.filter fun u ↦ u ^ (d * 2 ^ r) = -1
  have hneg1 : (-1 : (ZMod n)ˣ) ≠ 1 := neg_one_ne_one_zmod_units hn_gt
  have heq : strongLiarSet n = A₀ ∪ (Finset.range s).biUnion B := by
    ext u
    simp only [mem_strongLiarSet_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, Finset.mem_univ, true_and, A₀, B, units_pow_eq_one_iff,
      units_pow_eq_neg_one_iff, d, s]
  have hdisjA : Disjoint A₀ ((Finset.range s).biUnion B) := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₀] at huA
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, B] at huB
    rcases huB with ⟨r, _, hpow⟩
    rw [pow_mul, huA, one_pow] at hpow
    exact hneg1 hpow.symm
  have hpair : Set.PairwiseDisjoint (Finset.range s : Set ℕ) B := by
    intro r₁ _ r₂ _ hne
    change Disjoint (B r₁) (B r₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hu1 hu2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hexp : d * 2 ^ (r₁ + t + 1) = (d * 2 ^ r₁) * 2 * 2 ^ t := by ring
      rw [hexp, pow_mul, pow_mul, hu1] at hu2
      have hsq : (-1 : (ZMod n)ˣ) ^ 2 = 1 := by simp
      rw [hsq, one_pow] at hu2
      exact hneg1 hu2.symm
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hexp : d * 2 ^ (r₂ + t + 1) = (d * 2 ^ r₂) * 2 * 2 ^ t := by ring
      rw [hexp, pow_mul, pow_mul, hu2] at hu1
      have hsq : (-1 : (ZMod n)ˣ) ^ 2 = 1 := by simp
      rw [hsq, one_pow] at hu1
      exact hneg1 hu1.symm
  rw [heq, Finset.card_union_of_disjoint hdisjA, Finset.card_biUnion hpair]

private def unitsSign (n : ℕ) (c : ℤˣ) : (ZMod n)ˣ :=
  Units.map (Int.castRingHom (ZMod n)).toMonoidHom c

private lemma unitsSign_one (n : ℕ) : unitsSign n 1 = 1 :=
  map_one _

private lemma unitsSign_neg_one (n : ℕ) : unitsSign n (-1) = -1 := by
  ext
  simp [unitsSign]

private lemma card_filter_pow_eq_unitsSign_mul_coprime {a b k : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) (c : ℤˣ) :
    (Finset.univ.filter fun u : (ZMod (a * b))ˣ ↦ u ^ k = unitsSign (a * b) c).card =
      (Finset.univ.filter fun u : (ZMod a)ˣ ↦ u ^ k = unitsSign a c).card *
        (Finset.univ.filter fun u : (ZMod b)ˣ ↦ u ^ k = unitsSign b c).card := by
  let e : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits
  have hsign : e (unitsSign (a * b) c) = (unitsSign a c, unitsSign b c) := by
    rcases Int.units_eq_one_or c with rfl | rfl
    · simp only [unitsSign_one, map_one]
      rfl
    · simp only [unitsSign_neg_one]
      apply Prod.ext
      · ext
        change ((ZMod.chineseRemainder hab) (-1 : ZMod (a * b))).1 = (-1 : ZMod a)
        simp
      · ext
        change ((ZMod.chineseRemainder hab) (-1 : ZMod (a * b))).2 = (-1 : ZMod b)
        simp
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpow : (e u) ^ k = (unitsSign a c, unitsSign b c) := by
      rw [← map_pow, hu, hsign]
    exact ⟨congrArg Prod.fst hpow, congrArg Prod.snd hpow⟩
  · intro u₁ _ u₂ _ h
    exact e.injective h
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, e.apply_symm_apply, hsign]
    exact Prod.ext hp.1 hp.2

private lemma card_filter_pow_eq_unitsSign_prod {S : Finset ℕ} {f : ℕ → ℕ} (k : ℕ) (c : ℤˣ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∀ {m : ℕ} [NeZero m], m = ∏ p ∈ S, p ^ f p →
      (Finset.univ.filter fun u : (ZMod m)ˣ ↦ u ^ k = unitsSign m c).card =
        ∏ p ∈ S,
          if h0 : p ^ f p = 0 then 0
          else
            let _ : NeZero (p ^ f p) := ⟨h0⟩
            (Finset.univ.filter fun u : (ZMod (p ^ f p))ˣ ↦
              u ^ k = unitsSign (p ^ f p) c).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m _ hm
    simp only [Finset.prod_empty] at hm ⊢
    subst hm
    have hfilt :
        (Finset.univ.filter fun u : (ZMod 1)ˣ ↦ u ^ k = unitsSign 1 c) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Subsingleton.elim _ _
    rw [hfilt, Finset.card_univ]
    simp
  | insert p s hps ih =>
    intro m _ hm
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hp0 : p ^ f p ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hs0 : (∏ q ∈ s, q ^ f q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hs q hq).ne_zero
    have _ : NeZero (p ^ f p) := ⟨hp0⟩
    have _ : NeZero (∏ q ∈ s, q ^ f q) := ⟨hs0⟩
    have hcop : (p ^ f p).Coprime (∏ q ∈ s, q ^ f q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow _ _
    rw [Finset.prod_insert hps] at hm ⊢
    subst hm
    rw [card_filter_pow_eq_unitsSign_mul_coprime hcop c, ih hs rfl]
    split_ifs with h0
    · exact absurd h0 hp0
    · rfl

private lemma card_filter_dvd_mul_range {M k : ℕ} (hM : 0 < M) :
    ((Finset.range M).filter fun i ↦ M ∣ k * i).card = Nat.gcd k M := by
  set c := Nat.gcd k M
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right k hM
  set M' := M / c
  set k' := k / c
  have hMc : M = c * M' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k M)).symm
  have hkc : k = c * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)).symm
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.gcd_le_right k hM) hc_pos
  have hcop : k'.Coprime M' := Nat.coprime_div_gcd_div_gcd hc_pos
  have hbij : (Finset.range M).filter (fun i ↦ M ∣ k * i) =
      (Finset.range c).image (fun j ↦ j * M') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hiM, hdvd⟩
      have hdvd' : M' ∣ k' * i := by
        have h1 : c * M' ∣ c * (k' * i) := by
          rw [← hMc, ← mul_assoc, ← hkc]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hc_pos).mp h1
      have hM'i : M' ∣ i := hcop.symm.dvd_of_dvd_mul_left hdvd'
      obtain ⟨j, rfl⟩ := hM'i
      refine ⟨j, ?_, mul_comm j M'⟩
      rw [hMc] at hiM
      have h1 : M' * j < M' * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left h1
    · rintro ⟨j, hjc, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hMc]
        exact Nat.mul_lt_mul_of_pos_right hjc hM'_pos
      · rw [hMc, hkc]
        exact ⟨k' * j, by ring⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact Nat.eq_of_mul_eq_mul_right hM'_pos h

private lemma card_filter_pow_eq_one_cyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (k : ℕ) :
    (Finset.univ.filter fun x : G ↦ x ^ k = 1).card = Nat.gcd k (Fintype.card G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card] at hg
  set M := Fintype.card G
  have hM_pos : 0 < M := Fintype.card_pos_iff.mpr ⟨1⟩
  have hpow_inj : ∀ i j, i < M → j < M → g ^ i = g ^ j → i = j := by
    intro i j hi hj hij
    have hmod : i ≡ j [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hij
    rw [hg] at hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact hmod
  have hsurj : ∀ x : G, ∃ i < M, g ^ i = x := by
    have hcard_img : ((Finset.range M).image fun i ↦ g ^ i).card = M := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        exact hpow_inj i j hi hj hij
    have himg_eq : ((Finset.range M).image fun i ↦ g ^ i) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard_img
    intro x
    have hx : x ∈ (Finset.range M).image (fun i ↦ g ^ i) := himg_eq.symm ▸ Finset.mem_univ x
    simpa [Finset.mem_image, Finset.mem_range] using hx
  rw [← card_filter_dvd_mul_range (k := k) hM_pos]
  symm
  refine Finset.card_bij (fun i _ ↦ g ^ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← pow_mul, mul_comm i k]
    exact orderOf_dvd_iff_pow_eq_one.mp (hg.symm ▸ hi.2)
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    exact hpow_inj i j hi.1 hj.1 hij
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hiM, rfl⟩ := hsurj x
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hiM, ?_⟩
    rw [← hg]
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [mul_comm, pow_mul]
    exact hx

private lemma card_filter_pow_eq_invol_cyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [IsCyclic G] {e₂ : G} (he₂_ne : e₂ ≠ 1) (he₂_sq : e₂ ^ 2 = 1) (k : ℕ) :
    (Finset.univ.filter fun x : G ↦ x ^ k = e₂).card =
      Nat.gcd (2 * k) (Fintype.card G) - Nat.gcd k (Fintype.card G) := by
  have hsq_iff : ∀ y : G, y ^ 2 = 1 ↔ y = 1 ∨ y = e₂ := by
    set S₂ := Finset.univ.filter fun y : G ↦ y ^ 2 = 1
    have hcard : S₂.card = Nat.gcd 2 (Fintype.card G) :=
      card_filter_pow_eq_one_cyclic 2
    have hsub : ({1, e₂} : Finset G) ⊆ S₂ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂]
      rcases hy with rfl | rfl
      · simp
      · exact he₂_sq
    have hpair_card : ({1, e₂} : Finset G).card = 2 :=
      Finset.card_pair he₂_ne.symm
    have hle2 : S₂.card ≤ 2 := by
      rw [hcard]
      exact Nat.gcd_le_left _ (by decide)
    have heq : ({1, e₂} : Finset G) = S₂ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro y
    have hmem : y ∈ S₂ ↔ y ∈ ({1, e₂} : Finset G) := by rw [heq]
    simpa [S₂] using hmem
  set S_k := Finset.univ.filter fun x : G ↦ x ^ k = 1
  set S_e := Finset.univ.filter fun x : G ↦ x ^ k = e₂
  set S_2k := Finset.univ.filter fun x : G ↦ x ^ (2 * k) = 1
  have hunion : S_2k = S_k ∪ S_e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_2k, S_k, S_e]
    rw [mul_comm 2 k, pow_mul, hsq_iff]
  have hdisj : Disjoint S_k S_e := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_k, S_e] at hx1 hx2
    exact he₂_ne (hx2.symm.trans hx1)
  have hadd : S_2k.card = S_k.card + S_e.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : S_k.card = Nat.gcd k (Fintype.card G) := card_filter_pow_eq_one_cyclic k
  have h2 : S_2k.card = Nat.gcd (2 * k) (Fintype.card G) := card_filter_pow_eq_one_cyclic (2 * k)
  omega

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma gcd_mul_eq_mul_gcd {a b c d : ℕ}
    (hab : a.Coprime b) (had : a.Coprime d) (hbc : b.Coprime c) :
    Nat.gcd (a * b) (c * d) = Nat.gcd a c * Nat.gcd b d := by
  rw [Nat.gcd_comm, hab.gcd_mul (c * d), Nat.gcd_comm (c * d) a, Nat.gcd_comm (c * d) b,
    had.symm.gcd_mul_right_cancel_right, hbc.symm.gcd_mul_left_cancel_right]

private lemma gcd_odd_mul_two_pow {d r m : ℕ} (hd : Odd d) (hm : m ≠ 0) :
    Nat.gcd (d * 2 ^ r) m = 2 ^ min r (m.factorization 2) * Nat.gcd d m := by
  set v := m.factorization 2
  set a := ordCompl[2] m
  have hm_eq : m = 2 ^ v * a := by
    simpa [v, a, mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
  have hcop_2a : Nat.Coprime 2 a :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hm)
  have hcop_2d : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hd with ⟨k, rfl⟩; omega)
  have hcop_r_d : (2 ^ r).Coprime d := hcop_2d.pow_left r
  have hcop_r_a : (2 ^ r).Coprime a := hcop_2a.pow_left r
  have hcop_d_v : d.Coprime (2 ^ v) := (hcop_2d.pow_left v).symm
  have hgcd_dm : Nat.gcd d m = Nat.gcd d a := by
    rw [hm_eq, hcop_d_v.symm.gcd_mul_left_cancel_right]
  rw [hgcd_dm, hm_eq, mul_comm d (2 ^ r),
    gcd_mul_eq_mul_gcd hcop_r_d hcop_r_a hcop_d_v]
  have hpow : Nat.gcd (2 ^ r) (2 ^ v) = 2 ^ min r v := by
    rcases le_total r v with hrv | hvr
    · rw [min_eq_left hrv, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 hrv)]
    · rw [min_eq_right hvr, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 hvr)]
  rw [hpow]

private lemma card_filter_pow_eq_one_prime_pow {p e d : ℕ} [NeZero (p ^ e)]
    (hp : p.Prime) (hp_odd : Odd p) (he : 1 ≤ e) (hcop : p.Coprime d) :
    (Finset.univ.filter fun u : (ZMod (p ^ e))ˣ ↦ u ^ d = 1).card = Nat.gcd d (p - 1) := by
  have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
  have _ : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  rw [card_filter_pow_eq_one_cyclic d, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega)]
  have hcop_pow : (p ^ (e - 1)).Coprime d := hcop.pow_left (e - 1)
  exact hcop_pow.gcd_mul_left_cancel_right (p - 1)

private lemma card_filter_pow_eq_neg_one_prime_pow {p e d r : ℕ} [NeZero (p ^ e)]
    (hp : p.Prime) (hp_odd : Odd p) (he : 1 ≤ e) (hd_odd : Odd d) (hcop : p.Coprime d) :
    (Finset.univ.filter fun u : (ZMod (p ^ e))ˣ ↦ u ^ (d * 2 ^ r) = -1).card =
      if r < (p - 1).factorization 2 then 2 ^ r * Nat.gcd d (p - 1) else 0 := by
  have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hp3 : 2 < p := by have := hp.two_le; omega
  have hpe2 : 2 < p ^ e := lt_of_lt_of_le hp3 (Nat.le_self_pow (by omega) p)
  have _ : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  have hneg_ne : (-1 : (ZMod (p ^ e))ˣ) ≠ 1 := neg_one_ne_one_zmod_units hpe2
  have hneg_sq : (-1 : (ZMod (p ^ e))ˣ) ^ 2 = 1 := by simp
  rw [card_filter_pow_eq_invol_cyclic hneg_ne hneg_sq (d * 2 ^ r),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hcop_2p : p.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hp_odd with ⟨k, rfl⟩; omega)).symm
  have hcop_t : ∀ t : ℕ, (p ^ (e - 1)).Coprime (d * 2 ^ t) := fun t ↦
    (hcop.mul_right (hcop_2p.pow_right t)).pow_left (e - 1)
  have h1 : 2 * (d * 2 ^ r) = d * 2 ^ (r + 1) := by ring
  rw [h1, (hcop_t (r + 1)).gcd_mul_left_cancel_right, (hcop_t r).gcd_mul_left_cancel_right]
  have hp1_ne : p - 1 ≠ 0 := by omega
  rw [gcd_odd_mul_two_pow hd_odd hp1_ne, gcd_odd_mul_two_pow hd_odd hp1_ne]
  set v := (p - 1).factorization 2
  split_ifs with hrv
  · have hmin1 : min (r + 1) v = r + 1 := min_eq_left hrv
    have hmin2 : min r v = r := min_eq_left (le_of_lt hrv)
    rw [hmin1, hmin2, pow_succ]
    have hsub : 2 ^ r * 2 * Nat.gcd d (p - 1) - 2 ^ r * Nat.gcd d (p - 1) =
        2 ^ r * Nat.gcd d (p - 1) := by
      have : 2 ^ r * 2 * Nat.gcd d (p - 1) =
          2 ^ r * Nat.gcd d (p - 1) + 2 ^ r * Nat.gcd d (p - 1) := by ring
      omega
    exact hsub
  · have hvr : v ≤ r := not_lt.mp hrv
    have hmin1 : min (r + 1) v = v := min_eq_right (by omega)
    have hmin2 : min r v = v := min_eq_right hvr
    rw [hmin1, hmin2, Nat.sub_self]

/-- For every `n > 1`, the minimum of `v_2(p - 1)` over all primes `p ∣ n` is at most
`v_2(n - 1)`, so `min (v_2(n - 1)) (min_{p ∣ n} v_2(p - 1)) = min_{p ∣ n} v_2(p - 1)`. -/
theorem monier_twoAdicMin_eq_inf' {n : ℕ} (hn_gt : 1 < n) :
    min ((n - 1).factorization 2)
      (n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn_gt)
        (fun p ↦ (p - 1).factorization 2)) =
      n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn_gt)
        (fun p ↦ (p - 1).factorization 2) := by
  apply min_eq_right
  set ν := n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn_gt)
    (fun p ↦ (p - 1).factorization 2)
  have hcast : (n : ZMod (2 ^ ν)) = 1 := by
    rw [← prod_primeFactors_pow_eq_self (by omega : n ≠ 0), Nat.cast_prod]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hν_le : ν ≤ (p - 1).factorization 2 := Finset.inf'_le _ hp
    have hdvd_p : 2 ^ ν ∣ p - 1 :=
      (Nat.pow_dvd_pow 2 hν_le).trans (Nat.ordProj_dvd (p - 1) 2)
    have hmod_p : 1 ≡ p [MOD 2 ^ ν] := (Nat.modEq_iff_dvd' hp_prime.one_lt.le).mpr hdvd_p
    have hp_cast : (p : ZMod (2 ^ ν)) = 1 := by
      simpa using ((ZMod.natCast_eq_natCast_iff 1 p (2 ^ ν)).mpr hmod_p).symm
    rw [Nat.cast_pow, hp_cast, one_pow]
  have hmod : 1 ≡ n [MOD 2 ^ ν] :=
    (ZMod.natCast_eq_natCast_iff 1 n (2 ^ ν)).mp (by simpa using hcast.symm)
  have hdvd_n : 2 ^ ν ∣ n - 1 := (Nat.modEq_iff_dvd' (le_of_lt hn_gt)).mp hmod
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd_n

/-- Monier's exact counting formula for the number of Miller--Rabin strong liars in `(ZMod n)ˣ`:
for every odd `n > 1`, writing `s = v_2(n - 1)`, `d = ordCompl[2] (n - 1)`, `ω = |n.primeFactors|`,
and `μ = min s (min_{p ∣ n} v_2(p - 1))`, one has
`|strongLiarSet n| = (1 + ∑_{r < μ} 2 ^ (ω * r)) * ∏_{p ∣ n} gcd(d, p - 1)`. -/
theorem monier_exact_card_strongLiarSet {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn_gt : 1 < n) :
    (strongLiarSet n).card =
      (1 + ∑ r ∈ Finset.range
          (min ((n - 1).factorization 2)
            (n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn_gt)
              (fun p ↦ (p - 1).factorization 2))),
          2 ^ (n.primeFactors.card * r)) *
        ∏ p ∈ n.primeFactors, Nat.gcd (ordCompl[2] (n - 1)) (p - 1) := by
  have hn2 : 2 < n := by rcases hn_odd with ⟨k, rfl⟩; omega
  have hn_ne : n ≠ 0 := by omega
  have hn1_ne : n - 1 ≠ 0 := by omega
  set d := ordCompl[2] (n - 1)
  set s := (n - 1).factorization 2
  set hne := Nat.nonempty_primeFactors.mpr hn_gt
  set ν := n.primeFactors.inf' hne (fun p ↦ (p - 1).factorization 2)
  set μ := min s ν
  set G := ∏ p ∈ n.primeFactors, Nat.gcd d (p - 1)
  have hd_odd : Odd d := odd_ordCompl_two hn1_ne
  have hprod_self : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (prod_primeFactors_pow_eq_self hn_ne).symm
  have hprimes : ∀ p ∈ n.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hcop_pd : ∀ p ∈ n.primeFactors, p.Coprime d := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    refine hp_prime.coprime_iff_not_dvd.mpr fun hpd ↦ ?_
    have hpn1 : p ∣ n - 1 := hpd.trans (Nat.ordCompl_dvd (n - 1) 2)
    have hp1 : p ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd hpn1
    exact hp_prime.not_dvd_one hp1
  have hodd_p : ∀ p ∈ n.primeFactors, Odd p := fun p hp ↦
    hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpos_e : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn_ne
      (Nat.dvd_of_mem_primeFactors hp)
  -- Step 1: Count solutions to `u ^ d = 1` via CRT and prime-power cyclicity.
  have hA0 : (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ d = 1).card = G := by
    have hrew : (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ d = 1) =
        Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ d = unitsSign n 1 := by
      simp only [unitsSign_one]
    rw [hrew, card_filter_pow_eq_unitsSign_prod d 1 hprimes hprod_self]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : p ^ n.factorization p ≠ 0 := pow_ne_zero _ (hprimes p hp).ne_zero
    split_ifs with h0
    · exact absurd h0 hp0
    · let _ : NeZero (p ^ n.factorization p) := ⟨h0⟩
      simp only [unitsSign_one]
      exact card_filter_pow_eq_one_prime_pow (hprimes p hp) (hodd_p p hp) (hpos_e p hp)
        (hcop_pd p hp)
  -- Step 2: Count solutions to `u ^ (d * 2 ^ r) = -1` for each `r` via CRT.
  have hBr : ∀ r : ℕ,
      (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ (d * 2 ^ r) = -1).card =
        if r < ν then 2 ^ (n.primeFactors.card * r) * G else 0 := by
    intro r
    have hrew : (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ (d * 2 ^ r) = -1) =
        Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ (d * 2 ^ r) = unitsSign n (-1) := by
      simp only [unitsSign_neg_one]
    rw [hrew, card_filter_pow_eq_unitsSign_prod (d * 2 ^ r) (-1) hprimes hprod_self]
    have hterm :
        (∏ p ∈ n.primeFactors,
          if h0 : p ^ n.factorization p = 0 then 0
          else
            let _ : NeZero (p ^ n.factorization p) := ⟨h0⟩
            (Finset.univ.filter fun u : (ZMod (p ^ n.factorization p))ˣ ↦
              u ^ (d * 2 ^ r) = unitsSign (p ^ n.factorization p) (-1)).card) =
        ∏ p ∈ n.primeFactors,
          if r < (p - 1).factorization 2 then 2 ^ r * Nat.gcd d (p - 1) else 0 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp0 : p ^ n.factorization p ≠ 0 := pow_ne_zero _ (hprimes p hp).ne_zero
      simp only [hp0, ↓reduceDIte, unitsSign_neg_one]
      let _ : NeZero (p ^ n.factorization p) := ⟨hp0⟩
      exact card_filter_pow_eq_neg_one_prime_pow (hprimes p hp) (hodd_p p hp) (hpos_e p hp)
        hd_odd (hcop_pd p hp)
    rw [hterm]
    split_ifs with hrν
    · have hall : ∀ p ∈ n.primeFactors, r < (p - 1).factorization 2 := fun p hp ↦
        lt_of_lt_of_le hrν (Finset.inf'_le _ hp)
      calc ∏ p ∈ n.primeFactors,
            (if r < (p - 1).factorization 2 then 2 ^ r * Nat.gcd d (p - 1) else 0)
          = ∏ p ∈ n.primeFactors, (2 ^ r * Nat.gcd d (p - 1)) :=
            Finset.prod_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall p hp) h
        _ = (∏ _p ∈ n.primeFactors, 2 ^ r) * G := Finset.prod_mul_distrib
        _ = (2 ^ r) ^ n.primeFactors.card * G := by rw [Finset.prod_const]
        _ = 2 ^ (n.primeFactors.card * r) * G := by rw [← pow_mul, mul_comm r]
    · obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ :=
        Finset.exists_mem_eq_inf' hne (fun p ↦ (p - 1).factorization 2)
      refine Finset.prod_eq_zero hp₀_mem ?_
      have hnot : ¬ r < (p₀ - 1).factorization 2 := by
        rw [← hp₀_eq]
        exact hrν
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  -- Step 3: Truncate the sum at `μ = min s ν = ν` and assemble the product formula.
  have hμ_eq : μ = ν := monier_twoAdicMin_eq_inf' hn_gt
  have hν_le_s : ν ≤ s := min_eq_right_iff.mp hμ_eq
  rw [card_strongLiarSet_eq_add_sum hn2, hA0]
  have hsum :
      (∑ r ∈ Finset.range s,
        (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ (d * 2 ^ r) = -1).card) =
      (∑ r ∈ Finset.range μ, 2 ^ (n.primeFactors.card * r)) * G := by
    calc ∑ r ∈ Finset.range s,
          (Finset.univ.filter fun u : (ZMod n)ˣ ↦ u ^ (d * 2 ^ r) = -1).card
        = ∑ r ∈ Finset.range s,
            (if r < ν then 2 ^ (n.primeFactors.card * r) * G else 0) :=
          Finset.sum_congr rfl fun r _ ↦ hBr r
      _ = ∑ r ∈ Finset.range ν, (2 ^ (n.primeFactors.card * r) * G) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range s).filter (· < ν) = Finset.range ν := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
      _ = (∑ r ∈ Finset.range μ, 2 ^ (n.primeFactors.card * r)) * G := by
          rw [hμ_eq, Finset.sum_mul]
  rw [hsum]
  ring

/-! ## Section 4: The Monier--Rabin `1/4` Strong-Liar Bound and Sharpness -/

private lemma totient_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n.totient = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) := by
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization]

private lemma geom_sum_two_pow (ω μ : ℕ) :
    (2 ^ ω - 1) * (∑ r ∈ Finset.range μ, 2 ^ (ω * r)) = 2 ^ (ω * μ) - 1 := by
  induction μ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hge1 : 1 ≤ 2 ^ ω := Nat.one_le_pow _ _ (by decide)
    have hge1' : 1 ≤ 2 ^ (ω * k) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (ω * (k + 1)) = 2 ^ ω * 2 ^ (ω * k) := by
      rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (ω * k))]
    rw [hpow]
    zify [hge1, hge1', Nat.one_le_pow (ω * (k + 1)) 2 (by decide),
      show 1 ≤ 2 ^ ω * 2 ^ (ω * k) from Nat.mul_pos hge1 hge1']
    ring

private lemma one_le_inf'_twoAdicVal {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) :
    1 ≤ n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn_gt)
      (fun p ↦ (p - 1).factorization 2) := by
  rw [Finset.le_inf'_iff]
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have h2dvd : 2 ∣ p - 1 := by rcases hp_odd with ⟨k, rfl⟩; omega
  exact Nat.prime_two.factorization_pos_of_dvd (by have := hp_prime.two_le; omega) h2dvd

private lemma gcd_odd_le_ordCompl {d p : ℕ} (hd_odd : Odd d) :
    Nat.gcd d (p - 1) ∣ ordCompl[2] (p - 1) := by
  have hcop : (2 ^ (p - 1).factorization 2).Coprime d :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hd_odd with ⟨k, rfl⟩; omega)).pow_left _
  have hsplit : p - 1 = 2 ^ (p - 1).factorization 2 * ordCompl[2] (p - 1) := by
    simpa [mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2).symm
  conv_lhs => rw [hsplit]
  rw [hcop.gcd_mul_left_cancel_right]
  exact Nat.gcd_dvd_right _ _

private lemma monierRabin_case_ge_three {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn_gt : 1 < n)
    (hω3 : 3 ≤ n.primeFactors.card) :
    4 * (strongLiarSet n).card ≤ n.totient := by
  set d := ordCompl[2] (n - 1)
  set hne := Nat.nonempty_primeFactors.mpr hn_gt
  set ω := n.primeFactors.card
  set ν := n.primeFactors.inf' hne (fun p ↦ (p - 1).factorization 2)
  set G := ∏ p ∈ n.primeFactors, Nat.gcd d (p - 1)
  set S := 1 + ∑ r ∈ Finset.range ν, 2 ^ (ω * r)
  have hcard : (strongLiarSet n).card = S * G := by
    rw [monier_exact_card_strongLiarSet hn_odd hn_gt, monier_twoAdicMin_eq_inf' hn_gt]
  have hν_pos : 1 ≤ ν := one_le_inf'_twoAdicVal hn_odd hn_gt
  -- Step 1: Bound the geometric factor `4 * S ≤ 2 ^ (ω * ν)` for `ω ≥ 3`.
  have hS_bound : 4 * S ≤ 2 ^ (ω * ν) := by
    have hgeom := geom_sum_two_pow ω ν
    have h2ω : 8 ≤ 2 ^ ω := calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ ω := Nat.pow_le_pow_right (by decide) hω3
    have h2ων : 2 ^ ω ≤ 2 ^ (ω * ν) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right ω hν_pos)
    have h1 : (2 ^ ω - 1) * S = 2 ^ (ω * ν) + 2 ^ ω - 2 := by
      have _hge1 : 1 ≤ 2 ^ ω := by omega
      have hge1' : 1 ≤ 2 ^ (ω * ν) := by omega
      have hmul : (2 ^ ω - 1) * S =
          (2 ^ ω - 1) + (2 ^ ω - 1) * ∑ r ∈ Finset.range ν, 2 ^ (ω * r) := by
        simp [S, mul_add]
      rw [hmul, hgeom]
      omega
    have hmul_le : (2 ^ ω - 1) * (4 * S) ≤ (2 ^ ω - 1) * 2 ^ (ω * ν) := by
      have hlhs : (2 ^ ω - 1) * (4 * S) = 4 * ((2 ^ ω - 1) * S) := by ring
      rw [hlhs, h1]
      zify [show 1 ≤ 2 ^ ω by omega, show 2 ≤ 2 ^ (ω * ν) + 2 ^ ω by omega]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
  -- Step 2: Bound the prime-factor product `2 ^ (ω * ν) * G ≤ n.totient`.
  have hd_odd : Odd d := odd_ordCompl_two (by omega)
  have hprod_le : 2 ^ (ω * ν) * G ≤ n.totient := by
    rw [totient_eq_prod_primeFactors (by omega)]
    have h2pow : 2 ^ (ω * ν) = ∏ _p ∈ n.primeFactors, 2 ^ ν := by
      rw [Finset.prod_const, ← pow_mul, mul_comm]
    rw [h2pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hν_le : ν ≤ (p - 1).factorization 2 := Finset.inf'_le _ hp
    have hgcd_le : Nat.gcd d (p - 1) ≤ ordCompl[2] (p - 1) :=
      Nat.le_of_dvd (Nat.ordCompl_pos 2 (by have := hp_prime.two_le; omega))
        (gcd_odd_le_ordCompl hd_odd)
    have h1 : 2 ^ ν * Nat.gcd d (p - 1) ≤ p - 1 := by
      calc 2 ^ ν * Nat.gcd d (p - 1)
          ≤ 2 ^ (p - 1).factorization 2 * ordCompl[2] (p - 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hν_le) hgcd_le
        _ = p - 1 := by simpa [mul_comm] using Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
    have hpe : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hp_prime.pos
    calc 2 ^ ν * Nat.gcd d (p - 1) ≤ 1 * (p - 1) := by simpa using h1
      _ ≤ p ^ (n.factorization p - 1) * (p - 1) := Nat.mul_le_mul_right _ hpe
  rw [hcard]
  calc 4 * (S * G) = (4 * S) * G := by ring
    _ ≤ 2 ^ (ω * ν) * G := Nat.mul_le_mul_right G hS_bound
    _ ≤ n.totient := hprod_le

private lemma monierRabin_case_one {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn_gt9 : 9 < n)
    (hn_not_prime : ¬ n.Prime) (hω1 : n.primeFactors.card = 1) :
    4 * (strongLiarSet n).card ≤ n.totient := by
  have hn_gt : 1 < n := by omega
  obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hω1
  have hp_mem : p ∈ n.primeFactors := hp_set ▸ Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
  set e := n.factorization p
  have hn_eq : n = p ^ e := by
    have hself := (prod_primeFactors_pow_eq_self (by omega : n ≠ 0)).symm
    rw [hp_set, Finset.prod_singleton] at hself
    exact hself
  have he2 : 2 ≤ e := by
    by_contra hlt
    have he1 : e = 0 ∨ e = 1 := by omega
    rcases he1 with h0 | h1
    · rw [h0, pow_zero] at hn_eq; omega
    · rw [h1, pow_one] at hn_eq; exact hn_not_prime (hn_eq ▸ hp)
  have hpe_ge4 : 4 ≤ p ^ (e - 1) := by
    have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
    by_cases hp3_eq : p = 3
    · have he3 : 3 ≤ e := by
        by_contra hlt
        have he_eq : e = 2 := by omega
        rw [hp3_eq, he_eq] at hn_eq
        omega
      calc 4 ≤ 3 ^ 2 := by norm_num
        _ ≤ p ^ (e - 1) := by rw [hp3_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · have hp5 : 5 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
      calc 4 ≤ p ^ 1 := by rw [pow_one]; omega
        _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  set d := ordCompl[2] (n - 1)
  have hd_odd : Odd d := odd_ordCompl_two (by omega)
  have hcard : (strongLiarSet n).card ≤ p - 1 := by
    rw [monier_exact_card_strongLiarSet hn_odd hn_gt, monier_twoAdicMin_eq_inf' hn_gt, hω1]
    simp only [hp_set, Finset.inf'_singleton, Finset.prod_singleton, one_mul]
    set v := (p - 1).factorization 2
    have hsum : 1 + ∑ r ∈ Finset.range v, 2 ^ r = 2 ^ v := by
      have hgeom := geom_sum_two_pow 1 v
      simp only [pow_one, Nat.reduceSub, one_mul] at hgeom
      have hge1 : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hsum]
    have hgcd_le : Nat.gcd d (p - 1) ≤ ordCompl[2] (p - 1) :=
      Nat.le_of_dvd (Nat.ordCompl_pos 2 (by have := hp.two_le; omega))
        (gcd_odd_le_ordCompl hd_odd)
    calc 2 ^ v * Nat.gcd d (p - 1)
        ≤ 2 ^ v * ordCompl[2] (p - 1) := Nat.mul_le_mul_left _ hgcd_le
      _ = p - 1 := by simpa [v, mul_comm] using Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
  have htot : n.totient = p ^ (e - 1) * (p - 1) := by
    rw [hn_eq, Nat.totient_prime_pow hp (by omega)]
  rw [htot]
  calc 4 * (strongLiarSet n).card ≤ 4 * (p - 1) := Nat.mul_le_mul_left 4 hcard
    _ ≤ p ^ (e - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) hpe_ge4

private lemma monierRabin_case_two {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn_gt : 1 < n)
    (hω2 : n.primeFactors.card = 2) :
    4 * (strongLiarSet n).card ≤ n.totient := by
  -- Step 1: Extract the two distinct odd prime factors `p < q` and decompose `p - 1`, `q - 1`.
  obtain ⟨p, q, hpq_ne, hpq_set⟩ := Finset.card_eq_two.mp hω2
  wlog hpq_lt : p < q generalizing p q
  · refine this q p hpq_ne.symm ?_ (by omega)
    rw [Finset.pair_comm]
    exact hpq_set
  have hp_mem : p ∈ n.primeFactors := hpq_set ▸ Finset.mem_insert_self p {q}
  have hq_mem : q ∈ n.primeFactors :=
    hpq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e₁ := n.factorization p
  set e₂ := n.factorization q
  have he₁_pos : 1 ≤ e₁ :=
    hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  have he₂_pos : 1 ≤ e₂ :=
    hq.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq_mem)
  have hn_eq : n = p ^ e₁ * q ^ e₂ := by
    have hself := (prod_primeFactors_pow_eq_self (by omega : n ≠ 0)).symm
    rw [hpq_set, Finset.prod_pair hpq_ne] at hself
    exact hself
  set d := ordCompl[2] (n - 1)
  set vp := (p - 1).factorization 2
  set vq := (q - 1).factorization 2
  set ap := ordCompl[2] (p - 1)
  set aq := ordCompl[2] (q - 1)
  set gp := Nat.gcd d (p - 1)
  set gq := Nat.gcd d (q - 1)
  set ν := min vp vq
  set S := 1 + ∑ r ∈ Finset.range ν, 2 ^ (2 * r)
  have hd_odd : Odd d := odd_ordCompl_two (by omega)
  have hν_eq : n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn_gt)
      (fun r ↦ (r - 1).factorization 2) = ν := by
    simp only [hpq_set]
    rw [Finset.inf'_insert (Finset.singleton_nonempty q), Finset.inf'_singleton]
  have hν_pos : 1 ≤ ν := by
    rw [← hν_eq]
    exact one_le_inf'_twoAdicVal hn_odd hn_gt
  -- Step 2: Express `|strongLiarSet n|` and `n.totient` in terms of `gp * gq` and `kp, kq`.
  have hcard : (strongLiarSet n).card = S * (gp * gq) := by
    rw [monier_exact_card_strongLiarSet hn_odd hn_gt, monier_twoAdicMin_eq_inf' hn_gt,
      hω2, hν_eq, hpq_set, Finset.prod_pair hpq_ne]
  have h2S : 2 * S ≤ 2 ^ (2 * ν) := by
    have hgeom := geom_sum_two_pow 2 ν
    have h4 : 4 ≤ 2 ^ (2 * ν) := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * ν) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3S : 3 * S = 2 ^ (2 * ν) + 2 := by
      have : (2 ^ 2 - 1) * S = 3 + (2 ^ 2 - 1) * ∑ r ∈ Finset.range ν, 2 ^ (2 * r) := by
        simp [S, mul_add]
      rw [hgeom] at this
      have _hge1 : 1 ≤ 2 ^ (2 * ν) := by omega
      omega
    omega
  have hp1_split : p - 1 = 2 ^ vp * ap := by
    simpa [vp, ap, mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2).symm
  have hq1_split : q - 1 = 2 ^ vq * aq := by
    simpa [vq, aq, mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self (q - 1) 2).symm
  obtain ⟨kp, hkp⟩ : gp ∣ ap := gcd_odd_le_ordCompl hd_odd
  obtain ⟨kq, hkq⟩ : gq ∣ aq := gcd_odd_le_ordCompl hd_odd
  have hap_odd : Odd ap := odd_ordCompl_two (by have := hp.two_le; omega)
  have haq_odd : Odd aq := odd_ordCompl_two (by have := hq.two_le; omega)
  have hkp_odd : Odd kp := hap_odd.of_dvd_nat ⟨gp, by linarith⟩
  have hkq_odd : Odd kq := haq_odd.of_dvd_nat ⟨gq, by linarith⟩
  have hkp_pos : 1 ≤ kp := by rcases hkp_odd with ⟨m, rfl⟩; omega
  have hkq_pos : 1 ≤ kq := by rcases hkq_odd with ⟨m, rfl⟩; omega
  have htot : n.totient =
      (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) * (kp * kq) * (gp * gq) := by
    rw [totient_eq_prod_primeFactors (by omega), hpq_set, Finset.prod_pair hpq_ne,
      hp1_split, hq1_split, hkp, hkq, pow_add]
    ring
  rw [hcard, htot]
  suffices hmain : 2 * 2 ^ (2 * ν) ≤
      (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) * (kp * kq) by
    have h4S : 4 * S ≤ (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) * (kp * kq) := by
      calc 4 * S = 2 * (2 * S) := by ring
        _ ≤ 2 * 2 ^ (2 * ν) := Nat.mul_le_mul_left 2 h2S
        _ ≤ _ := hmain
    calc 4 * (S * (gp * gq)) = (4 * S) * (gp * gq) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (gp * gq) h4S
  -- Step 3: Resolve the three slack cases (`e_i ≥ 2`, `vp ≠ vq`, or `kp ≠ 1 ∨ kq ≠ 1`), and derive
  -- a divisibility contradiction `q - 1 ∣ p - 1` when `n = p * q`, `vp = vq`, and `kp = kq = 1`.
  have h2ν_le : 2 * ν ≤ vp + vq := by omega
  have hpow_le : 2 ^ (2 * ν) ≤ 2 ^ (vp + vq) := Nat.pow_le_pow_right (by decide) h2ν_le
  have hpe_pos : 1 ≤ p ^ (e₁ - 1) * q ^ (e₂ - 1) :=
    Nat.mul_pos (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hq.pos)
  have hk_pos : 1 ≤ kp * kq := Nat.mul_pos hkp_pos hkq_pos
  by_cases hpow_ge : 2 ≤ e₁ ∨ 2 ≤ e₂
  · have hpe_ge2 : 2 ≤ p ^ (e₁ - 1) * q ^ (e₂ - 1) := by
      rcases hpow_ge with he1 | he2
      · calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
          _ ≤ p ^ (e₁ - 1) := Nat.pow_le_pow_right hp.pos (by omega)
          _ ≤ p ^ (e₁ - 1) * q ^ (e₂ - 1) := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hq.pos)
      · calc 2 ≤ q ^ 1 := by rw [pow_one]; exact hq.two_le
          _ ≤ q ^ (e₂ - 1) := Nat.pow_le_pow_right hq.pos (by omega)
          _ ≤ p ^ (e₁ - 1) * q ^ (e₂ - 1) := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)
    calc 2 * 2 ^ (2 * ν) ≤ (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) :=
          Nat.mul_le_mul hpe_ge2 hpow_le
      _ ≤ (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) * (kp * kq) :=
          Nat.le_mul_of_pos_right _ hk_pos
  · by_cases hv_ne : vp ≠ vq
    · have hv_ge : 2 * ν + 1 ≤ vp + vq := by omega
      have hpow_ge2 : 2 * 2 ^ (2 * ν) ≤ 2 ^ (vp + vq) := by
        calc 2 * 2 ^ (2 * ν) = 2 ^ (2 * ν + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ (vp + vq) := Nat.pow_le_pow_right (by decide) hv_ge
      calc 2 * 2 ^ (2 * ν) ≤ 1 * 2 ^ (vp + vq) * 1 := by simpa using hpow_ge2
        _ ≤ (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) * (kp * kq) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hpe_pos) hk_pos
    · by_cases hk_ne : kp ≠ 1 ∨ kq ≠ 1
      · have hk_ge2 : 2 ≤ kp * kq := by
          rcases hk_ne with hkp1 | hkq1
          · have hkp3 : 3 ≤ kp := by rcases hkp_odd with ⟨m, rfl⟩; omega
            calc 2 ≤ kp := by omega
              _ ≤ kp * kq := Nat.le_mul_of_pos_right _ hkq_pos
          · have hkq3 : 3 ≤ kq := by rcases hkq_odd with ⟨m, rfl⟩; omega
            calc 2 ≤ kq := by omega
              _ ≤ kp * kq := Nat.le_mul_of_pos_left _ hkp_pos
        calc 2 * 2 ^ (2 * ν) = 2 ^ (2 * ν) * 2 := by ring
          _ ≤ (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) * (kp * kq) := by
            have h1 : 2 ^ (2 * ν) ≤ (p ^ (e₁ - 1) * q ^ (e₂ - 1)) * 2 ^ (vp + vq) :=
              le_trans hpow_le (Nat.le_mul_of_pos_left _ hpe_pos)
            exact Nat.mul_le_mul h1 hk_ge2
      · exfalso
        push Not at hpow_ge hv_ne hk_ne
        have he1_eq : e₁ = 1 := by omega
        have he2_eq : e₂ = 1 := by omega
        have hn_pq : n = p * q := by rw [hn_eq, he1_eq, he2_eq, pow_one, pow_one]
        have hvq_eq : vq = ν := by omega
        have hν_le_s : ν ≤ (n - 1).factorization 2 := by
          have := monier_twoAdicMin_eq_inf' hn_gt
          rw [hν_eq] at this
          exact min_eq_right_iff.mp this
        have haq_dvd_d : aq ∣ d := by
          rw [hkq, hk_ne.2, mul_one]
          exact Nat.gcd_dvd_left d (q - 1)
        have hq1_dvd_n1 : q - 1 ∣ n - 1 := by
          have h2dvd : 2 ^ vq ∣ 2 ^ (n - 1).factorization 2 :=
            Nat.pow_dvd_pow 2 (hvq_eq.symm ▸ hν_le_s)
          have hsplit_n : n - 1 = 2 ^ (n - 1).factorization 2 * d := by
            simpa [d, mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2).symm
          rw [hq1_split, hsplit_n]
          exact Nat.mul_dvd_mul h2dvd haq_dvd_d
        have hn1_id : n - 1 = p * (q - 1) + (p - 1) := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have hq1 : 1 ≤ q := hq.one_lt.le
          rw [hn_pq]
          zify [hp1, hq1, show 1 ≤ p * q from Nat.mul_pos hp.pos hq.pos]
          ring
        have hq1_dvd_p1 : q - 1 ∣ p - 1 := by
          rw [hn1_id] at hq1_dvd_n1
          exact (Nat.dvd_add_right (dvd_mul_left (q - 1) p)).mp hq1_dvd_n1
        have hp2 : 2 ≤ p := hp.two_le
        have hle : q - 1 ≤ p - 1 := Nat.le_of_dvd (by omega) hq1_dvd_p1
        omega

/-- The Monier--Rabin `1/4` strong-liar bound: for every odd composite `n > 9`, at most one
quarter of the units in `(ZMod n)ˣ` (and hence at most `(n - 1) / 4` units) are Miller--Rabin
strong liars. -/
theorem monierRabin_strongWitness_threeQuarters {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn_gt : 9 < n) (hn_not_prime : ¬ n.Prime) :
    4 * (strongLiarSet n).card ≤ n.totient ∧ 4 * (strongLiarSet n).card ≤ n - 1 := by
  have htot_bound : 4 * (strongLiarSet n).card ≤ n.totient := by
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hpos : 1 ≤ n.primeFactors.card := Finset.Nonempty.card_pos hne
    by_cases h1 : n.primeFactors.card = 1
    · exact monierRabin_case_one hn_odd hn_gt hn_not_prime h1
    · by_cases h2 : n.primeFactors.card = 2
      · exact monierRabin_case_two hn_odd (by omega) h2
      · exact monierRabin_case_ge_three hn_odd (by omega) (by omega)
  have htot_lt : n.totient < n := Nat.totient_lt n (by omega)
  exact ⟨htot_bound, by omega⟩

private lemma factorization_two_of_eq {m k d : ℕ} (hm : m = 2 ^ k * d) (hd : Odd d) :
    m.factorization 2 = k ∧ ordCompl[2] m = d := by
  have hd_ne : d ≠ 0 := by rcases hd with ⟨t, rfl⟩; omega
  have hndvd : ¬ 2 ∣ d := by rcases hd with ⟨t, rfl⟩; omega
  have hfac : m.factorization 2 = k := by
    rw [hm, Nat.factorization_mul (pow_ne_zero k (by decide)) hd_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  refine ⟨hfac, ?_⟩
  rw [hfac, hm, Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero (pow_ne_zero k (by decide)))]

/-- Concrete evaluation and sharpness at `n = 9`: `strongLiarSet 9` has cardinality `2`, so
`4 * |strongLiarSet 9| = 8 = 9 - 1` while `φ(9) = 6 < 8`. -/
theorem card_strongLiarSet_nine :
    (strongLiarSet 9).card = 2 ∧ 4 * (strongLiarSet 9).card = 8 ∧ (9 : ℕ).totient = 6 := by
  have h9 : (strongLiarSet 9).card = 2 := by
    rw [monier_exact_card_strongLiarSet (by decide) (by decide),
      monier_twoAdicMin_eq_inf' (by decide)]
    have hpf : (9 : ℕ).primeFactors = {3} := by
      change (3 ^ 2 : ℕ).primeFactors = {3}
      rw [Nat.primeFactors_pow 3 (by decide), (by decide : Nat.Prime 3).primeFactors]
    have h2 : (2 : ℕ).factorization 2 = 1 :=
      (factorization_two_of_eq (k := 1) (d := 1) rfl (by decide)).1
    have hord : ordCompl[2] (9 - 1) = 1 :=
      (factorization_two_of_eq (k := 3) (d := 1) rfl (by decide)).2
    simp only [hpf, Finset.card_singleton, Finset.inf'_singleton, Finset.prod_singleton, hord]
    rw [show (3 - 1 : ℕ) = 2 by decide, h2]
    decide
  refine ⟨h9, by omega, by decide⟩

/-- For every odd composite `n > 1` (including `n = 9`), `4 * |strongLiarSet n| ≤ n - 1`. -/
theorem monierRabin_four_mul_card_le_sub_one {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn_gt : 1 < n) (hn_not_prime : ¬ n.Prime) :
    4 * (strongLiarSet n).card ≤ n - 1 := by
  by_cases h9 : 9 < n
  · exact (monierRabin_strongWitness_threeQuarters hn_odd h9 hn_not_prime).2
  · have hn_eq9 : n = 9 := by
      rcases hn_odd with ⟨k, rfl⟩
      have hk : k ≤ 4 := by omega
      interval_cases k
      · omega
      · exact absurd (by decide : Nat.Prime 3) hn_not_prime
      · exact absurd (by decide : Nat.Prime 5) hn_not_prime
      · exact absurd (by decide : Nat.Prime 7) hn_not_prime
      · rfl
    subst hn_eq9
    have h := card_strongLiarSet_nine.2.1
    omega

/-- Concrete evaluation at `n = 15 = 3 * 5`: `|strongLiarSet 15| = 2`. -/
theorem card_strongLiarSet_fifteen : (strongLiarSet 15).card = 2 := by
  rw [monier_exact_card_strongLiarSet (by decide) (by decide),
    monier_twoAdicMin_eq_inf' (by decide)]
  have hpf : (15 : ℕ).primeFactors = {3, 5} := by
    change (3 * 5 : ℕ).primeFactors = {3, 5}
    rw [Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    rfl
  have h2 : (2 : ℕ).factorization 2 = 1 :=
    (factorization_two_of_eq (k := 1) (d := 1) rfl (by decide)).1
  have h4 : (4 : ℕ).factorization 2 = 2 :=
    (factorization_two_of_eq (k := 2) (d := 1) rfl (by decide)).1
  have hord : ordCompl[2] (15 - 1) = 7 :=
    (factorization_two_of_eq (k := 1) (d := 7) rfl (by decide)).2
  simp only [hpf, hord]
  rw [Finset.inf'_insert (Finset.singleton_nonempty 5), Finset.inf'_singleton,
    Finset.card_pair (by decide), Finset.prod_pair (by decide)]
  rw [show (3 - 1 : ℕ) = 2 by decide, show (5 - 1 : ℕ) = 4 by decide, h2, h4]
  decide

/-- Concrete evaluation at `n = 25 = 5 ^ 2`: `|strongLiarSet 25| = 4`. -/
theorem card_strongLiarSet_twentyFive : (strongLiarSet 25).card = 4 := by
  rw [monier_exact_card_strongLiarSet (by decide) (by decide),
    monier_twoAdicMin_eq_inf' (by decide)]
  have hpf : (25 : ℕ).primeFactors = {5} := by
    change (5 ^ 2 : ℕ).primeFactors = {5}
    rw [Nat.primeFactors_pow 5 (by decide), (by decide : Nat.Prime 5).primeFactors]
  have h4 : (4 : ℕ).factorization 2 = 2 :=
    (factorization_two_of_eq (k := 2) (d := 1) rfl (by decide)).1
  have hord : ordCompl[2] (25 - 1) = 3 :=
    (factorization_two_of_eq (k := 3) (d := 3) rfl (by decide)).2
  simp only [hpf, Finset.card_singleton, Finset.inf'_singleton, Finset.prod_singleton, hord]
  rw [show (5 - 1 : ℕ) = 4 by decide, h4]
  decide

/-- Concrete evaluation at the smallest Carmichael number `n = 561 = 3 * 11 * 17`:
`|strongLiarSet 561| = 10` (out of `φ(561) = 320` units). -/
theorem card_strongLiarSet_561 : (strongLiarSet 561).card = 10 := by
  rw [monier_exact_card_strongLiarSet (by decide) (by decide),
    monier_twoAdicMin_eq_inf' (by decide)]
  have hpf : (561 : ℕ).primeFactors = {3, 11, 17} := by
    change (3 * (11 * 17) : ℕ).primeFactors = {3, 11, 17}
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 11).primeFactors,
      (by decide : Nat.Prime 17).primeFactors]
    rfl
  have h2 : (2 : ℕ).factorization 2 = 1 :=
    (factorization_two_of_eq (k := 1) (d := 1) rfl (by decide)).1
  have h10 : (10 : ℕ).factorization 2 = 1 :=
    (factorization_two_of_eq (k := 1) (d := 5) rfl (by decide)).1
  have h16 : (16 : ℕ).factorization 2 = 4 :=
    (factorization_two_of_eq (k := 4) (d := 1) rfl (by decide)).1
  have hord : ordCompl[2] (561 - 1) = 35 :=
    (factorization_two_of_eq (k := 4) (d := 35) rfl (by decide)).2
  have hcard3 : ({3, 11, 17} : Finset ℕ).card = 3 := by decide
  have hprod3 : ∏ p ∈ ({3, 11, 17} : Finset ℕ), Nat.gcd 35 (p - 1) = 5 := by decide
  have hinf3 : ({3, 11, 17} : Finset ℕ).inf' (by decide) (fun p ↦ (p - 1).factorization 2) = 1 := by
    rw [Finset.inf'_insert (by decide : ({11, 17} : Finset ℕ).Nonempty),
      Finset.inf'_insert (Finset.singleton_nonempty 17), Finset.inf'_singleton]
    rw [show (3 - 1 : ℕ) = 2 by decide, show (11 - 1 : ℕ) = 10 by decide,
      show (17 - 1 : ℕ) = 16 by decide, h2, h10, h16]
    decide
  simp only [hpf, hord, hcard3, hprod3, hinf3]
  decide

end PaperLib.NumberTheory.Pseudoprime

end
