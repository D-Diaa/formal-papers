/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kummer's Bernoulli Regularity Criterion, Voronoi–Kummer Congruences, and Irregular Primes

Classical arithmetic theory of Bernoulli numbers modulo primes, Kummer's Bernoulli regularity
criterion, the irregularity index, Voronoi's congruence, Adams' theorem, Kummer's congruence for
`B_m / m`, the Carlitz–Kummer infinitude of irregular primes, and kernel-verified regularity
certifications up to the smallest irregular prime `p = 37`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Power-sum congruences**: `sum_pow_Ico_zmod_eq`, `sum_pow_Ico_zmod_eq_zero`,
   `sum_pow_Ico_zmod_eq_neg_one`, and `dvd_sum_pow_Ico_nat` (`∑_{a=1}^{p-1} a^m ≡ -1` or `0`
   mod `p` in `ZMod p`, `ℤ`, and `ℕ`).
2. **`p`-integral rationals & `bernoulliMod`**: canonical reduction `ratMod p q : ZMod p`,
   von Staudt–Clausen denominator characterization `p ∣ B_{2k}.den ↔ (p - 1) ∣ 2k`
   (`dvd_den_bernoulli_even_iff`, `not_dvd_den_bernoulli_int_of_le`), and
   `bernoulliMod p (2k) = 0 ↔ p ∣ B_{2k}.num`.
3. **Bernoulli regularity**: `IsBernoulliRegular p`, `irregularIndices p`, `irregularityIndex p`,
   and `IsBernoulliRegular p ↔ irregularityIndex p = 0`.
4. **Faulhaber, Voronoi, Adams, and Kummer congruences**: level-1 Faulhaber congruence, power-sum
   criterion `p ∣ B_{2k}.num ↔ p^2 ∣ ∑ a^{2k}`, Voronoi's congruence (standard, inverse-power,
   complementary, and even-exponent vanishing), Adams' theorem, and Kummer's congruence.
5. **Sign, growth, and infinitude of irregular primes**: `(-1)^{k+1} B_{2k} > 0`,
   `1 < |B_{2k} / (2k)|` for `k ≥ 10`, and infinitude of odd irregular primes.
6. **Kernel certification up to `p = 37`**: exact values `B_4, ..., B_34`, regularity for all odd
   primes `p ≤ 31`, and `p = 37` as the smallest irregular prime (`irregularityIndex 37 = 1`).

## References

* E. E. Kummer, *Allgemeiner Beweis des Fermat'schen Satzes...*, J. Reine Angew. Math. **40**
  (1850), 130–138.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer (1997).
* Z. I. Borevich and I. R. Shafarevich, *Number Theory*, Academic Press (1966), Chapter 5, §8.
* P. Ribenboim, *13 Lectures on Fermat's Last Theorem*, Springer (1979), Lectures IV and VII.
-/

public section

open scoped BigOperators
open Finset Nat

namespace PaperLib.NumberTheory.Cyclotomic.KummerRegularPrime

/-! ### 1. Generalized Power-Sum Congruences Modulo a Prime -/

section PowerSumCongruences

/-- Over `ZMod p` for a prime `p`, the sum of `m`-th powers of nonzero residues is `-1` when
`(p - 1) ∣ m` and `0` otherwise. -/
theorem sum_pow_Ico_zmod_eq {p : ℕ} [Fact p.Prime] (m : ℕ) :
    (∑ a ∈ Ico 1 p, (a : ZMod p) ^ m) = if (p - 1) ∣ m then (-1 : ZMod p) else 0 := by
  have hbij : (∑ a ∈ Ico 1 p, (a : ZMod p) ^ m) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
    refine Finset.sum_bij'
      (fun a ha => Units.mk0 (a : ZMod p) fun h0 =>
        Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
          ((ZMod.natCast_eq_zero_iff a p).mp h0))
      (fun u _ => (u : ZMod p).val) (fun _ _ => mem_univ _)
      (fun u _ => mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => u.ne_zero ((ZMod.val_eq_zero _).mp h0),
        ZMod.val_lt _⟩)
      (fun a ha => by simp [ZMod.val_cast_of_lt (mem_Ico.mp ha).2])
      (fun u _ => Units.ext (ZMod.natCast_zmod_val _)) (fun _ _ => rfl)
  rw [hbij, FiniteField.sum_pow_units, ZMod.card]

/-- Power-sum congruence modulo `p` when `(p - 1) ∤ m`: `∑_{a=1}^{p-1} a^m = 0` in `ZMod p`. -/
theorem sum_pow_Ico_zmod_eq_zero {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : ¬ (p - 1) ∣ m) :
    (∑ a ∈ Ico 1 p, (a : ZMod p) ^ m) = 0 := by
  rw [sum_pow_Ico_zmod_eq, ite_eq_right_iff.mpr fun h => (hm h).elim]

/-- Power-sum congruence modulo `p` when `(p - 1) ∣ m`: `∑_{a=1}^{p-1} a^m = -1` in `ZMod p`. -/
theorem sum_pow_Ico_zmod_eq_neg_one {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : (p - 1) ∣ m) :
    (∑ a ∈ Ico 1 p, (a : ZMod p) ^ m) = -1 := by
  rw [sum_pow_Ico_zmod_eq, ite_eq_left_iff.mpr fun h => (h hm).elim]

/-- For positive exponent `m`, the sum over `range p` equals the sum over `Ico 1 p`. -/
theorem sum_pow_range_zmod_eq {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    (∑ a ∈ range p, (a : ZMod p) ^ m) = if (p - 1) ∣ m then (-1 : ZMod p) else 0 := by
  rw [← sum_pow_Ico_zmod_eq, range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Fact.out : p.Prime).pos]
  simp [zero_pow hm]

/-- Integer divisibility form of the power-sum congruence when `(p - 1) ∤ m`. -/
theorem dvd_sum_pow_Ico_int {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : ¬ (p - 1) ∣ m) :
    (p : ℤ) ∣ ∑ a ∈ Ico 1 p, (a : ℤ) ^ m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sum_pow_Ico_zmod_eq_zero hm

/-- Integer divisibility form of the power-sum congruence when `(p - 1) ∣ m`. -/
theorem dvd_sum_pow_Ico_add_one_int {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : (p - 1) ∣ m) :
    (p : ℤ) ∣ (∑ a ∈ Ico 1 p, (a : ℤ) ^ m) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  rw [sum_pow_Ico_zmod_eq_neg_one hm, neg_add_cancel]

/-- Natural-number divisibility form of the power-sum congruence when `(p - 1) ∤ m`. -/
theorem dvd_sum_pow_Ico_nat {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : ¬ (p - 1) ∣ m) :
    p ∣ ∑ a ∈ Ico 1 p, a ^ m :=
  Int.natCast_dvd_natCast.mp (by simpa using dvd_sum_pow_Ico_int hp hm)

end PowerSumCongruences

/-! ### 2. `p`-Integral Rationals and Canonical Reduction Modulo `p` -/

section RatMod

/-- Canonical reduction of a rational number `q` modulo `p`, defined as `q.num * (q.den)⁻¹` in
`ZMod p`. When `p` is prime and `p ∤ q.den`, this agrees with the residue-field homomorphism on
the localization `ℤ_{(p)} ⊂ ℚ`. -/
@[expose] def ratMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- For a prime `p` not dividing `q.den`, `ratMod p q * q.den = q.num` in `ZMod p`. -/
theorem ratMod_mul_den {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    ratMod p q * (q.den : ZMod p) = (q.num : ZMod p) := by
  have hd : (q.den : ZMod p) ≠ 0 := fun h0 => hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  rw [ratMod, mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- Uniqueness characterization of `ratMod p q`: if `r * q.den = q.num` in `ZMod p` and
`p ∤ q.den`, then `ratMod p q = r`. -/
theorem ratMod_eq_of_mul_den {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) {r : ZMod p}
    (hr : r * (q.den : ZMod p) = (q.num : ZMod p)) : ratMod p q = r :=
  mul_right_cancel₀ (fun h0 => hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0))
    (by rw [ratMod_mul_den hq, hr])

/-- For a prime `p` not dividing `q.den`, `ratMod p q = 0` iff `p ∣ q.num`. -/
theorem ratMod_eq_zero_iff {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    ratMod p q = 0 ↔ (p : ℤ) ∣ q.num := by
  have hd : (q.den : ZMod p) ≠ 0 := fun h0 => hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ratMod_mul_den hq]
  exact ⟨fun h => by rw [h, zero_mul], fun h => (mul_eq_zero.mp h).resolve_right hd⟩

@[simp] theorem ratMod_intCast (p : ℕ) (z : ℤ) : ratMod p (z : ℚ) = (z : ZMod p) := by simp [ratMod]
@[simp] theorem ratMod_natCast (p n : ℕ) : ratMod p (n : ℚ) = (n : ZMod p) := by simp [ratMod]
@[simp] theorem ratMod_zero (p : ℕ) : ratMod p 0 = 0 := by simp [ratMod]
@[simp] theorem ratMod_one (p : ℕ) : ratMod p 1 = 1 := by simp [ratMod]
@[simp] theorem ratMod_neg (p : ℕ) (q : ℚ) : ratMod p (-q) = -ratMod p q := by simp [ratMod]

/-- Sum of two `p`-integral rationals is `p`-integral. -/
theorem not_dvd_den_add {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x + y).den := by
  rw [← Rat.padicValuation_le_one_iff] at hx hy ⊢
  exact (Rat.padicValuation p).map_add_le hx hy

/-- Difference of two `p`-integral rationals is `p`-integral. -/
theorem not_dvd_den_sub {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x - y).den := by
  rw [← Rat.padicValuation_le_one_iff] at hx hy ⊢
  exact (Rat.padicValuation p).map_sub_le hx hy

/-- Product of two `p`-integral rationals is `p`-integral. -/
theorem not_dvd_den_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x * y).den := by
  rw [← Rat.padicValuation_le_one_iff] at hx hy ⊢
  rw [map_mul]; exact mul_le_one' hx hy

/-- Quotient of a `p`-integral rational by a natural number coprime to `p` is `p`-integral. -/
theorem not_dvd_den_div_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {n : ℕ}
    (hx : ¬ p ∣ x.den) (hn : ¬ p ∣ n) : ¬ p ∣ (x / (n : ℚ)).den := by
  have hn0 : n ≠ 0 := fun h0 => hn (h0 ▸ dvd_zero p)
  rw [div_eq_mul_inv]; exact not_dvd_den_mul hx (by simpa [hn0] using hn)

/-- Finite sum of `p`-integral rationals is `p`-integral. -/
theorem not_dvd_den_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  rw [← Rat.padicValuation_le_one_iff]
  exact (Rat.padicValuation p).map_sum_le fun i hi => Rat.padicValuation_le_one_iff.mpr (hf i hi)

/-- Additivity of `ratMod p` on `p`-integral rationals. -/
theorem ratMod_add {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ratMod p (x + y) = ratMod p x + ratMod p y := by
  have hint : (x + y).num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
    have hq : ((x + y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
        ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
      linear_combination (x.den : ℚ) * (y.den : ℚ) * (Rat.mul_den_eq_num (x + y)).symm -
        ((x + y).den : ℚ) * (y.den : ℚ) * (Rat.mul_den_eq_num x).symm -
        ((x + y).den : ℚ) * (x.den : ℚ) * (Rat.mul_den_eq_num y).symm
    exact_mod_cast hq
  have hz : ((x + y).num : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p) =
      ((x.num : ZMod p) * (y.den : ZMod p) + (y.num : ZMod p) * (x.den : ZMod p)) *
        ((x + y).den : ZMod p) := by exact_mod_cast congrArg (Int.cast (R := ZMod p)) hint
  refine ratMod_eq_of_mul_den (not_dvd_den_add hx hy)
    (mul_right_cancel₀ (fun h => hx ((ZMod.natCast_eq_zero_iff _ _).mp h))
      (mul_right_cancel₀ (fun h => hy ((ZMod.natCast_eq_zero_iff _ _).mp h)) ?_))
  rw [hz]
  linear_combination ((x + y).den : ZMod p) * (y.den : ZMod p) * ratMod_mul_den hx +
    ((x + y).den : ZMod p) * (x.den : ZMod p) * ratMod_mul_den hy

/-- Subtractivity of `ratMod p` on `p`-integral rationals. -/
theorem ratMod_sub {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ratMod p (x - y) = ratMod p x - ratMod p y := by
  rw [sub_eq_add_neg, ratMod_add hx (by simpa using hy), ratMod_neg, sub_eq_add_neg]

/-- Multiplicativity of `ratMod p` on `p`-integral rationals. -/
theorem ratMod_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ratMod p (x * y) = ratMod p x * ratMod p y := by
  have hint : (x * y).num * (x.den : ℤ) * (y.den : ℤ) =
      x.num * y.num * ((x * y).den : ℤ) := by
    have hq : ((x * y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
        (x.num : ℚ) * (y.num : ℚ) * ((x * y).den : ℚ) := by
      linear_combination (x.den : ℚ) * (y.den : ℚ) * (Rat.mul_den_eq_num (x * y)).symm -
        ((x * y).den : ℚ) * (y * (y.den : ℚ)) * (Rat.mul_den_eq_num x).symm -
        ((x * y).den : ℚ) * (x.num : ℚ) * (Rat.mul_den_eq_num y).symm
    exact_mod_cast hq
  have hz : ((x * y).num : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p) =
      (x.num : ZMod p) * (y.num : ZMod p) * ((x * y).den : ZMod p) := by
    exact_mod_cast congrArg (Int.cast (R := ZMod p)) hint
  refine ratMod_eq_of_mul_den (not_dvd_den_mul hx hy)
    (mul_right_cancel₀ (fun h => hx ((ZMod.natCast_eq_zero_iff _ _).mp h))
      (mul_right_cancel₀ (fun h => hy ((ZMod.natCast_eq_zero_iff _ _).mp h)) ?_))
  calc
    ratMod p x * ratMod p y * ((x * y).den : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p)
        = (ratMod p x * (x.den : ZMod p)) * (ratMod p y * (y.den : ZMod p)) *
            ((x * y).den : ZMod p) := by ring
    _ = ((x * y).num : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p) := by
        rw [ratMod_mul_den hx, ratMod_mul_den hy, hz.symm]

/-- Division of a `p`-integral rational by a natural number coprime to `p` under `ratMod p`. -/
theorem ratMod_div_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {n : ℕ}
    (hx : ¬ p ∣ x.den) (hn : ¬ p ∣ n) :
    ratMod p (x / (n : ℚ)) = ratMod p x * (n : ZMod p)⁻¹ := by
  have hn0 : (n : ZMod p) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hn (h0 ▸ dvd_zero p))
  have hden_n : ¬ p ∣ ((n : ℚ)).den := by simp [(Fact.out : p.Prime).ne_one]
  have hmul : ratMod p (x / (n : ℚ)) * (n : ZMod p) = ratMod p x := by
    rw [← ratMod_natCast p n, ← ratMod_mul (not_dvd_den_div_nat hx hn) hden_n,
      div_mul_cancel₀ _ hnq]
  rw [← hmul, mul_assoc, mul_inv_cancel₀ hn0, mul_one]

/-- Finite sums of `p`-integral rationals commute with `ratMod p`. -/
theorem ratMod_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    ratMod p (∑ i ∈ s, f i) = ∑ i ∈ s, ratMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ¬ p ∣ (f i).den := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha,
      ratMod_add (hf a (mem_insert_self a s)) (not_dvd_den_sum s f hs), ih hs]

/-- If `Rat.padicValuation p q < 1` (i.e. `q ∈ p · ℤ_{(p)}`), then `ratMod p q = 0`. -/
theorem ratMod_eq_zero_of_padicValuation_lt_one {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : Rat.padicValuation p q < 1) : ratMod p q = 0 := by
  have hden : ¬ p ∣ q.den := Rat.padicValuation_le_one_iff.mp hq.le
  rw [ratMod_eq_zero_iff hden, ← Int.padicValuation_lt_one_iff, ← Rat.padicValuation_cast]
  have hden_val : Rat.padicValuation p (q.den : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
      Int.natCast_dvd_natCast]; exact hden
  rwa [← Rat.mul_den_eq_num q, map_mul, hden_val, mul_one]

/-- Two `p`-integral rationals whose difference has `p`-adic valuation `< 1` have the same
reduction modulo `p`. -/
theorem ratMod_eq_of_padicValuation_sub_lt_one {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) (hsub : Rat.padicValuation p (x - y) < 1) :
    ratMod p x = ratMod p y :=
  sub_eq_zero.mp (by rw [← ratMod_sub hx hy]; exact ratMod_eq_zero_of_padicValuation_lt_one hsub)

end RatMod

/-! ### 3. von Staudt–Clausen Denominator Integrality and `bernoulliMod` -/

section VonStaudtIntegrality

/-- **Exact von Staudt–Clausen denominator criterion**: for any prime `p` and `k ≥ 1`, `p` divides
the denominator of `B_{2k}` if and only if `(p - 1) ∣ 2k`. -/
theorem dvd_den_bernoulli_even_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ∣ (bernoulli (2 * k)).den ↔ (p - 1) ∣ 2 * k := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hdvd => by_contra fun hnot => ?_, fun hpk => Bernoulli.dvd_den_bernoulli hk hpk⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set S : ℚ := ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), (1 : ℚ) / q
  have hS_int : ¬ p ∣ S.den := by
    refine not_dvd_den_sum _ _ fun q hq => ?_
    have hq' := (mem_filter.mp hq).2
    have hqp : q ≠ p := fun h => hnot (h ▸ hq'.2)
    rw [show ((1 : ℚ) / q).den = q by simp [hq'.1.ne_zero]]
    exact fun hpdvd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq'.1).mp hpdvd).symm
  have hB : bernoulli (2 * k) = (z : ℚ) - S := by linarith [hz]
  exact not_dvd_den_sub (by simp [hp.ne_one]) hS_int (hB ▸ hdvd)

/-- For an odd prime `p` and any natural number `m` such that `(p - 1) ∤ m` (or `m = 0`), `p` does
not divide the denominator of `B_m`. -/
theorem not_dvd_den_bernoulli_of_not_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m = 0 ∨ ¬ (p - 1) ∣ m) : ¬ p ∣ (bernoulli m).den := by
  rcases hm with rfl | hndvd
  · simp [hp.ne_one]
  · rcases eq_or_ne m 1 with rfl | hm1
    · rw [show (bernoulli 1).den = 2 by norm_num]
      exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
      · have hk2 : m = 2 * k := by omega
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0'] at hk2
          exact hndvd (by simp [hk2])
        rw [hk2] at hndvd ⊢; exact mt (dvd_den_bernoulli_even_iff hp hkpos).mp hndvd
      · rw [bernoulli_eq_zero_of_odd hodd (by rcases hodd with ⟨r, rfl⟩; omega)]; simp [hp.ne_one]

/-- Every Bernoulli number `B_m` with `m ≤ p - 2` is `p`-integral for an odd prime `p`. -/
theorem not_dvd_den_bernoulli_of_le {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m ≤ p - 2) :
    ¬ p ∣ (bernoulli m).den := by
  refine not_dvd_den_bernoulli_of_not_dvd hp hp2 ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl rfl
  · have := hp.two_le; exact Or.inr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (by omega))

/-- Integer-cast version of `not_dvd_den_bernoulli_of_le`: `(p : ℤ) ∤ (bernoulli m).den` for
`m ≤ p - 2`. -/
theorem not_dvd_den_bernoulli_int_of_le {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m ≤ p - 2) :
    ¬ (p : ℤ) ∣ ((bernoulli m).den : ℤ) :=
  Int.natCast_dvd_natCast.not.mpr (not_dvd_den_bernoulli_of_le hp hp2 hm)

/-- Canonical reduction `bernoulliMod p m ∈ ZMod p` of the `m`-th Bernoulli number `B_m` modulo
`p`. Well-defined as a ring-homomorphic reduction whenever `p ∤ (bernoulli m).den`. -/
@[expose] def bernoulliMod (p m : ℕ) : ZMod p :=
  ratMod p (bernoulli m)

/-- For an odd prime `p` and index `m` with `m = 0 ∨ ¬ (p - 1) ∣ m`, `bernoulliMod p m = 0` iff
`(p : ℤ) ∣ (bernoulli m).num`. -/
theorem bernoulliMod_eq_zero_iff_dvd_num {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : m = 0 ∨ ¬ (p - 1) ∣ m) :
    bernoulliMod p m = 0 ↔ (p : ℤ) ∣ (bernoulli m).num :=
  ratMod_eq_zero_iff (not_dvd_den_bernoulli_of_not_dvd Fact.out hp2 hm)

/-- In the Kummer range `2 ≤ 2k ≤ p - 3`, `bernoulliMod p (2 * k) = 0` iff
`(p : ℤ) ∣ (bernoulli (2 * k)).num`. -/
theorem bernoulliMod_even_eq_zero_iff_dvd_num {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) :
    bernoulliMod p (2 * k) = 0 ↔ (p : ℤ) ∣ (bernoulli (2 * k)).num := by
  have := (Fact.out : p.Prime).two_le
  exact bernoulliMod_eq_zero_iff_dvd_num hp2
    (Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))

/-- Odd Bernoulli numbers of index `m > 1` reduce to `0` modulo every `p`. -/
theorem bernoulliMod_eq_zero_of_odd {p m : ℕ} (hodd : Odd m) (hm : 1 < m) :
    bernoulliMod p m = 0 := by
  simp [bernoulliMod, bernoulli_eq_zero_of_odd hodd hm]

end VonStaudtIntegrality

/-! ### 4. Bernoulli Regularity and the Irregularity Index -/

section Regularity

/-- **Kummer's Bernoulli regularity predicate**: an odd prime `p` is *Bernoulli regular* if for
every `k` with `1 ≤ k` and `2k ≤ p - 3`, the Bernoulli number `B_{2k}` has `p`-integral
denominator (`p ∤ B_{2k}.den`) and numerator indivisible by `p` (`(p : ℤ) ∤ B_{2k}.num`). -/
@[expose] def IsBernoulliRegular (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ p - 3 →
      ¬ p ∣ (bernoulli (2 * k)).den ∧ ¬ (p : ℤ) ∣ (bernoulli (2 * k)).num

/-- The finite set of irregular indices `k ∈ {1, ..., (p - 3) / 2}` for which
`(p : ℤ) ∣ (bernoulli (2 * k)).num`. -/
@[expose] def irregularIndices (p : ℕ) : Finset ℕ :=
  (Icc 1 ((p - 3) / 2)).filter (fun k => (p : ℤ) ∣ (bernoulli (2 * k)).num)

/-- The **irregularity index** `i(p)` of `p`: the number of irregular pairs `(p, 2k)` with
`2 ≤ 2k ≤ p - 3` and `(p : ℤ) ∣ (bernoulli (2 * k)).num`. -/
@[expose] def irregularityIndex (p : ℕ) : ℕ :=
  (irregularIndices p).card

/-- Membership characterization for `irregularIndices p` when `p` is an odd prime. -/
theorem mem_irregularIndices_iff {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    k ∈ irregularIndices p ↔ 1 ≤ k ∧ 2 * k ≤ p - 3 ∧ (p : ℤ) ∣ (bernoulli (2 * k)).num := by
  obtain ⟨t, _ht⟩ := hp.odd_of_ne_two hp2; have := hp.two_le
  simp only [irregularIndices, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨h1, _h2⟩, hd⟩ => ⟨h1, by omega, hd⟩, fun ⟨h1, _h2, hd⟩ => ⟨⟨h1, by omega⟩, hd⟩⟩

/-- Simplified characterization of `IsBernoulliRegular p` for an odd prime `p`. -/
theorem isBernoulliRegular_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsBernoulliRegular p ↔
      ∀ k : ℕ, 1 ≤ k → 2 * k ≤ p - 3 → ¬ (p : ℤ) ∣ (bernoulli (2 * k)).num :=
  ⟨fun h k hk1 hkp => (h.2.2 k hk1 hkp).2, fun h =>
    ⟨hp, hp2, fun k hk1 hkp => ⟨not_dvd_den_bernoulli_of_le hp hp2 (by omega), h k hk1 hkp⟩⟩⟩

/-- Characterization of `IsBernoulliRegular p` via `bernoulliMod p (2 * k) ≠ 0`. -/
theorem isBernoulliRegular_iff_bernoulliMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsBernoulliRegular p ↔
      ∀ k : ℕ, 1 ≤ k → 2 * k ≤ p - 3 → bernoulliMod p (2 * k) ≠ 0 := by
  rw [isBernoulliRegular_iff Fact.out hp2]
  refine forall_congr' fun k => forall_congr' fun hk1 => forall_congr' fun hkp => ?_
  rw [ne_eq, bernoulliMod_even_eq_zero_iff_dvd_num hp2 hk1 hkp]

/-- An odd prime `p` is Bernoulli regular if and only if its irregularity index is `0`. -/
theorem isBernoulliRegular_iff_irregularityIndex_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsBernoulliRegular p ↔ irregularityIndex p = 0 := by
  rw [isBernoulliRegular_iff hp hp2, irregularityIndex, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h k hk => by rw [mem_irregularIndices_iff hp hp2] at hk; exact h k hk.1 hk.2.1 hk.2.2,
    fun h k hk1 hkp hd => h k ((mem_irregularIndices_iff hp hp2).mpr ⟨hk1, hkp, hd⟩)⟩

/-- Trivial upper bound `irregularityIndex p ≤ (p - 3) / 2`. -/
theorem irregularityIndex_le (p : ℕ) : irregularityIndex p ≤ (p - 3) / 2 :=
  (card_filter_le _ _).trans (by simp)

end Regularity

/-! ### 5. High-Order `p`-Adic Faulhaber Approximation, Voronoi, Adams, and Kummer Congruences -/

section VoronoiKummer

private lemma factorization_lt_self {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    n.factorization p < n := by
  have h1 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
  have h2 : n.factorization p < p ^ (n.factorization p) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  omega

private lemma factorization_le_sub_two {p j : ℕ} (hp5 : 5 ≤ p) (hj : 2 ≤ j) :
    j.factorization p ≤ j - 2 := by
  have hpow : j < p ^ (j - 1) := by
    induction hj with
    | refl => simpa using (show 2 < p by omega)
    | @step m hm ih =>
      have hm2 : 2 ≤ m := hm
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
      have hpow_ge : 1 ≤ p ^ (m - 1) := Nat.one_le_pow (m - 1) p (by omega)
      nlinarith [hpow_ge]
  by_contra hlt
  have hdvd : p ^ (j - 1) ∣ j := (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd j p)
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hpow)

private lemma padicValuation_bernoulli_le_exp_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : ℕ) :
    Rat.padicValuation p (bernoulli i) ≤ WithZero.exp 1 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases eq_or_ne i 1 with rfl | hi1
    · have hle : Rat.padicValuation p (bernoulli 1) ≤ 1 := by
        rw [Rat.padicValuation_le_one_iff, show (bernoulli 1).den = 2 by norm_num]
        exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
      exact hle.trans (by simp)
    · rcases Nat.even_or_odd i with ⟨j, hj⟩ | hodd
      · rw [show i = 2 * j by omega]
        by_cases hdiv : (p - 1) ∣ 2 * j
        · exact le_of_eq (Bernoulli.padicValuation_bernoulli (by omega) hdiv)
        · exact (Rat.padicValuation_le_one_iff.mpr
            (not_dvd_den_bernoulli_of_not_dvd Fact.out hp2 (Or.inr hdiv))).trans (by simp)
      · rw [bernoulli_eq_zero_of_odd hodd (by rcases hodd with ⟨r, rfl⟩; omega), map_zero]
        exact _root_.zero_le

private lemma padicValuation_natCast {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    Rat.padicValuation p (n : ℚ) = WithZero.exp (-(n.factorization p : ℤ)) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    hn', ↓reduceIte, padicValRat.of_nat, Nat.factorization_def n Fact.out]

private lemma padicValuation_prime_pow_div {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) :
    Rat.padicValuation p ((p : ℚ) ^ a / (b : ℚ)) =
      WithZero.exp ((b.factorization p : ℤ) - (a : ℤ)) := by
  rw [map_div₀, map_pow, Rat.padicValuation_self, padicValuation_natCast hb,
    ← WithZero.exp_nsmul, ← WithZero.exp_sub]
  congr 1; simp only [nsmul_eq_mul]; ring

private lemma choose_succ_div_eq {m i : ℕ} (hi : i ≤ m) :
    ((m + 1).choose i : ℚ) / (m + 1 : ℚ) = (m.choose i : ℚ) / ((m + 1 - i : ℕ) : ℚ) := by
  rw [div_eq_div_iff (by positivity) (Nat.cast_ne_zero.mpr (by omega))]
  exact_mod_cast (Nat.choose_mul_succ_eq m i).symm

private lemma faulhaber_Ico_sub (n : ℕ) {m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) :
    (∑ a ∈ Ico 1 n, (a : ℚ) ^ m) - (n : ℚ) * bernoulli m =
      ∑ i ∈ range m, bernoulli i * (m.choose i : ℚ) *
        (n : ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ) := by
  have hrange : (∑ a ∈ Ico 1 n, (a : ℚ) ^ m) = ∑ a ∈ range n, (a : ℚ) ^ m := by
    rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]; simp [zero_pow (by omega : m ≠ 0)]
  rw [hrange, sum_range_pow n m, sum_range_succ, Nat.choose_succ_self_right]
  simp only [show m + 1 - m = 1 by omega, pow_one]
  have hlast : bernoulli m * ((m + 1 : ℕ) : ℚ) * (n : ℚ) / (m + 1 : ℚ) = (n : ℚ) * bernoulli m := by
    have : (m + 1 : ℚ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [hlast, add_sub_cancel_right]
  refine sum_congr rfl fun i hi => ?_
  have hch := choose_succ_div_eq (le_of_lt (mem_range.mp hi))
  calc
    bernoulli i * ((m + 1).choose i : ℚ) * (n : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ)
        = bernoulli i * (((m + 1).choose i : ℚ) / (m + 1 : ℚ)) * (n : ℚ) ^ (m + 1 - i) := by ring
    _ = bernoulli i * (m.choose i : ℚ) * (n : ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ) := by
        rw [hch]; ring

/-- High-order `p`-adic Faulhaber approximation at `n = p ^ r` for `p ≥ 5` and even `m = 2k ≥ 2`. -/
private lemma padicValuation_faulhaber_pow_div_sub_lt_one {p k r : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hr : (2 * k).factorization p + 2 ≤ r) :
    Rat.padicValuation p
      ((∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k)) / ((p : ℚ) ^ r * ((2 * k : ℕ) : ℚ)) -
        bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) < 1 := by
  have hp : p.Prime := Fact.out
  set m : ℕ := 2 * k
  have hpr_ne : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff :
      (∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ m) / ((p : ℚ) ^ r * (m : ℚ)) - bernoulli m / (m : ℚ) =
      ∑ i ∈ range m, bernoulli i * (m.choose i : ℚ) *
        ((p : ℚ) ^ (r * (m - i)) / (((m + 1 - i) * m : ℕ) : ℚ)) := by
    have h1 : (∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ m) / ((p : ℚ) ^ r * (m : ℚ)) - bernoulli m / (m : ℚ) =
        ((∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ m) - ((p ^ r : ℕ) : ℚ) * bernoulli m) /
          ((p : ℚ) ^ r * (m : ℚ)) := by rw [Nat.cast_pow]; field_simp [hpr_ne, hm_q]
    rw [h1, faulhaber_Ico_sub (p ^ r) (pow_pos hp.pos r) (by omega : 1 ≤ m), Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    have him : i < m := mem_range.mp hi
    have hmul_cast : (((m + 1 - i) * m : ℕ) : ℚ) = ((m + 1 - i : ℕ) : ℚ) * (m : ℚ) :=
      Nat.cast_mul _ _
    rw [Nat.cast_pow, hmul_cast, ← pow_mul,
      show r * (m + 1 - i) = r * (m - i) + r by
        rw [show m + 1 - i = (m - i) + 1 by omega, mul_add, mul_one], pow_add]
    field_simp [hpr_ne, hm_q]
  rw [hdiff]
  refine (Rat.padicValuation p).map_sum_lt (by simp) fun i hi => ?_
  have him : i < m := mem_range.mp hi
  set d : ℕ := m - i
  rw [show m + 1 - i = d + 1 by omega]
  have hrd : r * d = d * (r - 1) + d := by
    have hr1 : (r - 1) + 1 = r := by omega
    calc r * d = d * ((r - 1) + 1) := by rw [mul_comm, hr1]
      _ = d * (r - 1) + d := by rw [mul_add, mul_one]
  rcases i with _ | _ | i'
  · simp only [bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
    rw [padicValuation_prime_pow_div (by positivity : (d + 1) * m ≠ 0)]
    refine WithZero.exp_lt_exp.mpr ?_
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hv1 : (d + 1).factorization p < d + 1 := factorization_lt_self hp (by omega)
    have hmul : 2 * (r - 1) ≤ d * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
    omega
  · rw [show d + 1 = m by omega, Nat.choose_one_right, bernoulli_one]
    have hsimp : (-1 / 2 : ℚ) * (m : ℚ) * ((p : ℚ) ^ (r * d) / ((m * m : ℕ) : ℚ)) =
        -((p : ℚ) ^ (r * d) / ((2 * m : ℕ) : ℚ)) := by
      have hm2 : ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) := by push_cast; rfl
      have hmm : ((m * m : ℕ) : ℚ) = (m : ℚ) * (m : ℚ) := Nat.cast_mul m m
      rw [hm2, hmm]; field_simp [hm_q]
    rw [hsimp, Valuation.map_neg, padicValuation_prime_pow_div (by omega : 2 * m ≠ 0)]
    refine WithZero.exp_lt_exp.mpr ?_
    rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt (by omega : 2 < p), zero_add]
    have : r ≤ r * d := Nat.le_mul_of_pos_right r (by omega)
    omega
  · rcases Nat.even_or_odd (i' + 2) with ⟨j, hj⟩ | hodd
    · have hB := padicValuation_bernoulli_le_exp_one (p := p) (by omega) (i' + 2)
      have hch : Rat.padicValuation p ((m.choose (i' + 2) : ℕ) : ℚ) ≤ 1 := by
        rw [Rat.padicValuation_le_one_iff]; simp [hp.ne_one]
      rw [map_mul, map_mul, padicValuation_prime_pow_div (by positivity : (d + 1) * m ≠ 0)]
      have hprod : Rat.padicValuation p (bernoulli (i' + 2)) *
          Rat.padicValuation p ((m.choose (i' + 2) : ℕ) : ℚ) *
          WithZero.exp ((((d + 1) * m).factorization p : ℤ) - ((r * d : ℕ) : ℤ)) ≤
          WithZero.exp (1 + ((((d + 1) * m).factorization p : ℤ) - ((r * d : ℕ) : ℤ))) := by
        rw [WithZero.exp_add]
        exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul' hB hch) _root_.zero_le
      refine hprod.trans_lt (WithZero.exp_lt_exp.mpr ?_)
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hv1 : (d + 1).factorization p ≤ d - 1 := by
        rcases eq_or_ne d 2 with hd2 | hd2
        · rw [hd2, Nat.factorization_eq_zero_of_lt (by omega)]; omega
        · exact (factorization_le_sub_two hp5 (by omega : 2 ≤ d + 1)).trans (by omega)
      have hmul : 2 * (r - 1) ≤ d * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
      omega
    · rw [bernoulli_eq_zero_of_odd hodd (by omega)]; simp

/-- **Level-1 Faulhaber `p`-adic congruence**: for any odd prime `p` and `1 ≤ m ≤ p - 2`,
`((∑_{a=1}^{p-1} a^m) / p : ℚ) - B_m` has `p`-adic valuation `< 1` (lies in `p · ℤ_{(p)}`). -/
theorem padicValuation_faulhaber_level_one_sub_lt_one {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm1 : 1 ≤ m) (hmp : m ≤ p - 2) :
    Rat.padicValuation p
      ((∑ a ∈ Ico 1 p, (a : ℚ) ^ m) / (p : ℚ) - bernoulli m) < 1 := by
  have hp : p.Prime := Fact.out
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdiff :
      (∑ a ∈ Ico 1 p, (a : ℚ) ^ m) / (p : ℚ) - bernoulli m =
      ∑ i ∈ range m, bernoulli i * (m.choose i : ℚ) *
        ((p : ℚ) ^ (m - i) / ((m + 1 - i : ℕ) : ℚ)) := by
    have h1 : (∑ a ∈ Ico 1 p, (a : ℚ) ^ m) / (p : ℚ) - bernoulli m =
        ((∑ a ∈ Ico 1 p, (a : ℚ) ^ m) - (p : ℚ) * bernoulli m) / (p : ℚ) := by field_simp [hp_q]
    rw [h1, faulhaber_Ico_sub p hp.pos hm1, Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    have him : i < m := mem_range.mp hi
    rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; field_simp [hp_q]
  rw [hdiff]
  refine (Rat.padicValuation p).map_sum_lt (by simp) fun i hi => ?_
  have him : i < m := mem_range.mp hi
  have hB : Rat.padicValuation p (bernoulli i) ≤ 1 :=
    Rat.padicValuation_le_one_iff.mpr (not_dvd_den_bernoulli_of_le hp hp2 (by omega))
  have hch : Rat.padicValuation p ((m.choose i : ℕ) : ℚ) ≤ 1 := by
    rw [Rat.padicValuation_le_one_iff]; simp [hp.ne_one]
  rw [map_mul, map_mul, padicValuation_prime_pow_div (by omega : m + 1 - i ≠ 0)]
  have hprod : Rat.padicValuation p (bernoulli i) * Rat.padicValuation p ((m.choose i : ℕ) : ℚ) ≤
      1 := by simpa using mul_le_mul' hB hch
  refine (mul_le_mul_of_nonneg_right hprod _root_.zero_le).trans_lt ?_
  rw [one_mul, Nat.factorization_eq_zero_of_lt (by omega : m + 1 - i < p)]
  exact WithZero.exp_lt_exp.mpr (by omega)

/-- **Faulhaber / Bernoulli congruence modulo `p`**: for an odd prime `p` and `1 ≤ m ≤ p - 2`,
the Bernoulli residue `bernoulliMod p m` equals the quotient `(∑_{a=1}^{p-1} a^m) / p` reduced
modulo `p`. -/
theorem faulhaber_bernoulliMod_eq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm1 : 1 ≤ m) (hmp : m ≤ p - 2) :
    bernoulliMod p m = (((∑ a ∈ Ico 1 p, a ^ m) / p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out; have := hp.two_le
  have hdvd : p ∣ ∑ a ∈ Ico 1 p, a ^ m :=
    dvd_sum_pow_Ico_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hq_eq : (((∑ a ∈ Ico 1 p, a ^ m) / p : ℕ) : ℚ) =
      (∑ a ∈ Ico 1 p, (a : ℚ) ^ m) / (p : ℚ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hp.ne_zero)]; push_cast; rfl
  have hlt := padicValuation_faulhaber_level_one_sub_lt_one hp2 hm1 hmp
  rw [← hq_eq] at hlt
  have hden : ¬ p ∣ (((∑ a ∈ Ico 1 p, a ^ m) / p : ℕ) : ℚ).den := by simp [hp.ne_one]
  simpa [bernoulliMod] using (ratMod_eq_of_padicValuation_sub_lt_one hden
    (not_dvd_den_bernoulli_of_le hp hp2 hmp) hlt).symm

/-- **Power-sum divisibility criterion for Bernoulli regularity**: for an odd prime `p` and
`2 ≤ 2k ≤ p - 3`, `p` divides the numerator of `B_{2k}` if and only if
`p ^ 2 ∣ ∑_{a=1}^{p-1} a^{2k}`. -/
theorem dvd_num_bernoulli_iff_sq_dvd_sum_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) :
    (p : ℤ) ∣ (bernoulli (2 * k)).num ↔ p ^ 2 ∣ ∑ a ∈ Ico 1 p, a ^ (2 * k) := by
  have : Fact p.Prime := ⟨hp⟩; have := hp.two_le
  have hdvd1 : p ∣ ∑ a ∈ Ico 1 p, a ^ (2 * k) :=
    dvd_sum_pow_Ico_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [← bernoulliMod_even_eq_zero_iff_dvd_num hp2 hk1 hkp,
    faulhaber_bernoulliMod_eq hp2 (by omega) (by omega), ZMod.natCast_eq_zero_iff]
  refine ⟨fun ⟨q, hq⟩ => ⟨q, ?_⟩, fun ⟨q, hq⟩ => ⟨q, ?_⟩⟩
  · have hmul := Nat.mul_div_cancel' hdvd1; rw [hq] at hmul; rw [pow_two, mul_assoc, hmul]
  · rw [hq, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]

private lemma sum_Ico_mod_mul_eq {M g : ℕ} (hM : 0 < M) (hg : Nat.Coprime g M) (f : ℕ → ℕ) :
    (∑ a ∈ Ico 1 M, f (g * a % M)) = ∑ a ∈ Ico 1 M, f a := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime g hg
  let gi : ℕ := ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val
  have hgi_cop : Nat.Coprime gi M :=
    (ZMod.isUnit_iff_coprime gi M).mp (by rw [ZMod.natCast_zmod_val]; exact (u⁻¹).isUnit)
  have hmem : ∀ {c : ℕ}, Nat.Coprime c M → ∀ a ∈ Ico 1 M, c * a % M ∈ Ico 1 M := fun hc a ha =>
    mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1
      (mem_Ico.mp ha).2 (hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)), Nat.mod_lt _ hM⟩
  refine Finset.sum_bij' (fun a _ => g * a % M) (fun b _ => gi * b % M) (hmem hg) (hmem hgi_cop)
    (fun a ha => by
      have hcast : ((gi * (g * a % M) % M : ℕ) : ZMod M) = (a : ZMod M) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_mul,
          ← ZMod.coe_unitOfCoprime g hg, ← mul_assoc]
        change ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (u : ZMod M) * (a : ZMod M) = (a : ZMod M)
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_cast_of_lt (Nat.mod_lt _ hM), ZMod.val_cast_of_lt (mem_Ico.mp ha).2] at hval)
    (fun b hb => by
      have hcast : ((g * (gi * b % M) % M : ℕ) : ZMod M) = (b : ZMod M) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
          ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime g hg, ← mul_assoc]
        change (u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (b : ZMod M) = (b : ZMod M)
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_cast_of_lt (Nat.mod_lt _ hM), ZMod.val_cast_of_lt (mem_Ico.mp hb).2] at hval)
    (fun _ _ => rfl)

private lemma add_pow_sub_linear {R : Type*} [CommRing R] (x y : R) {m : ℕ} (hm : 2 ≤ m) :
    (x + y) ^ m - x ^ m - (m : R) * y * x ^ (m - 1) =
      ∑ j ∈ Ico 2 (m + 1), (m.choose j : R) * y ^ j * x ^ (m - j) := by
  rw [add_comm x y, add_pow, range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right]
  rw [sum_congr rfl fun j _ => show y ^ j * x ^ (m - j) * (m.choose j : R) =
    (m.choose j : R) * y ^ j * x ^ (m - j) by ring]
  ring

private lemma padicValuation_binom_tail_lt_one {p m r ra q : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hm : 2 ≤ m) (hr : m.factorization p + 2 ≤ r) :
    Rat.padicValuation p
      (((ra + p ^ r * q : ℚ) ^ m - (ra : ℚ) ^ m -
          (m : ℚ) * ((p : ℚ) ^ r * (q : ℚ)) * (ra : ℚ) ^ (m - 1)) /
        ((p : ℚ) ^ r * (m : ℚ))) < 1 := by
  have hp : p.Prime := Fact.out
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpr_ne : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [show (ra + (p : ℚ) ^ r * q) = (ra : ℚ) + ((p : ℚ) ^ r * (q : ℚ)) by ring,
    add_pow_sub_linear (ra : ℚ) ((p : ℚ) ^ r * (q : ℚ)) hm, Finset.sum_div]
  refine (Rat.padicValuation p).map_sum_lt (by simp) fun j hj => ?_
  have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
  have hch_eq : (m.choose j : ℚ) / (m : ℚ) = ((m - 1).choose (j - 1) : ℚ) / (j : ℚ) := by
    rw [div_eq_div_iff hm_q (Nat.cast_ne_zero.mpr (by omega : j ≠ 0))]
    have h1 := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
    rw [show m - 1 + 1 = m by omega, show j - 1 + 1 = j by omega] at h1
    exact_mod_cast (by linarith : m.choose j * j = (m - 1).choose (j - 1) * m)
  have hterm :
      (m.choose j : ℚ) * ((p : ℚ) ^ r * (q : ℚ)) ^ j * (ra : ℚ) ^ (m - j) /
        ((p : ℚ) ^ r * (m : ℚ)) =
      (((m - 1).choose (j - 1) * q ^ j * ra ^ (m - j) : ℕ) : ℚ) *
        ((p : ℚ) ^ (r * (j - 1)) / (j : ℚ)) := by
    have hrj : r * j = r * (j - 1) + r := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this]; rw [mul_add, mul_one]
    rw [mul_pow, ← pow_mul, hrj, pow_add]; simp only [Nat.cast_mul, Nat.cast_pow]
    calc
      (m.choose j : ℚ) * ((p : ℚ) ^ (r * (j - 1)) * (p : ℚ) ^ r * (q : ℚ) ^ j) *
          (ra : ℚ) ^ (m - j) / ((p : ℚ) ^ r * (m : ℚ))
          = ((m.choose j : ℚ) / (m : ℚ)) * (p : ℚ) ^ (r * (j - 1)) *
              (q : ℚ) ^ j * (ra : ℚ) ^ (m - j) := by field_simp [hpr_ne, hm_q]
      _ = ((m - 1).choose (j - 1) : ℚ) * (q : ℚ) ^ j * (ra : ℚ) ^ (m - j) *
            ((p : ℚ) ^ (r * (j - 1)) / (j : ℚ)) := by rw [hch_eq]; ring
  rw [hterm, map_mul, padicValuation_prime_pow_div (by omega : j ≠ 0)]
  have hint : Rat.padicValuation p
      (((m - 1).choose (j - 1) * q ^ j * ra ^ (m - j) : ℕ) : ℚ) ≤ 1 := by
    rw [Rat.padicValuation_le_one_iff, Rat.den_natCast]; exact hp.not_dvd_one
  refine (mul_le_mul_of_nonneg_right hint _root_.zero_le).trans_lt ?_
  rw [one_mul]
  refine WithZero.exp_lt_exp.mpr ?_
  have hfac := factorization_le_sub_two hp5 hj2
  have hmul : 2 * (j - 1) ≤ r * (j - 1) := Nat.mul_le_mul_right (j - 1) (by omega)
  omega

private lemma voronoi_sum_ident {R : Type*} [CommRing R] {M g m : ℕ}
    (hbij : (∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : R) ^ m) = ∑ a ∈ Ico 1 M, (a : R) ^ m) :
    ((g : R) ^ m - 1) * (∑ a ∈ Ico 1 M, (a : R) ^ m) -
      (m : R) * (M : R) *
        ∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : R) ^ (m - 1) * ((g * a / M : ℕ) : R) =
    ∑ a ∈ Ico 1 M,
      ((((g * a % M : ℕ) : R) + (M : R) * ((g * a / M : ℕ) : R)) ^ m -
        ((g * a % M : ℕ) : R) ^ m -
        (m : R) * ((M : R) * ((g * a / M : ℕ) : R)) * ((g * a % M : ℕ) : R) ^ (m - 1)) := by
  have hdiv : ∀ a : ℕ,
      ((g * a % M : ℕ) : R) + (M : R) * ((g * a / M : ℕ) : R) = (g : R) * (a : R) := fun a => by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (Nat.cast (R := R)) (Nat.mod_add_div (g * a) M)
  simp_rw [hdiv, mul_pow, Finset.sum_sub_distrib, ← Finset.mul_sum, hbij]
  have hmid : (∑ a ∈ Ico 1 M,
      (m : R) * ((M : R) * ((g * a / M : ℕ) : R)) * ((g * a % M : ℕ) : R) ^ (m - 1)) =
      (m : R) * (M : R) *
        ∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : R) ^ (m - 1) * ((g * a / M : ℕ) : R) := by
    rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hmid]; ring

/-- High-order Voronoi quotient-sum congruence at level `p ^ r`. -/
private lemma padicValuation_voronoi_pow_sub_lt_one {p k r g : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hr : (2 * k).factorization p + 2 ≤ r) (hg : ¬ p ∣ g) :
    Rat.padicValuation p
      ((((g : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ))) -
        (g : ℚ) ^ (2 * k - 1) *
          ∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k - 1) * ((g * a / p ^ r : ℕ) : ℚ)) < 1 := by
  have hp : p.Prime := Fact.out
  set m : ℕ := 2 * k; set M : ℕ := p ^ r
  have hM_pos : 0 < M := pow_pos hp.pos r
  have hM_q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_cop : Nat.Coprime g M := ((hp.coprime_iff_not_dvd.mpr hg).symm).pow_right r
  have hstep1 : Rat.padicValuation p
      (((g : ℚ) ^ m - 1) * ((∑ a ∈ Ico 1 M, (a : ℚ) ^ m) / ((M : ℚ) * (m : ℚ))) -
        ((g : ℚ) ^ m - 1) * (bernoulli m / (m : ℚ))) < 1 := by
    rw [← mul_sub, map_mul]
    have hgm : Rat.padicValuation p ((g : ℚ) ^ m - 1) ≤ 1 := by
      rw [show ((g : ℚ) ^ m - 1) = ((((g : ℤ) ^ m - 1) : ℤ) : ℚ) by push_cast; rfl,
        Rat.padicValuation_cast]; exact Int.padicValuation_le_one p _
    have hf : Rat.padicValuation p
        ((∑ a ∈ Ico 1 M, (a : ℚ) ^ m) / ((M : ℚ) * (m : ℚ)) - bernoulli m / (m : ℚ)) < 1 := by
      simpa [M, m, Nat.cast_pow] using padicValuation_faulhaber_pow_div_sub_lt_one hp5 hk hr
    exact (mul_le_mul_of_nonneg_right hgm _root_.zero_le).trans_lt (by simpa using hf)
  have hbij_q : (∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : ℚ) ^ m) = ∑ a ∈ Ico 1 M, (a : ℚ) ^ m := by
    exact_mod_cast sum_Ico_mod_mul_eq hM_pos hg_cop (fun x => x ^ m)
  have hstep2 : Rat.padicValuation p
      (((g : ℚ) ^ m - 1) * ((∑ a ∈ Ico 1 M, (a : ℚ) ^ m) / ((M : ℚ) * (m : ℚ))) -
        ∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ)) < 1 := by
    have hdecomp :
        ((g : ℚ) ^ m - 1) * ((∑ a ∈ Ico 1 M, (a : ℚ) ^ m) / ((M : ℚ) * (m : ℚ))) -
          ∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ) =
        ∑ a ∈ Ico 1 M,
          ((((g * a % M : ℕ) : ℚ) + (M : ℚ) * ((g * a / M : ℕ) : ℚ)) ^ m -
              ((g * a % M : ℕ) : ℚ) ^ m -
              (m : ℚ) * ((M : ℚ) * ((g * a / M : ℕ) : ℚ)) * ((g * a % M : ℕ) : ℚ) ^ (m - 1)) /
            ((M : ℚ) * (m : ℚ)) := by
      rw [← Finset.sum_div, ← voronoi_sum_ident hbij_q]; field_simp [hM_q, hm_q]
    rw [hdecomp]
    refine (Rat.padicValuation p).map_sum_lt (by simp) fun a _ => ?_
    simpa [M, Nat.cast_pow] using padicValuation_binom_tail_lt_one (p := p) (m := m) (r := r)
      (ra := g * a % M) (q := g * a / M) hp5 (by omega) hr
  have hstep3 : Rat.padicValuation p
      ((∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ)) -
        (g : ℚ) ^ (m - 1) *
          ∑ a ∈ Ico 1 M, (a : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ)) < 1 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Rat.padicValuation p).map_sum_lt (by simp) fun a _ => ?_
    have hfac :
        ((g * a % M : ℕ) : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ) -
          (g : ℚ) ^ (m - 1) * ((a : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ)) =
        (((((g * a % M : ℕ) : ℤ) ^ (m - 1) - ((g * a : ℕ) : ℤ) ^ (m - 1)) *
          ((g * a / M : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, mul_pow]
      ring
    rw [hfac, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]
    refine dvd_mul_of_dvd_left ?_ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast]
    rw [(ZMod.natCast_eq_natCast_iff _ _ p).mpr
      ((Nat.mod_modEq (g * a) M).of_dvd (dvd_pow_self p (by omega))), sub_self]
  set X1 : ℚ := ((g : ℚ) ^ m - 1) * (bernoulli m / (m : ℚ))
  set X2 : ℚ := ((g : ℚ) ^ m - 1) * ((∑ a ∈ Ico 1 M, (a : ℚ) ^ m) / ((M : ℚ) * (m : ℚ)))
  set X3 : ℚ := ∑ a ∈ Ico 1 M, ((g * a % M : ℕ) : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ)
  set X4 : ℚ := (g : ℚ) ^ (m - 1) * ∑ a ∈ Ico 1 M, (a : ℚ) ^ (m - 1) * ((g * a / M : ℕ) : ℚ)
  change Rat.padicValuation p (X1 - X4) < 1
  rw [show X1 - X4 = -(X2 - X1) + ((X2 - X3) + (X3 - X4)) by ring]
  exact (Rat.padicValuation p).map_add_lt (by rw [Valuation.map_neg]; exact hstep1)
    ((Rat.padicValuation p).map_add_lt hstep2 hstep3)

/-- **Voronoi's congruence modulo `p` (level 1)**: for an odd prime `p`, `1 ≤ k` with
`2k ≤ p - 3`, and `g : ℕ` with `¬ p ∣ g`,
`(g^{2k} - 1) B_{2k} ≡ 2k g^{2k - 1} ∑_{a=1}^{p-1} a^{2k - 1} ⌊g a / p⌋ (mod p)`. -/
theorem voronoi_congruence_mod_p {p k g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) (hg : ¬ p ∣ g) :
    ((g : ZMod p) ^ (2 * k) - 1) * bernoulliMod p (2 * k) =
      ((2 * k : ℕ) : ZMod p) * (g : ZMod p) ^ (2 * k - 1) *
        ∑ a ∈ Ico 1 p, (a : ZMod p) ^ (2 * k - 1) * ((g * a / p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  set m : ℕ := 2 * k
  have hg_cop : Nat.Coprime g p := (hp.coprime_iff_not_dvd.mpr hg).symm
  have hdvd_sum : p ∣ ∑ a ∈ Ico 1 p, a ^ m :=
    dvd_sum_pow_Ico_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hbij : (∑ a ∈ Ico 1 p, ((g * a % p : ℕ) : ℤ) ^ m) = ∑ a ∈ Ico 1 p, (a : ℤ) ^ m := by
    exact_mod_cast sum_Ico_mod_mul_eq hp.pos hg_cop (fun x => x ^ m)
  have hsum_z : (p : ℤ) ^ 2 ∣
      ((g : ℤ) ^ m - 1) * (∑ a ∈ Ico 1 p, (a : ℤ) ^ m) -
        (m : ℤ) * (p : ℤ) *
          ∑ a ∈ Ico 1 p, ((g * a % p : ℕ) : ℤ) ^ (m - 1) * ((g * a / p : ℕ) : ℤ) := by
    rw [voronoi_sum_ident hbij]
    refine Finset.dvd_sum fun a _ => ?_
    rw [add_pow_sub_linear ((g * a % p : ℕ) : ℤ) ((p : ℤ) * ((g * a / p : ℕ) : ℤ)) (by omega)]
    refine Finset.dvd_sum fun j hj => ?_
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow (p : ℤ) (mem_Ico.mp hj).1) _) _) _
  have hS_eq : (∑ a ∈ Ico 1 p, (a : ℤ) ^ m) = (p : ℤ) * (((∑ a ∈ Ico 1 p, a ^ m) / p : ℕ) : ℤ) := by
    have hcast : ((∑ a ∈ Ico 1 p, a ^ m : ℕ) : ℤ) =
        (p : ℤ) * (((∑ a ∈ Ico 1 p, a ^ m) / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd_sum).symm
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  rw [hS_eq, pow_two] at hsum_z
  have hdiv_p : (p : ℤ) ∣
      ((g : ℤ) ^ m - 1) * (((∑ a ∈ Ico 1 p, a ^ m) / p : ℕ) : ℤ) -
        (m : ℤ) * ∑ a ∈ Ico 1 p, ((g * a % p : ℕ) : ℤ) ^ (m - 1) * ((g * a / p : ℕ) : ℤ) := by
    refine (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp ?_
    convert hsum_z using 1; ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv_p
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_natCast,
    Int.cast_sum] at hdiv_p
  rw [sub_eq_zero, ← faulhaber_bernoulliMod_eq hp2 (by omega) (by omega)] at hdiv_p
  rw [hdiv_p, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact sum_congr rfl fun a _ => by rw [ZMod.natCast_mod, Nat.cast_mul, mul_pow]; ring

/-- Stickelberger inverse-power form of Voronoi's congruence: `a^{2k - 1} = (a⁻¹)^{p - 2k}`. -/
theorem voronoi_stickelberger_inv_form {p k g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) (hg : ¬ p ∣ g) :
    ((g : ZMod p) ^ (2 * k) - 1) * bernoulliMod p (2 * k) =
      ((2 * k : ℕ) : ZMod p) * (g : ZMod p) ^ (2 * k - 1) *
        ∑ a ∈ Ico 1 p, ((a : ZMod p)⁻¹) ^ (p - 2 * k) * ((g * a / p : ℕ) : ZMod p) := by
  rw [voronoi_congruence_mod_p hp2 hk1 hkp hg]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  congr 1
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
      ((ZMod.natCast_eq_zero_iff a p).mp h0)
  apply mul_right_cancel₀ (pow_ne_zero (p - 2 * k) ha0)
  rw [← pow_add, show 2 * k - 1 + (p - 2 * k) = p - 1 by omega,
    ZMod.pow_card_sub_one_eq_one ha0, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha0)]

/-- Complementary Voronoi congruence for the dual even index `p - 1 - 2k`. -/
theorem voronoi_congruence_complement {p k g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) (hg : ¬ p ∣ g) :
    ((g : ZMod p) ^ (p - 1 - 2 * k) - 1) * bernoulliMod p (p - 1 - 2 * k) =
      ((p - 1 - 2 * k : ℕ) : ZMod p) * (g : ZMod p) ^ (p - 2 - 2 * k) *
        ∑ a ∈ Ico 1 p, (a : ZMod p) ^ (p - 2 - 2 * k) * ((g * a / p : ℕ) : ZMod p) := by
  obtain ⟨t, ht⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  set k' : ℕ := (p - 1) / 2 - k
  have hv := voronoi_congruence_mod_p (p := p) (k := k') (g := g) hp2 (by omega) (by omega) hg
  rwa [show 2 * k' = p - 1 - 2 * k by omega, show p - 1 - 2 * k - 1 = p - 2 - 2 * k by omega] at hv

/-- Even-exponent parity vanishing of the Voronoi quotient sum:
`∑_{a=1}^{p-1} a^{p - 1 - 2k} ⌊g a / p⌋ = 0` in `ZMod p`. -/
theorem sum_pow_even_mul_div_eq_zero {p k g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) (hg : ¬ p ∣ g) :
    (∑ a ∈ Ico 1 p, (a : ZMod p) ^ (p - 1 - 2 * k) * ((g * a / p : ℕ) : ZMod p)) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  set e : ℕ := p - 1 - 2 * k
  have he_even : Even e := ⟨t - k, by omega⟩
  have hndvd : ¬ (p - 1) ∣ e := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  set S : ZMod p := ∑ a ∈ Ico 1 p, (a : ZMod p) ^ e * ((g * a / p : ℕ) : ZMod p)
  have hinv : S = ∑ a ∈ Ico 1 p,
      ((p - a : ℕ) : ZMod p) ^ e * ((g * (p - a) / p : ℕ) : ZMod p) :=
    Finset.sum_bij' (fun a _ => p - a) (fun a _ => p - a)
      (fun a ha => by rw [mem_Ico] at ha ⊢; omega) (fun a ha => by rw [mem_Ico] at ha ⊢; omega)
      (fun a ha => by rw [mem_Ico] at ha; omega) (fun a ha => by rw [mem_Ico] at ha; omega)
      (fun a ha => by rw [show p - (p - a) = a by have := (mem_Ico.mp ha).2; omega])
  have hstep : S = ((g : ZMod p) - 1) * (∑ a ∈ Ico 1 p, (a : ZMod p) ^ e) - S := by
    conv_lhs => rw [hinv]
    dsimp only [S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (mem_Ico.mp ha).1; have hap : a < p := (mem_Ico.mp ha).2
    have hpow : ((p - a : ℕ) : ZMod p) ^ e = (a : ZMod p) ^ e := by
      rw [Nat.cast_sub (le_of_lt hap), ZMod.natCast_self, zero_sub, he_even.neg_pow]
    have hmod_pos : 0 < g * a % p := Nat.pos_of_ne_zero fun h0 =>
      (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0)).elim hg (Nat.not_dvd_of_pos_of_lt ha1 hap)
    have hmod_pos' : 0 < g * (p - a) % p := Nat.pos_of_ne_zero fun h0 =>
      (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0)).elim hg
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hdiv_refl : g * (p - a) / p + g * a / p + 1 = g := by
      have h1 : g * (p - a) + g * a = g * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hap)]
      have h2 := Nat.div_add_mod (g * a) p; have h3 := Nat.div_add_mod (g * (p - a)) p
      have hlt1 := Nat.mod_lt (g * a) hp.pos; have hlt2 := Nat.mod_lt (g * (p - a)) hp.pos
      have hdvd_r : p ∣ g * (p - a) % p + g * a % p :=
        (Nat.dvd_add_right (dvd_mul_right p (g * (p - a) / p + g * a / p))).mp
          (by rw [show p * (g * (p - a) / p + g * a / p) + (g * (p - a) % p + g * a % p) = g * p
            by linarith]; exact dvd_mul_left p g)
      obtain ⟨c, hc⟩ := hdvd_r; have : c = 1 := by nlinarith
      nlinarith
    have hq_cast : ((g * (p - a) / p : ℕ) : ZMod p) =
        (g : ZMod p) - 1 - ((g * a / p : ℕ) : ZMod p) := by
      have hq_sum : ((g * (p - a) / p : ℕ) : ZMod p) + ((g * a / p : ℕ) : ZMod p) + 1 =
          (g : ZMod p) := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod p)) hdiv_refl
      linear_combination hq_sum
    rw [hpow, hq_cast]; ring
  rw [sum_pow_Ico_zmod_eq_zero hndvd, mul_zero, zero_sub] at hstep
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  exact (mul_eq_zero.mp (show (2 : ZMod p) * S = 0 by linear_combination hstep)).resolve_left h2ne

/-- When `(g : ZMod p) ^ (2 * k) ≠ 1`, `bernoulliMod p (2k)` vanishes iff the Voronoi quotient sum
vanishes modulo `p`. -/
theorem bernoulliMod_eq_zero_iff_voronoi_sum_eq_zero {p k g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hkp : 2 * k ≤ p - 3) (hg : ¬ p ∣ g) (hgn : (g : ZMod p) ^ (2 * k) ≠ 1) :
    bernoulliMod p (2 * k) = 0 ↔
      (∑ a ∈ Ico 1 p, (a : ZMod p) ^ (2 * k - 1) * ((g * a / p : ℕ) : ZMod p)) = 0 := by
  have hvor := voronoi_congruence_mod_p hp2 hk1 hkp hg
  have hgm1 : (g : ZMod p) ^ (2 * k) - 1 ≠ 0 := sub_ne_zero.mpr hgn
  have h2k_ne : ((2 * k : ℕ) : ZMod p) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hcoef_ne : ((2 * k : ℕ) : ZMod p) * (g : ZMod p) ^ (2 * k - 1) ≠ 0 :=
    mul_ne_zero h2k_ne (pow_ne_zero _ (fun h0 => hg ((ZMod.natCast_eq_zero_iff g p).mp h0)))
  exact ⟨fun h0 => (mul_eq_zero.mp (by rw [h0, mul_zero] at hvor; exact hvor.symm)).resolve_left
    hcoef_ne, fun h0 => (mul_eq_zero.mp (by rwa [h0, mul_zero] at hvor)).resolve_left hgm1⟩

private lemma exists_coprime_pow_ne_one {p m : ℕ} [Fact p.Prime] (hm : ¬ (p - 1) ∣ m) :
    ∃ g : ℕ, ¬ p ∣ g ∧ (g : ZMod p) ^ m ≠ 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨(u : ZMod p).val, fun hdvd => u.ne_zero ?_, fun h1 => hm ?_⟩
  · simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  · rw [ZMod.natCast_zmod_val] at h1
    have hord : orderOf u = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
    exact hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))

/-- **Adams' theorem**: for any prime `p ≥ 5` and any even `m = 2k ≥ 2` with `(p - 1) ∤ 2k`,
the rational number `B_{2k} / (2k)` is `p`-integral (`p ∤ (bernoulli (2 * k) / (2 * k)).den`). -/
theorem not_dvd_den_bernoulli_div_self {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 1 ≤ k) (hndvd : ¬ (p - 1) ∣ 2 * k) :
    ¬ p ∣ (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)).den := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg, hgn⟩ := exists_coprime_pow_ne_one (p := p) hndvd
  set r : ℕ := (2 * k).factorization p + 2
  have hvor := padicValuation_voronoi_pow_sub_lt_one (p := p) (k := k) (r := r) (g := g)
    hp5 hk le_rfl hg
  set R : ℚ := (g : ℚ) ^ (2 * k - 1) *
    ∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k - 1) * ((g * a / p ^ r : ℕ) : ℚ)
  have hR_le : Rat.padicValuation p R ≤ 1 := by
    have hnat : R = ((g ^ (2 * k - 1) *
        ∑ a ∈ Ico 1 (p ^ r), a ^ (2 * k - 1) * (g * a / p ^ r) : ℕ) : ℚ) := by
      simp only [R, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
    rw [hnat, Rat.padicValuation_le_one_iff, Rat.den_natCast]; exact hp.not_dvd_one
  have hLHS_le : Rat.padicValuation p
      (((g : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ))) ≤ 1 := by
    rw [show ((g : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) =
      (((g : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) - R) + R by ring]
    exact (Rat.padicValuation p).map_add_le hvor.le hR_le
  have hgm1_val : Rat.padicValuation p ((g : ℚ) ^ (2 * k) - 1) = 1 := by
    have hgm1_int : ((g : ℚ) ^ (2 * k) - 1) = ((((g : ℤ) ^ (2 * k) - 1) : ℤ) : ℚ) := by
      push_cast; rfl
    rw [hgm1_int, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    intro hdvd; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd; exact hgn (sub_eq_zero.mp hdvd)
  rw [map_mul, hgm1_val, one_mul] at hLHS_le
  exact Rat.padicValuation_le_one_iff.mp hLHS_le

/-- Corollary of Adams' theorem: if `p ≥ 5` is prime, `2k ≥ 2`, `(p - 1) ∤ 2k`, and `p ∣ 2k`,
then `(p : ℤ) ∣ (bernoulli (2 * k)).num`. -/
theorem dvd_num_bernoulli_of_dvd_index {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 1 ≤ k) (hndvd : ¬ (p - 1) ∣ 2 * k) (hpk : p ∣ 2 * k) :
    (p : ℤ) ∣ (bernoulli (2 * k)).num := by
  have : Fact p.Prime := ⟨hp⟩
  have hadams := not_dvd_den_bernoulli_div_self hp hp5 hk hndvd
  have hB_int : ¬ p ∣ (bernoulli (2 * k)).den :=
    not_dvd_den_bernoulli_of_not_dvd hp (by omega) (Or.inr hndvd)
  have hprod : bernoulli (2 * k) =
      (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) * ((2 * k : ℕ) : ℚ) := by
    have : ((2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hden2k : ¬ p ∣ (((2 * k : ℕ) : ℚ)).den := by rw [Rat.den_natCast]; exact hp.not_dvd_one
  have hmod : ratMod p (bernoulli (2 * k)) = 0 := by
    rw [hprod, ratMod_mul hadams hden2k, ratMod_natCast,
      (ZMod.natCast_eq_zero_iff (2 * k) p).mpr hpk, mul_zero]
  exact (ratMod_eq_zero_iff hB_int).mp hmod

/-- **Kummer's congruence modulo `p`**: for any prime `p ≥ 5` and even integers
`m₁ = 2k₁ ≥ 2`, `m₂ = 2k₂ ≥ 2` with `(p - 1) ∤ m₁` and `m₁ ≡ m₂ [MOD p - 1]`,
`B_{m₁} / m₁ ≡ B_{m₂} / m₂ (mod p)`. -/
theorem kummer_congruence_bernoulli_div_self {p k₁ k₂ : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hndvd₁ : ¬ (p - 1) ∣ 2 * k₁)
    (hcong : 2 * k₁ ≡ 2 * k₂ [MOD p - 1]) :
    ratMod p (bernoulli (2 * k₁) / ((2 * k₁ : ℕ) : ℚ)) =
      ratMod p (bernoulli (2 * k₂) / ((2 * k₂ : ℕ) : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hndvd₂ : ¬ (p - 1) ∣ 2 * k₂ := fun h => hndvd₁ ((hcong.dvd_iff dvd_rfl).mpr h)
  obtain ⟨g, hg, hgn⟩ := exists_coprime_pow_ne_one (p := p) hndvd₁
  set r : ℕ := max ((2 * k₁).factorization p) ((2 * k₂).factorization p) + 2
  have hvor₁ := padicValuation_voronoi_pow_sub_lt_one (p := p) (k := k₁) (r := r) (g := g)
    hp5 hk₁ (by omega) hg
  have hvor₂ := padicValuation_voronoi_pow_sub_lt_one (p := p) (k := k₂) (r := r) (g := g)
    hp5 hk₂ (by omega) hg
  have hadams₁ := not_dvd_den_bernoulli_div_self hp hp5 hk₁ hndvd₁
  have hadams₂ := not_dvd_den_bernoulli_div_self hp hp5 hk₂ hndvd₂
  have hpow_congr : ∀ (x : ZMod p), x ≠ 0 → ∀ (e₁ e₂ : ℕ), e₁ ≡ e₂ [MOD p - 1] →
      x ^ e₁ = x ^ e₂ := fun x hx e₁ e₂ he => by
    rw [← Nat.div_add_mod e₁ (p - 1), ← Nat.div_add_mod e₂ (p - 1), pow_add, pow_add,
      pow_mul, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_pow, one_mul, one_mul, he]
  have hcong_sub : 2 * k₁ - 1 ≡ 2 * k₂ - 1 [MOD p - 1] :=
    Nat.ModEq.add_right_cancel' 1 (by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k₁),
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * k₂)] using hcong)
  have hg_ne : (g : ZMod p) ≠ 0 := fun h0 => hg ((ZMod.natCast_eq_zero_iff g p).mp h0)
  have hgm_int : ∀ k : ℕ, ¬ p ∣ ((g : ℚ) ^ (2 * k) - 1).den := fun k => by
    rw [show ((g : ℚ) ^ (2 * k) - 1) = ((((g : ℤ) ^ (2 * k) - 1) : ℤ) : ℚ) by push_cast; rfl,
      Rat.den_intCast]; exact hp.not_dvd_one
  have hR_nat : ∀ k : ℕ, (g : ℚ) ^ (2 * k - 1) *
      ∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k - 1) * ((g * a / p ^ r : ℕ) : ℚ) =
      ((g ^ (2 * k - 1) * ∑ a ∈ Ico 1 (p ^ r), a ^ (2 * k - 1) * (g * a / p ^ r) : ℕ) : ℚ) :=
    fun k => by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
  have hR_int : ∀ k : ℕ, ¬ p ∣ ((g : ℚ) ^ (2 * k - 1) *
      ∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k - 1) * ((g * a / p ^ r : ℕ) : ℚ)).den := fun k => by
    rw [hR_nat k, Rat.den_natCast]; exact hp.not_dvd_one
  have hR_eq :
      ratMod p ((g : ℚ) ^ (2 * k₁ - 1) *
        ∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k₁ - 1) * ((g * a / p ^ r : ℕ) : ℚ)) =
      ratMod p ((g : ℚ) ^ (2 * k₂ - 1) *
        ∑ a ∈ Ico 1 (p ^ r), (a : ℚ) ^ (2 * k₂ - 1) * ((g * a / p ^ r : ℕ) : ℚ)) := by
    rw [hR_nat k₁, hR_nat k₂, ratMod_natCast, ratMod_natCast]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
    rw [hpow_congr (g : ZMod p) hg_ne _ _ hcong_sub]; congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases ha0 : (a : ZMod p) = 0
    · rw [ha0, zero_pow (by omega), zero_pow (by omega)]
    · rw [hpow_congr (a : ZMod p) ha0 _ _ hcong_sub]
  have hcoef : ∀ k : ℕ, ratMod p ((g : ℚ) ^ (2 * k) - 1) = (g : ZMod p) ^ (2 * k) - 1 := fun k => by
    rw [show ((g : ℚ) ^ (2 * k) - 1) = ((((g : ℤ) ^ (2 * k) - 1) : ℤ) : ℚ) by push_cast; rfl,
      ratMod_intCast]; push_cast; rfl
  have hL_eq :
      ((g : ZMod p) ^ (2 * k₁) - 1) * ratMod p (bernoulli (2 * k₁) / ((2 * k₁ : ℕ) : ℚ)) =
      ((g : ZMod p) ^ (2 * k₂) - 1) * ratMod p (bernoulli (2 * k₂) / ((2 * k₂ : ℕ) : ℚ)) := by
    rw [← hcoef k₁, ← ratMod_mul (hgm_int k₁) hadams₁,
      ratMod_eq_of_padicValuation_sub_lt_one (not_dvd_den_mul (hgm_int k₁) hadams₁) (hR_int k₁)
        hvor₁, hR_eq,
      ← ratMod_eq_of_padicValuation_sub_lt_one (not_dvd_den_mul (hgm_int k₂) hadams₂) (hR_int k₂)
        hvor₂, ratMod_mul (hgm_int k₂) hadams₂, hcoef k₂]
  rw [hpow_congr (g : ZMod p) hg_ne _ _ hcong] at hL_eq
  have hgn₂ : (g : ZMod p) ^ (2 * k₂) - 1 ≠ 0 := by
    rw [← hpow_congr (g : ZMod p) hg_ne _ _ hcong]; exact sub_ne_zero.mpr hgn
  exact mul_left_cancel₀ hgn₂ hL_eq

/-- Shift-invariance form of Kummer's congruence under `k ↦ k + (p - 1) / 2`. -/
theorem kummer_congruence_shift_half {p k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hndvd : ¬ (p - 1) ∣ 2 * k) :
    ratMod p (bernoulli (2 * (k + (p - 1) / 2)) / ((2 * (k + (p - 1) / 2) : ℕ) : ℚ)) =
      ratMod p (bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)) := by
  obtain ⟨t, ht⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hcong : 2 * k ≡ 2 * (k + (p - 1) / 2) [MOD p - 1] := by
    rw [show 2 * (k + (p - 1) / 2) = 2 * k + (p - 1) by omega, Nat.ModEq]; simp
  exact (kummer_congruence_bernoulli_div_self hp5 hk (by omega) hndvd hcong).symm

end VoronoiKummer

/-! ### 6. Exact Sign, Growth Bound, and Infinitude of Irregular Primes -/

section InfinitudeIrregular

/-- **Exact sign of even Bernoulli numbers**: `(-1)^{k + 1} * B_{2k} > 0` for every `k ≥ 1`. -/
theorem bernoulli_even_sign {k : ℕ} (hk : 1 ≤ k) :
    0 < (-1 : ℚ) ^ (k + 1) * bernoulli (2 * k) := by
  have hge1 : (1 : ℝ) ≤ (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
      (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
    simpa using le_hasSum (hasSum_zeta_nat (k := k) (by omega)) 1 (fun _ _ => by positivity)
  have hpos_r : (0 : ℝ) < (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
    have hlt : (0 : ℝ) < (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by linarith
    have hnum := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < ((2 * k)! : ℝ))).mp hlt
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) *
      Real.pi ^ (2 * k))).mp (by linarith)
  exact_mod_cast hpos_r

private lemma seven_pow_lt_two_mul_factorial {k : ℕ} (hk : 10 ≤ k) :
    7 ^ (2 * k) < 2 * (2 * k - 1)! := by
  induction hk with
  | refl => decide
  | @step m hm ih =>
    have hm10 : 10 ≤ m := hm
    have h1 : 7 ^ (2 * (m + 1)) = 49 * 7 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    have h2 : (2 * (m + 1) - 1)! = (2 * m + 1) * (2 * m) * (2 * m - 1)! := by
      rw [show 2 * (m + 1) - 1 = (2 * m) + 1 by omega, Nat.factorial_succ,
        (Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)).symm]; ring
    rw [h1, h2]
    calc
      49 * 7 ^ (2 * m) < 49 * (2 * (2 * m - 1)!) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (2 * m + 1) * (2 * m) * (2 * (2 * m - 1)!) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 2 * ((2 * m + 1) * (2 * m) * (2 * m - 1)!) := by ring

/-- **Growth bound for Bernoulli numbers**: `1 < |B_{2k} / (2k)|` for every `k ≥ 10`. -/
theorem one_lt_abs_bernoulli_div {k : ℕ} (hk : 10 ≤ k) :
    1 < |bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)| := by
  have hge1 : (1 : ℝ) ≤ (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
      (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
    simpa using le_hasSum (hasSum_zeta_nat (k := k) (by omega)) 1 (fun _ _ => by positivity)
  have h2pi_pow : (2 * Real.pi) ^ (2 * k) < (7 : ℝ) ^ (2 * k) :=
    pow_lt_pow_left₀ (by linarith [Real.pi_lt_d2]) (by positivity) (by omega)
  have hfac_gt : ((7 : ℝ) ^ (2 * k)) < 2 * (((2 * k - 1)! : ℕ) : ℝ) := by
    exact_mod_cast seven_pow_lt_two_mul_factorial hk
  have hfac_eq : ((2 * k)! : ℝ) = ((2 * k : ℕ) : ℝ) * (((2 * k - 1)! : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * k ≠ 0)).symm
  have h2pow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega]
    exact _root_.pow_succ' 2 (2 * k - 1)
  have hrew : (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
      (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) =
      ((2 * Real.pi) ^ (2 * k) / (2 * (((2 * k - 1)! : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
    rw [hfac_eq, mul_pow, h2pow]
    have h1 : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (((2 * k - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hrew] at hge1
  have hratio_lt : (2 * Real.pi) ^ (2 * k) / (2 * (((2 * k - 1)! : ℕ) : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (h2pi_pow.trans hfac_gt)
  have hsign_pos : (0 : ℝ) < (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) :=
    div_pos (by exact_mod_cast bernoulli_even_sign (by omega : 1 ≤ k)) (by positivity)
  have hgt1_r : (1 : ℝ) < |(bernoulli (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)| := by
    have h1 : (1 : ℝ) < (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      by_contra hle; push Not at hle; nlinarith [show (0 : ℝ) ≤ (2 * Real.pi) ^ (2 * k) /
        (2 * (((2 * k - 1)! : ℕ) : ℝ)) by positivity]
    have habs_eq : |(-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)| =
        |(bernoulli (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)| := by
      rw [abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rwa [← habs_eq, abs_of_pos hsign_pos]
  exact_mod_cast hgt1_r

private lemma den_dvd_den_div_nat (q : ℚ) {n : ℕ} (hn : n ≠ 0) :
    q.den ∣ (q / (n : ℚ)).den := by
  have h1 : q = (q / (n : ℚ)) * (n : ℚ) := by
    have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp
  simpa [← h1] using Rat.mul_den_dvd (q / (n : ℚ)) (n : ℚ)

/-- **Carlitz–Kummer infinitude of irregular primes**: for every `N : ℕ`, there exists an odd
prime `p > N` that is not Bernoulli regular. -/
theorem exists_gt_irregular_prime (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≠ 2 ∧ ¬ IsBernoulliRegular p := by
  set M : ℕ := max N 3
  set P : Finset ℕ := (range (M + 1)).filter Nat.Prime
  set L : ℕ := ∏ q ∈ P, (q - 1)
  have hL_pos : 0 < L :=
    Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (mem_filter.mp hq).2.one_lt
  set k : ℕ := 10 * L
  set q : ℚ := bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)
  have hnum_gt : q.den < q.num.natAbs := by
    have hq_gt : 1 < |q| := one_lt_abs_bernoulli_div (by omega)
    have habs : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [← q.num_div_den]
      rw [abs_div, abs_of_pos (a := (q.den : ℚ)) (Nat.cast_pos.mpr q.den_pos),
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, one_lt_div (Nat.cast_pos.mpr q.den_pos)] at hq_gt
    exact_mod_cast hq_gt
  have hnum_ge2 : 2 ≤ q.num.natAbs := by have := q.den_pos; omega
  obtain ⟨p, hp, hp_dvd_nat⟩ := Nat.exists_prime_and_dvd (by omega : q.num.natAbs ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_num : (p : ℤ) ∣ q.num := Int.natCast_dvd.mpr hp_dvd_nat
  have hp_not_dvd_den : ¬ p ∣ q.den := fun hd =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_dvd_nat hd q.reduced
  have hp_sub_not_dvd : ¬ (p - 1) ∣ 2 * k := fun hdiv =>
    hp_not_dvd_den (((dvd_den_bernoulli_even_iff hp (by omega)).mpr hdiv).trans
      (den_dvd_den_div_nat (bernoulli (2 * k)) (n := 2 * k) (by omega)))
  have hp_gt_M : M < p := by
    by_contra hle
    have hp_mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hdvd_L : p - 1 ∣ L := Finset.dvd_prod_of_mem (fun x => x - 1) hp_mem
    exact hp_sub_not_dvd
      (by rw [show 2 * k = 20 * L by omega]; exact dvd_mul_of_dvd_right hdvd_L 20)
  have hp5 : 5 ≤ p := by
    by_contra h4; have hp4 : p = 4 := by omega
    rw [hp4] at hp; exact (by decide : ¬ Nat.Prime 4) hp
  set m : ℕ := (2 * k) % (p - 1)
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have hm_even : Even m := by
    have hpt : p - 1 = 2 * t := by omega
    have hdiv : 2 * (t * ((2 * k) / (p - 1))) + m = 2 * k := by
      rw [← mul_assoc]; simpa [hpt, m] using Nat.div_add_mod (2 * k) (p - 1)
    refine ⟨k - t * ((2 * k) / (p - 1)), ?_⟩
    have hle : t * ((2 * k) / (p - 1)) ≤ k := by omega
    have := Nat.sub_add_cancel hle
    omega
  obtain ⟨j, hj⟩ := hm_even
  have hm_eq : m = 2 * j := by omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hp_sub_not_dvd (Nat.dvd_of_mod_eq_zero h0)
  have hm_lt : m < p - 1 := Nat.mod_lt (2 * k) (by omega)
  have hj1 : 1 ≤ j := by
    have := hm_pos; omega
  have hjp : 2 * j ≤ p - 3 := by omega
  have hmod : 2 * j ≡ 2 * k [MOD p - 1] := by rw [← hm_eq]; exact Nat.mod_modEq (2 * k) (p - 1)
  have hkum := kummer_congruence_bernoulli_div_self (p := p) (k₁ := j) (k₂ := k) hp5 hj1 (by omega)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hmod
  change ratMod p (bernoulli (2 * j) / ((2 * j : ℕ) : ℚ)) = ratMod p q at hkum
  rw [show ratMod p q = 0 from (ratMod_eq_zero_iff hp_not_dvd_den).mpr hp_dvd_num] at hkum
  have h2j_not_dvd : ¬ p ∣ 2 * j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [ratMod_div_nat (not_dvd_den_bernoulli_of_le hp (by omega) (by omega)) h2j_not_dvd] at hkum
  have hBj_zero : bernoulliMod p (2 * j) = 0 := (mul_eq_zero.mp hkum).resolve_right
    (inv_ne_zero fun h0 => h2j_not_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
  exact ⟨p, by omega, hp, by omega, fun hreg =>
    (hreg.2.2 j hj1 hjp).2 ((bernoulliMod_even_eq_zero_iff_dvd_num (by omega) hj1 hjp).mp hBj_zero)⟩

/-- The set of odd irregular primes is infinite. -/
theorem setOf_irregular_primes_infinite :
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ IsBernoulliRegular p}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N =>
    let ⟨p, hNp, hp, hp2, hirr⟩ := exists_gt_irregular_prime N
    ⟨p, ⟨hp, hp2, hirr⟩, hNp⟩

end InfinitudeIrregular

/-! ### 7. Exact Values of `B_2, ..., B_34`, Regularity up to `31`, and `p = 37` -/

section ConcreteCertifications

/-- Fast even-index recurrence for computing `B_{2k}` from `B_2, B_4, ..., B_{2k - 2}` without
expanding odd zero terms. -/
theorem bernoulli_two_mul_eq_rec {k : ℕ} (hk : 1 ≤ k) :
    bernoulli (2 * k) =
      ((2 * k - 1 : ℚ) / 2 -
        ∑ i ∈ Ico 1 k, ((2 * k + 1).choose (2 * i) : ℚ) * bernoulli (2 * i)) / (2 * k + 1 : ℚ) := by
  have hsum := sum_bernoulli (2 * k + 1)
  rw [ite_eq_right_iff.mpr (by omega), sum_range_succ, Nat.choose_succ_self_right] at hsum
  have h01 : (∑ j ∈ range (2 * k), ((2 * k + 1).choose j : ℚ) * bernoulli j) =
      1 - (2 * k + 1 : ℚ) / 2 +
      ∑ j ∈ Ico 2 (2 * k), ((2 * k + 1).choose j : ℚ) * bernoulli j := by
    rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * k),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 * k)]
    simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, mul_one,
      Nat.choose_one_right, bernoulli_one]
    push_cast; ring
  have hfilt : (∑ j ∈ Ico 2 (2 * k), ((2 * k + 1).choose j : ℚ) * bernoulli j) =
      ∑ i ∈ Ico 1 k, ((2 * k + 1).choose (2 * i) : ℚ) * bernoulli (2 * i) := by
    have h1 : (∑ j ∈ Ico 2 (2 * k), ((2 * k + 1).choose j : ℚ) * bernoulli j) =
        ∑ j ∈ (Ico 2 (2 * k)).filter Even, ((2 * k + 1).choose j : ℚ) * bernoulli j := by
      rw [Finset.sum_filter]; refine sum_congr rfl fun j hj => ?_
      split_ifs with hev
      · rfl
      · rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp hev)
          (by have := (mem_Ico.mp hj).1; omega), mul_zero]
    rw [h1]; symm
    refine Finset.sum_bij' (fun i _ => 2 * i) (fun j _ => j / 2)
      (fun i hi => by
        rw [mem_filter, mem_Ico]; rw [mem_Ico] at hi; exact ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩⟩)
      (fun j hj => by rw [mem_filter, mem_Ico] at hj; rw [mem_Ico]; obtain ⟨r, hr⟩ := hj.2; omega)
      (fun _ _ => by omega) (fun j hj => by obtain ⟨r, hr⟩ := (mem_filter.mp hj).2; omega)
      (fun _ _ => rfl)
  rw [h01, hfilt, show ((2 * k + 1 : ℕ) : ℚ) = (2 * k + 1 : ℚ) by push_cast; rfl] at hsum
  exact eq_div_of_mul_eq (by positivity) (by linarith [hsum])

private def chooseFast (n k : ℕ) : ℕ := n ! / (k ! * (n - k)!)

private lemma chooseFast_eq {n k : ℕ} (h : k ≤ n) : chooseFast n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

private def bernoulliEvenNum : ℕ → ℤ
  | 0 => 1 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => -1 | 5 => 5 | 6 => -691 | 7 => 7
  | 8 => -3617 | 9 => 43867 | 10 => -174611 | 11 => 854513 | 12 => -236364091
  | 13 => 8553103 | 14 => -23749461029 | 15 => 8615841276005 | 16 => -7709321041217
  | 17 => 2577687858367 | _ => 0

private def bernoulliEvenDen : ℕ → ℕ
  | 0 => 1 | 1 => 6 | 2 => 30 | 3 => 42 | 4 => 30 | 5 => 66 | 6 => 2730 | 7 => 6
  | 8 => 510 | 9 => 798 | 10 => 330 | 11 => 138 | 12 => 2730 | 13 => 6 | 14 => 870
  | 15 => 14322 | 16 => 510 | 17 => 6 | _ => 1

private def bernoulliScale : ℕ := 200560490130

private def bernoulliScaled (k : ℕ) : ℤ :=
  bernoulliEvenNum k * ((bernoulliScale / bernoulliEvenDen k : ℕ) : ℤ)

private lemma bernoulliEvenDen_dvd_scale :
    ∀ k ∈ Icc 0 17, bernoulliEvenDen k ∣ bernoulliScale := by decide

private lemma bernoulliEvenDen_pos : ∀ k ∈ Icc 0 17, 0 < bernoulliEvenDen k := by decide

private lemma bernoulliEven_coprime :
    ∀ k ∈ Icc 0 17, Nat.Coprime (bernoulliEvenNum k).natAbs (bernoulliEvenDen k) := by decide

private lemma bernoulliScaled_rec :
    ∀ k ∈ Icc 1 17,
      2 * ((2 * k + 1 : ℕ) : ℤ) * bernoulliScaled k =
        ((2 * k - 1 : ℕ) : ℤ) * (bernoulliScale : ℤ) -
          2 * ∑ i ∈ Ico 1 k, ((chooseFast (2 * k + 1) (2 * i) : ℕ) : ℤ) * bernoulliScaled i := by
  decide

private lemma bernoulliScaled_div_eq {k : ℕ} (hk : k ≤ 17) :
    (bernoulliScaled k : ℚ) / (bernoulliScale : ℚ) =
      (bernoulliEvenNum k : ℚ) / (bernoulliEvenDen k : ℚ) := by
  have hmem := mem_Icc.mpr ⟨Nat.zero_le k, hk⟩
  rw [div_eq_div_iff (by norm_num [bernoulliScale])
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (bernoulliEvenDen_pos k hmem)))]
  have hq : ((bernoulliScale / bernoulliEvenDen k : ℕ) : ℚ) * (bernoulliEvenDen k : ℚ) =
      (bernoulliScale : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (bernoulliEvenDen_dvd_scale k hmem)
  simp only [bernoulliScaled, Int.cast_mul, Int.cast_natCast]; rw [mul_assoc, hq]

private lemma bernoulli_two_mul_eq_table {k : ℕ} (hk : k ≤ 17) :
    bernoulli (2 * k) = (bernoulliEvenNum k : ℚ) / (bernoulliEvenDen k : ℚ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [bernoulliEvenNum, bernoulliEvenDen]
    · rw [bernoulli_two_mul_eq_rec (Nat.pos_of_ne_zero hk0), ← bernoulliScaled_div_eq hk]
      have hcongr :
          (∑ i ∈ Ico 1 k, ((2 * k + 1).choose (2 * i) : ℚ) * bernoulli (2 * i)) =
          (∑ i ∈ Ico 1 k, ((chooseFast (2 * k + 1) (2 * i) : ℕ) : ℚ) * (bernoulliScaled i : ℚ)) /
            (bernoulliScale : ℚ) := by
        rw [Finset.sum_div]; refine sum_congr rfl fun i hi => ?_
        have hik : i < k := (mem_Ico.mp hi).2
        rw [← chooseFast_eq (by omega), ih i hik (by omega), ← bernoulliScaled_div_eq (by omega),
          mul_div_assoc]
      rw [hcongr]
      have hrec_q : 2 * ((2 * k + 1 : ℕ) : ℚ) * (bernoulliScaled k : ℚ) =
          ((2 * k - 1 : ℕ) : ℚ) * (bernoulliScale : ℚ) -
            2 * ∑ i ∈ Ico 1 k,
              ((chooseFast (2 * k + 1) (2 * i) : ℕ) : ℚ) * (bernoulliScaled i : ℚ) := by
        exact_mod_cast bernoulliScaled_rec k (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩)
      rw [show ((2 * k - 1 : ℕ) : ℚ) = (2 * k - 1 : ℚ) by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl,
          show ((2 * k + 1 : ℕ) : ℚ) = (2 * k + 1 : ℚ) by push_cast; rfl] at hrec_q
      have hsc : (bernoulliScale : ℚ) ≠ 0 := by norm_num [bernoulliScale]
      field_simp [show (2 * k + 1 : ℚ) ≠ 0 by positivity, hsc]; linarith

private lemma bernoulli_two_mul_num_eq {k : ℕ} (hk : k ≤ 17) :
    (bernoulli (2 * k)).num = bernoulliEvenNum k := by
  rw [bernoulli_two_mul_eq_table hk]
  let r : ℚ := ⟨bernoulliEvenNum k, bernoulliEvenDen k,
    Nat.ne_of_gt (bernoulliEvenDen_pos k (mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)),
    bernoulliEven_coprime k (mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)⟩
  have hr : (bernoulliEvenNum k : ℚ) / (bernoulliEvenDen k : ℚ) = r := by
    simpa [r] using r.num_div_den
  rw [hr]

private lemma bTab (k : ℕ) (hk : k ≤ 17) :
    bernoulli (2 * k) = (bernoulliEvenNum k : ℚ) / (bernoulliEvenDen k : ℚ) :=
  bernoulli_two_mul_eq_table hk

/-- Exact rational value `B_4 = -1 / 30`. -/
theorem bernoulli_4 : bernoulli 4 = -1 / 30 := bTab 2 (by decide)
/-- Exact rational value `B_6 = 1 / 42`. -/
theorem bernoulli_6 : bernoulli 6 = 1 / 42 := bTab 3 (by decide)
/-- Exact rational value `B_8 = -1 / 30`. -/
theorem bernoulli_8 : bernoulli 8 = -1 / 30 := bTab 4 (by decide)
/-- Exact rational value `B_10 = 5 / 66`. -/
theorem bernoulli_10 : bernoulli 10 = 5 / 66 := bTab 5 (by decide)
/-- Exact rational value `B_12 = -691 / 2730`. -/
theorem bernoulli_12 : bernoulli 12 = -691 / 2730 := bTab 6 (by decide)
/-- Exact rational value `B_14 = 7 / 6`. -/
theorem bernoulli_14 : bernoulli 14 = 7 / 6 := bTab 7 (by decide)
/-- Exact rational value `B_16 = -3617 / 510`. -/
theorem bernoulli_16 : bernoulli 16 = -3617 / 510 := bTab 8 (by decide)
/-- Exact rational value `B_18 = 43867 / 798`. -/
theorem bernoulli_18 : bernoulli 18 = 43867 / 798 := bTab 9 (by decide)
/-- Exact rational value `B_20 = -174611 / 330`. -/
theorem bernoulli_20 : bernoulli 20 = -174611 / 330 := bTab 10 (by decide)
/-- Exact rational value `B_22 = 854513 / 138`. -/
theorem bernoulli_22 : bernoulli 22 = 854513 / 138 := bTab 11 (by decide)
/-- Exact rational value `B_24 = -236364091 / 2730`. -/
theorem bernoulli_24 : bernoulli 24 = -236364091 / 2730 := bTab 12 (by decide)
/-- Exact rational value `B_26 = 8553103 / 6`. -/
theorem bernoulli_26 : bernoulli 26 = 8553103 / 6 := bTab 13 (by decide)
/-- Exact rational value `B_28 = -23749461029 / 870`. -/
theorem bernoulli_28 : bernoulli 28 = -23749461029 / 870 := bTab 14 (by decide)
/-- Exact rational value `B_30 = 8615841276005 / 14322`. -/
theorem bernoulli_30 : bernoulli 30 = 8615841276005 / 14322 := bTab 15 (by decide)
/-- Exact rational value `B_32 = -7709321041217 / 510`. -/
theorem bernoulli_32 : bernoulli 32 = -7709321041217 / 510 := bTab 16 (by decide)
/-- Exact rational value `B_34 = 2577687858367 / 6`. -/
theorem bernoulli_34 : bernoulli 34 = 2577687858367 / 6 := bTab 17 (by decide)

private lemma irregularIndices_eq_table {p : ℕ} (hp : p ≤ 37) :
    irregularIndices p =
      (Icc 1 ((p - 3) / 2)).filter (fun k => (p : ℤ) ∣ bernoulliEvenNum k) := by
  refine Finset.filter_congr fun k hk => ?_
  rw [bernoulli_two_mul_num_eq (by have := (mem_Icc.mp hk).2; omega)]

private lemma certify_regular {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hple : p ≤ 37)
    (hcard : ((Icc 1 ((p - 3) / 2)).filter (fun k => (p : ℤ) ∣ bernoulliEvenNum k)).card = 0) :
    IsBernoulliRegular p ∧ irregularityIndex p = 0 := by
  have hi : irregularityIndex p = 0 := by
    rw [irregularityIndex, irregularIndices_eq_table hple, hcard]
  exact ⟨(isBernoulliRegular_iff_irregularityIndex_eq_zero hp hp2).mpr hi, hi⟩

/-- `p = 3` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_3 : IsBernoulliRegular 3 ∧ irregularityIndex 3 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 5` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_5 : IsBernoulliRegular 5 ∧ irregularityIndex 5 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 7` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_7 : IsBernoulliRegular 7 ∧ irregularityIndex 7 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 11` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_11 : IsBernoulliRegular 11 ∧ irregularityIndex 11 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 13` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_13 : IsBernoulliRegular 13 ∧ irregularityIndex 13 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 17` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_17 : IsBernoulliRegular 17 ∧ irregularityIndex 17 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 19` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_19 : IsBernoulliRegular 19 ∧ irregularityIndex 19 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 23` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_23 : IsBernoulliRegular 23 ∧ irregularityIndex 23 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 29` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_29 : IsBernoulliRegular 29 ∧ irregularityIndex 29 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)
/-- `p = 31` is Bernoulli regular with irregularity index `0`. -/
theorem isBernoulliRegular_31 : IsBernoulliRegular 31 ∧ irregularityIndex 31 = 0 :=
  certify_regular (by decide) (by decide) (by decide) (by decide)

/-- Explicit divisibility witness for the smallest irregular pair `(37, 32)`:
`B_32 = -7709321041217 / 510` and `-7709321041217 = 37 * (-208360028141)`. -/
theorem dvd_num_bernoulli_32_thirty_seven : (37 : ℤ) ∣ (bernoulli 32).num := by
  rw [show (32 : ℕ) = 2 * 16 by decide, bernoulli_two_mul_num_eq (by decide)]
  exact ⟨-208360028141, by decide⟩

/-- The unique irregular index for `p = 37` is `k = 16` (corresponding to `B_32`). -/
theorem irregularIndices_37 : irregularIndices 37 = {16} := by
  rw [irregularIndices_eq_table (by decide)]; decide

/-- The irregularity index of `p = 37` is exactly `1`. -/
theorem irregularityIndex_37 : irregularityIndex 37 = 1 := by
  rw [irregularityIndex, irregularIndices_37]; rfl

/-- `p = 37` is irregular (`¬ IsBernoulliRegular 37`). -/
theorem not_isBernoulliRegular_37 : ¬ IsBernoulliRegular 37 := by
  rw [isBernoulliRegular_iff_irregularityIndex_eq_zero (by decide) (by decide),
    irregularityIndex_37]; decide

/-- **Smallest irregular prime theorem**: `37` is irregular, while every odd prime `p < 37` is
Bernoulli regular. -/
theorem smallest_irregular_prime_37 :
    ¬ IsBernoulliRegular 37 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p < 37 → IsBernoulliRegular p := by
  refine ⟨not_isBernoulliRegular_37, fun p hp hp2 hlt => ?_⟩
  have hdec : ∀ q ∈ range 37, q.Prime → q ≠ 2 →
      ((Icc 1 ((q - 3) / 2)).filter (fun k => (q : ℤ) ∣ bernoulliEvenNum k)).card = 0 := by decide
  exact (certify_regular hp hp2 (by omega) (hdec p (mem_range.mpr hlt) hp hp2)).1

end ConcreteCertifications

end PaperLib.NumberTheory.Cyclotomic.KummerRegularPrime
