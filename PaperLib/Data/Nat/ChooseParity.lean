/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Data.Nat.Popcount

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Binary Lucas Parity of Binomial Coefficients and Odd-Binomial Supports

This module develops binary Lucas parity characterizations for binomial coefficients and the
structure of the odd-binomial row support `PaperLib.Data.Nat.oddBinomSet t`, defined as the
finite set of indices `a ≤ t` for which `t.choose a` is odd. All results are proved under
standard Lean axioms.

By Lucas's theorem modulo `2`, the parity of `(2 * q).choose a` and `(2 * q + 1).choose a` reduces
directly to the parity of `q.choose (a / 2)` (with the additional divisibility constraint `2 ∣ a`
in the even-row case). Iterating the even-row reduction gives the dyadic scaling equivalence for
`(2 ^ r * k).choose a`, explicit image descriptions of `oddBinomSet (2 * q)` and
`oddBinomSet (2 ^ r * k)`, exact evaluations on power-of-two rows `oddBinomSet (2 ^ r) = {0, 2 ^ r}`
and Mersenne rows `oddBinomSet (2 ^ k - 1) = Finset.range (2 ^ k)`, and strict binary
Hamming-weight bounds below `2 ^ k - 1` and `2 ^ (k + 1)`.

## Main definitions

* `PaperLib.Data.Nat.oddBinomSet`: the finite set of column indices `a ≤ t` for which `t.choose a`
  is odd (whose cardinality `2 ^ t.popcount` follows from `oddBinomSet_def` and
  `Nat.card_filter_odd_choose`).

## Main results

* `PaperLib.Data.Nat.mem_oddBinomSet`, `PaperLib.Data.Nat.oddBinomSet_zero`,
  `PaperLib.Data.Nat.oddBinomSet_one`: membership characterization and initial rows.
* `PaperLib.Data.Nat.odd_choose_two_mul_iff`, `PaperLib.Data.Nat.odd_choose_two_mul_add_one_iff`,
  `PaperLib.Data.Nat.odd_choose_two_pow_mul_iff`: binary Lucas parity laws for even, odd, and
  dyadically scaled rows.
* `PaperLib.Data.Nat.oddBinomSet_two_mul`, `PaperLib.Data.Nat.oddBinomSet_two_pow_mul`,
  `PaperLib.Data.Nat.oddBinomSet_two_pow`, `PaperLib.Data.Nat.oddBinomSet_two_pow_sub_one`:
  scaling and closed-form row-support identities.
* `PaperLib.Data.Nat.popcount_lt_of_lt_two_pow_sub_one`,
  `PaperLib.Data.Nat.popcount_le_of_lt_two_pow`: strict binary Hamming-weight bounds below
  `2 ^ k - 1` and `2 ^ (k + 1)`.

## References

* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*, Amer. J. Math. **1**
  (1878), 184–196, 197–240, 289–321.
* Nathan J. Fine, *Binomial Coefficients Modulo a Prime*, Amer. Math. Monthly **54** (1947),
  589–592, DOI `10.2307/2304500`.
* Leonard Carlitz, *A Theorem of Glaisher*, Canad. J. Math. **5** (1953), 306–316,
  DOI `10.4153/cjm-1953-035-2`.
* Ronald L. Graham, Donald E. Knuth, and Oren Patashnik, *Concrete Mathematics: A Foundation for
  Computer Science*, 2nd ed., Addison-Wesley, 1994, ISBN `978-0-201-55802-9`.
-/

public section

namespace PaperLib.Data.Nat

/-- The finite support of column indices `a ≤ t` at which the binomial coefficient `t.choose a` is
odd. By `oddBinomSet_def` and `Nat.card_filter_odd_choose`, its cardinality equals
`2 ^ t.popcount`. -/
def oddBinomSet (t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).filter fun a ↦ Odd (t.choose a)

/-- Definitional expansion of `oddBinomSet t`. -/
theorem oddBinomSet_def (t : ℕ) :
    oddBinomSet t = (Finset.range (t + 1)).filter fun a ↦ Odd (t.choose a) := by
  rfl

/-- An index `a` belongs to `oddBinomSet t` if and only if `t.choose a` is odd. -/
@[simp, grind =]
theorem mem_oddBinomSet {t a : ℕ} : a ∈ oddBinomSet t ↔ Odd (t.choose a) := by
  rw [oddBinomSet_def, Finset.mem_filter, Finset.mem_range, _root_.Nat.lt_succ_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hle
  have hgt : t < a := _root_.Nat.lt_of_not_le hle
  rw [_root_.Nat.choose_eq_zero_of_lt hgt] at h
  exact (by decide : ¬ Odd 0) h

/-- The odd-binomial support of row `0` is `{0}`. -/
@[simp, grind =]
theorem oddBinomSet_zero : oddBinomSet 0 = {0} := by
  ext a
  rw [mem_oddBinomSet, Finset.mem_singleton]
  rcases a with _ | a
  · simp
  · simp [_root_.Nat.choose_zero_succ]

/-- The odd-binomial support of row `1` is `{0, 1}`. -/
@[simp, grind =]
theorem oddBinomSet_one : oddBinomSet 1 = {0, 1} := by
  ext a
  rw [mem_oddBinomSet, Finset.mem_insert, Finset.mem_singleton]
  rcases a with _ | _ | a
  · simp
  · simp
  · simp [_root_.Nat.choose_eq_zero_of_lt (by omega : 1 < a + 1 + 1)]

/-- Binary Lucas parity for even rows: `(2 * q).choose a` is odd if and only if `2 ∣ a` and
`q.choose (a / 2)` is odd. -/
theorem odd_choose_two_mul_iff (q a : ℕ) :
    Odd ((2 * q).choose a) ↔ 2 ∣ a ∧ Odd (q.choose (a / 2)) := by
  let _ : Fact (_root_.Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
  have hmod : (2 * q).choose a % 2 =
      ((2 * q % 2).choose (a % 2) * (2 * q / 2).choose (a / 2)) % 2 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [_root_.Nat.mul_mod_right, _root_.Nat.mul_div_right _ (by decide : 0 < 2)] at hmod
  rw [_root_.Nat.odd_iff, hmod]
  rcases _root_.Nat.mod_two_eq_zero_or_one a with ha | ha
  · have hdvd : 2 ∣ a := _root_.Nat.dvd_of_mod_eq_zero ha
    simp only [ha, _root_.Nat.choose_self, one_mul, hdvd, true_and, _root_.Nat.odd_iff]
  · have hndvd : ¬ 2 ∣ a := fun h ↦ by omega
    simp only [ha, _root_.Nat.choose_zero_succ, zero_mul, _root_.Nat.zero_mod, hndvd, false_and,
      iff_false]
    decide

/-- Binary Lucas parity for odd rows: `(2 * q + 1).choose a` is odd if and only if
`q.choose (a / 2)` is odd. -/
theorem odd_choose_two_mul_add_one_iff (q a : ℕ) :
    Odd ((2 * q + 1).choose a) ↔ Odd (q.choose (a / 2)) := by
  let _ : Fact (_root_.Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
  have hmod : (2 * q + 1).choose a % 2 =
      (((2 * q + 1) % 2).choose (a % 2) * ((2 * q + 1) / 2).choose (a / 2)) % 2 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2] at hmod
  rw [_root_.Nat.odd_iff, hmod, _root_.Nat.odd_iff]
  rcases _root_.Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha]

/-- Binary Lucas parity for dyadically scaled rows: `(2 ^ r * k).choose a` is odd if and only if
`2 ^ r ∣ a` and `k.choose (a / 2 ^ r)` is odd. -/
theorem odd_choose_two_pow_mul_iff (r k a : ℕ) :
    Odd ((2 ^ r * k).choose a) ↔ 2 ^ r ∣ a ∧ Odd (k.choose (a / 2 ^ r)) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, odd_choose_two_mul_iff, ih]
    constructor
    · rintro ⟨⟨b, rfl⟩, ⟨c, hc⟩, hodd⟩
      rw [_root_.Nat.mul_div_right _ (by decide : 0 < 2)] at hc
      refine ⟨⟨c, by rw [hc, mul_assoc]⟩, ?_⟩
      rwa [_root_.Nat.div_div_eq_div_mul] at hodd
    · rintro ⟨⟨c, rfl⟩, hodd⟩
      refine ⟨⟨2 ^ r * c, by rw [mul_assoc]⟩, ⟨c, ?_⟩, ?_⟩
      · rw [mul_assoc, _root_.Nat.mul_div_right _ (by decide : 0 < 2)]
      · rwa [_root_.Nat.div_div_eq_div_mul]

/-- The odd-binomial support of row `2 * q` is the doubled image of `oddBinomSet q`. -/
theorem oddBinomSet_two_mul (q : ℕ) :
    oddBinomSet (2 * q) = (oddBinomSet q).image (2 * ·) := by
  ext a
  rw [mem_oddBinomSet, odd_choose_two_mul_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨b, rfl⟩, hodd⟩
    refine ⟨b, mem_oddBinomSet.mpr ?_, rfl⟩
    simpa only [_root_.Nat.mul_div_right _ (by decide : 0 < 2)] using hodd
  · rintro ⟨b, hb, rfl⟩
    rw [mem_oddBinomSet] at hb
    refine ⟨⟨b, rfl⟩, ?_⟩
    simpa only [_root_.Nat.mul_div_right _ (by decide : 0 < 2)] using hb

/-- The odd-binomial support of row `2 ^ r * k` is the `2 ^ r`-scaled image of `oddBinomSet k`. -/
theorem oddBinomSet_two_pow_mul (r k : ℕ) :
    oddBinomSet (2 ^ r * k) = (oddBinomSet k).image (2 ^ r * ·) := by
  ext a
  rw [mem_oddBinomSet, odd_choose_two_pow_mul_iff, Finset.mem_image]
  have hpos : 0 < 2 ^ r := by positivity
  constructor
  · rintro ⟨⟨b, rfl⟩, hodd⟩
    refine ⟨b, mem_oddBinomSet.mpr ?_, rfl⟩
    simpa only [_root_.Nat.mul_div_right _ hpos] using hodd
  · rintro ⟨b, hb, rfl⟩
    rw [mem_oddBinomSet] at hb
    refine ⟨⟨b, rfl⟩, ?_⟩
    simpa only [_root_.Nat.mul_div_right _ hpos] using hb

/-- The odd-binomial support of a power-of-two row `2 ^ r` is `{0, 2 ^ r}`. -/
theorem oddBinomSet_two_pow (r : ℕ) : oddBinomSet (2 ^ r) = {0, 2 ^ r} := by
  simpa only [mul_one, oddBinomSet_one, Finset.image_insert, Finset.image_singleton,
    mul_zero] using oddBinomSet_two_pow_mul r 1

/-- Every binomial coefficient in a Mersenne row `2 ^ k - 1` is odd:
`oddBinomSet (2 ^ k - 1) = Finset.range (2 ^ k)`. -/
theorem oddBinomSet_two_pow_sub_one (k : ℕ) :
    oddBinomSet (2 ^ k - 1) = Finset.range (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext a
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ k := _root_.Nat.one_le_two_pow
      rw [pow_succ']
      omega
    rw [hpow, mem_oddBinomSet, odd_choose_two_mul_add_one_iff, ← mem_oddBinomSet, ih,
      Finset.mem_range, Finset.mem_range, pow_succ']
    omega

/-- Any natural number strictly below `2 ^ k - 1` has binary Hamming weight strictly less
than `k`. -/
theorem popcount_lt_of_lt_two_pow_sub_one {t k : ℕ} (ht : t < 2 ^ k - 1) :
    t.popcount < k := by
  have hlt : t < 2 ^ k := _root_.Nat.lt_of_lt_of_le ht (_root_.Nat.sub_le _ _)
  have hcomp := _root_.Nat.popcount_two_pow_sub_one_sub hlt
  have hpos : 0 < (2 ^ k - 1 - t).popcount :=
    _root_.Nat.popcount_pos_iff.mpr (_root_.Nat.sub_pos_of_lt ht)
  omega

/-- Any natural number `t < 2 ^ (k + 1)` distinct from `2 ^ (k + 1) - 1` has binary Hamming
weight at most `k`. -/
theorem popcount_le_of_lt_two_pow {t k : ℕ} (ht : t < 2 ^ (k + 1)) (hne : t ≠ 2 ^ (k + 1) - 1) :
    t.popcount ≤ k :=
  _root_.Nat.le_of_lt_succ (popcount_lt_of_lt_two_pow_sub_one (by omega))

/-! ### Non-vacuity and concrete checks -/

private example :
    oddBinomSet 6 = {0, 2, 4, 6} ∧
      oddBinomSet (2 ^ 3) = {0, 8} ∧
      oddBinomSet (2 ^ 3 - 1) = Finset.range 8 ∧
      (6 : ℕ).popcount ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 : oddBinomSet 3 = {0, 1, 2, 3} := by
      ext x
      rw [mem_oddBinomSet, show (3 : ℕ) = 2 * 1 + 1 by rfl, odd_choose_two_mul_add_one_iff,
        ← mem_oddBinomSet, oddBinomSet_one]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [show (6 : ℕ) = 2 * 3 by rfl, oddBinomSet_two_mul, h3]
    decide
  · simpa using oddBinomSet_two_pow 3
  · exact oddBinomSet_two_pow_sub_one 3
  · exact popcount_le_of_lt_two_pow (by decide) (by decide)

end PaperLib.Data.Nat
