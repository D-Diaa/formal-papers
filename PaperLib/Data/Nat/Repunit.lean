/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Substitution

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Base-`b` Repunits, Exponential GCD Laws, and Non-Squareness

This module develops the arithmetic theory of base-`b` repunits `Nat.baseRepunit b n` (defined in
`PaperLib.Computability.Automata.Substitution` via `baseRepunit b 0 = 0` and
`baseRepunit b (n + 1) = 1 + b * baseRepunit b n`). Within PaperLib, all results are proved
unconditionally under standard Lean axioms, covering:

* Geometric-sum, closed-form, additive, multiplicative, dyadic-product, and order laws for
  `Nat.baseRepunit b n`.
* Divisibility and the unconditional greatest common divisor law
  `Nat.gcd (baseRepunit b m) (baseRepunit b n) = baseRepunit b (Nat.gcd m n)`, together with
  divisibility and coprimality equivalences and quotient coprimality.
* Modular non-squareness obstructions for `b ^ n - 1` (`Even b`, `0 < b`, `2 ≤ n`), base-`b`
  repunits with `b % 4 = 2` or `b % 8 = 4`, decimal monodigits `d * baseRepunit 10 n`
  (`1 ≤ d ≤ 9`, `2 ≤ n`), and products `baseRepunit b m * baseRepunit b n` when `Nat.Coprime m n`
  or `Nat.gcd m n = 2`.
* Small-length non-squareness for `baseRepunit b 3` (`1 ≤ b`), `baseRepunit b 4` (`2 ≤ b`,
  `Even b`), and `baseRepunit b 5` (`4 ≤ b`).
* Pell-descent obstruction (`b * u ^ 2 ≠ (b - 1) * v ^ 2 + 1` for `2 ≤ b` and `Even u`),
  non-squareness of odd-length even-base repunits (`Nat.not_isSquare_baseRepunit_of_even_of_odd`),
  non-squareness of `10 ^ m + 1` (`1 ≤ m`) and `baseRepunit (10 ^ d) a` (`1 ≤ d`, `2 ≤ a`), and
  complete unconditional non-squareness of products of distinct decimal repunits
  `baseRepunit 10 m * baseRepunit 10 n` and `(10 ^ m - 1) * (10 ^ n - 1)` (`1 ≤ m`, `1 ≤ n`,
  `m ≠ n`), together with concrete evaluations and sharpness witnesses (`baseRepunit 3 5 = 11 ^ 2`,
  `baseRepunit 7 4 = 20 ^ 2`, and `baseRepunit 2 3 * baseRepunit 2 6 = 21 ^ 2`).

## Main results

* `Nat.baseRepunit_one`, `Nat.baseRepunit_one_base`, `Nat.baseRepunit_pos`,
  `Nat.baseRepunit_eq_zero_iff`, `Nat.baseRepunit_eq_geomSum`,
  `Nat.mul_baseRepunit_eq_pow_sub_one`, `Nat.baseRepunit_eq_pow_sub_one_div`,
  `Nat.baseRepunit_add`, `Nat.baseRepunit_add_comm`, `Nat.baseRepunit_mul`,
  `Nat.baseRepunit_two_mul`, `Nat.baseRepunit_two_pow`, `Nat.baseRepunit_strictMono`,
  `Nat.baseRepunit_lt_pow`, `Nat.pow_pred_le_baseRepunit`: algebraic, geometric-sum, and order
  laws for `Nat.baseRepunit`.
* `Nat.baseRepunit_dvd_baseRepunit_of_dvd`, `Nat.gcd_baseRepunit`,
  `Nat.baseRepunit_dvd_baseRepunit_iff`, `Nat.coprime_baseRepunit_iff`,
  `Nat.coprime_baseRepunit_base`, `Nat.coprime_div_gcd_baseRepunit`: divisibility, exact GCD, and
  coprimality laws.
* `Nat.not_isSquare_pow_sub_one_of_even`, `Nat.not_isSquare_ten_pow_sub_one`,
  `Nat.baseRepunit_mod_four_of_mod_four_eq_two`, `Nat.not_isSquare_baseRepunit_of_mod_four`,
  `Nat.not_isSquare_baseRepunit_ten`, `Nat.not_isSquare_digit_mul_baseRepunit_ten`,
  `Nat.baseRepunit_mod_eight_of_mod_eight_eq_four`,
  `Nat.not_isSquare_baseRepunit_of_mod_eight_eq_four`,
  `Nat.not_isSquare_mul_baseRepunit_of_coprime`,
  `Nat.not_isSquare_mul_baseRepunit_of_gcd_eq_two`: modular non-squareness laws.
* `Nat.not_isSquare_baseRepunit_three`, `Nat.not_isSquare_baseRepunit_four`,
  `Nat.not_isSquare_baseRepunit_five`: small-length non-squareness laws.
* `Nat.mul_sq_ne_pred_mul_sq_add_one_of_even`, `Nat.not_isSquare_baseRepunit_of_even_of_odd`,
  `Nat.not_isSquare_ten_pow_add_one`, `Nat.not_isSquare_baseRepunit_ten_pow`,
  `Nat.not_isSquare_mul_baseRepunit_ten`, `Nat.not_isSquare_mul_ten_pow_sub_one`: Pell-descent
  obstruction and unconditional non-squareness of distinct decimal repunit products.
* `Nat.baseRepunit_ten_three_witness`, `Nat.gcd_baseRepunit_ten_six_four_witness`,
  `Nat.isSquare_baseRepunit_ten_one_sharpness_witness`,
  `Nat.isSquare_baseRepunit_three_five_sharpness_witness`,
  `Nat.isSquare_baseRepunit_seven_four_sharpness_witness`,
  `Nat.isSquare_mul_baseRepunit_two_three_six_sharpness_witness`: concrete evaluations and boundary
  sharpness witnesses.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 1, Ch. 5, and Ch. 17 (§17.5),
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.

## Tags

repunit, exponential gcd, perfect square, Pell descent, elementary number theory
-/

public section

namespace Nat

/-! ### Private modular and square helpers -/

private lemma not_isSquare_of_mod_four {n : ℕ} (h : n % 4 = 2 ∨ n % 4 = 3) : ¬ IsSquare n := by
  rintro ⟨k, rfl⟩
  have hk : (k * k) % 4 = (k % 4) * (k % 4) % 4 := Nat.mul_mod k k 4
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases hkm : k % 4 <;> omega

private lemma not_isSquare_of_mod_eight_eq_five {n : ℕ} (h : n % 8 = 5) : ¬ IsSquare n := by
  rintro ⟨k, rfl⟩
  have hk : (k * k) % 8 = (k % 8) * (k % 8) % 8 := Nat.mul_mod k k 8
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  interval_cases hkm : k % 8 <;> omega

private lemma not_isSquare_of_mod_ten_eq {n : ℕ} (h : n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 8) :
    ¬ IsSquare n := by
  rintro ⟨k, rfl⟩
  have hk : (k * k) % 10 = (k % 10) * (k % 10) % 10 := Nat.mul_mod k k 10
  have hlt : k % 10 < 10 := Nat.mod_lt k (by decide)
  interval_cases hkm : k % 10 <;> omega

private lemma isSquare_left_of_coprime_mul {x y : ℕ} (hcop : Nat.Coprime x y)
    (hsq : IsSquare (x * y)) : IsSquare x := by
  rcases eq_zero_or_pos x with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := hsq
  set d := Nat.gcd x k
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k hx
  set x' := x / d
  set k' := k / d
  have hx_eq : d * x' = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x k)
  have hk_eq : d * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right x k)
  have hcop_xk : Nat.Coprime x' k' := Nat.coprime_div_gcd_div_gcd hd
  have hmul : d * (x' * y) = d * (d * (k' * k')) := by
    calc
      d * (x' * y) = (d * x') * y := (mul_assoc d x' y).symm
      _ = x * y := by rw [hx_eq]
      _ = k * k := hk
      _ = (d * k') * (d * k') := by rw [hk_eq]
      _ = d * (d * (k' * k')) := by ac_rfl
  have hred : x' * y = d * (k' * k') := Nat.eq_of_mul_eq_mul_left hd hmul
  have hx'_dvd_d : x' ∣ d :=
    (hcop_xk.mul_right hcop_xk).dvd_of_dvd_mul_right ⟨y, hred.symm⟩
  have hd_cop_y : Nat.Coprime d y := hcop.coprime_dvd_left (Nat.gcd_dvd_left x k)
  have hd_dvd_x' : d ∣ x' := hd_cop_y.dvd_of_dvd_mul_right ⟨k' * k', hred⟩
  have heq : x' = d := Nat.dvd_antisymm hx'_dvd_d hd_dvd_x'
  exact ⟨d, by rw [← hx_eq, heq]⟩

private lemma not_isSquare_between_sq {a n : ℕ} (hlo : a * a < n) (hhi : n < (a + 1) * (a + 1)) :
    ¬ IsSquare n := by
  rintro ⟨k, rfl⟩
  rcases le_or_gt k a with h | h
  · exact Nat.not_lt_of_ge (Nat.mul_le_mul h h) hlo
  · exact Nat.not_lt_of_ge (Nat.mul_le_mul h h) hhi

private lemma isSquare_of_mul_sq_left {a x : ℕ} (ha : 0 < a) (hsq : IsSquare (a * a * x)) :
    IsSquare x := by
  obtain ⟨k, hk⟩ := hsq
  have hdiv : a ∣ k := by
    have hsq_dvd : a ^ 2 ∣ k ^ 2 := ⟨x, by simpa only [sq] using hk.symm⟩
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq_dvd
  obtain ⟨m, rfl⟩ := hdiv
  refine ⟨m, ?_⟩
  have hmul : a * a * x = a * a * (m * m) := by
    calc
      a * a * x = a * m * (a * m) := hk
      _ = a * a * (m * m) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha ha) hmul

private lemma baseRepunit_zero_base_of_pos {n : ℕ} (hn : 0 < n) : baseRepunit 0 n = 1 := by
  cases n with
  | zero => omega
  | succ m => rw [baseRepunit_succ, zero_mul, add_zero]

private lemma baseRepunit_mod_of_dvd_sq {b m n : ℕ} (hm : m ∣ b * b) (hn : 2 ≤ n) :
    baseRepunit b n % m = (1 + b) % m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, hq⟩ := hm
  rw [baseRepunit_succ, baseRepunit_succ]
  have hrew : 1 + b * (1 + b * baseRepunit b k) = 1 + b + m * (q * baseRepunit b k) := by
    calc
      1 + b * (1 + b * baseRepunit b k) = 1 + b + (b * b) * baseRepunit b k := by ring
      _ = 1 + b + m * (q * baseRepunit b k) := by rw [hq]; ring
  rw [hrew, Nat.add_mul_mod_self_left]

/-! ### Algebraic, geometric-sum, and order laws for `Nat.baseRepunit` -/

/-- The `1`-digit base-`b` repunit is `1`. -/
@[grind =]
theorem baseRepunit_one (b : ℕ) : baseRepunit b 1 = 1 := by
  rw [baseRepunit_succ, baseRepunit_zero, mul_zero, add_zero]

/-- In base `1`, the `n`-digit repunit is `n`. -/
@[simp, grind =]
theorem baseRepunit_one_base (n : ℕ) : baseRepunit 1 n = n := by
  induction n with
  | zero => rw [baseRepunit_zero]
  | succ n ih => rw [baseRepunit_succ, one_mul, ih, add_comm]

/-- Every positive-length base-`b` repunit is strictly positive. -/
theorem baseRepunit_pos {b n : ℕ} (hn : 0 < n) : 0 < baseRepunit b n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [baseRepunit_succ]
    omega

/-- A base-`b` repunit vanishes if and only if its length is `0`. -/
@[simp, grind =]
theorem baseRepunit_eq_zero_iff (b n : ℕ) : baseRepunit b n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact Nat.ne_of_gt (baseRepunit_pos (Nat.pos_of_ne_zero hn)) h
  · rintro rfl
    exact baseRepunit_zero b

/-- Geometric-sum representation: `baseRepunit b n = ∑ i ∈ Finset.range n, b ^ i`. -/
theorem baseRepunit_eq_geomSum (b n : ℕ) :
    baseRepunit b n = ∑ i ∈ Finset.range n, b ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [baseRepunit_succ, ih, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']

/-- Telescoping closed form `(b - 1) * baseRepunit b n = b ^ n - 1` (with truncated subtraction on
`ℕ`, holding at `b = 0` as `0 = 0`). -/
theorem mul_baseRepunit_eq_pow_sub_one (b n : ℕ) :
    (b - 1) * baseRepunit b n = b ^ n - 1 := by
  rcases eq_zero_or_pos b with rfl | hb
  · cases n <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b hb
    rw [baseRepunit_succ, mul_add, mul_one, ← mul_assoc, mul_comm (b - 1) b, mul_assoc, ih,
      pow_succ']
    have h1 : b * (b ^ n - 1) = b * b ^ n - b := by
      simpa only [mul_one] using Nat.mul_sub_left_distrib b (b ^ n) 1
    have h2 : b ≤ b * b ^ n := Nat.le_mul_of_pos_right b hpow
    omega

/-- Exact division formula `baseRepunit b n = (b ^ n - 1) / (b - 1)` for `2 ≤ b`. -/
theorem baseRepunit_eq_pow_sub_one_div {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    baseRepunit b n = (b ^ n - 1) / (b - 1) := by
  rw [← mul_baseRepunit_eq_pow_sub_one b n, Nat.mul_div_cancel_left _ (by omega)]

/-- Concatenation formula `baseRepunit b (m + n) = b ^ n * baseRepunit b m + baseRepunit b n`. -/
theorem baseRepunit_add (b m n : ℕ) :
    baseRepunit b (m + n) = b ^ n * baseRepunit b m + baseRepunit b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, baseRepunit_succ, ih, baseRepunit_succ, pow_succ']
    ring

/-- Commuted concatenation formula
`baseRepunit b (m + n) = baseRepunit b m + b ^ m * baseRepunit b n`. -/
theorem baseRepunit_add_comm (b m n : ℕ) :
    baseRepunit b (m + n) = baseRepunit b m + b ^ m * baseRepunit b n := by
  rw [add_comm m n, baseRepunit_add, add_comm]

/-- Multiplicative block-factorization identity
`baseRepunit b (m * n) = baseRepunit b m * baseRepunit (b ^ m) n`. -/
theorem baseRepunit_mul (b m n : ℕ) :
    baseRepunit b (m * n) = baseRepunit b m * baseRepunit (b ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, baseRepunit_add, ih, baseRepunit_succ, mul_add, mul_one]
    have hcomm : b ^ m * (baseRepunit b m * baseRepunit (b ^ m) n) =
        baseRepunit b m * (b ^ m * baseRepunit (b ^ m) n) := by ac_rfl
    omega

/-- Doubling identity `baseRepunit b (2 * k) = (b ^ k + 1) * baseRepunit b k`. -/
theorem baseRepunit_two_mul (b k : ℕ) :
    baseRepunit b (2 * k) = (b ^ k + 1) * baseRepunit b k := by
  rw [two_mul, baseRepunit_add, add_mul, one_mul]

/-- Dyadic product expansion `baseRepunit b (2 ^ n) = ∏ i ∈ Finset.range n, (b ^ (2 ^ i) + 1)`. -/
theorem baseRepunit_two_pow (b n : ℕ) :
    baseRepunit b (2 ^ n) = ∏ i ∈ Finset.range n, (b ^ (2 ^ i) + 1) := by
  induction n with
  | zero => simp [baseRepunit_one]
  | succ n ih =>
    rw [pow_succ', baseRepunit_two_mul, ih, Finset.prod_range_succ, mul_comm]

/-- For `1 ≤ b`, `baseRepunit b` is strictly increasing in its length. -/
theorem baseRepunit_strictMono {b : ℕ} (hb : 1 ≤ b) : StrictMono (baseRepunit b) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [baseRepunit_succ]
  have hle : baseRepunit b n ≤ b * baseRepunit b n := Nat.le_mul_of_pos_left _ hb
  omega

/-- For `2 ≤ b`, `baseRepunit b n < b ^ n` for every `n : ℕ`. -/
theorem baseRepunit_lt_pow {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : baseRepunit b n < b ^ n := by
  have hmul : (b - 1) * baseRepunit b n = b ^ n - 1 := mul_baseRepunit_eq_pow_sub_one b n
  have hle : baseRepunit b n ≤ (b - 1) * baseRepunit b n :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
  omega

/-- For every `b : ℕ` and `1 ≤ n`, `b ^ (n - 1) ≤ baseRepunit b n`. -/
theorem pow_pred_le_baseRepunit (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    b ^ (n - 1) ≤ baseRepunit b n := by
  rw [baseRepunit_eq_geomSum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-! ### Divisibility, exact GCD, and coprimality laws -/

/-- If `m ∣ n`, then `baseRepunit b m ∣ baseRepunit b n`. -/
theorem baseRepunit_dvd_baseRepunit_of_dvd (b : ℕ) {m n : ℕ} (h : m ∣ n) :
    baseRepunit b m ∣ baseRepunit b n := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨baseRepunit (b ^ m) k, baseRepunit_mul b m k⟩

/-- Unconditional GCD law:
`Nat.gcd (baseRepunit b m) (baseRepunit b n) = baseRepunit b (Nat.gcd m n)`. -/
theorem gcd_baseRepunit (b m n : ℕ) :
    Nat.gcd (baseRepunit b m) (baseRepunit b n) = baseRepunit b (Nat.gcd m n) := by
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b
    · rcases eq_zero_or_pos m with rfl | hm
      · simp
      · have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
        rw [baseRepunit_zero_base_of_pos hm, baseRepunit_zero_base_of_pos hg, Nat.gcd_one_left]
    · simp
  · refine Nat.eq_of_mul_eq_mul_left (show 0 < b - 1 by omega) ?_
    rw [← Nat.gcd_mul_left, mul_baseRepunit_eq_pow_sub_one, mul_baseRepunit_eq_pow_sub_one,
      Nat.pow_sub_one_gcd_pow_sub_one, mul_baseRepunit_eq_pow_sub_one]

/-- For `1 ≤ b`, `baseRepunit b m ∣ baseRepunit b n` holds if and only if `m ∣ n`. -/
theorem baseRepunit_dvd_baseRepunit_iff {b : ℕ} (hb : 1 ≤ b) {m n : ℕ} :
    baseRepunit b m ∣ baseRepunit b n ↔ m ∣ n := by
  constructor
  · intro hdvd
    have hgcd : baseRepunit b (Nat.gcd m n) = baseRepunit b m := by
      rw [← gcd_baseRepunit, Nat.gcd_eq_left hdvd]
    exact Nat.gcd_eq_left_iff_dvd.mp ((baseRepunit_strictMono hb).injective hgcd)
  · exact baseRepunit_dvd_baseRepunit_of_dvd b

/-- For `1 ≤ b`, `baseRepunit b m` and `baseRepunit b n` are coprime if and only if `m` and `n`
are coprime. -/
theorem coprime_baseRepunit_iff {b : ℕ} (hb : 1 ≤ b) {m n : ℕ} :
    Nat.Coprime (baseRepunit b m) (baseRepunit b n) ↔ Nat.Coprime m n := by
  rw [Nat.Coprime, Nat.Coprime, gcd_baseRepunit]
  constructor
  · intro h
    exact (baseRepunit_strictMono hb).injective (h.trans (baseRepunit_one b).symm)
  · intro h
    rw [h, baseRepunit_one]

/-- Every positive-length base-`b` repunit is coprime to the base `b`. -/
theorem coprime_baseRepunit_base (b : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.Coprime (baseRepunit b n) b := by
  cases n with
  | zero => omega
  | succ m =>
    rw [baseRepunit_succ]
    simp [Nat.Coprime]

/-- Whenever `0 < Nat.gcd m n`, dividing `baseRepunit b m` and `baseRepunit b n` by
`baseRepunit b (Nat.gcd m n)` yields coprime quotients. -/
theorem coprime_div_gcd_baseRepunit (b : ℕ) {m n : ℕ} (hg : 0 < Nat.gcd m n) :
    Nat.Coprime (baseRepunit b m / baseRepunit b (Nat.gcd m n))
      (baseRepunit b n / baseRepunit b (Nat.gcd m n)) := by
  rw [← gcd_baseRepunit]
  exact Nat.coprime_div_gcd_div_gcd (by rw [gcd_baseRepunit]; exact baseRepunit_pos hg)

/-! ### Modular non-squareness laws -/

/-- If `0 < b`, `Even b`, and `2 ≤ n`, then `b ^ n - 1` is never a perfect square. -/
theorem not_isSquare_pow_sub_one_of_even {b n : ℕ} (hb0 : 0 < b) (hb : Even b) (hn : 2 ≤ n) :
    ¬ IsSquare (b ^ n - 1) := by
  refine not_isSquare_of_mod_four (Or.inr ?_)
  obtain ⟨c, rfl⟩ := hb
  have h4 : 4 ∣ (c + c) ^ n := by
    have h2 : 4 ∣ (c + c) ^ 2 := ⟨c * c, by ring⟩
    exact h2.trans (Nat.pow_dvd_pow (c + c) hn)
  obtain ⟨q, hq⟩ := h4
  have hpos : 1 ≤ (c + c) ^ n := Nat.one_le_pow n (c + c) hb0
  omega

/-- For `2 ≤ n`, `10 ^ n - 1` is never a perfect square. -/
theorem not_isSquare_ten_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : ¬ IsSquare (10 ^ n - 1) :=
  not_isSquare_pow_sub_one_of_even (by decide) ⟨5, rfl⟩ hn

/-- If `b % 4 = 2` and `2 ≤ n`, then `baseRepunit b n % 4 = 3`. -/
theorem baseRepunit_mod_four_of_mod_four_eq_two {b n : ℕ} (hb : b % 4 = 2) (hn : 2 ≤ n) :
    baseRepunit b n % 4 = 3 := by
  have h4 : 4 ∣ b * b := by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (by omega : b % 2 = 0)
    exact ⟨c * c, by rw [hc]; ring⟩
  rw [baseRepunit_mod_of_dvd_sq h4 hn]
  omega

/-- If `b % 4 = 2` and `2 ≤ n`, then `baseRepunit b n` is never a perfect square. -/
theorem not_isSquare_baseRepunit_of_mod_four {b n : ℕ} (hb : b % 4 = 2) (hn : 2 ≤ n) :
    ¬ IsSquare (baseRepunit b n) :=
  not_isSquare_of_mod_four (Or.inr (baseRepunit_mod_four_of_mod_four_eq_two hb hn))

/-- Every base-`10` repunit with at least `2` digits is not a perfect square. -/
theorem not_isSquare_baseRepunit_ten {n : ℕ} (hn : 2 ≤ n) : ¬ IsSquare (baseRepunit 10 n) :=
  not_isSquare_baseRepunit_of_mod_four rfl hn

/-- No base-`10` monodigit `d * baseRepunit 10 n` with `1 ≤ d ≤ 9` and `2 ≤ n` is a perfect
square. -/
theorem not_isSquare_digit_mul_baseRepunit_ten {d n : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hn : 2 ≤ n) : ¬ IsSquare (d * baseRepunit 10 n) := by
  have hmod4 : baseRepunit 10 n % 4 = 3 := baseRepunit_mod_four_of_mod_four_eq_two rfl hn
  have hmod10 : baseRepunit 10 n % 10 = 1 := by
    cases n with
    | zero => omega
    | succ m =>
      rw [baseRepunit_succ]
      omega
  interval_cases d
  · exact not_isSquare_of_mod_four (Or.inr (by omega))
  · exact not_isSquare_of_mod_four (Or.inl (by omega))
  · exact not_isSquare_of_mod_ten_eq (Or.inl (by omega))
  · intro hsq
    have h4 : 4 * baseRepunit 10 n = 2 * 2 * baseRepunit 10 n := by ring
    exact not_isSquare_baseRepunit_ten hn (isSquare_of_mul_sq_left (by decide) (h4 ▸ hsq))
  · exact not_isSquare_of_mod_four (Or.inr (by omega))
  · exact not_isSquare_of_mod_four (Or.inl (by omega))
  · exact not_isSquare_of_mod_ten_eq (Or.inr (Or.inl (by omega)))
  · exact not_isSquare_of_mod_ten_eq (Or.inr (Or.inr (by omega)))
  · exact not_isSquare_of_mod_four (Or.inr (by omega))

/-- If `b % 8 = 4` and `2 ≤ n`, then `baseRepunit b n % 8 = 5`. -/
theorem baseRepunit_mod_eight_of_mod_eight_eq_four {b n : ℕ} (hb : b % 8 = 4) (hn : 2 ≤ n) :
    baseRepunit b n % 8 = 5 := by
  have h8 : 8 ∣ b * b := by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (by omega : b % 4 = 0)
    exact ⟨2 * c * c, by rw [hc]; ring⟩
  rw [baseRepunit_mod_of_dvd_sq h8 hn]
  omega

/-- If `b % 8 = 4` and `2 ≤ n`, then `baseRepunit b n` is never a perfect square. -/
theorem not_isSquare_baseRepunit_of_mod_eight_eq_four {b n : ℕ} (hb : b % 8 = 4) (hn : 2 ≤ n) :
    ¬ IsSquare (baseRepunit b n) :=
  not_isSquare_of_mod_eight_eq_five (baseRepunit_mod_eight_of_mod_eight_eq_four hb hn)

/-- If `b % 4 = 2`, `2 ≤ m`, and `Nat.Coprime m n`, then `baseRepunit b m * baseRepunit b n` is
never a perfect square. -/
theorem not_isSquare_mul_baseRepunit_of_coprime {b m n : ℕ} (hb : b % 4 = 2) (hm : 2 ≤ m)
    (hcop : Nat.Coprime m n) : ¬ IsSquare (baseRepunit b m * baseRepunit b n) := by
  intro hsq
  have hb1 : 1 ≤ b := by omega
  have hrcop : Nat.Coprime (baseRepunit b m) (baseRepunit b n) :=
    (coprime_baseRepunit_iff hb1).mpr hcop
  exact not_isSquare_baseRepunit_of_mod_four hb hm (isSquare_left_of_coprime_mul hrcop hsq)

/-- If `b % 4 = 2`, `0 < m`, `0 < n`, `m ≠ n`, and `Nat.gcd m n = 2`, then
`baseRepunit b m * baseRepunit b n` is never a perfect square. -/
theorem not_isSquare_mul_baseRepunit_of_gcd_eq_two {b m n : ℕ} (hb : b % 4 = 2) (hm : 0 < m)
    (hn : 0 < n) (hne : m ≠ n) (hg : Nat.gcd m n = 2) :
    ¬ IsSquare (baseRepunit b m * baseRepunit b n) := by
  intro hsq
  have h2m : 2 ∣ m := hg ▸ Nat.gcd_dvd_left m n
  have h2n : 2 ∣ n := hg ▸ Nat.gcd_dvd_right m n
  obtain ⟨m', rfl⟩ := h2m
  obtain ⟨n', rfl⟩ := h2n
  have hcop : Nat.Coprime m' n' := by
    have h := Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd (2 * m') (2 * n') by omega)
    simpa only [hg, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using h
  have hfac : baseRepunit b (2 * m') * baseRepunit b (2 * n') =
      baseRepunit b 2 * baseRepunit b 2 *
        (baseRepunit (b ^ 2) m' * baseRepunit (b ^ 2) n') := by
    rw [baseRepunit_mul b 2 m', baseRepunit_mul b 2 n']
    ac_rfl
  have hsq' : IsSquare (baseRepunit (b ^ 2) m' * baseRepunit (b ^ 2) n') :=
    isSquare_of_mul_sq_left (baseRepunit_pos (by decide)) (hfac ▸ hsq)
  have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
  have hrcop : Nat.Coprime (baseRepunit (b ^ 2) m') (baseRepunit (b ^ 2) n') :=
    (coprime_baseRepunit_iff hb2_pos).mpr hcop
  have hb2_mod : b ^ 2 % 8 = 4 := by
    have hq : b = 4 * (b / 4) + 2 := by omega
    rw [hq]
    have hrew : (4 * (b / 4) + 2) ^ 2 = 8 * (2 * (b / 4) ^ 2 + 2 * (b / 4)) + 4 := by ring
    rw [hrew]
    omega
  rcases lt_or_gt_of_ne (show m' ≠ n' by omega) with hlt | hgt
  · have hn'2 : 2 ≤ n' := by omega
    have hsq_n : IsSquare (baseRepunit (b ^ 2) n') :=
      isSquare_left_of_coprime_mul hrcop.symm (by rwa [mul_comm])
    exact not_isSquare_baseRepunit_of_mod_eight_eq_four hb2_mod hn'2 hsq_n
  · have hm'2 : 2 ≤ m' := by omega
    have hsq_m : IsSquare (baseRepunit (b ^ 2) m') :=
      isSquare_left_of_coprime_mul hrcop hsq'
    exact not_isSquare_baseRepunit_of_mod_eight_eq_four hb2_mod hm'2 hsq_m

/-! ### Small-length non-squareness laws -/

/-- For every `1 ≤ b`, `baseRepunit b 3 = 1 + b + b ^ 2` is never a perfect square. -/
theorem not_isSquare_baseRepunit_three {b : ℕ} (hb : 1 ≤ b) : ¬ IsSquare (baseRepunit b 3) := by
  have hval : baseRepunit b 3 = 1 + b + b * b := by
    rw [baseRepunit_succ, baseRepunit_succ, baseRepunit_succ, baseRepunit_zero]
    ring
  rw [hval]
  refine not_isSquare_between_sq (a := b) ?_ ?_
  · nlinarith
  · nlinarith

/-- For every even `b` with `2 ≤ b`, `baseRepunit b 4` is never a perfect square. -/
theorem not_isSquare_baseRepunit_four {b : ℕ} (hb : 2 ≤ b) (hbe : Even b) :
    ¬ IsSquare (baseRepunit b 4) := by
  intro hsq
  have hfac : baseRepunit b 4 = (b ^ 2 + 1) * (b + 1) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, baseRepunit_two_mul, baseRepunit_succ, baseRepunit_one]
    ring
  rw [hfac] at hsq
  have hcop : Nat.Coprime (b ^ 2 + 1) (b + 1) := by
    have hrel : b ^ 2 + 1 = 2 + (b + 1) * (b - 1) := by
      have : (b + 1) * (b - 1) = b ^ 2 - 1 := by
        simpa only [one_pow] using (Nat.sq_sub_sq b 1).symm
      have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
      omega
    rw [Nat.Coprime, hrel, mul_comm (b + 1) (b - 1), Nat.gcd_add_mul_right_left]
    obtain ⟨c, rfl⟩ := hbe
    have h2 : Nat.gcd 2 (c + c + 1) ∣ 2 := Nat.gcd_dvd_left _ _
    have hle : Nat.gcd 2 (c + c + 1) ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hpos : 0 < Nat.gcd 2 (c + c + 1) := Nat.gcd_pos_of_pos_left _ (by decide)
    have hne : Nat.gcd 2 (c + c + 1) ≠ 2 := by
      intro heq
      have h2dvd : 2 ∣ c + c + 1 := heq ▸ Nat.gcd_dvd_right _ _
      omega
    omega
  have hsq1 : IsSquare (b ^ 2 + 1) := isSquare_left_of_coprime_mul hcop hsq
  exact not_isSquare_between_sq (a := b) (by nlinarith) (by nlinarith) hsq1

/-- For every `4 ≤ b`, `baseRepunit b 5` is never a perfect square. -/
theorem not_isSquare_baseRepunit_five {b : ℕ} (hb : 4 ≤ b) : ¬ IsSquare (baseRepunit b 5) := by
  intro hsq
  have hsq4 : IsSquare (4 * baseRepunit b 5) := by
    obtain ⟨k, hk⟩ := hsq
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hval : 4 * baseRepunit b 5 = 4 + 4 * b + 4 * b ^ 2 + 4 * b ^ 3 + 4 * b ^ 4 := by
    rw [baseRepunit_succ, baseRepunit_succ, baseRepunit_succ, baseRepunit_succ, baseRepunit_succ,
      baseRepunit_zero]
    ring
  rw [hval] at hsq4
  refine not_isSquare_between_sq (a := 2 * b ^ 2 + b) ?_ ?_ hsq4
  · nlinarith
  · nlinarith

/-! ### Pell-descent obstruction and unconditional decimal repunit product non-squareness -/

private lemma two_pow_add_one_lt_five_pow_succ_succ (k : ℕ) :
    2 ^ k + 1 < 5 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have h5 : 5 ^ (k + 1 + 2) = 5 * 5 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    omega

private lemma five_pow_dvd_or_dvd_succ {m a : ℕ} (h : 5 ^ m ∣ a * (a + 1)) :
    5 ^ m ∣ a ∨ 5 ^ m ∣ a + 1 := by
  have hg_pos : 0 < Nat.gcd 5 a := Nat.gcd_pos_of_pos_left a (by decide)
  have hg_le : Nat.gcd 5 a ≤ 5 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 5 a)
  have hg_mod : 5 % Nat.gcd 5 a = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left 5 a)
  interval_cases hg : Nat.gcd 5 a
  · have hcop : Nat.Coprime (5 ^ m) a := (show Nat.Coprime 5 a from hg).pow_left m
    exact Or.inr (hcop.dvd_of_dvd_mul_left h)
  · omega
  · omega
  · omega
  · have h5a : 5 ∣ a := hg ▸ Nat.gcd_dvd_right 5 a
    obtain ⟨c, rfl⟩ := h5a
    have hcop5 : Nat.Coprime 5 (5 * c + 1) := by
      simp [Nat.Coprime]
    exact Or.inl ((hcop5.pow_left m).dvd_of_dvd_mul_right h)

/-- Pell-descent obstruction: for `2 ≤ b` and even `u`, `b * u ^ 2 ≠ (b - 1) * v ^ 2 + 1` for every
`v : ℕ`. -/
theorem mul_sq_ne_pred_mul_sq_add_one_of_even {b u : ℕ} (hb : 2 ≤ b) (hu : Even u) (v : ℕ) :
    b * u ^ 2 ≠ (b - 1) * v ^ 2 + 1 := by
  induction u using Nat.strongRecOn generalizing v with
  | ind u ih =>
    intro heq
    obtain ⟨c, rfl⟩ := hu
    -- Step 1: Establish positivity and cast the Pell identity to `ℤ` with `u < v`.
    have hu2 : 2 ≤ c + c := by
      rcases eq_zero_or_pos c with rfl | hc
      · simp at heq
      · omega
    have hB : (2 : ℤ) ≤ (b : ℤ) := by omega
    have hU : (2 : ℤ) ≤ ((c + c : ℕ) : ℤ) := by omega
    have hV : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
    have heqZ : (b : ℤ) * ((c + c : ℕ) : ℤ) ^ 2 = ((b : ℤ) - 1) * (v : ℤ) ^ 2 + 1 := by
      have hcast : ((b * (c + c) ^ 2 : ℕ) : ℤ) = (((b - 1) * v ^ 2 + 1 : ℕ) : ℤ) :=
        congrArg Nat.cast heq
      push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at hcast
      exact hcast
    have hUV : ((c + c : ℕ) : ℤ) < (v : ℤ) := by
      by_contra hle
      have hVle : (v : ℤ) ≤ ((c + c : ℕ) : ℤ) := not_lt.mp hle
      have hsq_le : (v : ℤ) ^ 2 ≤ ((c + c : ℕ) : ℤ) ^ 2 := by nlinarith
      have hmul_le : ((b : ℤ) - 1) * (v : ℤ) ^ 2 ≤ ((b : ℤ) - 1) * ((c + c : ℕ) : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith)
      nlinarith
    -- Step 2: Apply the Pell descent transformation `(u', v')` and verify `0 < u' < u`.
    let u'Z : ℤ := (2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ) - 2 * ((b : ℤ) - 1) * (v : ℤ)
    let v'Z : ℤ := 2 * (b : ℤ) * ((c + c : ℕ) : ℤ) - (2 * (b : ℤ) - 1) * (v : ℤ)
    have hu'Z_pos : 0 < u'Z := by
      have hid : ((2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ)) ^ 2 - (2 * ((b : ℤ) - 1) * (v : ℤ)) ^ 2 =
          4 * ((b : ℤ) - 1) * ((b : ℤ) * ((c + c : ℕ) : ℤ) ^ 2 - ((b : ℤ) - 1) * (v : ℤ) ^ 2) +
            ((c + c : ℕ) : ℤ) ^ 2 := by ring
      have hdiff_pos : 0 < ((2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ)) ^ 2 -
          (2 * ((b : ℤ) - 1) * (v : ℤ)) ^ 2 := by nlinarith
      have hsum_pos : 0 < (2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ) +
          2 * ((b : ℤ) - 1) * (v : ℤ) := by nlinarith
      have hfac : ((2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ)) ^ 2 -
          (2 * ((b : ℤ) - 1) * (v : ℤ)) ^ 2 =
          u'Z * ((2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ) + 2 * ((b : ℤ) - 1) * (v : ℤ)) := by
        dsimp [u'Z]
        ring
      nlinarith
    have hu'Z_lt : u'Z < ((c + c : ℕ) : ℤ) := by
      have hmul_lt : 2 * ((b : ℤ) - 1) * ((c + c : ℕ) : ℤ) < 2 * ((b : ℤ) - 1) * (v : ℤ) :=
        mul_lt_mul_of_pos_left hUV (by linarith)
      change (2 * (b : ℤ) - 1) * ((c + c : ℕ) : ℤ) - 2 * ((b : ℤ) - 1) * (v : ℤ) <
        ((c + c : ℕ) : ℤ)
      linarith
    -- Step 3: Lift `(u', v')` back to `ℕ` with `Even u'` and apply strong induction.
    let u' : ℕ := u'Z.natAbs
    let v' : ℕ := v'Z.natAbs
    have hu'_cast : (u' : ℤ) = u'Z := Int.natAbs_of_nonneg hu'Z_pos.le
    have hu'_lt : u' < c + c := by omega
    have hu'_even : Even u' := by
      have h2Z : u'Z = 2 * ((2 * (b : ℤ) - 1) * (c : ℤ) - ((b : ℤ) - 1) * (v : ℤ)) := by
        dsimp [u'Z]
        ring
      exact Nat.even_iff.mpr (by omega)
    have hv'_sq : (v' : ℤ) ^ 2 = v'Z ^ 2 := Int.natAbs_sq v'Z
    have heq'_Z : (b : ℤ) * (u' : ℤ) ^ 2 = ((b : ℤ) - 1) * (v' : ℤ) ^ 2 + 1 := by
      rw [hu'_cast, hv'_sq]
      calc
        (b : ℤ) * u'Z ^ 2 = ((b : ℤ) - 1) * v'Z ^ 2 +
            ((b : ℤ) * ((c + c : ℕ) : ℤ) ^ 2 - ((b : ℤ) - 1) * (v : ℤ) ^ 2) := by
          dsimp [u'Z, v'Z]
          ring
        _ = ((b : ℤ) - 1) * v'Z ^ 2 + 1 := by linarith
    have heq' : b * u' ^ 2 = (b - 1) * v' ^ 2 + 1 := by
      have hcast : ((b * u' ^ 2 : ℕ) : ℤ) = (((b - 1) * v' ^ 2 + 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ b by omega)]
        exact heq'_Z
      exact Int.ofNat.inj hcast
    exact ih u' hu'_lt hu'_even v' heq'

/-- For every even base `2 ≤ b` and odd length `3 ≤ n`, `baseRepunit b n` is never a perfect
square. -/
theorem not_isSquare_baseRepunit_of_even_of_odd {b n : ℕ} (hb : 2 ≤ b) (hbe : Even b)
    (hn : 3 ≤ n) (hno : Odd n) : ¬ IsSquare (baseRepunit b n) := by
  rintro ⟨v, hv⟩
  obtain ⟨k, rfl⟩ := hno
  have hk : 1 ≤ k := by omega
  have hbk_even : Even (b ^ k) := by
    obtain ⟨c, rfl⟩ := hbe
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨(c + c) ^ k' * c, ?_⟩
    rw [pow_succ]
    ring
  have hpell : b * (b ^ k) ^ 2 = (b - 1) * v ^ 2 + 1 := by
    have hmul : (b - 1) * baseRepunit b (2 * k + 1) = b ^ (2 * k + 1) - 1 :=
      mul_baseRepunit_eq_pow_sub_one b (2 * k + 1)
    have hpow : b ^ (2 * k + 1) = b * (b ^ k) ^ 2 := by
      rw [pow_add, pow_one, mul_comm 2 k, pow_mul, mul_comm]
    have hge : 1 ≤ b ^ (2 * k + 1) := Nat.one_le_pow _ b (by omega)
    rw [hv, ← sq] at hmul
    rw [← hpow]
    omega
  exact mul_sq_ne_pred_mul_sq_add_one_of_even hb hbk_even v hpell

/-- For every `1 ≤ m`, `10 ^ m + 1` is never a perfect square. -/
theorem not_isSquare_ten_pow_add_one {m : ℕ} (hm : 1 ≤ m) : ¬ IsSquare (10 ^ m + 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact not_isSquare_between_sq (a := 3) (by decide) (by decide)
  · rintro ⟨z, hz⟩
    -- Step 1: Write `m = 2 + k` and deduce `a * (a + 1) = 2 ^ k * 5 ^ (k + 2)` for `z = 2 * a + 1`.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
    have h10 : 10 ^ (2 + k) = 4 * (2 ^ k * 5 ^ (k + 2)) := by
      calc
        10 ^ (2 + k) = (2 * 5) ^ (k + 2) := by rw [add_comm]; rfl
        _ = 2 ^ (k + 2) * 5 ^ (k + 2) := mul_pow 2 5 (k + 2)
        _ = 4 * (2 ^ k * 5 ^ (k + 2)) := by rw [pow_add]; ring
    have hz_odd : z % 2 = 1 := by
      by_contra hze
      have hz2 : z = 2 * (z / 2) := by omega
      rw [h10, hz2] at hz
      have h4 : 2 * (z / 2) * (2 * (z / 2)) = 4 * ((z / 2) * (z / 2)) := by ring
      omega
    set a := z / 2
    have hza : z = 2 * a + 1 := by omega
    have ha_eq : a * (a + 1) = 2 ^ k * 5 ^ (k + 2) := by
      rw [h10, hza] at hz
      have hexp : (2 * a + 1) * (2 * a + 1) = 4 * (a * (a + 1)) + 1 := by ring
      omega
    -- Step 2: Isolate `5 ^ (k + 2)` in `a` or `a + 1` and refute via `2 ^ k + 1 < 5 ^ (k + 2)`.
    have hdvd5 : 5 ^ (k + 2) ∣ a * (a + 1) := ⟨2 ^ k, by rw [ha_eq, mul_comm]⟩
    have hlt := two_pow_add_one_lt_five_pow_succ_succ k
    have h5pos : 0 < 5 ^ (k + 2) := Nat.pow_pos (by decide)
    rcases five_pow_dvd_or_dvd_succ hdvd5 with ⟨c, ha_c⟩ | ⟨c, ha1_c⟩
    · rcases eq_zero_or_pos c with rfl | hc
      · simp only [mul_zero] at ha_c
        rw [ha_c, zero_mul] at ha_eq
        have hpos : 0 < 2 ^ k * 5 ^ (k + 2) := Nat.mul_pos (Nat.pow_pos (by decide)) h5pos
        omega
      · have hmul : 5 ^ (k + 2) * (c * (a + 1)) = 5 ^ (k + 2) * 2 ^ k := by
          calc
            5 ^ (k + 2) * (c * (a + 1)) = (5 ^ (k + 2) * c) * (a + 1) := (mul_assoc _ _ _).symm
            _ = a * (a + 1) := by rw [← ha_c]
            _ = 5 ^ (k + 2) * 2 ^ k := by rw [ha_eq, mul_comm]
        have hca : c * (a + 1) = 2 ^ k := Nat.eq_of_mul_eq_mul_left h5pos hmul
        have hle1 : a + 1 ≤ c * (a + 1) := Nat.le_mul_of_pos_left _ hc
        have hle2 : 5 ^ (k + 2) ≤ a := by
          rw [ha_c]
          exact Nat.le_mul_of_pos_right _ hc
        omega
    · rcases eq_zero_or_pos c with rfl | hc
      · omega
      · have hmul : 5 ^ (k + 2) * (a * c) = 5 ^ (k + 2) * 2 ^ k := by
          calc
            5 ^ (k + 2) * (a * c) = a * (5 ^ (k + 2) * c) := by ac_rfl
            _ = a * (a + 1) := by rw [← ha1_c]
            _ = 5 ^ (k + 2) * 2 ^ k := by rw [ha_eq, mul_comm]
        have hac : a * c = 2 ^ k := Nat.eq_of_mul_eq_mul_left h5pos hmul
        have hle1 : a ≤ a * c := Nat.le_mul_of_pos_right _ hc
        have hle2 : 5 ^ (k + 2) ≤ a + 1 := by
          rw [ha1_c]
          exact Nat.le_mul_of_pos_right _ hc
        omega

private lemma coprime_pow_add_one_baseRepunit_of_even {b k : ℕ} (hb : 2 ≤ b) (hbe : Even b)
    (hk : 1 ≤ k) : Nat.Coprime (b ^ k + 1) (baseRepunit b k) := by
  set g := Nat.gcd (b ^ k + 1) (baseRepunit b k)
  have hg_sub : g ∣ b ^ k - 1 := by
    rw [← mul_baseRepunit_eq_pow_sub_one b k]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) (b - 1)
  have hg_add : g ∣ b ^ k + 1 := Nat.gcd_dvd_left _ _
  have hpow_ge : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have htwo : (b ^ k - 1) + 2 = b ^ k + 1 := by omega
  have hg2 : g ∣ 2 := (Nat.dvd_add_right hg_sub).mp (htwo ▸ hg_add)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg2 (by decide)
  have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
  have hg_ne2 : g ≠ 2 := by
    intro heq
    have h2add : 2 ∣ b ^ k + 1 := heq ▸ hg_add
    have h2pow : Even (b ^ k) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨c, hc⟩ := hbe
      refine ⟨b ^ k' * c, ?_⟩
      rw [pow_succ, hc]
      ring
    obtain ⟨r, hr⟩ := h2pow
    obtain ⟨s, hs⟩ := h2add
    omega
  change g = 1
  omega

/-- For every `1 ≤ d` and `2 ≤ a`, `baseRepunit (10 ^ d) a` is never a perfect square. -/
theorem not_isSquare_baseRepunit_ten_pow {d a : ℕ} (hd : 1 ≤ d) (ha : 2 ≤ a) :
    ¬ IsSquare (baseRepunit (10 ^ d) a) := by
  have h10_ge : 2 ≤ 10 ^ d :=
    le_trans (by decide : 2 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
  have h10_even : Even (10 ^ d) := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact ⟨5 * 10 ^ d', by rw [pow_succ']; ring⟩
  rcases Nat.even_or_odd a with hae | hao
  · intro hsq
    obtain ⟨k, rfl⟩ := hae
    have hk : 1 ≤ k := by omega
    rw [← two_mul, baseRepunit_two_mul] at hsq
    have hcop : Nat.Coprime ((10 ^ d) ^ k + 1) (baseRepunit (10 ^ d) k) :=
      coprime_pow_add_one_baseRepunit_of_even h10_ge h10_even hk
    have hsq_add : IsSquare (10 ^ (d * k) + 1) := by
      rw [pow_mul]
      exact isSquare_left_of_coprime_mul hcop hsq
    exact not_isSquare_ten_pow_add_one (Nat.mul_pos hd hk) hsq_add
  · have ha3 : 3 ≤ a := by
      obtain ⟨k, rfl⟩ := hao
      omega
    exact not_isSquare_baseRepunit_of_even_of_odd h10_ge h10_even ha3 hao

/-- Unconditional decimal repunit product theorem: for all `1 ≤ m`, `1 ≤ n` with `m ≠ n`,
`baseRepunit 10 m * baseRepunit 10 n` is never a perfect square. -/
theorem not_isSquare_mul_baseRepunit_ten {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    ¬ IsSquare (baseRepunit 10 m * baseRepunit 10 n) := by
  suffices hlt_case : ∀ {x y : ℕ}, 1 ≤ y → y < x →
      ¬ IsSquare (baseRepunit 10 x * baseRepunit 10 y) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · intro hsq
      exact hlt_case hm hlt (by rwa [mul_comm])
    · exact hlt_case hn hgt
  intro x y hy hyx hsq
  set d := Nat.gcd x y
  have hd : 1 ≤ d := Nat.gcd_pos_of_pos_right x hy
  set a := x / d
  set b := y / d
  have hx : d * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hy_eq : d * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hb1 : 1 ≤ b := by
    rcases eq_zero_or_pos b with hb0 | hbp
    · rw [hb0, mul_zero] at hy_eq
      omega
    · exact hbp
  have ha2 : 2 ≤ a := by
    have hba : b < a := by
      by_contra hle
      have hmul_le : d * a ≤ d * b := Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
      omega
    omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have hfac : baseRepunit 10 x * baseRepunit 10 y =
      baseRepunit 10 d * baseRepunit 10 d *
        (baseRepunit (10 ^ d) a * baseRepunit (10 ^ d) b) := by
    rw [← hx, ← hy_eq, baseRepunit_mul 10 d a, baseRepunit_mul 10 d b]
    ac_rfl
  have hsq' : IsSquare (baseRepunit (10 ^ d) a * baseRepunit (10 ^ d) b) :=
    isSquare_of_mul_sq_left (baseRepunit_pos hd) (hfac ▸ hsq)
  have hrcop : Nat.Coprime (baseRepunit (10 ^ d) a) (baseRepunit (10 ^ d) b) :=
    (coprime_baseRepunit_iff (Nat.one_le_pow d 10 (by decide))).mpr hcop
  exact not_isSquare_baseRepunit_ten_pow hd ha2 (isSquare_left_of_coprime_mul hrcop hsq')

/-- For all `1 ≤ m`, `1 ≤ n` with `m ≠ n`, `(10 ^ m - 1) * (10 ^ n - 1)` is never a perfect
square. -/
theorem not_isSquare_mul_ten_pow_sub_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    ¬ IsSquare ((10 ^ m - 1) * (10 ^ n - 1)) := by
  intro hsq
  have hfac : (10 ^ m - 1) * (10 ^ n - 1) =
      9 * 9 * (baseRepunit 10 m * baseRepunit 10 n) := by
    rw [← mul_baseRepunit_eq_pow_sub_one 10 m, ← mul_baseRepunit_eq_pow_sub_one 10 n]
    ring
  exact not_isSquare_mul_baseRepunit_ten hm hn hne
    (isSquare_of_mul_sq_left (by decide : 0 < 9) (hfac ▸ hsq))

/-! ### Concrete witnesses and boundary-sharpness witnesses -/

/-- Concrete evaluation: `baseRepunit 10 3 = 111`. -/
theorem baseRepunit_ten_three_witness : baseRepunit 10 3 = 111 := by
  decide

/-- Concrete GCD evaluation: `Nat.gcd (baseRepunit 10 6) (baseRepunit 10 4) = 11`. -/
theorem gcd_baseRepunit_ten_six_four_witness :
    Nat.gcd (baseRepunit 10 6) (baseRepunit 10 4) = 11 := by
  decide

/-- Sharpness witness for `2 ≤ n` in `not_isSquare_baseRepunit_ten`: `baseRepunit 10 1 = 1` is a
perfect square. -/
theorem isSquare_baseRepunit_ten_one_sharpness_witness : IsSquare (baseRepunit 10 1) :=
  ⟨1, rfl⟩

/-- Sharpness witness for `b % 4 = 2` in `not_isSquare_baseRepunit_of_mod_four` and `4 ≤ b` in
`not_isSquare_baseRepunit_five`: `baseRepunit 3 5 = 121 = 11 * 11` is a perfect square. -/
theorem isSquare_baseRepunit_three_five_sharpness_witness : IsSquare (baseRepunit 3 5) :=
  ⟨11, rfl⟩

/-- Sharpness witness for `Even b` in `not_isSquare_baseRepunit_four`:
`baseRepunit 7 4 = 400 = 20 * 20` is a perfect square. -/
theorem isSquare_baseRepunit_seven_four_sharpness_witness : IsSquare (baseRepunit 7 4) :=
  ⟨20, rfl⟩

/-- Sharpness witness for `Nat.Coprime m n` in `not_isSquare_mul_baseRepunit_of_coprime` and
`Nat.gcd m n = 2` in `not_isSquare_mul_baseRepunit_of_gcd_eq_two`: at `b = 2` (`2 % 4 = 2`) and
`gcd 3 6 = 3`, `baseRepunit 2 3 * baseRepunit 2 6 = 7 * 63 = 441 = 21 * 21` is a perfect square. -/
theorem isSquare_mul_baseRepunit_two_three_six_sharpness_witness :
    IsSquare (baseRepunit 2 3 * baseRepunit 2 6) :=
  ⟨21, rfl⟩

end Nat
