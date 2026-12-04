module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import PaperLib.Data.Nat.Hyperfactorial

/-!
# Integer Double Factorials, Parity Splittings, and Binomial Quotient Identities

This module extends `Mathlib.Data.Nat.Factorial.DoubleFactorial` and
`PaperLib.Data.Nat.Hyperfactorial` with an integer-indexed extension `Int.doubleFactorial`
(returning `1` on negative integers so that `(n + 2)‼ = (n + 2) * n‼` holds from `n ≥ -1`),
closed-form product and parity identities for `Nat.doubleFactorial`, and central, even-index,
and Chebyshev-II binomial quotient identities over `ℕ`, semirings, and characteristic-zero fields.

## Main declarations

* `Int.doubleFactorial`, `Int.doubleFactorial_def`, `Int.doubleFactorial_natCast`,
  `Int.doubleFactorial_zero`, `Int.doubleFactorial_one`, `Int.doubleFactorial_neg_one`,
  `Int.doubleFactorial_of_lt_zero`, `Int.doubleFactorial_pos`, `Int.doubleFactorial_ne_zero`,
  `Int.doubleFactorial_add_two`, `Int.cast_doubleFactorial_add_two`,
  `Int.doubleFactorial_neg_three_witness`: integer-indexed double factorial, recurrence from
  `-1 ≤ n`, ring-cast recurrence, and negative-boundary separation witness at `n = -3`.
* `Nat.doubleFactorial_two_mul_succ_sub_one`, `Nat.doubleFactorial_two_mul_sub_one_eq_prod`,
  `Nat.intDoubleFactorial_two_mul_sub_one`, `Nat.factorial_two_mul`,
  `Nat.factorial_two_mul_eq_intDoubleFactorial`, `Nat.cast_factorial_two_mul`,
  `Nat.cast_factorial_two_mul_eq_intDoubleFactorial`, `Nat.cast_doubleFactorial_two_mul_sub_one`,
  `Nat.cast_intDoubleFactorial_two_mul_sub_one`: odd double-factorial product expansions and
  even-factorial factorizations over `ℕ`, semirings, and characteristic-zero fields.
* `Nat.doubleFactorial_of_even`, `Nat.doubleFactorial_mul_of_odd`,
  `Nat.cast_doubleFactorial_eq_ite`: even and odd parity formulas for `n‼`.
* `Nat.choose_two_mul_mul_doubleFactorial_two_mul`,
  `Nat.choose_two_mul_mul_doubleFactorial_two_mul_eq_intDoubleFactorial`,
  `Nat.cast_choose_two_mul_eq_div`, `Nat.cast_choose_two_mul_eq_intDoubleFactorial_div`,
  `Nat.choose_two_mul_mul_doubleFactorial`, `Nat.choose_two_mul_mul_intDoubleFactorial`,
  `Nat.cast_choose_two_mul_div_choose`,
  `Nat.cast_choose_two_mul_div_choose_eq_intDoubleFactorial`, `Nat.cast_chebyshev_two_norm_mul`:
  central binomial, even-index binomial, and Chebyshev-II normalization identities.
* `Nat.doubleFactorial_zero_witness`, `Nat.doubleFactorial_two_witness`,
  `Nat.doubleFactorial_even_two_ne_sub_one_witness`: concrete witnesses and parity-separation
  non-examples.
-/

@[expose] public section

open scoped Nat

namespace Int

/-! ### Integer-indexed double factorial -/

/-- Integer-indexed double factorial, agreeing with `n.toNat‼` for `0 ≤ n` and taking the
boundary value `1` for `n < 0` (in particular `(-1)‼ = 1`). -/
def doubleFactorial (n : ℤ) : ℕ :=
  if 0 ≤ n then n.toNat‼ else 1

/-- Definitional expansion of `Int.doubleFactorial`. -/
theorem doubleFactorial_def (n : ℤ) :
    doubleFactorial n = if 0 ≤ n then n.toNat‼ else 1 :=
  rfl

/-- On nonnegative integers cast from `ℕ`, `Int.doubleFactorial` agrees with
`Nat.doubleFactorial`. -/
@[simp, grind =]
theorem doubleFactorial_natCast (n : ℕ) : doubleFactorial (n : ℤ) = n‼ := by
  rw [doubleFactorial_def]
  split_ifs with h
  · rw [Int.toNat_natCast]
  · exact absurd (Int.natCast_nonneg n) h

/-- Base value `Int.doubleFactorial 0 = 1`. -/
@[simp]
theorem doubleFactorial_zero : doubleFactorial 0 = 1 :=
  rfl

/-- Base value `Int.doubleFactorial 1 = 1`. -/
@[simp]
theorem doubleFactorial_one : doubleFactorial 1 = 1 :=
  rfl

/-- Boundary value `Int.doubleFactorial (-1) = 1`. -/
@[simp]
theorem doubleFactorial_neg_one : doubleFactorial (-1) = 1 :=
  rfl

/-- On every negative integer `n < 0`, `Int.doubleFactorial n = 1`. -/
theorem doubleFactorial_of_lt_zero {n : ℤ} (hn : n < 0) : doubleFactorial n = 1 := by
  rw [doubleFactorial_def]
  split_ifs with h
  · exact absurd hn (not_lt.mpr h)
  · rfl

/-- Every integer-indexed double factorial is strictly positive. -/
theorem doubleFactorial_pos (n : ℤ) : 0 < doubleFactorial n := by
  rw [doubleFactorial_def]
  split_ifs
  · exact Nat.doubleFactorial_pos _
  · exact zero_lt_one

/-- Every integer-indexed double factorial is nonzero. -/
theorem doubleFactorial_ne_zero (n : ℤ) : doubleFactorial n ≠ 0 :=
  (doubleFactorial_pos n).ne'

/-- Recurrence for `Int.doubleFactorial` valid for all `n ≥ -1`:
`Int.doubleFactorial (n + 2) = (n + 2).toNat * Int.doubleFactorial n`. -/
theorem doubleFactorial_add_two {n : ℤ} (hn : -1 ≤ n) :
    doubleFactorial (n + 2) = (n + 2).toNat * doubleFactorial n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rfl
  · have hn0 : 0 ≤ n := by omega
    have htoNat : (n + 2).toNat = n.toNat + 2 := by omega
    rw [doubleFactorial_def, doubleFactorial_def]
    split_ifs
    · rw [htoNat, Nat.doubleFactorial_add_two]
    · omega

/-- Ring-cast recurrence for `Int.doubleFactorial`: in any ring `R` and for every `n : ℤ` with
`-1 ≤ n`, `(Int.doubleFactorial (n + 2) : R) = ((n : R) + 2) * (Int.doubleFactorial n : R)`. -/
theorem cast_doubleFactorial_add_two {R : Type*} [Ring R] {n : ℤ} (hn : -1 ≤ n) :
    (doubleFactorial (n + 2) : R) = ((n : R) + 2) * (doubleFactorial n : R) := by
  have hcast : ((n + 2).toNat : R) = (n : R) + 2 := by
    have hnonneg : 0 ≤ n + 2 := by omega
    calc
      ((n + 2).toNat : R) = (((n + 2).toNat : ℤ) : R) := (Int.cast_natCast _).symm
      _ = ((n + 2 : ℤ) : R) := by rw [Int.toNat_of_nonneg hnonneg]
      _ = (n : R) + 2 := by push_cast; rfl
  rw [doubleFactorial_add_two hn, Nat.cast_mul, hcast]

/-- Sharpness witness for the lower bound `-1 ≤ n` in `Int.doubleFactorial_add_two` and
`Int.cast_doubleFactorial_add_two`: at `n = -3`, `Int.doubleFactorial (-3) = 1` whereas
`(-1) * Int.doubleFactorial (-1) = -1` and
`(Int.doubleFactorial (-3 + 2) : ℤ) ≠ (-3 + 2) * (Int.doubleFactorial (-3) : ℤ)`. -/
theorem doubleFactorial_neg_three_witness :
    doubleFactorial (-3) = 1 ∧
      (doubleFactorial (-3) : ℤ) ≠ (-1 : ℤ) * (doubleFactorial (-1) : ℤ) ∧
      (doubleFactorial (-3 + 2) : ℤ) ≠ ((-3 : ℤ) + 2) * (doubleFactorial (-3) : ℤ) := by
  decide

end Int

namespace Nat

/-! ### Closed-form products, parity splittings, and factorial identities -/

/-- Index normalization for successor odd double factorials:
`(2 * (n + 1) - 1)‼ = (2 * n + 1)‼`. -/
@[simp]
theorem doubleFactorial_two_mul_succ_sub_one (n : ℕ) : (2 * (n + 1) - 1)‼ = (2 * n + 1)‼ := by
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- Product formula `(2 * n - 1)‼ = ∏ i ∈ Finset.range n, (2 * i + 1)` valid for all
`n : ℕ`. -/
theorem doubleFactorial_two_mul_sub_one_eq_prod (n : ℕ) :
    (2 * n - 1)‼ = ∏ i ∈ Finset.range n, (2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [doubleFactorial_two_mul_succ_sub_one, Nat.doubleFactorial_add_one (2 * n),
      Finset.prod_range_succ, ih, mul_comm]

/-- Compatibility between `Int.doubleFactorial (2 * n - 1)` and `(2 * n - 1)‼` for all `n : ℕ`.
-/
theorem intDoubleFactorial_two_mul_sub_one (n : ℕ) :
    Int.doubleFactorial (2 * (n : ℤ) - 1) = (2 * n - 1)‼ := by
  rcases n with _ | n
  · rfl
  · rw [show 2 * ((n + 1 : ℕ) : ℤ) - 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.doubleFactorial_natCast, doubleFactorial_two_mul_succ_sub_one]

/-- Even-factorial splitting `(2 * n)! = (2 * n - 1)‼ * 2 ^ n * n !` for all `n : ℕ`. -/
theorem factorial_two_mul (n : ℕ) : (2 * n)! = (2 * n - 1)‼ * 2 ^ n * n ! := by
  rcases n with _ | n
  · rfl
  · rw [doubleFactorial_two_mul_succ_sub_one, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      factorial_succ (2 * n + 1), factorial_two_mul_add_one, factorial_succ n, pow_succ]
    ring

/-- Integer-indexed even-factorial splitting
`(2 * n)! = Int.doubleFactorial (2 * n - 1) * 2 ^ n * n !` for all `n : ℕ`. -/
theorem factorial_two_mul_eq_intDoubleFactorial (n : ℕ) :
    (2 * n)! = Int.doubleFactorial (2 * (n : ℤ) - 1) * 2 ^ n * n ! := by
  rw [intDoubleFactorial_two_mul_sub_one, factorial_two_mul]

/-- Semiring-cast even-factorial splitting:
`((2 * n)! : R) = ((2 * n - 1)‼ : R) * 2 ^ n * (n ! : R)`. -/
theorem cast_factorial_two_mul {R : Type*} [Semiring R] (n : ℕ) :
    ((2 * n)! : R) = ((2 * n - 1)‼ : R) * 2 ^ n * (n ! : R) := by
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → R) (factorial_two_mul n)

/-- Semiring-cast integer-indexed even-factorial splitting:
`((2 * n)! : R) = (Int.doubleFactorial (2 * (n : ℤ) - 1) : R) * 2 ^ n * (n ! : R)`. -/
theorem cast_factorial_two_mul_eq_intDoubleFactorial {R : Type*} [Semiring R] (n : ℕ) :
    ((2 * n)! : R) = (Int.doubleFactorial (2 * (n : ℤ) - 1) : R) * 2 ^ n * (n ! : R) := by
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → R) (factorial_two_mul_eq_intDoubleFactorial n)

/-- Quotient representation of `(2 * n - 1)‼` in a characteristic-zero field:
`((2 * n - 1)‼ : K) = ((2 * n)! : K) / (2 ^ n * (n ! : K))`. -/
theorem cast_doubleFactorial_two_mul_sub_one {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((2 * n - 1)‼ : K) = ((2 * n)! : K) / (2 ^ n * (n ! : K)) := by
  have hne : (2 : K) ^ n * (n ! : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n two_ne_zero) (Nat.cast_ne_zero.mpr (factorial_ne_zero n))
  rw [eq_div_iff hne, ← mul_assoc]
  exact (cast_factorial_two_mul (R := K) n).symm

/-- Quotient representation of `Int.doubleFactorial (2 * n - 1)` in a characteristic-zero field:
`(Int.doubleFactorial (2 * (n : ℤ) - 1) : K) = ((2 * n)! : K) / (2 ^ n * (n ! : K))`. -/
theorem cast_intDoubleFactorial_two_mul_sub_one {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (Int.doubleFactorial (2 * (n : ℤ) - 1) : K) = ((2 * n)! : K) / (2 ^ n * (n ! : K)) := by
  rw [intDoubleFactorial_two_mul_sub_one, cast_doubleFactorial_two_mul_sub_one]

/-- Even-index closed form: if `Even n`, then `n‼ = 2 ^ (n / 2) * (n / 2)!`. -/
theorem doubleFactorial_of_even {n : ℕ} (hn : Even n) : n‼ = 2 ^ (n / 2) * (n / 2)! := by
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul, Nat.mul_div_cancel_left k zero_lt_two, doubleFactorial_two_mul]

/-- Odd-index factorial product formula: if `Odd n`, then
`n‼ * (2 ^ ((n - 1) / 2) * ((n - 1) / 2)!) = n !`. -/
theorem doubleFactorial_mul_of_odd {n : ℕ} (hn : Odd n) :
    n‼ * (2 ^ ((n - 1) / 2) * ((n - 1) / 2)!) = n ! := by
  rcases hn with ⟨k, rfl⟩
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv, factorial_two_mul_add_one]
  ring

/-- Parity-branch formula for `(n‼ : K)` in any characteristic-zero field `K`. -/
theorem cast_doubleFactorial_eq_ite {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n‼ : K) =
      if Even n then 2 ^ (n / 2) * ((n / 2)! : K)
      else (n ! : K) / (2 ^ ((n - 1) / 2) * (((n - 1) / 2)! : K)) := by
  split_ifs with heven
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → K) (doubleFactorial_of_even heven)
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hne : (2 : K) ^ ((n - 1) / 2) * (((n - 1) / 2)! : K) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (factorial_ne_zero _))
    rw [eq_div_iff hne]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → K) (doubleFactorial_mul_of_odd hodd)

/-! ### Central binomial, even-index binomial, and Chebyshev-II identities -/

/-- Cleared-denominator central-binomial identity in `ℕ`:
`(2 * n).choose n * (2 * n)‼ = 2 ^ (2 * n) * (2 * n - 1)‼`. -/
theorem choose_two_mul_mul_doubleFactorial_two_mul (n : ℕ) :
    (2 * n).choose n * (2 * n)‼ = 2 ^ (2 * n) * (2 * n - 1)‼ := by
  rcases n with _ | n
  · rfl
  · rw [doubleFactorial_two_mul, doubleFactorial_two_mul_succ_sub_one,
      mul_left_comm _ (2 ^ (n + 1)), choose_two_mul_succ_mul_factorial,
      show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]
    ring

/-- Integer-indexed cleared-denominator central-binomial identity in `ℕ`:
`(2 * n).choose n * (2 * n)‼ = 2 ^ (2 * n) * Int.doubleFactorial (2 * n - 1)`. -/
theorem choose_two_mul_mul_doubleFactorial_two_mul_eq_intDoubleFactorial (n : ℕ) :
    (2 * n).choose n * (2 * n)‼ = 2 ^ (2 * n) * Int.doubleFactorial (2 * (n : ℤ) - 1) := by
  rw [intDoubleFactorial_two_mul_sub_one, choose_two_mul_mul_doubleFactorial_two_mul]

section FieldBinomial

variable {K : Type*} [Field K] [CharZero K]

/-- Central binomial coefficient as a double-factorial ratio in a characteristic-zero field `K`:
`((2 * n).choose n : K) = 2 ^ (2 * n) * ((2 * n - 1)‼ : K) / ((2 * n)‼ : K)`. -/
theorem cast_choose_two_mul_eq_div (n : ℕ) :
    ((2 * n).choose n : K) = 2 ^ (2 * n) * ((2 * n - 1)‼ : K) / ((2 * n)‼ : K) := by
  have hne : ((2 * n)‼ : K) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos (2 * n)).ne'
  rw [eq_div_iff hne]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → K) (choose_two_mul_mul_doubleFactorial_two_mul n)

/-- Central binomial coefficient in terms of `Int.doubleFactorial` over a characteristic-zero
field `K`. -/
theorem cast_choose_two_mul_eq_intDoubleFactorial_div (n : ℕ) :
    ((2 * n).choose n : K) =
      2 ^ (2 * n) * (Int.doubleFactorial (2 * (n : ℤ) - 1) : K) / ((2 * n)‼ : K) := by
  rw [intDoubleFactorial_two_mul_sub_one, cast_choose_two_mul_eq_div]

end FieldBinomial

/-- Cleared-denominator even-index binomial identity in `ℕ`: for `k ≤ n`,
`(2 * n).choose (2 * k) * (2 * k - 1)‼ * (2 * n - 2 * k - 1)‼ = n.choose k * (2 * n - 1)‼`. -/
theorem choose_two_mul_mul_doubleFactorial {n k : ℕ} (hk : k ≤ n) :
    (2 * n).choose (2 * k) * (2 * k - 1)‼ * (2 * n - 2 * k - 1)‼ =
      n.choose k * (2 * n - 1)‼ := by
  have hpos : 0 < 2 ^ n * k ! * (n - k)! :=
    mul_pos (mul_pos (pow_pos zero_lt_two n) (factorial_pos k)) (factorial_pos (n - k))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hpow : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hsub : 2 * n - 2 * k = 2 * (n - k) := by omega
  have hch1 : (2 * n).choose (2 * k) * (2 * k)! * (2 * (n - k))! = (2 * n)! := by
    rw [← hsub]
    exact choose_mul_factorial_mul_factorial (by omega)
  have hch2 : n.choose k * k ! * (n - k)! = n ! :=
    choose_mul_factorial_mul_factorial hk
  calc
    (2 * n).choose (2 * k) * (2 * k - 1)‼ * (2 * n - 2 * k - 1)‼ * (2 ^ n * k ! * (n - k)!)
      = (2 * n).choose (2 * k) * ((2 * k - 1)‼ * 2 ^ k * k !) *
          ((2 * (n - k) - 1)‼ * 2 ^ (n - k) * (n - k)!) := by
          rw [hsub, ← hpow]; ring
    _ = (2 * n).choose (2 * k) * (2 * k)! * (2 * (n - k))! := by
          rw [← factorial_two_mul k, ← factorial_two_mul (n - k)]
    _ = (2 * n)! := hch1
    _ = (2 * n - 1)‼ * 2 ^ n * n ! := factorial_two_mul n
    _ = (2 * n - 1)‼ * 2 ^ n * (n.choose k * k ! * (n - k)!) := by rw [hch2]
    _ = n.choose k * (2 * n - 1)‼ * (2 ^ n * k ! * (n - k)!) := by ring

/-- Integer-indexed cleared-denominator even-index binomial identity in `ℕ`: for `k ≤ n`,
`(2 * n).choose (2 * k) * Int.doubleFactorial (2 * k - 1) * Int.doubleFactorial (2 * (n - k) - 1)
= n.choose k * Int.doubleFactorial (2 * n - 1)`. -/
theorem choose_two_mul_mul_intDoubleFactorial {n k : ℕ} (hk : k ≤ n) :
    (2 * n).choose (2 * k) * Int.doubleFactorial (2 * (k : ℤ) - 1) *
        Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) =
      n.choose k * Int.doubleFactorial (2 * (n : ℤ) - 1) := by
  have hsub : 2 * (n - k) - 1 = 2 * n - 2 * k - 1 := by omega
  rw [intDoubleFactorial_two_mul_sub_one, intDoubleFactorial_two_mul_sub_one,
    intDoubleFactorial_two_mul_sub_one, hsub]
  exact choose_two_mul_mul_doubleFactorial hk

section FieldQuotient

variable {K : Type*} [Field K] [CharZero K]

/-- Even-index binomial quotient in a characteristic-zero field `K`: for `k ≤ n`,
`((2 * n).choose (2 * k) : K) / (n.choose k : K) =
((2 * n - 1)‼ : K) / (((2 * k - 1)‼ : K) * ((2 * n - 2 * k - 1)‼ : K))`. -/
theorem cast_choose_two_mul_div_choose {n k : ℕ} (hk : k ≤ n) :
    ((2 * n).choose (2 * k) : K) / (n.choose k : K) =
      ((2 * n - 1)‼ : K) / (((2 * k - 1)‼ : K) * ((2 * n - 2 * k - 1)‼ : K)) := by
  have hch_ne : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (choose_pos hk).ne'
  have hk_ne : ((2 * k - 1)‼ : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleFactorial_pos (2 * k - 1)).ne'
  have hnk_ne : ((2 * n - 2 * k - 1)‼ : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleFactorial_pos (2 * n - 2 * k - 1)).ne'
  rw [div_eq_div_iff hch_ne (mul_ne_zero hk_ne hnk_ne), ← mul_assoc,
    mul_comm ((2 * n - 1)‼ : K) (n.choose k : K)]
  exact_mod_cast choose_two_mul_mul_doubleFactorial hk

/-- Integer-indexed even-index binomial quotient in a characteristic-zero field `K`: for `k ≤ n`,
`((2 * n).choose (2 * k) : K) / (n.choose k : K)` equals the `Int.doubleFactorial` quotient. -/
theorem cast_choose_two_mul_div_choose_eq_intDoubleFactorial {n k : ℕ} (hk : k ≤ n) :
    ((2 * n).choose (2 * k) : K) / (n.choose k : K) =
      (Int.doubleFactorial (2 * (n : ℤ) - 1) : K) /
        ((Int.doubleFactorial (2 * (k : ℤ) - 1) : K) *
          (Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : K)) := by
  have hsub : 2 * (n - k) - 1 = 2 * n - 2 * k - 1 := by omega
  rw [intDoubleFactorial_two_mul_sub_one, intDoubleFactorial_two_mul_sub_one,
    intDoubleFactorial_two_mul_sub_one, hsub]
  exact cast_choose_two_mul_div_choose hk

/-- Chebyshev-II normalization cancellation in any characteristic-zero field `K`:
`(((2 * n + 1)‼ : K) / (2 ^ n * ((n + 1).factorial : K))) *
(((n + 1 : ℕ) : K) * ((2 * n)‼ : K) / ((2 * n + 1)‼ : K)) = 1`. -/
theorem cast_chebyshev_two_norm_mul (n : ℕ) :
    (((2 * n + 1)‼ : K) / (2 ^ n * ((n + 1).factorial : K))) *
        (((n + 1 : ℕ) : K) * ((2 * n)‼ : K) / ((2 * n + 1)‼ : K)) = 1 := by
  have hodd_ne : ((2 * n + 1)‼ : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleFactorial_pos (2 * n + 1)).ne'
  have hden_ne : (2 : K) ^ n * ((n + 1).factorial : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n two_ne_zero) (Nat.cast_ne_zero.mpr (factorial_ne_zero (n + 1)))
  have hnum : ((n + 1 : ℕ) : K) * ((2 * n)‼ : K) = 2 ^ n * ((n + 1).factorial : K) := by
    have hnat : (n + 1) * (2 * n)‼ = 2 ^ n * (n + 1)! := by
      rw [doubleFactorial_two_mul, factorial_succ]
      ring
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → K) hnat
  rw [hnum, ← mul_div_assoc, div_mul_cancel₀ _ hden_ne, div_self hodd_ne]

end FieldQuotient

/-! ### Concrete witnesses and parity-separation non-examples -/

/-- Boundary witness at `n = 0` for integer-shifted double factorials, central binomial
double-factorial identity, and Chebyshev-II normalization cancellation over `ℚ`. -/
theorem doubleFactorial_zero_witness :
    Int.doubleFactorial (2 * (0 : ℤ) - 1) = 1 ∧
      (2 * 0).choose 0 * (2 * 0)‼ = 2 ^ (2 * 0) * Int.doubleFactorial (2 * (0 : ℤ) - 1) ∧
      (((2 * 0 + 1)‼ : ℚ) / (2 ^ 0 * ((0 + 1).factorial : ℚ))) *
        (((0 + 1 : ℕ) : ℚ) * ((2 * 0)‼ : ℚ) / ((2 * 0 + 1)‼ : ℚ)) = 1 := by
  refine ⟨rfl, rfl, ?_⟩
  simp

/-- Nontrivial witness at `n = 2` (and `k = 1 ≤ 2`) for integer double factorials, central and
even-index binomial quotients, and Chebyshev-II normalization cancellation over `ℚ`. -/
theorem doubleFactorial_two_witness :
    Int.doubleFactorial (2 * (2 : ℤ) - 1) = 3 ∧
      (2 * 2).choose 2 * (2 * 2)‼ = 2 ^ (2 * 2) * Int.doubleFactorial (2 * (2 : ℤ) - 1) ∧
      ((2 * 2).choose (2 * 1) : ℚ) / ((2 : ℕ).choose 1 : ℚ) =
        (Int.doubleFactorial (2 * (2 : ℤ) - 1) : ℚ) /
          ((Int.doubleFactorial (2 * (1 : ℤ) - 1) : ℚ) *
            (Int.doubleFactorial (2 * ((2 - 1 : ℕ) : ℤ) - 1) : ℚ)) ∧
      (((2 * 2 + 1)‼ : ℚ) / (2 ^ 2 * ((2 + 1).factorial : ℚ))) *
        (((2 + 1 : ℕ) : ℚ) * ((2 * 2)‼ : ℚ) / ((2 * 2 + 1)‼ : ℚ)) = 1 := by
  refine ⟨rfl, rfl, ?_, cast_chebyshev_two_norm_mul (K := ℚ) 2⟩
  exact cast_choose_two_mul_div_choose_eq_intDoubleFactorial (K := ℚ) (by decide)

/-- Parity-separation non-examples: `n = 2` is even so `(2 * 2 - 1)‼ ≠ 2‼`, while `n = 3`
(`¬ Even 3`) and `n = 4` (`¬ Odd 4`) separate the domains of `Nat.doubleFactorial_of_even` and
`Nat.doubleFactorial_mul_of_odd`. -/
theorem doubleFactorial_even_two_ne_sub_one_witness :
    Even (2 : ℕ) ∧ (2 * 2 - 1)‼ ≠ (2 : ℕ)‼ ∧
      (¬ Even (3 : ℕ) ∧ (3 : ℕ)‼ ≠ 2 ^ (3 / 2) * (3 / 2)!) ∧
      (¬ Odd (4 : ℕ) ∧
        (4 : ℕ)‼ * (2 ^ ((4 - 1) / 2) * ((4 - 1) / 2)!) ≠ (4 : ℕ)!) := by
  decide

end Nat
