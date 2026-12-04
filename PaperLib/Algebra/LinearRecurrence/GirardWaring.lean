module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.RingTheory.Polynomial.Dickson

/-!
# The Girard--Waring Formula, Dickson Polynomials, and Binomial Orthogonality

This module develops the Girard--Waring integer coefficients `PaperLib.Nat.waringCoeff`, the
division-free Girard--Waring power-sum formula for Lucas sequences `LinearRecurrence.lucasV`,
symmetric powers `x ^ k + y ^ k`, odd-degree differences `x ^ (2 * m + 1) - y ^ (2 * m + 1)`, and
Dickson polynomials `Polynomial.dickson 1 a k` over arbitrary commutative rings, their
characteristic-zero field division forms, and the binomial orthogonality identity over arbitrary
rings.

## Main definitions

* `PaperLib.Nat.waringCoeff`: the Girard--Waring integer coefficients `w(k, i)`.

## Main results

* `PaperLib.Nat.waringCoeff_def`, `PaperLib.Nat.waringCoeff_zero_right`,
  `PaperLib.Nat.waringCoeff_eq_zero_of_lt`, `PaperLib.Nat.waringCoeff_succ_right_of_le`,
  `PaperLib.Nat.waringCoeff_one_right_of_le`, `PaperLib.Nat.waringCoeff_two_mul_of_pos`,
  `PaperLib.Nat.waringCoeff_add_two_succ`: boundary values and Pascal recurrence for `w(k, i)`.
* `PaperLib.Nat.sub_mul_waringCoeff_eq`, `PaperLib.Nat.waringCoeff_cast_eq_div`,
  `PaperLib.Nat.mul_waringCoeff_two_mul_add_one_sub`,
  `PaperLib.Nat.waringCoeff_two_mul_add_one_sub_cast_eq_div`: integer divisibility identities and
  characteristic-zero rational expressions for `PaperLib.Nat.waringCoeff`.
* `PaperLib.LinearRecurrence.lucasV_eq_sum_waringCoeff`: Girard--Waring formula for `lucasV p q k`
  (`1 ≤ k`) over any commutative ring `R`.
* `PaperLib.pow_add_pow_eq_sum_waringCoeff`, `PaperLib.pow_add_pow_eq_sum_div`: Girard--Waring
  power-sum formulas for `x ^ k + y ^ k` (`1 ≤ k`) over commutative rings and characteristic-zero
  fields.
* `PaperLib.pow_sub_pow_odd_eq_sum_waringCoeff`, `PaperLib.pow_sub_pow_odd_eq_sum_div`:
  odd-difference Girard--Waring formulas for `x ^ (2 * m + 1) - y ^ (2 * m + 1)` over commutative
  rings and characteristic-zero fields.
* `PaperLib.Polynomial.dickson_one_eq_lucasV`,
  `PaperLib.Polynomial.dickson_one_eq_sum_waringCoeff`: identification of Dickson polynomials of
  the first kind `Polynomial.dickson 1 a k` with `lucasV X (C a) k` and their explicit
  Girard--Waring polynomial expansion.
* `PaperLib.Finset.sum_Icc_neg_one_pow_mul_choose_mul_choose`,
  `PaperLib.Finset.sum_Icc_neg_one_pow_mul_choose_mul_choose_of_lt`: binomial orthogonality
  identity over any ring `R`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Clarendon Press, Oxford,
  1995. DOI: `10.1093/oso/9780198534891.001.0001`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
  DOI: `10.1017/cbo9780511525926`.
* H. W. Gould, *The Girard-Waring Power Sum Formulas for Symmetric Functions, and Fibonacci
  Sequences*, The Fibonacci Quarterly 37 (1999), no. 2, 135--140.
  DOI: `10.1080/00150517.1999.12428871`.
-/

public section

namespace PaperLib

namespace Nat

/-! ### Girard--Waring coefficients `PaperLib.Nat.waringCoeff` -/

/-- The Girard--Waring integer coefficient `w(k, i)`, equal to `1` for `i = 0`, to
`Nat.choose (k - i) i + Nat.choose (k - i - 1) (i - 1)` for `1 ≤ i` with `2 * i ≤ k`, and to
`0` for `2 * i > k`. -/
@[expose]
def waringCoeff (k i : ℕ) : ℕ :=
  if 2 * i ≤ k then
    if i = 0 then 1 else (k - i).choose i + (k - i - 1).choose (i - 1)
  else 0

/-- Definitional unfolding equation for `PaperLib.Nat.waringCoeff`. -/
theorem waringCoeff_def (k i : ℕ) :
    waringCoeff k i =
      if 2 * i ≤ k then
        if i = 0 then 1 else (k - i).choose i + (k - i - 1).choose (i - 1)
      else 0 :=
  rfl

/-- At `i = 0`, the Girard--Waring coefficient `w(k, 0)` equals `1` for every `k : ℕ`. -/
@[simp, grind =]
theorem waringCoeff_zero_right (k : ℕ) : waringCoeff k 0 = 1 := by
  simp [waringCoeff_def]

/-- Whenever `k < 2 * i`, the Girard--Waring coefficient `w(k, i)` vanishes. -/
@[simp, grind =]
theorem waringCoeff_eq_zero_of_lt {k i : ℕ} (h : k < 2 * i) : waringCoeff k i = 0 := by
  simp [waringCoeff_def, Nat.not_le_of_lt h]

/-- Evaluation of `PaperLib.Nat.waringCoeff k (i + 1)` in the nonzero range `2 * (i + 1) ≤ k`. -/
theorem waringCoeff_succ_right_of_le {k i : ℕ} (h : 2 * (i + 1) ≤ k) :
    waringCoeff k (i + 1) = (k - (i + 1)).choose (i + 1) + (k - (i + 1) - 1).choose i := by
  simp [waringCoeff_def, h]

/-- For `2 ≤ k`, the linear Girard--Waring coefficient `w(k, 1)` equals `k`. -/
theorem waringCoeff_one_right_of_le {k : ℕ} (hk : 2 ≤ k) : waringCoeff k 1 = k := by
  rw [waringCoeff_succ_right_of_le hk, Nat.choose_one_right, Nat.choose_zero_right]
  omega

/-- For `0 < m`, the middle Girard--Waring coefficient `w(2 * m, m)` equals `2`. -/
theorem waringCoeff_two_mul_of_pos {m : ℕ} (hm : 0 < m) : waringCoeff (2 * m) m = 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  rw [waringCoeff_succ_right_of_le (by omega)]
  have h1 : 2 * (j + 1) - (j + 1) = j + 1 := by omega
  rw [h1, Nat.add_one_sub_one, Nat.choose_self, Nat.choose_self]

/-- Pascal-type recurrence for Girard--Waring coefficients: for `1 ≤ k` and all `i : ℕ`,
`w(k + 2, i + 1) = w(k + 1, i + 1) + w(k, i)`. -/
theorem waringCoeff_add_two_succ {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    waringCoeff (k + 2) (i + 1) = waringCoeff (k + 1) (i + 1) + waringCoeff k i := by
  cases i with
  | zero =>
    rw [waringCoeff_one_right_of_le (by omega), waringCoeff_one_right_of_le (by omega),
      waringCoeff_zero_right]
  | succ j =>
    rcases lt_trichotomy (k + 2) (2 * (j + 2)) with hlt | heq | hgt
    · rw [waringCoeff_eq_zero_of_lt hlt, waringCoeff_eq_zero_of_lt (by omega),
        waringCoeff_eq_zero_of_lt (by omega)]
    · have hk2 : k = 2 * (j + 1) := by omega
      rw [heq, waringCoeff_two_mul_of_pos (by omega), waringCoeff_eq_zero_of_lt (by omega),
        hk2, waringCoeff_two_mul_of_pos (by omega), zero_add]
    · have h1 : 2 * (j + 2) ≤ k + 2 := by omega
      have h2 : 2 * (j + 2) ≤ k + 1 := by omega
      have h3 : 2 * (j + 1) ≤ k := by omega
      rw [waringCoeff_succ_right_of_le h1, waringCoeff_succ_right_of_le h2,
        waringCoeff_succ_right_of_le h3]
      set n := k - (j + 2)
      have ha1 : k + 2 - (j + 2) = n + 2 := by omega
      have hb1 : k + 1 - (j + 2) = n + 1 := by omega
      have hc1 : k - (j + 1) = n + 1 := by omega
      rw [ha1, hb1, hc1, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
        Nat.choose_succ_succ' (n + 1) (j + 1), Nat.choose_succ_succ' n j]
      omega

/-- Fundamental integer relation `(k - i) * w(k, i) = k * (k - i).choose i` for all
`k, i : ℕ`. -/
theorem sub_mul_waringCoeff_eq (k i : ℕ) :
    (k - i) * waringCoeff k i = k * (k - i).choose i := by
  cases i with
  | zero => simp
  | succ j =>
    rcases lt_or_ge k (2 * (j + 1)) with hk | hk
    · have hlt : k - (j + 1) < j + 1 := by omega
      rw [waringCoeff_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero]
    · rw [waringCoeff_succ_right_of_le hk]
      set n := k - (j + 1) - 1
      have hsub : k - (j + 1) = n + 1 := by omega
      have hk_eq : k = (n + 1) + (j + 1) := by omega
      rw [hsub, hk_eq]
      have hmul := Nat.add_one_mul_choose_eq n j
      linarith

/-- Odd-difference integer relation
`(2 * i + 1) * w(2 * m + 1, m - i) = (2 * m + 1) * (m + i).choose (2 * i)` for `i ≤ m`. -/
theorem mul_waringCoeff_two_mul_add_one_sub {m i : ℕ} (hi : i ≤ m) :
    (2 * i + 1) * waringCoeff (2 * m + 1) (m - i) =
      (2 * m + 1) * (m + i).choose (2 * i) := by
  have hsub := sub_mul_waringCoeff_eq (2 * m + 1) (m - i)
  have h1 : 2 * m + 1 - (m - i) = m + i + 1 := by omega
  have h2 : m + i + 1 - (m - i) = 2 * i + 1 := by omega
  rw [h1] at hsub
  have hsymm : (m + i + 1).choose (m - i) = (m + i + 1).choose (2 * i + 1) := by
    rw [← Nat.choose_symm (by omega : m - i ≤ m + i + 1), h2]
  have hmul := Nat.add_one_mul_choose_eq (m + i) (2 * i)
  apply Nat.mul_left_cancel (Nat.succ_pos (m + i))
  calc
    (m + i + 1) * ((2 * i + 1) * waringCoeff (2 * m + 1) (m - i))
      = (2 * i + 1) * ((m + i + 1) * waringCoeff (2 * m + 1) (m - i)) := by ring
    _ = (2 * i + 1) * ((2 * m + 1) * (m + i + 1).choose (m - i)) := by rw [hsub]
    _ = (2 * m + 1) * ((m + i + 1).choose (2 * i + 1) * (2 * i + 1)) := by
      rw [hsymm]
      ring
    _ = (2 * m + 1) * ((m + i + 1) * (m + i).choose (2 * i)) := by rw [← hmul]
    _ = (m + i + 1) * ((2 * m + 1) * (m + i).choose (2 * i)) := by ring

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field `K` of characteristic zero, for `1 ≤ k` and `2 * i ≤ k`, the cast
Girard--Waring coefficient equals `k / (k - i) * (k - i).choose i`. -/
theorem waringCoeff_cast_eq_div {k i : ℕ} (hk : 1 ≤ k) (hi : 2 * i ≤ k) :
    (waringCoeff k i : K) = (k : K) / ((k : K) - (i : K)) * ((k - i).choose i : K) := by
  have hki_lt : i < k := by omega
  have hpos : 0 < k - i := Nat.sub_pos_of_lt hki_lt
  have hne : (k : K) - (i : K) ≠ 0 := by
    rw [← Nat.cast_sub hki_lt.le]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hcast := congrArg (Nat.cast : ℕ → K) (sub_mul_waringCoeff_eq k i)
  push_cast [Nat.cast_sub hki_lt.le] at hcast
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hne]
  linear_combination -hcast

/-- Over a field `K` of characteristic zero, for `i ≤ m`, the cast odd-indexed Girard--Waring
coefficient equals `(2 * m + 1) / (2 * i + 1) * (m + i).choose (2 * i)`. -/
theorem waringCoeff_two_mul_add_one_sub_cast_eq_div {m i : ℕ} (hi : i ≤ m) :
    (waringCoeff (2 * m + 1) (m - i) : K) =
      (2 * (m : K) + 1) / (2 * (i : K) + 1) * ((m + i).choose (2 * i) : K) := by
  have hne : (2 * (i : K) + 1) ≠ 0 := by
    exact_mod_cast (by omega : 2 * i + 1 ≠ 0)
  have hcast := congrArg (Nat.cast : ℕ → K) (mul_waringCoeff_two_mul_add_one_sub hi)
  push_cast at hcast
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hne]
  linear_combination -hcast

end Field

end Nat

section
open LinearRecurrence

namespace LinearRecurrence

/-! ### Girard--Waring formula for Lucas sequences `lucasV` -/

/-- **Girard--Waring formula for `lucasV`.** Over any commutative ring `R`, for `1 ≤ k`,
`lucasV p q k = ∑ i ∈ Finset.range (k / 2 + 1), (-1) ^ i * w(k, i) * p ^ (k - 2 * i) * q ^ i`. -/
theorem lucasV_eq_sum_waringCoeff {R : Type*} [CommRing R] (p q : R) {k : ℕ} (hk : 1 ≤ k) :
    lucasV p q k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ i * (Nat.waringCoeff k i : R) * p ^ (k - 2 * i) * q ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, Nat.waringCoeff_zero_right, Nat.cast_one, mul_zero,
      Nat.sub_zero, one_mul, mul_one, pow_one, Nat.waringCoeff_one_right_of_le (le_refl 2),
      Nat.cast_ofNat, Nat.sub_self, pow_zero]
    rw [show lucasV p q 2 = p * lucasV p q 1 - q * lucasV p q 0 from lucasV_add_two p q 0]
    simp only [lucasV_one, lucasV_zero]
    ring
  | more m ih0 ih1 =>
    have hrec : lucasV p q (m + 3) = p * lucasV p q (m + 2) - q * lucasV p q (m + 1) :=
      lucasV_add_two p q (m + 1)
    rw [hrec, ih1, ih0]
    have hdiv : (m + 3) / 2 = (m + 1) / 2 + 1 := by omega
    let f : ℕ → ℕ → R := fun n i ↦
      (-1 : R) ^ i * (Nat.waringCoeff n i : R) * p ^ (n - 2 * i) * q ^ i
    change p * (∑ i ∈ Finset.range ((m + 2) / 2 + 1), f (m + 2) i) -
        q * (∑ i ∈ Finset.range ((m + 1) / 2 + 1), f (m + 1) i) =
      ∑ i ∈ Finset.range ((m + 3) / 2 + 1), f (m + 3) i
    rw [hdiv, Finset.sum_range_succ' (f (m + 3)) ((m + 1) / 2 + 1)]
    have h0 : f (m + 3) 0 = p * f (m + 2) 0 := by
      simp [f, pow_succ']
    have hstep (i : ℕ) (hi : i ∈ Finset.range ((m + 1) / 2 + 1)) :
        f (m + 3) (i + 1) = p * f (m + 2) (i + 1) - q * f (m + 1) i := by
      have hi_le : i ≤ (m + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2i : 2 * i ≤ m + 1 := by omega
      have hw : Nat.waringCoeff (m + 3) (i + 1) =
          Nat.waringCoeff (m + 2) (i + 1) + Nat.waringCoeff (m + 1) i :=
        Nat.waringCoeff_add_two_succ (by omega : 1 ≤ m + 1) i
      dsimp only [f]
      rw [hw, Nat.cast_add]
      have hexp1 : m + 3 - 2 * (i + 1) = m + 1 - 2 * i := by omega
      rcases lt_or_ge (m + 2) (2 * (i + 1)) with hlt | hle
      · rw [Nat.waringCoeff_eq_zero_of_lt hlt, Nat.cast_zero]
        simp only [mul_zero, zero_mul, zero_add]
        rw [hexp1, pow_succ, pow_succ]
        ring
      · have hexp2 : m + 3 - 2 * (i + 1) = (m + 2 - 2 * (i + 1)) + 1 := by omega
        rw [hexp1]
        have hp : p ^ (m + 1 - 2 * i) = p * p ^ (m + 2 - 2 * (i + 1)) := by
          rw [← hexp1, hexp2, pow_succ']
        rw [hp, pow_succ (-1 : R) i, pow_succ q i]
        ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, h0]
    have hp_extend :
        (∑ i ∈ Finset.range ((m + 1) / 2 + 1), p * f (m + 2) (i + 1)) + p * f (m + 2) 0 =
          p * ∑ i ∈ Finset.range ((m + 2) / 2 + 1), f (m + 2) i := by
      rw [← Finset.sum_range_succ' (fun i ↦ p * f (m + 2) i) ((m + 1) / 2 + 1), ← Finset.mul_sum]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr1 : (r + r + 2) / 2 = r + 1 := by omega
        have hr2 : (r + r + 1) / 2 = r := by omega
        rw [hr1, hr2]
      · have hr1 : (2 * r + 1 + 2) / 2 = r + 1 := by omega
        have hr2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        rw [hr1, hr2, Finset.sum_range_succ (f (2 * r + 1 + 2)) (r + 2)]
        have hzero : f (2 * r + 1 + 2) (r + 2) = 0 := by
          simp [f, Nat.waringCoeff_eq_zero_of_lt (by omega : 2 * r + 1 + 2 < 2 * (r + 2))]
        rw [hzero, add_zero]
    have hq_eq : ∑ i ∈ Finset.range ((m + 1) / 2 + 1), q * f (m + 1) i =
        q * ∑ i ∈ Finset.range ((m + 1) / 2 + 1), f (m + 1) i := by
      rw [← Finset.mul_sum]
    rw [sub_add_eq_add_sub, hp_extend, hq_eq]

end LinearRecurrence

end

/-! ### Girard--Waring power-sum and odd-difference formulas -/

section CommRing

variable {R : Type*} [CommRing R]

/-- **Girard--Waring power-sum formula over a commutative ring.** For any `x, y : R` and `1 ≤ k`,
`x ^ k + y ^ k` equals
`∑ i ∈ Finset.range (k / 2 + 1), (-1) ^ i * w(k, i) * (x + y) ^ (k - 2 * i) * (x * y) ^ i`. -/
theorem pow_add_pow_eq_sum_waringCoeff (x y : R) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k + y ^ k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ i * (Nat.waringCoeff k i : R) * (x + y) ^ (k - 2 * i) * (x * y) ^ i := by
  rw [← LinearRecurrence.lucasV_eq_add_pow, LinearRecurrence.lucasV_eq_sum_waringCoeff _ _ hk]

/-- **Odd-difference Girard--Waring formula over a commutative ring.** For any `x, y : R` and
`m : ℕ`, `x ^ (2 * m + 1) - y ^ (2 * m + 1)` equals
`∑ i ∈ Finset.range (m + 1), w(2 * m + 1, m - i) * (x - y) ^ (2 * i + 1) * (x * y) ^ (m - i)`. -/
theorem pow_sub_pow_odd_eq_sum_waringCoeff (x y : R) (m : ℕ) :
    x ^ (2 * m + 1) - y ^ (2 * m + 1) =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.waringCoeff (2 * m + 1) (m - i) : R) * (x - y) ^ (2 * i + 1) * (x * y) ^ (m - i) := by
  have h := pow_add_pow_eq_sum_waringCoeff x (-y) (by omega : 1 ≤ 2 * m + 1)
  have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
  rw [hodd.neg_pow, ← sub_eq_add_neg, show (2 * m + 1) / 2 + 1 = m + 1 by omega] at h
  rw [h, ← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hrefl : m + 1 - 1 - i = m - i := by omega
  have hexp : 2 * m + 1 - 2 * (m - i) = 2 * i + 1 := by omega
  rw [hrefl, hexp, ← sub_eq_add_neg, mul_neg, neg_pow (x * y)]
  have hsign : (-1 : R) ^ (m - i) * (-1 : R) ^ (m - i) = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨m - i, by omega⟩]
  calc
    (-1 : R) ^ (m - i) * (Nat.waringCoeff (2 * m + 1) (m - i) : R) * (x - y) ^ (2 * i + 1) *
        ((-1 : R) ^ (m - i) * (x * y) ^ (m - i))
      = ((-1 : R) ^ (m - i) * (-1 : R) ^ (m - i)) *
          ((Nat.waringCoeff (2 * m + 1) (m - i) : R) * (x - y) ^ (2 * i + 1) *
            (x * y) ^ (m - i)) := by ring
    _ = (Nat.waringCoeff (2 * m + 1) (m - i) : R) * (x - y) ^ (2 * i + 1) *
          (x * y) ^ (m - i) := by rw [hsign, one_mul]

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- **Girard--Waring power-sum formula over a characteristic-zero field.** For any `x, y : K` and
`1 ≤ k`, `x ^ k + y ^ k` equals
`∑ i ∈ Finset.range (k / 2 + 1), (-1) ^ i * (k / (k - i)) * (k - i).choose i *`
`(x + y) ^ (k - 2 * i) * (x * y) ^ i`. -/
theorem pow_add_pow_eq_sum_div (x y : K) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k + y ^ k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : K) ^ i * ((k : K) / ((k : K) - (i : K)) * ((k - i).choose i : K)) *
          (x + y) ^ (k - 2 * i) * (x * y) ^ i := by
  rw [pow_add_pow_eq_sum_waringCoeff x y hk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h2i : 2 * i ≤ k := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  rw [Nat.waringCoeff_cast_eq_div hk h2i]

/-- **Odd-difference Girard--Waring formula over a characteristic-zero field.** For any `x, y : K`
and `m : ℕ`, `x ^ (2 * m + 1) - y ^ (2 * m + 1)` equals
`∑ i ∈ Finset.range (m + 1), ((2 * m + 1) / (2 * i + 1)) * (m + i).choose (2 * i) *`
`(x - y) ^ (2 * i + 1) * (x * y) ^ (m - i)`. -/
theorem pow_sub_pow_odd_eq_sum_div (x y : K) (m : ℕ) :
    x ^ (2 * m + 1) - y ^ (2 * m + 1) =
      ∑ i ∈ Finset.range (m + 1),
        ((2 * (m : K) + 1) / (2 * (i : K) + 1) * ((m + i).choose (2 * i) : K)) *
          (x - y) ^ (2 * i + 1) * (x * y) ^ (m - i) := by
  rw [pow_sub_pow_odd_eq_sum_waringCoeff x y m]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.waringCoeff_two_mul_add_one_sub_cast_eq_div him]

end Field

section
open Polynomial
open scoped Polynomial

namespace Polynomial

/-! ### Dickson polynomials via Girard--Waring -/

/-- The `k`-th Dickson polynomial of the first kind `Polynomial.dickson 1 a k` equals the Lucas
sequence `LinearRecurrence.lucasV Polynomial.X (Polynomial.C a) k` in `R[X]`. -/
theorem dickson_one_eq_lucasV {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    dickson 1 a k = LinearRecurrence.lucasV X (C a) k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [dickson_zero, LinearRecurrence.lucasV_zero]
    norm_num
  | one =>
    rw [dickson_one, LinearRecurrence.lucasV_one]
  | more k ih0 ih1 =>
    rw [dickson_add_two, LinearRecurrence.lucasV_add_two, ih0, ih1]

/-- **Explicit Girard--Waring expansion of the Dickson polynomial `dickson 1 a k`.** For any
commutative ring `R`, `a : R`, and `1 ≤ k`, `dickson 1 a k` equals
`∑ i ∈ Finset.range (k / 2 + 1), (-1) ^ i * C (w(k, i) * a ^ i) * X ^ (k - 2 * i)`. -/
theorem dickson_one_eq_sum_waringCoeff {R : Type*} [CommRing R] (a : R) {k : ℕ} (hk : 1 ≤ k) :
    dickson 1 a k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R[X]) ^ i * C ((Nat.waringCoeff k i : R) * a ^ i) * X ^ (k - 2 * i) := by
  rw [dickson_one_eq_lucasV, LinearRecurrence.lucasV_eq_sum_waringCoeff _ _ hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C_mul, map_natCast, C_pow]
  ring

end Polynomial

end

section
open Finset

namespace Finset

/-! ### Binomial orthogonality -/

/-- **Binomial orthogonality identity over any ring.** For all `j, k : ℕ` and any ring `R`,
`∑ i ∈ Finset.Icc j k, (-1 : R) ^ (k - i) * (i.choose j : R) * (k.choose i : R)` equals
`if j = k then 1 else 0`. -/
theorem sum_Icc_neg_one_pow_mul_choose_mul_choose {R : Type*} [Ring R] (j k : ℕ) :
    ∑ i ∈ Icc j k, (-1 : R) ^ (k - i) * (i.choose j : R) * (k.choose i : R) =
      if j = k then 1 else 0 := by
  have hint :
      ∑ i ∈ Icc j k, (-1 : ℤ) ^ (k - i) * (i.choose j : ℤ) * (k.choose i : ℤ) =
        if j = k then (1 : ℤ) else 0 := by
    rcases lt_or_ge k j with hkj | hjk
    · rw [Icc_eq_empty_of_lt hkj, sum_empty, ite_eq_right hkj.ne']
    · have hterm :
          ∑ i ∈ Icc j k, (-1 : ℤ) ^ (k - i) * (i.choose j : ℤ) * (k.choose i : ℤ) =
            (k.choose j : ℤ) *
              ∑ i ∈ Icc j k, (-1 : ℤ) ^ (k - i) * ((k - j).choose (i - j) : ℤ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hji : j ≤ i := (mem_Icc.mp hi).1
        have hmul := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul hji (n := k))
        push_cast at hmul
        linear_combination (-1 : ℤ) ^ (k - i) * hmul
      rw [hterm]
      have hrefl :
          ∑ i ∈ Icc j k, (-1 : ℤ) ^ (k - i) * ((k - j).choose (i - j) : ℤ) =
            ∑ m ∈ range (k - j + 1), (-1 : ℤ) ^ m * ((k - j).choose m : ℤ) := by
        rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
          show k + 1 - j = k - j + 1 by omega, ← sum_range_reflect _ (k - j + 1)]
        refine sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k - j := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have h1 : k - (j + (k - j + 1 - 1 - m)) = m := by omega
        have h2 : j + (k - j + 1 - 1 - m) - j = k - j - m := by omega
        rw [h1, h2, Nat.choose_symm hmk]
      rw [hrefl, Int.alternating_sum_range_choose]
      by_cases heq : j = k
      · subst heq
        simp
      · have hne : k - j ≠ 0 := by omega
        simp [heq, hne]
  have hcast := congrArg (Int.castRingHom R) hint
  rw [map_sum, apply_ite (Int.castRingHom R), map_one, map_zero] at hcast
  simpa only [map_mul, map_pow, map_neg, map_one, eq_intCast, Int.cast_natCast] using hcast

/-- Off-diagonal vanishing in binomial orthogonality: for `j < k` and any ring `R`,
`∑ i ∈ Finset.Icc j k, (-1 : R) ^ (k - i) * (i.choose j : R) * (k.choose i : R) = 0`. -/
theorem sum_Icc_neg_one_pow_mul_choose_mul_choose_of_lt {R : Type*} [Ring R] {j k : ℕ}
    (hjk : j < k) :
    ∑ i ∈ Icc j k, (-1 : R) ^ (k - i) * (i.choose j : R) * (k.choose i : R) = 0 := by
  rw [sum_Icc_neg_one_pow_mul_choose_mul_choose, ite_eq_right hjk.ne]

end Finset

end

/-! ### Non-vacuity and sharpness witnesses on `ℤ` and `ℚ` -/

/-- Sharpness at `k = 0`: `lucasV p q 0 = 2 ≠ 1`, whereas the `k = 0` Girard--Waring sum evaluates
to `1`. -/
example (p q : ℤ) :
    LinearRecurrence.lucasV p q 0 = 2 ∧
      (∑ i ∈ Finset.range (0 / 2 + 1),
        (-1 : ℤ) ^ i * (Nat.waringCoeff 0 i : ℤ) * p ^ (0 - 2 * i) * q ^ i) = 1 ∧
      LinearRecurrence.lucasV p q 0 ≠
        ∑ i ∈ Finset.range (0 / 2 + 1),
          (-1 : ℤ) ^ i * (Nat.waringCoeff 0 i : ℤ) * p ^ (0 - 2 * i) * q ^ i := by
  simp

/-- Concrete `k = 3, 4, 5` checks for `pow_add_pow_eq_sum_waringCoeff` and
`pow_sub_pow_odd_eq_sum_waringCoeff` over `ℤ`. -/
example (x y : ℤ) :
    x ^ 3 + y ^ 3 = (x + y) ^ 3 - 3 * (x + y) * (x * y) ∧
      x ^ 4 + y ^ 4 = (x + y) ^ 4 - 4 * (x + y) ^ 2 * (x * y) + 2 * (x * y) ^ 2 ∧
      x ^ 5 + y ^ 5 =
        (x + y) ^ 5 - 5 * (x + y) ^ 3 * (x * y) + 5 * (x + y) * (x * y) ^ 2 ∧
      x ^ 5 - y ^ 5 =
        5 * (x - y) * (x * y) ^ 2 + 5 * (x - y) ^ 3 * (x * y) + (x - y) ^ 5 := by
  have h3 := pow_add_pow_eq_sum_waringCoeff x y (by omega : 1 ≤ 3)
  have h4 := pow_add_pow_eq_sum_waringCoeff x y (by omega : 1 ≤ 4)
  have h5 := pow_add_pow_eq_sum_waringCoeff x y (by omega : 1 ≤ 5)
  have hs5 := pow_sub_pow_odd_eq_sum_waringCoeff x y 2
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.waringCoeff_def] at h3 h4 h5 hs5
  norm_num at h3 h4 h5 hs5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h3]; ring
  · rw [h4]; ring
  · rw [h5]; ring
  · exact hs5

/-- Concrete `k = 3, 4, 5` checks over `ℚ` for the division formulas `pow_add_pow_eq_sum_div`
and `pow_sub_pow_odd_eq_sum_div`, plus `PaperLib.Polynomial.dickson_one_eq_sum_waringCoeff` and
binomial orthogonality on `ℤ`. -/
example :
    ((2 : ℚ) ^ 3 + 3 ^ 3 = 35 ∧ (2 : ℚ) ^ 4 + 3 ^ 4 = 97 ∧ (2 : ℚ) ^ 5 - 3 ^ 5 = -211) ∧
      Polynomial.dickson 1 (1 : ℤ) 4 = Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2 ∧
      (∑ i ∈ Finset.Icc 1 4, (-1 : ℤ) ^ (4 - i) * (i.choose 1 : ℤ) * (Nat.choose 4 i : ℤ)) = 0 ∧
      (∑ i ∈ Finset.Icc 3 3,
        (-1 : ℤ) ^ (3 - i) * (i.choose 3 : ℤ) * (Nat.choose 3 i : ℤ)) = 1 := by
  have h3 := pow_add_pow_eq_sum_div (2 : ℚ) 3 (by omega : 1 ≤ 3)
  have h4 := pow_add_pow_eq_sum_div (2 : ℚ) 3 (by omega : 1 ≤ 4)
  have h5 := pow_sub_pow_odd_eq_sum_div (2 : ℚ) 3 2
  have hd := Polynomial.dickson_one_eq_sum_waringCoeff (1 : ℤ) (by omega : 1 ≤ 4)
  have ho1 := Finset.sum_Icc_neg_one_pow_mul_choose_mul_choose_of_lt (R := ℤ) (by omega : 1 < 4)
  have ho2 := Finset.sum_Icc_neg_one_pow_mul_choose_mul_choose (R := ℤ) 3 3
  have hw1 : Nat.waringCoeff 4 1 = 4 := by norm_num [Nat.waringCoeff_def]
  have hw2 : Nat.waringCoeff 4 2 = 2 := by norm_num [Nat.waringCoeff_def]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at h3 h4 h5 hd
  norm_num at h3 h4 h5
  rw [Nat.waringCoeff_zero_right, hw1, hw2] at hd
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    one_pow, mul_one, one_mul, map_one, map_ofNat] at hd
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ho1, by rw [ite_eq_left rfl] at ho2; exact ho2⟩
  · linarith
  · linarith
  · linarith
  · rw [hd]; ring

end PaperLib
