/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Combinatorics.Enumerative.IntegerBinomial

/-!
# Generalized Binomial Coefficients with Real and Complex Lower Indices

This module extends `Combinatorics.zChoose`
(`PaperLib.Combinatorics.Enumerative.IntegerBinomial`) to arbitrary real
(`Combinatorics.realChoose`) and complex (`Combinatorics.complexChoose`) lower indices, and
develops unconditional Pascal, symmetry, upper-negation, Chu--Vandermonde, central binomial
odd-product, and real-cardinality subset-counting identities under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Real and complex lower indices (`Combinatorics.realChoose`, `Combinatorics.complexChoose`)**:
  For `r` in any binomial ring `R`, `realChoose r k` equals `Ring.choose r ⌊k⌋₊` when
  `(⌊k⌋₊ : ℝ) = k` and `0` otherwise, while `complexChoose r z` equals `realChoose r z.re` when
  `z.im = 0` and `0` otherwise. Both agree compatibly with `Ring.choose` on `ℕ` and with
  `Combinatorics.zChoose` on `ℤ`.
- **Global Pascal and symmetry identities**: Unconditional shifted Pascal recurrences
  `zChoose_sub_one_add`, `realChoose_sub_one_add`, and `complexChoose_sub_one_add` across all upper
  elements `r : R` and all lower indices in `ℤ`, `ℝ`, and `ℂ`, together with natural-upper-index
  symmetry `zChoose_natCast_symm`, `realChoose_natCast_symm`, and `complexChoose_natCast_symm`
  across all lower indices in `ℤ`, `ℝ`, and `ℂ`.
- **Upper negation, Chu--Vandermonde, and subset counting**: Integer-lower-index upper negation
  `zChoose_neg_left` and `zChoose_neg_one_left`, commuting Chu--Vandermonde convolution
  `zChoose_add_of_commute` and `zChoose_add`, the odd-product factorization of `(2 * n)!` and
  `(2 * n).choose n`, and the subset-counting identity
  `Finset.card_powerset_filter_real_eq_realChoose` for arbitrary real target sizes `k : ℝ`.

## Main definitions

* `Combinatorics.realChoose`: polynomial-convention binomial coefficient $\binom{r}{k}$ for
  `r : R` and `k : ℝ`.
* `Combinatorics.complexChoose`: polynomial-convention binomial coefficient $\binom{r}{z}$ for
  `r : R` and `z : ℂ`.

## Main results

* `Combinatorics.realChoose_natCast_right`, `Combinatorics.realChoose_intCast_right`,
  `Combinatorics.realChoose_of_neg`, `Combinatorics.realChoose_of_not_int`,
  `Combinatorics.complexChoose_ofReal_right`, `Combinatorics.complexChoose_intCast_right`,
  `Combinatorics.complexChoose_natCast_right`: compatibility and vanishing laws.
* `Combinatorics.zChoose_sub_one_add`, `Combinatorics.realChoose_sub_one_add`,
  `Combinatorics.complexChoose_sub_one_add`, `Combinatorics.zChoose_natCast_of_lt`,
  `Combinatorics.zChoose_natCast_symm`, `Combinatorics.realChoose_natCast_symm`,
  `Combinatorics.complexChoose_natCast_symm`: global Pascal and symmetry laws.
* `Combinatorics.Ring.choose_neg_one`, `Combinatorics.zChoose_neg_left`,
  `Combinatorics.zChoose_neg_one_left`, `Combinatorics.zChoose_add_of_commute`,
  `Combinatorics.zChoose_add`: upper negation and Chu--Vandermonde identities.
* `Nat.factorial_two_mul_eq_odd_prod_mul`,
  `Nat.centralBinom_mul_factorial_eq_odd_prod_mul_two_pow`,
  `Combinatorics.choose_two_mul_eq_odd_prod_div_factorial_mul_two_pow`,
  `Finset.card_powerset_filter_real_eq_realChoose`,
  `Combinatorics.realChoose_sharpness_witnesses`: central binomial odd-product formulas, real-size
  subset enumeration, and boundary sharpness witnesses.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), Addison-Wesley, 2nd ed., Chapter 5, ISBN 978-0-201-55802-9, Zbl 0836.00001.

## Tags

binomial coefficient, generalized binomial, Pascal identity, Chu-Vandermonde, central binomial
-/

public section

open Finset

namespace Combinatorics

section RealAndComplexChoose

variable {R : Type*} [NonAssocRing R] [Pow R ℕ] [BinomialRing R]

/-- Generalized binomial coefficient $\binom{r}{k}$ for `r : R` in a binomial ring and an arbitrary
real lower index `k : ℝ`: equals `Ring.choose r ⌊k⌋₊` when `k` is a natural number (characterized
canonically by `(⌊k⌋₊ : ℝ) = k`) and `0` otherwise. -/
@[expose]
noncomputable def realChoose (r : R) (k : ℝ) : R := by
  classical
  exact if (⌊k⌋₊ : ℝ) = k then Ring.choose r ⌊k⌋₊ else 0

/-- Definitional unfolding of `Combinatorics.realChoose`. -/
theorem realChoose_def (r : R) (k : ℝ) :
    realChoose r k = @ite R ((⌊k⌋₊ : ℝ) = k) (Classical.propDecidable _) (Ring.choose r ⌊k⌋₊) 0 :=
  rfl

/-- At a natural-number lower index `(k : ℝ)`, `realChoose r (k : ℝ)` coincides with
`Ring.choose r k`. -/
@[simp, grind =]
theorem realChoose_natCast_right (r : R) (k : ℕ) :
    realChoose r (k : ℝ) = Ring.choose r k := by
  simp [realChoose]

private theorem realChoose_of_not_nat (r : R) {k : ℝ} (hk : ∀ m : ℕ, (m : ℝ) ≠ k) :
    realChoose r k = 0 := by
  simp [realChoose, hk ⌊k⌋₊]

/-- At a negative real lower index `k < 0`, `realChoose r k` vanishes. -/
theorem realChoose_of_neg (r : R) {k : ℝ} (hk : k < 0) : realChoose r k = 0 :=
  realChoose_of_not_nat r fun m hm ↦ absurd (hm ▸ Nat.cast_nonneg m) hk.not_ge

/-- If `k : ℝ` is not in the image of `ℤ → ℝ`, then `realChoose r k = 0`. -/
theorem realChoose_of_not_int (r : R) {k : ℝ} (hk : ∀ z : ℤ, (z : ℝ) ≠ k) :
    realChoose r k = 0 :=
  realChoose_of_not_nat r fun m ↦ hk m

/-- At an integer lower index `(z : ℝ)`, `realChoose r (z : ℝ)` coincides with
`Combinatorics.zChoose r z`. -/
@[simp, grind =]
theorem realChoose_intCast_right (r : R) (z : ℤ) :
    realChoose r (z : ℝ) = zChoose r z := by
  by_cases hz : 0 ≤ z
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) := ⟨z.toNat, by omega⟩
    simp
  · have hlt : z < 0 := not_le.mp hz
    have hlt_r : (z : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
    rw [realChoose_of_neg r hlt_r, zChoose_of_neg r hlt]

/-- Evaluation of `realChoose` at lower index `0`. -/
@[simp, grind =]
theorem realChoose_zero_right [NatPowAssoc R] (r : R) : realChoose r 0 = 1 := by
  simpa using realChoose_natCast_right r 0

/-- Evaluation of `realChoose` at lower index `1`. -/
@[simp, grind =]
theorem realChoose_one_right [NatPowAssoc R] (r : R) : realChoose r 1 = r := by
  simpa using realChoose_natCast_right r 1

/-- Generalized binomial coefficient $\binom{r}{z}$ for `r : R` in a binomial ring and an arbitrary
complex lower index `z : ℂ`: equals `realChoose r z.re` when `z.im = 0` and `0` otherwise. -/
@[expose]
noncomputable def complexChoose (r : R) (z : ℂ) : R := by
  classical
  exact if z.im = 0 then realChoose r z.re else 0

/-- Definitional unfolding of `Combinatorics.complexChoose`. -/
theorem complexChoose_def (r : R) (z : ℂ) :
    complexChoose r z =
      @ite R (z.im = 0) (Classical.propDecidable _) (realChoose r z.re) 0 := rfl

/-- Compatibility of `complexChoose` with `realChoose` along `ℝ → ℂ`. -/
@[simp, grind =]
theorem complexChoose_ofReal_right (r : R) (x : ℝ) :
    complexChoose r (x : ℂ) = realChoose r x := by
  simp [complexChoose]

/-- Compatibility of `complexChoose` with `zChoose` along `ℤ → ℂ`. -/
@[simp, grind =]
theorem complexChoose_intCast_right (r : R) (z : ℤ) :
    complexChoose r (z : ℂ) = zChoose r z := by
  rw [show (z : ℂ) = ((z : ℝ) : ℂ) by simp, complexChoose_ofReal_right, realChoose_intCast_right]

/-- Compatibility of `complexChoose` with `Ring.choose` along `ℕ → ℂ`. -/
@[simp, grind =]
theorem complexChoose_natCast_right (r : R) (k : ℕ) :
    complexChoose r (k : ℂ) = Ring.choose r k := by
  rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, complexChoose_ofReal_right, realChoose_natCast_right]

/-- Evaluation of `complexChoose` at lower index `0`. -/
@[simp, grind =]
theorem complexChoose_zero_right [NatPowAssoc R] (r : R) : complexChoose r 0 = 1 := by
  simpa using complexChoose_natCast_right r 0

/-- Evaluation of `complexChoose` at lower index `1`. -/
@[simp, grind =]
theorem complexChoose_one_right [NatPowAssoc R] (r : R) : complexChoose r 1 = r := by
  simpa using complexChoose_natCast_right r 1

end RealAndComplexChoose

section PascalAndSymmetry

variable {R : Type*} [NonAssocRing R] [Pow R ℕ] [NatPowAssoc R] [BinomialRing R]

/-- Global shifted Pascal recurrence $\binom{r}{k} = \binom{r - 1}{k - 1} + \binom{r - 1}{k}$ for
all `r : R` and all integer lower indices `k : ℤ` (including `k = 0`). -/
theorem zChoose_sub_one_add (r : R) (k : ℤ) :
    zChoose r k = zChoose (r - 1) (k - 1) + zChoose (r - 1) k := by
  simpa [sub_add_cancel] using zChoose_succ_succ (r - 1) (k - 1)

/-- Global Pascal recurrence $\binom{r}{k} = \binom{r - 1}{k - 1} + \binom{r - 1}{k}$ for all
`r : R` and all real lower indices `k : ℝ`. -/
theorem realChoose_sub_one_add (r : R) (k : ℝ) :
    realChoose r k = realChoose (r - 1) (k - 1) + realChoose (r - 1) k := by
  by_cases hint : ∃ z : ℤ, (z : ℝ) = k
  · rcases hint with ⟨z, rfl⟩
    rw [show (z : ℝ) - 1 = ((z - 1 : ℤ) : ℝ) by push_cast; ring]
    simp only [realChoose_intCast_right]
    exact zChoose_sub_one_add r z
  · push Not at hint
    have hint1 : ∀ z : ℤ, (z : ℝ) ≠ k - 1 := fun z hz ↦
      hint (z + 1) (by push_cast; rw [hz, sub_add_cancel])
    rw [realChoose_of_not_int r hint, realChoose_of_not_int (r - 1) hint1,
      realChoose_of_not_int (r - 1) hint, add_zero]

/-- Global Pascal recurrence $\binom{r}{z} = \binom{r - 1}{z - 1} + \binom{r - 1}{z}$ for all
`r : R` and all complex lower indices `z : ℂ`. -/
theorem complexChoose_sub_one_add (r : R) (z : ℂ) :
    complexChoose r z = complexChoose (r - 1) (z - 1) + complexChoose (r - 1) z := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz, show (z.re : ℂ) - 1 = ((z.re - 1 : ℝ) : ℂ) by push_cast; ring]
    simp only [complexChoose_ofReal_right]
    exact realChoose_sub_one_add r z.re
  · simp [complexChoose, him]

/-- For natural numbers `m < n`, the binomial coefficient $\binom{m}{n}$ in `R` vanishes. -/
theorem zChoose_natCast_of_lt {m n : ℕ} (hmn : m < n) :
    zChoose (m : R) (n : ℤ) = 0 := by
  rw [zChoose_natCast, Nat.choose_eq_zero_of_lt hmn, Nat.cast_zero]

/-- Symmetry of binomial coefficients with natural upper index `n : ℕ` across all integer lower
indices `k : ℤ`: $\binom{n}{k} = \binom{n}{n - k}$. -/
theorem zChoose_natCast_symm (n : ℕ) (k : ℤ) :
    zChoose (n : R) k = zChoose (n : R) ((n : ℤ) - k) := by
  by_cases hk0 : k < 0
  · rw [zChoose_of_neg (n : R) hk0]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (n : ℤ) - k = (m : ℤ) ∧ n < m :=
      ⟨(n - k).toNat, by omega, by omega⟩
    rw [hm.1, zChoose_natCast_of_lt hm.2]
  · by_cases hkn : (n : ℤ) < k
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) ∧ n < m := ⟨k.toNat, by omega, by omega⟩
      have hneg : (n : ℤ) - k < 0 := by omega
      rw [zChoose_of_neg (n : R) hneg, hm.1, zChoose_natCast_of_lt hm.2]
    · obtain ⟨m, rfl, hmn⟩ : ∃ m : ℕ, k = (m : ℤ) ∧ m ≤ n := ⟨k.toNat, by omega, by omega⟩
      have hsub : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
      rw [hsub, zChoose_natCast, zChoose_natCast, Nat.choose_symm hmn]

/-- Symmetry of binomial coefficients with natural upper index `n : ℕ` across all real lower
indices `k : ℝ`: $\binom{n}{k} = \binom{n}{n - k}$. -/
theorem realChoose_natCast_symm (n : ℕ) (k : ℝ) :
    realChoose (n : R) k = realChoose (n : R) ((n : ℝ) - k) := by
  by_cases hint : ∃ z : ℤ, (z : ℝ) = k
  · rcases hint with ⟨z, rfl⟩
    rw [show (n : ℝ) - (z : ℝ) = (((n : ℤ) - z : ℤ) : ℝ) by push_cast; ring]
    simp only [realChoose_intCast_right]
    exact zChoose_natCast_symm n z
  · push Not at hint
    have hint_sub : ∀ z : ℤ, (z : ℝ) ≠ (n : ℝ) - k := fun z hz ↦
      hint ((n : ℤ) - z) (by push_cast; rw [hz]; ring)
    rw [realChoose_of_not_int (n : R) hint, realChoose_of_not_int (n : R) hint_sub]

/-- Symmetry of binomial coefficients with natural upper index `n : ℕ` across all complex lower
indices `z : ℂ`: $\binom{n}{z} = \binom{n}{n - z}$. -/
theorem complexChoose_natCast_symm (n : ℕ) (z : ℂ) :
    complexChoose (n : R) z = complexChoose (n : R) ((n : ℂ) - z) := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz, show (n : ℂ) - (z.re : ℂ) = (((n : ℝ) - z.re : ℝ) : ℂ) by push_cast; ring]
    simp only [complexChoose_ofReal_right]
    exact realChoose_natCast_symm n z.re
  · simp [complexChoose, him]

end PascalAndSymmetry

section UpperNegationAndVandermonde

/-- At upper argument `-1`, $\binom{-1}{k} = (-1)^k$ in any ring with binomial structure. -/
theorem Ring.choose_neg_one {R : Type*} [Ring R] [BinomialRing R] (k : ℕ) :
    _root_.Ring.choose (-1 : R) k = (-1 : R) ^ k := by
  have h := _root_.Ring.choose_neg (1 : R) k
  rw [add_sub_cancel_left, _root_.Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at h
  rw [h, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, mul_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- Upper negation identity $\binom{-r}{k} = (-1)^{|k|} \binom{r + k - 1}{k}$ across all `r : R`
and all integer lower indices `k : ℤ`. -/
theorem zChoose_neg_left {R : Type*} [Ring R] [BinomialRing R] (r : R) (k : ℤ) :
    zChoose (-r) k = (-1 : R) ^ k.natAbs * zChoose (r + (k : R) - 1) k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    simp only [zChoose_natCast_right, Int.natAbs_natCast, Int.cast_natCast]
    rw [_root_.Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  · have hlt : k < 0 := not_le.mp hk
    simp [hlt]

/-- Evaluation $\binom{-1}{k} = (-1)^k$ for `k : ℕ` via `zChoose`. -/
theorem zChoose_neg_one_left {R : Type*} [Ring R] [BinomialRing R] (k : ℕ) :
    zChoose (-1 : R) (k : ℤ) = (-1 : R) ^ k := by
  simpa using Ring.choose_neg_one (R := R) k

/-- Commuting Chu--Vandermonde convolution identity in any binomial ring: if `Commute a b`, then
$\binom{a + b}{n} = \sum_{k = 0}^n \binom{a}{k} \binom{b}{n - k}$ for all `n : ℕ`. -/
theorem zChoose_add_of_commute {R : Type*} [Ring R] [BinomialRing R] {a b : R}
    (h : Commute a b) (n : ℕ) :
    zChoose (a + b) (n : ℤ) =
      ∑ k ∈ range (n + 1), zChoose a (k : ℤ) * zChoose b ((n - k : ℕ) : ℤ) := by
  simp only [zChoose_natCast_right]
  rw [_root_.Ring.add_choose_eq n h, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Chu--Vandermonde convolution identity in any commutative binomial ring:
$\binom{a + b}{n} = \sum_{k = 0}^n \binom{a}{k} \binom{b}{n - k}$. -/
theorem zChoose_add {R : Type*} [CommRing R] [BinomialRing R] (a b : R) (n : ℕ) :
    zChoose (a + b) (n : ℤ) =
      ∑ k ∈ range (n + 1), zChoose a (k : ℤ) * zChoose b ((n - k : ℕ) : ℤ) :=
  zChoose_add_of_commute (Commute.all a b) n

end UpperNegationAndVandermonde

end Combinatorics

section CentralBinomialAndSubsets

/-- Odd-even split of `(2 * n)!`:
$(2n)! = \left(\prod_{i = 0}^{n - 1} (2i + 1)\right) \cdot 2^n \cdot n!$. -/
theorem Nat.factorial_two_mul_eq_odd_prod_mul (n : ℕ) :
    (2 * n).factorial = (∏ i ∈ range n, (2 * i + 1)) * 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc, ih, prod_range_succ, pow_succ,
      Nat.factorial_succ]
    ring

/-- Odd-product formula for the central binomial coefficient in `ℕ`:
$\binom{2n}{n} \cdot n! = \left(\prod_{i = 0}^{n - 1} (2i + 1)\right) \cdot 2^n$. -/
theorem Nat.centralBinom_mul_factorial_eq_odd_prod_mul_two_pow (n : ℕ) :
    (2 * n).choose n * n.factorial = (∏ i ∈ range n, (2 * i + 1)) * 2 ^ n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
  have h2le : n ≤ 2 * n := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial h2le
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hchoose
  rw [hchoose, Nat.factorial_two_mul_eq_odd_prod_mul]

/-- Field division form of the odd-product central binomial formula: in any characteristic-zero
field `K`, $\binom{2n}{n} = \frac{\prod_{i = 0}^{n - 1} (2i + 1)}{n!} \cdot 2^n$. -/
theorem Combinatorics.choose_two_mul_eq_odd_prod_div_factorial_mul_two_pow
    {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((2 * n).choose n : K) =
      (∏ i ∈ range n, (2 * (i : K) + 1)) / (n.factorial : K) * (2 : K) ^ n := by
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_mul_eq_mul_div, eq_div_iff hfac]
  exact_mod_cast Nat.centralBinom_mul_factorial_eq_odd_prod_mul_two_pow n

/-- For any finite set `A` and any real number `k : ℝ`, the number of subsets `S ⊆ A` satisfying
`(#S : ℝ) = k` equals `Combinatorics.realChoose (#A : R) k` in any binomial ring `R`. -/
theorem Finset.card_powerset_filter_real_eq_realChoose
    {α R : Type*} [NonAssocRing R] [Pow R ℕ] [NatPowAssoc R] [BinomialRing R]
    (A : Finset α) (k : ℝ) :
    (#{S ∈ A.powerset | ((#S : ℕ) : ℝ) = k} : R) = Combinatorics.realChoose (#A : R) k := by
  by_cases hk : (⌊k⌋₊ : ℝ) = k
  · rw [← hk, Combinatorics.realChoose_natCast_right, Ring.choose_natCast]
    have hfilt :
        {S ∈ A.powerset | ((#S : ℕ) : ℝ) = (⌊k⌋₊ : ℝ)} = A.powersetCard ⌊k⌋₊ := by
      ext S
      simp [Finset.mem_powersetCard, Nat.cast_inj]
    rw [hfilt, Finset.card_powersetCard]
  · have hempty : {S ∈ A.powerset | ((#S : ℕ) : ℝ) = k} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rw [Finset.mem_filter] at hS
      apply hk
      rw [← hS.2, Nat.floor_natCast]
    simp [Combinatorics.realChoose, hk, hempty]

/-- Concrete sharpness witnesses showing that `m ∈ ℕ` is indispensable for
`m < n → \binom{m}{n} = 0` ($\binom{3/2}{2} = 3/8 \ne 0$) and `n ∈ ℕ` is indispensable for
binomial symmetry ($\binom{-1}{0} = 1 \ne 0 = \binom{-1}{-1}$). -/
theorem Combinatorics.realChoose_sharpness_witnesses :
    Combinatorics.realChoose (3 / 2 : ℚ) 2 = 3 / 8 ∧
      Combinatorics.realChoose (-1 : ℚ) 0 = 1 ∧
      Combinatorics.realChoose (-1 : ℚ) (-1 - 0) = 0 ∧
      Combinatorics.realChoose (-1 : ℚ) 0 ≠ Combinatorics.realChoose (-1 : ℚ) (-1 - 0) := by
  have h32 : Combinatorics.realChoose (3 / 2 : ℚ) 2 = 3 / 8 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Combinatorics.realChoose_natCast_right,
      Ring.choose_eq_smul]
    simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X]
    norm_num
  have hm10 : Combinatorics.realChoose (-1 : ℚ) 0 = 1 := by simp
  have hm11 : Combinatorics.realChoose (-1 : ℚ) (-1 - 0) = 0 := by
    apply Combinatorics.realChoose_of_neg
    norm_num
  exact ⟨h32, hm10, hm11, by rw [hm10, hm11]; norm_num⟩

end CentralBinomialAndSubsets
