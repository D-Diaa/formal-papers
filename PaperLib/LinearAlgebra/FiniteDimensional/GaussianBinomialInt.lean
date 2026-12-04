/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.Interval
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integer-Indexed Gaussian Binomial Coefficients and $q$-Chu--Vandermonde

This module extends the Gaussian $q$-binomial coefficients `qBinom` to arbitrary integer arguments
`a b : ℤ` over `ℚ` following Andrews's convention (`QAnalogue.qBinomZZ`), establishes its boundary,
falling-factorial product, primary and dual $q$-Pascal recurrence, and nonnegative multiplicative
step identities together with a negative-index sharpness counterexample, and proves both forms of
the integer-indexed $q$-Chu--Vandermonde identity for all `a b c : ℤ` whenever `q ≠ 0`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `QAnalogue.qBinomZZ`: Andrews's integer-indexed Gaussian $q$-binomial coefficient
  $\binom{a}{b}_q$ for `a b : ℤ` over `ℚ`.

## Main results

* `QAnalogue.qBinomZZ_zero_right`, `QAnalogue.qBinomZZ_of_neg_right`,
  `QAnalogue.qBinomZZ_of_nonneg_of_lt`, `QAnalogue.qBinomZZ_of_nonneg`,
  `QAnalogue.qBinomZZ_natCast`, `QAnalogue.qBinomZZ_of_neg_left_pos_right`,
  `QAnalogue.qBinomZZ_of_neg_left_nonneg_right`, `QAnalogue.qBinomZZ_self`: region-by-region
  evaluation and compatibility with `qBinom`.
* `QAnalogue.qBinomZZ_eq_prod_div_prod_of_ne`, `QAnalogue.qBinomZZ_eq_prod_div_prod`: rational
  falling-factorial product formula for all `a : ℤ` and `b : ℕ`.
* `QAnalogue.qBinomZZ_succ_succ_dual`, `QAnalogue.qBinomZZ_succ_succ`: dual and primary
  integer-index $q$-Pascal recurrences for all `a : ℤ`, `k : ℕ`, and `q ≠ 0`.
* `QAnalogue.qBinomZZ_mul_qBinomZZ_of_nonneg`, `QAnalogue.not_qBinomZZ_mul_qBinomZZ_neg_one`:
  nonnegative multiplicative step identity and its sharpness failure at `a = -1`.
* `QAnalogue.qBinomZZ_add_eq_sum`, `QAnalogue.qBinomZZ_add_eq_sum_alt`: both forms of the
  integer-indexed $q$-Chu--Vandermonde identity for all `a b c : ℤ` and `q ≠ 0`.

## References

* G. E. Andrews, *The Theory of Partitions*, Encyclopedia of Mathematics and its Applications,
  Vol. 2, Addison-Wesley, 1976 (reissued Cambridge University Press, 1998),
  ISBN 978-0-521-63766-4.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications, Vol. 96, Cambridge University Press, 2004, `doi:10.1017/cbo9780511526251`.
* V. Kac and P. Cheung, *Quantum Calculus*, Universitext, Springer, 2002,
  `doi:10.1007/978-1-4613-0071-7`.
-/

public section

namespace QAnalogue

section QBinomZZDefs

/-- Andrews's integer-indexed Gaussian $q$-binomial coefficient $\binom{a}{b}_q$ over $\mathbb{Q}$:
equal to $0$ for $b < 0$ or $0 \le a < b$, equal to $1$ for $b = 0$, equal to the natural-number
Gaussian binomial coefficient `qBinom q a.toNat b.toNat` for $0 < b \le a$, and extended to
$a < 0 < b$ by $(-1)^b q^{a b - b(b - 1)/2} \binom{-a + b - 1}{b}_q$. -/
@[expose] def qBinomZZ (q : ℚ) (a b : ℤ) : ℚ :=
  if b < 0 then 0
  else if b = 0 then 1
  else if a < 0 then
    (-1 : ℚ) ^ b.toNat * q ^ (a * b - b * (b - 1) / 2) *
      qBinom q (-a + b - 1).toNat b.toNat
  else if a < b then 0
  else qBinom q a.toNat b.toNat

/-- Explicit conditional unfolding of `qBinomZZ`. -/
theorem qBinomZZ_def (q : ℚ) (a b : ℤ) :
    qBinomZZ q a b =
      if b < 0 then 0
      else if b = 0 then 1
      else if a < 0 then
        (-1 : ℚ) ^ b.toNat * q ^ (a * b - b * (b - 1) / 2) *
          qBinom q (-a + b - 1).toNat b.toNat
      else if a < b then 0
      else qBinom q a.toNat b.toNat := rfl

/-- For every $q \in \mathbb{Q}$ and every $a \in \mathbb{Z}$, $\binom{a}{0}_q = 1$. -/
@[simp, grind =]
theorem qBinomZZ_zero_right (q : ℚ) (a : ℤ) : qBinomZZ q a 0 = 1 := by
  rw [qBinomZZ_def]
  simp

/-- For every $q \in \mathbb{Q}$, $a \in \mathbb{Z}$, and $b < 0$, $\binom{a}{b}_q = 0$. -/
theorem qBinomZZ_of_neg_right (q : ℚ) (a : ℤ) {b : ℤ} (hb : b < 0) :
    qBinomZZ q a b = 0 := by
  rw [qBinomZZ_def, ite_eq_left hb]

/-- For every $q \in \mathbb{Q}$ and $0 \le a < b$, $\binom{a}{b}_q = 0$. -/
theorem qBinomZZ_of_nonneg_of_lt (q : ℚ) {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    qBinomZZ q a b = 0 := by
  rw [qBinomZZ_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hab]

/-- For every $q \in \mathbb{Q}$ and nonnegative integers $0 \le a, b$, `qBinomZZ q a b`
coincides with `qBinom q a.toNat b.toNat`. -/
theorem qBinomZZ_of_nonneg (q : ℚ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    qBinomZZ q a b = qBinom q a.toNat b.toNat := by
  rw [qBinomZZ_def, ite_eq_right (by omega)]
  split_ifs with hb0 _ hab
  · subst hb0
    simp
  · omega
  · exact (qBinom_eq_zero_of_lt q (by omega)).symm
  · rfl

/-- Natural-number casts match `qBinomZZ` with `qBinom`. -/
@[simp, norm_cast]
theorem qBinomZZ_natCast (q : ℚ) (n k : ℕ) : qBinomZZ q n k = qBinom q n k := by
  simpa using qBinomZZ_of_nonneg q (Int.natCast_nonneg n) (Int.natCast_nonneg k)

/-- For $a < 0$ and $0 < b$, $\binom{a}{b}_q$ satisfies Andrews's negative-upper-index formula
$(-1)^b q^{a b - b(b - 1)/2} \binom{-a + b - 1}{b}_q$. -/
theorem qBinomZZ_of_neg_left_pos_right (q : ℚ) {a b : ℤ} (ha : a < 0) (hb : 0 < b) :
    qBinomZZ q a b =
      (-1 : ℚ) ^ b.toNat * q ^ (a * b - b * (b - 1) / 2) *
        qBinom q (-a + b - 1).toNat b.toNat := by
  rw [qBinomZZ_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ha]

/-- For $a < 0$ and $0 \le b$, the negative-upper-index formula holds uniformly (including at
$b = 0$). -/
theorem qBinomZZ_of_neg_left_nonneg_right (q : ℚ) {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b) :
    qBinomZZ q a b =
      (-1 : ℚ) ^ b.toNat * q ^ (a * b - b * (b - 1) / 2) *
        qBinom q (-a + b - 1).toNat b.toNat := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp
  · exact qBinomZZ_of_neg_left_pos_right q ha hbpos

/-- For every $q \in \mathbb{Q}$ and $a \ge 0$, $\binom{a}{a}_q = 1$. -/
theorem qBinomZZ_self (q : ℚ) {a : ℤ} (ha : 0 ≤ a) : qBinomZZ q a a = 1 := by
  rw [qBinomZZ_of_nonneg q ha ha, qBinom_self]

end QBinomZZDefs

section QBinomZZProductAndRecurrence

private lemma two_mul_self_sub_one_ediv_two (b : ℤ) : 2 * (b * (b - 1) / 2) = b * (b - 1) := by
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Int.mul_ediv_cancel' ⟨k * (k + k - 1), by ring⟩
  · exact Int.mul_ediv_cancel' ⟨(2 * k + 1) * k, by ring⟩

private lemma int_choose2_succ (b : ℤ) :
    (b + 1) * ((b + 1) - 1) / 2 = b * (b - 1) / 2 + b := by
  have h1 := two_mul_self_sub_one_ediv_two b
  have h2 := two_mul_self_sub_one_ediv_two (b + 1)
  have hmul : (b + 1) * ((b + 1) - 1) = b * (b - 1) + 2 * b := by ring
  omega

private lemma int_tri_succ (b : ℤ) :
    (b + 1) * ((b + 1) + 1) / 2 = b * (b + 1) / 2 + (b + 1) := by
  have h := int_choose2_succ (b + 1)
  have h1 : (b + 1 + 1) * (b + 1 + 1 - 1) = (b + 1) * ((b + 1) + 1) := by ring
  have h2 : (b + 1) * (b + 1 - 1) = b * (b + 1) := by ring
  rw [h1, h2] at h
  exact h

private lemma sum_range_sub_eq (a : ℤ) (b : ℕ) :
    ∑ i ∈ Finset.range b, (a - (i : ℤ)) = a * b - (b : ℤ) * ((b : ℤ) - 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [int_choose2_succ]
    ring

private lemma prod_zpow_eq_zpow_sum {q : ℚ} (hq : q ≠ 0) (f : ℕ → ℤ) (n : ℕ) :
    ∏ i ∈ Finset.range n, q ^ (f i) = q ^ (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, zpow_add₀ hq]

private lemma qBinom_eq_prod_div_prod_of_ne {q : ℚ} (hq1 : ∀ k : ℕ, q ^ (k + 1) ≠ 1)
    {n r : ℕ} (hr : r ≤ n) :
    qBinom q n r =
      (∏ j ∈ Finset.range r, (q ^ (n - j) - 1)) /
        (∏ j ∈ Finset.range r, (q ^ (j + 1) - 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrn : r ≤ n := Nat.le_of_succ_le hr
    have hstep := qBinom_mul_pow_sub_one_ring q n r
    have hden_ne : q ^ (r + 1) - 1 ≠ 0 := sub_ne_zero.mpr (hq1 r)
    have hprod_ne : (∏ j ∈ Finset.range r, (q ^ (j + 1) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hq1 j)
    have hq_succ : qBinom q n (r + 1) = qBinom q n r * (q ^ (n - r) - 1) / (q ^ (r + 1) - 1) := by
      rw [eq_div_iff hden_ne]
      exact hstep
    rw [hq_succ, ih hrn, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp [hden_ne, hprod_ne]

/-- Rational falling-factorial product formula for `qBinomZZ q a b` for every $a \in \mathbb{Z}$
and $b \in \mathbb{N}$, assuming $q \ne 0$ and $q^{k+1} \ne 1$ for all $k \in \mathbb{N}$. -/
theorem qBinomZZ_eq_prod_div_prod_of_ne {q : ℚ} (hq0 : q ≠ 0)
    (hq1 : ∀ k : ℕ, q ^ (k + 1) ≠ 1) (a : ℤ) (b : ℕ) :
    qBinomZZ q a b =
      (∏ i ∈ Finset.range b, (q ^ (a - i) - 1)) /
        (∏ i ∈ Finset.range b, (q ^ (i + 1 : ℕ) - 1)) := by
  rcases le_or_gt 0 a with ha | ha
  · set n := a.toNat
    have han : (n : ℤ) = a := Int.toNat_of_nonneg ha
    rw [← han, qBinomZZ_natCast]
    rcases le_or_gt b n with hbn | hnb
    · rw [qBinom_eq_prod_div_prod_of_ne hq1 hbn]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hib : i < b := Finset.mem_range.mp hi
      have hsub : (n : ℤ) - (i : ℤ) = ((n - i : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast]
    · rw [qBinom_eq_zero_of_lt q hnb]
      have hzero : ∏ i ∈ Finset.range b, (q ^ ((n : ℤ) - (i : ℤ)) - 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hnb) (by simp)
      rw [hzero, zero_div]
  · rw [qBinomZZ_of_neg_left_nonneg_right q ha (Int.natCast_nonneg b), Int.toNat_natCast]
    set m := (-a + b - 1).toNat
    have hm : (m : ℤ) = -a + b - 1 := Int.toNat_of_nonneg (by omega)
    have hbm : b ≤ m := by omega
    rw [qBinom_eq_prod_div_prod_of_ne hq1 hbm]
    have hnum_refl :
        ∏ j ∈ Finset.range b, (q ^ (m - j) - 1) =
          ∏ i ∈ Finset.range b, (q ^ (-(a - (i : ℤ))) - 1) := by
      calc ∏ j ∈ Finset.range b, (q ^ (m - j) - 1)
          = ∏ i ∈ Finset.range b, (q ^ (m - (b - 1 - i)) - 1) := by
            simpa using (Finset.prod_range_reflect (fun j ↦ q ^ (m - j) - 1) b).symm
        _ = ∏ i ∈ Finset.range b, (q ^ (-(a - (i : ℤ))) - 1) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hib : i < b := Finset.mem_range.mp hi
            have hexp : ((m - (b - 1 - i) : ℕ) : ℤ) = -(a - (i : ℤ)) := by omega
            rw [← zpow_natCast, hexp]
    have hnum_split :
        ∏ i ∈ Finset.range b, (q ^ (a - (i : ℤ)) - 1) =
          (-1 : ℚ) ^ b * q ^ (a * b - (b : ℤ) * ((b : ℤ) - 1) / 2) *
            ∏ i ∈ Finset.range b, (q ^ (-(a - (i : ℤ))) - 1) := by
      have hfac : ∀ i : ℕ,
          q ^ (a - (i : ℤ)) - 1 =
            ((-1 : ℚ) * q ^ (a - (i : ℤ))) * (q ^ (-(a - (i : ℤ))) - 1) := fun i ↦ by
        have hinv : q ^ (a - (i : ℤ)) * q ^ (-(a - (i : ℤ))) = 1 := by
          rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
        calc q ^ (a - (i : ℤ)) - 1
            = -(q ^ (a - (i : ℤ)) * q ^ (-(a - (i : ℤ)))) + q ^ (a - (i : ℤ)) := by
              rw [hinv]; ring
          _ = ((-1 : ℚ) * q ^ (a - (i : ℤ))) * (q ^ (-(a - (i : ℤ))) - 1) := by ring
      calc ∏ i ∈ Finset.range b, (q ^ (a - (i : ℤ)) - 1)
          = ∏ i ∈ Finset.range b,
              (((-1 : ℚ) * q ^ (a - (i : ℤ))) * (q ^ (-(a - (i : ℤ))) - 1)) :=
            Finset.prod_congr rfl fun i _ ↦ hfac i
        _ = (∏ _i ∈ Finset.range b, (-1 : ℚ)) *
              (∏ i ∈ Finset.range b, q ^ (a - (i : ℤ))) *
              ∏ i ∈ Finset.range b, (q ^ (-(a - (i : ℤ))) - 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (-1 : ℚ) ^ b * q ^ (a * b - (b : ℤ) * ((b : ℤ) - 1) / 2) *
              ∏ i ∈ Finset.range b, (q ^ (-(a - (i : ℤ))) - 1) := by
            rw [Finset.prod_const, Finset.card_range,
              prod_zpow_eq_zpow_sum hq0 (fun i ↦ a - (i : ℤ)) b, sum_range_sub_eq]
    rw [hnum_refl, hnum_split, mul_div_assoc']

/-- Rational falling-factorial product formula for `qBinomZZ q a b` when $1 < q$. -/
theorem qBinomZZ_eq_prod_div_prod {q : ℚ} (hq : 1 < q) (a : ℤ) (b : ℕ) :
    qBinomZZ q a b =
      (∏ i ∈ Finset.range b, (q ^ (a - i) - 1)) /
        (∏ i ∈ Finset.range b, (q ^ (i + 1 : ℕ) - 1)) :=
  qBinomZZ_eq_prod_div_prod_of_ne (zero_lt_one.trans hq).ne'
    (fun k ↦ (one_lt_pow₀ hq (Nat.succ_ne_zero k)).ne') a b

private lemma qBinomZZ_neg_one_nat (q : ℚ) (k : ℕ) :
    qBinomZZ q (-1) k = (-1 : ℚ) ^ k * q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) := by
  rw [qBinomZZ_of_neg_left_nonneg_right q (by omega) (Int.natCast_nonneg k), Int.toNat_natCast]
  have h1 : (-(-1 : ℤ) + k - 1).toNat = k := by omega
  have htri : ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) = (k : ℤ) * ((k : ℤ) + 1) := by ring
  have h2 : (-1 : ℤ) * k - (k : ℤ) * ((k : ℤ) - 1) / 2 = -((k : ℤ) * ((k : ℤ) + 1) / 2) := by
    have hc := int_choose2_succ (k : ℤ)
    rw [htri] at hc
    omega
  rw [h1, qBinom_self, mul_one, h2]

/-- Dual $q$-Pascal recurrence for `qBinomZZ`: for all $q \ne 0$, $a \in \mathbb{Z}$, and
$k \in \mathbb{N}$,
$\binom{a + 1}{k + 1}_q = q^{a - k} \binom{a}{k}_q + \binom{a}{k + 1}_q$. -/
theorem qBinomZZ_succ_succ_dual {q : ℚ} (hq : q ≠ 0) (a : ℤ) (k : ℕ) :
    qBinomZZ q (a + 1) (k + 1) =
      q ^ (a - (k : ℤ)) * qBinomZZ q a k + qBinomZZ q a (k + 1) := by
  rcases lt_trichotomy a (-1) with hlt | ha_neg1 | hgt
  · -- Case `a ≤ -2`: reduce via upper negation to the primary natural-number recurrence.
    have ha1 : a + 1 < 0 := by omega
    set m := (-a - 2).toNat
    have ham : a = -((m : ℤ) + 2) := by omega
    rw [qBinomZZ_of_neg_left_nonneg_right q ha1 (by omega),
      qBinomZZ_of_neg_left_nonneg_right q (by omega : a < 0) (Int.natCast_nonneg k),
      qBinomZZ_of_neg_left_nonneg_right q (by omega : a < 0) (by omega)]
    have hto1 : (-(a + 1) + ((k + 1 : ℕ) : ℤ) - 1).toNat = m + k + 1 := by omega
    have hto2 : (-a + (k : ℤ) - 1).toNat = m + k + 1 := by omega
    have hto3 : (-a + ((k + 1 : ℕ) : ℤ) - 1).toNat = m + k + 2 := by omega
    have hto4 : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := by omega
    have hto5 : ((k : ℤ)).toNat = k := by omega
    push_cast at hto1 hto2 hto3 hto4 hto5 ⊢
    rw [hto1, hto2, hto3, hto4, hto5]
    set E : ℤ := (a + 1) * (k + 1 : ℕ) - ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2
    have hexp1 : a - (k : ℤ) + (a * k - (k : ℤ) * ((k : ℤ) - 1) / 2) = E - (k + 1 : ℕ) := by
      dsimp only [E]; push_cast; rw [int_choose2_succ]; ring
    have hexp2 : a * ((k : ℤ) + 1) - ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2 =
        E - (k + 1 : ℕ) := by
      dsimp only [E]; push_cast; ring
    have hpow1 : q ^ (a - (k : ℤ)) * q ^ (a * k - (k : ℤ) * ((k : ℤ) - 1) / 2) =
        q ^ (E - (k + 1 : ℕ)) := by
      rw [← zpow_add₀ hq, hexp1]
    have hpowE : q ^ (E - (k + 1 : ℕ)) * q ^ ((k + 1 : ℕ) : ℤ) = q ^ E := by
      rw [← zpow_add₀ hq, sub_add_cancel]
    have hpas := qBinom_succ_succ q (m + k + 1) k
    rw [show m + k + 1 + 1 = m + k + 2 by omega] at hpas
    have hsign : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    calc (-1 : ℚ) ^ (k + 1) * q ^ E * qBinom q (m + k + 1) (k + 1)
        = (-1 : ℚ) ^ (k + 1) * (q ^ (E - (k + 1 : ℕ)) * q ^ (k + 1)) *
            qBinom q (m + k + 1) (k + 1) := by
          rw [← zpow_natCast q (k + 1), hpowE]
      _ = (-1 : ℚ) ^ (k + 1) * q ^ (E - (k + 1 : ℕ)) *
            (q ^ (k + 1) * qBinom q (m + k + 1) (k + 1)) := by ring
      _ = (-1 : ℚ) ^ (k + 1) * q ^ (E - (k + 1 : ℕ)) *
            (qBinom q (m + k + 2) (k + 1) - qBinom q (m + k + 1) k) := by
          rw [hpas]; ring
      _ = q ^ (a - (k : ℤ)) *
              ((-1 : ℚ) ^ k * q ^ (a * k - (k : ℤ) * ((k : ℤ) - 1) / 2) *
                qBinom q (m + k + 1) k) +
            (-1 : ℚ) ^ (k + 1) * q ^ (a * ((k : ℤ) + 1) -
                ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) *
              qBinom q (m + k + 2) (k + 1) := by
          rw [hexp2, hsign]
          calc (-1 : ℚ) ^ (k + 1) * q ^ (E - (k + 1 : ℕ)) *
                  (qBinom q (m + k + 2) (k + 1) - qBinom q (m + k + 1) k)
              = (-((-1 : ℚ) ^ (k + 1)) * q ^ (E - (k + 1 : ℕ)) * qBinom q (m + k + 1) k) +
                  (-1 : ℚ) ^ (k + 1) * q ^ (E - (k + 1 : ℕ)) * qBinom q (m + k + 2) (k + 1) := by
                ring
            _ = _ := by rw [← hpow1]; ring
  · -- Case `a = -1`: both sides vanish by alternating sign cancellation.
    rw [ha_neg1, show (-1 : ℤ) + 1 = 0 by omega, ← Int.natCast_succ,
      qBinomZZ_of_nonneg_of_lt q (le_refl 0) (by omega : (0 : ℤ) < (k + 1 : ℕ)),
      qBinomZZ_neg_one_nat q k, qBinomZZ_neg_one_nat q (k + 1)]
    have hexp : (-1 : ℤ) - (k : ℤ) + -((k : ℤ) * ((k : ℤ) + 1) / 2) =
        -(((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2) := by
      push_cast; rw [int_tri_succ]; ring
    calc (0 : ℚ)
        = ((-1 : ℚ) ^ k + (-1 : ℚ) ^ (k + 1)) *
            q ^ (-(((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2)) := by
          rw [pow_succ]; ring
      _ = q ^ (-1 - (k : ℤ)) * ((-1 : ℚ) ^ k * q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2))) +
            (-1 : ℚ) ^ (k + 1) *
              q ^ (-(((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2)) := by
          rw [add_mul, mul_left_comm (q ^ (-1 - (k : ℤ))), ← zpow_add₀ hq, hexp]
  · -- Case `a ≥ 0`: reduce directly to the natural-number dual recurrence.
    have ha0 : 0 ≤ a := by omega
    set n := a.toNat
    have han : (n : ℤ) = a := Int.toNat_of_nonneg ha0
    rw [← han, ← Int.natCast_succ, ← Int.natCast_succ, qBinomZZ_natCast, qBinomZZ_natCast,
      qBinomZZ_natCast]
    rcases le_or_gt k n with hkn | hnk
    · have hsub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast, qBinom_succ_succ_dual]
    · rw [qBinom_eq_zero_of_lt q (by omega : n + 1 < k + 1),
        qBinom_eq_zero_of_lt q hnk, qBinom_eq_zero_of_lt q (by omega : n < k + 1),
        mul_zero, add_zero]

/-- Primary $q$-Pascal recurrence for `qBinomZZ`: for all $q \ne 0$, $a \in \mathbb{Z}$, and
$k \in \mathbb{N}$,
$\binom{a + 1}{k + 1}_q = q^{k + 1} \binom{a}{k + 1}_q + \binom{a}{k}_q$. -/
theorem qBinomZZ_succ_succ {q : ℚ} (hq : q ≠ 0) (a : ℤ) (k : ℕ) :
    qBinomZZ q (a + 1) (k + 1) =
      q ^ (k + 1) * qBinomZZ q a (k + 1) + qBinomZZ q a k := by
  rcases lt_trichotomy a (-1) with hlt | ha_neg1 | hgt
  · -- Case `a ≤ -2`: reduce via upper negation to the dual natural-number recurrence.
    have ha1 : a + 1 < 0 := by omega
    set m := (-a - 2).toNat
    have ham : a = -((m : ℤ) + 2) := by omega
    rw [qBinomZZ_of_neg_left_nonneg_right q ha1 (by omega),
      qBinomZZ_of_neg_left_nonneg_right q (by omega : a < 0) (by omega),
      qBinomZZ_of_neg_left_nonneg_right q (by omega : a < 0) (Int.natCast_nonneg k)]
    have hto1 : (-(a + 1) + ((k + 1 : ℕ) : ℤ) - 1).toNat = m + k + 1 := by omega
    have hto2 : (-a + ((k + 1 : ℕ) : ℤ) - 1).toNat = m + k + 2 := by omega
    have hto3 : (-a + (k : ℤ) - 1).toNat = m + k + 1 := by omega
    have hto4 : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := by omega
    have hto5 : ((k : ℤ)).toNat = k := by omega
    push_cast at hto1 hto2 hto3 hto4 hto5 ⊢
    rw [hto1, hto2, hto3, hto4, hto5]
    set E : ℤ := (a + 1) * (k + 1 : ℕ) - ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2
    have hexp1 : ((k + 1 : ℕ) : ℤ) + (a * ((k : ℤ) + 1) -
        ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) = E := by
      dsimp only [E]; push_cast; ring
    have hexp2 : a * k - (k : ℤ) * ((k : ℤ) - 1) / 2 = E + (m + 1 : ℕ) := by
      dsimp only [E]; push_cast; rw [int_choose2_succ, ham]; ring
    have hpow1 : q ^ (k + 1) * q ^ (a * ((k : ℤ) + 1) -
        ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) = q ^ E := by
      rw [← zpow_natCast q (k + 1), ← zpow_add₀ hq, hexp1]
    have hpowE : q ^ (E + (m + 1 : ℕ)) = q ^ E * q ^ (m + 1) := by
      rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq]
    have hdual := qBinom_succ_succ_dual q (m + k + 1) k
    rw [(by omega : m + k + 1 - k = m + 1), show m + k + 1 + 1 = m + k + 2 by omega] at hdual
    have hsign : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    calc (-1 : ℚ) ^ (k + 1) * q ^ E * qBinom q (m + k + 1) (k + 1)
        = (-1 : ℚ) ^ (k + 1) * q ^ E *
            (qBinom q (m + k + 2) (k + 1) - q ^ (m + 1) * qBinom q (m + k + 1) k) := by
          rw [hdual]; ring
      _ = (-1 : ℚ) ^ (k + 1) * q ^ E * qBinom q (m + k + 2) (k + 1) -
            (-1 : ℚ) ^ (k + 1) * (q ^ E * q ^ (m + 1)) * qBinom q (m + k + 1) k := by
          ring
      _ = q ^ (k + 1) *
              ((-1 : ℚ) ^ (k + 1) * q ^ (a * ((k : ℤ) + 1) -
                  ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) / 2) *
                qBinom q (m + k + 2) (k + 1)) +
            (-1 : ℚ) ^ k * q ^ (a * k - (k : ℤ) * ((k : ℤ) - 1) / 2) *
              qBinom q (m + k + 1) k := by
          rw [hexp2, hpowE, ← hpow1, hsign]; ring
  · -- Case `a = -1`: both sides vanish by alternating sign cancellation.
    rw [ha_neg1, show (-1 : ℤ) + 1 = 0 by omega, ← Int.natCast_succ,
      qBinomZZ_of_nonneg_of_lt q (le_refl 0) (by omega : (0 : ℤ) < (k + 1 : ℕ)),
      qBinomZZ_neg_one_nat q (k + 1), qBinomZZ_neg_one_nat q k]
    have hexp : ((k + 1 : ℕ) : ℤ) + -(((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2) =
        -((k : ℤ) * ((k : ℤ) + 1) / 2) := by
      push_cast; rw [int_tri_succ]; ring
    calc (0 : ℚ)
        = ((-1 : ℚ) ^ (k + 1) + (-1 : ℚ) ^ k) * q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) := by
          rw [pow_succ]; ring
      _ = q ^ (k + 1) *
              ((-1 : ℚ) ^ (k + 1) * q ^ (-(((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2))) +
            (-1 : ℚ) ^ k * q ^ (-((k : ℤ) * ((k : ℤ) + 1) / 2)) := by
          rw [add_mul, mul_left_comm (q ^ (k + 1)), ← zpow_natCast q (k + 1), ← zpow_add₀ hq,
            hexp]
  · -- Case `a ≥ 0`: reduce directly to the natural-number primary recurrence.
    have ha0 : 0 ≤ a := by omega
    set n := a.toNat
    have han : (n : ℤ) = a := Int.toNat_of_nonneg ha0
    rw [← han, ← Int.natCast_succ, ← Int.natCast_succ, qBinomZZ_natCast, qBinomZZ_natCast,
      qBinomZZ_natCast]
    exact qBinom_succ_succ q n k

private lemma prod_range_sub_eq_prod_add (q : ℚ) {k m : ℕ} (hm : m ≤ k) :
    ∏ i ∈ Finset.range m, (q ^ ((k : ℤ) - (i : ℤ)) - 1) =
      ∏ j ∈ Finset.range m, (q ^ (k - m + j + 1) - 1) := by
  calc ∏ i ∈ Finset.range m, (q ^ ((k : ℤ) - (i : ℤ)) - 1)
      = ∏ j ∈ Finset.range m, (q ^ ((k : ℤ) - ((m - 1 - j : ℕ) : ℤ)) - 1) := by
        simpa using
          (Finset.prod_range_reflect (fun i ↦ q ^ ((k : ℤ) - (i : ℤ)) - 1) m).symm
    _ = ∏ j ∈ Finset.range m, (q ^ (k - m + j + 1) - 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : (k : ℤ) - ((m - 1 - j : ℕ) : ℤ) = ((k - m + j + 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]

/-- Multiplicative step identity for `qBinomZZ` when $a \ge 0$ and $1 < q$:
$\binom{a}{b}_q \binom{b}{c}_q = \binom{a}{c}_q \binom{a - c}{a - b}_q$. -/
theorem qBinomZZ_mul_qBinomZZ_of_nonneg {q : ℚ} (hq : 1 < q) {a : ℤ} (ha : 0 ≤ a)
    (b c : ℤ) :
    qBinomZZ q a b * qBinomZZ q b c =
      qBinomZZ q a c * qBinomZZ q (a - c) (a - b) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [qBinomZZ_of_neg_right q b hc, qBinomZZ_of_neg_right q a hc, mul_zero, zero_mul]
  rcases lt_or_ge b 0 with hb | hb
  · rw [qBinomZZ_of_neg_right q a hb, zero_mul]
    rcases lt_or_ge a c with hac | hca
    · rw [qBinomZZ_of_nonneg_of_lt q ha hac, zero_mul]
    · rw [qBinomZZ_of_nonneg_of_lt q (by omega) (by omega : a - c < a - b), mul_zero]
  rcases lt_or_ge b c with hbc | hcb
  · rw [qBinomZZ_of_nonneg_of_lt q hb hbc, mul_zero]
    rcases lt_or_ge a c with hac | hca
    · rw [qBinomZZ_of_nonneg_of_lt q ha hac, zero_mul]
    · rw [qBinomZZ_of_nonneg_of_lt q (by omega) (by omega : a - c < a - b), mul_zero]
  rcases lt_or_ge a b with hab | hba
  · rw [qBinomZZ_of_nonneg_of_lt q ha hab, zero_mul,
      qBinomZZ_of_neg_right q (a - c) (by omega), mul_zero]
  set n := a.toNat
  set k := b.toNat
  set m := c.toNat
  have han : (n : ℤ) = a := Int.toNat_of_nonneg ha
  have hbk : (k : ℤ) = b := Int.toNat_of_nonneg hb
  have hcm : (m : ℤ) = c := Int.toNat_of_nonneg hc
  have hmk : m ≤ k := by omega
  have hac_nat : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
  have hab_nat : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
  rw [← han, ← hbk, ← hcm, hac_nat, hab_nat, qBinomZZ_natCast, qBinomZZ_natCast,
    qBinomZZ_natCast, qBinomZZ_natCast, ← qBinom_symm q (by omega : n - k ≤ n - m)]
  have hsub : (n - m) - (n - k) = k - m := by omega
  rw [hsub, ← qBinomZZ_natCast q n k, ← qBinomZZ_natCast q k m, ← qBinomZZ_natCast q n m,
    ← qBinomZZ_natCast q (n - m) (k - m)]
  rw [qBinomZZ_eq_prod_div_prod hq (n : ℤ) k, qBinomZZ_eq_prod_div_prod hq (k : ℤ) m,
    qBinomZZ_eq_prod_div_prod hq (n : ℤ) m,
    qBinomZZ_eq_prod_div_prod hq ((n - m : ℕ) : ℤ) (k - m)]
  have hsplit_num :
      ∏ i ∈ Finset.range k, (q ^ ((n : ℤ) - (i : ℤ)) - 1) =
        (∏ i ∈ Finset.range m, (q ^ ((n : ℤ) - (i : ℤ)) - 1)) *
          ∏ j ∈ Finset.range (k - m), (q ^ (((n - m : ℕ) : ℤ) - (j : ℤ)) - 1) := by
    conv_lhs => rw [show k = m + (k - m) by omega]
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hexp : (n : ℤ) - ((m + j : ℕ) : ℤ) = ((n - m : ℕ) : ℤ) - (j : ℤ) := by omega
    rw [hexp]
  have hsplit_den :
      ∏ i ∈ Finset.range k, (q ^ (i + 1 : ℕ) - 1) =
        (∏ i ∈ Finset.range (k - m), (q ^ (i + 1 : ℕ) - 1)) *
          ∏ i ∈ Finset.range m, (q ^ ((k : ℤ) - (i : ℤ)) - 1) := by
    conv_lhs => rw [show k = (k - m) + m by omega]
    rw [Finset.prod_range_add, prod_range_sub_eq_prod_add q hmk]
  have hpow_ne : ∀ r : ℕ, q ^ (r + 1) - 1 ≠ 0 := fun r ↦
    (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero r))).ne'
  have hkm_ne : (∏ i ∈ Finset.range m, (q ^ ((k : ℤ) - (i : ℤ)) - 1)) ≠ 0 := by
    rw [prod_range_sub_eq_prod_add q hmk]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpow_ne (k - m + j)
  have hdm_ne : (∏ i ∈ Finset.range m, (q ^ (i + 1 : ℕ) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpow_ne j
  have hdkm_ne : (∏ i ∈ Finset.range (k - m), (q ^ (i + 1 : ℕ) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpow_ne j
  rw [hsplit_num, hsplit_den]
  field_simp [hkm_ne, hdm_ne, hdkm_ne]

/-- Sharpness counterexample showing that the hypothesis $0 \le a$ in
`qBinomZZ_mul_qBinomZZ_of_nonneg` cannot be omitted: at $q = 2$, $a = -1$, $b = 0$, $c = 0$,
$\binom{-1}{0}_2 \binom{0}{0}_2 = 1 \ne 0 = \binom{-1}{0}_2 \binom{-1}{-1}_2$. -/
theorem not_qBinomZZ_mul_qBinomZZ_neg_one :
    qBinomZZ 2 (-1) 0 * qBinomZZ 2 0 0 ≠
      qBinomZZ 2 (-1) 0 * qBinomZZ 2 (-1) (-1) := by
  rw [qBinomZZ_zero_right, qBinomZZ_zero_right, qBinomZZ_of_neg_right 2 (-1) (by omega)]
  norm_num

end QBinomZZProductAndRecurrence

section QChuVandermonde

private noncomputable def chuVandSum (q : ℚ) (a b : ℤ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1),
    q ^ ((j : ℤ) * (b - (k : ℤ) + (j : ℤ))) * qBinomZZ q a j *
      qBinomZZ q b ((k : ℤ) - (j : ℤ))

private lemma chuVandSum_zero_right (q : ℚ) (a b : ℤ) : chuVandSum q a b 0 = 1 := by
  simp [chuVandSum]

private lemma chuVandSum_zero_left (q : ℚ) (b : ℤ) (k : ℕ) :
    chuVandSum q 0 b k = qBinomZZ q b k := by
  dsimp only [chuVandSum]
  rw [Finset.sum_range_succ']
  have hrest :
      ∑ x ∈ Finset.range k,
        q ^ (((x + 1 : ℕ) : ℤ) * (b - (k : ℤ) + ((x + 1 : ℕ) : ℤ))) *
          qBinomZZ q 0 (x + 1 : ℕ) * qBinomZZ q b ((k : ℤ) - ((x + 1 : ℕ) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [qBinomZZ_of_nonneg_of_lt q (le_refl 0) (by omega), mul_zero, zero_mul]
  rw [hrest, zero_add]
  simp

private lemma chuVandSum_succ_succ_dual {q : ℚ} (hq : q ≠ 0) (a b : ℤ) (k : ℕ) :
    chuVandSum q (a + 1) b (k + 1) =
      q ^ (a + b - (k : ℤ)) * chuVandSum q a b k + chuVandSum q a b (k + 1) := by
  dsimp only [chuVandSum]
  rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
  have hj0 (x : ℤ) :
      q ^ (((0 : ℕ) : ℤ) * (b - ((k + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) *
        qBinomZZ q x (0 : ℕ) * qBinomZZ q b (((k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) =
      qBinomZZ q b (k + 1 : ℕ) := by simp
  rw [hj0 (a + 1), hj0 a]
  have hmid :
      ∑ j ∈ Finset.range (k + 1),
        q ^ (((j + 1 : ℕ) : ℤ) * (b - ((k + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) *
          qBinomZZ q (a + 1) (j + 1 : ℕ) *
          qBinomZZ q b (((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) =
        (∑ j ∈ Finset.range (k + 1),
          q ^ (a + b - (k : ℤ)) *
            (q ^ ((j : ℤ) * (b - (k : ℤ) + (j : ℤ))) *
              qBinomZZ q a j * qBinomZZ q b ((k : ℤ) - (j : ℤ)))) +
        ∑ j ∈ Finset.range (k + 1),
          q ^ (((j + 1 : ℕ) : ℤ) * (b - ((k + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) *
            qBinomZZ q a (j + 1 : ℕ) *
            qBinomZZ q b (((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp1 : b - ((k + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = b - (k : ℤ) + (j : ℤ) := by
      push_cast; ring
    have hsub1 : ((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by
      push_cast; ring
    have hexp2 :
        (a + b - (k : ℤ)) + (j : ℤ) * (b - (k : ℤ) + (j : ℤ)) =
          ((j + 1 : ℕ) : ℤ) * (b - (k : ℤ) + (j : ℤ)) + (a - (j : ℤ)) := by
      push_cast; ring
    have hpow :
        q ^ (a + b - (k : ℤ)) * q ^ ((j : ℤ) * (b - (k : ℤ) + (j : ℤ))) =
          q ^ (((j + 1 : ℕ) : ℤ) * (b - (k : ℤ) + (j : ℤ))) * q ^ (a - (j : ℤ)) := by
      rw [← zpow_add₀ hq, hexp2, zpow_add₀ hq]
    have hpas := qBinomZZ_succ_succ_dual hq a j
    push_cast at hexp1 hsub1 hpas hpow ⊢
    rw [hexp1, hsub1, hpas]
    conv_lhs => rw [mul_add, add_mul]
    have hfirst :
        q ^ (((j : ℤ) + 1) * (b - (k : ℤ) + (j : ℤ))) *
            (q ^ (a - (j : ℤ)) * qBinomZZ q a j) * qBinomZZ q b ((k : ℤ) - (j : ℤ)) =
          q ^ (a + b - (k : ℤ)) *
            (q ^ ((j : ℤ) * (b - (k : ℤ) + (j : ℤ))) *
              qBinomZZ q a j * qBinomZZ q b ((k : ℤ) - (j : ℤ))) := by
      rw [← mul_assoc, ← mul_assoc, ← hpow]
      ring
    rw [hfirst]
  push_cast at hmid ⊢
  rw [hmid]
  abel

private lemma qBinomZZ_add_eq_chuVandSum {q : ℚ} (hq : q ≠ 0) (a b : ℤ) (k : ℕ) :
    qBinomZZ q (a + b) k = chuVandSum q a b k := by
  induction a using Int.induction_on generalizing k with
  | zero =>
    rw [zero_add, chuVandSum_zero_left]
  | succ n ih =>
    cases k with
    | zero => simp [chuVandSum_zero_right]
    | succ k =>
      have hpas := qBinomZZ_succ_succ_dual hq ((n : ℤ) + b) k
      have hadd : ((n : ℤ) + 1) + b = ((n : ℤ) + b) + 1 := by ring
      rw [hadd]
      push_cast at hpas ⊢
      rw [hpas, chuVandSum_succ_succ_dual hq (n : ℤ) b k]
      have h1 := ih k
      have h2 := ih (k + 1)
      push_cast at h1 h2
      rw [h1, h2]
  | pred n ih =>
    induction k with
    | zero => simp [chuVandSum_zero_right]
    | succ k ihk =>
      have hL := qBinomZZ_succ_succ_dual hq (-(n : ℤ) - 1 + b) k
      have hR := chuVandSum_succ_succ_dual hq (-(n : ℤ) - 1) b k
      have hstep : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
      have hstep_b : -(n : ℤ) - 1 + b + 1 = -(n : ℤ) + b := by omega
      rw [hstep_b] at hL
      rw [hstep] at hR
      have heq := ih (k + 1)
      push_cast at hL heq ⊢
      rw [hL, hR] at heq
      rw [ihk] at heq
      have hsub := congrArg
        (fun x ↦ x - q ^ (-(n : ℤ) - 1 + b - (k : ℤ)) * chuVandSum q (-(n : ℤ) - 1) b k) heq
      simpa using hsub

/-- **$q$-Chu--Vandermonde identity (first form)**: for all $q \in \mathbb{Q} \setminus \{0\}$ and
all integers $a, b, c \in \mathbb{Z}$,
$\binom{a + b}{c}_q = \sum_{j=0}^{c} q^{j(b - c + j)} \binom{a}{j}_q \binom{b}{c - j}_q$. -/
theorem qBinomZZ_add_eq_sum {q : ℚ} (hq : q ≠ 0) (a b c : ℤ) :
    qBinomZZ q (a + b) c =
      ∑ j ∈ Finset.Icc 0 c,
        q ^ (j * (b - c + j)) * qBinomZZ q a j * qBinomZZ q b (c - j) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [qBinomZZ_of_neg_right q (a + b) hc, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  set k := c.toNat
  have hck : (k : ℤ) = c := Int.toNat_of_nonneg hc
  rw [← hck, qBinomZZ_add_eq_chuVandSum hq a b k]
  dsimp only [chuVandSum]
  refine (Finset.sum_bij (fun j _ ↦ (j : ℤ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg j, by
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun z hz ↦ ⟨z.toNat, Finset.mem_range.mpr (by
      have hzc := Finset.mem_Icc.mp hz
      omega), Int.toNat_of_nonneg (Finset.mem_Icc.mp hz).1⟩)
    (fun _ _ ↦ rfl))

/-- **$q$-Chu--Vandermonde identity (dual/symmetric form)**: for all
$q \in \mathbb{Q} \setminus \{0\}$ and all integers $a, b, c \in \mathbb{Z}$,
$\binom{a + b}{c}_q = \sum_{j=0}^{c} q^{(c - j)(a - j)} \binom{a}{j}_q \binom{b}{c - j}_q$. -/
theorem qBinomZZ_add_eq_sum_alt {q : ℚ} (hq : q ≠ 0) (a b c : ℤ) :
    qBinomZZ q (a + b) c =
      ∑ j ∈ Finset.Icc 0 c,
        q ^ ((c - j) * (a - j)) * qBinomZZ q a j * qBinomZZ q b (c - j) := by
  rw [add_comm a b, qBinomZZ_add_eq_sum hq b a c]
  refine Finset.sum_bij (fun j _ ↦ c - j)
    (fun j hj ↦ by
      have hjc := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun z hz ↦ by
      have hzc := Finset.mem_Icc.mp hz
      exact ⟨c - z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j _ ↦ by
      rw [show a - c + j = a - (c - j) by ring]
      ring_nf)

end QChuVandermonde

section QBinomZZWitnesses

/-- Concrete rational evaluation witness at a negative upper index:
$\binom{-3}{1}_2 = -7 / 8$. -/
theorem qBinomZZ_two_neg_three_one : qBinomZZ 2 (-3) 1 = -7 / 8 := by
  rw [qBinomZZ_of_neg_left_pos_right 2 (by omega) (by omega)]
  have hq : qBinom (2 : ℚ) 3 1 = 7 := by
    have h := congrArg (Nat.castRingHom ℚ) qBinom_two_three_one
    rw [RingHom.map_qBinom] at h
    simpa using h
  have hto1 : (-(-3 : ℤ) + 1 - 1).toNat = 3 := by decide
  have hto2 : (1 : ℤ).toNat = 1 := by decide
  rw [hto1, hto2, hq]
  norm_num

/-- Concrete rational evaluation witness at a negative upper index:
$\binom{-2}{2}_2 = 7 / 32$. -/
theorem qBinomZZ_two_neg_two_two : qBinomZZ 2 (-2) 2 = 7 / 32 := by
  rw [qBinomZZ_of_neg_left_pos_right 2 (by omega) (by omega)]
  have hq : qBinom (2 : ℚ) 3 2 = 7 := by
    have hs := qBinom_symm (2 : ℚ) (by decide : 1 ≤ 3)
    rw [show 3 - 1 = 2 by decide] at hs
    have h := congrArg (Nat.castRingHom ℚ) qBinom_two_three_one
    rw [RingHom.map_qBinom] at h
    rw [hs]
    simpa using h
  have hto1 : (-(-2 : ℤ) + 2 - 1).toNat = 3 := by decide
  have hto2 : (2 : ℤ).toNat = 2 := by decide
  rw [hto1, hto2, hq]
  norm_num

/-- Concrete negative-index $q$-Chu--Vandermonde witness at $q = 2$, $a = -2$, $b = 3$, $c = 2$:
the alternating sum $7 - 21 + 14 = 0 = \binom{1}{2}_2$. -/
theorem qBinomZZ_two_neg_two_add_three_two :
    (∑ j ∈ Finset.Icc (0 : ℤ) 2,
      (2 : ℚ) ^ (j * (3 - 2 + j)) * qBinomZZ 2 (-2) j * qBinomZZ 2 3 (2 - j)) = 0 := by
  rw [← qBinomZZ_add_eq_sum (by norm_num) (-2) 3 2,
    qBinomZZ_of_nonneg_of_lt 2 (by omega) (by omega)]

end QBinomZZWitnesses

end QAnalogue
