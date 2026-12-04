/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Weyl Commutator Identities in Associative Rings

Normal-ordering and commutator expansions for elements `a`, `b`, `c` of an associative unital
ring `R` satisfying `[a, b] = c` with `[c, a] = [c, b] = 0`, together with bosonic (`c = 1`),
canonical (`c = i` in a `ℂ`-algebra), and polynomial differential operator realizations.

## Main definitions

- `WeylCommutator.weylCommCoeff`: Combinatorial Weyl commutator coefficient
  `C_{k, m, n} = k! * Nat.choose m k * Nat.choose n k`.

## Main results

- `WeylCommutator.weylCommCoeff_comm`, `WeylCommutator.weylCommCoeff_succ_right`,
  `WeylCommutator.weylCommCoeff_succ_left`: Symmetry and Pascal-type recurrences for
  `weylCommCoeff`.
- `WeylCommutator.a_mul_pow_sub_pow_mul_a`, `WeylCommutator.pow_mul_b_sub_b_mul_pow`:
  Linear power-commutator identities `[a, b ^ n] = n c b ^ (n - 1)` and
  `[a ^ m, b] = m c a ^ (m - 1)`.
- `WeylCommutator.pow_mul_pow_eq_sum_left`, `WeylCommutator.pow_mul_pow_eq_sum_right`:
  Weyl normal-ordering expansions for `a ^ m * b ^ n` and `b ^ n * a ^ m`.
- `WeylCommutator.pow_mul_sub_mul_pow_eq_sum_left`,
  `WeylCommutator.pow_mul_sub_mul_pow_eq_sum_right`:
  Commutator expansions for `[a ^ m, b ^ n]`.
- `WeylCommutator.doubleComm_sq_pow`, `WeylCommutator.doubleComm_sq_pow_one`,
  `WeylCommutator.doubleComm_sq_pow_I`:
  Nested double commutator identity `[[b ^ 2, a ^ m], a ^ m] = 2 m ^ 2 c ^ 2 a ^ (2 m - 2)` and
  its bosonic (`c = 1`) and canonical (`c = i`) specializations.
- `WeylCommutator.poly_derivative_mul_X_sub`, `WeylCommutator.exists_weyl_pair_poly_end`,
  `WeylCommutator.poly_end_doubleComm_apply`, `WeylCommutator.not_exists_weyl_pair_commRing`,
  `WeylCommutator.poly_X_mul_derivative_sub_ne_one`:
  Polynomial differential operator realizations in `Module.End R (Polynomial R)` and
  non-existence in nontrivial commutative rings.

## References

* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, 2001 (`doi:10.1090/gsm/030`).
* J.-E. Björk, *Rings of Differential Operators*, North-Holland Mathematical Library, 1979
  (`doi:10.1016/s0924-6509(08)x7036-9`).
* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press, 2004
  (`doi:10.1017/cbo9780511841699`).
-/

public section

namespace WeylCommutator

universe u

/-! ### 1. Weyl Commutator Coefficients -/

/-- Combinatorial Weyl commutator coefficient `k! * Nat.choose m k * Nat.choose n k`. -/
@[expose]
def weylCommCoeff (k m n : ℕ) : ℕ :=
  k.factorial * m.choose k * n.choose k

/-- Unfolding lemma for `weylCommCoeff`. -/
theorem weylCommCoeff_def (k m n : ℕ) :
    weylCommCoeff k m n = k.factorial * m.choose k * n.choose k :=
  rfl

/-- At `k = 0`, the Weyl commutator coefficient equals `1`. -/
@[simp]
theorem weylCommCoeff_zero (m n : ℕ) : weylCommCoeff 0 m n = 1 := by
  simp [weylCommCoeff]

/-- When `m = 0` and `k ≥ 1`, the Weyl commutator coefficient vanishes. -/
@[simp]
theorem weylCommCoeff_zero_left (k n : ℕ) : weylCommCoeff (k + 1) 0 n = 0 := by
  simp [weylCommCoeff]

/-- When `n = 0` and `k ≥ 1`, the Weyl commutator coefficient vanishes. -/
@[simp]
theorem weylCommCoeff_zero_right (k m : ℕ) : weylCommCoeff (k + 1) m 0 = 0 := by
  simp [weylCommCoeff]

/-- At `k = 1`, the Weyl commutator coefficient equals `m * n`. -/
@[simp]
theorem weylCommCoeff_one (m n : ℕ) : weylCommCoeff 1 m n = m * n := by
  simp [weylCommCoeff]

/-- Vanishing of `weylCommCoeff k m n` when `m < k`. -/
theorem weylCommCoeff_eq_zero_of_lt_left {k m n : ℕ} (h : m < k) :
    weylCommCoeff k m n = 0 := by
  simp [weylCommCoeff, Nat.choose_eq_zero_of_lt h]

/-- Vanishing of `weylCommCoeff k m n` when `n < k`. -/
theorem weylCommCoeff_eq_zero_of_lt_right {k m n : ℕ} (h : n < k) :
    weylCommCoeff k m n = 0 := by
  simp [weylCommCoeff, Nat.choose_eq_zero_of_lt h]

private lemma weylCommCoeff_eq_zero_of_min_lt {k m n : ℕ} (h : min m n < k) :
    weylCommCoeff k m n = 0 := by
  rcases min_lt_iff.mp h with hm | hn
  · exact weylCommCoeff_eq_zero_of_lt_left hm
  · exact weylCommCoeff_eq_zero_of_lt_right hn

/-- Symmetry of `weylCommCoeff k m n` in `m` and `n`. -/
theorem weylCommCoeff_comm (k m n : ℕ) : weylCommCoeff k m n = weylCommCoeff k n m := by
  simp only [weylCommCoeff]
  ring

/-- Pascal-type recurrence in the third argument `n + 1`. -/
theorem weylCommCoeff_succ_right (k m n : ℕ) :
    weylCommCoeff (k + 1) m (n + 1) =
      weylCommCoeff (k + 1) m n + (m - k) * weylCommCoeff k m n := by
  simp only [weylCommCoeff]
  rw [Nat.choose_succ_succ n k]
  have hchoose : m.choose (k + 1) * (k + 1) = (m - k) * m.choose k := by
    rw [Nat.choose_succ_right_eq, mul_comm]
  calc
    (k + 1).factorial * m.choose (k + 1) * (n.choose k + n.choose (k + 1))
      = (k + 1).factorial * m.choose (k + 1) * n.choose (k + 1) +
          k.factorial * (m.choose (k + 1) * (k + 1)) * n.choose k := by
          rw [Nat.factorial_succ]
          ring
    _ = (k + 1).factorial * m.choose (k + 1) * n.choose (k + 1) +
          (m - k) * (k.factorial * m.choose k * n.choose k) := by
          rw [hchoose]
          ring

/-- Pascal-type recurrence in the second argument `m + 1`. -/
theorem weylCommCoeff_succ_left (k m n : ℕ) :
    weylCommCoeff (k + 1) (m + 1) n =
      weylCommCoeff (k + 1) m n + (n - k) * weylCommCoeff k m n := by
  rw [weylCommCoeff_comm (k + 1) (m + 1) n, weylCommCoeff_succ_right,
    weylCommCoeff_comm (k + 1) n m, weylCommCoeff_comm k n m]

/-! ### 2. Linear Power-Commutator Identities -/

/-- Normal ordering `a * b ^ n = b ^ n * a + n * c * b ^ (n - 1)` when `a * b - b * a = c`
and `c` commutes with `b`. -/
theorem a_mul_pow_eq {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hcb : Commute c b) (n : ℕ) :
    a * b ^ n = b ^ n * a + (n : R) * c * b ^ (n - 1) := by
  have hab' : a * b = b * a + c := sub_eq_iff_eq_add'.mp hab
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      exact hab'
    | succ j =>
      have hstep : a * b ^ (j + 2) = b * (a * b ^ (j + 1)) + c * b ^ (j + 1) := by
        calc
          a * b ^ (j + 2) = (a * b) * b ^ (j + 1) := by rw [pow_succ', ← mul_assoc]
          _ = (b * a + c) * b ^ (j + 1) := by rw [hab']
          _ = b * (a * b ^ (j + 1)) + c * b ^ (j + 1) := by rw [add_mul, mul_assoc]
      rw [hstep, ih]
      simp only [Nat.add_sub_cancel]
      have hbc : b * c = c * b := hcb.symm.eq
      have hcast_comm : b * ((j + 1 : ℕ) : R) = ((j + 1 : ℕ) : R) * b :=
        (Nat.cast_commute (j + 1) b).symm.eq
      calc
        b * (b ^ (j + 1) * a + ((j + 1 : ℕ) : R) * c * b ^ j) + c * b ^ (j + 1)
          = (b * b ^ (j + 1)) * a + (b * ((j + 1 : ℕ) : R)) * c * b ^ j +
              c * b ^ (j + 1) := by noncomm_ring
        _ = b ^ (j + 2) * a + ((j + 1 : ℕ) : R) * (b * c) * b ^ j +
              c * b ^ (j + 1) := by
            rw [← pow_succ', hcast_comm]
            noncomm_ring
        _ = b ^ (j + 2) * a + ((j + 1 : ℕ) : R) * c * (b * b ^ j) +
              c * b ^ (j + 1) := by
            rw [hbc]
            noncomm_ring
        _ = b ^ (j + 2) * a + (((j + 1 : ℕ) : R) + 1) * c * b ^ (j + 1) := by
            rw [← pow_succ']
            noncomm_ring
        _ = b ^ (j + 2) * a + ((j + 2 : ℕ) : R) * c * b ^ (j + 1) := by
            norm_cast

/-- Linear commutator identity `a * b ^ n - b ^ n * a = n * c * b ^ (n - 1)`. -/
theorem a_mul_pow_sub_pow_mul_a {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hcb : Commute c b) (n : ℕ) :
    a * b ^ n - b ^ n * a = (n : R) * c * b ^ (n - 1) :=
  sub_eq_iff_eq_add'.mpr (a_mul_pow_eq hab hcb n)

/-- Normal ordering `a ^ m * b = b * a ^ m + m * c * a ^ (m - 1)` when `a * b - b * a = c`
and `c` commutes with `a`. -/
theorem pow_mul_b_eq {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (m : ℕ) :
    a ^ m * b = b * a ^ m + (m : R) * c * a ^ (m - 1) := by
  have hba : b * a - a * b = -c := by
    rw [← hab, neg_sub]
  have h := a_mul_pow_eq hba hca.neg_left m
  calc
    a ^ m * b = (a ^ m * b + (m : R) * (-c) * a ^ (m - 1)) + (m : R) * c * a ^ (m - 1) := by
        noncomm_ring
    _ = b * a ^ m + (m : R) * c * a ^ (m - 1) := by rw [← h]

/-- Linear commutator identity `a ^ m * b - b * a ^ m = m * c * a ^ (m - 1)`. -/
theorem pow_mul_b_sub_b_mul_pow {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (m : ℕ) :
    a ^ m * b - b * a ^ m = (m : R) * c * a ^ (m - 1) :=
  sub_eq_iff_eq_add'.mpr (pow_mul_b_eq hab hca m)

/-! ### 3. General Weyl Normal-Ordering and Commutator Expansions -/

private lemma sum_range_eq_of_le {R : Type u} [Ring R] (f : ℕ → R)
    {N M : ℕ} (hNM : N ≤ M) (hzero : ∀ k, N < k → f k = 0) :
    ∑ k ∈ Finset.range (M + 1), f k = ∑ k ∈ Finset.range (N + 1), f k := by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM))
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  exact hzero k hk

private lemma weyl_term_mul_b {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (hcb : Commute c b)
    {k m n : ℕ} (hkn : k ≤ n) :
    (weylCommCoeff k m n : R) * c ^ k * b ^ (n - k) * a ^ (m - k) * b =
      (weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) +
        (((m - k) * weylCommCoeff k m n : ℕ) : R) *
          c ^ (k + 1) * b ^ (n - k) * a ^ (m - k - 1) := by
  have hpow_b : b ^ (n - k) * b = b ^ ((n + 1) - k) := by
    rw [← pow_succ, show n - k + 1 = (n + 1) - k by omega]
  have hbc : b ^ (n - k) * c = c * b ^ (n - k) := (hcb.pow_right (n - k)).symm.eq
  have hcast_comm :
      ((m - k : ℕ) : R) * ((weylCommCoeff k m n : R) * c ^ k) =
        (weylCommCoeff k m n : R) * c ^ k * ((m - k : ℕ) : R) :=
    (Nat.cast_commute (m - k) ((weylCommCoeff k m n : R) * c ^ k)).eq
  rw [mul_assoc _ (a ^ (m - k)) b, pow_mul_b_eq hab hca (m - k), mul_add]
  congr 1
  · calc
      (weylCommCoeff k m n : R) * c ^ k * b ^ (n - k) * (b * a ^ (m - k))
        = (weylCommCoeff k m n : R) * c ^ k * (b ^ (n - k) * b) * a ^ (m - k) := by
          noncomm_ring
      _ = (weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) := by
          rw [hpow_b]
  · calc
      (weylCommCoeff k m n : R) * c ^ k * b ^ (n - k) *
          (((m - k : ℕ) : R) * c * a ^ (m - k - 1))
        = (weylCommCoeff k m n : R) * c ^ k *
            (b ^ (n - k) * ((m - k : ℕ) : R)) * c * a ^ (m - k - 1) := by
          noncomm_ring
      _ = (weylCommCoeff k m n : R) * c ^ k *
            (((m - k : ℕ) : R) * b ^ (n - k)) * c * a ^ (m - k - 1) := by
          rw [(Nat.cast_commute (m - k) (b ^ (n - k))).symm.eq]
      _ = ((weylCommCoeff k m n : R) * c ^ k * ((m - k : ℕ) : R)) *
            (b ^ (n - k) * c) * a ^ (m - k - 1) := by
          noncomm_ring
      _ = ((m - k : ℕ) : R) * (weylCommCoeff k m n : R) * (c ^ k * c) *
            b ^ (n - k) * a ^ (m - k - 1) := by
          rw [← hcast_comm, hbc]
          noncomm_ring
      _ = (((m - k) * weylCommCoeff k m n : ℕ) : R) *
            c ^ (k + 1) * b ^ (n - k) * a ^ (m - k - 1) := by
          rw [← Nat.cast_mul, ← pow_succ]

/-- Weyl normal-ordering formula expanding `a ^ m * b ^ n` with `b` powers to the left of `a`
powers. -/
theorem pow_mul_pow_eq_sum_left {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (hcb : Commute c b) (m n : ℕ) :
    a ^ m * b ^ n =
      ∑ k ∈ Finset.range (min m n + 1),
        (weylCommCoeff k m n : R) * c ^ k * b ^ (n - k) * a ^ (m - k) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let N := min m n
    have hN_le : N ≤ min m n + 1 := Nat.le_succ N
    have hN1_le : min m (n + 1) ≤ N + 1 := by omega
    -- Step 1: Extend the unshifted sum to `N + 2` and reindex the shifted commutator sum.
    have h1 :
        ∑ k ∈ Finset.range (N + 2),
          (weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) =
        ∑ k ∈ Finset.range (N + 1),
          (weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) := by
      apply sum_range_eq_of_le _ hN_le
      intro k hk
      rw [weylCommCoeff_eq_zero_of_min_lt hk]
      simp
    let g : ℕ → R := fun k ↦
      if k = 0 then 0
      else (((m - (k - 1)) * weylCommCoeff (k - 1) m n : ℕ) : R) *
        c ^ k * b ^ ((n + 1) - k) * a ^ (m - k)
    have h2 :
        ∑ k ∈ Finset.range (N + 2), g k =
        ∑ k ∈ Finset.range (N + 1),
          (((m - k) * weylCommCoeff k m n : ℕ) : R) *
            c ^ (k + 1) * b ^ (n - k) * a ^ (m - k - 1) := by
      rw [Finset.sum_range_succ']
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : m - (k + 1) = m - k - 1 := by omega
      rw [hsub1, hsub2]
    -- Step 2: Multiply the inductive hypothesis on the right by `b` and combine via Pascal.
    have hmain :
        a ^ m * b ^ (n + 1) =
          ∑ k ∈ Finset.range (N + 2),
            (weylCommCoeff k m (n + 1) : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) := by
      calc
        a ^ m * b ^ (n + 1) = (a ^ m * b ^ n) * b := by
            rw [pow_succ]
            noncomm_ring
        _ = (∑ k ∈ Finset.range (N + 1),
              (weylCommCoeff k m n : R) * c ^ k * b ^ (n - k) * a ^ (m - k)) * b := by
            rw [ih]
        _ = ∑ k ∈ Finset.range (N + 1),
              ((weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) +
               (((m - k) * weylCommCoeff k m n : ℕ) : R) *
                 c ^ (k + 1) * b ^ (n - k) * a ^ (m - k - 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            exact weyl_term_mul_b hab hca hcb (by omega)
        _ = (∑ k ∈ Finset.range (N + 1),
              (weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k)) +
            (∑ k ∈ Finset.range (N + 1),
              (((m - k) * weylCommCoeff k m n : ℕ) : R) *
                c ^ (k + 1) * b ^ (n - k) * a ^ (m - k - 1)) :=
            Finset.sum_add_distrib
        _ = (∑ k ∈ Finset.range (N + 2),
              (weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k)) +
            ∑ k ∈ Finset.range (N + 2), g k := by
            rw [← h1, ← h2]
        _ = ∑ k ∈ Finset.range (N + 2),
              ((weylCommCoeff k m n : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) + g k) :=
            Finset.sum_add_distrib.symm
        _ = ∑ k ∈ Finset.range (N + 2),
              (weylCommCoeff k m (n + 1) : R) * c ^ k * b ^ ((n + 1) - k) * a ^ (m - k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases k with
            | zero =>
              simp [g]
            | succ j =>
              simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [weylCommCoeff_succ_right, Nat.cast_add, Nat.cast_mul]
              noncomm_ring
    -- Step 3: Truncate the upper range from `N + 1` back down to `min m (n + 1)`.
    rw [hmain]
    apply sum_range_eq_of_le _ hN1_le
    intro k hk
    rw [weylCommCoeff_eq_zero_of_min_lt hk]
    simp

/-- Dual Weyl normal-ordering formula expanding `b ^ n * a ^ m` with `a` powers to the left of
`b` powers. -/
theorem pow_mul_pow_eq_sum_right {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (hcb : Commute c b) (m n : ℕ) :
    b ^ n * a ^ m =
      ∑ k ∈ Finset.range (min m n + 1),
        (-1 : R) ^ k * (weylCommCoeff k m n : R) * c ^ k * a ^ (m - k) * b ^ (n - k) := by
  have hba : b * a - a * b = -c := by
    rw [← hab, neg_sub]
  rw [pow_mul_pow_eq_sum_left hba hcb.neg_left hca.neg_left n m, min_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weylCommCoeff_comm k n m]
  have hneg : (-c) ^ k = (-1 : R) ^ k * c ^ k := by
    rw [neg_eq_neg_one_mul]
    exact (Commute.neg_one_left c).mul_pow k
  have hcomm_cast :
      (weylCommCoeff k m n : R) * (-1 : R) ^ k = (-1 : R) ^ k * (weylCommCoeff k m n : R) :=
    (Nat.cast_commute (weylCommCoeff k m n) ((-1 : R) ^ k)).eq
  calc
    (weylCommCoeff k m n : R) * (-c) ^ k * a ^ (m - k) * b ^ (n - k)
      = ((weylCommCoeff k m n : R) * (-1 : R) ^ k) * c ^ k * a ^ (m - k) * b ^ (n - k) := by
        rw [hneg]
        noncomm_ring
    _ = (-1 : R) ^ k * (weylCommCoeff k m n : R) * c ^ k * a ^ (m - k) * b ^ (n - k) := by
        rw [hcomm_cast]

private lemma sum_range_succ_eq_zero_add_Icc {R : Type u} [Ring R] (f : ℕ → R) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N),
    Nat.succ_eq_add_one, zero_add, Finset.Ico_add_one_right_eq_Icc]

/-- Commutator expansion `[a ^ m, b ^ n]` with `b` powers to the left of `a` powers. -/
theorem pow_mul_sub_mul_pow_eq_sum_left {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (hcb : Commute c b) (m n : ℕ) :
    a ^ m * b ^ n - b ^ n * a ^ m =
      ∑ k ∈ Finset.Icc 1 (min m n),
        (weylCommCoeff k m n : R) * c ^ k * b ^ (n - k) * a ^ (m - k) := by
  rw [pow_mul_pow_eq_sum_left hab hca hcb m n, sum_range_succ_eq_zero_add_Icc]
  simp

/-- Commutator expansion `[a ^ m, b ^ n]` with `a` powers to the left of `b` powers. -/
theorem pow_mul_sub_mul_pow_eq_sum_right {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (hcb : Commute c b) (m n : ℕ) :
    a ^ m * b ^ n - b ^ n * a ^ m =
      - ∑ k ∈ Finset.Icc 1 (min m n),
          (-1 : R) ^ k * (weylCommCoeff k m n : R) * c ^ k * a ^ (m - k) * b ^ (n - k) := by
  have h := pow_mul_pow_eq_sum_right hab hca hcb m n
  rw [sum_range_succ_eq_zero_add_Icc] at h
  simp only [pow_zero, weylCommCoeff_zero, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h
  rw [h]
  abel

/-! ### 4. Double Commutator with Quadratic Elements -/

/-- Nested double commutator identity
`[[b ^ 2, a ^ m], a ^ m] = 2 * m ^ 2 * c ^ 2 * a ^ (2 * m - 2)` when `a * b - b * a = c` and `c`
commutes with `a`. -/
theorem doubleComm_sq_pow {R : Type u} [Ring R] {a b c : R}
    (hab : a * b - b * a = c) (hca : Commute c a) (m : ℕ) :
    (b ^ 2 * a ^ m - a ^ m * b ^ 2) * a ^ m - a ^ m * (b ^ 2 * a ^ m - a ^ m * b ^ 2) =
      2 * (m : R) ^ 2 * c ^ 2 * a ^ (2 * m - 2) := by
  -- Step 1: Express `d = [b, a ^ m]` and note that `d` commutes with `a ^ m`.
  set d : R := b * a ^ m - a ^ m * b
  have hd_eq : d = - ((m : R) * c * a ^ (m - 1)) := by
    have h := pow_mul_b_sub_b_mul_pow hab hca m
    calc
      d = - (a ^ m * b - b * a ^ m) := by simp [d]
      _ = - ((m : R) * c * a ^ (m - 1)) := by rw [h]
  have hd_comm : Commute d (a ^ m) := by
    rw [hd_eq]
    have hca_pow : Commute c (a ^ m) := hca.pow_right m
    have ha_comm : Commute (a ^ (m - 1)) (a ^ m) := (Commute.pow_self a (m - 1)).pow_right m
    exact (((Nat.cast_commute m (a ^ m)).mul_left hca_pow).mul_left ha_comm).neg_left
  -- Step 2: Reduce `[[b ^ 2, a ^ m], a ^ m]` to `2 * d ^ 2` via `[b ^ 2, a ^ m] = b * d + d * b`.
  have hsq : b ^ 2 * a ^ m - a ^ m * b ^ 2 = b * d + d * b := by
    simp only [d]
    noncomm_ring
  have hdouble :
      (b ^ 2 * a ^ m - a ^ m * b ^ 2) * a ^ m - a ^ m * (b ^ 2 * a ^ m - a ^ m * b ^ 2) =
        2 * d ^ 2 := by
    rw [hsq]
    calc
      (b * d + d * b) * a ^ m - a ^ m * (b * d + d * b)
        = b * (d * a ^ m) + d * b * a ^ m - a ^ m * b * d - (a ^ m * d) * b := by noncomm_ring
      _ = b * (a ^ m * d) + d * b * a ^ m - a ^ m * b * d - (d * a ^ m) * b := by
          rw [hd_comm.eq]
      _ = (b * a ^ m - a ^ m * b) * d + d * (b * a ^ m - a ^ m * b) := by noncomm_ring
      _ = d * d + d * d := rfl
      _ = 2 * d ^ 2 := by noncomm_ring
  -- Step 3: Expand `2 * d ^ 2` using `[c, a ^ (m - 1)] = 0`.
  rw [hdouble, hd_eq]
  have hca_sub : Commute c (a ^ (m - 1)) := hca.pow_right (m - 1)
  have hpow : a ^ (m - 1) * a ^ (m - 1) = a ^ (2 * m - 2) := by
    rw [← pow_add, show (m - 1) + (m - 1) = 2 * m - 2 by omega]
  calc
    2 * (- ((m : R) * c * a ^ (m - 1))) ^ 2
      = 2 * ((m : R) * c * (a ^ (m - 1) * (m : R)) * c * a ^ (m - 1)) := by noncomm_ring
    _ = 2 * ((m : R) * c * ((m : R) * a ^ (m - 1)) * c * a ^ (m - 1)) := by
        rw [(Nat.cast_commute m (a ^ (m - 1))).symm.eq]
    _ = 2 * ((m : R) * (c * (m : R)) * a ^ (m - 1) * c * a ^ (m - 1)) := by noncomm_ring
    _ = 2 * ((m : R) * ((m : R) * c) * a ^ (m - 1) * c * a ^ (m - 1)) := by
        rw [(Nat.cast_commute m c).symm.eq]
    _ = 2 * (m : R) ^ 2 * c * (a ^ (m - 1) * c) * a ^ (m - 1) := by noncomm_ring
    _ = 2 * (m : R) ^ 2 * c * (c * a ^ (m - 1)) * a ^ (m - 1) := by rw [hca_sub.eq]
    _ = 2 * (m : R) ^ 2 * c ^ 2 * (a ^ (m - 1) * a ^ (m - 1)) := by noncomm_ring
    _ = 2 * (m : R) ^ 2 * c ^ 2 * a ^ (2 * m - 2) := by rw [hpow]

/-! ### 5. Bosonic (`c = 1`) and Canonical (`c = i`) Specializations -/

/-- Bosonic Weyl normal-ordering formula for `a ^ m * b ^ n` when `a * b - b * a = 1`. -/
theorem pow_mul_pow_eq_sum_left_one {R : Type u} [Ring R] {a b : R}
    (hab : a * b - b * a = 1) (m n : ℕ) :
    a ^ m * b ^ n =
      ∑ k ∈ Finset.range (min m n + 1),
        (weylCommCoeff k m n : R) * b ^ (n - k) * a ^ (m - k) := by
  simpa using pow_mul_pow_eq_sum_left hab (Commute.one_left a) (Commute.one_left b) m n

/-- Bosonic commutator expansion `[a ^ m, b ^ n]` with `b` powers on the left. -/
theorem pow_mul_sub_mul_pow_eq_sum_left_one {R : Type u} [Ring R] {a b : R}
    (hab : a * b - b * a = 1) (m n : ℕ) :
    a ^ m * b ^ n - b ^ n * a ^ m =
      ∑ k ∈ Finset.Icc 1 (min m n),
        (weylCommCoeff k m n : R) * b ^ (n - k) * a ^ (m - k) := by
  simpa using pow_mul_sub_mul_pow_eq_sum_left hab (Commute.one_left a) (Commute.one_left b) m n

/-- Bosonic commutator expansion `[a ^ m, b ^ n]` with `a` powers on the left. -/
theorem pow_mul_sub_mul_pow_eq_sum_right_one {R : Type u} [Ring R] {a b : R}
    (hab : a * b - b * a = 1) (m n : ℕ) :
    a ^ m * b ^ n - b ^ n * a ^ m =
      - ∑ k ∈ Finset.Icc 1 (min m n),
          (-1 : R) ^ k * (weylCommCoeff k m n : R) * a ^ (m - k) * b ^ (n - k) := by
  simpa using pow_mul_sub_mul_pow_eq_sum_right hab (Commute.one_left a) (Commute.one_left b) m n

/-- Bosonic double commutator `[[b ^ 2, a ^ m], a ^ m] = 2 * m ^ 2 * a ^ (2 * m - 2)`. -/
theorem doubleComm_sq_pow_one {R : Type u} [Ring R] {a b : R}
    (hab : a * b - b * a = 1) (m : ℕ) :
    (b ^ 2 * a ^ m - a ^ m * b ^ 2) * a ^ m - a ^ m * (b ^ 2 * a ^ m - a ^ m * b ^ 2) =
      2 * (m : R) ^ 2 * a ^ (2 * m - 2) := by
  simpa using doubleComm_sq_pow hab (Commute.one_left a) m

/-- Canonical `ℂ`-algebra Weyl normal-ordering formula when `φ * π - π * φ = algebraMap ℂ A i`. -/
theorem pow_mul_pow_eq_sum_left_I {A : Type u} [Ring A] [Algebra ℂ A] {φ π : A}
    (hφπ : φ * π - π * φ = algebraMap ℂ A Complex.I) (m n : ℕ) :
    φ ^ m * π ^ n =
      ∑ k ∈ Finset.range (min m n + 1),
        (weylCommCoeff k m n : A) * (algebraMap ℂ A Complex.I) ^ k * π ^ (n - k) * φ ^ (m - k) :=
  pow_mul_pow_eq_sum_left hφπ (Algebra.commute_algebraMap_left Complex.I φ)
    (Algebra.commute_algebraMap_left Complex.I π) m n

/-- Canonical `ℂ`-algebra commutator expansion `[φ ^ m, π ^ n]` with `π` powers on the left. -/
theorem pow_mul_sub_mul_pow_eq_sum_left_I {A : Type u} [Ring A] [Algebra ℂ A] {φ π : A}
    (hφπ : φ * π - π * φ = algebraMap ℂ A Complex.I) (m n : ℕ) :
    φ ^ m * π ^ n - π ^ n * φ ^ m =
      ∑ k ∈ Finset.Icc 1 (min m n),
        (weylCommCoeff k m n : A) * (algebraMap ℂ A Complex.I) ^ k * π ^ (n - k) * φ ^ (m - k) :=
  pow_mul_sub_mul_pow_eq_sum_left hφπ (Algebra.commute_algebraMap_left Complex.I φ)
    (Algebra.commute_algebraMap_left Complex.I π) m n

/-- Canonical `ℂ`-algebra commutator expansion `[φ ^ m, π ^ n]` with `φ` powers on the left. -/
theorem pow_mul_sub_mul_pow_eq_sum_right_I {A : Type u} [Ring A] [Algebra ℂ A] {φ π : A}
    (hφπ : φ * π - π * φ = algebraMap ℂ A Complex.I) (m n : ℕ) :
    φ ^ m * π ^ n - π ^ n * φ ^ m =
      - ∑ k ∈ Finset.Icc 1 (min m n),
          (-1 : A) ^ k * (weylCommCoeff k m n : A) *
            (algebraMap ℂ A Complex.I) ^ k * φ ^ (m - k) * π ^ (n - k) :=
  pow_mul_sub_mul_pow_eq_sum_right hφπ (Algebra.commute_algebraMap_left Complex.I φ)
    (Algebra.commute_algebraMap_left Complex.I π) m n

/-- Canonical `ℂ`-algebra double commutator
`[[π ^ 2, φ ^ m], φ ^ m] = -2 * m ^ 2 * φ ^ (2 * m - 2)` when
`φ * π - π * φ = algebraMap ℂ A i`. -/
theorem doubleComm_sq_pow_I {A : Type u} [Ring A] [Algebra ℂ A] {φ π : A}
    (hφπ : φ * π - π * φ = algebraMap ℂ A Complex.I) (m : ℕ) :
    (π ^ 2 * φ ^ m - φ ^ m * π ^ 2) * φ ^ m - φ ^ m * (π ^ 2 * φ ^ m - φ ^ m * π ^ 2) =
      -2 * (m : A) ^ 2 * φ ^ (2 * m - 2) := by
  rw [doubleComm_sq_pow hφπ (Algebra.commute_algebraMap_left Complex.I φ) m]
  have hI2 : (algebraMap ℂ A Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [hI2]
  noncomm_ring

/-! ### 6. Polynomial Differential Operators and Commutative Rings -/

/-- For any commutative ring `R`, differentiation and multiplication by `X` on `Polynomial R`
satisfy `[d/dX, X] = 1` in `Module.End R (Polynomial R)`. -/
theorem poly_derivative_mul_X_sub {R : Type u} [CommRing R] :
    (Polynomial.derivative : Module.End R (Polynomial R)) *
        LinearMap.mulLeft R Polynomial.X -
      LinearMap.mulLeft R Polynomial.X *
        (Polynomial.derivative : Module.End R (Polynomial R)) = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  change Polynomial.derivative ((Polynomial.X : Polynomial R) * p) -
    Polynomial.X * Polynomial.derivative p = p
  rw [Polynomial.derivative_mul (f := (Polynomial.X : Polynomial R)) (g := p),
    Polynomial.derivative_X, one_mul]
  ring

/-- The endomorphism ring `Module.End ℚ (Polynomial ℚ)` with `a = d/dX` and `b = X * ·`
realizes `[a, b] = 1` and the quadratic double-commutator identity. -/
theorem exists_weyl_pair_poly_end :
    ∃ (R : Type) (_ : Ring R) (a b : R),
      a * b - b * a = 1 ∧
        ∀ m : ℕ,
          (b ^ 2 * a ^ m - a ^ m * b ^ 2) * a ^ m - a ^ m * (b ^ 2 * a ^ m - a ^ m * b ^ 2) =
            2 * (m : R) ^ 2 * a ^ (2 * m - 2) :=
  ⟨Module.End ℚ (Polynomial ℚ), inferInstance,
    Polynomial.derivative, LinearMap.mulLeft ℚ Polynomial.X,
    poly_derivative_mul_X_sub (R := ℚ),
    doubleComm_sq_pow_one (poly_derivative_mul_X_sub (R := ℚ))⟩

/-- Explicit action of the double commutator `[[X^2, (d/dX)^m], (d/dX)^m]` on polynomials in
`Polynomial ℚ`. -/
theorem poly_end_doubleComm_apply (m : ℕ) (p : Polynomial ℚ) :
    (((LinearMap.mulLeft ℚ Polynomial.X : Module.End ℚ (Polynomial ℚ)) ^ 2 *
        (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ m -
      (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ m *
        (LinearMap.mulLeft ℚ Polynomial.X : Module.End ℚ (Polynomial ℚ)) ^ 2) *
      (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ m -
      (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ m *
        ((LinearMap.mulLeft ℚ Polynomial.X : Module.End ℚ (Polynomial ℚ)) ^ 2 *
          (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ m -
        (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ m *
          (LinearMap.mulLeft ℚ Polynomial.X : Module.End ℚ (Polynomial ℚ)) ^ 2)) p =
      (2 * (m : ℚ) ^ 2) •
        ((Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) ^ (2 * m - 2)) p := by
  rw [doubleComm_sq_pow_one (poly_derivative_mul_X_sub (R := ℚ)) m]
  have hcoeff :
      (2 : Module.End ℚ (Polynomial ℚ)) *
          ((m : ℕ) : Module.End ℚ (Polynomial ℚ)) ^ 2 =
        algebraMap ℚ (Module.End ℚ (Polynomial ℚ)) (2 * (m : ℚ) ^ 2) := by
    simp only [map_mul, map_ofNat, map_pow, map_natCast]
  rw [hcoeff, mul_apply_eq_comp, Module.algebraMap_end_apply]

/-- Negative witness: no nontrivial commutative ring admits elements satisfying
`a * b - b * a = 1`. -/
theorem not_exists_weyl_pair_commRing (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ a b : R, a * b - b * a = 1 := by
  rintro ⟨a, b, hab⟩
  have hzero : a * b - b * a = 0 := sub_eq_zero.mpr (mul_comm a b)
  exact zero_ne_one (hzero.symm.trans hab)

/-- Negative witness in `Module.End ℚ (Polynomial ℚ)`: reversing the order of `X * ·` and `d/dX`
gives `[X * ·, d/dX] ≠ 1`. -/
theorem poly_X_mul_derivative_sub_ne_one :
    LinearMap.mulLeft ℚ Polynomial.X *
        (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) -
      (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) *
        LinearMap.mulLeft ℚ Polynomial.X ≠ 1 := by
  intro h
  have h1 : (1 : Module.End ℚ (Polynomial ℚ)) 1 = (-1 : Module.End ℚ (Polynomial ℚ)) 1 := by
    have hneg :
        LinearMap.mulLeft ℚ Polynomial.X *
            (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) -
          (Polynomial.derivative : Module.End ℚ (Polynomial ℚ)) *
            LinearMap.mulLeft ℚ Polynomial.X = -1 := by
      rw [← poly_derivative_mul_X_sub]
      abel
    exact DFunLike.congr_fun (h.symm.trans hneg) 1
  simp only [one_apply_eq_self, LinearMap.neg_apply] at h1
  have h2 : (1 : Polynomial ℚ) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h1
  norm_num at h2

end WeylCommutator
