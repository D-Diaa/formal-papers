/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Num.Basic

/-!
# Binary Integer Square Roots on `PosNum`

This module constructs and verifies two binary integer square root algorithms on `PosNum`,
complementing `PaperLib.Data.Num.Basic` and `Mathlib.Data.Nat.Sqrt`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Bisection square root (`PaperLib.PosNum.sqrt`)**: applies `PaperLib.PosNum.monMax` to the
   downward-closed quadratic predicate `fun q ↦ decide (q * q ≤ p)` on `[1, 2 ^ (log p / 2 + 1))`,
   establishing lower/upper square enclosure (`PaperLib.PosNum.sqrt_mul_self_le`,
   `PaperLib.PosNum.lt_succ_sqrt_mul_self`), natural-number square bounds
   (`PaperLib.PosNum.sqrt_to_nat_sq_le`, `PaperLib.PosNum.lt_succ_sqrt_to_nat_sq`), Galois
   equivalence (`PaperLib.PosNum.le_sqrt_iff_mul_self_le`,
   `PaperLib.PosNum.nat_le_sqrt_iff_mul_self_le`), uniqueness characterizations
   (`PaperLib.PosNum.eq_sqrt_of_sq_bounds`, `PaperLib.PosNum.eq_sqrt_of_sq_lt_succ`,
   `PaperLib.PosNum.eq_sqrt_of_le_iff`), and exact agreement with `Nat.sqrt`
   (`PaperLib.PosNum.sqrt_to_nat`).
2. **Two-bit structural recursive square root (`PaperLib.PosNum.fastSqrt`)**: peels two trailing
   binary constructors at a time without computing `PaperLib.PosNum.log` or running a bisection
   loop, testing the full input against `(2 * q + 1) ^ 2` at each step. Establishes square
   enclosure (`PaperLib.PosNum.fastSqrt_mul_self_le`, `PaperLib.PosNum.lt_succ_fastSqrt_mul_self`),
   strict upper-bound implication (`PaperLib.PosNum.lt_mul_self_of_fastSqrt_lt`), exact equality
   with `PaperLib.PosNum.sqrt` (`PaperLib.PosNum.fastSqrt_eq_sqrt`) and `Nat.sqrt`
   (`PaperLib.PosNum.fastSqrt_to_nat`), and strict descent on odd-bit shifts above `2`
   (`PaperLib.PosNum.fastSqrt_bit1_lt`).

## Main definitions

* `PaperLib.PosNum.sqrt`: bisection integer square root on `PosNum` via `PaperLib.PosNum.monMax`.
* `PaperLib.PosNum.fastSqrt`: two-bit structural recursive integer square root on `PosNum`.

## Main results

* `PaperLib.PosNum.sqrt_def`, `PaperLib.PosNum.sqrt_one`: definitional expansion and base value of
  `PaperLib.PosNum.sqrt`.
* `PaperLib.PosNum.sqrt_mul_self_le`, `PaperLib.PosNum.lt_succ_sqrt_mul_self`,
  `PaperLib.PosNum.sqrt_to_nat_sq_le`, `PaperLib.PosNum.lt_succ_sqrt_to_nat_sq`,
  `PaperLib.PosNum.le_sqrt_iff_mul_self_le`, `PaperLib.PosNum.nat_le_sqrt_iff_mul_self_le`,
  `PaperLib.PosNum.lt_mul_self_of_sqrt_lt`, `PaperLib.PosNum.eq_sqrt_of_sq_bounds`,
  `PaperLib.PosNum.eq_sqrt_of_sq_lt_succ`, `PaperLib.PosNum.eq_sqrt_of_le_iff`,
  `PaperLib.PosNum.sqrt_to_nat`: specification, Galois adjunction, uniqueness, and `Nat.sqrt`
  bridge.
* `PaperLib.PosNum.fastSqrt_one`, `PaperLib.PosNum.fastSqrt_bit0_one`,
  `PaperLib.PosNum.fastSqrt_bit1_one`, `PaperLib.PosNum.fastSqrt_bit_bit`: base and two-bit
  recurrence equations for `PaperLib.PosNum.fastSqrt`.
* `PaperLib.PosNum.fastSqrt_mul_self_le`, `PaperLib.PosNum.lt_succ_fastSqrt_mul_self`,
  `PaperLib.PosNum.lt_mul_self_of_fastSqrt_lt`, `PaperLib.PosNum.fastSqrt_eq_sqrt`,
  `PaperLib.PosNum.fastSqrt_to_nat`, `PaperLib.PosNum.fastSqrt_bit1_lt`: correctness, agreement,
  and descent theorems.

## References

* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Section 1.7 (Integer Square Root), doi:10.1007/978-3-662-02945-9.

## Tags

binary square root, integer square root, PosNum, bisection, two-bit recursion
-/

public section

namespace PaperLib.PosNum

open _root_.PosNum

/-! ### Bisection square root -/

/-- Bisection integer square root on `PosNum`, searching `[1, 2 ^ (log p / 2 + 1))` via
`PaperLib.PosNum.monMax` for the largest `q` with `q * q ≤ p`. -/
@[expose] def sqrt (p : PosNum) : PosNum :=
  monMax (fun q ↦ decide (q * q ≤ p)) (log p / 2 + 1)

/-- Definitional expansion of `PaperLib.PosNum.sqrt`. -/
theorem sqrt_def (p : PosNum) :
    sqrt p = monMax (fun q ↦ decide (q * q ≤ p)) (log p / 2 + 1) :=
  rfl

/-- At `1`, `PaperLib.PosNum.sqrt` equals `1`. -/
@[simp]
theorem sqrt_one : sqrt (1 : PosNum) = 1 :=
  rfl

private lemma sqrtPred_one (p : PosNum) : decide ((1 : PosNum) * 1 ≤ p) = true := by
  rw [one_mul, decide_eq_true_iff, ← le_to_nat, cast_one]
  exact to_nat_pos p

private lemma sqrtPred_hi (p : PosNum) :
    decide (((1 : PosNum) <<< (log p / 2 + 1)) * ((1 : PosNum) <<< (log p / 2 + 1)) ≤ p) =
      false := by
  rw [decide_eq_false_iff_not, ← lt_iff_not_ge, ← lt_to_nat, mul_to_nat, shiftl_one_to_nat,
    ← Nat.pow_add]
  refine lt_of_lt_of_le (lt_two_pow_log_succ p) (Nat.pow_le_pow_right (Nat.succ_pos 1) ?_)
  omega

private lemma sqrtPred_mono (p : PosNum) :
    ∀ ⦃q₁ q₂ : PosNum⦄, q₁ < q₂ → decide (q₂ * q₂ ≤ p) = true → decide (q₁ * q₁ ≤ p) = true := by
  intro q₁ q₂ hlt hq₂
  rw [decide_eq_true_iff, ← le_to_nat, mul_to_nat] at hq₂ ⊢
  have hnat : (q₁ : ℕ) ≤ q₂ := (lt_to_nat.mpr hlt).le
  exact le_trans (Nat.mul_le_mul hnat hnat) hq₂

/-- The square of `sqrt p` does not exceed `p`. -/
theorem sqrt_mul_self_le (p : PosNum) : sqrt p * sqrt p ≤ p := by
  rw [sqrt_def]
  exact of_decide_eq_true (monMax_spec (sqrtPred_one p) (sqrtPred_hi p) (sqrtPred_mono p))

/-- Whenever `sqrt p < q`, `p` is strictly less than `q * q`. -/
theorem lt_mul_self_of_sqrt_lt {p q : PosNum} (h : sqrt p < q) : p < q * q := by
  rw [sqrt_def] at h
  have hfalse := lt_monMax_false (sqrtPred_one p) (sqrtPred_hi p) (sqrtPred_mono p) h
  rw [decide_eq_false_iff_not] at hfalse
  exact lt_of_not_ge hfalse

/-- `p` is strictly less than the square of `(sqrt p).succ`. -/
theorem lt_succ_sqrt_mul_self (p : PosNum) : p < (sqrt p).succ * (sqrt p).succ := by
  refine lt_mul_self_of_sqrt_lt ?_
  rw [← lt_to_nat, succ_to_nat]
  exact Nat.lt_succ_self _

/-- In `ℕ`, `(sqrt p : ℕ) * (sqrt p : ℕ) ≤ (p : ℕ)`. -/
theorem sqrt_to_nat_sq_le (p : PosNum) : (sqrt p : ℕ) * (sqrt p : ℕ) ≤ (p : ℕ) := by
  have h := sqrt_mul_self_le p
  rw [← le_to_nat, mul_to_nat] at h
  exact h

/-- In `ℕ`, `(p : ℕ) < ((sqrt p : ℕ) + 1) * ((sqrt p : ℕ) + 1)`. -/
theorem lt_succ_sqrt_to_nat_sq (p : PosNum) :
    (p : ℕ) < ((sqrt p : ℕ) + 1) * ((sqrt p : ℕ) + 1) := by
  have h := lt_succ_sqrt_mul_self p
  rw [← lt_to_nat, mul_to_nat, succ_to_nat] at h
  exact h

/-- Galois characterization on `PosNum`: `q ≤ sqrt p ↔ q * q ≤ p`. -/
theorem le_sqrt_iff_mul_self_le {p q : PosNum} : q ≤ sqrt p ↔ q * q ≤ p := by
  constructor
  · intro h
    rw [← le_to_nat, mul_to_nat]
    have hnat : (q : ℕ) ≤ sqrt p := le_to_nat.mpr h
    exact le_trans (Nat.mul_le_mul hnat hnat) (sqrt_to_nat_sq_le p)
  · intro h
    by_contra hnot
    exact absurd h (not_le_of_gt (lt_mul_self_of_sqrt_lt (lt_of_not_ge hnot)))

/-- Galois characterization on `ℕ`: `m ≤ (sqrt p : ℕ) ↔ m * m ≤ (p : ℕ)`. -/
theorem nat_le_sqrt_iff_mul_self_le {p : PosNum} {m : ℕ} :
    m ≤ (sqrt p : ℕ) ↔ m * m ≤ (p : ℕ) := by
  constructor
  · intro h
    exact le_trans (Nat.mul_le_mul h h) (sqrt_to_nat_sq_le p)
  · intro h
    by_contra hnot
    have hlt : (sqrt p : ℕ) + 1 ≤ m := Nat.lt_of_not_ge hnot
    have hsq := Nat.mul_le_mul hlt hlt
    exact absurd (lt_of_lt_of_le (lt_succ_sqrt_to_nat_sq p) (le_trans hsq h)) (lt_irrefl _)

/-- Uniqueness from square lower bound and strict upper bound on all larger `r : PosNum`. -/
theorem eq_sqrt_of_sq_bounds {p q : PosNum} (hlo : q * q ≤ p)
    (hhi : ∀ r : PosNum, q < r → p < r * r) : q = sqrt p := by
  refine le_antisymm (le_sqrt_iff_mul_self_le.mpr hlo) ?_
  by_contra hnot
  have hlt : q < sqrt p := lt_of_not_ge hnot
  exact absurd (sqrt_mul_self_le p) (not_le_of_gt (hhi (sqrt p) hlt))

/-- Uniqueness from the square enclosure `q * q ≤ p < q.succ * q.succ`. -/
theorem eq_sqrt_of_sq_lt_succ {p q : PosNum} (hlo : q * q ≤ p) (hhi : p < q.succ * q.succ) :
    q = sqrt p := by
  refine eq_sqrt_of_sq_bounds hlo fun r hr ↦ ?_
  have hsucc : (q.succ : ℕ) ≤ r := by
    rw [succ_to_nat]
    exact lt_to_nat.mpr hr
  have hsq : q.succ * q.succ ≤ r * r := by
    rw [← le_to_nat, mul_to_nat, mul_to_nat]
    exact Nat.mul_le_mul hsucc hsucc
  exact lt_of_lt_of_le hhi hsq

/-- Uniqueness from the Galois equivalence `∀ q, q ≤ s ↔ q * q ≤ p`. -/
theorem eq_sqrt_of_le_iff {p s : PosNum} (h : ∀ q : PosNum, q ≤ s ↔ q * q ≤ p) :
    s = sqrt p :=
  le_antisymm (le_sqrt_iff_mul_self_le.mpr ((h s).mp le_rfl))
    ((h (sqrt p)).mpr (sqrt_mul_self_le p))

/-- Under the canonical embedding `PosNum → ℕ`, `sqrt p` equals `Nat.sqrt (p : ℕ)`. -/
@[simp, norm_cast]
theorem sqrt_to_nat (p : PosNum) : (sqrt p : ℕ) = Nat.sqrt (p : ℕ) :=
  Nat.eq_sqrt.mpr ⟨sqrt_to_nat_sq_le p, lt_succ_sqrt_to_nat_sq p⟩

/-! ### Two-bit recursive binary square root -/

/-- Two-bit structural recursive integer square root on `PosNum`. At each double-constructor
step `n = bit a (bit b p)`, it compares the full input `n` against `(bit1 (fastSqrt p)) ^ 2`. -/
@[expose] def fastSqrt : PosNum → PosNum
  | 1 => 1
  | bit0 1 => 1
  | bit1 1 => 1
  | n@(bit0 (bit0 p)) =>
    let q := fastSqrt p
    if n < q.bit1 * q.bit1 then q.bit0 else q.bit1
  | n@(bit1 (bit0 p)) =>
    let q := fastSqrt p
    if n < q.bit1 * q.bit1 then q.bit0 else q.bit1
  | n@(bit0 (bit1 p)) =>
    let q := fastSqrt p
    if n < q.bit1 * q.bit1 then q.bit0 else q.bit1
  | n@(bit1 (bit1 p)) =>
    let q := fastSqrt p
    if n < q.bit1 * q.bit1 then q.bit0 else q.bit1

/-- Base definitional equation `fastSqrt 1 = 1`. -/
theorem fastSqrt_one : fastSqrt (1 : PosNum) = 1 :=
  rfl

/-- Base definitional equation `fastSqrt (bit0 1) = 1`. -/
theorem fastSqrt_bit0_one : fastSqrt (bit0 (1 : PosNum)) = 1 :=
  rfl

/-- Base definitional equation `fastSqrt (bit1 1) = 1`. -/
theorem fastSqrt_bit1_one : fastSqrt (bit1 (1 : PosNum)) = 1 :=
  rfl

/-- Structural two-bit recurrence equation for `PaperLib.PosNum.fastSqrt`. -/
theorem fastSqrt_bit_bit (a b : Bool) (p : PosNum) :
    fastSqrt (bit a (bit b p)) =
      if bit a (bit b p) < (fastSqrt p).bit1 * (fastSqrt p).bit1 then
        (fastSqrt p).bit0
      else
        (fastSqrt p).bit1 := by
  cases a <;> cases b <;> rfl

private lemma fastSqrt_bounds_step (a b : Bool) {p : PosNum}
    (ih : fastSqrt p * fastSqrt p ≤ p ∧ p < (fastSqrt p).succ * (fastSqrt p).succ) :
    fastSqrt (bit a (bit b p)) * fastSqrt (bit a (bit b p)) ≤ bit a (bit b p) ∧
      bit a (bit b p) <
        (fastSqrt (bit a (bit b p))).succ * (fastSqrt (bit a (bit b p))).succ := by
  have hlo : (fastSqrt p : ℕ) * fastSqrt p ≤ p := by
    have h := ih.1
    rw [← le_to_nat, mul_to_nat] at h
    exact h
  have hhi : (p : ℕ) < ((fastSqrt p : ℕ) + 1) * ((fastSqrt p : ℕ) + 1) := by
    have h := ih.2
    rw [← lt_to_nat, mul_to_nat, succ_to_nat] at h
    exact h
  have hn_bounds :
      4 * (p : ℕ) ≤ (bit a (bit b p) : ℕ) ∧ (bit a (bit b p) : ℕ) ≤ 4 * (p : ℕ) + 3 := by
    cases a <;> cases b <;>
      simp only [bit_to_nat, Nat.bit_false, Nat.bit_true] <;> omega
  rw [fastSqrt_bit_bit]
  split_ifs with hcmp
  · constructor
    · rw [← le_to_nat, mul_to_nat, cast_bit0, Nat.add_mul, Nat.mul_add]
      omega
    · exact hcmp
  · have hcmp_le : (fastSqrt p).bit1 * (fastSqrt p).bit1 ≤ bit a (bit b p) := le_of_not_gt hcmp
    constructor
    · exact hcmp_le
    · rw [← lt_to_nat, mul_to_nat, succ_to_nat, cast_bit1]
      have hsq :
          ((fastSqrt p : ℕ) + fastSqrt p + 1 + 1) * ((fastSqrt p : ℕ) + fastSqrt p + 1 + 1) =
            4 * (((fastSqrt p : ℕ) + 1) * ((fastSqrt p : ℕ) + 1)) := by
        rw [show (fastSqrt p : ℕ) + fastSqrt p + 1 + 1 =
            ((fastSqrt p : ℕ) + 1) + ((fastSqrt p : ℕ) + 1) by omega,
          Nat.add_mul, Nat.mul_add]
        omega
      rw [hsq]
      omega

private lemma fastSqrt_bounds :
    ∀ p : PosNum, fastSqrt p * fastSqrt p ≤ p ∧ p < (fastSqrt p).succ * (fastSqrt p).succ
  | 1 => by decide
  | bit0 1 => by decide
  | bit1 1 => by decide
  | bit0 (bit0 p) => fastSqrt_bounds_step false false (fastSqrt_bounds p)
  | bit1 (bit0 p) => fastSqrt_bounds_step true false (fastSqrt_bounds p)
  | bit0 (bit1 p) => fastSqrt_bounds_step false true (fastSqrt_bounds p)
  | bit1 (bit1 p) => fastSqrt_bounds_step true true (fastSqrt_bounds p)

/-- The square of `fastSqrt p` does not exceed `p`. -/
theorem fastSqrt_mul_self_le (p : PosNum) : fastSqrt p * fastSqrt p ≤ p :=
  (fastSqrt_bounds p).1

/-- `p` is strictly less than the square of `(fastSqrt p).succ`. -/
theorem lt_succ_fastSqrt_mul_self (p : PosNum) : p < (fastSqrt p).succ * (fastSqrt p).succ :=
  (fastSqrt_bounds p).2

/-- Whenever `fastSqrt p < q`, `p` is strictly less than `q * q`. -/
theorem lt_mul_self_of_fastSqrt_lt {p q : PosNum} (h : fastSqrt p < q) : p < q * q := by
  have hsucc : ((fastSqrt p).succ : ℕ) ≤ q := by
    rw [succ_to_nat]
    exact lt_to_nat.mpr h
  have hlt : (p : ℕ) < ((fastSqrt p).succ * (fastSqrt p).succ : ℕ) := by
    rw [← mul_to_nat]
    exact lt_to_nat.mpr (lt_succ_fastSqrt_mul_self p)
  rw [← lt_to_nat, mul_to_nat]
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul hsucc hsucc)

/-- The two-bit recursive `PaperLib.PosNum.fastSqrt` equals `PaperLib.PosNum.sqrt`. -/
@[simp]
theorem fastSqrt_eq_sqrt (p : PosNum) : fastSqrt p = sqrt p :=
  eq_sqrt_of_sq_lt_succ (fastSqrt_mul_self_le p) (lt_succ_fastSqrt_mul_self p)

/-- Under the canonical embedding `PosNum → ℕ`, `fastSqrt p` equals `Nat.sqrt (p : ℕ)`. -/
theorem fastSqrt_to_nat (p : PosNum) : (fastSqrt p : ℕ) = Nat.sqrt (p : ℕ) := by
  rw [fastSqrt_eq_sqrt, sqrt_to_nat]

/-- Strict descent on odd-bit shift `bit1 q` whenever `2 < q`. -/
theorem fastSqrt_bit1_lt {q : PosNum} (hq : (2 : PosNum) < q) : fastSqrt (bit1 q) < q := by
  by_contra hnot
  have hle : (q : ℕ) ≤ fastSqrt (bit1 q) := le_to_nat.mpr (le_of_not_gt hnot)
  have hsq : (fastSqrt (bit1 q) : ℕ) * fastSqrt (bit1 q) ≤ (bit1 q : ℕ) := by
    rw [← mul_to_nat, le_to_nat]
    exact fastSqrt_mul_self_le (bit1 q)
  have hq_gt : 3 ≤ (q : ℕ) := lt_to_nat.mpr hq
  have hq_sq : 3 * (q : ℕ) ≤ (q : ℕ) * q := Nat.mul_le_mul_right (q : ℕ) hq_gt
  have hle_sq : (q : ℕ) * q ≤ (fastSqrt (bit1 q) : ℕ) * fastSqrt (bit1 q) :=
    Nat.mul_le_mul hle hle
  rw [cast_bit1] at hsq
  omega

/-- Witness for full-input vs tail comparison: `8` and `9` share the tail `2`, yet
`fastSqrt (8 : PosNum) = 2` while `fastSqrt (9 : PosNum) = 3` and `9 = 3 * 3`. -/
private theorem fastSqrt_tail_guard_witness :
    fastSqrt (8 : PosNum) = 2 ∧ fastSqrt (9 : PosNum) = 3 ∧ (9 : PosNum) = 3 * 3 :=
  ⟨rfl, rfl, rfl⟩

/-- Sharpness witness for `PaperLib.PosNum.fastSqrt_bit1_lt` at `q ≤ 2`:
`fastSqrt (bit1 (2 : PosNum)) = 2` and `fastSqrt (bit1 (1 : PosNum)) = 1`. -/
private theorem fastSqrt_bit1_sharpness_witness :
    fastSqrt (bit1 (2 : PosNum)) = 2 ∧ fastSqrt (bit1 (1 : PosNum)) = 1 :=
  ⟨rfl, rfl⟩

end PaperLib.PosNum
