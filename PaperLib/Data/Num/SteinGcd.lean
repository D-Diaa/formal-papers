/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Num.Lemmas

import PaperLib.Data.Num.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Stein's Binary GCD and Positive-Integer Bézout Identity

This module constructs Josef Stein's division-free binary GCD algorithm directly on `PosNum`,
establishes its exact equivalence with `Nat.gcd`, derives its divisibility and characterization
laws, and proves a constructive four-way positive-integer Bézout identity inside `PosNum`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Stein's binary GCD**: well-founded recursion `PaperLib.PosNum.steinGcd` on
   `(p : ℕ) + (q : ℕ)` via trailing-bit inspection (`bit0` and `bit1`) and positive-difference
   descent (`q - p` or `p - q`), together with its equation API
   (`PaperLib.PosNum.steinGcd_one_left`, `PaperLib.PosNum.steinGcd_one_right`,
   `PaperLib.PosNum.steinGcd_def`, `PaperLib.PosNum.steinGcd_bit0_bit0`,
   `PaperLib.PosNum.steinGcd_bit0_bit1`, `PaperLib.PosNum.steinGcd_bit1_bit0`,
   `PaperLib.PosNum.steinGcd_bit1_bit1`).
2. **Correctness and divisibility**: natural-number agreement (`PaperLib.PosNum.steinGcd_to_nat`),
   idempotence (`PaperLib.PosNum.steinGcd_self`), common divisibility and universal divisor
   equivalence (`PaperLib.PosNum.steinGcd_dvd_left`, `PaperLib.PosNum.steinGcd_dvd_right`,
   `PaperLib.PosNum.dvd_steinGcd`, `PaperLib.PosNum.dvd_steinGcd_iff`), commutativity
   (`PaperLib.PosNum.steinGcd_comm`), divisibility criteria
   (`PaperLib.PosNum.steinGcd_eq_left_iff_dvd`, `PaperLib.PosNum.steinGcd_eq_right_iff_dvd`), and
   uniqueness from greatest common divisor axioms (`PaperLib.PosNum.eq_steinGcd_of_dvd`).
3. **Constructive four-way positive-integer Bézout identity**: computable witness builder
   `PaperLib.PosNum.steinGcdBezout` implementing parity-lifting Rules A and B directly inside
   `PosNum`, the four-way disjunction `PaperLib.PosNum.steinGcd_bezout`, and witness extensions
   from exact divisibility to both positive difference equations
   (`PaperLib.PosNum.steinGcd_bezout_diff_of_mul_left`,
   `PaperLib.PosNum.steinGcd_bezout_diff_of_mul_right`).

## Main definitions

* `PaperLib.PosNum.steinGcd`: Josef Stein's division-free binary GCD algorithm on `PosNum`.
* `PaperLib.PosNum.steinGcdBezout`: computable four-way positive-integer Bézout witness builder on
  `PosNum`.

## Main results

* `PaperLib.PosNum.steinGcd_one_left`, `PaperLib.PosNum.steinGcd_one_right`,
  `PaperLib.PosNum.steinGcd_def`, `PaperLib.PosNum.steinGcd_bit0_bit0`,
  `PaperLib.PosNum.steinGcd_bit0_bit1`, `PaperLib.PosNum.steinGcd_bit1_bit0`,
  `PaperLib.PosNum.steinGcd_bit1_bit1`: equation API for `PaperLib.PosNum.steinGcd`.
* `PaperLib.PosNum.steinGcd_to_nat`, `PaperLib.PosNum.steinGcd_self`,
  `PaperLib.PosNum.steinGcd_dvd_left`, `PaperLib.PosNum.steinGcd_dvd_right`,
  `PaperLib.PosNum.dvd_steinGcd`, `PaperLib.PosNum.dvd_steinGcd_iff`,
  `PaperLib.PosNum.steinGcd_comm`, `PaperLib.PosNum.steinGcd_eq_left_iff_dvd`,
  `PaperLib.PosNum.steinGcd_eq_right_iff_dvd`, `PaperLib.PosNum.eq_steinGcd_of_dvd`:
  natural-number agreement, divisibility, and uniqueness laws.
* `PaperLib.PosNum.steinGcd_bezout`, `PaperLib.PosNum.steinGcd_bezout_diff_of_mul_left`,
  `PaperLib.PosNum.steinGcd_bezout_diff_of_mul_right`: constructive four-way positive-integer
  Bézout identity and witness extensions.

## References

* J. Stein, *Computational problems associated with Racah algebra* (1967), Journal of Computational
  Physics 1(3), 397--405, doi:10.1016/0021-9991(67)90047-2.
* H. Cohen, *A Course in Computational Algebraic Number Theory* (1993), Graduate Texts in
  Mathematics 138, Section 1.3 (Algorithms 1.3.5 and 1.3.7), doi:10.1007/978-3-662-02945-9.

## Tags

binary gcd, Stein's algorithm, PosNum, Bézout's identity, constructive arithmetic
-/

public section

namespace PaperLib.PosNum

open _root_.PosNum

/-! ### Stein's binary GCD algorithm -/

private lemma measure_lt_bit0_bit0 (p q : PosNum) :
    (p : ℕ) + (q : ℕ) < (bit0 p : ℕ) + (bit0 q : ℕ) := by
  simp only [cast_bit0]
  have hp := to_nat_pos p
  have hq := to_nat_pos q
  omega

private lemma measure_lt_bit0_left (p q : PosNum) :
    (p : ℕ) + (q : ℕ) < (bit0 p : ℕ) + (q : ℕ) := by
  simp only [cast_bit0]
  have hp := to_nat_pos p
  omega

private lemma measure_lt_bit0_right (p q : PosNum) :
    (p : ℕ) + (q : ℕ) < (p : ℕ) + (bit0 q : ℕ) := by
  simp only [cast_bit0]
  have hq := to_nat_pos q
  omega

private lemma measure_lt_sub_right {p q : PosNum} (h : p < q) :
    (bit1 p : ℕ) + ((q - p : PosNum) : ℕ) < (bit1 p : ℕ) + (bit1 q : ℕ) := by
  rw [sub_to_nat_of_lt h]
  simp only [cast_bit1]
  have hq := to_nat_pos q
  omega

private lemma measure_lt_sub_left {p q : PosNum} (h : q < p) :
    ((p - q : PosNum) : ℕ) + (bit1 q : ℕ) < (bit1 p : ℕ) + (bit1 q : ℕ) := by
  rw [sub_to_nat_of_lt h]
  simp only [cast_bit1]
  have hp := to_nat_pos p
  omega

private lemma lt_of_ne_of_not_lt {p q : PosNum} (hne : p ≠ q) (hnlt : ¬ p < q) : q < p :=
  lt_of_le_of_ne (not_lt.mp hnlt) hne.symm

/-- Josef Stein's division-free binary GCD algorithm on `PosNum`, defined by well-founded
recursion on `(p : ℕ) + (q : ℕ)`. -/
@[expose] def steinGcd : PosNum → PosNum → PosNum
  | 1, _ => 1
  | _, 1 => 1
  | bit0 p, bit0 q => bit0 (steinGcd p q)
  | bit0 p, bit1 q => steinGcd p (bit1 q)
  | bit1 p, bit0 q => steinGcd (bit1 p) q
  | bit1 p, bit1 q =>
    if p = q then bit1 p
    else if p < q then steinGcd (bit1 p) (q - p)
    else steinGcd (p - q) (bit1 q)
termination_by p q => (p : ℕ) + (q : ℕ)
decreasing_by
  · exact measure_lt_bit0_bit0 p q
  · exact measure_lt_bit0_left p (bit1 q)
  · exact measure_lt_bit0_right (bit1 p) q
  · exact measure_lt_sub_right ‹p < q›
  · exact measure_lt_sub_left (lt_of_ne_of_not_lt ‹¬ p = q› ‹¬ p < q›)

/-- Base reduction of `PaperLib.PosNum.steinGcd` when the left argument is `1`. -/
@[simp]
theorem steinGcd_one_left (q : PosNum) : steinGcd 1 q = 1 := by
  cases q <;> rw [steinGcd.eq_def]

/-- Base reduction of `PaperLib.PosNum.steinGcd` when the right argument is `1`. -/
@[simp]
theorem steinGcd_one_right (p : PosNum) : steinGcd p 1 = 1 := by
  cases p <;> rw [steinGcd.eq_def]

/-- Definitional pattern-matching expansion of `PaperLib.PosNum.steinGcd`. -/
theorem steinGcd_def (p q : PosNum) :
    steinGcd p q =
      match p, q with
      | 1, _ => 1
      | _, 1 => 1
      | bit0 p', bit0 q' => bit0 (steinGcd p' q')
      | bit0 p', bit1 q' => steinGcd p' (bit1 q')
      | bit1 p', bit0 q' => steinGcd (bit1 p') q'
      | bit1 p', bit1 q' =>
        if p' = q' then bit1 p'
        else if p' < q' then steinGcd (bit1 p') (q' - p')
        else steinGcd (p' - q') (bit1 q') := by
  cases p <;> cases q <;> rw [steinGcd.eq_def]

/-- Reduction of `PaperLib.PosNum.steinGcd` on two even (`bit0`) arguments. -/
theorem steinGcd_bit0_bit0 (p q : PosNum) :
    steinGcd (bit0 p) (bit0 q) = bit0 (steinGcd p q) := by
  rw [steinGcd_def]

/-- Reduction of `PaperLib.PosNum.steinGcd` on an even (`bit0`) and an odd (`bit1`) argument. -/
theorem steinGcd_bit0_bit1 (p q : PosNum) :
    steinGcd (bit0 p) (bit1 q) = steinGcd p (bit1 q) := by
  rw [steinGcd_def]

/-- Reduction of `PaperLib.PosNum.steinGcd` on an odd (`bit1`) and an even (`bit0`) argument. -/
theorem steinGcd_bit1_bit0 (p q : PosNum) :
    steinGcd (bit1 p) (bit0 q) = steinGcd (bit1 p) q := by
  rw [steinGcd_def]

/-- Reduction of `PaperLib.PosNum.steinGcd` on two odd (`bit1`) arguments. -/
theorem steinGcd_bit1_bit1 (p q : PosNum) :
    steinGcd (bit1 p) (bit1 q) =
      if p = q then bit1 p
      else if p < q then steinGcd (bit1 p) (q - p)
      else steinGcd (p - q) (bit1 q) := by
  rw [steinGcd_def]

/-! ### Correctness and divisibility -/

private lemma coprime_two_two_mul_add_one (n : ℕ) : Nat.Coprime 2 (2 * n + 1) := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_mul_left_add_left]
  decide

private lemma gcd_two_mul_two_mul_add_one (a b : ℕ) :
    Nat.gcd (2 * a) (2 * b + 1) = Nat.gcd a (2 * b + 1) :=
  (coprime_two_two_mul_add_one b).gcd_mul_left_cancel a

private lemma gcd_two_mul_add_one_two_mul (a b : ℕ) :
    Nat.gcd (2 * a + 1) (2 * b) = Nat.gcd (2 * a + 1) b :=
  (coprime_two_two_mul_add_one a).gcd_mul_left_cancel_right b

private lemma gcd_two_mul_add_one_of_lt {a b : ℕ} (h : a < b) :
    Nat.gcd (2 * a + 1) (2 * b + 1) = Nat.gcd (2 * a + 1) (b - a) := by
  have hsplit : 2 * b + 1 = (2 * a + 1) + 2 * (b - a) := by omega
  rw [hsplit, Nat.gcd_self_add_right, gcd_two_mul_add_one_two_mul]

private lemma steinGcd_to_nat_aux :
    ∀ (m : ℕ) (p q : PosNum), (p : ℕ) + (q : ℕ) ≤ m →
      (steinGcd p q : ℕ) = Nat.gcd (p : ℕ) (q : ℕ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p q hm
    cases p with
    | one =>
      rw [show _root_.PosNum.one = 1 from rfl, steinGcd_one_left, cast_one, Nat.gcd_one_left]
    | bit0 p' =>
      cases q with
      | one =>
        rw [show _root_.PosNum.one = 1 from rfl, steinGcd_one_right, cast_one, Nat.gcd_one_right]
      | bit0 q' =>
        rw [steinGcd_bit0_bit0]
        have hlt : (p' : ℕ) + (q' : ℕ) < m := lt_of_lt_of_le (measure_lt_bit0_bit0 p' q') hm
        have hrec := ih _ hlt p' q' le_rfl
        simp only [cast_bit0, ← two_mul, hrec, Nat.gcd_mul_left]
      | bit1 q' =>
        rw [steinGcd_bit0_bit1]
        have hlt : (p' : ℕ) + (bit1 q' : ℕ) < m :=
          lt_of_lt_of_le (measure_lt_bit0_left p' (bit1 q')) hm
        have hrec := ih _ hlt p' (bit1 q') le_rfl
        rw [hrec, cast_bit0, cast_bit1, ← two_mul, ← two_mul, gcd_two_mul_two_mul_add_one]
    | bit1 p' =>
      cases q with
      | one =>
        rw [show _root_.PosNum.one = 1 from rfl, steinGcd_one_right, cast_one, Nat.gcd_one_right]
      | bit0 q' =>
        rw [steinGcd_bit1_bit0]
        have hlt : (bit1 p' : ℕ) + (q' : ℕ) < m :=
          lt_of_lt_of_le (measure_lt_bit0_right (bit1 p') q') hm
        have hrec := ih _ hlt (bit1 p') q' le_rfl
        rw [hrec, cast_bit1, cast_bit0, ← two_mul, ← two_mul, gcd_two_mul_add_one_two_mul]
      | bit1 q' =>
        rw [steinGcd_bit1_bit1]
        by_cases heq : p' = q'
        · subst heq; simp [Nat.gcd_self]
        · by_cases hlt' : p' < q'
          · simp only [heq, hlt', ↓reduceIte]
            have hlt : (bit1 p' : ℕ) + ((q' - p' : PosNum) : ℕ) < m :=
              lt_of_lt_of_le (measure_lt_sub_right hlt') hm
            have hrec := ih _ hlt (bit1 p') (q' - p') le_rfl
            rw [hrec, cast_bit1, cast_bit1, ← two_mul, ← two_mul, sub_to_nat_of_lt hlt',
              gcd_two_mul_add_one_of_lt (lt_to_nat.mpr hlt')]
          · have hgt : q' < p' := lt_of_ne_of_not_lt heq hlt'
            simp only [heq, hlt', ↓reduceIte]
            have hlt : ((p' - q' : PosNum) : ℕ) + (bit1 q' : ℕ) < m :=
              lt_of_lt_of_le (measure_lt_sub_left hgt) hm
            have hrec := ih _ hlt (p' - q') (bit1 q') le_rfl
            rw [hrec, cast_bit1, cast_bit1, ← two_mul, ← two_mul, sub_to_nat_of_lt hgt,
              Nat.gcd_comm (2 * (p' : ℕ) + 1), gcd_two_mul_add_one_of_lt (lt_to_nat.mpr hgt),
              Nat.gcd_comm]

/-- Under the canonical coercion `PosNum → ℕ`, `PaperLib.PosNum.steinGcd p q` equals
`Nat.gcd p q`. -/
@[simp, norm_cast]
theorem steinGcd_to_nat (p q : PosNum) : (steinGcd p q : ℕ) = Nat.gcd (p : ℕ) (q : ℕ) :=
  steinGcd_to_nat_aux ((p : ℕ) + (q : ℕ)) p q le_rfl

/-- `PaperLib.PosNum.steinGcd` is idempotent: `steinGcd p p = p`. -/
@[simp]
theorem steinGcd_self (p : PosNum) : steinGcd p p = p :=
  to_nat_inj.mp (by rw [steinGcd_to_nat, Nat.gcd_self])

/-- `steinGcd p q` divides its left argument `p`. -/
theorem steinGcd_dvd_left (p q : PosNum) : steinGcd p q ∣ p := by
  rw [← dvd_to_nat, steinGcd_to_nat]
  exact Nat.gcd_dvd_left _ _

/-- `steinGcd p q` divides its right argument `q`. -/
theorem steinGcd_dvd_right (p q : PosNum) : steinGcd p q ∣ q := by
  rw [← dvd_to_nat, steinGcd_to_nat]
  exact Nat.gcd_dvd_right _ _

/-- Any common divisor `d` of `p` and `q` in `PosNum` divides `steinGcd p q`. -/
theorem dvd_steinGcd {d p q : PosNum} (hp : d ∣ p) (hq : d ∣ q) : d ∣ steinGcd p q := by
  rw [← dvd_to_nat, steinGcd_to_nat]
  exact Nat.dvd_gcd (dvd_to_nat.mpr hp) (dvd_to_nat.mpr hq)

/-- Universal divisor equivalence: `d ∣ steinGcd p q ↔ d ∣ p ∧ d ∣ q`. -/
@[simp]
theorem dvd_steinGcd_iff {d p q : PosNum} : d ∣ steinGcd p q ↔ d ∣ p ∧ d ∣ q := by
  rw [← dvd_to_nat, ← dvd_to_nat, ← dvd_to_nat, steinGcd_to_nat]
  exact Nat.dvd_gcd_iff

/-- `PaperLib.PosNum.steinGcd` is commutative. -/
theorem steinGcd_comm (p q : PosNum) : steinGcd p q = steinGcd q p :=
  to_nat_inj.mp (by rw [steinGcd_to_nat, steinGcd_to_nat, Nat.gcd_comm])

/-- `steinGcd p q = p` if and only if `p ∣ q`. -/
theorem steinGcd_eq_left_iff_dvd {p q : PosNum} : steinGcd p q = p ↔ p ∣ q := by
  rw [← to_nat_inj, steinGcd_to_nat, Nat.gcd_eq_left_iff_dvd, dvd_to_nat]

/-- `steinGcd p q = q` if and only if `q ∣ p`. -/
theorem steinGcd_eq_right_iff_dvd {p q : PosNum} : steinGcd p q = q ↔ q ∣ p := by
  rw [← to_nat_inj, steinGcd_to_nat, Nat.gcd_eq_right_iff_dvd, dvd_to_nat]

/-- Uniqueness characterization of `PaperLib.PosNum.steinGcd`: any common divisor `f` of `p` and
`q` divisible by all common divisors equals `steinGcd p q`. -/
theorem eq_steinGcd_of_dvd {p q f : PosNum} (hf0 : f ∣ p) (hf1 : f ∣ q)
    (hmax : ∀ d : PosNum, d ∣ p → d ∣ q → d ∣ f) : f = steinGcd p q := by
  rw [← to_nat_inj, steinGcd_to_nat]
  refine Nat.gcd_greatest (dvd_to_nat.mpr hf0) (dvd_to_nat.mpr hf1) fun e hep heq ↦ ?_
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · exact absurd (zero_dvd_iff.mp hep) (Nat.ne_of_gt (to_nat_pos p))
  · have hdvdf := hmax (_root_.PosNum.ofNat e) (dvd_to_nat.mp (by rwa [ofNat_to_nat hepos]))
      (dvd_to_nat.mp (by rwa [ofNat_to_nat hepos]))
    rw [← dvd_to_nat, ofNat_to_nat hepos] at hdvdf
    exact hdvdf

/-! ### Constructive four-way positive Bézout identity -/

private lemma steinGcd_eq_left_of_mul {p q r : PosNum} (h : r * p = q) : steinGcd p q = p := by
  refine steinGcd_eq_left_iff_dvd.mpr (dvd_to_nat.mp ⟨(r : ℕ), ?_⟩)
  rw [← h, mul_to_nat, mul_comm]

private lemma steinGcd_eq_right_of_mul {p q r : PosNum} (h : r * q = p) : steinGcd p q = q := by
  rw [steinGcd_comm]
  exact steinGcd_eq_left_of_mul h

private lemma not_bit0_mul_eq_bit1 (m a b : PosNum) : bit0 m * a ≠ bit1 b := by
  intro h
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  simp only [mul_to_nat, cast_bit0, cast_bit1, ← two_mul, mul_assoc] at hnat
  omega

private lemma steinGcd_bit1_bit1_of_lt {a b : PosNum} (h : a < b) :
    steinGcd (bit1 a) (bit1 b) = steinGcd (bit1 a) (b - a) := by
  rw [steinGcd_bit1_bit1]
  simp only [ne_of_lt h, h, ↓reduceIte]

private lemma bit1_eq_bit1_add_bit0_sub {a b : PosNum} (h : a < b) :
    bit1 b = bit1 a + bit0 (b - a) := by
  rw [← to_nat_inj, add_to_nat, cast_bit0, cast_bit1, cast_bit1, sub_to_nat_of_lt h]
  have hnat : (a : ℕ) < (b : ℕ) := lt_to_nat.mpr h
  omega

private lemma mul_bit0_of_mul {q a b : PosNum} (h : q * a = b) : q * bit0 a = bit0 b := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [← to_nat_inj]
  simp only [mul_to_nat, cast_bit0] at hnat ⊢
  grind

private lemma add_mul_bit0_of_add_mul {a b u v : PosNum}
    (h : steinGcd a b + u * a = v * b) :
    steinGcd (bit0 a) (bit0 b) + u * bit0 a = v * bit0 b := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [steinGcd_bit0_bit0, ← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat ⊢
  grind

private lemma odd_add_bit1_one (b : PosNum) : 1 + bit1 b = bit0 (succ b) := by
  rw [← to_nat_inj, add_to_nat, cast_one, cast_bit1, cast_bit0, succ_to_nat]
  omega

private lemma odd_add_bit1 (k b : PosNum) : bit1 k + bit1 b = bit0 (succ (k + b)) := by
  rw [← to_nat_inj, add_to_nat, cast_bit1, cast_bit1, cast_bit0, succ_to_nat, add_to_nat]
  omega

private lemma ruleA_bit0 {d a b m v : PosNum} (h : d + bit0 m * a = v * bit1 b) :
    d + m * bit0 a = v * bit1 b := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat ⊢
  grind

private lemma ruleA_odd {d a b u v m : PosNum} (hm : u + bit1 b = bit0 m)
    (h : d + u * a = v * bit1 b) : d + m * bit0 a = (v + a) * bit1 b := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  have hmnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hm
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat hmnat ⊢
  grind

private lemma ruleARight_bit0 {d a b m v : PosNum} (h : d + v * bit1 b = bit0 m * a) :
    d + v * bit1 b = m * bit0 a := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat ⊢
  grind

private lemma ruleARight_odd {d a b u v m : PosNum} (hm : u + bit1 b = bit0 m)
    (h : d + v * bit1 b = u * a) : d + (v + a) * bit1 b = m * bit0 a := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  have hmnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hm
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat hmnat ⊢
  grind

private lemma ruleB_bit0 {d a c u m : PosNum} (h : d + u * bit1 a = bit0 m * c) :
    d + (u + m) * bit1 a = m * (bit1 a + bit0 c) := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat ⊢
  grind

private lemma ruleB_odd {d a c u v m : PosNum} (hm : v + bit1 a = bit0 m)
    (h : d + u * bit1 a = v * c) : d + (u + c + m) * bit1 a = m * (bit1 a + bit0 c) := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  have hmnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hm
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat hmnat ⊢
  grind

private lemma ruleBRight_bit0 {d a c u m : PosNum} (h : d + bit0 m * c = u * bit1 a) :
    d + m * (bit1 a + bit0 c) = (u + m) * bit1 a := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat ⊢
  grind

private lemma ruleBRight_odd {d a c u v m : PosNum} (hm : v + bit1 a = bit0 m)
    (h : d + v * c = u * bit1 a) : d + m * (bit1 a + bit0 c) = (u + c + m) * bit1 a := by
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  have hmnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hm
  rw [← to_nat_inj]
  simp only [add_to_nat, mul_to_nat, cast_bit0] at hnat hmnat ⊢
  grind

/-- Computable four-way positive-integer Bézout witness builder on `PosNum`, directly
implementing Stein's recursion and parity-lifting Rules A and B without leaving `PosNum`. -/
@[expose] def steinGcdBezout (p₀ p₁ : PosNum) :
    { q : PosNum // q * p₀ = p₁ } ⊕
    { q : PosNum // q * p₁ = p₀ } ⊕
    { x : PosNum × PosNum // steinGcd p₀ p₁ + x.1 * p₀ = x.2 * p₁ } ⊕
    { x : PosNum × PosNum // steinGcd p₀ p₁ + x.2 * p₁ = x.1 * p₀ } :=
  match p₀, p₁ with
  | 1, q₁ => Sum.inl ⟨q₁, mul_one q₁⟩
  | q₀, 1 => Sum.inr (Sum.inl ⟨q₀, mul_one q₀⟩)
  | bit0 a, bit0 b =>
      match steinGcdBezout a b with
      | Sum.inl ⟨q, hq⟩ => Sum.inl ⟨q, by exact mul_bit0_of_mul hq⟩
      | Sum.inr (Sum.inl ⟨q, hq⟩) => Sum.inr (Sum.inl ⟨q, by exact mul_bit0_of_mul hq⟩)
      | Sum.inr (Sum.inr (Sum.inl ⟨(q₀, q₁), h⟩)) =>
          Sum.inr (Sum.inr (Sum.inl ⟨(q₀, q₁), by exact add_mul_bit0_of_add_mul h⟩))
      | Sum.inr (Sum.inr (Sum.inr ⟨(q₀, q₁), h⟩)) =>
          Sum.inr (Sum.inr (Sum.inr ⟨(q₀, q₁), by
            rw [steinGcd_comm (bit0 a), add_mul_bit0_of_add_mul (steinGcd_comm a b ▸ h)]⟩))
  | bit0 a, bit1 b => stepEvenOdd a b (steinGcdBezout a (bit1 b))
  | bit1 a, bit0 b => swapBezout (stepEvenOdd b a (steinGcdBezout b (bit1 a)))
  | bit1 a, bit1 b =>
      if heq : a = b then Sum.inl ⟨1, by rw [one_mul, heq]⟩
      else if hlt : a < b then stepOddLt hlt (steinGcdBezout (bit1 a) (b - a))
      else
        have hgt : b < a := by exact lt_of_ne_of_not_lt heq hlt
        swapBezout (stepOddLt hgt (steinGcdBezout (bit1 b) (a - b)))
termination_by (p₀ : ℕ) + (p₁ : ℕ)
decreasing_by
  · exact measure_lt_bit0_bit0 a b
  · exact measure_lt_bit0_left a (bit1 b)
  · rw [add_comm (b : ℕ)]; exact measure_lt_bit0_right (bit1 a) b
  · exact measure_lt_sub_right hlt
  · rw [add_comm (bit1 b : ℕ)]
    exact measure_lt_sub_left hgt
where
  /-- Swaps the two arguments of a positive-integer Bézout witness. -/
  swapBezout {p₀ p₁ : PosNum}
      (res : { q : PosNum // q * p₀ = p₁ } ⊕
        { q : PosNum // q * p₁ = p₀ } ⊕
        { x : PosNum × PosNum // steinGcd p₀ p₁ + x.1 * p₀ = x.2 * p₁ } ⊕
        { x : PosNum × PosNum // steinGcd p₀ p₁ + x.2 * p₁ = x.1 * p₀ }) :
      { q : PosNum // q * p₁ = p₀ } ⊕
      { q : PosNum // q * p₀ = p₁ } ⊕
      { x : PosNum × PosNum // steinGcd p₁ p₀ + x.1 * p₁ = x.2 * p₀ } ⊕
      { x : PosNum × PosNum // steinGcd p₁ p₀ + x.2 * p₀ = x.1 * p₁ } :=
    match res with
    | Sum.inl ⟨q, h⟩ => Sum.inr (Sum.inl ⟨q, h⟩)
    | Sum.inr (Sum.inl ⟨q, h⟩) => Sum.inl ⟨q, h⟩
    | Sum.inr (Sum.inr (Sum.inl ⟨(q₀, q₁), h⟩)) =>
        Sum.inr (Sum.inr (Sum.inr ⟨(q₁, q₀), steinGcd_comm p₁ p₀ ▸ h⟩))
    | Sum.inr (Sum.inr (Sum.inr ⟨(q₀, q₁), h⟩)) =>
        Sum.inr (Sum.inr (Sum.inl ⟨(q₁, q₀), steinGcd_comm p₁ p₀ ▸ h⟩))
  /-- Lifts a positive-integer Bézout witness from `(a, bit1 b)` to `(bit0 a, bit1 b)` via
  Rule A. -/
  stepEvenOdd (a b : PosNum)
      (res : { q : PosNum // q * a = bit1 b } ⊕
        { q : PosNum // q * bit1 b = a } ⊕
        { x : PosNum × PosNum // steinGcd a (bit1 b) + x.1 * a = x.2 * bit1 b } ⊕
        { x : PosNum × PosNum // steinGcd a (bit1 b) + x.2 * bit1 b = x.1 * a }) :
      { q : PosNum // q * bit0 a = bit1 b } ⊕
      { q : PosNum // q * bit1 b = bit0 a } ⊕
      { x : PosNum × PosNum // steinGcd (bit0 a) (bit1 b) + x.1 * bit0 a = x.2 * bit1 b } ⊕
      { x : PosNum × PosNum // steinGcd (bit0 a) (bit1 b) + x.2 * bit1 b = x.1 * bit0 a } :=
    match res with
    | Sum.inl ⟨q, hq⟩ =>
        match q, hq with
        | 1, h1 => Sum.inr (Sum.inr (Sum.inl ⟨(1, bit1 1), by
            have hd : steinGcd (bit0 a) (bit1 b) = a := by
              rw [steinGcd_bit0_bit1]; exact steinGcd_eq_left_of_mul h1
            have ha : a = bit1 b := (one_mul a).symm.trans h1
            rw [hd, ha, ← to_nat_inj]
            simp only [add_to_nat, mul_to_nat, cast_bit0, cast_bit1, cast_one]; grind⟩))
        | bit0 m, hm => False.elim (by exact not_bit0_mul_eq_bit1 m a b hm)
        | bit1 m, hm => Sum.inr (Sum.inr (Sum.inl ⟨(m, 1), by
            have hd : steinGcd (bit0 a) (bit1 b) = a := by
              rw [steinGcd_bit0_bit1]; exact steinGcd_eq_left_of_mul hm
            have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hm
            rw [hd, ← to_nat_inj]
            simp only [add_to_nat, mul_to_nat, cast_bit0, cast_bit1, cast_one] at hnat ⊢; grind⟩))
    | Sum.inr (Sum.inl ⟨q, hq⟩) => Sum.inr (Sum.inl ⟨bit0 q, by
        have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hq
        rw [← to_nat_inj]; simp only [mul_to_nat, cast_bit0] at hnat ⊢; grind⟩)
    | Sum.inr (Sum.inr (Sum.inl ⟨(u, v), huv⟩)) =>
        Sum.inr (Sum.inr (Sum.inl (match u, huv with
        | bit0 m, hm => ⟨(m, v), by exact ruleA_bit0 (steinGcd_bit0_bit1 a b ▸ hm)⟩
        | 1, h1 =>
            ⟨(succ b, v + a), by exact ruleA_odd (odd_add_bit1_one b) (steinGcd_bit0_bit1 a b ▸ h1)⟩
        | bit1 k, hk =>
            ⟨(succ (k + b), v + a),
              by exact ruleA_odd (odd_add_bit1 k b) (steinGcd_bit0_bit1 a b ▸ hk)⟩)))
    | Sum.inr (Sum.inr (Sum.inr ⟨(u, v), huv⟩)) =>
        Sum.inr (Sum.inr (Sum.inr (match u, huv with
        | bit0 m, hm => ⟨(m, v), by exact ruleARight_bit0 (steinGcd_bit0_bit1 a b ▸ hm)⟩
        | 1, h1 =>
            ⟨(succ b, v + a),
              by exact ruleARight_odd (odd_add_bit1_one b) (steinGcd_bit0_bit1 a b ▸ h1)⟩
        | bit1 k, hk =>
            ⟨(succ (k + b), v + a),
              by exact ruleARight_odd (odd_add_bit1 k b) (steinGcd_bit0_bit1 a b ▸ hk)⟩)))
  /-- Lifts a positive-integer Bézout witness from `(bit1 a, b - a)` to `(bit1 a, bit1 b)` via
  Rule B under `a < b`. -/
  stepOddLt {a b : PosNum} (h : a < b)
      (res : { q : PosNum // q * bit1 a = b - a } ⊕
        { q : PosNum // q * (b - a) = bit1 a } ⊕
        { x : PosNum × PosNum // steinGcd (bit1 a) (b - a) + x.1 * bit1 a = x.2 * (b - a) } ⊕
        { x : PosNum × PosNum // steinGcd (bit1 a) (b - a) + x.2 * (b - a) = x.1 * bit1 a }) :
      { q : PosNum // q * bit1 a = bit1 b } ⊕
      { q : PosNum // q * bit1 b = bit1 a } ⊕
      { x : PosNum × PosNum // steinGcd (bit1 a) (bit1 b) + x.1 * bit1 a = x.2 * bit1 b } ⊕
      { x : PosNum × PosNum // steinGcd (bit1 a) (bit1 b) + x.2 * bit1 b = x.1 * bit1 a } :=
    match res with
    | Sum.inl ⟨q, hq⟩ => Sum.inl ⟨bit1 q, by
        have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hq
        rw [← to_nat_inj, bit1_eq_bit1_add_bit0_sub h]
        simp only [add_to_nat, mul_to_nat, cast_bit0, cast_bit1] at hnat ⊢; grind⟩
    | Sum.inr (Sum.inl ⟨q, hq⟩) =>
        match q, hq with
        | 1, h1 => Sum.inl ⟨bit1 1, by
            have hc : b - a = bit1 a := (one_mul _).symm.trans h1
            rw [bit1_eq_bit1_add_bit0_sub h, hc, ← to_nat_inj]
            simp only [add_to_nat, mul_to_nat, cast_bit0, cast_bit1, cast_one]; grind⟩
        | bit0 m, hm => False.elim (by exact not_bit0_mul_eq_bit1 m (b - a) a hm)
        | bit1 m, hm => Sum.inr (Sum.inr (Sum.inl ⟨(succ (succ m), succ m), by
            have hd : steinGcd (bit1 a) (bit1 b) = b - a := by
              rw [steinGcd_bit1_bit1_of_lt h]; exact steinGcd_eq_right_of_mul hm
            have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) hm
            rw [hd, bit1_eq_bit1_add_bit0_sub h, ← to_nat_inj]
            simp only [add_to_nat, mul_to_nat, cast_bit0, cast_bit1, succ_to_nat] at hnat ⊢
            grind⟩))
    | Sum.inr (Sum.inr (Sum.inl ⟨(u, v), huv⟩)) =>
        Sum.inr (Sum.inr (Sum.inl (match v, huv with
        | bit0 m, hm => ⟨(u + m, m), by
            rw [steinGcd_bit1_bit1_of_lt h, bit1_eq_bit1_add_bit0_sub h]
            exact ruleB_bit0 hm⟩
        | 1, h1 => ⟨(u + (b - a) + succ a, succ a), by
            rw [steinGcd_bit1_bit1_of_lt h, bit1_eq_bit1_add_bit0_sub h]
            exact ruleB_odd (odd_add_bit1_one a) h1⟩
        | bit1 k, hk => ⟨(u + (b - a) + succ (k + a), succ (k + a)), by
            rw [steinGcd_bit1_bit1_of_lt h, bit1_eq_bit1_add_bit0_sub h]
            exact ruleB_odd (odd_add_bit1 k a) hk⟩)))
    | Sum.inr (Sum.inr (Sum.inr ⟨(u, v), huv⟩)) =>
        Sum.inr (Sum.inr (Sum.inr (match v, huv with
        | bit0 m, hm => ⟨(u + m, m), by
            rw [steinGcd_bit1_bit1_of_lt h, bit1_eq_bit1_add_bit0_sub h]
            exact ruleBRight_bit0 hm⟩
        | 1, h1 => ⟨(u + (b - a) + succ a, succ a), by
            rw [steinGcd_bit1_bit1_of_lt h, bit1_eq_bit1_add_bit0_sub h]
            exact ruleBRight_odd (odd_add_bit1_one a) h1⟩
        | bit1 k, hk => ⟨(u + (b - a) + succ (k + a), succ (k + a)), by
            rw [steinGcd_bit1_bit1_of_lt h, bit1_eq_bit1_add_bit0_sub h]
            exact ruleBRight_odd (odd_add_bit1 k a) hk⟩)))

/-- Constructive four-way positive-integer Bézout identity on `PosNum`: for any `p₀ p₁ : PosNum`,
either `p₀` divides `p₁`, `p₁` divides `p₀`, `steinGcd p₀ p₁ + q₀ * p₀ = q₁ * p₁`, or
`steinGcd p₀ p₁ + q₁ * p₁ = q₀ * p₀`, witnessed directly by `PaperLib.PosNum.steinGcdBezout`. -/
theorem steinGcd_bezout (p₀ p₁ : PosNum) :
    (∃ q : PosNum, q * p₀ = p₁) ∨
    (∃ q : PosNum, q * p₁ = p₀) ∨
    (∃ q₀ q₁ : PosNum, steinGcd p₀ p₁ + q₀ * p₀ = q₁ * p₁) ∨
    (∃ q₀ q₁ : PosNum, steinGcd p₀ p₁ + q₁ * p₁ = q₀ * p₀) :=
  match steinGcdBezout p₀ p₁ with
  | Sum.inl ⟨q, h⟩ => Or.inl ⟨q, h⟩
  | Sum.inr (Sum.inl ⟨q, h⟩) => Or.inr (Or.inl ⟨q, h⟩)
  | Sum.inr (Sum.inr (Sum.inl ⟨(q₀, q₁), h⟩)) => Or.inr (Or.inr (Or.inl ⟨q₀, q₁, h⟩))
  | Sum.inr (Sum.inr (Sum.inr ⟨(q₀, q₁), h⟩)) => Or.inr (Or.inr (Or.inr ⟨q₀, q₁, h⟩))

/-- Witness extension from left divisibility `q * p₀ = p₁` to both positive-difference Bézout
equations for `(p₀, p₁)`. -/
theorem steinGcd_bezout_diff_of_mul_left {p₀ p₁ q : PosNum} (h : q * p₀ = p₁) :
    (∃ q₀ q₁ : PosNum, steinGcd p₀ p₁ + q₀ * p₀ = q₁ * p₁) ∧
    (∃ q₀ q₁ : PosNum, steinGcd p₀ p₁ + q₁ * p₁ = q₀ * p₀) := by
  have hd : steinGcd p₀ p₁ = p₀ := steinGcd_eq_left_of_mul h
  have hlt : 1 < bit0 q := by
    rw [← lt_to_nat, cast_one, cast_bit0]
    have hq := to_nat_pos q
    omega
  refine ⟨⟨bit0 q - 1, bit0 1, ?_⟩, ⟨succ q, 1, ?_⟩⟩
  · have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
    have hsub : ((bit0 q - 1 : PosNum) : ℕ) + 1 = 2 * (q : ℕ) := by
      rw [sub_to_nat_of_lt hlt, cast_bit0, cast_one]
      have hq := to_nat_pos q
      omega
    rw [hd, ← to_nat_inj]
    simp only [add_to_nat, mul_to_nat, cast_bit0, cast_one] at hnat ⊢
    grind
  · have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
    rw [hd, ← to_nat_inj]
    simp only [add_to_nat, mul_to_nat, succ_to_nat, cast_one] at hnat ⊢
    grind

/-- Witness extension from right divisibility `q * p₁ = p₀` to both positive-difference Bézout
equations for `(p₀, p₁)`. -/
theorem steinGcd_bezout_diff_of_mul_right {p₀ p₁ q : PosNum} (h : q * p₁ = p₀) :
    (∃ q₀ q₁ : PosNum, steinGcd p₀ p₁ + q₀ * p₀ = q₁ * p₁) ∧
    (∃ q₀ q₁ : PosNum, steinGcd p₀ p₁ + q₁ * p₁ = q₀ * p₀) := by
  rcases steinGcd_bezout_diff_of_mul_left h with ⟨⟨u₀, u₁, hu⟩, ⟨v₀, v₁, hv⟩⟩
  rw [steinGcd_comm] at hu hv
  exact ⟨⟨v₁, v₀, hv⟩, ⟨u₁, u₀, hu⟩⟩

/-- Concrete domain evaluation witness: `steinGcd 12 18 = 6`, `steinGcd 21 34 = 1`, and an
explicit positive-integer Bézout solution for `(21, 34)`. -/
private theorem steinGcd_witness :
    steinGcd 12 18 = 6 ∧
    steinGcd 21 34 = 1 ∧
    ∃ q₀ q₁ : PosNum, steinGcd 21 34 + q₀ * 21 = q₁ * 34 := by
  have h1 : steinGcd 12 18 = 6 := to_nat_inj.mp (by rw [steinGcd_to_nat]; decide)
  have h2 : steinGcd 21 34 = 1 := to_nat_inj.mp (by rw [steinGcd_to_nat]; decide)
  exact ⟨h1, h2, 21, 13, by rw [h2]; decide⟩

end PaperLib.PosNum
