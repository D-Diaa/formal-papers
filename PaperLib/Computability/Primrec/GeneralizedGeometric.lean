/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import PaperLib.Computability.Primrec.ArithmeticTerm

import Mathlib.Tactic.LinearCombination

/-!
# Generalized Geometric Progressions and Their Arithmetic-Term Representations

This module develops generalized geometric progressions of the `r`-th kind,
`PaperLib.Nat.genGeomProg r q t = ∑ k ∈ Finset.range (t + 1), k ^ r * q ^ k`, following
Matiyasevich (1993). All definitions and theorems are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). We establish the summation-by-parts
recurrence `(q - 1) * G_r(q, t) + 0 ^ r + q * ∑ j < r, r.choose j * G_j(q, t) = (t + 1)^r q^(t+1)`,
Matiyasevich's polynomial-derivative recurrence, explicit closed forms for `G_0`, `G_1`, and `G_2`,
and constructive arithmetic-term representations
`PaperLib.Computability.ArithmeticTerm.genGeomProgTerm r` for every order `r : ℕ`.

## Main definitions

* `PaperLib.Nat.genGeomProg`: generalized geometric progression
  `G_r(q, t) = ∑ k ∈ Finset.range (t + 1), k ^ r * q ^ k`.
* `PaperLib.Computability.ArithmeticTerm.genGeomProgZeroTerm`,
  `PaperLib.Computability.ArithmeticTerm.genGeomProgOneTerm`,
  `PaperLib.Computability.ArithmeticTerm.genGeomProgTwoTerm`: direct arithmetic-term
  representations for `G_0`, `G_1`, and `G_2`.
* `PaperLib.Computability.ArithmeticTerm.genGeomProgTerm`: constructive arithmetic-term
  representation for `G_r(q, t)` for arbitrary order `r : ℕ`.

## Main results

* `PaperLib.Nat.genGeomProg_def`, `PaperLib.Nat.genGeomProg_zero_right`,
  `PaperLib.Nat.genGeomProg_succ_right`: unfolding and endpoint recurrences in `t`.
* `PaperLib.Nat.mul_sub_one_genGeomProg`: exact summation-by-parts recurrence for all `r : ℕ`
  and `1 ≤ q`.
* `PaperLib.Nat.genGeomProg_succ_add_sum_eq_eval_derivative`: Matiyasevich's polynomial-derivative
  recurrence.
* `PaperLib.Nat.mul_sub_one_genGeomProg_zero`, `PaperLib.Nat.genGeomProg_zero`,
  `PaperLib.Nat.mul_sub_one_sq_genGeomProg_one`, `PaperLib.Nat.genGeomProg_one`,
  `PaperLib.Nat.mul_sub_one_cube_genGeomProg_two`, `PaperLib.Nat.genGeomProg_two`: integer and
  natural-number closed forms for `G_0`, `G_1`, and `G_2`.
* `PaperLib.Computability.ArithmeticTerm.eval_genGeomProgZeroTerm`,
  `PaperLib.Computability.ArithmeticTerm.eval_genGeomProgOneTerm`,
  `PaperLib.Computability.ArithmeticTerm.eval_genGeomProgTwoTerm`,
  `PaperLib.Computability.ArithmeticTerm.eval_genGeomProgTerm`: correctness of the arithmetic-term
  representations for every base `2 ≤ qt.eval v`.

## References

* Yu. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, Cambridge, MA, 1993,
  ISBN 978-0-262-13295-4, Zbl 0790.03009.

## Tags

generalized geometric progression, summation by parts, Matiyasevich, arithmetic term
-/

public section

namespace PaperLib

namespace Nat

/-- The generalized geometric progression of the `r`-th kind:
`G_r(q, t) = ∑ k ∈ Finset.range (t + 1), k ^ r * q ^ k`. -/
def genGeomProg (r q t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (t + 1), k ^ r * q ^ k

/-- Definitional unfolding of `PaperLib.Nat.genGeomProg`. -/
theorem genGeomProg_def (r q t : ℕ) :
    genGeomProg r q t = ∑ k ∈ Finset.range (t + 1), k ^ r * q ^ k := by rfl

/-- At `t = 0`, `genGeomProg r q 0 = 0 ^ r`. -/
@[simp, grind =]
theorem genGeomProg_zero_right (r q : ℕ) : genGeomProg r q 0 = 0 ^ r := by
  simp [genGeomProg_def]

/-- Step recurrence in the upper index `t`. -/
@[simp, grind =]
theorem genGeomProg_succ_right (r q t : ℕ) :
    genGeomProg r q (t + 1) = genGeomProg r q t + (t + 1) ^ r * q ^ (t + 1) := by
  simp [genGeomProg_def, Finset.sum_range_succ]

private lemma genGeomProg_add_sum_choose_eq (r q t : ℕ) :
    genGeomProg r q t + ∑ j ∈ Finset.range r, r.choose j * genGeomProg j q t =
      ∑ k ∈ Finset.range (t + 1), (k + 1) ^ r * q ^ k := by
  simp only [genGeomProg_def, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbin : (k + 1) ^ r = k ^ r + ∑ j ∈ Finset.range r, r.choose j * k ^ j := by
    rw [add_pow, Finset.sum_range_succ, add_comm]
    simp only [one_pow, mul_one, _root_.Nat.choose_self, _root_.Nat.cast_id]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hbin, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact summation-by-parts recurrence for `PaperLib.Nat.genGeomProg` (valid for all `r t : ℕ`,
`1 ≤ q`):
`(q - 1) * G_r(q, t) + 0 ^ r + q * ∑ j ∈ range r, r.choose j * G_j(q, t) = (t + 1)^r * q^(t + 1)`.
-/
theorem mul_sub_one_genGeomProg (r : ℕ) {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    (q - 1) * genGeomProg r q t + 0 ^ r +
      q * ∑ j ∈ Finset.range r, r.choose j * genGeomProg j q t =
      (t + 1) ^ r * q ^ (t + 1) := by
  have hadd : (q - 1) * genGeomProg r q t + genGeomProg r q t = q * genGeomProg r q t := by
    have hmul : (q - 1 + 1) * genGeomProg r q t = q * genGeomProg r q t := by
      rw [_root_.Nat.sub_add_cancel hq]
    linarith
  have hsum_comb :
      q * genGeomProg r q t + q * ∑ j ∈ Finset.range r, r.choose j * genGeomProg j q t =
        ∑ k ∈ Finset.range (t + 1), (k + 1) ^ r * q ^ (k + 1) := by
    rw [← mul_add, genGeomProg_add_sum_choose_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  have hshift :
      0 ^ r + ∑ k ∈ Finset.range (t + 1), (k + 1) ^ r * q ^ (k + 1) =
        genGeomProg r q t + (t + 1) ^ r * q ^ (t + 1) := by
    rw [← genGeomProg_succ_right, genGeomProg_def]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [add_comm]
  linarith

/-- Matiyasevich's polynomial-derivative recurrence for `PaperLib.Nat.genGeomProg`: evaluating the
formal derivative of `∑ k ≤ t + 1, k ^ r * X ^ k` at `q` equals
`G_{r + 1}(q, t) + ∑ j ≤ r, (r + 1).choose j * G_j(q, t)`. -/
theorem genGeomProg_succ_add_sum_eq_eval_derivative (r q t : ℕ) :
    (genGeomProg (r + 1) q t : ℤ) +
      ∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℤ) * (genGeomProg j q t : ℤ) =
      Polynomial.eval (q : ℤ)
        (Polynomial.derivative
          (∑ k ∈ Finset.range (t + 2), Polynomial.C ((k : ℤ) ^ r) * Polynomial.X ^ k)) := by
  rw [map_sum]
  have heval_sum :
      Polynomial.eval (q : ℤ)
        (∑ k ∈ Finset.range (t + 2),
          Polynomial.derivative (Polynomial.C ((k : ℤ) ^ r) * Polynomial.X ^ k)) =
      ∑ k ∈ Finset.range (t + 2),
        Polynomial.eval (q : ℤ)
          (Polynomial.derivative (Polynomial.C ((k : ℤ) ^ r) * Polynomial.X ^ k)) :=
    map_sum (Polynomial.evalRingHom (q : ℤ)) _ _
  rw [heval_sum]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero, add_zero]
  have hrhs :
      ∑ k ∈ Finset.range (t + 1),
          Polynomial.eval (q : ℤ)
            (Polynomial.derivative
              (Polynomial.C (((k + 1 : ℕ) : ℤ) ^ r) * Polynomial.X ^ (k + 1))) =
        ∑ k ∈ Finset.range (t + 1), (((k + 1 : ℕ) : ℤ) ^ (r + 1)) * (q : ℤ) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, _root_.Nat.add_sub_cancel]
    push_cast
    ring
  rw [hrhs]
  exact_mod_cast genGeomProg_add_sum_choose_eq (r + 1) q t

/-- Exact identity `(q - 1) * G_0(q, t) = q ^ (t + 1) - 1` for `1 ≤ q`. -/
theorem mul_sub_one_genGeomProg_zero {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    (q - 1) * genGeomProg 0 q t = q ^ (t + 1) - 1 := by
  have h := mul_sub_one_genGeomProg 0 hq t
  simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, one_mul] at h
  omega

/-- Closed form `G_0(q, t) = (q ^ (t + 1) - 1) / (q - 1)` for `2 ≤ q`. -/
theorem genGeomProg_zero {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    genGeomProg 0 q t = (q ^ (t + 1) - 1) / (q - 1) := by
  have h := mul_sub_one_genGeomProg_zero (by omega : 1 ≤ q) t
  rw [← h, _root_.Nat.mul_div_cancel_left _ (by omega)]

private lemma mul_sub_one_genGeomProg_zero_int {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    ((q : ℤ) - 1) * (genGeomProg 0 q t : ℤ) = (q : ℤ) ^ (t + 1) - 1 := by
  have hpow : 1 ≤ q ^ (t + 1) := _root_.Nat.one_le_pow _ _ hq
  have h0 : (((q - 1) * genGeomProg 0 q t : ℕ) : ℤ) = ((q ^ (t + 1) - 1 : ℕ) : ℤ) :=
    congrArg _root_.Nat.cast (mul_sub_one_genGeomProg_zero hq t)
  zify [hq, hpow] at h0
  exact h0

/-- Integer closed-form identity for `G_1(q, t)`:
`(q - 1)^2 * G_1(q, t) = t * q^(t + 2) - (t + 1) * q^(t + 1) + q`. -/
theorem mul_sub_one_sq_genGeomProg_one (q t : ℕ) :
    ((q : ℤ) - 1) ^ 2 * (genGeomProg 1 q t : ℤ) =
      (t : ℤ) * (q : ℤ) ^ (t + 2) - ((t : ℤ) + 1) * (q : ℤ) ^ (t + 1) + (q : ℤ) := by
  rcases q with _ | q'
  · simp only [_root_.Nat.cast_zero, zero_sub, even_two, Even.neg_pow, one_pow, one_mul,
      zero_pow (_root_.Nat.succ_ne_zero _), mul_zero, sub_zero, add_zero, genGeomProg_def,
      _root_.Nat.cast_sum, _root_.Nat.cast_mul, _root_.Nat.cast_pow, pow_one]
    exact Finset.sum_eq_zero fun k _ ↦ by rcases k with _ | k <;> simp
  · have hq : 1 ≤ q' + 1 := by omega
    have h0z := mul_sub_one_genGeomProg_zero_int hq t
    have h1 := mul_sub_one_genGeomProg 1 hq t
    simp only [zero_pow (by omega : 1 ≠ 0), add_zero, Finset.range_one, Finset.sum_singleton,
      _root_.Nat.choose_zero_right, one_mul, pow_one] at h1
    have h1z : (((q' + 1 : ℕ) : ℤ) - 1) * (genGeomProg 1 (q' + 1) t : ℤ) +
        ((q' + 1 : ℕ) : ℤ) * (genGeomProg 0 (q' + 1) t : ℤ) =
        ((t : ℤ) + 1) * ((q' + 1 : ℕ) : ℤ) ^ (t + 1) := by
      have h' := congrArg (fun n : ℕ ↦ (n : ℤ)) h1
      zify [hq] at h'
      exact h'
    have hpow2 : ((q' + 1 : ℕ) : ℤ) ^ (t + 2) =
        ((q' + 1 : ℕ) : ℤ) * ((q' + 1 : ℕ) : ℤ) ^ (t + 1) := by ring
    rw [hpow2]
    linear_combination (((q' + 1 : ℕ) : ℤ) - 1) * h1z - ((q' + 1 : ℕ) : ℤ) * h0z

/-- Natural-number closed form for `G_1(q, t)` (`2 ≤ q`):
`G_1(q, t) = (t * q^(t + 2) + q - (t + 1) * q^(t + 1)) / (q - 1)^2`. -/
theorem genGeomProg_one {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    genGeomProg 1 q t = (t * q ^ (t + 2) + q - (t + 1) * q ^ (t + 1)) / (q - 1) ^ 2 := by
  have hz := mul_sub_one_sq_genGeomProg_one q t
  have hnat : (q - 1) ^ 2 * genGeomProg 1 q t + (t + 1) * q ^ (t + 1) = t * q ^ (t + 2) + q := by
    zify [show 1 ≤ q by omega]
    linarith
  have hsub : (q - 1) ^ 2 * genGeomProg 1 q t = t * q ^ (t + 2) + q - (t + 1) * q ^ (t + 1) := by
    omega
  rw [← hsub, _root_.Nat.mul_div_cancel_left _ (_root_.Nat.pow_pos (by omega))]

/-- Integer closed-form identity for `G_2(q, t)`:
`(q - 1)^3 * G_2(q, t) = t^2 q^(t+3) - (2t^2 + 2t - 1) q^(t+2) + (t+1)^2 q^(t+1) - q^2 - q`. -/
theorem mul_sub_one_cube_genGeomProg_two (q t : ℕ) :
    ((q : ℤ) - 1) ^ 3 * (genGeomProg 2 q t : ℤ) =
      (t : ℤ) ^ 2 * (q : ℤ) ^ (t + 3) -
        (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) - 1) * (q : ℤ) ^ (t + 2) +
        ((t : ℤ) + 1) ^ 2 * (q : ℤ) ^ (t + 1) - (q : ℤ) ^ 2 - (q : ℤ) := by
  rcases q with _ | q'
  · simp only [_root_.Nat.cast_zero, zero_sub, zero_pow (_root_.Nat.succ_ne_zero _), mul_zero,
      sub_zero, add_zero, genGeomProg_def, _root_.Nat.cast_sum, _root_.Nat.cast_mul,
      _root_.Nat.cast_pow]
    have hsum : ∑ k ∈ Finset.range (t + 1), (k : ℤ) ^ 2 * (0 : ℤ) ^ k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rcases k with _ | k <;> simp
    rw [hsum, mul_zero]
  · have hq : 1 ≤ q' + 1 := by omega
    have h0z := mul_sub_one_genGeomProg_zero_int hq t
    have h1 := mul_sub_one_sq_genGeomProg_one (q' + 1) t
    have h2 := mul_sub_one_genGeomProg 2 hq t
    simp only [zero_pow (by omega : 2 ≠ 0), add_zero, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.Nat.choose_zero_right, _root_.Nat.choose_one_right,
      one_mul] at h2
    have h2z : (((q' + 1 : ℕ) : ℤ) - 1) * (genGeomProg 2 (q' + 1) t : ℤ) +
        ((q' + 1 : ℕ) : ℤ) *
          ((genGeomProg 0 (q' + 1) t : ℤ) + 2 * (genGeomProg 1 (q' + 1) t : ℤ)) =
        ((t : ℤ) + 1) ^ 2 * ((q' + 1 : ℕ) : ℤ) ^ (t + 1) := by
      have h' := congrArg (fun n : ℕ ↦ (n : ℤ)) h2
      zify [hq] at h'
      exact h'
    have hpow2 : ((q' + 1 : ℕ) : ℤ) ^ (t + 2) =
        ((q' + 1 : ℕ) : ℤ) * ((q' + 1 : ℕ) : ℤ) ^ (t + 1) := by ring
    have hpow3 : ((q' + 1 : ℕ) : ℤ) ^ (t + 3) =
        ((q' + 1 : ℕ) : ℤ) ^ 2 * ((q' + 1 : ℕ) : ℤ) ^ (t + 1) := by ring
    have h1z : (((q' + 1 : ℕ) : ℤ) - 1) ^ 2 * (genGeomProg 1 (q' + 1) t : ℤ) =
        (t : ℤ) * (((q' + 1 : ℕ) : ℤ) * ((q' + 1 : ℕ) : ℤ) ^ (t + 1)) -
          ((t : ℤ) + 1) * ((q' + 1 : ℕ) : ℤ) ^ (t + 1) + ((q' + 1 : ℕ) : ℤ) := by
      rw [← hpow2]
      exact h1
    rw [hpow3, hpow2]
    linear_combination (((q' + 1 : ℕ) : ℤ) - 1) ^ 2 * h2z -
      ((q' + 1 : ℕ) : ℤ) * (((q' + 1 : ℕ) : ℤ) - 1) * h0z - 2 * ((q' + 1 : ℕ) : ℤ) * h1z

/-- Natural-number closed form for `G_2(q, t)` (`2 ≤ q`). -/
theorem genGeomProg_two {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    genGeomProg 2 q t =
      (t ^ 2 * q ^ (t + 3) + q ^ (t + 2) + (t + 1) ^ 2 * q ^ (t + 1) -
        ((2 * t ^ 2 + 2 * t) * q ^ (t + 2) + q ^ 2 + q)) / (q - 1) ^ 3 := by
  have hz := mul_sub_one_cube_genGeomProg_two q t
  have hnat :
      (q - 1) ^ 3 * genGeomProg 2 q t + ((2 * t ^ 2 + 2 * t) * q ^ (t + 2) + q ^ 2 + q) =
        t ^ 2 * q ^ (t + 3) + q ^ (t + 2) + (t + 1) ^ 2 * q ^ (t + 1) := by
    zify [show 1 ≤ q by omega]
    linarith
  have hsub :
      (q - 1) ^ 3 * genGeomProg 2 q t =
        t ^ 2 * q ^ (t + 3) + q ^ (t + 2) + (t + 1) ^ 2 * q ^ (t + 1) -
          ((2 * t ^ 2 + 2 * t) * q ^ (t + 2) + q ^ 2 + q) := by
    omega
  rw [← hsub, _root_.Nat.mul_div_cancel_left _ (_root_.Nat.pow_pos (by omega))]

end Nat

namespace Computability.ArithmeticTerm

open _root_.Computability (ArithmeticTerm)
open _root_.Computability.ArithmeticTerm

/-- Direct arithmetic term for `G_0(q, t) = (q ^ (t + 1) - 1) / (q - 1)`. -/
def genGeomProgZeroTerm {n : ℕ} (qt tt : ArithmeticTerm n) : ArithmeticTerm n :=
  ((qt.pow (tt.add (.const 1))).sub (.const 1)).div (qt.sub (.const 1))

/-- Evaluation of `genGeomProgZeroTerm` on bases `2 ≤ qt.eval v`. -/
theorem eval_genGeomProgZeroTerm {n : ℕ} (qt tt : ArithmeticTerm n) (v : Fin n → ℕ)
    (hq : 2 ≤ qt.eval v) :
    (genGeomProgZeroTerm qt tt).eval v = PaperLib.Nat.genGeomProg 0 (qt.eval v) (tt.eval v) := by
  simp only [genGeomProgZeroTerm, eval_div, eval_sub, eval_pow, eval_add, eval_const]
  exact (PaperLib.Nat.genGeomProg_zero hq (tt.eval v)).symm

/-- Direct arithmetic term for `G_1(q, t)`. -/
def genGeomProgOneTerm {n : ℕ} (qt tt : ArithmeticTerm n) : ArithmeticTerm n :=
  let pos := (tt.mul (qt.pow (tt.add (.const 2)))).add qt
  let neg := (tt.add (.const 1)).mul (qt.pow (tt.add (.const 1)))
  (pos.sub neg).div ((qt.sub (.const 1)).pow (.const 2))

/-- Evaluation of `genGeomProgOneTerm` on bases `2 ≤ qt.eval v`. -/
theorem eval_genGeomProgOneTerm {n : ℕ} (qt tt : ArithmeticTerm n) (v : Fin n → ℕ)
    (hq : 2 ≤ qt.eval v) :
    (genGeomProgOneTerm qt tt).eval v = PaperLib.Nat.genGeomProg 1 (qt.eval v) (tt.eval v) := by
  simp only [genGeomProgOneTerm, eval_div, eval_sub, eval_add, eval_mul, eval_pow, eval_const]
  exact (PaperLib.Nat.genGeomProg_one hq (tt.eval v)).symm

/-- Direct arithmetic term for `G_2(q, t)`. -/
def genGeomProgTwoTerm {n : ℕ} (qt tt : ArithmeticTerm n) : ArithmeticTerm n :=
  let pos :=
    ((tt.pow (.const 2)).mul (qt.pow (tt.add (.const 3)))).add
      ((qt.pow (tt.add (.const 2))).add
        (((tt.add (.const 1)).pow (.const 2)).mul (qt.pow (tt.add (.const 1)))))
  let neg :=
    ((((ArithmeticTerm.const 2).mul (tt.pow (.const 2))).add
        ((ArithmeticTerm.const 2).mul tt)).mul (qt.pow (tt.add (.const 2)))).add
      ((qt.pow (.const 2)).add qt)
  (pos.sub neg).div ((qt.sub (.const 1)).pow (.const 3))

/-- Evaluation of `genGeomProgTwoTerm` on bases `2 ≤ qt.eval v`. -/
theorem eval_genGeomProgTwoTerm {n : ℕ} (qt tt : ArithmeticTerm n) (v : Fin n → ℕ)
    (hq : 2 ≤ qt.eval v) :
    (genGeomProgTwoTerm qt tt).eval v = PaperLib.Nat.genGeomProg 2 (qt.eval v) (tt.eval v) := by
  simp only [genGeomProgTwoTerm, eval_div, eval_sub, eval_add, eval_mul, eval_pow, eval_const]
  rw [← add_assoc, ← add_assoc]
  exact (PaperLib.Nat.genGeomProg_two hq (tt.eval v)).symm

/-- Constructive arithmetic term representing `PaperLib.Nat.genGeomProg r` for any order `r : ℕ`,
defined recursively via the exact summation-by-parts recurrence
`PaperLib.Nat.mul_sub_one_genGeomProg`. -/
def genGeomProgTerm {n : ℕ} : ℕ → ArithmeticTerm n → ArithmeticTerm n → ArithmeticTerm n
  | 0, qt, tt => genGeomProgZeroTerm qt tt
  | r + 1, qt, tt =>
    let lhs := ((tt.add (.const 1)).pow (.const (r + 1))).mul (qt.pow (tt.add (.const 1)))
    let sumPrev :=
      finSum (r + 1) fun j ↦
        (ArithmeticTerm.const ((r + 1).choose j.1)).mul (genGeomProgTerm j.1 qt tt)
    (lhs.sub (qt.mul sumPrev)).div (qt.sub (.const 1))
termination_by r => r
decreasing_by exact j.2

/-- For every order `r : ℕ`, `genGeomProgTerm r qt tt` evaluates to
`PaperLib.Nat.genGeomProg r (qt.eval v) (tt.eval v)` whenever `2 ≤ qt.eval v`. -/
theorem eval_genGeomProgTerm {n : ℕ} (r : ℕ) (qt tt : ArithmeticTerm n) (v : Fin n → ℕ)
    (hq : 2 ≤ qt.eval v) :
    (genGeomProgTerm r qt tt).eval v = PaperLib.Nat.genGeomProg r (qt.eval v) (tt.eval v) := by
  induction r using _root_.Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · rw [genGeomProgTerm]
      exact eval_genGeomProgZeroTerm qt tt v hq
    · rw [genGeomProgTerm]
      simp only [eval_div, eval_sub, eval_mul, eval_pow, eval_add, eval_const, eval_finSum]
      have hsum :
          ∑ i : Fin (r + 1), (r + 1).choose i.1 * (genGeomProgTerm i.1 qt tt).eval v =
            ∑ j ∈ Finset.range (r + 1),
              (r + 1).choose j * PaperLib.Nat.genGeomProg j (qt.eval v) (tt.eval v) := by
        calc
          ∑ i : Fin (r + 1), (r + 1).choose i.1 * (genGeomProgTerm i.1 qt tt).eval v
            = ∑ i : Fin (r + 1),
                (r + 1).choose i.1 * PaperLib.Nat.genGeomProg i.1 (qt.eval v) (tt.eval v) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [ih i.1 i.2]
          _ = ∑ j ∈ Finset.range (r + 1),
                (r + 1).choose j * PaperLib.Nat.genGeomProg j (qt.eval v) (tt.eval v) :=
              Fin.sum_univ_eq_sum_range
                (fun j ↦ (r + 1).choose j * PaperLib.Nat.genGeomProg j (qt.eval v) (tt.eval v))
                (r + 1)
      rw [hsum]
      have hrec :=
        PaperLib.Nat.mul_sub_one_genGeomProg (r + 1) (by omega : 1 ≤ qt.eval v) (tt.eval v)
      simp only [zero_pow (_root_.Nat.succ_ne_zero r), add_zero] at hrec
      have hsub :
          (tt.eval v + 1) ^ (r + 1) * qt.eval v ^ (tt.eval v + 1) -
              qt.eval v *
                ∑ j ∈ Finset.range (r + 1),
                  (r + 1).choose j * PaperLib.Nat.genGeomProg j (qt.eval v) (tt.eval v) =
            (qt.eval v - 1) * PaperLib.Nat.genGeomProg (r + 1) (qt.eval v) (tt.eval v) := by
        omega
      rw [hsub, _root_.Nat.mul_div_cancel_left _ (by omega)]

/-! ### Non-Vacuity and Sharpness Examples -/

-- Non-vacuity example: `genGeomProgTerm 2` computes `G_2(2, 3) = 0 + 2 + 16 + 72 = 90`.
example : (genGeomProgTerm 2 (.const 2) (.const 3)).eval (Fin.elim0) = 90 := by
  rw [eval_genGeomProgTerm 2 _ _ _ (by simp)]
  simp [PaperLib.Nat.genGeomProg_def]

-- Sharpness example: at `q = 1`, `genGeomProgZeroTerm` divides by `0` and returns `0`, whereas
-- `PaperLib.Nat.genGeomProg 0 1 2 = 3`.
example : (genGeomProgZeroTerm (.const 1) (.const 2)).eval (Fin.elim0) ≠
    PaperLib.Nat.genGeomProg 0 1 2 := by
  simp [genGeomProgZeroTerm, PaperLib.Nat.genGeomProg_def]

end Computability.ArithmeticTerm

end PaperLib
