/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Factorial Cast Ratios, Pochhammer Antiderivatives, and Reciprocal Telescoping Sums

This module develops exact ratio identities for factorials, descending factorials, and ascending
factorials in division semirings and fields of characteristic zero, discrete antiderivative
summation formulas for rising factorials and general-base ascending and descending Pochhammer
polynomials over commutative rings, and partial-fraction telescoping evaluations for reciprocal
shifted products and factorial quotients. All results are proved unconditionally under standard
Lean axioms.

## Main results

- `PaperLib.Nat.cast_factorial_sub_div_factorial`: ratio $(m - k)! / m! = (m^{\underline{k}})^{-1}$
  in a characteristic-zero division semiring for $k \le m$.
- `PaperLib.Nat.cast_descFactorial_div_factorial`: ratio $m^{\underline{k}} / m! = ((m - k)!)^{-1}$
  in a characteristic-zero division semiring for $k \le m$.
- `PaperLib.Nat.cast_factorial_div_factorial_add`: ratio
  $n! / (n + k)! = ((n + 1)^{\overline{k}})^{-1}$ in a characteristic-zero division semiring.
- `PaperLib.Nat.cast_ascFactorial_div_factorial_add`: ratio
  $(n + 1)^{\overline{k}} / (n + k)! = (n!)^{-1}$ in a characteristic-zero division semiring.
- `PaperLib.Nat.cast_descFactorial_three`, `PaperLib.Nat.cast_descFactorial_four`: unconditional
  ring expansions of $n^{\underline{3}}$ and $n^{\underline{4}}$ for all $n \in \mathbb{N}$.
- `PaperLib.Nat.cast_factorial_two_mul_sub_two_div_factorial_two_mul`,
  `PaperLib.Nat.cast_factorial_two_mul_sub_four_div_factorial_two_mul`: even-factorial quotient
  identities over a characteristic-zero field.
- `PaperLib.Nat.mul_sum_range_ascFactorial_succ_add`,
  `PaperLib.Nat.mul_sum_range_ascFactorial_succ`: discrete antiderivative of rising factorials on
  `Finset.range`.
- `PaperLib.Finset.mul_sum_range_ascPochhammer_eval_add_one`,
  `PaperLib.Finset.mul_sum_range_descPochhammer_eval`: discrete antiderivatives of `ascPochhammer`
  and `descPochhammer` at an arbitrary base $x \in R$.
- `PaperLib.Finset.div_prod_range_add_eq_sub`, `PaperLib.Finset.mul_sum_range_inv_prod_add`:
  partial-fraction step and telescoping sum for reciprocal shifted products over any field.
- `PaperLib.Finset.mul_sum_range_inv_ascFactorial`,
  `PaperLib.Finset.mul_sum_range_factorial_div_factorial`: telescoping sums for reciprocal rising
  factorials and general-gap factorial ratios.
- `PaperLib.Nat.cast_factorial_pred_div_factorial_succ`,
  `PaperLib.Finset.sum_factorial_pred_div_factorial_succ`,
  `PaperLib.Finset.sum_factorial_div_factorial`,
  `PaperLib.Finset.mul_sum_factorial_div_factorial`: gap-two factorial partial fractions and
  telescoping evaluations.

## References

* [D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*][knuth1997]
  (1997), Addison-Wesley, Reading, MA, Sections 1.2.3, 1.2.5--1.2.6, ISBN 0-201-89683-4, Zbl
  0895.68055.

## Tags

factorial, descending factorial, ascending factorial, Pochhammer polynomial, discrete
antiderivative, telescoping sum, big operators
-/

public section

namespace PaperLib

section FactorialCastRatios

namespace Nat

section DivisionSemiring

variable {K : Type*} [DivisionSemiring K] [CharZero K]

/-- In any division semiring $K$ of characteristic zero, if $k \le m$, then
$((m - k)! : K) / m! = (m^{\underline{k}})^{-1}$. -/
theorem cast_factorial_sub_div_factorial {m k : ℕ} (hk : k ≤ m) :
    ((m - k).factorial : K) / m.factorial = (m.descFactorial k : K)⁻¹ := by
  have hm_ne : (m.factorial : K) ≠ 0 := _root_.Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hd_ne : (m.descFactorial k : K) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (_root_.Nat.descFactorial_pos.mpr hk).ne'
  rw [div_eq_iff hm_ne, ← _root_.Nat.factorial_mul_descFactorial hk, mul_comm, _root_.Nat.cast_mul,
    inv_mul_cancel_left₀ hd_ne]

/-- In any division semiring $K$ of characteristic zero, if $k \le m$, then
$(m^{\underline{k}} : K) / m! = ((m - k)!)^{-1}$. -/
theorem cast_descFactorial_div_factorial {m k : ℕ} (hk : k ≤ m) :
    (m.descFactorial k : K) / m.factorial = ((m - k).factorial : K)⁻¹ := by
  have hm_ne : (m.factorial : K) ≠ 0 := _root_.Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsub_ne : ((m - k).factorial : K) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
  rw [div_eq_iff hm_ne, ← _root_.Nat.factorial_mul_descFactorial hk, _root_.Nat.cast_mul,
    inv_mul_cancel_left₀ hsub_ne]

/-- In any division semiring $K$ of characteristic zero and for all $n, k \in \mathbb{N}$,
$(n! : K) / (n + k)! = ((n + 1)^{\overline{k}})^{-1}$. -/
theorem cast_factorial_div_factorial_add (n k : ℕ) :
    (n.factorial : K) / (n + k).factorial = ((n + 1).ascFactorial k : K)⁻¹ := by
  have hadd_ne : ((n + k).factorial : K) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
  have hasc_ne : ((n + 1).ascFactorial k : K) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (_root_.Nat.ascFactorial_pos n k).ne'
  rw [div_eq_iff hadd_ne, ← _root_.Nat.factorial_mul_ascFactorial n k, mul_comm,
    _root_.Nat.cast_mul, inv_mul_cancel_left₀ hasc_ne]

/-- In any division semiring $K$ of characteristic zero and for all $n, k \in \mathbb{N}$,
$((n + 1)^{\overline{k}} : K) / (n + k)! = (n!)^{-1}$. -/
theorem cast_ascFactorial_div_factorial_add (n k : ℕ) :
    ((n + 1).ascFactorial k : K) / (n + k).factorial = (n.factorial : K)⁻¹ := by
  have hadd_ne : ((n + k).factorial : K) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
  have hn_ne : (n.factorial : K) ≠ 0 := _root_.Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_eq_iff hadd_ne, ← _root_.Nat.factorial_mul_ascFactorial n k, _root_.Nat.cast_mul,
    inv_mul_cancel_left₀ hn_ne]

end DivisionSemiring

section Ring

variable {R : Type*} [Ring R]

/-- In any ring $R$ and for every $n \in \mathbb{N}$,
$(n^{\underline{3}} : R) = n(n - 1)(n - 2)$. -/
theorem cast_descFactorial_three (n : ℕ) :
    (n.descFactorial 3 : R) = n * (n - 1) * (n - 2) := by
  rw [← descPochhammer_eval_eq_descFactorial R n 3, descPochhammer_succ_eval 2,
    descPochhammer_succ_eval 1, descPochhammer_one, Polynomial.eval_X, _root_.Nat.cast_one,
    _root_.Nat.cast_ofNat]

/-- In any ring $R$ and for every $n \in \mathbb{N}$,
$(n^{\underline{4}} : R) = n(n - 1)(n - 2)(n - 3)$. -/
theorem cast_descFactorial_four (n : ℕ) :
    (n.descFactorial 4 : R) = n * (n - 1) * (n - 2) * (n - 3) := by
  rw [← descPochhammer_eval_eq_descFactorial R n 4, descPochhammer_succ_eval 3,
    descPochhammer_eval_eq_descFactorial R n 3, cast_descFactorial_three, _root_.Nat.cast_ofNat]

end Ring

section EvenFactorialRatios

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Over a field $\mathbb{k}$ of characteristic zero, if $1 \le n$, then
$\frac{(2n - 2)!}{(2n)!} = \frac{1}{2n(2n - 1)}$. -/
theorem cast_factorial_two_mul_sub_two_div_factorial_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 2).factorial : 𝕜) / (2 * n).factorial =
      1 / ((2 * (n : 𝕜)) * (2 * (n : 𝕜) - 1)) := by
  rw [cast_factorial_sub_div_factorial (_root_.Nat.mul_le_mul_left 2 hn), inv_eq_one_div,
    _root_.Nat.cast_descFactorial_two, _root_.Nat.cast_mul, _root_.Nat.cast_ofNat]

/-- Over a field $\mathbb{k}$ of characteristic zero, if $2 \le n$, then
$\frac{(2n - 4)!}{(2n)!} = \frac{1}{2n(2n - 1)(2n - 2)(2n - 3)}$. -/
theorem cast_factorial_two_mul_sub_four_div_factorial_two_mul {n : ℕ} (hn : 2 ≤ n) :
    ((2 * n - 4).factorial : 𝕜) / (2 * n).factorial =
      1 / ((2 * (n : 𝕜)) * (2 * (n : 𝕜) - 1) * (2 * (n : 𝕜) - 2) * (2 * (n : 𝕜) - 3)) := by
  rw [cast_factorial_sub_div_factorial (_root_.Nat.mul_le_mul_left 2 hn), inv_eq_one_div,
    cast_descFactorial_four, _root_.Nat.cast_mul, _root_.Nat.cast_ofNat]

end EvenFactorialRatios

end Nat

end FactorialCastRatios

section PochhammerAntiderivatives

namespace Nat

/-- For all $a, d, n \in \mathbb{N}$,
$(d + 1) \sum_{k = 0}^{n - 1} (a + k + 1)^{\overline{d}} + a^{\overline{d + 1}}
= (a + n)^{\overline{d + 1}}$. -/
theorem mul_sum_range_ascFactorial_succ_add (a d n : ℕ) :
    (d + 1) * (∑ k ∈ _root_.Finset.range n, (a + k + 1).ascFactorial d) +
        a.ascFactorial (d + 1) =
      (a + n).ascFactorial (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (a + n).ascFactorial (d + 1) + (d + 1) * (a + n + 1).ascFactorial d =
        (a + n + 1).ascFactorial (d + 1) := by
      rw [_root_.Nat.ascFactorial_succ (n := a + n), ← _root_.Nat.succ_ascFactorial (a + n) d,
        _root_.Nat.succ_eq_add_one, ← _root_.Nat.add_mul, _root_.Nat.ascFactorial_succ,
        show a + n + (d + 1) = a + n + 1 + d by omega]
    rw [_root_.Finset.sum_range_succ, _root_.Nat.mul_add, _root_.Nat.add_right_comm, ih, hstep,
      _root_.Nat.add_assoc]

/-- For all $a, d, n \in \mathbb{N}$,
$(d + 1) \sum_{k = 0}^{n - 1} (a + k + 1)^{\overline{d}}
= (a + n)^{\overline{d + 1}} - a^{\overline{d + 1}}$. -/
theorem mul_sum_range_ascFactorial_succ (a d n : ℕ) :
    (d + 1) * ∑ k ∈ _root_.Finset.range n, (a + k + 1).ascFactorial d =
      (a + n).ascFactorial (d + 1) - a.ascFactorial (d + 1) := by
  rw [← mul_sum_range_ascFactorial_succ_add a d n, _root_.Nat.add_sub_cancel]

end Nat

namespace Finset

section CommRing

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, for every $x \in R$ and $d, n \in \mathbb{N}$,
$(d + 1) \sum_{k = 0}^{n - 1} (x + k + 1)^{\overline{d}}
= (x + n)^{\overline{d + 1}} - x^{\overline{d + 1}}$. -/
theorem mul_sum_range_ascPochhammer_eval_add_one (x : R) (d n : ℕ) :
    ((d : R) + 1) * ∑ k ∈ _root_.Finset.range n, (ascPochhammer R d).eval (x + k + 1) =
      (ascPochhammer R (d + 1)).eval (x + n) - (ascPochhammer R (d + 1)).eval x := by
  have hstep (y : R) : ((d : R) + 1) * (ascPochhammer R d).eval (y + 1) =
      (ascPochhammer R (d + 1)).eval (y + 1) - (ascPochhammer R (d + 1)).eval y := by
    have h := congrArg (Polynomial.eval y) (ascPochhammer_succ_comp_X_add_one R d)
    simp only [nsmul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast, _root_.Nat.cast_add,
      _root_.Nat.cast_one] at h
    exact eq_sub_iff_add_eq'.mpr h.symm
  have htel :=
    _root_.Finset.sum_range_sub (fun k : ℕ ↦ (ascPochhammer R (d + 1)).eval (x + k)) n
  simp only [_root_.Nat.cast_add, _root_.Nat.cast_one, _root_.Nat.cast_zero, add_zero,
    ← add_assoc] at htel
  rw [_root_.Finset.mul_sum, _root_.Finset.sum_congr rfl fun (k : ℕ) _ ↦ hstep (x + k), htel]

/-- Over any commutative ring $R$, for every $x \in R$ and $d, n \in \mathbb{N}$,
$(d + 1) \sum_{k = 0}^{n - 1} (x + k)^{\underline{d}}
= (x + n)^{\underline{d + 1}} - x^{\underline{d + 1}}$. -/
theorem mul_sum_range_descPochhammer_eval (x : R) (d n : ℕ) :
    ((d : R) + 1) * ∑ k ∈ _root_.Finset.range n, (descPochhammer R d).eval (x + k) =
      (descPochhammer R (d + 1)).eval (x + n) - (descPochhammer R (d + 1)).eval x := by
  have hstep (y : R) : ((d : R) + 1) * (descPochhammer R d).eval y =
      (descPochhammer R (d + 1)).eval (y + 1) - (descPochhammer R (d + 1)).eval y := by
    rw [TauCeti.descPochhammer_succ_eval_add_one, descPochhammer_succ_eval]
    ring
  have htel :=
    _root_.Finset.sum_range_sub (fun k : ℕ ↦ (descPochhammer R (d + 1)).eval (x + k)) n
  simp only [_root_.Nat.cast_add, _root_.Nat.cast_one, _root_.Nat.cast_zero, add_zero,
    ← add_assoc] at htel
  rw [_root_.Finset.mul_sum, _root_.Finset.sum_congr rfl fun (k : ℕ) _ ↦ hstep (x + k), htel]

end CommRing

end Finset

end PochhammerAntiderivatives

section ReciprocalTelescoping

namespace Finset

section GeneralField

variable {K : Type*} [Field K]

/-- Over any field $K$, if $1 \le d$ and $x + j \ne 0$ for all $j \le d$, then
$\frac{d}{\prod_{j = 0}^d (x + j)} = \frac{1}{\prod_{j = 0}^{d - 1} (x + j)}
- \frac{1}{\prod_{j = 0}^{d - 1} (x + 1 + j)}$. -/
theorem div_prod_range_add_eq_sub {x : K} {d : ℕ} (hd : 1 ≤ d)
    (hx : ∀ j ≤ d, x + (j : K) ≠ 0) :
    (d : K) / (∏ j ∈ _root_.Finset.range (d + 1), (x + j)) =
      1 / (∏ j ∈ _root_.Finset.range d, (x + j)) -
        1 / (∏ j ∈ _root_.Finset.range d, (x + 1 + j)) := by
  have hP1 : (∏ j ∈ _root_.Finset.range d, (x + j)) =
      x * ∏ j ∈ _root_.Finset.range (d - 1), (x + 1 + j) := by
    conv_lhs => rw [← _root_.Nat.sub_add_cancel hd, _root_.Finset.prod_range_succ']
    rw [_root_.Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine _root_.Finset.prod_congr rfl fun j _ ↦ ?_
    rw [_root_.Nat.cast_add, _root_.Nat.cast_one]
    ring
  have hP2 : (∏ j ∈ _root_.Finset.range d, (x + 1 + j)) =
      (∏ j ∈ _root_.Finset.range (d - 1), (x + 1 + j)) * (x + d) := by
    conv_lhs => rw [← _root_.Nat.sub_add_cancel hd, _root_.Finset.prod_range_succ]
    have hd_cast : x + 1 + ((d - 1 : ℕ) : K) = x + (d : K) := by
      rw [add_assoc, ← _root_.Nat.cast_one, ← _root_.Nat.cast_add, add_comm 1,
        _root_.Nat.sub_add_cancel hd]
    rw [hd_cast]
  have hx0 : x ≠ 0 := by simpa using hx 0 (_root_.Nat.zero_le d)
  have hxd : x + (d : K) ≠ 0 := hx d le_rfl
  have hM : (∏ j ∈ _root_.Finset.range (d - 1), (x + 1 + j)) ≠ 0 := by
    refine _root_.Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj_lt : j < d - 1 := _root_.Finset.mem_range.mp hj
    have hjd : 1 + j ≤ d := by omega
    have hcast : x + 1 + (j : K) = x + ((1 + j : ℕ) : K) := by
      rw [_root_.Nat.cast_add, _root_.Nat.cast_one, add_assoc]
    rw [hcast]
    exact hx (1 + j) hjd
  rw [_root_.Finset.prod_range_succ, hP1, hP2]
  have hxM : x * ∏ j ∈ _root_.Finset.range (d - 1), (x + 1 + j) ≠ 0 := mul_ne_zero hx0 hM
  have hMx : (∏ j ∈ _root_.Finset.range (d - 1), (x + 1 + j)) * (x + d) ≠ 0 :=
    mul_ne_zero hM hxd
  rw [div_sub_div 1 1 hxM hMx, one_mul, mul_one,
    div_eq_div_iff (mul_ne_zero hxM hxd) (mul_ne_zero hxM hMx)]
  ring

/-- Over any field $K$, if $1 \le d$ and $x + r \ne 0$ whenever $r < n + d$, then
$d \sum_{k = 0}^{n - 1} \frac{1}{\prod_{j = 0}^d (x + k + j)}
= \frac{1}{\prod_{j = 0}^{d - 1} (x + j)} - \frac{1}{\prod_{j = 0}^{d - 1} (x + n + j)}$. -/
theorem mul_sum_range_inv_prod_add {x : K} {d n : ℕ} (hd : 1 ≤ d)
    (hx : ∀ r < n + d, x + (r : K) ≠ 0) :
    (d : K) * ∑ k ∈ _root_.Finset.range n,
        (1 / ∏ j ∈ _root_.Finset.range (d + 1), (x + ((k + j : ℕ) : K))) =
      1 / (∏ j ∈ _root_.Finset.range d, (x + j)) -
        1 / (∏ j ∈ _root_.Finset.range d, (x + ((n + j : ℕ) : K))) := by
  have hterm : ∀ k ∈ _root_.Finset.range n,
      (d : K) * (1 / ∏ j ∈ _root_.Finset.range (d + 1), (x + ((k + j : ℕ) : K))) =
        1 / (∏ j ∈ _root_.Finset.range d, (x + ((k + j : ℕ) : K))) -
          1 / (∏ j ∈ _root_.Finset.range d, (x + ((k + 1 + j : ℕ) : K))) := by
    intro k hk
    have hklt : k < n := _root_.Finset.mem_range.mp hk
    have hxk : ∀ j ≤ d, (x + (k : K)) + (j : K) ≠ 0 := by
      intro j hj
      simpa only [_root_.Nat.cast_add, add_assoc] using hx (k + j) (by omega)
    have hstep := div_prod_range_add_eq_sub hd hxk
    simpa only [mul_one_div, _root_.Nat.cast_add, _root_.Nat.cast_one, add_assoc] using hstep
  have htel := _root_.Finset.sum_range_sub'
    (fun k : ℕ ↦ 1 / ∏ j ∈ _root_.Finset.range d, (x + ((k + j : ℕ) : K))) n
  simp only [zero_add] at htel
  rw [_root_.Finset.mul_sum, _root_.Finset.sum_congr rfl hterm, htel]

-- Concrete non-vacuity witness on `ℚ` for `PaperLib.Finset.mul_sum_range_inv_prod_add` at
-- `x = 1 / 2`, `d = 2`, and `n = 3`:
-- `2 * ∑ k < 3, 1 / ((k + 1/2)(k + 3/2)(k + 5/2)) = 80 / 63`.
example :
    (∀ r : ℕ, r < 3 + 2 → (1 / 2 : ℚ) + (r : ℚ) ≠ 0) ∧
      (2 : ℚ) * ∑ k ∈ _root_.Finset.range 3,
        (1 / ∏ j ∈ _root_.Finset.range 3, ((1 / 2 : ℚ) + ((k + j : ℕ) : ℚ))) = 80 / 63 := by
  have hne : ∀ r : ℕ, r < 3 + 2 → (1 / 2 : ℚ) + (r : ℚ) ≠ 0 := fun r _ ↦ by positivity
  refine ⟨hne, ?_⟩
  have hsum := mul_sum_range_inv_prod_add (d := 2) (n := 3) (by decide) hne
  norm_num [_root_.Finset.prod_range_succ] at hsum ⊢
  exact hsum

end GeneralField

end Finset

private lemma cast_ascFactorial_eq_prod_range {S : Type*} [CommSemiring S] (m r : ℕ) :
    (m.ascFactorial r : S) = ∏ j ∈ _root_.Finset.range r, ((m : S) + j) := by
  rw [_root_.Nat.ascFactorial_eq_prod_range, _root_.Nat.cast_prod]
  simp only [_root_.Nat.cast_add]

section CharZeroField

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

namespace Finset

/-- Over a field $\mathbb{k}$ of characteristic zero, for $0 < a$, $1 \le d$, and any
$n \in \mathbb{N}$,
$d \sum_{k = 0}^{n - 1} \frac{1}{(a + k)^{\overline{d + 1}}}
= \frac{1}{a^{\overline{d}}} - \frac{1}{(a + n)^{\overline{d}}}$. -/
theorem mul_sum_range_inv_ascFactorial {a d : ℕ} (ha : 0 < a) (hd : 1 ≤ d) (n : ℕ) :
    (d : 𝕜) * ∑ k ∈ _root_.Finset.range n, (1 / ((a + k).ascFactorial (d + 1) : 𝕜)) =
      1 / (a.ascFactorial d : 𝕜) - 1 / ((a + n).ascFactorial d : 𝕜) := by
  have hx : ∀ r < n + d, (a : 𝕜) + (r : 𝕜) ≠ 0 := by
    intro r _
    rw [← _root_.Nat.cast_add]
    exact _root_.Nat.cast_ne_zero.mpr (_root_.Nat.add_pos_left ha r).ne'
  have hsum := mul_sum_range_inv_prod_add hd hx
  have hprod (k r : ℕ) :
      (∏ j ∈ _root_.Finset.range r, ((a : 𝕜) + ((k + j : ℕ) : 𝕜))) =
        ((a + k).ascFactorial r : 𝕜) := by
    rw [cast_ascFactorial_eq_prod_range]
    refine _root_.Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [_root_.Nat.cast_add, add_assoc]
  simp only [hprod] at hsum
  rw [cast_ascFactorial_eq_prod_range a d, ← hsum]

/-- Over a field $\mathbb{k}$ of characteristic zero, for $m \in \mathbb{N}$, $1 \le d$, and
$n \in \mathbb{N}$,
$d \sum_{k = 0}^{n - 1} \frac{(m + k)!}{(m + k + d + 1)!}
= \frac{1}{(m + 1)^{\overline{d}}} - \frac{1}{(m + n + 1)^{\overline{d}}}$. -/
theorem mul_sum_range_factorial_div_factorial (m : ℕ) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (d : 𝕜) * ∑ k ∈ _root_.Finset.range n, (((m + k).factorial : 𝕜) / (m + k + d + 1).factorial) =
      1 / ((m + 1).ascFactorial d : 𝕜) - 1 / ((m + n + 1).ascFactorial d : 𝕜) := by
  have hterm : ∀ k ∈ _root_.Finset.range n,
      (((m + k).factorial : 𝕜) / (m + k + d + 1).factorial) =
        1 / ((m + 1 + k).ascFactorial (d + 1) : 𝕜) := by
    intro k _
    rw [show m + k + d + 1 = (m + k) + (d + 1) by omega,
      Nat.cast_factorial_div_factorial_add (m + k) (d + 1), inv_eq_one_div,
      _root_.Nat.add_right_comm m 1 k]
  rw [_root_.Finset.sum_congr rfl hterm,
    mul_sum_range_inv_ascFactorial (_root_.Nat.succ_pos m) hd n, _root_.Nat.add_right_comm m 1 n]

end Finset

namespace Nat

/-- Over a field $\mathbb{k}$ of characteristic zero, if $0 < m$, then
$\frac{(m - 1)!}{(m + 1)!} = \frac{1}{m} - \frac{1}{m + 1}$. -/
theorem cast_factorial_pred_div_factorial_succ {m : ℕ} (hm : 0 < m) :
    ((m - 1).factorial : 𝕜) / (m + 1).factorial = 1 / (m : 𝕜) - 1 / (m + 1 : 𝕜) := by
  have hsub : m - 1 = m + 1 - 2 := by omega
  have hdesc : (m + 1).descFactorial 2 = m * (m + 1) := by
    rw [_root_.Nat.descFactorial_succ, _root_.Nat.descFactorial_one, _root_.Nat.add_sub_cancel]
  have hm_ne : (m : 𝕜) ≠ 0 := _root_.Nat.cast_ne_zero.mpr hm.ne'
  have hm1_ne : (m : 𝕜) + 1 ≠ 0 := by
    rw [← _root_.Nat.cast_add_one]
    exact _root_.Nat.cast_ne_zero.mpr (_root_.Nat.succ_ne_zero m)
  rw [hsub, cast_factorial_sub_div_factorial (by omega), inv_eq_one_div, hdesc,
    _root_.Nat.cast_mul, _root_.Nat.cast_add_one, div_sub_div 1 1 hm_ne hm1_ne, one_mul, mul_one,
    add_sub_cancel_left]

end Nat

namespace Finset

/-- Over a field $\mathbb{k}$ of characteristic zero, if $0 < m$, then for any $n \in \mathbb{N}$,
$\sum_{k = 0}^{n - 1} \frac{(m + k - 1)!}{(m + k + 1)!} = \frac{1}{m} - \frac{1}{m + n}$. -/
theorem sum_factorial_pred_div_factorial_succ {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∑ k ∈ _root_.Finset.range n, ((m + k - 1).factorial : 𝕜) / (m + k + 1).factorial) =
      1 / (m : 𝕜) - 1 / ((m + n : ℕ) : 𝕜) := by
  have hcongr : ∀ k ∈ _root_.Finset.range n,
      ((m + k - 1).factorial : 𝕜) / (m + k + 1).factorial =
        1 / ((m + k : ℕ) : 𝕜) - 1 / ((m + (k + 1) : ℕ) : 𝕜) := fun k _ ↦ by
    rw [← add_assoc, _root_.Nat.cast_add_one,
      Nat.cast_factorial_pred_div_factorial_succ (_root_.Nat.add_pos_left hm k)]
  rw [_root_.Finset.sum_congr rfl hcongr,
    _root_.Finset.sum_range_sub' (fun k ↦ 1 / ((m + k : ℕ) : 𝕜)) n, add_zero]

/-- Over a field $\mathbb{k}$ of characteristic zero, if $0 < n$, then
$\sum_{k = 0}^{n - 1} \frac{(n + k - 1)!}{(n + k + 1)!} = \frac{1}{2n}$. -/
theorem sum_factorial_div_factorial {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ _root_.Finset.range n, ((n + k - 1).factorial : 𝕜) / (n + k + 1).factorial) =
      1 / (2 * (n : 𝕜)) := by
  rw [sum_factorial_pred_div_factorial_succ hn n, ← two_mul n, _root_.Nat.cast_mul,
    _root_.Nat.cast_ofNat, sub_eq_iff_eq_add, ← add_div, one_add_one_eq_two, ← div_div,
    div_self two_ne_zero]

/-- Over a field $\mathbb{k}$ of characteristic zero, if $0 < n$, then
$n \sum_{k = 0}^{n - 1} \frac{(n + k - 1)!}{(n + k + 1)!} = \frac{1}{2}$. -/
theorem mul_sum_factorial_div_factorial {n : ℕ} (hn : 0 < n) :
    (n : 𝕜) * (∑ k ∈ _root_.Finset.range n, ((n + k - 1).factorial : 𝕜) / (n + k + 1).factorial) =
      1 / 2 := by
  have hn_ne : (n : 𝕜) ≠ 0 := _root_.Nat.cast_ne_zero.mpr hn.ne'
  rw [sum_factorial_div_factorial hn, mul_one_div, mul_comm 2, ← div_div, div_self hn_ne]

end Finset

end CharZeroField

end ReciprocalTelescoping

end PaperLib
