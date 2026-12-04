/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Rising-Factorial Positivity and Binomial Interpolation Polynomials

This module provides general positivity results for the ascending Pochhammer polynomial
`ascPochhammer` over strictly ordered semirings and constructs the falling-factorial binomial
interpolation polynomial `PaperLib.Polynomial.choosePoly` over fields, matching `Ring.choose`
pointwise over characteristic-zero fields. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.choosePoly`: the $n$-th binomial polynomial
  $(n!)^{-1} \prod_{i=0}^{n-1} (X - i)$ in `K[X]`.

## Main results

* `PaperLib.Polynomial.eval_ascPochhammer_pos`: strict positivity `(ascPochhammer S n).eval x > 0`
  for `x > 0` in any strictly ordered semiring `S`.
* `PaperLib.Polynomial.choosePoly_def`: definitional expansion of `PaperLib.Polynomial.choosePoly`.
* `PaperLib.Polynomial.eval_choosePoly`: pointwise evaluation `(choosePoly K n).eval x =
  Ring.choose x n` over any characteristic-zero field `K`.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley, 1994, Chapter 5, ISBN 978-0-201-55802-9, Zbl 0836.00001.
* P.-J. Cahen and J.-L. Chabert, *Integer-Valued Polynomials*, Mathematical Surveys and Monographs
  48, American Mathematical Society, 1997, `doi:10.1090/surv/048`.

## Tags

Pochhammer symbol, rising factorial, binomial polynomial, interpolation
-/

public section

open Finset
open scoped Polynomial

namespace PaperLib.Polynomial

section PochhammerPositivity

/-- The ascending Pochhammer polynomial `(ascPochhammer S n).eval x` is strictly positive for
`0 < x` in any strictly ordered semiring `S`. -/
theorem eval_ascPochhammer_pos {S : Type*} [Semiring S] [PartialOrder S] [IsStrictOrderedRing S]
    {x : S} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer S n).eval x :=
  ascPochhammer_pos n x hx

end PochhammerPositivity

section ChoosePoly

/-- Univariate binomial interpolation polynomial
`Polynomial.C ((n.factorial : K)⁻¹) * ∏ i ∈ range n, (Polynomial.X - Polynomial.C (i : K))`
whose evaluation at `x : K` equals `Ring.choose x n` when `[CharZero K]`. -/
noncomputable def choosePoly (K : Type*) [Field K] (n : ℕ) : _root_.Polynomial K :=
  _root_.Polynomial.C ((n.factorial : K)⁻¹) *
    ∏ i ∈ range n, (_root_.Polynomial.X - _root_.Polynomial.C (i : K))

/-- Definitional unfolding of `PaperLib.Polynomial.choosePoly`. -/
theorem choosePoly_def (K : Type*) [Field K] (n : ℕ) :
    choosePoly K n =
      _root_.Polynomial.C ((n.factorial : K)⁻¹) *
        ∏ i ∈ range n, (_root_.Polynomial.X - _root_.Polynomial.C (i : K)) := by
  rw [choosePoly]

/-- At `n = 0`, `PaperLib.Polynomial.choosePoly K 0 = 1`. -/
@[simp]
theorem choosePoly_zero (K : Type*) [Field K] : choosePoly K 0 = 1 := by
  simp [choosePoly]

/-- Evaluating `PaperLib.Polynomial.choosePoly K n` at `x : K` yields `Ring.choose x n` over any
characteristic-zero field `K`. -/
theorem eval_choosePoly {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (choosePoly K n).eval x = Ring.choose x n := by
  rw [choosePoly, Ring.choose_eq_smul, smul_eq_mul, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_prod]
  congr 1
  have hsmeval : (descPochhammer ℤ n).smeval x = ∏ i ∈ range n, (x - (i : K)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, prod_range_succ, ← ih]
      simp [_root_.Polynomial.smeval_mul, _root_.Polynomial.smeval_sub, _root_.Polynomial.smeval_X,
        _root_.Polynomial.smeval_natCast]
  rw [hsmeval]
  exact prod_congr rfl fun i _ ↦ by simp

end ChoosePoly

section Witnesses

example : (choosePoly ℚ 2).eval (5 : ℚ) = 10 := by
  rw [choosePoly_def, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_prod, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

example : (choosePoly ℚ 3).eval (2 : ℚ) = 0 := by
  rw [choosePoly_def, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_prod]
  simp [Finset.prod_range_succ]

example : 0 < (ascPochhammer ℚ 3).eval (1 / 2 : ℚ) :=
  eval_ascPochhammer_pos (by norm_num) 3

end Witnesses

end PaperLib.Polynomial
