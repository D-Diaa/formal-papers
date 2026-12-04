/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Finite-Index Telescoping Sums, Faulhaber Identities, and Power-Sum Bounds

This module establishes finite-index forward and backward telescoping difference sums over
`Fin m` in additive commutative groups (extending `TauCeti.Algebra.BigOperators.Fin`),
denominator-free shifted, unshifted, and odd-square Faulhaber polynomial identities up to degree
`3` over associative and non-associative semirings and rings (reusing
`TauCeti.Algebra.BigOperators.Intervals`), exact rational closed forms over arbitrary division
rings of characteristic zero, and monomial drift upper bounds together with sharpness witnesses over
strictly ordered fields.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Fin.sum_fin_sub_eq`, `PaperLib.Fin.sum_fin_sub_eq'`: forward and backward telescoping
  difference sums on `Fin m` in any additive commutative group.
* `PaperLib.Fin.two_mul_sum_fin_val_add_one`, `PaperLib.Fin.six_mul_sum_fin_val_add_one_sq`,
  `PaperLib.Fin.four_mul_sum_fin_val_add_one_cube`: shifted denominator-free Faulhaber polynomial
  identities for `∑ i : Fin m, ((i.val : R) + 1) ^ p` (`p = 1, 2, 3`) in non-associative and
  associative semirings.
* `PaperLib.Fin.two_mul_sum_fin_val`, `PaperLib.Fin.six_mul_sum_fin_val_sq`,
  `PaperLib.Fin.three_mul_sum_fin_two_mul_val_add_one_sq`,
  `PaperLib.Fin.four_mul_sum_fin_val_cube`: unshifted and odd-square denominator-free Faulhaber
  polynomial identities in non-associative and associative rings.
* `PaperLib.Fin.sum_fin_val_eq`, `PaperLib.Fin.sum_fin_val_add_one_eq`,
  `PaperLib.Fin.sum_fin_val_sq_eq`, `PaperLib.Fin.sum_fin_val_add_half_sq_eq`,
  `PaperLib.Fin.sum_fin_val_add_one_sq_eq`, `PaperLib.Fin.sum_fin_val_cube_eq`,
  `PaperLib.Fin.sum_fin_val_add_one_cube_eq`: exact closed forms for unshifted, half-shifted, and
  unit-shifted power sums over any division ring of characteristic zero.
* `PaperLib.Fin.sum_fin_val_le_sq_div_two`, `PaperLib.Fin.half_sq_sub_add_le_sq`,
  `PaperLib.Fin.sum_fin_val_sq_le_cube_div_three`, `PaperLib.Fin.sum_fin_val_sq_le_cube_div_two`,
  `PaperLib.Fin.sum_fin_val_add_half_sq_le_cube_div_three`,
  `PaperLib.Fin.sum_fin_val_add_half_sq_le_cube_div_two`,
  `PaperLib.Fin.sum_fin_val_add_one_sq_le`,
  `PaperLib.Fin.gt_five_eighths_sum_fin_one_val_add_one_sq`: monomial upper bounds over strictly
  ordered fields and sharpness of `2 ≤ m` for the `(5 / 8) * m ^ 3` unit-shifted quadratic bound.

## References

* [D. E. Knuth, *The Art of Computer Programming*, Vol. 1: Fundamental Algorithms][knuth1997]
  (1997), 3rd ed., Addison-Wesley, Reading, MA, Sections 1.2.1 & 1.2.3, ISBN 0-201-89683-4,
  Zbl 0895.68055.
* [G. Orosi, *A simple derivation of Faulhaber's formula*][orosi2018faulhaber] (2018),
  Appl. Math. E-Notes **18**, 124–126, Section 2, Zbl 1411.41023.
* [N. Bourbaki, *Algebra. I. Chapters 1-3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. I, Sections 1–2 & 8, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

Fin, telescoping sum, Faulhaber identity, power sum, drift bound
-/

public section

namespace PaperLib.Fin

private lemma mul_ofNat_eq {R : Type*} [NonAssocSemiring R] (n : ℕ) [n.AtLeastTwo] (x : R) :
    x * (OfNat.ofNat n : R) = (OfNat.ofNat n : R) * x := by
  change x * (n : R) = (n : R) * x
  exact (Nat.cast_commute n x).symm.eq

section TelescopingSums

variable {G : Type*} [AddCommGroup G]

/-- In any additive commutative group $G$, for every $\varphi : \mathbb{N} \to G$ and
$m \in \mathbb{N}$, the forward telescoping sum over $\mathrm{Fin}\,m$ satisfies
$\sum_{i=0}^{m-1} (\varphi(i + 1) - \varphi(i)) = \varphi(m) - \varphi(0)$. -/
theorem sum_fin_sub_eq (φ : ℕ → G) (m : ℕ) :
    ∑ i : Fin m, (φ (i.val + 1) - φ i.val) = φ m - φ 0 := by
  simpa only [_root_.Fin.val_succ, _root_.Fin.val_castSucc, _root_.Fin.val_last,
      _root_.Fin.val_zero] using
    _root_.Fin.sum_univ_succ_sub_castSucc (fun j : Fin (m + 1) ↦ φ j.val)

/-- In any additive commutative group $G$, for every $\varphi : \mathbb{N} \to G$ and
$m \in \mathbb{N}$, the backward telescoping sum over $\mathrm{Fin}\,m$ satisfies
$\sum_{i=0}^{m-1} (\varphi(i) - \varphi(i + 1)) = \varphi(0) - \varphi(m)$. -/
theorem sum_fin_sub_eq' (φ : ℕ → G) (m : ℕ) :
    ∑ i : Fin m, (φ i.val - φ (i.val + 1)) = φ 0 - φ m := by
  simpa only [_root_.Fin.val_succ, _root_.Fin.val_castSucc, _root_.Fin.val_last,
      _root_.Fin.val_zero] using
    _root_.Fin.sum_univ_castSucc_sub_succ (fun j : Fin (m + 1) ↦ φ j.val)

end TelescopingSums

section FaulhaberSemiringIdentities

private lemma mul_sum_fin_nat_eq_of_succ (c : ℕ) (f F : ℕ → ℕ) (h0 : F 0 = 0)
    (hstep : ∀ n, F n + c * f n = F (n + 1)) (m : ℕ) :
    c * (∑ i : Fin m, f i.val) = F m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [_root_.Fin.sum_univ_castSucc, mul_add, _root_.Fin.val_last]
    simpa only [_root_.Fin.val_castSucc, ih] using hstep m

/-- In any non-associative semiring $R$, for every $m \in \mathbb{N}$,
$2 \sum_{i=0}^{m-1} (i + 1) = m(m + 1)$. -/
theorem two_mul_sum_fin_val_add_one {R : Type*} [NonAssocSemiring R] (m : ℕ) :
    2 * (∑ i : Fin m, ((i.val : R) + 1)) = (m : R) * ((m : R) + 1) := by
  have hnat : 2 * (∑ i : Fin m, (i.val + 1)) = m * (m + 1) := by
    refine mul_sum_fin_nat_eq_of_succ 2 (fun n ↦ n + 1) (fun n ↦ n * (n + 1)) rfl (fun n ↦ ?_) m
    ring
  have h := congrArg (Nat.cast : ℕ → R) hnat
  push_cast at h
  exact h

/-- In any semiring $R$, for every $m \in \mathbb{N}$,
$6 \sum_{i=0}^{m-1} (i + 1)^2 = m(m + 1)(2m + 1)$. -/
theorem six_mul_sum_fin_val_add_one_sq {R : Type*} [Semiring R] (m : ℕ) :
    6 * (∑ i : Fin m, ((i.val : R) + 1) ^ 2) =
      (m : R) * ((m : R) + 1) * (2 * (m : R) + 1) := by
  have hnat : 6 * (∑ i : Fin m, (i.val + 1) ^ 2) = m * (m + 1) * (2 * m + 1) := by
    refine mul_sum_fin_nat_eq_of_succ 6 (fun n ↦ (n + 1) ^ 2)
      (fun n ↦ n * (n + 1) * (2 * n + 1)) rfl (fun n ↦ ?_) m
    ring
  have h := congrArg (Nat.cast : ℕ → R) hnat
  push_cast at h
  exact h

/-- In any semiring $R$, for every $m \in \mathbb{N}$,
$4 \sum_{i=0}^{m-1} (i + 1)^3 = m^2 (m + 1)^2$. -/
theorem four_mul_sum_fin_val_add_one_cube {R : Type*} [Semiring R] (m : ℕ) :
    4 * (∑ i : Fin m, ((i.val : R) + 1) ^ 3) = (m : R) ^ 2 * ((m : R) + 1) ^ 2 := by
  have hnat : 4 * (∑ i : Fin m, (i.val + 1) ^ 3) = m ^ 2 * (m + 1) ^ 2 := by
    refine mul_sum_fin_nat_eq_of_succ 4 (fun n ↦ (n + 1) ^ 3)
      (fun n ↦ n ^ 2 * (n + 1) ^ 2) rfl (fun n ↦ ?_) m
    ring
  have h := congrArg (Nat.cast : ℕ → R) hnat
  push_cast at h
  exact h

end FaulhaberSemiringIdentities

section FaulhaberRingIdentities

private lemma mul_sum_fin_int_eq_of_succ (c : ℤ) (f F : ℕ → ℤ) (h0 : F 0 = 0)
    (hstep : ∀ n, F n + c * f n = F (n + 1)) (m : ℕ) :
    c * (∑ i : Fin m, f i.val) = F m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [_root_.Fin.sum_univ_castSucc, mul_add, _root_.Fin.val_last]
    simpa only [_root_.Fin.val_castSucc, ih] using hstep m

/-- In any non-associative ring $R$, for every $m \in \mathbb{N}$,
$2 \sum_{i=0}^{m-1} i = m(m - 1)$. -/
theorem two_mul_sum_fin_val {R : Type*} [NonAssocRing R] (m : ℕ) :
    2 * (∑ i : Fin m, (i.val : R)) = (m : R) * ((m : R) - 1) := by
  rw [two_mul, ← mul_two, _root_.Fin.sum_univ_eq_sum_range (fun n ↦ (n : R)) m]
  exact Finset.sum_range_natCast_mul_two m

/-- In any ring $R$, for every $m \in \mathbb{N}$,
$6 \sum_{i=0}^{m-1} i^2 = m(m - 1)(2m - 1)$. -/
theorem six_mul_sum_fin_val_sq {R : Type*} [Ring R] (m : ℕ) :
    6 * (∑ i : Fin m, (i.val : R) ^ 2) = (m : R) * ((m : R) - 1) * (2 * (m : R) - 1) := by
  rw [← mul_ofNat_eq 6 _, _root_.Fin.sum_univ_eq_sum_range (fun n ↦ (n : R) ^ 2) m]
  exact Finset.sum_range_natCast_sq_mul_six m

/-- In any ring $R$, for every $m \in \mathbb{N}$,
$3 \sum_{i=0}^{m-1} (2i + 1)^2 = m(4m^2 - 1)$. -/
theorem three_mul_sum_fin_two_mul_val_add_one_sq {R : Type*} [Ring R] (m : ℕ) :
    3 * (∑ i : Fin m, (2 * (i.val : R) + 1) ^ 2) = (m : R) * (4 * (m : R) ^ 2 - 1) := by
  have hint : 3 * (∑ i : Fin m, (2 * (i.val : ℤ) + 1) ^ 2) =
      (m : ℤ) * (4 * (m : ℤ) ^ 2 - 1) := by
    refine mul_sum_fin_int_eq_of_succ 3 (fun n ↦ (2 * (n : ℤ) + 1) ^ 2)
      (fun n ↦ (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1)) (by simp) (fun n ↦ ?_) m
    push_cast
    ring
  have h := congrArg (Int.cast : ℤ → R) hint
  push_cast at h
  exact h

/-- In any ring $R$, for every $m \in \mathbb{N}$,
$4 \sum_{i=0}^{m-1} i^3 = m^2 (m - 1)^2$. -/
theorem four_mul_sum_fin_val_cube {R : Type*} [Ring R] (m : ℕ) :
    4 * (∑ i : Fin m, (i.val : R) ^ 3) = (m : R) ^ 2 * ((m : R) - 1) ^ 2 := by
  have hint : 4 * (∑ i : Fin m, (i.val : ℤ) ^ 3) =
      (m : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 2 := by
    refine mul_sum_fin_int_eq_of_succ 4 (fun n ↦ (n : ℤ) ^ 3)
      (fun n ↦ (n : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2) (by simp) (fun n ↦ ?_) m
    push_cast
    ring
  have h := congrArg (Int.cast : ℤ → R) hint
  push_cast at h
  exact h

end FaulhaberRingIdentities

section CharZeroDivisionRingClosedForms

variable {K : Type*} [DivisionRing K] [CharZero K]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} i = \frac{m(m - 1)}{2}$. -/
theorem sum_fin_val_eq (m : ℕ) :
    (∑ i : Fin m, (i.val : K)) = (m : K) * ((m : K) - 1) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : K) ≠ 0), mul_ofNat_eq 2 _, two_mul_sum_fin_val]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} (i + 1) = \frac{m(m + 1)}{2}$. -/
theorem sum_fin_val_add_one_eq (m : ℕ) :
    (∑ i : Fin m, ((i.val : K) + 1)) = (m : K) * ((m : K) + 1) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : K) ≠ 0), mul_ofNat_eq 2 _, two_mul_sum_fin_val_add_one]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} i^2 = \frac{m(m - 1)(2m - 1)}{6}$. -/
theorem sum_fin_val_sq_eq (m : ℕ) :
    (∑ i : Fin m, (i.val : K) ^ 2) = (m : K) * ((m : K) - 1) * (2 * (m : K) - 1) / 6 := by
  rw [eq_div_iff (by norm_num : (6 : K) ≠ 0), mul_ofNat_eq 6 _, six_mul_sum_fin_val_sq]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$, the
half-shifted quadratic sum satisfies
$\sum_{i=0}^{m-1} \bigl(i + \frac{1}{2}\bigr)^2 = \frac{m(4m^2 - 1)}{12}$. -/
theorem sum_fin_val_add_half_sq_eq (m : ℕ) :
    (∑ i : Fin m, ((i.val : K) + 1 / 2) ^ 2) = (m : K) * (4 * (m : K) ^ 2 - 1) / 12 := by
  rw [eq_div_iff (by norm_num : (12 : K) ≠ 0), mul_ofNat_eq 12 _,
    ← three_mul_sum_fin_two_mul_val_add_one_sq, show (12 : K) = 3 * 4 by norm_num, mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhalf : (2 : K) * ((i.val : K) + 1 / 2) = 2 * (i.val : K) + 1 := by
    rw [mul_add, mul_one_div_cancel (by norm_num : (2 : K) ≠ 0)]
  set x : K := (i.val : K) + 1 / 2
  calc
    (4 : K) * x ^ 2 = ((2 : K) * 2) * (x * x) := by rw [show (4 : K) = 2 * 2 by norm_num, sq]
    _ = (2 : K) * (2 * x * x) := by rw [mul_assoc (2 : K) 2, mul_assoc 2 x x]
    _ = (2 : K) * (x * 2 * x) := by rw [mul_ofNat_eq 2 x]
    _ = ((2 : K) * x) * ((2 : K) * x) := by rw [mul_assoc x 2 x, ← mul_assoc (2 : K) x]
    _ = (2 * (i.val : K) + 1) ^ 2 := by rw [hhalf, sq]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} (i + 1)^2 = \frac{m(m + 1)(2m + 1)}{6}$. -/
theorem sum_fin_val_add_one_sq_eq (m : ℕ) :
    (∑ i : Fin m, ((i.val : K) + 1) ^ 2) =
      (m : K) * ((m : K) + 1) * (2 * (m : K) + 1) / 6 := by
  rw [eq_div_iff (by norm_num : (6 : K) ≠ 0), mul_ofNat_eq 6 _, six_mul_sum_fin_val_add_one_sq]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} i^3 = \frac{m^2 (m - 1)^2}{4}$. -/
theorem sum_fin_val_cube_eq (m : ℕ) :
    (∑ i : Fin m, (i.val : K) ^ 3) = (m : K) ^ 2 * ((m : K) - 1) ^ 2 / 4 := by
  rw [eq_div_iff (by norm_num : (4 : K) ≠ 0), mul_ofNat_eq 4 _, four_mul_sum_fin_val_cube]

/-- Over any division ring $K$ of characteristic zero, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} (i + 1)^3 = \frac{m^2 (m + 1)^2}{4}$. -/
theorem sum_fin_val_add_one_cube_eq (m : ℕ) :
    (∑ i : Fin m, ((i.val : K) + 1) ^ 3) = (m : K) ^ 2 * ((m : K) + 1) ^ 2 / 4 := by
  rw [eq_div_iff (by norm_num : (4 : K) ≠ 0), mul_ofNat_eq 4 _, four_mul_sum_fin_val_add_one_cube]

end CharZeroDivisionRingClosedForms

section OrderedFieldPowerSumBounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- In any strictly ordered field $K$, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} i \le \frac{m^2}{2}$. -/
theorem sum_fin_val_le_sq_div_two (m : ℕ) :
    (∑ i : Fin m, (i.val : K)) ≤ (m : K) ^ 2 / 2 := by
  rw [sum_fin_val_eq]
  linarith [Nat.cast_nonneg (α := K) m]

/-- In any strictly ordered field $K$, for every $m \in \mathbb{N}$,
$\frac{m^2 - m}{2} + m \le m^2$. -/
theorem half_sq_sub_add_le_sq (m : ℕ) :
    ((m : K) ^ 2 - (m : K)) / 2 + (m : K) ≤ (m : K) ^ 2 := by
  rcases m with _ | m
  · simp
  · push_cast
    nlinarith [Nat.cast_nonneg (α := K) m]

/-- In any strictly ordered field $K$, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} i^2 \le \frac{m^3}{3}$. -/
theorem sum_fin_val_sq_le_cube_div_three (m : ℕ) :
    (∑ i : Fin m, (i.val : K) ^ 2) ≤ (m : K) ^ 3 / 3 := by
  rw [sum_fin_val_sq_eq]
  rcases m with _ | m
  · simp
  · push_cast
    nlinarith [Nat.cast_nonneg (α := K) m]

/-- In any strictly ordered field $K$, for every $m \in \mathbb{N}$,
$\sum_{i=0}^{m-1} i^2 \le \frac{m^3}{2}$. -/
theorem sum_fin_val_sq_le_cube_div_two (m : ℕ) :
    (∑ i : Fin m, (i.val : K) ^ 2) ≤ (m : K) ^ 3 / 2 := by
  refine (sum_fin_val_sq_le_cube_div_three m).trans ?_
  linarith [pow_nonneg (Nat.cast_nonneg (α := K) m) 3]

/-- In any strictly ordered field $K$, for every $m \in \mathbb{N}$, the half-shifted quadratic sum
satisfies $\sum_{i=0}^{m-1} \bigl(i + \frac{1}{2}\bigr)^2 \le \frac{m^3}{3}$. -/
theorem sum_fin_val_add_half_sq_le_cube_div_three (m : ℕ) :
    (∑ i : Fin m, ((i.val : K) + 1 / 2) ^ 2) ≤ (m : K) ^ 3 / 3 := by
  rw [sum_fin_val_add_half_sq_eq]
  linarith [Nat.cast_nonneg (α := K) m]

/-- In any strictly ordered field $K$, for every $m \in \mathbb{N}$, the half-shifted quadratic sum
satisfies $\sum_{i=0}^{m-1} \bigl(i + \frac{1}{2}\bigr)^2 \le \frac{m^3}{2}$. -/
theorem sum_fin_val_add_half_sq_le_cube_div_two (m : ℕ) :
    (∑ i : Fin m, ((i.val : K) + 1 / 2) ^ 2) ≤ (m : K) ^ 3 / 2 := by
  refine (sum_fin_val_add_half_sq_le_cube_div_three m).trans ?_
  linarith [pow_nonneg (Nat.cast_nonneg (α := K) m) 3]

/-- In any strictly ordered field $K$, for every natural number $m \ge 2$, the unit-shifted
quadratic sum satisfies $\sum_{i=0}^{m-1} (i + 1)^2 \le \frac{5}{8} m^3$. -/
theorem sum_fin_val_add_one_sq_le {m : ℕ} (hm : 2 ≤ m) :
    (∑ i : Fin m, ((i.val : K) + 1) ^ 2) ≤ (5 / 8) * (m : K) ^ 3 := by
  rw [sum_fin_val_add_one_sq_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  push_cast
  have hk : (0 : K) ≤ (k : K) := Nat.cast_nonneg k
  linarith [sq_nonneg (k : K), pow_nonneg hk 3]

/-- Sharpness witness at $m = 1$ in any strictly ordered field $K$:
$\frac{5}{8} \cdot 1^3 < \sum_{i=0}^{0} (i + 1)^2$, showing that the hypothesis $2 \le m$ in
`PaperLib.Fin.sum_fin_val_add_one_sq_le` cannot be relaxed to $1 \le m$. -/
theorem gt_five_eighths_sum_fin_one_val_add_one_sq :
    (5 / 8 : K) * (1 : K) ^ 3 < ∑ i : Fin 1, ((i.val : K) + 1) ^ 2 := by
  rw [sum_fin_val_add_one_sq_eq]
  norm_num

end OrderedFieldPowerSumBounds

section Examples

-- Empty sum (`m = 0`) and exact tightness at `m = 2` for the `5 / 8` unit-shifted quadratic bound.
example : (∑ i : Fin 0, ((i.val : ℚ) + 1) ^ 2) = 0 := by
  rw [sum_fin_val_add_one_sq_eq]
  norm_num

example : (∑ i : Fin 2, ((i.val : ℚ) + 1) ^ 2) = (5 / 8 : ℚ) * (2 : ℚ) ^ 3 := by
  rw [sum_fin_val_add_one_sq_eq]
  norm_num

-- Non-trivial telescoping sum and odd-square Faulhaber identity over `ℤ`.
example : ∑ i : Fin 4, ((((i.val + 1 : ℕ) : ℤ) ^ 2) - ((i.val : ℤ) ^ 2)) = 16 := by
  exact (sum_fin_sub_eq (fun n : ℕ ↦ (n : ℤ) ^ 2) 4).trans (by norm_num)

example : 3 * (∑ i : Fin 3, (2 * (i.val : ℤ) + 1) ^ 2) = 105 :=
  (three_mul_sum_fin_two_mul_val_add_one_sq 3).trans (by norm_num)

end Examples

end PaperLib.Fin
