module

public import PaperLib.Computability.Primrec.ArithmeticTerm.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Generalized Geometric Progressions and Matiyasevich's Recurrence

This module develops generalized power-weighted geometric progressions
`PaperLib.ArithmeticTerm.geomProgSum r q t = ∑ j ∈ Finset.range (t + 1), (j : R) ^ r * q ^ j`
of order `r : ℕ` together with their formal integer polynomials
`PaperLib.ArithmeticTerm.geomProgPoly r t : Polynomial ℤ`, establishes Matiyasevich's
formal-derivative identity, the `(q - 1)` algebraic recurrence, and explicit closed-form formulas
for orders `r ∈ {0, 1, 2}`, and constructs divisor-positive, underflow-free Mazzanti arithmetic
terms (`PaperLib.Nat.ArithTerm.geomProg`) and integer-parameter arithmetic terms
(`PaperLib.Int.ArithTerm.geomProg`) representing `(q, t) ↦ geomProgSum r q t` for every fixed
order `r : ℕ` on `{q > 1}`.

## Main declarations

- `PaperLib.ArithmeticTerm.geomProgSum`, `PaperLib.ArithmeticTerm.geomProgSum_def`,
  `PaperLib.ArithmeticTerm.geomProgSum_zero_right`,
  `PaperLib.ArithmeticTerm.geomProgSum_succ_right`,
  `PaperLib.ArithmeticTerm.geomProgSum_zero_left`,
  `PaperLib.ArithmeticTerm.map_geomProgSum`, `PaperLib.Int.ofNat_geomProgSum`,
  `PaperLib.Int.geomProgSum_nonneg`: generalized geometric progressions over commutative semirings,
  boundary values, ring-homomorphism transport, and integer casts and nonnegativity.
- `PaperLib.ArithmeticTerm.geomProgPoly`, `PaperLib.ArithmeticTerm.geomProgPoly_def`,
  `PaperLib.ArithmeticTerm.eval_geomProgPoly`, `PaperLib.ArithmeticTerm.aeval_geomProgPoly`,
  `PaperLib.ArithmeticTerm.derivative_geomProgPoly`: formal integer polynomial
  `∑ j ∈ Finset.range (t + 1), j ^ r * X ^ j`, evaluation bridges, and formal derivative expansion.
- `PaperLib.ArithmeticTerm.geomProgPoly_succ_eq_derivative_sub`,
  `PaperLib.ArithmeticTerm.geomProgSum_succ_eq_aeval_derivative_sub`,
  `PaperLib.Int.geomProgSum_succ_eq_eval_derivative_sub`: Matiyasevich's formal-derivative
  recurrence for `G_{r + 1}(q, t)` in `Polynomial ℤ`, arbitrary commutative rings, and `ℤ`.
- `PaperLib.ArithmeticTerm.sub_one_mul_geomProgSum`, `PaperLib.Nat.sub_one_mul_geomProgSum_add`:
  algebraic `(q - 1)` recurrence for `geomProgSum r q t` (`1 ≤ r`) over commutative rings and
  subtraction-free over `ℕ` (`1 ≤ q`).
- `PaperLib.ArithmeticTerm.sub_one_mul_geomProgSum_zero`,
  `PaperLib.ArithmeticTerm.sub_one_sq_mul_geomProgSum_one`,
  `PaperLib.ArithmeticTerm.sub_one_cube_mul_geomProgSum_two`,
  `PaperLib.Int.sub_one_dvd_pow_add_one_sub_one`,
  `PaperLib.Int.sub_one_sq_dvd_geomProgSum_one_num`,
  `PaperLib.Int.sub_one_cube_dvd_geomProgSum_two_num`,
  `PaperLib.Int.geomProgSum_zero_eq_ediv`, `PaperLib.Int.geomProgSum_one_eq_ediv`,
  `PaperLib.Int.geomProgSum_two_eq_ediv`, `PaperLib.ArithmeticTerm.geomProgSum_zero_eq_div`,
  `PaperLib.ArithmeticTerm.geomProgSum_one_eq_div`,
  `PaperLib.ArithmeticTerm.geomProgSum_two_eq_div`: closed-form polynomial product identities,
  exact integer divisibility and Euclidean quotient formulas for `1 < q`, and field quotient
  formulas for `q ≠ 1` at orders `r = 0, 1, 2`.
- `PaperLib.Nat.ArithTerm.geomProg`, `PaperLib.Nat.ArithTerm.geomProg_zero`,
  `PaperLib.Nat.ArithTerm.geomProg_succ`, `PaperLib.Nat.ArithTerm.eval_geomProg`,
  `PaperLib.Nat.ArithTerm.wellDefinedAt_geomProg`, `PaperLib.Nat.ArithTerm.noUnderflowAt_geomProg`,
  `PaperLib.Nat.ArithTerm.not_wellDefinedAt_geomProg_of_eval_le_one`,
  `PaperLib.Int.ArithTerm.geomProg`, `PaperLib.Int.ArithTerm.geomProg_def`,
  `PaperLib.Int.ArithTerm.eval_geomProg`, `PaperLib.Int.ArithTerm.wellDefinedAt_geomProg`:
  arithmetic-term representability of `geomProgSum r` for every fixed `r : ℕ` over `ℕ` and `ℤ`,
  together with sharpness at `q ≤ 1`.

## References

- Yu. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, Cambridge, MA, 1993,
  `ISBN 0-262-13295-8`, `Zbl 0790.03008`.
- S. Mazzanti, *Plain Bases for Classes of Primitive Recursive Functions*, Math. Logic Quart.
  **48** (2002), no. 1, 93–104, `doi:10.1002/1521-3870(200201)48:1<93::aid-malq93>3.0.co;2-8`.
- S. S. Marchenkov, *Superpositions of elementary arithmetic functions*, J. Appl. Ind. Math.
  (2007), `doi:10.1134/s1990478907030106`.
- H. E. Rose, *Subrecursion: Functions and Hierarchies*, Oxford Logic Guides, Clarendon Press,
  Oxford, 1984.

## Tags

generalized geometric progression, Matiyasevich recurrence, arithmetic terms, Mazzanti bases
-/

public section

namespace PaperLib

namespace ArithmeticTerm

/-! ### Generalized Geometric Progressions and Formal Polynomials -/

/-- The generalized geometric progression of order `r` with ratio `q` up to degree `t` in a
commutative semiring `R`, defined by `∑ j ∈ Finset.range (t + 1), (j : R) ^ r * q ^ j`
(with `(0 : R) ^ 0 = 1` at `j = 0, r = 0`). -/
def geomProgSum {R : Type*} [CommSemiring R] (r : ℕ) (q : R) (t : ℕ) : R :=
  ∑ j ∈ Finset.range (t + 1), (j : R) ^ r * q ^ j

/-- Definitional unfolding of `PaperLib.ArithmeticTerm.geomProgSum`. -/
theorem geomProgSum_def {R : Type*} [CommSemiring R] (r : ℕ) (q : R) (t : ℕ) :
    geomProgSum r q t = ∑ j ∈ Finset.range (t + 1), (j : R) ^ r * q ^ j := by rfl

/-- At `t = 0`, `geomProgSum r q 0` reduces to the `j = 0` term `(0 : R) ^ r` (equal to `1` for
`r = 0` and `0` for `1 ≤ r`). -/
@[simp, grind =] theorem geomProgSum_zero_right {R : Type*} [CommSemiring R] (r : ℕ) (q : R) :
    geomProgSum r q 0 = (0 : R) ^ r := by
  simp [geomProgSum]

/-- Recurrence in the upper summation bound `t` for `geomProgSum`. -/
theorem geomProgSum_succ_right {R : Type*} [CommSemiring R] (r : ℕ) (q : R) (t : ℕ) :
    geomProgSum r q (t + 1) = geomProgSum r q t + ((t + 1 : ℕ) : R) ^ r * q ^ (t + 1) := by
  rw [geomProgSum_def, Finset.sum_range_succ, ← geomProgSum_def]

/-- At order `r = 0`, `geomProgSum 0 q t` is the standard geometric sum
`∑ j ∈ Finset.range (t + 1), q ^ j`. -/
@[simp, grind =] theorem geomProgSum_zero_left {R : Type*} [CommSemiring R] (q : R) (t : ℕ) :
    geomProgSum 0 q t = ∑ j ∈ Finset.range (t + 1), q ^ j := by
  simp [geomProgSum]

/-- Ring homomorphisms preserve `geomProgSum`. -/
theorem map_geomProgSum {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (r : ℕ)
    (q : R) (t : ℕ) :
    f (geomProgSum r q t) = geomProgSum r (f q) t := by
  simp [geomProgSum]

end ArithmeticTerm

namespace Int

open ArithmeticTerm

/-- Casting `geomProgSum r q t` from `ℕ` to `ℤ` agrees with `geomProgSum r (q : ℤ) t`. -/
theorem ofNat_geomProgSum (r q t : ℕ) :
    ((geomProgSum r q t : ℕ) : ℤ) = geomProgSum r (q : ℤ) t := by
  simpa using map_geomProgSum (_root_.Nat.castRingHom ℤ) r q t

/-- Whenever `0 ≤ q`, the integer generalized geometric progression `geomProgSum r q t` is
nonnegative. -/
theorem geomProgSum_nonneg (r : ℕ) {q : ℤ} (hq : 0 ≤ q) (t : ℕ) :
    0 ≤ geomProgSum r q t := by
  rw [geomProgSum_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (_root_.Int.natCast_nonneg j) r) (pow_nonneg hq j)

end Int

namespace ArithmeticTerm

/-- The formal integer polynomial `∑ j ∈ Finset.range (t + 1), C ((j : ℤ) ^ r) * X ^ j` in
`Polynomial ℤ` associated with the generalized geometric progression of order `r`. -/
noncomputable def geomProgPoly (r t : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (t + 1), Polynomial.C ((j : ℤ) ^ r) * Polynomial.X ^ j

/-- Definitional unfolding of `PaperLib.ArithmeticTerm.geomProgPoly`. -/
theorem geomProgPoly_def (r t : ℕ) :
    geomProgPoly r t =
      ∑ j ∈ Finset.range (t + 1), Polynomial.C ((j : ℤ) ^ r) * Polynomial.X ^ j := by rfl

/-- Evaluating `geomProgPoly r t` at `q : ℤ` yields `geomProgSum r q t`. -/
@[simp, grind =] theorem eval_geomProgPoly (r t : ℕ) (q : ℤ) :
    (geomProgPoly r t).eval q = geomProgSum r q t := by
  rw [← Polynomial.coe_evalRingHom, geomProgPoly_def, map_sum]
  simp [geomProgSum]

/-- Evaluating `geomProgPoly r t` via `Polynomial.aeval` at `q : R` in any commutative ring `R`
yields `geomProgSum r q t`. -/
@[simp, grind =] theorem aeval_geomProgPoly {R : Type*} [CommRing R] (r t : ℕ) (q : R) :
    Polynomial.aeval q (geomProgPoly r t) = geomProgSum r q t := by
  simp [geomProgPoly, geomProgSum, map_sum]

/-- Formal derivative of `geomProgPoly r t` in `Polynomial ℤ`, re-indexed over `Finset.range t` as
`∑ i ∈ Finset.range t, C (((i + 1 : ℕ) : ℤ) ^ (r + 1)) * X ^ i`. -/
theorem derivative_geomProgPoly (r t : ℕ) :
    Polynomial.derivative (geomProgPoly r t) =
      ∑ i ∈ Finset.range t, Polynomial.C (((i + 1 : ℕ) : ℤ) ^ (r + 1)) * Polynomial.X ^ i := by
  induction t with
  | zero => simp [geomProgPoly]
  | succ m ih =>
    rw [geomProgPoly_def, Finset.sum_range_succ, ← geomProgPoly_def, map_add, ih,
      Polynomial.derivative_C_mul_X_pow, Finset.sum_range_succ]
    simp [pow_succ]

/-! ### Part (a): Matiyasevich's Formal Derivative Identity -/

/-- Matiyasevich's formal-derivative recurrence in `Polynomial ℤ`: for all `r, t : ℕ`,
`geomProgPoly (r + 1) t` equals `derivative (geomProgPoly r (t + 1))` minus
`∑ j ∈ Finset.range (r + 1), C ((r + 1).choose j : ℤ) * geomProgPoly j t`. -/
theorem geomProgPoly_succ_eq_derivative_sub (r t : ℕ) :
    geomProgPoly (r + 1) t =
      Polynomial.derivative (geomProgPoly r (t + 1)) -
        ∑ j ∈ Finset.range (r + 1), Polynomial.C ((r + 1).choose j : ℤ) * geomProgPoly j t := by
  have hderiv :
      Polynomial.derivative (geomProgPoly r (t + 1)) =
        (∑ j ∈ Finset.range (r + 1), Polynomial.C ((r + 1).choose j : ℤ) * geomProgPoly j t) +
          geomProgPoly (r + 1) t := by
    rw [derivative_geomProgPoly]
    have hbinom : ∀ i : ℕ,
        Polynomial.C (((i + 1 : ℕ) : ℤ) ^ (r + 1)) * Polynomial.X ^ i =
          ∑ j ∈ Finset.range (r + 1 + 1),
            Polynomial.C ((r + 1).choose j : ℤ) *
              (Polynomial.C ((i : ℤ) ^ j) * Polynomial.X ^ i) := by
      intro i
      have hexp : (((i + 1 : ℕ) : ℤ) ^ (r + 1)) =
          ∑ j ∈ Finset.range (r + 1 + 1), ((r + 1).choose j : ℤ) * (i : ℤ) ^ j := by
        rw [_root_.Nat.cast_add, _root_.Nat.cast_one, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      rw [hexp, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.C_mul, mul_assoc]
    simp_rw [hbinom]
    rw [Finset.sum_comm]
    have hfactor :
        (∑ j ∈ Finset.range (r + 1 + 1),
          ∑ i ∈ Finset.range (t + 1),
            Polynomial.C ((r + 1).choose j : ℤ) *
              (Polynomial.C ((i : ℤ) ^ j) * Polynomial.X ^ i)) =
          ∑ j ∈ Finset.range (r + 1 + 1),
            Polynomial.C ((r + 1).choose j : ℤ) * geomProgPoly j t := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← geomProgPoly_def]
    rw [hfactor, Finset.sum_range_succ, _root_.Nat.choose_self, _root_.Nat.cast_one, map_one,
      one_mul]
  rw [hderiv, add_sub_cancel_left]

/-- Matiyasevich's formal-derivative recurrence evaluated at `q : R` in any commutative ring `R`. -/
theorem geomProgSum_succ_eq_aeval_derivative_sub {R : Type*} [CommRing R] (r : ℕ) (q : R)
    (t : ℕ) :
    geomProgSum (r + 1) q t =
      Polynomial.aeval q (Polynomial.derivative (geomProgPoly r (t + 1))) -
        ∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : R) * geomProgSum j q t := by
  have h := congrArg (Polynomial.aeval q) (geomProgPoly_succ_eq_derivative_sub r t)
  simpa [map_sub, map_sum, map_mul] using h

end ArithmeticTerm

/-- Specialization of Matiyasevich's formal-derivative recurrence to `q : ℤ` via
`Polynomial.eval`. -/
theorem Int.geomProgSum_succ_eq_eval_derivative_sub (r : ℕ) (q : ℤ) (t : ℕ) :
    ArithmeticTerm.geomProgSum (r + 1) q t =
      (Polynomial.derivative (ArithmeticTerm.geomProgPoly r (t + 1))).eval q -
        ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose j : ℤ) * ArithmeticTerm.geomProgSum j q t := by
  have h := congrArg (Polynomial.evalRingHom q)
    (ArithmeticTerm.geomProgPoly_succ_eq_derivative_sub r t)
  simpa [map_sub, map_sum, map_mul] using h

namespace ArithmeticTerm

/-! ### Part (b): Algebraic `(q - 1)` Recurrence -/

private lemma geomProgSum_add_pow_mul_pow_eq {R : Type*} [CommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (q : R) (t : ℕ) :
    geomProgSum r q t + ((t + 1 : ℕ) : R) ^ r * q ^ (t + 1) =
      q * geomProgSum r q t +
        q * ∑ k ∈ Finset.range r, (r.choose k : R) * geomProgSum k q t := by
  have hr0 : r ≠ 0 := by omega
  rw [← geomProgSum_succ_right, geomProgSum_def, Finset.sum_range_succ', _root_.Nat.cast_zero,
    zero_pow hr0, zero_mul, add_zero]
  have hterm : ∀ i : ℕ,
      ((i + 1 : ℕ) : R) ^ r * q ^ (i + 1) =
        q * ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * ((i : R) ^ k * q ^ i) := by
    intro i
    have hexp : ((i + 1 : ℕ) : R) ^ r =
        ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * (i : R) ^ k := by
      rw [_root_.Nat.cast_add, _root_.Nat.cast_one, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hexp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hfactor :
      (∑ k ∈ Finset.range (r + 1),
        ∑ i ∈ Finset.range (t + 1), (r.choose k : R) * ((i : R) ^ k * q ^ i)) =
        ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * geomProgSum k q t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← geomProgSum_def]
  rw [hfactor, Finset.sum_range_succ, _root_.Nat.choose_self, _root_.Nat.cast_one, one_mul]
  ring

/-- Algebraic `(q - 1)` recurrence for `geomProgSum r q t` in any commutative ring `R` when
`1 ≤ r`. -/
theorem sub_one_mul_geomProgSum {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (q : R) (t : ℕ) :
    (q - 1) * geomProgSum r q t =
      ((t + 1 : ℕ) : R) ^ r * q ^ (t + 1) -
        q * ∑ k ∈ Finset.range r, (r.choose k : R) * geomProgSum k q t := by
  linear_combination -(geomProgSum_add_pow_mul_pow_eq hr q t)

end ArithmeticTerm

/-- Subtraction-free algebraic recurrence for `geomProgSum r q t` over `ℕ` when `1 ≤ r` and
`1 ≤ q`. -/
theorem Nat.sub_one_mul_geomProgSum_add {r : ℕ} (hr : 1 ≤ r) {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    (q - 1) * ArithmeticTerm.geomProgSum r q t +
        q * ∑ k ∈ Finset.range r, r.choose k * ArithmeticTerm.geomProgSum k q t =
      (t + 1) ^ r * q ^ (t + 1) := by
  have hid := ArithmeticTerm.geomProgSum_add_pow_mul_pow_eq hr q t
  norm_cast at hid
  have hq_mul : (q - 1) * ArithmeticTerm.geomProgSum r q t + ArithmeticTerm.geomProgSum r q t =
      q * ArithmeticTerm.geomProgSum r q t := by
    have hq1 : q - 1 + 1 = q := _root_.Nat.sub_add_cancel hq
    calc
      (q - 1) * ArithmeticTerm.geomProgSum r q t + ArithmeticTerm.geomProgSum r q t =
          (q - 1 + 1) * ArithmeticTerm.geomProgSum r q t := by ring
      _ = q * ArithmeticTerm.geomProgSum r q t := by rw [hq1]
  omega

namespace ArithmeticTerm

/-! ### Part (c): Closed-Form Formulas for Orders `r = 0, 1, 2` -/

/-- Closed-form polynomial product identity `(q - 1) * geomProgSum 0 q t = q ^ (t + 1) - 1` in any
commutative ring. -/
theorem sub_one_mul_geomProgSum_zero {R : Type*} [CommRing R] (q : R) (t : ℕ) :
    (q - 1) * geomProgSum 0 q t = q ^ (t + 1) - 1 := by
  rw [geomProgSum_zero_left, mul_comm, geom_sum_mul]

/-- Closed-form polynomial product identity for `geomProgSum 1 q t` in any commutative ring:
`(q - 1) ^ 2 * geomProgSum 1 q t = t * q ^ (t + 2) - (t + 1) * q ^ (t + 1) + q`. -/
theorem sub_one_sq_mul_geomProgSum_one {R : Type*} [CommRing R] (q : R) (t : ℕ) :
    (q - 1) ^ 2 * geomProgSum 1 q t =
      (t : R) * q ^ (t + 2) - ((t : R) + 1) * q ^ (t + 1) + q := by
  have h1 := sub_one_mul_geomProgSum (le_refl 1) q t
  have h0 := sub_one_mul_geomProgSum_zero q t
  simp only [pow_one, _root_.Nat.cast_add, _root_.Nat.cast_one, Finset.sum_range_one,
    _root_.Nat.choose_zero_right, one_mul] at h1
  have hp : q ^ (t + 2) = q ^ (t + 1) * q := pow_succ q (t + 1)
  rw [hp]
  linear_combination (q - 1) * h1 - q * h0

/-- Closed-form polynomial product identity for `geomProgSum 2 q t` in any commutative ring:
`(q - 1) ^ 3 * geomProgSum 2 q t =
  t ^ 2 * q ^ (t + 3) - (2 * t ^ 2 + 2 * t - 1) * q ^ (t + 2) + (t + 1) ^ 2 * q ^ (t + 1) -
    q ^ 2 - q`. -/
theorem sub_one_cube_mul_geomProgSum_two {R : Type*} [CommRing R] (q : R) (t : ℕ) :
    (q - 1) ^ 3 * geomProgSum 2 q t =
      (t : R) ^ 2 * q ^ (t + 3) - (2 * (t : R) ^ 2 + 2 * (t : R) - 1) * q ^ (t + 2) +
        ((t : R) + 1) ^ 2 * q ^ (t + 1) - q ^ 2 - q := by
  have h2 := sub_one_mul_geomProgSum (by omega : 1 ≤ 2) q t
  have h1 := sub_one_sq_mul_geomProgSum_one q t
  have h0 := sub_one_mul_geomProgSum_zero q t
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [_root_.Nat.cast_add, _root_.Nat.cast_one, _root_.Nat.choose_zero_right,
    _root_.Nat.choose_one_right, _root_.Nat.cast_ofNat, one_mul] at h2
  have hp2 : q ^ (t + 2) = q ^ (t + 1) * q := pow_succ q (t + 1)
  have hp3 : q ^ (t + 3) = q ^ (t + 1) * q * q := by
    rw [show t + 3 = t + 2 + 1 by omega, pow_succ, hp2]
  rw [hp2] at h1
  rw [hp2, hp3]
  linear_combination (q - 1) ^ 2 * h2 - q * (q - 1) * h0 - 2 * q * h1

end ArithmeticTerm

namespace Int

open ArithmeticTerm

/-- Exact integer divisibility `(q - 1) ∣ q ^ (t + 1) - 1` witnessed by `geomProgSum 0 q t`. -/
theorem sub_one_dvd_pow_add_one_sub_one (q : ℤ) (t : ℕ) :
    q - 1 ∣ q ^ (t + 1) - 1 :=
  ⟨geomProgSum 0 q t, (sub_one_mul_geomProgSum_zero q t).symm⟩

/-- Exact integer divisibility `(q - 1) ^ 2 ∣ t * q ^ (t + 2) - (t + 1) * q ^ (t + 1) + q`
witnessed by `geomProgSum 1 q t`. -/
theorem sub_one_sq_dvd_geomProgSum_one_num (q : ℤ) (t : ℕ) :
    (q - 1) ^ 2 ∣ (t : ℤ) * q ^ (t + 2) - ((t : ℤ) + 1) * q ^ (t + 1) + q :=
  ⟨geomProgSum 1 q t, (sub_one_sq_mul_geomProgSum_one q t).symm⟩

/-- Exact integer divisibility of the order-`2` numerator by `(q - 1) ^ 3`, witnessed by
`geomProgSum 2 q t`. -/
theorem sub_one_cube_dvd_geomProgSum_two_num (q : ℤ) (t : ℕ) :
    (q - 1) ^ 3 ∣
      (t : ℤ) ^ 2 * q ^ (t + 3) - (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) - 1) * q ^ (t + 2) +
        ((t : ℤ) + 1) ^ 2 * q ^ (t + 1) - q ^ 2 - q :=
  ⟨geomProgSum 2 q t, (sub_one_cube_mul_geomProgSum_two q t).symm⟩

/-- Closed-form Euclidean integer quotient formula for `geomProgSum 0 q t` when `1 < q`. -/
theorem geomProgSum_zero_eq_ediv {q : ℤ} (hq : 1 < q) (t : ℕ) :
    geomProgSum 0 q t = (q ^ (t + 1) - 1) / (q - 1) := by
  have hne : q - 1 ≠ 0 := by omega
  rw [← sub_one_mul_geomProgSum_zero q t, _root_.Int.mul_ediv_cancel_left _ hne]

/-- Closed-form Euclidean integer quotient formula for `geomProgSum 1 q t` when `1 < q`. -/
theorem geomProgSum_one_eq_ediv {q : ℤ} (hq : 1 < q) (t : ℕ) :
    geomProgSum 1 q t =
      ((t : ℤ) * q ^ (t + 2) - ((t : ℤ) + 1) * q ^ (t + 1) + q) / (q - 1) ^ 2 := by
  have hne : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  rw [← sub_one_sq_mul_geomProgSum_one q t, _root_.Int.mul_ediv_cancel_left _ hne]

/-- Closed-form Euclidean integer quotient formula for `geomProgSum 2 q t` when `1 < q`. -/
theorem geomProgSum_two_eq_ediv {q : ℤ} (hq : 1 < q) (t : ℕ) :
    geomProgSum 2 q t =
      ((t : ℤ) ^ 2 * q ^ (t + 3) - (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) - 1) * q ^ (t + 2) +
        ((t : ℤ) + 1) ^ 2 * q ^ (t + 1) - q ^ 2 - q) / (q - 1) ^ 3 := by
  have hne : (q - 1) ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
  rw [← sub_one_cube_mul_geomProgSum_two q t, _root_.Int.mul_ediv_cancel_left _ hne]

end Int

namespace ArithmeticTerm

/-- Closed-form rational/field division formula for `geomProgSum 0 q t` over any field when
`q ≠ 1`. -/
theorem geomProgSum_zero_eq_div {F : Type*} [Field F] {q : F} (hq : q ≠ 1) (t : ℕ) :
    geomProgSum 0 q t = (q ^ (t + 1) - 1) / (q - 1) := by
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [eq_div_iff hne, mul_comm, sub_one_mul_geomProgSum_zero]

/-- Closed-form rational/field division formula for `geomProgSum 1 q t` over any field when
`q ≠ 1`. -/
theorem geomProgSum_one_eq_div {F : Type*} [Field F] {q : F} (hq : q ≠ 1) (t : ℕ) :
    geomProgSum 1 q t =
      ((t : F) * q ^ (t + 2) - ((t : F) + 1) * q ^ (t + 1) + q) / (q - 1) ^ 2 := by
  have hne : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq)
  rw [eq_div_iff hne, mul_comm, sub_one_sq_mul_geomProgSum_one]

/-- Closed-form rational/field division formula for `geomProgSum 2 q t` over any field when
`q ≠ 1`. -/
theorem geomProgSum_two_eq_div {F : Type*} [Field F] {q : F} (hq : q ≠ 1) (t : ℕ) :
    geomProgSum 2 q t =
      ((t : F) ^ 2 * q ^ (t + 3) - (2 * (t : F) ^ 2 + 2 * (t : F) - 1) * q ^ (t + 2) +
        ((t : F) + 1) ^ 2 * q ^ (t + 1) - q ^ 2 - q) / (q - 1) ^ 3 := by
  have hne : (q - 1) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hq)
  rw [eq_div_iff hne, mul_comm, sub_one_cube_mul_geomProgSum_two]

end ArithmeticTerm

/-! ### Part (d): Arithmetic-Term Representability for Every Fixed Order `r` -/

namespace Nat.ArithTerm

open ArithmeticTerm

/-- Mazzanti arithmetic-term combinator representing the generalized geometric progression
`G_r(q, t)` of fixed order `r : ℕ` on `{q > 1}`, defined by strong recursion on `r` via the
`(q - 1)` algebraic recurrence. -/
def geomProg (r : ℕ) {k : ℕ} (tq tt : Nat.ArithTerm k) : Nat.ArithTerm k :=
  match r with
  | 0 => div (sub (pow tq (add tt (const 1))) (const 1)) (sub tq (const 1))
  | r + 1 =>
    div
      (sub
        (mul (npow (add tt (const 1)) (r + 1)) (pow tq (add tt (const 1))))
        (mul tq (finSum fun j : Fin (r + 1) ↦
          mul (const ((r + 1).choose j.1)) (geomProg j.1 tq tt))))
      (sub tq (const 1))
termination_by r
decreasing_by exact j.isLt

/-- Unfolding of `PaperLib.Nat.ArithTerm.geomProg` at order `0`. -/
theorem geomProg_zero {k : ℕ} (tq tt : Nat.ArithTerm k) :
    geomProg 0 tq tt =
      div (sub (pow tq (add tt (const 1))) (const 1)) (sub tq (const 1)) := by
  rw [geomProg]

/-- Unfolding of `PaperLib.Nat.ArithTerm.geomProg` at successor order `r + 1`. -/
theorem geomProg_succ (r : ℕ) {k : ℕ} (tq tt : Nat.ArithTerm k) :
    geomProg (r + 1) tq tt =
      div
        (sub
          (mul (npow (add tt (const 1)) (r + 1)) (pow tq (add tt (const 1))))
          (mul tq (finSum fun j : Fin (r + 1) ↦
            mul (const ((r + 1).choose j.1)) (geomProg j.1 tq tt))))
        (sub tq (const 1)) := by
  rw [geomProg]

/-- Whenever `1 < tq.eval x`, `PaperLib.Nat.ArithTerm.geomProg r tq tt` evaluates at `x` to
`geomProgSum r (tq.eval x) (tt.eval x)`. -/
theorem eval_geomProg {k : ℕ} (r : ℕ) {tq tt : Nat.ArithTerm k} {x : Fin k → ℕ}
    (hq : 1 < tq.eval x) :
    (geomProg r tq tt).eval x = geomProgSum r (tq.eval x) (tt.eval x) := by
  induction r using _root_.Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · rw [geomProg_zero, eval_div, eval_sub, eval_pow, eval_add, eval_const, eval_sub, eval_const,
        geomProgSum_zero_left, _root_.Nat.geomSum_eq hq (tt.eval x + 1)]
    · rw [geomProg_succ, eval_div, eval_sub, eval_mul, eval_npow, eval_pow, eval_add, eval_const,
        eval_mul, eval_finSum, eval_sub, eval_const]
      have hsum :
          (∑ j : Fin (r + 1), (mul (const ((r + 1).choose j.1)) (geomProg j.1 tq tt)).eval x) =
            ∑ j ∈ Finset.range (r + 1),
              (r + 1).choose j * geomProgSum j (tq.eval x) (tt.eval x) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_mul, eval_const, ih j.1 j.isLt]
      rw [hsum]
      have hrec :=
        Nat.sub_one_mul_geomProgSum_add (_root_.Nat.le_add_left 1 r) (by omega : 1 ≤ tq.eval x)
          (tt.eval x)
      have hsub :
          (tt.eval x + 1) ^ (r + 1) * tq.eval x ^ (tt.eval x + 1) -
              tq.eval x * ∑ j ∈ Finset.range (r + 1),
                (r + 1).choose j * geomProgSum j (tq.eval x) (tt.eval x) =
            (tq.eval x - 1) * geomProgSum (r + 1) (tq.eval x) (tt.eval x) := by
        omega
      rw [hsub, _root_.Nat.mul_div_right _ (by omega : 0 < tq.eval x - 1)]

/-- Whenever `tq` and `tt` are well-defined at `x` and `1 < tq.eval x`, every division in
`PaperLib.Nat.ArithTerm.geomProg r tq tt` has a strictly positive divisor at `x`. -/
theorem wellDefinedAt_geomProg {k : ℕ} (r : ℕ) {tq tt : Nat.ArithTerm k} {x : Fin k → ℕ}
    (htq : tq.WellDefinedAt x) (htt : tt.WellDefinedAt x) (hq : 1 < tq.eval x) :
    (geomProg r tq tt).WellDefinedAt x := by
  have hden : 0 < tq.eval x - 1 := by omega
  induction r using _root_.Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · rw [geomProg_zero]
      simp only [wellDefinedAt_div, wellDefinedAt_sub, wellDefinedAt_pow, wellDefinedAt_add,
        wellDefinedAt_const, eval_sub, eval_const]
      exact ⟨⟨⟨htq, htt, trivial⟩, trivial⟩, ⟨htq, trivial⟩, hden⟩
    · rw [geomProg_succ]
      simp only [wellDefinedAt_div, wellDefinedAt_sub, wellDefinedAt_mul, wellDefinedAt_npow,
        wellDefinedAt_pow, wellDefinedAt_add, wellDefinedAt_const, wellDefinedAt_finSum, eval_sub,
        eval_const]
      refine ⟨⟨⟨.inr ⟨htt, trivial⟩, htq, htt, trivial⟩,
        htq, fun j ↦ ⟨trivial, ih j.1 j.isLt⟩⟩, ⟨htq, trivial⟩, hden⟩

/-- Whenever `tq` and `tt` have no subtraction underflow at `x` and `1 < tq.eval x`,
`PaperLib.Nat.ArithTerm.geomProg r tq tt` has no subtraction underflow at `x`. -/
theorem noUnderflowAt_geomProg {k : ℕ} (r : ℕ) {tq tt : Nat.ArithTerm k} {x : Fin k → ℕ}
    (htq : tq.NoUnderflowAt x) (htt : tt.NoUnderflowAt x) (hq : 1 < tq.eval x) :
    (geomProg r tq tt).NoUnderflowAt x := by
  have hq1 : 1 ≤ tq.eval x := by omega
  induction r using _root_.Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · rw [geomProg_zero]
      simp only [noUnderflowAt_div, noUnderflowAt_sub, noUnderflowAt_pow, noUnderflowAt_add,
        noUnderflowAt_const, eval_const, eval_pow, eval_add]
      have hpow : 1 ≤ tq.eval x ^ (tt.eval x + 1) :=
        _root_.Nat.one_le_pow (tt.eval x + 1) (tq.eval x) (by omega)
      exact ⟨⟨⟨htq, htt, trivial⟩, trivial, hpow⟩, htq, trivial, hq1⟩
    · rw [geomProg_succ]
      simp only [noUnderflowAt_div, noUnderflowAt_sub, noUnderflowAt_mul, noUnderflowAt_npow,
        noUnderflowAt_pow, noUnderflowAt_add, noUnderflowAt_const, noUnderflowAt_finSum, eval_mul,
        eval_npow, eval_pow, eval_add, eval_const, eval_finSum]
      have hsum :
          (∑ j : Fin (r + 1), ((r + 1).choose j.1) * (geomProg j.1 tq tt).eval x) =
            ∑ j ∈ Finset.range (r + 1),
              (r + 1).choose j * geomProgSum j (tq.eval x) (tt.eval x) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_geomProg j.1 hq]
      have hle :
          tq.eval x * (∑ j : Fin (r + 1), ((r + 1).choose j.1) * (geomProg j.1 tq tt).eval x) ≤
            (tt.eval x + 1) ^ (r + 1) * tq.eval x ^ (tt.eval x + 1) := by
        rw [hsum]
        have hrec :=
          Nat.sub_one_mul_geomProgSum_add (_root_.Nat.le_add_left 1 r) hq1 (tt.eval x)
        omega
      refine ⟨⟨⟨.inr ⟨htt, trivial⟩, htq, htt, trivial⟩,
        ⟨htq, fun j ↦ ⟨trivial, ih j.1 j.isLt⟩⟩, hle⟩, htq, trivial, hq1⟩

/-- Sharpness of the `1 < tq.eval x` hypothesis in `wellDefinedAt_geomProg`: whenever
`tq.eval x ≤ 1` (in particular at the degenerate ratio `q = 1`), the denominator `sub tq (const 1)`
evaluates to `0`, so `geomProg r tq tt` fails `WellDefinedAt` at `x`. -/
theorem not_wellDefinedAt_geomProg_of_eval_le_one {k : ℕ} (r : ℕ) {tq tt : Nat.ArithTerm k}
    {x : Fin k → ℕ} (hq : tq.eval x ≤ 1) :
    ¬ (geomProg r tq tt).WellDefinedAt x := by
  rcases r with _ | r
  · rw [geomProg_zero, wellDefinedAt_div, eval_sub, eval_const]
    omega
  · rw [geomProg_succ, wellDefinedAt_div, eval_sub, eval_const]
    omega

end Nat.ArithTerm

namespace Int.ArithTerm

open ArithmeticTerm

/-- Integer-parameter arithmetic-term combinator representing `geomProgSum r q t` for fixed
`r : ℕ` on `{q > 1, t ≥ 0}`, obtained by lifting
`PaperLib.Nat.ArithTerm.geomProg r (.var 0) (.var 1)` along `(tq, tt)`. -/
def geomProg (r : ℕ) {k : ℕ} (tq tt : Int.ArithTerm k) : Int.ArithTerm k :=
  (Nat.ArithTerm.geomProg r (.var 0) (.var 1)).liftInt
    (fun i : Fin 2 ↦ Fin.cases tq (fun _ ↦ tt) i)

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.geomProg`. -/
theorem geomProg_def (r : ℕ) {k : ℕ} (tq tt : Int.ArithTerm k) :
    geomProg r tq tt =
      (Nat.ArithTerm.geomProg r (.var 0) (.var 1)).liftInt
        (fun i : Fin 2 ↦ Fin.cases tq (fun _ ↦ tt) i) := by rfl

private lemma geomProgSubst_nonneg {k : ℕ} {tq tt : Int.ArithTerm k} {v : Fin k → ℤ}
    (hq : 1 < tq.eval v) (ht : 0 ≤ tt.eval v) (i : Fin 2) :
    0 ≤ (Fin.cases (motive := fun _ ↦ Int.ArithTerm k) tq (fun _ ↦ tt) i).eval v := by
  refine Fin.cases ?_ (fun _ ↦ ?_) i
  · dsimp only [Fin.cases_zero]
    omega
  · dsimp only [Fin.cases_succ]
    exact ht

/-- Whenever `1 < tq.eval v` and `0 ≤ tt.eval v`, `PaperLib.Int.ArithTerm.geomProg r tq tt`
evaluates at `v` to `geomProgSum r (tq.eval v) (tt.eval v).toNat`. -/
theorem eval_geomProg {k : ℕ} (r : ℕ) {tq tt : Int.ArithTerm k} {v : Fin k → ℤ}
    (hq : 1 < tq.eval v) (ht : 0 ≤ tt.eval v) :
    (geomProg r tq tt).eval v = geomProgSum r (tq.eval v) (tt.eval v).toNat := by
  let σ : Fin 2 → Int.ArithTerm k := fun i : Fin 2 ↦ Fin.cases tq (fun _ ↦ tt) i
  have hσ_nonneg : ∀ i : Fin 2, 0 ≤ (σ i).eval v := geomProgSubst_nonneg hq ht
  have hq_nat : 1 < (Nat.ArithTerm.var (0 : Fin 2)).eval (fun i ↦ ((σ i).eval v).toNat) := by
    rw [Nat.ArithTerm.eval_var]
    dsimp only [σ, Fin.cases_zero]
    omega
  have hu :
      (Nat.ArithTerm.geomProg r (.var 0) (.var 1)).NoUnderflowAt
        (fun i ↦ ((σ i).eval v).toNat) :=
    Nat.ArithTerm.noUnderflowAt_geomProg r (by simp) (by simp) hq_nat
  rw [geomProg_def, Nat.ArithTerm.eval_liftInt hσ_nonneg hu,
    Nat.ArithTerm.eval_geomProg r hq_nat, Nat.ArithTerm.eval_var, Nat.ArithTerm.eval_var]
  have h0 : ((σ 0).eval v).toNat = (tq.eval v).toNat := rfl
  have h1 : ((σ 1).eval v).toNat = (tt.eval v).toNat := rfl
  rw [h0, h1, Int.ofNat_geomProgSum, _root_.Int.toNat_of_nonneg (by omega : 0 ≤ tq.eval v)]

/-- Whenever `tq` and `tt` are well-defined at `v` with `1 < tq.eval v` and `0 ≤ tt.eval v`,
`PaperLib.Int.ArithTerm.geomProg r tq tt` is well-defined at `v`. -/
theorem wellDefinedAt_geomProg {k : ℕ} (r : ℕ) {tq tt : Int.ArithTerm k} {v : Fin k → ℤ}
    (htq : tq.WellDefinedAt v) (htt : tt.WellDefinedAt v)
    (hq : 1 < tq.eval v) (ht : 0 ≤ tt.eval v) :
    (geomProg r tq tt).WellDefinedAt v := by
  let σ : Fin 2 → Int.ArithTerm k := fun i : Fin 2 ↦ Fin.cases tq (fun _ ↦ tt) i
  have hσ_wd : ∀ i : Fin 2, (σ i).WellDefinedAt v := fun i ↦ Fin.cases htq (fun _ ↦ htt) i
  have hσ_nonneg : ∀ i : Fin 2, 0 ≤ (σ i).eval v := geomProgSubst_nonneg hq ht
  have hq_nat : 1 < (Nat.ArithTerm.var (0 : Fin 2)).eval (fun i ↦ ((σ i).eval v).toNat) := by
    rw [Nat.ArithTerm.eval_var]
    dsimp only [σ, Fin.cases_zero]
    omega
  exact Nat.ArithTerm.wellDefinedAt_liftInt hσ_wd hσ_nonneg
    (Nat.ArithTerm.wellDefinedAt_geomProg r (by simp) (by simp) hq_nat)
    (Nat.ArithTerm.noUnderflowAt_geomProg r (by simp) (by simp) hq_nat)

end Int.ArithTerm

end PaperLib
