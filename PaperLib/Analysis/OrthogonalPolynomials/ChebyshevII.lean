module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Data.Nat.DoubleFactorial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev Polynomials of the Second Kind: Analytic, Jacobi, Bernstein, and Orthogonality Theory

This module extends Mathlib's `Polynomial.Chebyshev.U` with the classical analytic, algebraic,
Bernstein, hypergeometric, Sturm–Liouville, and orthogonal-basis theory of Chebyshev polynomials of
the second kind `U_n`. All declarations are proved under standard Lean axioms.

## Main declarations

* Half-integer Gamma and binomial identities:
  `PaperLib.Real.Gamma_nat_add_half_eq_intDoubleFactorial`,
  `PaperLib.Real.Gamma_nat_add_three_halves_eq_doubleFactorial`,
  `PaperLib.Polynomial.descPochhammer_nat_add_half_mul`,
  `PaperLib.Ring.choose_nat_add_half_eq`, `PaperLib.Ring.choose_nat_add_half_self`,
  `PaperLib.Ring.choose_nat_add_half_self_ne_zero`,
  `PaperLib.Ring.choose_nat_add_half_mul_choose_sub`.
* Trigonometric representations: `PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div`,
  `PaperLib.Polynomial.Chebyshev.U_eval_eq_sin_arccos_div`.
* Algebraic bridge to Jacobi, Szegő, shifted Bernstein, and Gauss hypergeometric representations:
  `PaperLib.Polynomial.Chebyshev.U_eq_C_mul_jacobiPoly`,
  `PaperLib.Polynomial.Chebyshev.U_eq_sum_szego`,
  `PaperLib.Polynomial.Chebyshev.normalizedU_comp_two_mul_X_sub_one`,
  `PaperLib.Polynomial.Chebyshev.U_comp_two_mul_X_sub_one_eq_sum_bernstein`,
  `PaperLib.Polynomial.Chebyshev.U_eval_eq_ordinaryHypergeometric`.
* Differential equation and parity symmetries:
  `PaperLib.Polynomial.Chebyshev.sq_sub_one_mul_derivative_derivative_U`,
  `PaperLib.Polynomial.Chebyshev.U_comp_neg_X`,
  `PaperLib.Polynomial.Chebyshev.derivative_U_comp_neg_X`,
  `PaperLib.Polynomial.Chebyshev.derivative_derivative_U_comp_neg_X`.
* Orthogonality on `[-1, 1]` and shifted `[0, 1]`:
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_U_mul_U`,
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_normalizedU_mul_U`,
  `PaperLib.Polynomial.Chebyshev.integral_rpow_half_mul_U_two_mul_sub_one`.
* Normalized Chebyshev-II orthogonal basis expansion and semicircle integration by parts:
  `PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff`,
  `PaperLib.Polynomial.Chebyshev.normalizedU`,
  `PaperLib.Polynomial.Chebyshev.normalizedU_eq_jacobiPoly`,
  `PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff`,
  `PaperLib.Polynomial.Chebyshev.poly_eq_sum_normalizedU`,
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_ibp`,
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_deriv_U`,
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_X_mul_deriv_U`,
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_sub_one_mul_deriv_U`,
  `PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_add_one_mul_deriv_U`.

## References

* G. Szegő, *Orthogonal Polynomials*, American Mathematical Society, 1939,
  doi:10.1090/coll/023.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Extended Edition, SIAM,
  2019, doi:10.1137/1.9781611975949.
* J. C. Mason, *Chebyshev polynomials of the second, third and fourth kinds in approximation,
  indefinite integration, and integral transforms*, J. Comput. Appl. Math. (1993),
  doi:10.1016/0377-0427(93)90148-5.
* M. R. Eslahchi, M. Dehghan, and S. Amani, *The third and fourth kinds of Chebyshev polynomials
  and best uniform approximation*, Math. Comput. Modelling (2011),
  doi:10.1016/j.mcm.2011.11.023.
-/

public section

open scoped Nat Polynomial

/-! ### Section 1: Half-Integer Gamma and Binomial Identities -/

section HalfIntegerBinomial

namespace PaperLib.Real

/-- Half-integer Gamma value in terms of the integer-extended odd double factorial:
`Γ(n + 1/2) = (2n - 1)‼ * √π / 2 ^ n` for every `n : ℕ` (including `n = 0` via `(-1)‼ = 1`). -/
theorem Gamma_nat_add_half_eq_intDoubleFactorial (n : ℕ) :
    _root_.Real.Gamma ((n : ℝ) + 1 / 2) =
      (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) * _root_.Real.sqrt _root_.Real.pi /
        (2 : ℝ) ^ n := by
  rw [_root_.Real.Gamma_nat_add_half, Nat.intDoubleFactorial_two_mul_sub_one]

/-- Shifted half-integer Gamma value: `Γ(n + 3/2) = (2n + 1)‼ * √π / 2 ^ (n + 1)`. -/
theorem Gamma_nat_add_three_halves_eq_doubleFactorial (n : ℕ) :
    _root_.Real.Gamma ((n : ℝ) + 3 / 2) =
      (((2 * n + 1)‼ : ℕ) : ℝ) * _root_.Real.sqrt _root_.Real.pi / (2 : ℝ) ^ (n + 1) := by
  have h := Gamma_nat_add_half_eq_intDoubleFactorial (n + 1)
  have harg : ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 := by push_cast; ring
  have hidx : 2 * ((n + 1 : ℕ) : ℤ) - 1 = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [harg, hidx, Int.doubleFactorial_natCast] at h
  exact h

end PaperLib.Real

namespace PaperLib.Polynomial

/-- Descending Pochhammer product for half-integers:
`descPochhammer K (r + 1/2) k * (2 * (r - k) + 1)‼ * 2 ^ k = (2 * r + 1)‼` for `k ≤ r`. -/
theorem descPochhammer_nat_add_half_mul {K : Type*} [Field K] [CharZero K]
    {r k : ℕ} (hk : k ≤ r) :
    (descPochhammer K k).eval ((r : K) + 1 / 2) *
        (((2 * (r - k) + 1)‼ : ℕ) : K) * (2 : K) ^ k =
      (((2 * r + 1)‼ : ℕ) : K) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    have hstep : 2 * (r - k) + 1 = 2 * (r - (k + 1)) + 1 + 2 := by omega
    have hdf : ((2 * (r - k) + 1)‼ : ℕ) =
        (2 * (r - k) + 1) * (2 * (r - (k + 1)) + 1)‼ := by
      conv_lhs => rw [hstep, Nat.doubleFactorial_add_two]
      rw [← hstep]
    have hsub : ((r : K) + 1 / 2 - (k : K)) * 2 = ((2 * (r - k) + 1 : ℕ) : K) := by
      have hrc : ((r - k : ℕ) : K) = (r : K) - (k : K) := Nat.cast_sub hk'
      push_cast [hrc]
      ring
    rw [descPochhammer_succ_eval, pow_succ]
    calc
      (descPochhammer K k).eval ((r : K) + 1 / 2) * ((r : K) + 1 / 2 - (k : K)) *
          (((2 * (r - (k + 1)) + 1)‼ : ℕ) : K) * ((2 : K) ^ k * 2)
        = (descPochhammer K k).eval ((r : K) + 1 / 2) *
            ((((r : K) + 1 / 2 - (k : K)) * 2) * (((2 * (r - (k + 1)) + 1)‼ : ℕ) : K)) *
            (2 : K) ^ k := by ring
      _ = (descPochhammer K k).eval ((r : K) + 1 / 2) *
            (((2 * (r - k) + 1)‼ : ℕ) : K) * (2 : K) ^ k := by
          rw [hsub, hdf, Nat.cast_mul]
      _ = (((2 * r + 1)‼ : ℕ) : K) := ih hk'

end PaperLib.Polynomial

namespace PaperLib.Ring

/-- Closed form of the half-integer binomial coefficient `Ring.choose (r + 1/2) k` for `k ≤ r`
over any field of characteristic zero. -/
theorem choose_nat_add_half_eq (K : Type*) [Field K] [CharZero K] {r k : ℕ} (hk : k ≤ r) :
    _root_.Ring.choose ((r : K) + 1 / 2) k =
      (((2 * r + 1)‼ : ℕ) : K) /
        ((2 : K) ^ k * ((k ! : ℕ) : K) * (((2 * (r - k) + 1)‼ : ℕ) : K)) := by
  have hkfac : ((k ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hden : (2 : K) ^ k * ((k ! : ℕ) : K) * (((2 * (r - k) + 1)‼ : ℕ) : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hkfac)
      (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
  have hsmeval : (descPochhammer ℤ k).smeval ((r : K) + 1 / 2) =
      (descPochhammer K k).eval ((r : K) + 1 / 2) := by
    rw [← _root_.Polynomial.aeval_eq_smeval, _root_.Polynomial.aeval_def,
      _root_.Polynomial.eval₂_eq_eval_map]
    simp [descPochhammer_map]
  rw [eq_div_iff hden, _root_.Ring.choose_eq_smul, hsmeval, smul_eq_mul]
  have hdesc := PaperLib.Polynomial.descPochhammer_nat_add_half_mul (K := K) hk
  have hinv : ((k ! : ℕ) : K)⁻¹ * ((k ! : ℕ) : K) = 1 := inv_mul_cancel₀ hkfac
  calc
    ((k ! : ℕ) : K)⁻¹ * (descPochhammer K k).eval ((r : K) + 1 / 2) *
        ((2 : K) ^ k * ((k ! : ℕ) : K) * (((2 * (r - k) + 1)‼ : ℕ) : K))
      = (((k ! : ℕ) : K)⁻¹ * ((k ! : ℕ) : K)) *
          ((descPochhammer K k).eval ((r : K) + 1 / 2) *
            (((2 * (r - k) + 1)‼ : ℕ) : K) * (2 : K) ^ k) := by ring
    _ = (((2 * r + 1)‼ : ℕ) : K) := by rw [hinv, one_mul, hdesc]

/-- Diagonal half-integer binomial coefficient:
`Ring.choose (r + 1/2) r = (2r + 1)‼ / (2 ^ r * r!)`. -/
theorem choose_nat_add_half_self (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    _root_.Ring.choose ((r : K) + 1 / 2) r =
      (((2 * r + 1)‼ : ℕ) : K) / ((2 : K) ^ r * ((r ! : ℕ) : K)) := by
  simpa using choose_nat_add_half_eq K (le_refl r)

/-- Nonvanishing of `Ring.choose (r + 1/2) r` in characteristic zero. -/
theorem choose_nat_add_half_self_ne_zero (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    _root_.Ring.choose ((r : K) + 1 / 2) r ≠ 0 := by
  rw [choose_nat_add_half_self]
  refine div_ne_zero (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne') ?_
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

/-- Product of complementary half-integer binomial coefficients:
`C(r + 1/2, i) * C(r + 1/2, r - i)` in terms of `C(2r, r)` and `C(2r, 2i)` for `i ≤ r`
over any field of characteristic zero. -/
theorem choose_nat_add_half_mul_choose_sub (K : Type*) [Field K] [CharZero K]
    {r i : ℕ} (hi : i ≤ r) :
    _root_.Ring.choose ((r : K) + 1 / 2) i * _root_.Ring.choose ((r : K) + 1 / 2) (r - i) =
      (((2 * r + 1 : ℕ) : K) ^ 2 /
        ((2 : K) ^ (2 * r) * ((2 * (r - i) + 1 : ℕ) : K) * ((2 * i + 1 : ℕ) : K))) *
        ((Nat.choose (2 * r) r : ℕ) : K) * ((Nat.choose (2 * r) (2 * i) : ℕ) : K) := by
  have hsub : r - (r - i) = i := Nat.sub_sub_self hi
  rw [choose_nat_add_half_eq K hi, choose_nat_add_half_eq K (Nat.sub_le r i), hsub]
  have hstep : ∀ m : ℕ, (((2 * m + 1)‼ : ℕ) : K) =
      ((2 * m + 1 : ℕ) : K) * (Int.doubleFactorial (2 * (m : ℤ) - 1) : K) := by
    intro m
    have h1 := Int.doubleFactorial_add_two (n := 2 * (m : ℤ) - 1) (by omega)
    have h2 : (2 * (m : ℤ) - 1) + 2 = ((2 * m + 1 : ℕ) : ℤ) := by omega
    rw [h2, Int.doubleFactorial_natCast] at h1
    have h1K : (((2 * m + 1)‼ : ℕ) : K) =
        ((2 * (m : ℤ) + 1).toNat : K) * (Int.doubleFactorial (2 * (m : ℤ) - 1) : K) := by
      exact_mod_cast h1
    have htn : ((2 * (m : ℤ) + 1).toNat : K) = ((2 * m + 1 : ℕ) : K) :=
      congrArg Nat.cast (by omega)
    simpa [htn] using h1K
  have h2r_eq : ((Nat.choose (2 * r) r : ℕ) : K) =
      (2 : K) ^ (2 * r) * (Int.doubleFactorial (2 * (r : ℤ) - 1) : K) /
        ((2 : K) ^ r * ((r ! : ℕ) : K)) := by
    rw [Nat.cast_choose_two_mul_eq_intDoubleFactorial_div (K := K) r,
      Nat.doubleFactorial_two_mul]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2i_eq : ((Nat.choose (2 * r) (2 * i) : ℕ) : K) =
      ((Nat.choose r i : ℕ) : K) * (Int.doubleFactorial (2 * (r : ℤ) - 1) : K) /
        ((Int.doubleFactorial (2 * (i : ℤ) - 1) : K) *
          (Int.doubleFactorial (2 * ((r - i : ℕ) : ℤ) - 1) : K)) := by
    have h := Nat.cast_choose_two_mul_div_choose_eq_intDoubleFactorial (K := K) hi
    have hci : ((Nat.choose r i : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
    have hmul := (div_eq_iff hci).mp h
    rw [hmul, div_mul_eq_mul_div, mul_comm]
  have hcho : ((Nat.choose r i : ℕ) : K) * ((i ! : ℕ) : K) * (((r - i)! : ℕ) : K) =
      ((r ! : ℕ) : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hpow : (2 : K) ^ i * (2 : K) ^ (r - i) = (2 : K) ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have hpow2 : (2 : K) ^ (2 * r) = (2 : K) ^ r * (2 : K) ^ r := by
    rw [two_mul, pow_add]
  rw [hstep r, hstep (r - i), hstep i, h2r_eq, h2i_eq]
  have hden1 : (2 : K) ^ i ≠ 0 := pow_ne_zero _ two_ne_zero
  have hden2 : (2 : K) ^ (r - i) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hden3 : (2 : K) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have hden4 : ((i ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hden5 : (((r - i)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - i))
  have hden6 : ((r ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hden7 : ((2 * (r - i) + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden8 : ((2 * i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden9 : (Int.doubleFactorial (2 * (i : ℤ) - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
  have hden10 : (Int.doubleFactorial (2 * ((r - i : ℕ) : ℤ) - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
  rw [hpow2]
  field_simp [hden1, hden2, hden3, hden4, hden5, hden6, hden7, hden8, hden9, hden10]
  rw [← hcho, ← hpow]
  ring

end PaperLib.Ring

end HalfIntegerBinomial

/-! ### Section 2: Trigonometric Representation -/

namespace PaperLib.Polynomial.Chebyshev

open _root_.Polynomial _root_.Polynomial.Chebyshev

/-- Trigonometric quotient formula for Chebyshev polynomials of the second kind:
`U_n(cos θ) = sin((n + 1)θ) / sin θ` whenever `sin θ ≠ 0`. -/
theorem U_real_cos_eq_div {θ : ℝ} (hsin : _root_.Real.sin θ ≠ 0) (n : ℕ) :
    (U ℝ (n : ℤ)).eval (_root_.Real.cos θ) =
      _root_.Real.sin (((n : ℝ) + 1) * θ) / _root_.Real.sin θ := by
  have h := U_real_cos (θ := θ) (n := (n : ℤ))
  push_cast at h
  exact eq_div_of_mul_eq hsin h

/-- Inverse-cosine formula on the open interval `(-1, 1)`:
`U_n(x) = sin((n + 1) arccos x) / sin(arccos x)` for `-1 < x < 1`. -/
theorem U_eval_eq_sin_arccos_div {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) (n : ℕ) :
    (U ℝ (n : ℤ)).eval x =
      _root_.Real.sin (((n : ℝ) + 1) * _root_.Real.arccos x) /
        _root_.Real.sin (_root_.Real.arccos x) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have hsin : _root_.Real.sin (_root_.Real.arccos x) ≠ 0 := by
    rw [_root_.Real.sin_arccos]
    exact (_root_.Real.sqrt_pos.mpr hpos).ne'
  have h := U_real_cos_eq_div hsin n
  rwa [_root_.Real.cos_arccos hx1.le hx2.le] at h

/-! ### Section 3: Differential Equation, Parity, and Algebraic Representations -/

/-- Second-order Chebyshev-II differential equation in `R[X]` over any commutative ring `R`:
`(X ^ 2 - 1) * U_n'' = n(n + 2) * U_n - 3 * X * U_n'`. -/
theorem sq_sub_one_mul_derivative_derivative_U (R : Type*) [CommRing R] (n : ℕ) :
    (X ^ 2 - 1 : R[X]) * (U R (n : ℤ)).derivative.derivative =
      _root_.Polynomial.C ((n : R) * ((n : R) + 2)) * U R (n : ℤ) -
        3 * X * (U R (n : ℤ)).derivative := by
  have h := one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := R) (n : ℤ)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at h
  have hneg : (X ^ 2 - 1 : R[X]) * (U R (n : ℤ)).derivative.derivative =
      -((1 - X ^ 2 : R[X]) * (U R (n : ℤ)).derivative.derivative) := by ring
  rw [hneg, h]
  simp only [map_mul, map_add, map_natCast, map_ofNat]
  push_cast
  ring

/-- Polynomial parity of `U_n`: `U_n(-X) = (-1)^n U_n(X)` over any commutative ring `R`. -/
theorem U_comp_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    (U R (n : ℤ)).comp (-X) = _root_.Polynomial.C ((-1 : R) ^ n) * U R (n : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [U_one]
    | k + 2 =>
      have hrec : U R ((k + 2 : ℕ) : ℤ) =
          2 * X * U R ((k + 1 : ℕ) : ℤ) - U R (k : ℤ) := by
        have h := U_add_two R (k : ℤ)
        have h1 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by omega
        have h2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
        rwa [h1, h2] at h
      rw [hrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp,
        ih (k + 1) (by omega), ih k (by omega)]
      simp only [pow_succ, map_mul, map_neg, map_one]
      ring

/-- Parity of the first derivative: `U_n'(-X) = (-1)^(n + 1) U_n'(X)`. -/
theorem derivative_U_comp_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    (U R (n : ℤ)).derivative.comp (-X) =
      _root_.Polynomial.C ((-1 : R) ^ (n + 1)) * (U R (n : ℤ)).derivative := by
  have h := congrArg _root_.Polynomial.derivative (U_comp_neg_X R n)
  rw [derivative_comp, derivative_neg, derivative_X, neg_one_mul,
    derivative_C_mul] at h
  have hneg : (U R (n : ℤ)).derivative.comp (-X) =
      -(-(U R (n : ℤ)).derivative.comp (-X)) := by ring
  rw [hneg, h]
  simp only [pow_succ, map_mul, map_neg, map_one]
  ring

/-- Parity of the second derivative: `U_n''(-X) = (-1)^n U_n''(X)`. -/
theorem derivative_derivative_U_comp_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    (U R (n : ℤ)).derivative.derivative.comp (-X) =
      _root_.Polynomial.C ((-1 : R) ^ n) * (U R (n : ℤ)).derivative.derivative := by
  have h := congrArg _root_.Polynomial.derivative (derivative_U_comp_neg_X R n)
  rw [derivative_comp, derivative_neg, derivative_X, neg_one_mul,
    derivative_C_mul] at h
  have hneg : (U R (n : ℤ)).derivative.derivative.comp (-X) =
      -(-(U R (n : ℤ)).derivative.derivative.comp (-X)) := by ring
  rw [hneg, h]
  simp only [pow_succ, map_mul, map_neg, map_one]
  ring

/-- Link between Chebyshev polynomials of the second kind and Jacobi polynomials `P_n^{(1/2, 1/2)}`
over any field `K` of characteristic zero:
`U_n(X) = (n + 1) * C(n + 1/2, n)⁻¹ * P_n^{(1/2, 1/2)}(X)`. -/
theorem U_eq_C_mul_jacobiPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    U K (n : ℤ) =
      _root_.Polynomial.C (((n : K) + 1) * (_root_.Ring.choose ((n : K) + 1 / 2) n)⁻¹) *
        jacobiPoly K (1 / 2) (1 / 2) n := by
  have hdeg : (U K (n : ℤ)).natDegree ≤ n := by rw [natDegree_U_natCast]
  have hode : (1 - X ^ 2) * (U K (n : ℤ)).derivative.derivative +
      (_root_.Polynomial.C ((1 / 2 : K) - 1 / 2) -
          _root_.Polynomial.C ((1 / 2 : K) + 1 / 2 + 2) * X) *
        (U K (n : ℤ)).derivative +
      _root_.Polynomial.C ((n : K) * ((n : K) + (1 / 2 : K) + 1 / 2 + 1)) * U K (n : ℤ) = 0 := by
    have hU := sq_sub_one_mul_derivative_derivative_U K n
    have h1 : (1 - X ^ 2 : K[X]) * (U K (n : ℤ)).derivative.derivative =
        -((X ^ 2 - 1 : K[X]) * (U K (n : ℤ)).derivative.derivative) := by ring
    rw [h1, hU]
    have hc1 : (1 / 2 : K) - 1 / 2 = 0 := by ring
    have hc2 : (1 / 2 : K) + 1 / 2 + 2 = 3 := by ring
    have hc3 : (n : K) * ((n : K) + (1 / 2 : K) + 1 / 2 + 1) = (n : K) * ((n : K) + 2) := by ring
    rw [hc1, hc2, hc3, map_zero, zero_sub, map_ofNat]
    ring
  have hne : ∀ k < n, (k : K) + (n : K) + (1 / 2 : K) + (1 / 2 : K) + 1 ≠ 0 := by
    intro k _
    have hsum : (k : K) + (n : K) + (1 / 2 : K) + (1 / 2 : K) + 1 = ((k + n + 2 : ℕ) : K) := by
      push_cast; ring
    rw [hsum]
    exact Nat.cast_ne_zero.mpr (by omega)
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := K) (1 / 2) (1 / 2) n hne hdeg hode
  have hev := congrArg (_root_.Polynomial.eval (1 : K)) huniq
  simp only [eval_mul, eval_C, U_eval_one, eval_one_jacobiPoly] at hev
  have hcho_ne : _root_.Ring.choose ((n : K) + 1 / 2) n ≠ 0 :=
    PaperLib.Ring.choose_nat_add_half_self_ne_zero K n
  have hcomm : (1 / 2 : K) + (n : K) = (n : K) + 1 / 2 := add_comm _ _
  rw [hcomm] at hev
  have hscalar : (U K (n : ℤ)).coeff n / (jacobiPoly K (1 / 2) (1 / 2) n).coeff n =
      ((n : K) + 1) * (_root_.Ring.choose ((n : K) + 1 / 2) n)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hcho_ne]
    simpa [Int.cast_natCast] using hev.symm
  rwa [hscalar] at huniq

/-- Normalization factor `(2n + 1)‼ / (2 ^ n * (n + 1)!)` relating `U_n` to `P_n^{(1/2, 1/2)}`. -/
@[expose]
def chebyshevIINormCoeff (K : Type*) [Field K] (n : ℕ) : K :=
  (((2 * n + 1)‼ : ℕ) : K) / ((2 : K) ^ n * (((n + 1)! : ℕ) : K))

/-- Definitional unfolding of `chebyshevIINormCoeff`. -/
theorem chebyshevIINormCoeff_def (K : Type*) [Field K] (n : ℕ) :
    chebyshevIINormCoeff K n =
      (((2 * n + 1)‼ : ℕ) : K) / ((2 : K) ^ n * (((n + 1)! : ℕ) : K)) := rfl

@[simp]
theorem chebyshevIINormCoeff_zero (K : Type*) [Field K] :
    chebyshevIINormCoeff K 0 = 1 := by
  simp [chebyshevIINormCoeff_def]

/-- `chebyshevIINormCoeff` in terms of `Ring.choose (n + 1/2) n`:
`(2n + 1)‼ / (2 ^ n * (n + 1)!) = C(n + 1/2, n) / (n + 1)`. -/
theorem chebyshevIINormCoeff_eq_choose_div (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    chebyshevIINormCoeff K n = _root_.Ring.choose ((n : K) + 1 / 2) n / ((n : K) + 1) := by
  rw [chebyshevIINormCoeff_def, PaperLib.Ring.choose_nat_add_half_self, Nat.factorial_succ]
  push_cast
  have h1 : (2 : K) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : ((n ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h3 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [h1, h2, h3]

/-- Reciprocal identity `((n + 1) * (2n)‼) / (2n + 1)‼ = (chebyshevIINormCoeff K n)⁻¹`. -/
theorem chebyshevIINormCoeff_inv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (chebyshevIINormCoeff K n)⁻¹ =
      (((n : K) + 1) * (((2 * n)‼ : ℕ) : K)) / (((2 * n + 1)‼ : ℕ) : K) := by
  rw [chebyshevIINormCoeff_def, inv_div, Nat.doubleFactorial_two_mul, Nat.factorial_succ]
  push_cast
  ring

/-- Nonvanishing of `chebyshevIINormCoeff` in characteristic zero. -/
theorem chebyshevIINormCoeff_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    chebyshevIINormCoeff K n ≠ 0 := by
  rw [chebyshevIINormCoeff_def]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Positivity of `chebyshevIINormCoeff ℝ n`. -/
theorem chebyshevIINormCoeff_pos (n : ℕ) : 0 < chebyshevIINormCoeff ℝ n := by
  rw [chebyshevIINormCoeff_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

/-- Map compatibility for `chebyshevIINormCoeff`. -/
theorem map_chebyshevIINormCoeff {K L : Type*} [Field K] [Field L] (f : K →+* L) (n : ℕ) :
    f (chebyshevIINormCoeff K n) = chebyshevIINormCoeff L n := by
  simp [chebyshevIINormCoeff_def, map_ofNat]

/-- The normalized Chebyshev-II polynomial `((2n+1)‼ / (2^n (n+1)!)) * U_n(X)`, which equals
the Jacobi polynomial `P_n^{(1/2, 1/2)}(X)`. -/
@[expose]
noncomputable def normalizedU (K : Type*) [Field K] (n : ℕ) : K[X] :=
  _root_.Polynomial.C (chebyshevIINormCoeff K n) * U K (n : ℤ)

/-- Definitional unfolding of `normalizedU`. -/
theorem normalizedU_def (K : Type*) [Field K] (n : ℕ) :
    normalizedU K n = _root_.Polynomial.C (chebyshevIINormCoeff K n) * U K (n : ℤ) := rfl

@[simp]
theorem normalizedU_zero (K : Type*) [Field K] : normalizedU K 0 = 1 := by
  simp [normalizedU_def]

/-- The normalized Chebyshev-II polynomial equals the Jacobi polynomial `P_n^{(1/2, 1/2)}`. -/
theorem normalizedU_eq_jacobiPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    normalizedU K n = jacobiPoly K (1 / 2) (1 / 2) n := by
  rw [normalizedU_def, U_eq_C_mul_jacobiPoly, ← mul_assoc, ← _root_.Polynomial.C_mul,
    chebyshevIINormCoeff_eq_choose_div]
  have h1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : _root_.Ring.choose ((n : K) + 1 / 2) n ≠ 0 :=
    PaperLib.Ring.choose_nat_add_half_self_ne_zero K n
  have hprod : _root_.Ring.choose ((n : K) + 1 / 2) n / ((n : K) + 1) *
      (((n : K) + 1) * (_root_.Ring.choose ((n : K) + 1 / 2) n)⁻¹) = 1 := by
    rw [div_mul_eq_mul_div, mul_comm (_root_.Ring.choose ((n : K) + 1 / 2) n), mul_assoc,
      inv_mul_cancel₀ h2, mul_one, div_self h1]
  rw [hprod, map_one, one_mul]

/-- Exact degree of `normalizedU K n`. -/
theorem natDegree_normalizedU (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (normalizedU K n).natDegree = n := by
  rw [normalizedU_def, natDegree_C_mul (chebyshevIINormCoeff_ne_zero K n), natDegree_U_natCast]

/-- Leading coefficient of `normalizedU K n`: `(2n + 1)‼ / (n + 1)!`. -/
theorem coeff_normalizedU_self (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (normalizedU K n).coeff n = (((2 * n + 1)‼ : ℕ) : K) / (((n + 1)! : ℕ) : K) := by
  rw [normalizedU_def, coeff_C_mul]
  have hlead : (U K (n : ℤ)).coeff n = (2 : K) ^ n := by
    have h := leadingCoeff_U_natCast K n
    rwa [leadingCoeff, natDegree_U_natCast] at h
  rw [hlead, chebyshevIINormCoeff_def]
  have h2 : (2 : K) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [h2]

/-- Szegő explicit expansion of `U_n(X)` over any field of characteristic zero:
`U_n(X)` as a half-integer binomial sum in `(X + 1)/2` and `(X - 1)/2`. -/
theorem U_eq_sum_szego (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    U K (n : ℤ) =
      _root_.Polynomial.C ((((n : K) + 1) * (((2 * n)‼ : ℕ) : K)) / (((2 * n + 1)‼ : ℕ) : K)) *
        ∑ k ∈ Finset.range (n + 1),
          _root_.Polynomial.C
              (_root_.Ring.choose ((n : K) + 1 / 2) (n - k) *
                _root_.Ring.choose ((n : K) + 1 / 2) k) *
            (_root_.Polynomial.C (1 / 2 : K) * (X + 1)) ^ (n - k) *
            (_root_.Polynomial.C (1 / 2 : K) * (X - 1)) ^ k := by
  have hU : U K (n : ℤ) = _root_.Polynomial.C (chebyshevIINormCoeff K n)⁻¹ * normalizedU K n := by
    rw [normalizedU_def, ← mul_assoc, ← _root_.Polynomial.C_mul,
      inv_mul_cancel₀ (chebyshevIINormCoeff_ne_zero K n), map_one, one_mul]
  rw [hU, chebyshevIINormCoeff_inv, normalizedU_eq_jacobiPoly, jacobiPoly_def]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
  have hcomm : (1 / 2 : K) + (n : K) = (n : K) + 1 / 2 := add_comm _ _
  have h12 : (1 / 2 : K) = (2 : K)⁻¹ := one_div 2
  rw [hsub, hsub2, hcomm, h12]
  ring

/-- Shifted Bernstein representation of `normalizedU K n` on `[0, 1]`. -/
theorem normalizedU_comp_two_mul_X_sub_one (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (normalizedU K n).comp (2 * X - 1) =
      ∑ k ∈ Finset.range (n + 1),
        _root_.Polynomial.C ((-1 : K) ^ (n - k) *
            (_root_.Ring.choose ((n : K) + 1 / 2) k *
                _root_.Ring.choose ((n : K) + 1 / 2) (n - k) /
              ((Nat.choose n k : ℕ) : K))) *
          bernsteinPolynomial K n k := by
  rw [normalizedU_eq_jacobiPoly,
    show (2 : K[X]) * X - 1 = _root_.Polynomial.C (2 : K) * X - 1 by rw [C_ofNat],
    jacobiPoly_comp_two_mul_X_sub_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm (1 / 2 : K) (n : K)]
  congr 2; ring

/-- Shifted Bernstein representation of `U_n(2X - 1)` over any field of characteristic zero
(with the exact alternating sign `(-1)^(n - k)`). -/
theorem U_comp_two_mul_X_sub_one_eq_sum_bernstein (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (U K (n : ℤ)).comp (2 * X - 1) =
      _root_.Polynomial.C ((((n : K) + 1) * (((2 * n)‼ : ℕ) : K)) / (((2 * n + 1)‼ : ℕ) : K)) *
        ∑ k ∈ Finset.range (n + 1),
          _root_.Polynomial.C ((-1 : K) ^ (n - k) *
              (_root_.Ring.choose ((n : K) + 1 / 2) k *
                  _root_.Ring.choose ((n : K) + 1 / 2) (n - k) /
                ((Nat.choose n k : ℕ) : K))) *
            bernsteinPolynomial K n k := by
  have hU : U K (n : ℤ) = _root_.Polynomial.C (chebyshevIINormCoeff K n)⁻¹ * normalizedU K n := by
    rw [normalizedU_def, ← mul_assoc, ← _root_.Polynomial.C_mul,
      inv_mul_cancel₀ (chebyshevIINormCoeff_ne_zero K n), map_one, one_mul]
  rw [hU, mul_comp, C_comp, chebyshevIINormCoeff_inv, normalizedU_comp_two_mul_X_sub_one]

/-- Gauss hypergeometric representation of `U_n(x)`:
`U_n(x) = (n + 1) * ₂F₁(-n, n + 2; 3/2; (1 - x) / 2)`. -/
theorem U_eval_eq_ordinaryHypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (x : K) :
    (U K (n : ℤ)).eval x =
      ((n : K) + 1) *
        ordinaryHypergeometric (-(n : K)) ((n : K) + 2) (3 / 2 : K) ((1 - x) / 2) := by
  have hU := congrArg (_root_.Polynomial.eval x) (U_eq_C_mul_jacobiPoly K n)
  simp only [eval_mul, eval_C] at hU
  have hne : ∀ k < n, (1 / 2 : K) + 1 + (k : K) ≠ 0 := by
    intro k _
    have hpos : ((1 / 2 : K) + 1 + (k : K)) * 2 = ((2 * k + 3 : ℕ) : K) := by push_cast; ring
    intro hz
    rw [hz, zero_mul] at hpos
    exact Nat.cast_ne_zero.mpr (by omega) hpos.symm
  rw [hU, jacobiPoly_eval_eq_ordinaryHypergeometric (1 / 2) (1 / 2) n hne x]
  have harg1 : (n : K) + (1 / 2 : K) + (1 / 2 : K) + 1 = (n : K) + 2 := by ring
  have harg2 : (1 / 2 : K) + 1 = 3 / 2 := by ring
  have hcomm : (1 / 2 : K) + (n : K) = (n : K) + 1 / 2 := add_comm _ _
  have hcho_ne : _root_.Ring.choose ((n : K) + 1 / 2) n ≠ 0 :=
    PaperLib.Ring.choose_nat_add_half_self_ne_zero K n
  rw [harg1, harg2, hcomm]
  rw [mul_assoc ((n : K) + 1), ← mul_assoc (_root_.Ring.choose ((n : K) + 1 / 2) n)⁻¹,
    inv_mul_cancel₀ hcho_ne, one_mul]

/-! ### Section 4: Semicircle Orthogonality on `[-1, 1]` and Shifted `[0, 1]` -/

private lemma sqrt_one_sub_sq_eq_rpow {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    _root_.Real.sqrt (1 - x ^ 2) = (1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 + x := by linarith
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, _root_.Real.sqrt_mul h1,
    _root_.Real.sqrt_eq_rpow, _root_.Real.sqrt_eq_rpow]

/-- Semicircle weight orthogonality of `U_n` on `[-1, 1]`:
`∫ x in -1..1, √(1 - x^2) * U_n(x) * U_m(x) = if n = m then π / 2 else 0`. -/
theorem integral_sqrt_one_sub_sq_mul_U_mul_U (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x =
      if n = m then _root_.Real.pi / 2 else 0 := by
  have heq : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x =
        (chebyshevIINormCoeff ℝ n)⁻¹ * (chebyshevIINormCoeff ℝ m)⁻¹ *
          ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) *
            (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x *
            (jacobiPoly ℝ (1 / 2) (1 / 2) m).eval x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hUn : (U ℝ (n : ℤ)).eval x =
        (chebyshevIINormCoeff ℝ n)⁻¹ * (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x := by
      have h := congrArg (_root_.Polynomial.eval x) (normalizedU_eq_jacobiPoly ℝ n)
      rw [normalizedU_def, eval_mul, eval_C] at h
      exact eq_inv_mul_iff_mul_eq₀ (chebyshevIINormCoeff_ne_zero ℝ n) |>.mpr h
    have hUm : (U ℝ (m : ℤ)).eval x =
        (chebyshevIINormCoeff ℝ m)⁻¹ * (jacobiPoly ℝ (1 / 2) (1 / 2) m).eval x := by
      have h := congrArg (_root_.Polynomial.eval x) (normalizedU_eq_jacobiPoly ℝ m)
      rw [normalizedU_def, eval_mul, eval_C] at h
      exact eq_inv_mul_iff_mul_eq₀ (chebyshevIINormCoeff_ne_zero ℝ m) |>.mpr h
    rw [sqrt_one_sub_sq_eq_rpow hx.1 hx.2, hUn, hUm]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  split_ifs with hnm
  · subst hnm
    have hnorm := integral_jacobiPoly_sq (α := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) n (Or.inr (by norm_num))
    simp only [sq] at hnorm
    have hnorm' : ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) *
          (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x *
          (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x =
        2 ^ ((1 / 2 : ℝ) + 1 / 2 + 1) / (2 * (n : ℝ) + 1 / 2 + 1 / 2 + 1) *
          (_root_.Real.Gamma ((n : ℝ) + 1 / 2 + 1) * _root_.Real.Gamma ((n : ℝ) + 1 / 2 + 1) /
            (_root_.Real.Gamma ((n : ℝ) + 1 / 2 + 1 / 2 + 1) * ((n ! : ℕ) : ℝ))) := by
      simpa [mul_assoc] using hnorm
    rw [hnorm']
    have hg1 : _root_.Real.Gamma ((n : ℝ) + 1 / 2 + 1) =
        (((2 * n + 1)‼ : ℕ) : ℝ) * _root_.Real.sqrt _root_.Real.pi / (2 : ℝ) ^ (n + 1) := by
      rw [show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring]
      exact PaperLib.Real.Gamma_nat_add_three_halves_eq_doubleFactorial n
    have hg2 : _root_.Real.Gamma ((n : ℝ) + 1 / 2 + 1 / 2 + 1) = (((n + 1)! : ℕ) : ℝ) := by
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      exact _root_.Real.Gamma_nat_eq_factorial (n + 1)
    have h2sq : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2 + 1) = 4 := by
      rw [show (1 / 2 : ℝ) + 1 / 2 + 1 = ((2 : ℕ) : ℝ) by norm_num, _root_.Real.rpow_natCast]
      norm_num
    have hden_lin : 2 * (n : ℝ) + 1 / 2 + 1 / 2 + 1 = 2 * ((n : ℝ) + 1) := by ring
    rw [hg1, hg2, h2sq, hden_lin, chebyshevIINormCoeff_def, inv_div, pow_succ]
    have hsq : _root_.Real.sqrt _root_.Real.pi * _root_.Real.sqrt _root_.Real.pi =
        _root_.Real.pi :=
      _root_.Real.mul_self_sqrt _root_.Real.pi_pos.le
    have hfac : (((n + 1)! : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hd1 : (((2 * n + 1)‼ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hd2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd3 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hd4 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]
    field_simp [hd1, hd2, hd3, hd4]
    nlinarith [hsq]
  · rw [integral_jacobiPoly_mul_eq_zero (α := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) hnm, mul_zero]

/-- Orthogonality of `normalizedU ℝ n` against `U ℝ m` on `[-1, 1]`:
the weighted integral equals `π / 2 * chebyshevIINormCoeff ℝ n` when `n = m` and `0` otherwise. -/
theorem integral_sqrt_one_sub_sq_mul_normalizedU_mul_U (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        _root_.Real.sqrt (1 - x ^ 2) * (normalizedU ℝ n).eval x * (U ℝ (m : ℤ)).eval x =
      if n = m then _root_.Real.pi / 2 * chebyshevIINormCoeff ℝ n else 0 := by
  have heq : ∀ x : ℝ,
      _root_.Real.sqrt (1 - x ^ 2) * (normalizedU ℝ n).eval x * (U ℝ (m : ℤ)).eval x =
        chebyshevIINormCoeff ℝ n *
          (_root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).eval x * (U ℝ (m : ℤ)).eval x) := by
    intro x
    simp only [normalizedU_def, eval_mul, eval_C]
    ring
  simp_rw [heq, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_mul_U_mul_U]
  split_ifs <;> ring

/-- Shifted `[0, 1]` orthogonality of Chebyshev-II polynomials `U_n(2x - 1)` against the semicircle
weight `x^(1/2) * (1 - x)^(1/2)`:
`∫ x in 0..1, x^(1/2) * (1 - x)^(1/2) * U_n(2x - 1) * U_m(2x - 1) = if n = m then π / 8 else 0`. -/
theorem integral_rpow_half_mul_U_two_mul_sub_one (n m : ℕ) :
    ∫ x in (0 : ℝ)..1,
        x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) *
          (U ℝ (n : ℤ)).eval (2 * x - 1) * (U ℝ (m : ℤ)).eval (2 * x - 1) =
      if n = m then _root_.Real.pi / 8 else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun y : ℝ ↦
      _root_.Real.sqrt (1 - y ^ 2) * (U ℝ (n : ℤ)).eval y * (U ℝ (m : ℤ)).eval y)
    (a := (0 : ℝ)) (b := 1) (c := 2) (by norm_num) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
  have heq : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) *
          (U ℝ (n : ℤ)).eval (2 * x - 1) * (U ℝ (m : ℤ)).eval (2 * x - 1) =
        (1 / 2 : ℝ) *
          (_root_.Real.sqrt (1 - (2 * x - 1) ^ 2) *
            (U ℝ (n : ℤ)).eval (2 * x - 1) * (U ℝ (m : ℤ)).eval (2 * x - 1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hsq : _root_.Real.sqrt (1 - (2 * x - 1) ^ 2) =
        2 * (x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ)) := by
      have hfac : 1 - (2 * x - 1) ^ 2 = 4 * (x * (1 - x)) := by ring
      rw [hfac, _root_.Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show _root_.Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq (by norm_num)],
        _root_.Real.sqrt_mul hx.1, _root_.Real.sqrt_eq_rpow, _root_.Real.sqrt_eq_rpow]
    rw [hsq]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hsub,
    smul_eq_mul, integral_sqrt_one_sub_sq_mul_U_mul_U]
  split_ifs <;> ring

/-! ### Section 5: Normalized Chebyshev-II Basis Expansion and Semicircle Integration by Parts -/

/-- Weighted orthogonal projection coefficient of a real polynomial `P` onto the `k`-th normalized
Chebyshev-II basis polynomial `normalizedU ℝ k = ((2k+1)‼ / (2^k (k+1)!)) * U_k`. -/
@[expose]
noncomputable def chebyshevIIBasisCoeff (P : ℝ[X]) (k : ℕ) : ℝ :=
  (2 / _root_.Real.pi) * (chebyshevIINormCoeff ℝ k)⁻¹ *
    ∫ x in (-1 : ℝ)..1, _root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x

/-- Definitional unfolding of `chebyshevIIBasisCoeff`. -/
theorem chebyshevIIBasisCoeff_def (P : ℝ[X]) (k : ℕ) :
    chebyshevIIBasisCoeff P k =
      (2 / _root_.Real.pi) * (chebyshevIINormCoeff ℝ k)⁻¹ *
        ∫ x in (-1 : ℝ)..1,
          _root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x := rfl

private lemma intervalIntegrable_sqrt_one_sub_sq_mul_poly (P : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * P.eval x)
      MeasureTheory.volume (-1) 1 := by
  have hcont : Continuous (fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * P.eval x) :=
    (_root_.Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul P.continuous
  exact hcont.intervalIntegrable (-1) 1

private lemma intervalIntegrable_sqrt_one_sub_sq_mul_mul (P Q : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * P.eval x * Q.eval x)
      MeasureTheory.volume (-1) 1 := by
  simpa [mul_assoc, eval_mul] using intervalIntegrable_sqrt_one_sub_sq_mul_poly (P * Q)

/-- Linearity of `chebyshevIIBasisCoeff` in addition. -/
theorem chebyshevIIBasisCoeff_add (P Q : ℝ[X]) (k : ℕ) :
    chebyshevIIBasisCoeff (P + Q) k =
      chebyshevIIBasisCoeff P k + chebyshevIIBasisCoeff Q k := by
  simp only [chebyshevIIBasisCoeff_def, eval_add]
  have heq :
      (fun x : ℝ ↦
        _root_.Real.sqrt (1 - x ^ 2) * (P.eval x + Q.eval x) * (U ℝ (k : ℤ)).eval x) =
      fun x : ℝ ↦
        _root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x +
          _root_.Real.sqrt (1 - x ^ 2) * Q.eval x * (U ℝ (k : ℤ)).eval x := by
    ext x; ring
  rw [heq, intervalIntegral.integral_add
    (intervalIntegrable_sqrt_one_sub_sq_mul_mul P (U ℝ (k : ℤ)))
    (intervalIntegrable_sqrt_one_sub_sq_mul_mul Q (U ℝ (k : ℤ)))]
  ring

/-- Linearity of `chebyshevIIBasisCoeff` in scalar multiplication. -/
theorem chebyshevIIBasisCoeff_C_mul (c : ℝ) (P : ℝ[X]) (k : ℕ) :
    chebyshevIIBasisCoeff (_root_.Polynomial.C c * P) k = c * chebyshevIIBasisCoeff P k := by
  simp only [chebyshevIIBasisCoeff_def, eval_mul, eval_C]
  have heq :
      (fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * (c * P.eval x) * (U ℝ (k : ℤ)).eval x) =
      fun x : ℝ ↦ c * (_root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x) := by
    ext x; ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

/-- `chebyshevIIBasisCoeff` picks out Kronecker deltas on the normalized basis `normalizedU`. -/
theorem chebyshevIIBasisCoeff_normalizedU (n k : ℕ) :
    chebyshevIIBasisCoeff (normalizedU ℝ n) k = if n = k then 1 else 0 := by
  rw [chebyshevIIBasisCoeff_def, integral_sqrt_one_sub_sq_mul_normalizedU_mul_U]
  split_ifs with h
  · subst h
    have hpi : _root_.Real.pi ≠ 0 := _root_.Real.pi_pos.ne'
    have hc : chebyshevIINormCoeff ℝ n ≠ 0 := chebyshevIINormCoeff_ne_zero ℝ n
    field_simp [hpi, hc]
  · simp

/-- `chebyshevIIBasisCoeff` vanishes for `k > natDegree P`. -/
theorem chebyshevIIBasisCoeff_of_natDegree_lt {P : ℝ[X]} {k : ℕ} (hk : P.natDegree < k) :
    chebyshevIIBasisCoeff P k = 0 := by
  rw [chebyshevIIBasisCoeff_def]
  have hzero : ∫ x in (-1 : ℝ)..1,
      _root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x = 0 := by
    have heq : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        _root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x =
          (chebyshevIINormCoeff ℝ k)⁻¹ *
            ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) * P.eval x *
              (jacobiPoly ℝ (1 / 2) (1 / 2) k).eval x) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hUk : (U ℝ (k : ℤ)).eval x =
          (chebyshevIINormCoeff ℝ k)⁻¹ * (jacobiPoly ℝ (1 / 2) (1 / 2) k).eval x := by
        have h := congrArg (_root_.Polynomial.eval x) (normalizedU_eq_jacobiPoly ℝ k)
        rw [normalizedU_def, eval_mul, eval_C] at h
        exact (eq_inv_mul_iff_mul_eq₀ (chebyshevIINormCoeff_ne_zero ℝ k)).mpr h
      rw [sqrt_one_sub_sq_eq_rpow hx.1 hx.2, hUk]
      ring
    have hdeg : P.degree < (k : WithBot ℕ) :=
      lt_of_le_of_lt _root_.Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hk)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_jacobiWeight_mul_poly_eq_zero (α := 1 / 2) (β := 1 / 2)
        (by norm_num) (by norm_num) k hdeg, mul_zero]
  rw [hzero, mul_zero]

/-- Reflection identity for `chebyshevIIBasisCoeff`:
`chebyshevIIBasisCoeff (P.comp (-X)) k = (-1)^k * chebyshevIIBasisCoeff P k`. -/
theorem chebyshevIIBasisCoeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    chebyshevIIBasisCoeff (P.comp (-X)) k = (-1 : ℝ) ^ k * chebyshevIIBasisCoeff P k := by
  rw [chebyshevIIBasisCoeff_def, chebyshevIIBasisCoeff_def]
  have hsub := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * P.eval x * (U ℝ (k : ℤ)).eval x)
    (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hsub
  have heq : ∀ x : ℝ,
      _root_.Real.sqrt (1 - x ^ 2) * (P.comp (-X)).eval x * (U ℝ (k : ℤ)).eval x =
        (-1 : ℝ) ^ k *
          (_root_.Real.sqrt (1 - (-x) ^ 2) * P.eval (-x) * (U ℝ (k : ℤ)).eval (-x)) := by
    intro x
    have hU : (U ℝ (k : ℤ)).eval (-x) = (-1 : ℝ) ^ k * (U ℝ (k : ℤ)).eval x := by
      have h := congrArg (_root_.Polynomial.eval x) (U_comp_neg_X ℝ k)
      simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using h
    rw [eval_comp, eval_neg, eval_X, neg_sq, hU]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination -(_root_.Real.sqrt (1 - x ^ 2) * P.eval (-x) *
      (U ℝ (k : ℤ)).eval x) * hsq
  simp_rw [heq, intervalIntegral.integral_const_mul, hsub]
  ring

/-- Every real polynomial `P` of degree at most `n` expands uniquely in the normalized
Chebyshev-II basis `normalizedU ℝ k`:
`P = ∑ k ∈ range (n + 1), C (chebyshevIIBasisCoeff P k) * normalizedU ℝ k`. -/
theorem poly_eq_sum_normalizedU {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) :
    P = ∑ k ∈ Finset.range (n + 1),
      _root_.Polynomial.C (chebyshevIIBasisCoeff P k) * normalizedU ℝ k := by
  suffices hex : ∃ c : ℕ → ℝ,
      P = ∑ k ∈ Finset.range (n + 1), _root_.Polynomial.C (c k) * normalizedU ℝ k by
    rcases hex with ⟨c, hc⟩
    have hcoeff : ∀ k ∈ Finset.range (n + 1), chebyshevIIBasisCoeff P k = c k := by
      intro k hk
      rw [hc]
      have hlin : ∀ s : Finset ℕ,
          chebyshevIIBasisCoeff (∑ j ∈ s, _root_.Polynomial.C (c j) * normalizedU ℝ j) k =
            ∑ j ∈ s, c j * chebyshevIIBasisCoeff (normalizedU ℝ j) k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp [chebyshevIIBasisCoeff_def]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, chebyshevIIBasisCoeff_add, chebyshevIIBasisCoeff_C_mul,
            ih, Finset.sum_insert ha]
      rw [hlin]
      simp [chebyshevIIBasisCoeff_normalizedU, hk]
    conv_lhs => rw [hc]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
  induction n generalizing P with
  | zero =>
    refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    rw [Finset.sum_range_one, normalizedU_zero, mul_one]
    exact _root_.Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
  | succ n ih =>
    let a : ℝ := P.coeff (n + 1) / (normalizedU ℝ (n + 1)).coeff (n + 1)
    let Q : ℝ[X] := P - _root_.Polynomial.C a * normalizedU ℝ (n + 1)
    have hlead : (normalizedU ℝ (n + 1)).coeff (n + 1) ≠ 0 := by
      rw [coeff_normalizedU_self]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hQdeg : Q.natDegree ≤ n := by
      refine _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      have hQcoeff : Q.coeff m = P.coeff m - a * (normalizedU ℝ (n + 1)).coeff m := by
        simp [Q, coeff_C_mul]
      rw [hQcoeff]
      by_cases hm1 : m = n + 1
      · subst hm1
        simp [a, div_mul_cancel₀ _ hlead]
      · have hgt : n + 1 < m := by omega
        rw [_root_.Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt),
          _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_normalizedU]; exact hgt)]
        ring
    rcases ih hQdeg with ⟨c, hc⟩
    refine ⟨fun k ↦ if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        _root_.Polynomial.C (if k = n + 1 then a else c k) * normalizedU ℝ k = Q := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ n + 1 := (Finset.mem_range.mp hk).ne
      simp [hne]
    rw [hsum]
    simp [Q]

/-- Top-degree Chebyshev-II basis coefficient equals the ratio of degree-`n` coefficients:
`chebyshevIIBasisCoeff P n = P.coeff n / (normalizedU ℝ n).coeff n` when `natDegree P ≤ n`. -/
theorem chebyshevIIBasisCoeff_top {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) :
    chebyshevIIBasisCoeff P n = P.coeff n / (normalizedU ℝ n).coeff n := by
  have hexp := congrArg (fun Q : ℝ[X] ↦ Q.coeff n) (poly_eq_sum_normalizedU hdeg)
  change P.coeff n = (_root_.Polynomial.lcoeff ℝ n) (∑ k ∈ Finset.range (n + 1),
    _root_.Polynomial.C (chebyshevIIBasisCoeff P k) * normalizedU ℝ k) at hexp
  rw [map_sum, Finset.sum_range_succ] at hexp
  simp only [_root_.Polynomial.lcoeff_apply] at hexp
  have hlt : ∑ k ∈ Finset.range n,
      (_root_.Polynomial.C (chebyshevIIBasisCoeff P k) * normalizedU ℝ k).coeff n = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [coeff_C_mul, _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_normalizedU]; exact Finset.mem_range.mp hk), mul_zero]
  rw [hlt, zero_add, coeff_C_mul] at hexp
  have hlead : (normalizedU ℝ n).coeff n ≠ 0 := by
    rw [coeff_normalizedU_self]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (eq_div_iff hlead).mpr hexp.symm

/-- Fundamental semicircle integration-by-parts identity on `[-1, 1]` for any polynomials `P, Q`. -/
theorem integral_sqrt_one_sub_sq_ibp (P Q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1,
      _root_.Real.sqrt (1 - x ^ 2) *
        ((1 - x ^ 2) * P.derivative.eval x * Q.eval x +
          (1 - x ^ 2) * P.eval x * Q.derivative.eval x -
          3 * x * P.eval x * Q.eval x) = 0 := by
  let F : ℝ → ℝ := fun x ↦
    (1 - x ^ 2) * _root_.Real.sqrt (1 - x ^ 2) * P.eval x * Q.eval x
  let f : ℝ → ℝ := fun x ↦
    _root_.Real.sqrt (1 - x ^ 2) *
      ((1 - x ^ 2) * P.derivative.eval x * Q.eval x +
        (1 - x ^ 2) * P.eval x * Q.derivative.eval x -
        3 * x * P.eval x * Q.eval x)
  have hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    have hF : Continuous F :=
      ((continuous_const.sub (continuous_pow 2)).mul
        (_root_.Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).mul
        P.continuous |>.mul Q.continuous
    exact hF.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
      convert h using 1
      ring
    have hsqrt : HasDerivAt (fun t : ℝ ↦ _root_.Real.sqrt (1 - t ^ 2))
        (1 / (2 * _root_.Real.sqrt (1 - x ^ 2)) * (-2 * x)) x :=
      (_root_.Real.hasDerivAt_sqrt hpos.ne').comp x hinner
    have hmul1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * _root_.Real.sqrt (1 - t ^ 2))
        ((-2 * x) * _root_.Real.sqrt (1 - x ^ 2) +
          (1 - x ^ 2) * (1 / (2 * _root_.Real.sqrt (1 - x ^ 2)) * (-2 * x))) x :=
      hinner.mul hsqrt
    have hmul1' : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * _root_.Real.sqrt (1 - t ^ 2))
        (-3 * x * _root_.Real.sqrt (1 - x ^ 2)) x := by
      convert hmul1 using 1
      have hsq_ne : _root_.Real.sqrt (1 - x ^ 2) ≠ 0 := (_root_.Real.sqrt_pos.mpr hpos).ne'
      have hsq : _root_.Real.sqrt (1 - x ^ 2) * _root_.Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 :=
        _root_.Real.mul_self_sqrt hpos.le
      field_simp [hsq_ne]
      linear_combination -x * hsq
    have hPQ :=
      (hmul1'.mul (_root_.Polynomial.hasDerivAt P x)).mul (_root_.Polynomial.hasDerivAt Q x)
    convert hPQ using 1
    simp only [f, Pi.mul_apply]
    ring
  have hint : IntervalIntegrable f MeasureTheory.volume (-1) 1 := by
    have hf : Continuous f :=
      (_root_.Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
        ((((continuous_const.sub (continuous_pow 2)).mul P.derivative.continuous).mul
          Q.continuous).add
          (((continuous_const.sub (continuous_pow 2)).mul P.continuous).mul
            Q.derivative.continuous) |>.sub
          (((continuous_const.mul continuous_id).mul P.continuous).mul Q.continuous))
    exact hf.intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hcont hderiv hint
  have hF1 : F 1 = 0 := by simp [F]
  have hFm1 : F (-1) = 0 := by simp [F]
  rw [hftc, hF1, hFm1, sub_self]

private lemma intervalIntegrable_sqrt_one_sub_sq_mul_X_mul_mul (P Q : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * x * P.eval x * Q.eval x)
      MeasureTheory.volume (-1) 1 := by
  have heq :
      (fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * x * P.eval x * Q.eval x) =
        fun x : ℝ ↦ _root_.Real.sqrt (1 - x ^ 2) * (X * P * Q).eval x := by
    ext x
    simp only [eval_mul, eval_X]
    ring
  rw [heq]
  exact intervalIntegrable_sqrt_one_sub_sq_mul_poly (X * P * Q)

/-- Semicircle integral of `U_n'(x) * U_k(x)` for `k < n`: vanishes when `n - k` is even,
and equals `π * (k + 1)` when `n - k` is odd. -/
theorem integral_sqrt_one_sub_sq_mul_deriv_U {n k : ℕ} (hk : k < n) :
    ∫ x in (-1 : ℝ)..1,
      _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
        if Even (n - k) then 0 else _root_.Real.pi * ((k : ℝ) + 1) := by
  have hderiv_step : ∀ m : ℕ,
      (U ℝ ((m + 2 : ℕ) : ℤ)).derivative - (U ℝ (m : ℤ)).derivative =
        _root_.Polynomial.C (2 * ((m : ℝ) + 2)) * U ℝ ((m + 1 : ℕ) : ℤ) := by
    intro m
    have hT := congrArg _root_.Polynomial.derivative (two_mul_T_eq_U_sub_U ℝ (m : ℤ))
    simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_sub,
      T_derivative_eq_U] at hT
    have harg1 : (m : ℤ) + 2 - 1 = ((m + 1 : ℕ) : ℤ) := by omega
    have harg2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
    rw [harg1, harg2] at hT
    rw [← hT]
    simp only [map_mul, map_add, map_natCast, map_ofNat]
    push_cast
    ring
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have hk0 : k = 0 := by omega
      subst hk0
      have heq : ∀ x : ℝ,
          _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (1 : ℤ)).derivative.eval x *
              (U ℝ (0 : ℤ)).eval x =
            2 * (_root_.Real.sqrt (1 - x ^ 2) * (U ℝ (0 : ℤ)).eval x *
              (U ℝ (0 : ℤ)).eval x) := by
        intro x
        rw [U_one, U_zero, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
          mul_one]
        simp only [eval_ofNat, eval_one]
        ring
      simp only [Nat.cast_one, Nat.cast_zero]
      rw [intervalIntegral.integral_congr (fun x _ ↦ heq x), intervalIntegral.integral_const_mul,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, integral_sqrt_one_sub_sq_mul_U_mul_U 0 0]
      have hodd : ¬ Even (1 - 0) := by decide
      simp only [↓reduceIte, hodd, zero_add, mul_one]
      ring
    | m + 2 =>
      have hrel : ∀ x : ℝ,
          _root_.Real.sqrt (1 - x ^ 2) * (U ℝ ((m + 2 : ℕ) : ℤ)).derivative.eval x *
              (U ℝ (k : ℤ)).eval x =
            _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (m : ℤ)).derivative.eval x *
                (U ℝ (k : ℤ)).eval x +
              (2 * ((m : ℝ) + 2)) *
                (_root_.Real.sqrt (1 - x ^ 2) * (U ℝ ((m + 1 : ℕ) : ℤ)).eval x *
                  (U ℝ (k : ℤ)).eval x) := by
        intro x
        have hx := congrArg (_root_.Polynomial.eval x) (hderiv_step m)
        simp only [eval_sub, eval_mul, eval_C] at hx
        linear_combination _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (k : ℤ)).eval x * hx
      simp_rw [hrel]
      rw [intervalIntegral.integral_add
        (intervalIntegrable_sqrt_one_sub_sq_mul_mul (U ℝ (m : ℤ)).derivative (U ℝ (k : ℤ)))
        ((intervalIntegrable_sqrt_one_sub_sq_mul_mul
          (U ℝ ((m + 1 : ℕ) : ℤ)) (U ℝ (k : ℤ))).const_mul _),
        intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_mul_U_mul_U]
      by_cases hkm : k = m + 1
      · subst hkm
        have hzero : ∫ x in (-1 : ℝ)..1,
            _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (m : ℤ)).derivative.eval x *
              (U ℝ ((m + 1 : ℕ) : ℤ)).eval x = 0 := by
          have hdeg : ((U ℝ (m : ℤ)).derivative).natDegree < m + 1 := by
            calc ((U ℝ (m : ℤ)).derivative).natDegree ≤ (U ℝ (m : ℤ)).natDegree - 1 :=
                  _root_.Polynomial.natDegree_derivative_le _
              _ = m - 1 := by rw [natDegree_U_natCast]
              _ < m + 1 := by omega
          have hcb := chebyshevIIBasisCoeff_of_natDegree_lt hdeg
          rw [chebyshevIIBasisCoeff_def] at hcb
          have hne : (2 / _root_.Real.pi) * (chebyshevIINormCoeff ℝ (m + 1))⁻¹ ≠ 0 :=
            mul_ne_zero (div_ne_zero two_ne_zero _root_.Real.pi_pos.ne')
              (inv_ne_zero (chebyshevIINormCoeff_ne_zero ℝ (m + 1)))
          exact (mul_eq_zero.mp hcb).resolve_left hne
        rw [hzero, zero_add]
        have hodd : ¬ Even (m + 2 - (m + 1)) := by
          rw [show m + 2 - (m + 1) = 1 by omega]; decide
        simp only [hodd, ↓reduceIte]
        push_cast; ring
      · have hne_km : m + 1 ≠ k := fun h ↦ hkm h.symm
        simp only [hne_km, ↓reduceIte, mul_zero, add_zero]
        by_cases hkeq : k = m
        · subst hkeq
          have hzero : ∫ x in (-1 : ℝ)..1,
              _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (k : ℤ)).derivative.eval x *
                (U ℝ (k : ℤ)).eval x = 0 := by
            by_cases hk0 : k = 0
            · subst hk0; simp [U_zero]
            · have hdeg : ((U ℝ (k : ℤ)).derivative).natDegree < k := by
                calc ((U ℝ (k : ℤ)).derivative).natDegree ≤ (U ℝ (k : ℤ)).natDegree - 1 :=
                      _root_.Polynomial.natDegree_derivative_le _
                  _ = k - 1 := by rw [natDegree_U_natCast]
                  _ < k := by omega
              have hcb := chebyshevIIBasisCoeff_of_natDegree_lt hdeg
              rw [chebyshevIIBasisCoeff_def] at hcb
              have hne : (2 / _root_.Real.pi) * (chebyshevIINormCoeff ℝ k)⁻¹ ≠ 0 :=
                mul_ne_zero (div_ne_zero two_ne_zero _root_.Real.pi_pos.ne')
                  (inv_ne_zero (chebyshevIINormCoeff_ne_zero ℝ k))
              exact (mul_eq_zero.mp hcb).resolve_left hne
          rw [hzero]
          have hev : Even (k + 2 - k) := by rw [show k + 2 - k = 2 by omega]; decide
          simp only [hev, ↓reduceIte]
        · have hklt : k < m := by omega
          rw [ih m (by omega) hklt]
          have hpar : Even (m + 2 - k) ↔ Even (m - k) := by
            rw [show m + 2 - k = (m - k) + 2 by omega]
            exact Nat.even_add.trans (by simp)
          simp [hpar]

/-- Semicircle integral of `x * U_n'(x) * U_k(x)` for `k < n`: equals `π * (k + 1)` when `n - k`
is even, and `0` when `n - k` is odd. -/
theorem integral_sqrt_one_sub_sq_mul_X_mul_deriv_U {n k : ℕ} (hk : k < n) :
    ∫ x in (-1 : ℝ)..1,
      _root_.Real.sqrt (1 - x ^ 2) * x *
          (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
        if Even (n - k) then _root_.Real.pi * ((k : ℝ) + 1) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : ∀ x : ℝ,
        _root_.Real.sqrt (1 - x ^ 2) * x *
            (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (0 : ℤ)).eval x =
          (1 / 2 : ℝ) *
            (_root_.Real.sqrt (1 - x ^ 2) *
              (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (1 : ℤ)).eval x) := by
      intro x
      rw [U_zero, U_one, eval_one, eval_mul, eval_ofNat, eval_X]
      ring
    rw [Nat.cast_zero, intervalIntegral.integral_congr (fun x _ ↦ heq x),
      intervalIntegral.integral_const_mul]
    by_cases hn1 : n = 1
    · subst hn1
      have hzero : ∫ x in (-1 : ℝ)..1,
          _root_.Real.sqrt (1 - x ^ 2) *
            (U ℝ (1 : ℤ)).derivative.eval x * (U ℝ (1 : ℤ)).eval x = 0 := by
        have heq1 : ∀ x : ℝ,
            _root_.Real.sqrt (1 - x ^ 2) *
                (U ℝ (1 : ℤ)).derivative.eval x * (U ℝ (1 : ℤ)).eval x =
              2 * (_root_.Real.sqrt (1 - x ^ 2) *
                (U ℝ (0 : ℤ)).eval x * (U ℝ (1 : ℤ)).eval x) := by
          intro x
          rw [U_one, U_zero, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
            mul_one]
          simp only [eval_ofNat, eval_one, eval_mul, eval_X]
          ring
        rw [intervalIntegral.integral_congr (fun x _ ↦ heq1 x),
          intervalIntegral.integral_const_mul,
          show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
          integral_sqrt_one_sub_sq_mul_U_mul_U 0 1]
        simp
      rw [Nat.cast_one, hzero, mul_zero]
      have hodd : ¬ Even (1 - 0) := by decide
      simp only [hodd, ↓reduceIte]
    · have h1n : 1 < n := by omega
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, integral_sqrt_one_sub_sq_mul_deriv_U h1n]
      have hpar : Even (n - 1) ↔ ¬ Even (n - 0) := by
        rw [Nat.sub_zero, show n = (n - 1) + 1 by omega]
        simp [Nat.even_add_one]
      by_cases hev : Even (n - 0)
      · have hnot : ¬ Even (n - 1) := hpar.not.mpr (not_not.mpr hev)
        simp only [hev, hnot, ↓reduceIte]
        push_cast; ring
      · have hev1 : Even (n - 1) := hpar.mpr hev
        simp only [hev, hev1, ↓reduceIte, mul_zero]
  · have hrec : ∀ x : ℝ,
        2 * x * (U ℝ (k : ℤ)).eval x =
          (U ℝ ((k + 1 : ℕ) : ℤ)).eval x + (U ℝ ((k - 1 : ℕ) : ℤ)).eval x := by
      intro x
      have h := congrArg (_root_.Polynomial.eval x) (U_add_one ℝ (k : ℤ))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
      have ha1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      have ha2 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
      rw [ha1, ha2] at h
      linarith
    have heq : ∀ x : ℝ,
        _root_.Real.sqrt (1 - x ^ 2) * x *
            (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
          (1 / 2 : ℝ) *
            (_root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).derivative.eval x *
                (U ℝ ((k + 1 : ℕ) : ℤ)).eval x +
              _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).derivative.eval x *
                (U ℝ ((k - 1 : ℕ) : ℤ)).eval x) := by
      intro x
      linear_combination (1 / 2 : ℝ) * _root_.Real.sqrt (1 - x ^ 2) *
        (U ℝ (n : ℤ)).derivative.eval x * hrec x
    simp_rw [heq, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_sqrt_one_sub_sq_mul_mul
        (U ℝ (n : ℤ)).derivative (U ℝ ((k + 1 : ℕ) : ℤ)))
      (intervalIntegrable_sqrt_one_sub_sq_mul_mul
        (U ℝ (n : ℤ)).derivative (U ℝ ((k - 1 : ℕ) : ℤ)))]
    rw [integral_sqrt_one_sub_sq_mul_deriv_U (by omega : k - 1 < n)]
    by_cases hkn : k + 1 = n
    · have hzero : ∫ x in (-1 : ℝ)..1,
          _root_.Real.sqrt (1 - x ^ 2) * (U ℝ (n : ℤ)).derivative.eval x *
            (U ℝ ((k + 1 : ℕ) : ℤ)).eval x = 0 := by
        rw [hkn]
        have hdeg : ((U ℝ (n : ℤ)).derivative).natDegree < n := by
          calc ((U ℝ (n : ℤ)).derivative).natDegree ≤ (U ℝ (n : ℤ)).natDegree - 1 :=
                _root_.Polynomial.natDegree_derivative_le _
            _ = n - 1 := by rw [natDegree_U_natCast]
            _ < n := by omega
        have hcb := chebyshevIIBasisCoeff_of_natDegree_lt hdeg
        rw [chebyshevIIBasisCoeff_def] at hcb
        have hne : (2 / _root_.Real.pi) * (chebyshevIINormCoeff ℝ n)⁻¹ ≠ 0 :=
          mul_ne_zero (div_ne_zero two_ne_zero _root_.Real.pi_pos.ne')
            (inv_ne_zero (chebyshevIINormCoeff_ne_zero ℝ n))
        exact (mul_eq_zero.mp hcb).resolve_left hne
      rw [hzero, zero_add]
      have hev1 : Even (n - (k - 1)) := by
        rw [show n - (k - 1) = 2 by omega]; decide
      have hodd : ¬ Even (n - k) := by
        rw [show n - k = 1 by omega]; decide
      simp [hev1, hodd]
    · have hk1lt : k + 1 < n := by omega
      rw [integral_sqrt_one_sub_sq_mul_deriv_U hk1lt]
      have hpar1 : Even (n - (k + 1)) ↔ ¬ Even (n - k) := by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this]; simp [Nat.even_add_one]
      have hpar2 : Even (n - (k - 1)) ↔ ¬ Even (n - k) := by
        have : n - (k - 1) = (n - k) + 1 := by omega
        rw [this]; simp [Nat.even_add_one]
      by_cases hev : Even (n - k)
      · have hn1 : ¬ Even (n - (k + 1)) := hpar1.not.mpr (not_not.mpr hev)
        have hn2 : ¬ Even (n - (k - 1)) := hpar2.not.mpr (not_not.mpr hev)
        simp only [hev, hn1, hn2, ↓reduceIte]
        have hkc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hk0)
        push_cast [hkc]
        ring
      · have he1 : Even (n - (k + 1)) := hpar1.mpr hev
        have he2 : Even (n - (k - 1)) := hpar2.mpr hev
        simp [hev, he1, he2]

/-- Semicircle integral of `(x - 1) * U_n'(x) * U_k(x)` for `k < n`:
`∫ x in -1..1, √(1 - x^2) * (x - 1) * U_n'(x) * U_k(x) = (-1)^(n - k) * π * (k + 1)`. -/
theorem integral_sqrt_one_sub_sq_mul_sub_one_mul_deriv_U {n k : ℕ} (hk : k < n) :
    ∫ x in (-1 : ℝ)..1,
      _root_.Real.sqrt (1 - x ^ 2) * (x - 1) *
          (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
        (-1 : ℝ) ^ (n - k) * _root_.Real.pi * ((k : ℝ) + 1) := by
  have hsplit : ∀ x : ℝ,
      _root_.Real.sqrt (1 - x ^ 2) * (x - 1) *
          (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
        _root_.Real.sqrt (1 - x ^ 2) * x *
            (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x -
          _root_.Real.sqrt (1 - x ^ 2) *
            (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x := by
    intro x; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub
      (intervalIntegrable_sqrt_one_sub_sq_mul_X_mul_mul (U ℝ (n : ℤ)).derivative (U ℝ (k : ℤ)))
      (intervalIntegrable_sqrt_one_sub_sq_mul_mul (U ℝ (n : ℤ)).derivative (U ℝ (k : ℤ))),
    integral_sqrt_one_sub_sq_mul_X_mul_deriv_U hk, integral_sqrt_one_sub_sq_mul_deriv_U hk]
  by_cases hev : Even (n - k)
  · simp only [hev, ↓reduceIte, hev.neg_one_pow]; ring
  · simp only [hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring

/-- Semicircle integral of `(x + 1) * U_n'(x) * U_k(x)` for `k < n`:
`∫ x in -1..1, √(1 - x^2) * (x + 1) * U_n'(x) * U_k(x) = π * (k + 1)`. -/
theorem integral_sqrt_one_sub_sq_mul_add_one_mul_deriv_U {n k : ℕ} (hk : k < n) :
    ∫ x in (-1 : ℝ)..1,
      _root_.Real.sqrt (1 - x ^ 2) * (x + 1) *
          (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
        _root_.Real.pi * ((k : ℝ) + 1) := by
  have hsplit : ∀ x : ℝ,
      _root_.Real.sqrt (1 - x ^ 2) * (x + 1) *
          (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x =
        _root_.Real.sqrt (1 - x ^ 2) * x *
            (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x +
          _root_.Real.sqrt (1 - x ^ 2) *
            (U ℝ (n : ℤ)).derivative.eval x * (U ℝ (k : ℤ)).eval x := by
    intro x; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_sqrt_one_sub_sq_mul_X_mul_mul (U ℝ (n : ℤ)).derivative (U ℝ (k : ℤ)))
      (intervalIntegrable_sqrt_one_sub_sq_mul_mul (U ℝ (n : ℤ)).derivative (U ℝ (k : ℤ))),
    integral_sqrt_one_sub_sq_mul_X_mul_deriv_U hk, integral_sqrt_one_sub_sq_mul_deriv_U hk]
  by_cases hev : Even (n - k)
  · simp only [hev, ↓reduceIte]; ring
  · simp only [hev, ↓reduceIte]; ring

end PaperLib.Polynomial.Chebyshev
