module

public import PaperLib.Analysis.Approximation.LegendreBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shifted Legendre Basis on `[0, 1]` and $L^2((0, 1))$ Parseval Expansions

Develops the explicit shifted Legendre polynomials `Polynomial.shiftedLegendrePoly K n` on `[0, 1]`
over any field `K` of characteristic zero as the specialization `a = b = 1` of
`Polynomial.shiftedJacobiPoly`, establishes their explicit binomial sum, endpoint evaluations at `0`
and `1`, `X ↦ 1 - X` reflection symmetry, exact degree, bridge to real classical Legendre
polynomials and `Polynomial.shiftedLegendreOrthonormal`, uniform bound `|P_n^*(x)| ≤ 1` on `[0, 1]`,
and $L^2$ orthogonality on `(0, 1)`.

Bridges `Polynomial.shiftedLegendrePoly ℝ` to the complete orthonormal Hilbert basis
`Polynomial.shiftedLegendreHilbertBasis` of $L^2((0, 1))$ (from
`PaperLib.Analysis.Approximation.LegendreBasis`) and derives unconditional Parseval
second-moment, polarized inner-product, and $L^2((0, 1))$ difference ($L$-moment) series
identities, together with concrete linear and quadratic non-vacuity witnesses.

## Main declarations

* **Shifted Legendre polynomials**: `Polynomial.shiftedLegendrePoly`,
  `Polynomial.shiftedLegendrePoly_def`, `Polynomial.shiftedLegendrePoly_eq_jacobiPoly_comp`,
  `Polynomial.shiftedLegendrePoly_zero`, `Polynomial.shiftedLegendrePoly_one`,
  `Polynomial.shiftedLegendrePoly_two`, `Polynomial.shiftedLegendrePoly_eq_sum`,
  `Polynomial.coeff_shiftedLegendrePoly`, `Polynomial.coeff_shiftedLegendrePoly_self`,
  `Polynomial.shiftedLegendrePoly_comp_one_sub_X`, `Polynomial.shiftedLegendrePoly_eval_one_sub`,
  `Polynomial.eval_one_shiftedLegendrePoly`, `Polynomial.eval_zero_shiftedLegendrePoly`,
  `Polynomial.natDegree_shiftedLegendrePoly`, `Polynomial.degree_shiftedLegendrePoly`,
  `Polynomial.shiftedLegendrePoly_ne_zero`.
* **Real bridge & orthogonality**: `Polynomial.eval_shiftedLegendrePoly_eq_eval_legendre`,
  `Polynomial.shiftedLegendreOrthonormal_eq_sqrt_mul_eval`,
  `Polynomial.eval_shiftedLegendrePoly_eq_div_sqrt`,
  `Polynomial.abs_shiftedLegendrePoly_eval_le_one`,
  `Polynomial.intervalIntegral_shiftedLegendrePoly_mul`,
  `Polynomial.integral_Ioo_shiftedLegendrePoly_mul`,
  `Polynomial.integral_Icc_shiftedLegendrePoly_mul`,
  `Polynomial.integral_Ioo_shiftedLegendreOrthonormal_mul`.
* **Hilbert basis of $L^2((0, 1))$**: `Polynomial.memLp_shiftedLegendrePoly_Ioo`,
  `Polynomial.memLp_shiftedLegendreOrthonormal_Ioo`,
  `Polynomial.coeFn_shiftedLegendreHilbertBasis`,
  `Polynomial.shiftedLegendreHilbertBasis_repr_eq_integral`,
  `Polynomial.shiftedLegendreHilbertBasis_repr_toLp_eq`,
  `Polynomial.ae_eq_zero_on_Ioo_of_forall_integral_shiftedLegendrePoly_mul_eq_zero`.
* **Unconditional Parseval & $L$-moment identities**:
  `Polynomial.hasSum_mul_sq_integral_Ioo_shiftedLegendrePoly`,
  `Polynomial.summable_mul_sq_integral_Ioo_shiftedLegendrePoly`,
  `Polynomial.integral_sq_Ioo_eq_tsum_shiftedLegendrePoly`,
  `Polynomial.hasSum_mul_integral_Ioo_shiftedLegendrePoly`,
  `Polynomial.summable_mul_integral_Ioo_shiftedLegendrePoly`,
  `Polynomial.integral_mul_Ioo_eq_tsum_shiftedLegendrePoly`,
  `Polynomial.integral_sub_sq_Ioo_eq_tsum_shiftedLegendrePoly`,
  `Polynomial.integral_sub_sq_Ioo_eq_tsum_shiftedLegendrePoly_succ`.
* **Witnesses**: `Polynomial.shiftedLegendre_quadratic_moments_witness`,
  `Polynomial.shiftedLegendre_linear_sub_quadratic_parseval_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

/-! ### 1. Explicit Shifted Legendre Polynomials on `[0, 1]` -/

section ShiftedLegendrePoly

variable (K : Type*) [Field K] [CharZero K]

/-- The `n`-th shifted Legendre polynomial on `[0, 1]` over a characteristic-zero field `K`,
defined as the `(1, 1)` shifted Jacobi polynomial `P_n^{(0, 0)}(2 X - 1)`. -/
def shiftedLegendrePoly (n : ℕ) : K[X] :=
  shiftedJacobiPoly K 1 1 n

/-- Definitional formula for `Polynomial.shiftedLegendrePoly`. -/
theorem shiftedLegendrePoly_def (n : ℕ) :
    shiftedLegendrePoly K n = shiftedJacobiPoly K 1 1 n := by rfl

/-- Bridge expressing `shiftedLegendrePoly K n` as `(jacobiPoly K 0 0 n).comp (C 2 * X - 1)`. -/
theorem shiftedLegendrePoly_eq_jacobiPoly_comp (n : ℕ) :
    shiftedLegendrePoly K n = (jacobiPoly K 0 0 n).comp (C 2 * X - 1) := by
  rw [shiftedLegendrePoly_def, shiftedJacobiPoly_def, sub_self]

/-- The degree-0 shifted Legendre polynomial is `1`. -/
@[simp]
theorem shiftedLegendrePoly_zero : shiftedLegendrePoly K 0 = 1 := by
  simp [shiftedLegendrePoly_def]

/-- Explicit binomial expansion of `shiftedLegendrePoly K n`:
`P_n^*(X) = ∑ j ≤ n, (-1)^(n - j) * C(n, j) * C(n + j, j) * X^j`. -/
theorem shiftedLegendrePoly_eq_sum (n : ℕ) :
    shiftedLegendrePoly K n = ∑ j ∈ Finset.range (n + 1),
      C ((-1 : K) ^ (n - j) * ((n.choose j : K) * ((n + j).choose j : K))) * X ^ j := by
  rw [shiftedLegendrePoly_def, shiftedJacobiPoly_eq_sum_pow_X]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (1 : K) + (n : K) - 1 = (n : K) := by ring
  have h2 : (1 : K) + 1 + (n : K) + (j : K) - 2 = ((n + j : ℕ) : K) := by
    push_cast; ring
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hjn, mul_assoc]

/-- The degree-1 shifted Legendre polynomial is `2 * X - 1`. -/
@[simp]
theorem shiftedLegendrePoly_one : shiftedLegendrePoly K 1 = 2 * X - 1 := by
  rw [shiftedLegendrePoly_eq_sum, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, mul_one, one_mul, map_neg, map_one]
  rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.choose_one_right, Nat.cast_ofNat, C_ofNat]
  ring

/-- The degree-2 shifted Legendre polynomial is `6 * X ^ 2 - 6 * X + 1`. -/
@[simp]
theorem shiftedLegendrePoly_two : shiftedLegendrePoly K 2 = 6 * X ^ 2 - 6 * X + 1 := by
  rw [shiftedLegendrePoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, mul_one, one_mul, show (-1 : K) ^ 2 = 1 by norm_num, map_one]
  rw [show 2 - 1 = 1 by rfl, show Nat.choose 2 1 = 2 by decide,
    show Nat.choose (2 + 1) 1 = 3 by decide, show Nat.choose (2 + 2) 2 = 6 by decide]
  push_cast
  simp only [pow_one, map_neg, map_mul, map_ofNat, C_1]
  ring

/-- Monomial coefficient `(shiftedLegendrePoly K n).coeff j`. -/
theorem coeff_shiftedLegendrePoly (n j : ℕ) :
    (shiftedLegendrePoly K n).coeff j =
      if j ≤ n then (-1 : K) ^ (n - j) * ((n.choose j : K) * ((n + j).choose j : K)) else 0 := by
  rw [shiftedLegendrePoly_eq_sum, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hjn
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right hij.symm)
      (fun hj ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hj),
      ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hij ↦ by
      subst hij
      exact hjn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Leading degree-`n` coefficient of `shiftedLegendrePoly K n`: `((2 * n).choose n : K)`. -/
theorem coeff_shiftedLegendrePoly_self (n : ℕ) :
    (shiftedLegendrePoly K n).coeff n = ((2 * n).choose n : K) := by
  rw [coeff_shiftedLegendrePoly, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul,
    Nat.choose_self, Nat.cast_one, one_mul, two_mul]

/-- Reflection symmetry `P_n^*(1 - X) = (-1)^n P_n^*(X)` in `K[X]`. -/
theorem shiftedLegendrePoly_comp_one_sub_X (n : ℕ) :
    (shiftedLegendrePoly K n).comp (1 - X) = C ((-1 : K) ^ n) * shiftedLegendrePoly K n := by
  have hlin : (C (2 : K) * X - 1).comp (1 - X) = (-X).comp (C (2 : K) * X - 1) := by
    simp only [sub_comp, mul_comp, C_comp, X_comp, one_comp, neg_comp]
    rw [C_ofNat]
    ring
  rw [shiftedLegendrePoly_eq_jacobiPoly_comp, comp_assoc, hlin, ← comp_assoc,
    jacobiPoly_comp_neg_X, mul_comp, C_comp, ← shiftedLegendrePoly_eq_jacobiPoly_comp]

/-- Pointwise reflection symmetry `P_n^*(1 - x) = (-1)^n P_n^*(x)` in `K`. -/
theorem shiftedLegendrePoly_eval_one_sub (n : ℕ) (x : K) :
    (shiftedLegendrePoly K n).eval (1 - x) = (-1 : K) ^ n * (shiftedLegendrePoly K n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (shiftedLegendrePoly_comp_one_sub_X K n)

/-- Right-endpoint evaluation `(shiftedLegendrePoly K n).eval 1 = 1`. -/
@[simp]
theorem eval_one_shiftedLegendrePoly (n : ℕ) : (shiftedLegendrePoly K n).eval 1 = 1 := by
  rw [shiftedLegendrePoly_eq_jacobiPoly_comp, eval_comp, eval_sub, eval_mul, eval_C, eval_X,
    eval_one, show (2 : K) * 1 - 1 = 1 by ring, eval_one_jacobiPoly, zero_add,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Left-endpoint evaluation `(shiftedLegendrePoly K n).eval 0 = (-1 : K) ^ n`. -/
@[simp]
theorem eval_zero_shiftedLegendrePoly (n : ℕ) :
    (shiftedLegendrePoly K n).eval 0 = (-1 : K) ^ n := by
  simpa only [sub_self, eval_one_shiftedLegendrePoly, mul_one] using
    shiftedLegendrePoly_eval_one_sub K n 1

/-- Exact natural degree `(shiftedLegendrePoly K n).natDegree = n`. -/
@[simp]
theorem natDegree_shiftedLegendrePoly (n : ℕ) : (shiftedLegendrePoly K n).natDegree = n := by
  rw [shiftedLegendrePoly_def]
  refine natDegree_shiftedJacobiPoly K 1 1 n fun k _ ↦ ?_
  have hne : ((k + n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  convert hne using 1
  push_cast
  ring

/-- Nonvanishing of `shiftedLegendrePoly K n`. -/
@[simp]
theorem shiftedLegendrePoly_ne_zero (n : ℕ) : shiftedLegendrePoly K n ≠ 0 := by
  intro h0
  have h1 := eval_one_shiftedLegendrePoly K n
  rw [h0, eval_zero] at h1
  exact zero_ne_one h1

/-- Exact degree `(shiftedLegendrePoly K n).degree = (n : WithBot ℕ)`. -/
@[simp]
theorem degree_shiftedLegendrePoly (n : ℕ) :
    (shiftedLegendrePoly K n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (shiftedLegendrePoly_ne_zero K n), natDegree_shiftedLegendrePoly]

end ShiftedLegendrePoly

/-! ### 2. Real Legendre Bridge, `[0, 1]` Bound, and `(0, 1)` Orthogonality -/

section RealBridgeAndOrthogonality

/-- Evaluation bridge between `shiftedLegendrePoly ℝ n` and `Polynomial.legendre n`:
`(shiftedLegendrePoly ℝ n).eval x = (legendre n).eval (2 * x - 1)`. -/
theorem eval_shiftedLegendrePoly_eq_eval_legendre (n : ℕ) (x : ℝ) :
    (shiftedLegendrePoly ℝ n).eval x = (legendre n).eval (2 * x - 1) := by
  rw [legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
    show ((2 * x - 1) + 1) / 2 = x by ring, shiftedLegendrePoly_eq_sum ℝ n, eval_finsetSum,
    aeval_def, eval₂_eq_sum_range, natDegree_shiftedLegendre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n + j).choose n = (n + j).choose j := by
    rw [← Nat.choose_symm (Nat.le_add_right n j), Nat.add_sub_cancel_left]
  rw [coeff_shiftedLegendre n j, eval_mul, eval_C, eval_pow, eval_X, hch]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - j) := by
    rw [← pow_add, show j + n = (n - j) + 2 * j by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rw [← hpow]
  ring

/-- Pointwise relation between `shiftedLegendreOrthonormal n` and `shiftedLegendrePoly ℝ n`. -/
theorem shiftedLegendreOrthonormal_eq_sqrt_mul_eval (n : ℕ) (x : ℝ) :
    shiftedLegendreOrthonormal n x =
      Real.sqrt (2 * (n : ℝ) + 1) * (shiftedLegendrePoly ℝ n).eval x := by
  rw [shiftedLegendreOrthonormal_apply, eval_shiftedLegendrePoly_eq_eval_legendre]

/-- Inverse pointwise relation expressing `(shiftedLegendrePoly ℝ n).eval x` in terms of
`shiftedLegendreOrthonormal n x`. -/
theorem eval_shiftedLegendrePoly_eq_div_sqrt (n : ℕ) (x : ℝ) :
    (shiftedLegendrePoly ℝ n).eval x =
      shiftedLegendreOrthonormal n x / Real.sqrt (2 * (n : ℝ) + 1) := by
  have hpos : 0 < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [shiftedLegendreOrthonormal_eq_sqrt_mul_eval, mul_div_cancel_left₀ _ hpos.ne']

/-- Uniform pointwise bound `|(shiftedLegendrePoly ℝ n).eval x| ≤ 1` for all `x ∈ [0, 1]`. -/
theorem abs_shiftedLegendrePoly_eval_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(shiftedLegendrePoly ℝ n).eval x| ≤ 1 := by
  rw [eval_shiftedLegendrePoly_eq_eval_legendre]
  exact abs_legendre_eval_le_one n ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Interval-integral orthogonality and squared $L^2((0, 1))$ norm of `shiftedLegendrePoly ℝ`:
`∫ x in 0..1, P_m^*(x) * P_k^*(x) = if m = k then (2 * m + 1)⁻¹ else 0`. -/
theorem intervalIntegral_shiftedLegendrePoly_mul (m k : ℕ) :
    ∫ x in (0 : ℝ)..1, (shiftedLegendrePoly ℝ m).eval x * (shiftedLegendrePoly ℝ k).eval x =
      if m = k then (2 * (m : ℝ) + 1)⁻¹ else 0 := by
  have hfun : (fun x : ℝ ↦ (shiftedLegendrePoly ℝ m).eval x * (shiftedLegendrePoly ℝ k).eval x) =
      fun x : ℝ ↦ (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1))⁻¹ *
        (shiftedLegendreOrthonormal m x * shiftedLegendreOrthonormal k x) := by
    ext x
    have hm : 0 < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hk : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [shiftedLegendreOrthonormal_eq_sqrt_mul_eval, shiftedLegendreOrthonormal_eq_sqrt_mul_eval]
    field_simp [hm.ne', hk.ne']
  rw [hfun, intervalIntegral.integral_const_mul, integral_shiftedLegendreOrthonormal_mul]
  split_ifs with hmk
  · subst hmk
    have hm_nn : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
    rw [mul_one, Real.mul_self_sqrt hm_nn]
  · simp

/-- Open-interval `Set.Ioo 0 1` orthogonality and squared $L^2$ norm of
`shiftedLegendrePoly ℝ`. -/
theorem integral_Ioo_shiftedLegendrePoly_mul (m k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
        (shiftedLegendrePoly ℝ m).eval x * (shiftedLegendrePoly ℝ k).eval x =
      if m = k then (2 * (m : ℝ) + 1)⁻¹ else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_shiftedLegendrePoly_mul]

/-- Closed-interval `Set.Icc 0 1` orthogonality and squared $L^2$ norm of
`shiftedLegendrePoly ℝ`. -/
theorem integral_Icc_shiftedLegendrePoly_mul (m k : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        (shiftedLegendrePoly ℝ m).eval x * (shiftedLegendrePoly ℝ k).eval x =
      if m = k then (2 * (m : ℝ) + 1)⁻¹ else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_shiftedLegendrePoly_mul]

/-- Open-interval `Set.Ioo 0 1` orthonormality of `shiftedLegendreOrthonormal`. -/
theorem integral_Ioo_shiftedLegendreOrthonormal_mul (m k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, shiftedLegendreOrthonormal m x * shiftedLegendreOrthonormal k x =
      if m = k then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_shiftedLegendreOrthonormal_mul]

end RealBridgeAndOrthogonality

end Polynomial

/-! ### 3. Complete Hilbert Basis of `L²((0, 1))` -/

namespace Polynomial

section HilbertBasis

/-- Every shifted Legendre polynomial `(shiftedLegendrePoly ℝ k).eval` lies in
$L^2((0, 1))$. -/
theorem memLp_shiftedLegendrePoly_Ioo (k : ℕ) :
    MemLp (fun x : ℝ ↦ (shiftedLegendrePoly ℝ k).eval x) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_poly_eval (shiftedLegendrePoly ℝ k)

/-- Every orthonormal shifted Legendre function `shiftedLegendreOrthonormal k` lies in
$L^2((0, 1))$. -/
theorem memLp_shiftedLegendreOrthonormal_Ioo (k : ℕ) :
    MemLp (shiftedLegendreOrthonormal k) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have h : shiftedLegendreOrthonormal k =
      fun x : ℝ ↦ Real.sqrt (2 * (k : ℝ) + 1) * (shiftedLegendrePoly ℝ k).eval x := by
    ext x
    exact shiftedLegendreOrthonormal_eq_sqrt_mul_eval k x
  rw [h]
  exact (memLp_shiftedLegendrePoly_Ioo k).const_mul (Real.sqrt (2 * (k : ℝ) + 1))

/-- Almost-everywhere representative on `(0, 1)` of the `k`-th basis vector of
`shiftedLegendreHilbertBasis`. -/
theorem coeFn_shiftedLegendreHilbertBasis (k : ℕ) :
    (shiftedLegendreHilbertBasis k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      shiftedLegendreOrthonormal k := by
  rw [shiftedLegendreHilbertBasis_apply]
  exact shiftedLegendreLp_apply_ae k

/-- Hilbert-basis coordinate formula for `f ∈ L²((0, 1))`:
`shiftedLegendreHilbertBasis.repr f k = √(2k + 1) ∫_{(0, 1)} f(x) P_k^*(x) dx`. -/
theorem shiftedLegendreHilbertBasis_repr_eq_integral
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (k : ℕ) :
    shiftedLegendreHilbertBasis.repr f k =
      Real.sqrt (2 * (k : ℝ) + 1) *
        ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * (shiftedLegendrePoly ℝ k).eval x := by
  rw [shiftedLegendreHilbertBasis.repr_apply_apply f k, MeasureTheory.L2.inner_def,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftedLegendreHilbertBasis k] with x hx
  rw [hx, shiftedLegendreOrthonormal_eq_sqrt_mul_eval, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Hilbert-basis coordinate formula for `hf.toLp f` when
`MemLp f 2 (volume.restrict (Ioo 0 1))`. -/
theorem shiftedLegendreHilbertBasis_repr_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (k : ℕ) :
    shiftedLegendreHilbertBasis.repr (hf.toLp f) k =
      Real.sqrt (2 * (k : ℝ) + 1) *
        ∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x := by
  rw [shiftedLegendreHilbertBasis_repr_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- **$L^2((0, 1))$ completeness criterion**: if `f ∈ L²((0, 1))` has vanishing shifted Legendre
moments `∫_{(0, 1)} f(x) P_k^*(x) dx = 0` for all `k : ℕ`, then `f = 0` almost everywhere on
`(0, 1)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_shiftedLegendrePoly_mul_eq_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hzero : ∀ k : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x = 0) :
    f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
  let F : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hf.toLp f
  have hrepr : shiftedLegendreHilbertBasis.repr F = 0 := by
    ext k
    rw [shiftedLegendreHilbertBasis_repr_toLp_eq hf k, hzero k, mul_zero, lp.coeFn_zero,
      Pi.zero_apply]
  have hF0 : F = 0 :=
    shiftedLegendreHilbertBasis.repr.injective (hrepr.trans (map_zero _).symm)
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hF0)

end HilbertBasis

/-! ### 4. Unconditional Parseval and $L$-Moment Series Identities on `(0, 1)` -/

section ParsevalAndLMoments

/-- **Unconditional Parseval `HasSum` identity on `(0, 1)`**: for any
`f ∈ L²((0, 1))` with shifted Legendre moments `c k = ∫_{(0, 1)} f(x) P_k^*(x) dx`, the weighted
squares `(2k + 1) (c k)^2` sum unconditionally to `∫_{(0, 1)} f(x)^2 dx`. -/
theorem hasSum_mul_sq_integral_Ioo_shiftedLegendrePoly {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) *
        (∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x) ^ 2)
      (∫ x in Set.Ioo (0 : ℝ) 1, f x ^ 2) := by
  let F : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hf.toLp f
  have hparseval := HilbertBasis.hasSum_norm_sq_inner shiftedLegendreHilbertBasis F
  have hnorm : ‖F‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, f x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq F]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hparseval
  refine hparseval.congr_fun fun k ↦ ?_
  rw [← shiftedLegendreHilbertBasis.repr_apply_apply F k,
    shiftedLegendreHilbertBasis_repr_toLp_eq hf k, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity)]

/-- Unconditional summability of `(2k + 1) * (∫_{(0, 1)} f(x) P_k^*(x) dx)^2` for
`f ∈ L²((0, 1))`. -/
theorem summable_mul_sq_integral_Ioo_shiftedLegendrePoly {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 1) *
      (∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x) ^ 2) :=
  (hasSum_mul_sq_integral_Ioo_shiftedLegendrePoly hf).summable

/-- **Unconditional Parseval identity on `(0, 1)`**: for any `f ∈ L²((0, 1))`,
`∫_{(0, 1)} f(x)^2 dx = ∑' k : ℕ, (2k + 1) (∫_{(0, 1)} f(x) P_k^*(x) dx)^2`. -/
theorem integral_sq_Ioo_eq_tsum_shiftedLegendrePoly {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x ^ 2 =
      ∑' k : ℕ, (2 * (k : ℝ) + 1) *
        (∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x) ^ 2 :=
  (hasSum_mul_sq_integral_Ioo_shiftedLegendrePoly hf).tsum_eq.symm

/-- **Polarized Parseval `HasSum` identity on `(0, 1)`** for `f, g ∈ L²((0, 1))`. -/
theorem hasSum_mul_integral_Ioo_shiftedLegendrePoly {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) *
        (∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x) *
        (∫ x in Set.Ioo (0 : ℝ) 1, g x * (shiftedLegendrePoly ℝ k).eval x))
      (∫ x in Set.Ioo (0 : ℝ) 1, f x * g x) := by
  let F : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hf.toLp f
  let G : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hg.toLp g
  have hpol := HilbertBasis.hasSum_inner_mul_inner shiftedLegendreHilbertBasis F G
  have hinner : inner ℝ F G = ∫ x in Set.Ioo (0 : ℝ) 1, f x * g x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hinner] at hpol
  refine hpol.congr_fun fun k ↦ ?_
  rw [show inner ℝ F (shiftedLegendreHilbertBasis k) =
        inner ℝ (shiftedLegendreHilbertBasis k) F from real_inner_comm _ _,
    ← shiftedLegendreHilbertBasis.repr_apply_apply F k,
    ← shiftedLegendreHilbertBasis.repr_apply_apply G k,
    shiftedLegendreHilbertBasis_repr_toLp_eq hf k,
    shiftedLegendreHilbertBasis_repr_toLp_eq hg k]
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Summability of the polarized shifted Legendre series for `f, g ∈ L²((0, 1))`. -/
theorem summable_mul_integral_Ioo_shiftedLegendrePoly {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 1) *
      (∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x) *
      (∫ x in Set.Ioo (0 : ℝ) 1, g x * (shiftedLegendrePoly ℝ k).eval x)) :=
  (hasSum_mul_integral_Ioo_shiftedLegendrePoly hf hg).summable

/-- **Polarized Parseval inner-product identity on `(0, 1)`**: for `f, g ∈ L²((0, 1))`,
`∫_{(0, 1)} f(x) g(x) dx = ∑' k : ℕ, (2k + 1) c_f(k) c_g(k)`. -/
theorem integral_mul_Ioo_eq_tsum_shiftedLegendrePoly {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x * g x =
      ∑' k : ℕ, (2 * (k : ℝ) + 1) *
        (∫ x in Set.Ioo (0 : ℝ) 1, f x * (shiftedLegendrePoly ℝ k).eval x) *
        (∫ x in Set.Ioo (0 : ℝ) 1, g x * (shiftedLegendrePoly ℝ k).eval x) :=
  (hasSum_mul_integral_Ioo_shiftedLegendrePoly hf hg).tsum_eq.symm

/-- **$L^2((0, 1))$ difference / $L$-moment Parseval identity** (`0`-indexed): for
`f₁, f₀ ∈ L²((0, 1))`,
`∫_{(0, 1)} (f₁(x) - f₀(x))^2 dx = ∑' k : ℕ, (2k + 1) (c₁(k) - c₀(k))^2`. -/
theorem integral_sub_sq_Ioo_eq_tsum_shiftedLegendrePoly {f₁ f₀ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf₀ : MemLp f₀ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (f₁ x - f₀ x) ^ 2 =
      ∑' k : ℕ, (2 * (k : ℝ) + 1) *
        ((∫ x in Set.Ioo (0 : ℝ) 1, f₁ x * (shiftedLegendrePoly ℝ k).eval x) -
          (∫ x in Set.Ioo (0 : ℝ) 1, f₀ x * (shiftedLegendrePoly ℝ k).eval x)) ^ 2 := by
  have hsub_lp : MemLp (fun x ↦ f₁ x - f₀ x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hf₁.sub hf₀
  rw [integral_sq_Ioo_eq_tsum_shiftedLegendrePoly hsub_lp]
  refine tsum_congr fun k ↦ ?_
  have hint₁ : Integrable (fun x : ℝ ↦ f₁ x * (shiftedLegendrePoly ℝ k).eval x)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hf₁.integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have hint₀ : Integrable (fun x : ℝ ↦ f₀ x * (shiftedLegendrePoly ℝ k).eval x)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hf₀.integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have hsub : (fun x : ℝ ↦ (f₁ x - f₀ x) * (shiftedLegendrePoly ℝ k).eval x) =
      fun x : ℝ ↦ f₁ x * (shiftedLegendrePoly ℝ k).eval x -
        f₀ x * (shiftedLegendrePoly ℝ k).eval x := by
    ext x
    ring
  rw [hsub, integral_sub hint₁ hint₀]

/-- **$L^2((0, 1))$ difference / $L$-moment Parseval identity** (`1`-indexed `r = k + 1` form):
`∫_{(0, 1)} (f₁(x) - f₀(x))^2 dx = ∑' k : ℕ, (2(k + 1) - 1) (c₁(k) - c₀(k))^2`. -/
theorem integral_sub_sq_Ioo_eq_tsum_shiftedLegendrePoly_succ {f₁ f₀ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf₀ : MemLp f₀ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (f₁ x - f₀ x) ^ 2 =
      ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) - 1) *
        ((∫ x in Set.Ioo (0 : ℝ) 1, f₁ x * (shiftedLegendrePoly ℝ k).eval x) -
          (∫ x in Set.Ioo (0 : ℝ) 1, f₀ x * (shiftedLegendrePoly ℝ k).eval x)) ^ 2 := by
  rw [integral_sub_sq_Ioo_eq_tsum_shiftedLegendrePoly hf₁ hf₀]
  refine tsum_congr fun k ↦ ?_
  rw [show 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 by push_cast; ring]

end ParsevalAndLMoments

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma memLp_continuous_Ioo {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_Icc (μ := volume) |>.mono_set Set.Ioo_subset_Icc_self)

private lemma integral_Ioo_sq_mul_shiftedLegendrePoly (k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x =
      (1 / 3 : ℝ) * (if 0 = k then 1 else 0) +
        (1 / 2 : ℝ) * (if 1 = k then (3 : ℝ)⁻¹ else 0) +
        (1 / 6 : ℝ) * (if 2 = k then (5 : ℝ)⁻¹ else 0) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let g (m : ℕ) : ℝ → ℝ :=
    fun x ↦ (shiftedLegendrePoly ℝ m).eval x * (shiftedLegendrePoly ℝ k).eval x
  have hint : ∀ m : ℕ, Integrable (g m) μ :=
    fun m ↦ (memLp_shiftedLegendrePoly_Ioo m).integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have hexp : (fun x : ℝ ↦ x ^ 2 * (shiftedLegendrePoly ℝ k).eval x) =
      fun x ↦ ((1 / 3 : ℝ) * g 0 x + (1 / 2 : ℝ) * g 1 x) + (1 / 6 : ℝ) * g 2 x := by
    ext x
    simp only [g, shiftedLegendrePoly_zero, shiftedLegendrePoly_one, shiftedLegendrePoly_two,
      eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one]
    ring
  change ∫ x, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x ∂μ = _
  rw [hexp, integral_add (((hint 0).const_mul _).fun_add ((hint 1).const_mul _))
      ((hint 2).const_mul _),
    integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioo_shiftedLegendrePoly_mul 0 k,
    integral_Ioo_shiftedLegendrePoly_mul 1 k,
    integral_Ioo_shiftedLegendrePoly_mul 2 k]
  norm_num

private lemma integral_Ioo_id_mul_shiftedLegendrePoly (k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x * (shiftedLegendrePoly ℝ k).eval x =
      (1 / 2 : ℝ) * (if 0 = k then 1 else 0) +
        (1 / 2 : ℝ) * (if 1 = k then (3 : ℝ)⁻¹ else 0) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let g (m : ℕ) : ℝ → ℝ :=
    fun x ↦ (shiftedLegendrePoly ℝ m).eval x * (shiftedLegendrePoly ℝ k).eval x
  have hint : ∀ m : ℕ, Integrable (g m) μ :=
    fun m ↦ (memLp_shiftedLegendrePoly_Ioo m).integrable_mul (memLp_shiftedLegendrePoly_Ioo k)
  have hexp : (fun x : ℝ ↦ x * (shiftedLegendrePoly ℝ k).eval x) =
      fun x ↦ (1 / 2 : ℝ) * g 0 x + (1 / 2 : ℝ) * g 1 x := by
    ext x
    simp only [g, shiftedLegendrePoly_zero, shiftedLegendrePoly_one, eval_sub, eval_mul,
      eval_ofNat, eval_X, eval_one]
    ring
  change ∫ x, x * (shiftedLegendrePoly ℝ k).eval x ∂μ = _
  rw [hexp, integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioo_shiftedLegendrePoly_mul 0 k,
    integral_Ioo_shiftedLegendrePoly_mul 1 k]
  norm_num

/-- **Quadratic witness on `(0, 1)`**: for `f(x) = x^2`, verifies the exact shifted Legendre
moments `c₀ = 1/3`, `c₁ = 1/6`, `c₂ = 1/30`, vanishing of higher moments `k ≥ 3`, and the exact
Parseval identity `∫_{(0, 1)} (x^2)^2 dx = 1/5 = ∑' k, (2k + 1) c_k^2`. -/
theorem shiftedLegendre_quadratic_moments_witness :
    (∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ 0).eval x = 1 / 3) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ 1).eval x = 1 / 6) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ 2).eval x = 1 / 30) ∧
    (∀ k : ℕ, 3 ≤ k →
      ∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x = 0) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, (x ^ 2) ^ 2 = 1 / 5) ∧
    (∑' k : ℕ, (2 * (k : ℝ) + 1) *
      (∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x) ^ 2 = 1 / 5) := by
  have hf : MemLp (fun x : ℝ ↦ x ^ 2) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_continuous_Ioo (continuous_pow 2)
  have htsum : ∑' k : ℕ, (2 * (k : ℝ) + 1) *
      (∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x) ^ 2 = 1 / 5 := by
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · simp_rw [integral_Ioo_sq_mul_shiftedLegendrePoly]
      norm_num
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [integral_Ioo_sq_mul_shiftedLegendrePoly]
      simp [Ne.symm hk.1, Ne.symm hk.2.1, Ne.symm hk.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, htsum⟩
  · rw [integral_Ioo_sq_mul_shiftedLegendrePoly]; norm_num
  · rw [integral_Ioo_sq_mul_shiftedLegendrePoly]; norm_num
  · rw [integral_Ioo_sq_mul_shiftedLegendrePoly]; norm_num
  · intro k hk
    rw [integral_Ioo_sq_mul_shiftedLegendrePoly]
    simp [show 0 ≠ k by omega, show 1 ≠ k by omega, show 2 ≠ k by omega]
  · rw [integral_sq_Ioo_eq_tsum_shiftedLegendrePoly hf, htsum]

/-- **Linear vs. quadratic $L$-moment Parseval witness on `(0, 1)`**: for `f₁(x) = x^2` and
`f₀(x) = x`, verifies `c₀(x) = 1/2`, `c₁(x) = 1/6`, `c₂(x) = 0`, and the exact $L^2((0, 1))$
difference Parseval identity `∫_{(0, 1)} (x^2 - x)^2 dx = 1/30`. -/
theorem shiftedLegendre_linear_sub_quadratic_parseval_witness :
    (∫ x in Set.Ioo (0 : ℝ) 1, x * (shiftedLegendrePoly ℝ 0).eval x = 1 / 2) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, x * (shiftedLegendrePoly ℝ 1).eval x = 1 / 6) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, x * (shiftedLegendrePoly ℝ 2).eval x = 0) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, (x ^ 2 - x) ^ 2 = 1 / 30) ∧
    (∑' k : ℕ, (2 * (k : ℝ) + 1) *
      ((∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x) -
        (∫ x in Set.Ioo (0 : ℝ) 1, x * (shiftedLegendrePoly ℝ k).eval x)) ^ 2 = 1 / 30) := by
  have hf₁ : MemLp (fun x : ℝ ↦ x ^ 2) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_continuous_Ioo (continuous_pow 2)
  have hf₀ : MemLp (fun x : ℝ ↦ x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_continuous_Ioo continuous_id
  have htsum : ∑' k : ℕ, (2 * (k : ℝ) + 1) *
      ((∫ x in Set.Ioo (0 : ℝ) 1, x ^ 2 * (shiftedLegendrePoly ℝ k).eval x) -
        (∫ x in Set.Ioo (0 : ℝ) 1, x * (shiftedLegendrePoly ℝ k).eval x)) ^ 2 = 1 / 30 := by
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · simp_rw [integral_Ioo_sq_mul_shiftedLegendrePoly, integral_Ioo_id_mul_shiftedLegendrePoly]
      norm_num
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [integral_Ioo_sq_mul_shiftedLegendrePoly, integral_Ioo_id_mul_shiftedLegendrePoly]
      simp [Ne.symm hk.1, Ne.symm hk.2.1, Ne.symm hk.2.2]
  refine ⟨?_, ?_, ?_, ?_, htsum⟩
  · rw [integral_Ioo_id_mul_shiftedLegendrePoly]; norm_num
  · rw [integral_Ioo_id_mul_shiftedLegendrePoly]; norm_num
  · rw [integral_Ioo_id_mul_shiftedLegendrePoly]; norm_num
  · rw [integral_sub_sq_Ioo_eq_tsum_shiftedLegendrePoly hf₁ hf₀, htsum]

end Witnesses

end Polynomial
